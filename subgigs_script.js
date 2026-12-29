// ==UserScript==
// @name         SubsGigs Auto Save Engine v18.9.26 (Page Save)
// @namespace    https://subsgigs-alpha.vercel.app/
// @version      18.9.36-faster
// @description  One save when a spot newly opens, sent through the page the same way the Save button sends it. Patched: fire-first save, latency lead, early form pre-fetch, save-back timed retry + form pre-warm while full, faster realtime reconnect, own-hold expiry re-catch, timing pre-learned when a campaign turns full, optimistic first fire on windowless drops.
// @match        https://subsgigs-alpha.vercel.app/*
// @run-at       document-start
// @grant        unsafeWindow
// @grant        GM_notification
// @grant        GM_registerMenuCommand
// @grant        GM_xmlhttpRequest
// @grant        GM_setValue
// @grant        GM_getValue
// ==/UserScript==

(() => {
    'use strict';

    // ==========================================
    // 0. REACT HYDRATION ERROR SUPPRESSOR
    // ==========================================
    const origError = console.error;
    console.error = function (...args) {
        if (typeof args[0] === 'string' && args[0].includes('Minified React error #418')) return;
        origError.apply(console, args);
    };

    // ==========================================
    // 1. CONFIGURATION
    // ==========================================
    // Login username/password are NOT stored here.
    // Tampermonkey menu → "Save SubsGigs login" stores them in the extension.

    // Capacity check interval: window.__sgCapacityPollMs (set by runner.js
    // from SG_CAPACITY_POLL_MS) or 333 ms = 3 checks/sec. Never below 100 ms.
    const capacityPollMs = (() => {
        const v = Number(window.__sgCapacityPollMs);
        return Number.isFinite(v) && v > 0 ? Math.max(100, v) : 333;
    })();

    const CONFIG = {
        capacityPollMs,
        capacityMaxInflight: 3,
        capacityFetchTimeoutMs: 3000,
        fullRetryMs: 333,

        // A save the server did not confirm is tried again while the spot is
        // still open: [time since the first miss, gap between tries].
        retrySteps: [[4 * 1000, 400], [20 * 1000, 1000], [2 * 60 * 1000, 5000], [10 * 60 * 1000, 30000]],
        openSeenMaxMs: 10 * 60 * 1000, // how old the pre-restart spot list may be
        recatchDelayMs: 100,
        armTickMs: 5,
        armLeadMs: 0,
        armLeadMaxMs: 120,
        harvestMs: 250,
        warmAheadMs: 4000, // wake the site this long before a known opening
        absentMs: 1500,
        maintenanceInterval: 10 * 60 * 1000,

        renewBelowMs: 8 * 60 * 1000,
        dangerBelowMs: 130 * 1000,

        vercelWaitMs: 60 * 1000,
        vercelWaitMaxMs: 5 * 60 * 1000,

        supabaseUrl: 'https://kemvnhqbfaztwyhcerqh.supabase.co',
        supabaseKey: 'sb_publishable_p1bpyo6pXEiVtXTVso4W_A_XYfLmOqv',

        // Release a spot this many times in a row on one campaign and the
        // bot never saves a spot on that campaign again.
        maxReleases: 2,

        // Spot alerts (section 7d). A campaign must show spots, be live for
        // this account and stay that way for alertSettleMs before an alert
        // goes out. One alert per campaign each time it opens up.
        alertSettleMs: 1500,
        alertTickMs: 300,
        alertFreshMs: 5000,          // capacity data older than this is not trusted
        alertRecheckMs: 2000,        // wait before re-reading a campaign that failed a check
        alertFullQuietMs: 8000,      // no alert this soon after the server said "full"
        alertCooldownMs: 5 * 60 * 1000, // min gap between alerts for the same campaign

    };

    const CARD_SELECTOR = 'article, [class*="card"], [class*="Campaign"]';
    const ID_RE = /\/campaigns\/([0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})/i;

    const claimed = new Set();
    const claimedUntil = new Map();
    const holdBridge = new Map();
    let reservationsReady = false;
    let userHasPriority = false;
    const timingKnown = new Set();
    const timingLoading = new Map();
    const unavailable = new Set();
    const holdingFull = new Set();
    const sawEmpty = new Set();
    const fullSince = new Map();
    const recatchArmed = new Set();
    const optimisticTried = new Set();
    const notifiedActive = new Set();
    const notifiedPriority = new Set();
    const saveInflight = new Set();
    const apiWarned = new Set();
    const formCache = new Map();
    const formLoading = new Map();
    const formMiss = new Map();
    const priorityMiss = new Map();
    const priorityLoading = new Map();
    const windows = new Map();
    const pursuing = new Set();
    const sentThisOpen = new Set();
    const absentSince = new Map();

    // Spot alerts (section 7d)
    const spotCounts = new Map();       // campaign_id -> spots_left, from the last good capacity poll
    let capacityOkAt = 0;               // when that poll came back
    const lastFullVerdict = new Map();  // campaign_id -> when the server last said "full" to a save
    const alertOpenSince = new Map();
    const alertGoneSince = new Map();
    const alertSentThisOpen = new Set();
    const alertLastSent = new Map();
    const alertNextCheck = new Map();
    const alertChecking = new Set();
    let alertLiveUnknownLogged = false;

    let openIds = new Set();
    let baselineReady = false;
    const alreadyOpen = new Set();
    const arrivedLive = new Set();
    let capacityInflight = 0;
    let capacitySeq = 0;        // last poll started
    let capacityAppliedSeq = 0; // newest poll whose result was applied
    let lastArmLabel = '';

    let vercelPauseUntil = 0;
    let vercelBackoffMs = CONFIG.vercelWaitMs;
    let vercelTold = false;

    let hud = null;
    let pendingHud = null;
    let lastLatency = '--';
    let lastLatencyMs = Number(gmGet('sg_last_latency_ms', '0')) || 0;
    let sessionPause = false;
    let triedReset = false;
    let loginNavStarted = false;

    let realtimeSocket = null;
    let wsGeneration = 0;
    let heartbeatTimer = 0;

    window.__sgFormCache = formCache;

    // ==========================================
    // 2. NOTIFICATIONS
    // ==========================================

    function desktopNotice(title, text) {
        try {
            if (typeof GM_notification === 'function') {
                GM_notification({ title: title, text: text, timeout: 4000, highlight: true });
            }
        } catch (e) {}
    }

    function signalSave(campaignId) {
        if (notifiedActive.has(campaignId)) return;
        notifiedActive.add(campaignId);
        const info = windows.get(campaignId);
        desktopNotice(info ? 'Priority spot — save sent' : 'Spot open — save sent', campaignId);
    }

    // ==========================================
    // 3. AUDIO
    // ==========================================

    let audioCtx = null;

    function playSuccessChime() {
        try {
            if (!audioCtx) {
                const AudioContextClass = window.AudioContext || window.webkitAudioContext;
                if (!AudioContextClass) return;
                audioCtx = new AudioContextClass();
            }
            if (audioCtx.state === 'suspended') audioCtx.resume();

            const now = audioCtx.currentTime;
            const osc1 = audioCtx.createOscillator();
            const gain1 = audioCtx.createGain();
            osc1.type = 'square';
            osc1.frequency.setValueAtTime(880, now);
            gain1.gain.setValueAtTime(0.5, now);
            gain1.gain.exponentialRampToValueAtTime(0.001, now + 0.2);
            osc1.connect(gain1);
            gain1.connect(audioCtx.destination);
            osc1.start(now);
            osc1.stop(now + 0.2);

            const osc2 = audioCtx.createOscillator();
            const gain2 = audioCtx.createGain();
            osc2.type = 'triangle';
            osc2.frequency.setValueAtTime(1760, now + 0.1);
            gain2.gain.setValueAtTime(0.6, now + 0.1);
            gain2.gain.exponentialRampToValueAtTime(0.001, now + 0.45);
            osc2.connect(gain2);
            gain2.connect(audioCtx.destination);
            osc2.start(now + 0.1);
            osc2.stop(now + 0.45);
        } catch (e) {}
    }

    // ==========================================
    // 4. DOM
    // ==========================================

    function getCampaignId(card) {
        try {
            const input = card.querySelector('input[name*="campaignId"]');
            if (input && input.value) return input.value;
            const link = card.querySelector('a[href*="/campaigns/"]');
            if (link && link.href) {
                const match = link.href.match(ID_RE);
                return match ? match[1] : null;
            }
        } catch (e) {}
        return null;
    }

    function isSnagPage() {
        const heading = document.querySelector('h1');
        return !!(heading && /hit a snag/i.test(heading.textContent || ''));
    }

    function isLoginPage() {
        return location.pathname === '/login' || location.pathname.startsWith('/login/');
    }

    function siteBlocked() {
        const title = document.title || '';
        const text = document.body ? document.body.innerText : '';
        const blob = `${title}\n${text}`.slice(0, 2500);
        return /vercel/i.test(blob) && /too many requests|security checkpoint|rate limit|just a moment/i.test(blob);
    }

    function pageCampaignId() {
        const match = location.pathname.match(ID_RE);
        return match ? match[1] : '';
    }

    // ==========================================
    // 4b. SESSION RENEW + AUTO LOGIN
    // ==========================================

    function gmGet(key, fallback) {
        try {
            if (typeof GM_getValue === 'function') return GM_getValue(key, fallback);
        } catch (e) {}
        return fallback;
    }

    function gmSet(key, value) {
        try {
            if (typeof GM_setValue === 'function') GM_setValue(key, value);
        } catch (e) {}
    }

    const SELF_SAVED_KEY = 'sg_self_saved';

    // ==========================================
    // 4c. ALREADY-ENTERED CAMPAIGNS
    // ==========================================
    // Once a campaign page says "You already entered this campaign", the
    // bot never saves a spot on it again. Kept across reloads/restarts.

    const ENTERED_KEY = 'sg_entered';
    const ENTERED_RE = /already entered this campaign/i;
    const entered = new Set();

    function loadEntered() {
        try {
            const list = JSON.parse(gmGet(ENTERED_KEY, '[]') || '[]');
            if (Array.isArray(list)) list.forEach(id => { if (isCampaignId(id)) entered.add(id); });
        } catch (e) {}
    }

    function markEntered(campaignId) {
        if (!isCampaignId(campaignId) || entered.has(campaignId)) return;
        entered.add(campaignId);
        gmSet(ENTERED_KEY, JSON.stringify([...entered].slice(-500)));
        recatchArmed.delete(campaignId);
        holdingFull.delete(campaignId);
        fullSince.delete(campaignId);
        windows.delete(campaignId);
        desktopNotice('Already entered — skipping', campaignId);
    }

    // ==========================================
    // 4d. RELEASE LIMIT
    // ==========================================
    // You clicked "Release spot" on a campaign the bot saved for you. The
    // first release is re-caught as usual; release it CONFIG.maxReleases
    // times in a row and the bot never saves a spot on that campaign again.
    // A hold that simply runs out its 10 minutes breaks the streak.
    // Kept across reloads/restarts.

    const BLOCKED_KEY = 'sg_release_blocked';
    const RELEASES_KEY = 'sg_release_counts';
    const blocked = new Set();
    let releaseCounts = {};
    const confirmedHold = new Set(); // holds the server has actually shown us

    function loadReleaseLimit() {
        try {
            const list = JSON.parse(gmGet(BLOCKED_KEY, '[]') || '[]');
            if (Array.isArray(list)) list.forEach(id => { if (isCampaignId(id)) blocked.add(id); });
        } catch (e) {}
        try {
            const counts = JSON.parse(gmGet(RELEASES_KEY, '{}') || '{}');
            if (counts && typeof counts === 'object') releaseCounts = counts;
        } catch (e) {}
    }

    function saveReleaseCounts() {
        gmSet(RELEASES_KEY, JSON.stringify(releaseCounts));
    }

    function skipped(campaignId) {
        return entered.has(campaignId) || blocked.has(campaignId);
    }

    function markBlocked(campaignId) {
        if (!isCampaignId(campaignId) || blocked.has(campaignId)) return;
        blocked.add(campaignId);
        gmSet(BLOCKED_KEY, JSON.stringify([...blocked].slice(-500)));
        recatchArmed.delete(campaignId);
        holdingFull.delete(campaignId);
        fullSince.delete(campaignId);
        windows.delete(campaignId);
        sentThisOpen.add(campaignId);
    }

    // Called the moment a hold vanishes before its time was up.
    // Runs synchronously so no re-save can slip out before the block.
    function noteRelease(campaignId) {
        const count = (Number(releaseCounts[campaignId]) || 0) + 1;
        releaseCounts[campaignId] = count;
        saveReleaseCounts();
        const max = Math.max(1, Number(CONFIG.maxReleases) || 2);
        if (count >= max) {
            markBlocked(campaignId);
            desktopNotice(`Released ${count}x in a row — won't save again`, campaignId);
            return true;
        }
        desktopNotice(`You released your spot (${count} of ${max})`, campaignId);
        return false;
    }

    function resetReleaseStreak(campaignId) {
        if (!releaseCounts[campaignId]) return;
        delete releaseCounts[campaignId];
        saveReleaseCounts();
    }

    // Your hold ended early. Usually that means you submitted your entry,
    // so look at the campaign page before saving a spot again.
    async function recatchUnlessEntered(campaignId) {
        if (skipped(campaignId)) return;
        let html = null;
        try { html = await fetchHtml(`${location.origin}/campaigns/${campaignId}`); } catch (e) {}
        if (html && ENTERED_RE.test(html)) {
            markEntered(campaignId);
            return;
        }
        if (html) storeFormHtml(campaignId, html);
        recatchArmed.add(campaignId);
        if (baselineReady) pursue(campaignId);
    }

    function isCampaignId(id) {
        return typeof id === 'string' && ID_RE.test(`/campaigns/${id}`);
    }

    function loadClaimed() {
        claimed.clear();
        claimedUntil.clear();
        holdBridge.clear();
        recatchArmed.clear();
        optimisticTried.clear();
        gmSet(SELF_SAVED_KEY, '[]');
        gmSet('sg_claimed', '[]');
    }

    function rememberClaimed(campaignId) {
        if (!campaignId) return;
        const bridge = Date.now() + 20000;
        claimed.add(campaignId);
        holdBridge.set(campaignId, bridge);
        claimedUntil.set(campaignId, bridge);
        alreadyOpen.add(campaignId);
        windows.delete(campaignId);
        syncReservations();
    }

    function nextHoldLeft(now) {
        let until = null;
        claimedUntil.forEach(value => {
            if (until == null || value < until) until = value;
        });
        if (until == null) return null;
        return Math.max(0, until - now);
    }

    function releaseExpiredHolds() {
        const now = Date.now();
        // SAVE-BACK PRE-WARM: in the last seconds before one of your own
        // holds lapses, make sure the save form is cached so the
        // re-catch POST can leave the instant the spot releases.
        claimedUntil.forEach((until, id) => {
            if (until > now && until - now <= CONFIG.warmAheadMs && !skipped(id)) warmBefore(id, until);
        });
        const due = [];
        claimedUntil.forEach((until, id) => {
            if (until + (CONFIG.recatchDelayMs || 0) <= now) due.push(id);
        });
        if (!due.length) return;
        due.forEach(id => {
            if (confirmedHold.has(id)) {
                confirmedHold.delete(id);
                resetReleaseStreak(id);
            }
            claimedUntil.delete(id);
            claimed.delete(id);
            alreadyOpen.delete(id);
            sentThisOpen.delete(id);
            apiWarned.delete(id);
        });
        due.forEach(id => {
            if (skipped(id)) return;
            // SAVE-BACK: your own spot just released. Do NOT wait for the
            // capacity counter to show it first (the old behaviour: the
            // re-save only fired if the campaign was already sitting in
            // openIds, so a counter that lagged or never ticked meant no
            // re-catch at all). Arm a direct re-catch and fire now; the
            // server decides whether the spot is truly free, and a
            // 'full' verdict hands over to the markFull retry loop.
            recatchArmed.add(id);
            if (baselineReady) pursue(id);
        });
    }

    function cookieJar() {
        const jar = new Map();
        const parts = document.cookie ? document.cookie.split('; ') : [];
        for (let i = 0; i < parts.length; i++) {
            const eq = parts[i].indexOf('=');
            if (eq < 1) continue;
            const name = parts[i].slice(0, eq);
            let value = parts[i].slice(eq + 1);
            try { value = decodeURIComponent(value); } catch (e) {}
            jar.set(name, value);
        }
        return jar;
    }

    function authCookieBase() {
        for (const name of cookieJar().keys()) {
            const match = name.match(/^(sb-[a-z0-9]+-auth-token)(?:\.\d+)?$/);
            if (match) return match[1];
        }
        return 'sb-kemvnhqbfaztwyhcerqh-auth-token';
    }

    function decodeBase64Url(text) {
        let b64 = text.replace(/-/g, '+').replace(/_/g, '/');
        if (b64.length % 4) b64 += '='.repeat(4 - (b64.length % 4));
        const bin = atob(b64);
        const bytes = new Uint8Array(bin.length);
        for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
        return new TextDecoder().decode(bytes);
    }

    function encodeBase64Url(text) {
        const bytes = new TextEncoder().encode(text);
        let bin = '';
        for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
        return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/g, '');
    }

    function readSession() {
        const jar = cookieJar();
        const names = [...jar.keys()].filter(name => /^sb-[a-z0-9]+-auth-token(?:\.\d+)?$/.test(name));
        if (!names.length) return null;

        const base = names[0].replace(/\.\d+$/, '');
        let raw = '';
        names
            .filter(name => name === base || name.startsWith(base + '.'))
            .sort((a, b) => {
                const ai = a === base ? -1 : Number(a.slice(base.length + 1));
                const bi = b === base ? -1 : Number(b.slice(base.length + 1));
                return ai - bi;
            })
            .forEach(name => { raw += jar.get(name) || ''; });

        if (!raw) return null;
        if (raw.startsWith('base64-')) {
            try { raw = decodeBase64Url(raw.slice('base64-'.length)); }
            catch (e) { return null; }
        }
        try { return JSON.parse(raw); }
        catch (e) { return null; }
    }

    function expiryLeft(session) {
        if (!session) return null;
        let expMs = null;
        if (typeof session.expires_at === 'number') expMs = session.expires_at * 1000;
        else if (session.access_token) {
            try {
                const body = JSON.parse(decodeBase64Url(session.access_token.split('.')[1]));
                if (typeof body.exp === 'number') expMs = body.exp * 1000;
            } catch (e) {}
        }
        return expMs == null ? null : expMs - Date.now();
    }

    function userId() {
        const session = readSession();
        if (!session || !session.access_token) return '';
        try {
            const body = JSON.parse(decodeBase64Url(session.access_token.split('.')[1]));
            return typeof body.sub === 'string' ? body.sub : '';
        } catch (e) {
            return '';
        }
    }

    function supabaseGet(path) {
        const session = readSession();
        const token = session && session.access_token;
        if (!token) return Promise.resolve(null);
        return fetch(`${CONFIG.supabaseUrl}${path}`, {
            cache: 'no-store',
            headers: {
                apikey: CONFIG.supabaseKey,
                Authorization: `Bearer ${token}`,
                Accept: 'application/json'
            }
        }).then(async response => {
            if (!response.ok) return null;
            const data = await response.json();
            return Array.isArray(data) ? data : null;
        }).catch(() => null);
    }

    async function syncProfile() {
        const me = userId();
        const path = me
            ? `/rest/v1/profiles?select=has_priority_access&id=eq.${me}&limit=1`
            : '/rest/v1/profiles?select=has_priority_access&limit=1';
        const rows = await supabaseGet(path);
        if (rows && rows[0]) userHasPriority = !!rows[0].has_priority_access;
    }

    let reservationSyncing = false;

    async function syncReservations() {
        if (reservationSyncing) return;
        reservationSyncing = true;
        try {
            const me = userId();
            const rows = await supabaseGet('/rest/v1/campaign_spot_reservations?select=campaign_id,profile_id,expires_at,released_at&released_at=is.null');
            if (!rows) return;
            const now = Date.now();
            const next = new Map();
            rows.forEach(row => {
                if (!row || !isCampaignId(row.campaign_id) || row.released_at) return;
                if (me && row.profile_id && row.profile_id !== me) return;
                const until = Date.parse(row.expires_at);
                if (!Number.isFinite(until) || until <= now) return;
                next.set(row.campaign_id, until);
                // The server now shows this hold, so the 20s post-save bridge
                // is no longer needed. Ending it here means a quick
                // "Release spot" click is noticed at the next sync.
                holdBridge.delete(row.campaign_id);
            });
            const dropped = [];
            const releasedEarly = new Set();
            claimedUntil.forEach((until, id) => {
                if (next.has(id)) return;
                if ((holdBridge.get(id) || 0) > now) {
                    next.set(id, until);
                    return;
                }
                // The server showed us this hold and it vanished with more
                // than 15s still on the clock: you released it (or submitted).
                if (confirmedHold.has(id) && until - now > 15000) releasedEarly.add(id);
                confirmedHold.delete(id);
                dropped.push(id);
            });
            releasedEarly.forEach(id => { if (!entered.has(id)) noteRelease(id); });
            claimed.clear();
            claimedUntil.clear();
            next.forEach((until, id) => {
                confirmedHold.add(id);
                claimed.add(id);
                claimedUntil.set(id, until);
                alreadyOpen.add(id);
                if ((holdBridge.get(id) || 0) <= now) holdBridge.delete(id);
            });
            dropped.forEach(id => {
                claimed.delete(id);
                alreadyOpen.delete(id);
                sentThisOpen.delete(id);
                apiWarned.delete(id);
                holdBridge.delete(id);
                // SAVE-BACK: the server released this hold early. Check you
                // did not just submit an entry before re-catching it.
                recatchUnlessEntered(id);
            });
        } finally {
            reservationSyncing = false;
            reservationsReady = true;
        }
    }

    function pageTiming(campaignId) {
        if (!document.documentElement) return null;
        const html = document.documentElement.innerHTML;
        const at = html.indexOf(campaignId);
        if (at < 0) return null;
        const slice = html.slice(Math.max(0, at - 200), at + 4000);
        const live = slice.match(/liveAt\\?":\\?"(\d{4}-\d{2}-\d{2}T[0-9:.+\-Z]+)/);
        const secs = slice.match(/priorityAccessWindowSeconds\\?:(\d+)/);
        if (!live) return null;
        const liveAt = Date.parse(live[1]);
        if (!Number.isFinite(liveAt)) return null;
        return { liveAt, seconds: secs ? Number(secs[1]) : 0 };
    }

    function applyTiming(campaignId, timing) {
        if (!timing || !Number.isFinite(timing.liveAt)) return;
        // Nobody can save before live_at, so with no priority window (or
        // with priority access) that is the moment to wait for.
        if (timing.liveAt > Date.now() && (!timing.seconds || userHasPriority)) {
            noteWindow(campaignId, timing.liveAt, false, true);
            return;
        }
        if (!timing.seconds) return;
        const endsAt = timing.liveAt + timing.seconds * 1000;
        if (endsAt <= Date.now()) return;
        noteWindow(campaignId, endsAt, !!userHasPriority, true);
    }

    async function learnTiming(campaignId) {
        if (!campaignId || timingKnown.has(campaignId) || timingLoading.has(campaignId)) return;
        timingLoading.set(campaignId, true);
        try {
            let timing = pageTiming(campaignId);
            if (!timing) {
                const rows = await supabaseGet(`/rest/v1/campaigns?select=live_at,priority_access_window_seconds&id=eq.${campaignId}&limit=1`);
                if (rows && rows[0]) {
                    timing = {
                        liveAt: Date.parse(rows[0].live_at),
                        seconds: Number(rows[0].priority_access_window_seconds) || 0
                    };
                }
            }
            timingKnown.add(campaignId);
            applyTiming(campaignId, timing);
            // FAST SAVE: pre-harvest the save form now, while the window
            // is still counting down, so liveAction/liveKey are warm when
            // it opens instead of costing a page fetch at fire time.
            if (!formCache.has(campaignId) && !formMiss.has(campaignId)) {
                fetchForm(campaignId, true).catch(() => {});
            }
        } catch (e) {
            timingKnown.add(campaignId);
        } finally {
            timingLoading.delete(campaignId);
        }
    }

    function chunkCookie(name, value) {
        const limit = 3180;
        const encoded = encodeURIComponent(value);
        if (encoded.length <= limit) return [{ name, value }];

        const parts = [];
        let rest = encoded;
        while (rest.length > 0) {
            let piece = rest.slice(0, limit);
            const pct = piece.lastIndexOf('%');
            if (pct > limit - 3) piece = piece.slice(0, pct);
            while (piece.length > 0) {
                try {
                    decodeURIComponent(piece);
                    break;
                } catch (e) {
                    if (piece.length > 3 && piece.at(-3) === '%') piece = piece.slice(0, -3);
                    else throw e;
                }
            }
            parts.push(decodeURIComponent(piece));
            rest = rest.slice(piece.length);
        }
        return parts.map((part, index) => ({ name: `${name}.${index}`, value: part }));
    }

    function writeSession(session) {
        const base = authCookieBase();
        const value = 'base64-' + encodeBase64Url(JSON.stringify(session));
        const chunks = chunkCookie(base, value);
        const keep = new Set(chunks.map(chunk => chunk.name));
        const maxAge = 34560000;

        for (const name of cookieJar().keys()) {
            if ((name === base || name.startsWith(base + '.')) && !keep.has(name)) {
                document.cookie = `${name}=; Max-Age=0; Path=/; SameSite=Lax`;
            }
        }
        for (const chunk of chunks) {
            document.cookie = `${chunk.name}=${encodeURIComponent(chunk.value)}; Max-Age=${maxAge}; Path=/; SameSite=Lax`;
        }
    }

    function rotateSession(session) {
        return new Promise(resolve => {
            if (!session || !session.refresh_token || typeof GM_xmlhttpRequest !== 'function') {
                resolve(false);
                return;
            }
            GM_xmlhttpRequest({
                method: 'POST',
                url: `${CONFIG.supabaseUrl}/auth/v1/token?grant_type=refresh_token`,
                headers: {
                    'Content-Type': 'application/json',
                    apikey: CONFIG.supabaseKey,
                    Authorization: `Bearer ${CONFIG.supabaseKey}`
                },
                data: JSON.stringify({ refresh_token: session.refresh_token }),
                timeout: 8000,
                onload(response) {
                    try {
                        const data = JSON.parse(response.responseText || '{}');
                        if (response.status !== 200 || !data.access_token || !data.refresh_token) {
                            resolve(false);
                            return;
                        }
                        writeSession({
                            ...session,
                            access_token: data.access_token,
                            refresh_token: data.refresh_token,
                            expires_in: data.expires_in,
                            expires_at: data.expires_at,
                            token_type: data.token_type || session.token_type || 'bearer',
                            user: data.user || session.user
                        });
                        resolve(true);
                    } catch (e) {
                        resolve(false);
                    }
                },
                onerror() { resolve(false); },
                ontimeout() { resolve(false); }
            });
        });
    }

    function scheduleRotate(session, recover) {
        const until = Number(gmGet('sg_rotate_until', 0));
        if (Date.now() < until) return;
        gmSet('sg_rotate_until', Date.now() + 8000);
        setHud(recover ? 'RENEWING AFTER SNAG' : 'RENEWING LOGIN');

        rotateSession(session).then(ok => {
            if (ok) {
                gmSet('sg_rotate_fails', 0);
                gmSet('sg_rotate_until', Date.now() + 20 * 60 * 1000);
                gmSet('sg_was_in', 1);
                sessionPause = false;
                setHud('LOGIN RENEWED');
                return;
            }

            const fails = Number(gmGet('sg_rotate_fails', 0)) + 1;
            gmSet('sg_rotate_fails', fails);
            gmSet('sg_rotate_until', 0);
            const left = expiryLeft(readSession());
            if (recover || fails >= 2 || left == null || left <= CONFIG.dangerBelowMs) goLogin();
        });
    }

    function savedLogin() {
        return {
            username: String(gmGet('sg_user', '') || '').trim().replace(/^@/, ''),
            password: String(gmGet('sg_pass', '') || '')
        };
    }

    function goLogin() {
        if (!gmGet('sg_auto', 1)) {
            pauseSaves('AUTO LOGIN PAUSED');
            return;
        }
        const creds = savedLogin();
        if (!creds.username || !creds.password) {
            pauseSaves('SET LOGIN IN MENU');
            return;
        }
        if (Number(gmGet('sg_login_fails', 0)) >= 3) {
            pauseSaves('LOGIN FAILED');
            return;
        }
        if (isLoginPage()) {
            armLogin();
            return;
        }
        if (loginNavStarted) return;
        loginNavStarted = true;
        pauseSaves('AUTO LOGIN');
        location.replace('/login');
    }

    function armLogin() {
        if (!gmGet('sg_auto', 1)) {
            setHud('AUTO LOGIN PAUSED');
            return;
        }
        const creds = savedLogin();
        if (!creds.username || !creds.password) {
            setHud('SET LOGIN IN MENU');
            return;
        }
        if (Number(gmGet('sg_login_fails', 0)) >= 3) {
            setHud('LOGIN FAILED');
            return;
        }
        if (window.__sgLoginArmed) return;
        window.__sgLoginArmed = true;
        sessionPause = true;

        const trySubmit = () => {
            const form = document.querySelector('form');
            const user = form && form.querySelector('input[name="username"]');
            const pass = form && form.querySelector('input[name="password"]');
            const actionKeyInput = form && form.querySelector('input[name="$ACTION_KEY"]');
            if (!form || !user || !pass || !actionKeyInput) return false;

            const alertBox = form.querySelector('[role="alert"]');
            if (alertBox && alertBox.textContent.trim()) {
                const fails = Number(gmGet('sg_login_fails', 0)) + 1;
                gmSet('sg_login_fails', fails);
                setHud(fails >= 3 ? 'LOGIN FAILED' : 'LOGIN REJECTED');
                return true;
            }

            const last = Number(gmGet('sg_login_at', 0));
            if (Date.now() - last < 4000) return true;

            user.value = creds.username;
            pass.value = creds.password;
            gmSet('sg_login_at', Date.now());
            setHud('AUTO LOGIN');
            form.submit();
            return true;
        };

        if (trySubmit()) return;
        const loginObserver = new MutationObserver(() => {
            if (trySubmit()) loginObserver.disconnect();
        });
        loginObserver.observe(document.documentElement, { childList: true, subtree: true });
        document.addEventListener('DOMContentLoaded', () => trySubmit(), { once: true });
    }

    function pauseSaves(mode) {
        sessionPause = true;
        setHud(mode);
    }

    function evaluateSession() {
        if (isLoginPage()) {
            sessionPause = true;
            armLogin();
            return;
        }

        const session = readSession();
        const left = expiryLeft(session);

        if (session && left > CONFIG.renewBelowMs) {
            sessionPause = false;
            gmSet('sg_was_in', 1);
            gmSet('sg_rotate_fails', 0);
            gmSet('sg_login_fails', 0);
            return;
        }

        if (session && left > CONFIG.dangerBelowMs) {
            sessionPause = false;
            scheduleRotate(session, false);
            return;
        }

        // Last ~2 minutes, or the cookie is already dead. Saves wait so they
        // do not land in the middle of a login renewal.
        pauseSaves(session ? 'TOKEN RISK' : 'SIGNED OUT');

        if (session && session.refresh_token && Number(gmGet('sg_rotate_fails', 0)) < 2) {
            scheduleRotate(session, true);
            return;
        }

        if (gmGet('sg_was_in', 0) || savedLogin().username) goLogin();
    }

    function watchPage() {
        if (isLoginPage()) return;
        if (!isSnagPage()) return;

        const session = readSession();
        const left = expiryLeft(session);
        if (session && left > CONFIG.dangerBelowMs) {
            if (triedReset) return;
            triedReset = true;
            const button = [...document.querySelectorAll('button')]
                .find(node => /try again/i.test(node.textContent || ''));
            if (button) button.click();
            return;
        }

        pauseSaves('SNAG');
        if (Date.now() < Number(gmGet('sg_rotate_until', 0))) return;
        if (session && session.refresh_token && Number(gmGet('sg_rotate_fails', 0)) < 2) {
            scheduleRotate(session, true);
            return;
        }
        goLogin();
    }

    // ==========================================
    // 5. HUD
    // ==========================================

    function createHUD() {
        if (hud || !document.body) return;
        try {
            hud = document.createElement('div');
            hud.id = 'sg-v18-hud';
            Object.assign(hud.style, {
                position: 'fixed',
                top: '10px',
                right: '10px',
                zIndex: '999999',
                padding: '6px 12px',
                background: 'rgba(17, 24, 39, 0.95)',
                color: '#10B981',
                border: '1px solid #374151',
                borderRadius: '20px',
                font: '11px monospace',
                fontWeight: 'bold',
                pointerEvents: 'none',
                boxShadow: '0 4px 12px rgba(0,0,0,0.5)',
                backdropFilter: 'blur(4px)'
            });
            document.body.appendChild(hud);
            renderHUD(pendingHud || 'READY');
            pendingHud = null;
        } catch (e) {
            hud = null;
        }
    }

    function setHud(mode) {
        pendingHud = mode;
        if (document.body) renderHUD(mode);
    }

    function renderHUD(mode = 'READY') {
        if (!hud) {
            createHUD();
            if (!hud) return;
        }

        if (mode.includes('FAILED') || mode.includes('SIGNED OUT') || mode.includes('VERCEL') || mode.includes('PAUSED')) {
            hud.style.borderColor = '#EF4444';
            hud.style.color = '#FCA5A5';
        } else if (mode.includes('CLAIMED') || mode.includes('RENEWED') || mode.includes('CONNECTED') || mode.includes('WATCHING')) {
            hud.style.borderColor = '#10B981';
            hud.style.color = '#10B981';
        } else if (
            mode.includes('RENEW') || mode.includes('LOGIN') || mode.includes('TOKEN') ||
            mode.includes('SNAG') || mode.includes('REJECTED') || mode.includes('ARMED') ||
            mode.includes('WAITING') || mode.includes('FULL') || mode.includes('HOLD')
        ) {
            hud.style.borderColor = '#F59E0B';
            hud.style.color = '#FCD34D';
        } else if (mode.includes('SAVE SENT')) {
            hud.style.borderColor = '#10B981';
            hud.style.color = '#6EE7B7';
        } else {
            hud.style.borderColor = '#374151';
            hud.style.color = '#9CA3AF';
        }

        hud.textContent = `SG v18.9.36 | ${mode} | LAST: ${lastLatency}ms`;
    }

    function notifySuccess(id, expiresAt) {
        playSuccessChime();
        let text = `Claimed spot for campaign: ${id}\nhttps://subsgigs.com/campaigns/${id}`;
        if (Number.isFinite(expiresAt)) {
            const clock = new Date(expiresAt + 3600000);
            const hh = String(clock.getUTCHours()).padStart(2, '0');
            const mm = String(clock.getUTCMinutes()).padStart(2, '0');
            const left = Math.max(0, Math.round((expiresAt - Date.now()) / 60000));
            text += `\nHolds until ${hh}:${mm} (UTC+1), ~${left}m left`;
        }
        desktopNotice('Spot saved', text);
    }

    function showArmLabel(label) {
        if (label === lastArmLabel) return;
        lastArmLabel = label;
        setHud(label);
    }

    // ==========================================
    // 6. ONE SAVE
    // ==========================================

    function sleep(ms) {
        return new Promise(resolve => setTimeout(resolve, ms));
    }

    function warnOnce(campaignId, message) {
        if (apiWarned.has(campaignId)) return;
        apiWarned.add(campaignId);
        console.log(`[sg] ${replyClip(message)}`);
    }

    // Save action from both real clicks. The release click uses a different action id.
    const CAPTURED_ACTION = '606c4c0961aa20fce5733d5444876868be24d0dffb';
    const CAPTURED_KEY = 'k88ce5612a7ae3efbdbd36d1f2b56a20e';
    const RELEASE_ACTION = '6030adbf009b2b4ea1e9c1e72ae611ffa1898552d5';
    let liveAction = CAPTURED_ACTION;
    let liveKey = CAPTURED_KEY;
    let seenTree = '';
    let seenDeployment = '';

    function actionId(fields) {
        for (let i = 0; i < fields.length; i++) {
            const name = fields[i][0];
            const value = fields[i][1];
            if (name.includes('$ACTION_ID_')) return name.split('$ACTION_ID_')[1];
            if (!name.includes('$ACTION_') || name.indexOf('_REF_') !== -1 || name.endsWith('_KEY')) continue;
            if (!value) continue;
            try {
                const data = JSON.parse(value);
                if (data && typeof data.id === 'string' && data.id) return data.id;
            } catch (e) {}
        }
        return '';
    }

    function actionKey(fields) {
        for (let i = 0; i < fields.length; i++) {
            if (String(fields[i][0]).includes('$ACTION_KEY') && fields[i][1]) return fields[i][1];
        }
        return '';
    }

    function fieldsFromForm(form) {
        const fields = [];
        form.querySelectorAll('input').forEach(input => {
            if (input.name) fields.push([input.name, input.value || '']);
        });
        return fields;
    }

    function rememberForm(campaignId, fields) {
        const id = actionId(fields);
        const key = actionKey(fields);
        if (id) liveAction = id;
        if (key) liveKey = key;
        if (!id || !key) return null;
        formCache.set(campaignId, fields);
        formMiss.delete(campaignId);
        return fields;
    }

    function extractDomForm(campaignId) {
        if (!document.querySelectorAll) return null;
        const cards = document.querySelectorAll(CARD_SELECTOR);
        for (let i = 0; i < cards.length; i++) {
            if (getCampaignId(cards[i]) !== campaignId) continue;
            const form = cards[i].querySelector('form') || cards[i].closest('form');
            if (!form || isReleaseForm(form)) continue;
            const stored = rememberForm(campaignId, fieldsFromForm(form));
            if (stored) return stored;
        }
        return null;
    }

    // The Release form carries the same campaignId field as the Save form.
    function isReleaseForm(form) {
        return /release/i.test(form.textContent || '') || actionId(fieldsFromForm(form)) === RELEASE_ACTION;
    }

    function findReserveForm(doc, campaignId) {
        const forms = doc.querySelectorAll ? doc.querySelectorAll('form') : [];
        for (let i = 0; i < forms.length; i++) {
            const input = forms[i].querySelector('input[name*="campaignId"]');
            if (input && input.value === campaignId && !isReleaseForm(forms[i])) return forms[i];
        }
        return null;
    }

    function noteWindow(campaignId, endsAt, hasPriority, precise) {
        if (!campaignId || !Number.isFinite(endsAt)) return;
        const prev = windows.get(campaignId);
        if (prev && prev.precise && !precise) return;
        windows.set(campaignId, { endsAt, hasPriority: !!hasPriority, precise: !!precise });
        if (!hasPriority && endsAt > Date.now() && !notifiedPriority.has(campaignId)) {
            notifiedPriority.add(campaignId);
        }
        if (hasPriority && openIds.has(campaignId)) consider(campaignId);
    }

    function armLeadMs() {
        // Fire slightly before the public window opens so the save POST
        // *lands* on the open instant: lead = half the last measured save
        // flight time, capped by CONFIG.armLeadMaxMs. Set that to 0 in
        // CONFIG to restore the original fire-at-open behaviour exactly.
        const dyn = lastLatencyMs ? Math.round(lastLatencyMs / 2) : 0;
        return Math.min(CONFIG.armLeadMaxMs || 0, (CONFIG.armLeadMs || 0) + dyn);
    }

    function publicWait(campaignId) {
        const info = windows.get(campaignId);
        if (!info || info.hasPriority) return false;
        return info.endsAt - Date.now() > armLeadMs();
    }

    function readPriority(html, campaignId) {
        const found = html.match(/priorityWindowEndsAt[^0-9]{0,80}(\d{4}-\d{2}-\d{2}T[0-9:.+\-Z]+)/);
        if (!found) return;
        const endsAt = Date.parse(found[1]);
        const hasPriority = /hasPriorityAccess\\?":\s*true|hasPriorityAccess":true/.test(html);
        noteWindow(campaignId, endsAt, hasPriority, true);
    }

    function loadForm(campaignId) {
        if (formCache.has(campaignId)) return Promise.resolve(formCache.get(campaignId));
        const pending = formLoading.get(campaignId);
        if (pending) return pending;
        if (Date.now() < vercelPauseUntil) return Promise.resolve(null);
        if (Date.now() < (formMiss.get(campaignId) || 0)) return Promise.resolve(null);

        const domFields = extractDomForm(campaignId);
        if (domFields) return Promise.resolve(domFields);

        const job = fetchForm(campaignId);
        formLoading.set(campaignId, job);
        return job.finally(() => {
            if (formLoading.get(campaignId) === job) formLoading.delete(campaignId);
        });
    }

    async function fetchHtml(url) {
        const response = await fetch(url, {
            credentials: 'include',
            cache: 'no-store',
            priority: 'high'
        });
        if (response.status === 429 || response.status === 502 || response.status === 503) {
            noteVercelLimit();
            return null;
        }
        const html = await response.text();
        if (String(response.url || '').includes('/login') || /sign in to subsgigs/i.test(html)) {
            goLogin();
            return null;
        }
        return html;
    }

    function storeFormHtml(campaignId, html) {
        readPriority(html, campaignId);
        const form = findReserveForm(new DOMParser().parseFromString(html, 'text/html'), campaignId);
        if (!form) return null;
        return rememberForm(campaignId, fieldsFromForm(form));
    }

    async function fetchForm(campaignId, alsoList) {
        if (Date.now() < vercelPauseUntil) return null;
        try {
            const html = await fetchHtml(`${location.origin}/campaigns/${campaignId}`);
            if (html == null) return null;
            if (ENTERED_RE.test(html)) {
                markEntered(campaignId);
                return null;
            }
            let stored = storeFormHtml(campaignId, html);
            if (!stored && alsoList && Date.now() >= vercelPauseUntil) {
                const listHtml = await fetchHtml(`${location.origin}/campaigns`);
                if (listHtml) stored = storeFormHtml(campaignId, listHtml);
            }
            if (!stored) formMiss.set(campaignId, Date.now() + 15000);
            return stored;
        } catch (e) {
            formMiss.set(campaignId, Date.now() + 10000);
            return null;
        }
    }

    function listTree() {
        return ['', {
            children: ['(dashboard)', {
                children: ['campaigns', {
                    children: ['__PAGE__', {}, null, null, 0]
                }, null, null, 0]
            }, null, null, 4]
        }, null, null, 28];
    }

    function detailTree(campaignId) {
        return ['', {
            children: ['(dashboard)', {
                children: ['campaigns', {
                    children: [
                        ['campaignId', campaignId, 'd', null],
                        { children: ['__PAGE__', {}, null, null, 0] },
                        null,
                        null,
                        0
                    ]
                }, null, null, 0]
            }, null, null, 4]
        }, null, null, 28];
    }

    function routerTree(campaignId, detail) {
        if (seenTree) {
            let decoded = seenTree;
            try { decoded = decodeURIComponent(seenTree); } catch (e) {}
            const onThisCampaign = decoded.includes(campaignId);
            const onList = decoded.includes('__PAGE__') && !decoded.includes('campaignId');
            if (detail && onThisCampaign) return seenTree;
            if (!detail && onList) return seenTree;
        }
        return encodeURIComponent(JSON.stringify(detail ? detailTree(campaignId) : listTree()));
    }

    function currentDeployment() {
        if (seenDeployment) return seenDeployment;
        try {
            const attr = document.documentElement.getAttribute('data-dpl-id') || document.documentElement.getAttribute('data-deployment-id');
            if (attr) return attr;
            const node = document.querySelector('script[src*="dpl="],link[href*="dpl="]');
            const src = node ? (node.src || node.href || '') : '';
            const match = src.match(/[?&]dpl=([^&]+)/);
            if (match) return decodeURIComponent(match[1]);
        } catch (e) {}
        return 'dpl_5f6gV73Kh5kbPvV4XhttExE55TNC';
    }

    function notePageHeaders(headers) {
        if (!headers || typeof headers.forEach !== 'function') return;
        headers.forEach((value, key) => {
            const name = String(key || '').toLowerCase();
            if (name === 'next-router-state-tree' && value) seenTree = value;
            if (name === 'x-deployment-id' && value) seenDeployment = value;
            if (name === 'next-action' && value && value !== RELEASE_ACTION) liveAction = value;
        });
    }

    function pageWindow() {
        return typeof unsafeWindow === 'object' && unsafeWindow ? unsafeWindow : window;
    }

    function pageFetch(url, init) {
        const page = pageWindow();
        return page.fetch.call(page, url, init);
    }

    function hookPageFetch() {
        const page = pageWindow();
        if (!page.fetch || page.fetch.__sgSave) return;
        const original = page.fetch;
        const hooked = function (input, init) {
            try {
                const headers = new page.Headers(input && input.headers);
                if (init && init.headers) new page.Headers(init.headers).forEach((value, key) => headers.set(key, value));
                notePageHeaders(headers);
            } catch (e) {}
            return original.apply(this, arguments);
        };
        hooked.__sgSave = true;
        page.fetch = hooked;
    }

    function buildPacket(campaignId, detail) {
        const body = new (pageWindow().FormData)();
        if (detail) {
            body.append('_1_campaignId', campaignId);
            body.append('0', '[{},"$K1"]');
            return body;
        }
        if (!liveAction || !liveKey) return null;
        body.append('_1_$ACTION_REF_2', '');
        body.append('_1_$ACTION_2:0', JSON.stringify({ id: liveAction, bound: '$@1' }));
        body.append('_1_$ACTION_2:1', '[{}]');
        body.append('_1_$ACTION_KEY', liveKey);
        body.append('_1_campaignId', campaignId);
        body.append('0', '[{},"$K1"]');
        return body;
    }

    function savedText(response, text) {
        if (!response) return false;
        if (/"success":"Spot saved/i.test(text || '')) return true;
        if (response.headers.get('x-action-redirect') || response.headers.get('x-nextjs-redirect') || response.headers.get('location')) {
            return true;
        }
        return /spot saved|saved for|reservation confirmed|spot reserved|held for \d+ minute/i.test(text || '');
    }

    function noteVercelLimit() {
        if (Date.now() < vercelPauseUntil) return;
        const wait = vercelBackoffMs;
        vercelPauseUntil = Date.now() + wait;
        vercelBackoffMs = Math.min(vercelBackoffMs * 2, CONFIG.vercelWaitMaxMs);
        setHud(`PAUSED ${Math.ceil(wait / 1000)}s`);
        if (!vercelTold) {
            vercelTold = true;
        }
    }

    // ==========================================
    // 6b. KEEP TRYING WHILE THE SPOT IS OPEN
    // ==========================================
    // One timer per campaign. Stops when the spot is saved, full, closed,
    // skipped or unavailable, or when CONFIG.retrySteps runs out.

    const retries = new Map(); // campaign_id -> { since, timer }

    function clearRetry(campaignId) {
        const state = retries.get(campaignId);
        if (!state) return;
        clearTimeout(state.timer);
        retries.delete(campaignId);
        if (!retries.size && String(pendingHud).startsWith('RETRYING')) setHud('READY');
    }

    function scheduleRetry(campaignId) {
        const now = Date.now();
        const state = retries.get(campaignId) || { since: now, timer: 0 };
        if (state.timer) return;
        const step = CONFIG.retrySteps.find(item => now - state.since < item[0]);
        if (!step) {
            console.log(`[sg] giving up on ${campaignId} until it closes and reopens`);
            recatchArmed.delete(campaignId);
            clearRetry(campaignId);
            return;
        }
        const wait = Math.max(step[1], vercelPauseUntil - now + 40);
        state.timer = setTimeout(() => {
            state.timer = 0;
            runRetry(campaignId);
        }, wait);
        retries.set(campaignId, state);
        if (now >= vercelPauseUntil) setHud('RETRYING SAVE');
    }

    function runRetry(campaignId) {
        if (claimed.has(campaignId)) {
            // An earlier try did land; the reservation just showed up late.
            clearRetry(campaignId);
            notifySuccess(campaignId, claimedUntil.get(campaignId));
            return;
        }
        if (skipped(campaignId) || unavailable.has(campaignId) || holdingFull.has(campaignId)) {
            clearRetry(campaignId);
            return;
        }
        // Clearing the sent mark lets consider() fire again if the spot
        // flickers, or if saves are paused right now.
        sentThisOpen.delete(campaignId);
        if (!openIds.has(campaignId) && !recatchArmed.has(campaignId)) {
            clearRetry(campaignId);
            return;
        }
        pursue(campaignId);
        if (!pursuing.has(campaignId)) clearRetry(campaignId);
    }

    // The server's own words, for the logs. Repeats are logged once.
    const lastReply = new Map();

    function replyError(text) {
        const found = String(text || '').match(/"(?:error|message)":"((?:[^"\\]|\\.){1,300})"/);
        return found ? found[1] : '';
    }

    function logReply(campaignId, status, text) {
        const line = `HTTP ${status}: ${replyError(text) || replyClip(text) || 'empty reply'}`;
        if (lastReply.get(campaignId) === line) return;
        if (lastReply.size > 500) lastReply.clear();
        lastReply.set(campaignId, line);
        console.log(`[sg] save not confirmed ${campaignId} ${line}`);
    }

    // Confirm a save actually produced a live row in campaign_spot_reservations
    // before declaring a spot held. Polls a few times to ride out replication
    // lag right after the save POST. Never throws; a null (auth/network
    // unavailable) lookup is never treated as saved.
    async function verifyReservation(campaignId) {
        try {
            const me = userId();
            let path = `/rest/v1/campaign_spot_reservations?select=campaign_id,profile_id,expires_at,released_at&campaign_id=eq.${encodeURIComponent(campaignId)}&released_at=is.null`;
            if (me) path += `&profile_id=eq.${encodeURIComponent(me)}`;
            let reachable = false;
            const waits = [0, 450, 450];
            for (let attempt = 0; attempt < 3; attempt++) {
                if (waits[attempt]) await sleep(waits[attempt]);
                const rows = await supabaseGet(path);
                if (Array.isArray(rows)) {
                    reachable = true;
                    for (let i = 0; i < rows.length; i++) {
                        const row = rows[i];
                        const until = Date.parse(row && row.expires_at);
                        if (row && row.campaign_id === campaignId && !row.released_at &&
                            !(me && row.profile_id && row.profile_id !== me) &&
                            Number.isFinite(until) && until > Date.now()) {
                            return { verified: true, expiresAt: until, reachable: true };
                        }
                    }
                }
            }
            return { verified: false, expiresAt: null, reachable };
        } catch (e) {
            return { verified: false, expiresAt: null, reachable: false };
        }
    }

    // Wakes the site's server and refreshes the save form shortly before a
    // known opening, so the save itself does not pay for a cold start.
    const warmedFor = new Map(); // campaign_id -> opening time already warmed for

    function warmBefore(campaignId, opensAt) {
        if (warmedFor.get(campaignId) === opensAt || sessionPause) return;
        if (warmedFor.size > 500) warmedFor.clear();
        warmedFor.set(campaignId, opensAt);
        if (!claimed.has(campaignId)) {
            fetchForm(campaignId, false).catch(() => {});
            return;
        }
        // While you hold the spot its page offers Release, not Save, so only
        // wake the server and check whether you have entered.
        if (Date.now() < vercelPauseUntil) return;
        fetchHtml(`${location.origin}/campaigns/${campaignId}`).then(html => {
            if (html && ENTERED_RE.test(html)) markEntered(campaignId);
        }).catch(() => {});
    }

    // How a spot was noticed, for the timing line in the logs.
    const seenOpen = new Map(); // campaign_id -> { at, how }

    function noteSeen(campaignId, how) {
        if (!openIds.has(campaignId)) seenOpen.set(campaignId, { at: Date.now(), how });
    }

    function logTiming(campaignId, response, sentAt, replyMs) {
        const seen = seenOpen.get(campaignId);
        const before = seen ? `seen by ${seen.how}, sent ${sentAt - seen.at}ms later, ` : '';
        const server = response.headers.get('x-vercel-id') || '?';
        console.log(`[sg] timing ${campaignId}: ${before}reply in ${Math.round(replyMs)}ms, server ${server.split('::').slice(0, 2).join('>')}`);
    }

    async function saveOnce(campaignId) {
        if (sessionPause || isSnagPage() || isLoginPage() || publicWait(campaignId)) return 'wait';
        if (Date.now() < vercelPauseUntil) return 'wait';
        if (skipped(campaignId)) return 'full';
        if (claimed.has(campaignId) || unavailable.has(campaignId) || holdingFull.has(campaignId)) return 'full';

        extractDomForm(campaignId);
        if (publicWait(campaignId) || sessionPause || isSnagPage() || isLoginPage()) return 'wait';
        if (Date.now() < vercelPauseUntil) return 'rate';

        const detail = pageCampaignId() === campaignId;
        const action = liveAction;
        const body = buildPacket(campaignId, detail);
        if (!body) return 'noform';
        if (saveInflight.has(campaignId)) return 'wait';

        // FAST SAVE: start the capacity snapshot but do NOT await it.
        // It runs in parallel with the save POST below and is only
        // consumed afterwards by the countDropped() verification, so
        // the POST leaves a full round trip earlier than before.
        const beforePromise = spotsLeft(campaignId);
        if (publicWait(campaignId) || sessionPause || isSnagPage() || isLoginPage()) return 'wait';
        if (Date.now() < vercelPauseUntil) return 'rate';

        saveInflight.add(campaignId);
        const started = performance.now();
        const sentAt = Date.now();
        const postedPromise = pageFetch(detail ? `${location.origin}/campaigns/${campaignId}` : `${location.origin}/campaigns`, {
            method: 'POST',
            body,
            headers: {
                Accept: 'text/x-component',
                'next-action': action,
                'next-router-state-tree': routerTree(campaignId, detail),
                'x-deployment-id': currentDeployment()
            },
            credentials: 'include',
            redirect: 'follow',
            cache: 'no-store',
            priority: 'high',
            keepalive: true
        });
        signalSave(campaignId);
        setHud('SAVE SENT');

        try {
            const posted = await postedPromise;
            const text = await posted.text();
            logTiming(campaignId, posted, sentAt, performance.now() - started);
            const lower = text.toLowerCase();

            if (posted.status === 429 || posted.status === 502 || posted.status === 503 || /security checkpoint|too many requests/i.test(lower)) {
                noteVercelLimit();
                return 'rate';
            }

            if (String(posted.url || '').includes('/login') || lower.includes('sign in to subsgigs')) {
                goLogin();
                return 'login';
            }

            if (ENTERED_RE.test(text)) {
                markEntered(campaignId);
                return 'full';
            }

            if (posted.headers.get('x-nextjs-action-not-found') || /server action\b.{0,80}\bnot found|failed.to.find.server.action/i.test(text)) {
                liveAction = '';
                liveKey = '';
                formCache.delete(campaignId);
                return 'stale';
            }

            if (/spot is full|no spots left|campaign full|no remaining spots|entry limit/.test(lower)) {
                markFull(campaignId);
                renderHUD('SPOT FULL');
                return 'full';
            }

            const before = await beforePromise;
            if (!/"success":"Spot saved/i.test(text)) logReply(campaignId, posted.status, text);
            if (/"success":"Spot saved/i.test(text)) {
                const check = await verifyReservation(campaignId);
                if (check.verified) {
                    finishSaved(campaignId, started, check.expiresAt);
                    return 'saved';
                }
                formCache.delete(campaignId);
                warnOnce(campaignId, `SAVE NOT HELD: HTTP ${posted.status}; response said Spot saved but no active row found in campaign_spot_reservations${check.reachable ? '' : ' (reservation lookup unavailable)'}`);
                console.log(`[sg] SAVE NOT HELD ${campaignId} HTTP ${posted.status}: response said Spot saved but ${check.reachable ? 'no active row in campaign_spot_reservations' : 'reservation lookup unavailable'}`);
                setHud('NOT HELD');
                return 'retry';
            }

            const result = new DOMParser().parseFromString(text, 'text/html');
            const statusText = (result.querySelector('[role="status"]') || {}).textContent || '';
            const alertText = (result.querySelector('[role="alert"]') || {}).textContent || '';
            const verdict = `${statusText}\n${alertText}`.toLowerCase();

            if (/spot is full|no spots left|campaign full|no remaining|entry limit/.test(verdict)) {
                markFull(campaignId);
                renderHUD('SPOT FULL');
                return 'full';
            }

            if (alertText.trim()) {
                warnOnce(campaignId, `<b>⚠️ SAVE NOT ACCEPTED</b>\n\n<code>${campaignId}</code>\n${alertText.trim()}`);
                if (/wallet|not eligible|unavailable|verify|banned|application required/i.test(alertText)) {
                    unavailable.add(campaignId);
                    return 'full';
                }
            }

            // A rejection that waiting cannot fix: stop, do not keep asking.
            if (/wallet|not eligible|banned|application required/i.test(replyError(text))) {
                unavailable.add(campaignId);
                setHud('NOT ELIGIBLE');
                return 'full';
            }

            formCache.delete(campaignId);
            warnOnce(campaignId, `<b>⚠️ SAVE UNCONFIRMED</b>\n\n<code>${campaignId}</code>\nHTTP ${posted.status}. Spots before: ${before == null ? '?' : before}.\n<code>${replyClip(text) || 'empty reply'}</code>`);
            setHud('SAVE UNCONFIRMED');
            return 'retry';
        } catch (e) {
            console.log(`[sg] save request failed ${campaignId}: ${e && e.message}`);
            formCache.delete(campaignId);
            return 'retry';
        } finally {
            saveInflight.delete(campaignId);
        }
    }

    function finishSaved(campaignId, started, expiresAt) {
        clearRetry(campaignId);
        rememberClaimed(campaignId);
        if (Number.isFinite(expiresAt) && expiresAt > Date.now()) claimedUntil.set(campaignId, expiresAt);
        windows.delete(campaignId);
        holdingFull.delete(campaignId);
        fullSince.delete(campaignId);
        recatchArmed.delete(campaignId);
        vercelBackoffMs = CONFIG.vercelWaitMs;
        lastLatencyMs = performance.now() - started;
        lastLatency = lastLatencyMs.toFixed(2);
        gmSet('sg_last_latency_ms', String(Math.round(lastLatencyMs)));
        renderHUD('SPOT CLAIMED');
        notifySuccess(campaignId, expiresAt);
        setTimeout(() => {
            if (!sessionPause && !saveInflight.size && !pursuing.size) renderHUD('READY');
        }, 3000);
    }

    async function pursue(campaignId) {
        if (skipped(campaignId)) return;
        if (claimed.has(campaignId) || unavailable.has(campaignId) || holdingFull.has(campaignId)) return;
        if (sessionPause || isLoginPage() || isSnagPage() || publicWait(campaignId)) return;
        if (Date.now() < vercelPauseUntil) return;
        if (!openIds.has(campaignId) && !recatchArmed.has(campaignId)) return;

        if (sentThisOpen.has(campaignId)) return;
        if (pursuing.has(campaignId)) return;

        sentThisOpen.add(campaignId);
        pursuing.add(campaignId);
        try {
            const result = await saveOnce(campaignId);
            if (result === 'wait') {
                clearRetry(campaignId);
                sentThisOpen.delete(campaignId);
                return;
            }
            if (result === 'retry' || result === 'rate') scheduleRetry(campaignId);
            else if (result === 'stale' || result === 'noform') {
                // The site was updated: read the new save form, then go again.
                await fetchForm(campaignId, true);
                scheduleRetry(campaignId);
            } else clearRetry(campaignId);
        } finally {
            pursuing.delete(campaignId);
        }
    }

    function consider(campaignId) {
        if (!campaignId || !baselineReady || !reservationsReady || siteBlocked()) return;
        if (skipped(campaignId)) return;
        if (claimed.has(campaignId) || unavailable.has(campaignId) || holdingFull.has(campaignId)) return;
        const countdownVisible = windows.has(campaignId);
        if (!timingKnown.has(campaignId) && (!alreadyOpen.has(campaignId) || countdownVisible)) {
            if (!timingLoading.has(campaignId)) {
                learnTiming(campaignId).then(() => {
                    // If the optimistic shot below came back unconfirmed,
                    // release its sent mark so this properly-timed
                    // attempt can still fire at the real open.
                    if (optimisticTried.has(campaignId) && !retries.has(campaignId)) sentThisOpen.delete(campaignId);
                    // Now that the start time is known, wait for it instead
                    // of retrying early.
                    if (publicWait(campaignId)) {
                        clearRetry(campaignId);
                        sentThisOpen.delete(campaignId);
                    }
                    consider(campaignId);
                });
            }
            // OPTIMISTIC FIRE: no countdown is showing for this campaign,
            // so there is no visible priority window. Fire the first save
            // NOW, in parallel with the timing lookup, instead of losing
            // a round trip to it - on a small drop that lookup is the
            // race. If a window does exist, the server rejects the early
            // save and the post-lookup consider() above fires again at
            // the true open.
            if (!countdownVisible && !optimisticTried.has(campaignId) && openIds.has(campaignId)) {
                optimisticTried.add(campaignId);
                pursue(campaignId);
            }
            return;
        }
        if (alreadyOpen.has(campaignId)) {
            const info = windows.get(campaignId);
            const priorityNow = info && info.hasPriority;
            const due = info && !info.hasPriority && info.endsAt - Date.now() <= armLeadMs();
            if (!priorityNow && !due) return;
        }
        if (publicWait(campaignId) || sessionPause || isSnagPage() || isLoginPage()) return;
        if (!openIds.has(campaignId) || Date.now() < vercelPauseUntil) return;
        pursue(campaignId);
    }

    function markFull(campaignId) {
        lastFullVerdict.set(campaignId, Date.now());
        holdingFull.add(campaignId);
        fullSince.set(campaignId, Date.now());
        recatchArmed.delete(campaignId);
        sawEmpty.delete(campaignId);
        // SAVE-BACK: pre-warm the save form while waiting, so the retry
        // fires instantly when a spot frees instead of fetching then.
        if (!formCache.has(campaignId) && !formMiss.has(campaignId)) {
            fetchForm(campaignId, true).catch(() => {});
        }
        // SPEED: learn this campaign's timing NOW, while it sits full,
        // so when a spot releases, consider() can fire immediately
        // instead of paying a timing lookup at catch time.
        learnTiming(campaignId);
        warnOnce(campaignId, `<b>❌ SPOT FULL</b>\n\n<code>${campaignId}</code>\nWaiting until it opens again.`);
    }

    function settle() {
        const now = Date.now();
        holdingFull.forEach(id => {
            if (openIds.has(id)) return;
            const since = absentSince.get(id);
            if (since && now - since >= 1000) sawEmpty.add(id);
        });

        openIds.forEach(id => {
            if (!holdingFull.has(id) || !sawEmpty.has(id)) return;
            holdingFull.delete(id);
            sawEmpty.delete(id);
            fullSince.delete(id);
            sentThisOpen.delete(id);
            apiWarned.delete(id);
            notifiedActive.delete(id);
        });

        // SAVE-BACK TIMED RETRY: a spot can free up server-side (someone
        // else's 10-minute hold lapses) without campaign_capacity's
        // spots_left ever dropping to 0 first, so the sawEmpty path above
        // never arms and the campaign would stay blocked in holdingFull
        // until a reload. If capacity still shows spots and the campaign
        // has been full for CONFIG.fullRetryMs, clear the block and let
        // consider() fire a fresh save. A repeat 'full' verdict re-stamps
        // fullSince in markFull(), pacing retries to one save POST per
        // fullRetryMs per campaign. apiWarned / notifiedActive are kept
        // on purpose: this is the same full event, so no repeat alerts.
        openIds.forEach(id => {
            if (!holdingFull.has(id)) return;
            const since = fullSince.get(id);
            if (since == null || now - since < (CONFIG.fullRetryMs || 2000)) return;
            holdingFull.delete(id);
            sawEmpty.delete(id);
            fullSince.delete(id);
            sentThisOpen.delete(id);
        });

        [...sentThisOpen].forEach(id => {
            if (openIds.has(id) || holdingFull.has(id)) return;
            const since = absentSince.get(id);
            if (since && now - since >= CONFIG.absentMs) {
                sentThisOpen.delete(id);
                absentSince.delete(id);
            }
        });

        [...alreadyOpen].forEach(id => {
            if (claimed.has(id) || openIds.has(id)) return;
            const since = absentSince.get(id);
            if (since && now - since >= CONFIG.absentMs) alreadyOpen.delete(id);
        });
    }

    function rememberPresence(id, isOpen) {
        if (!id) return;
        if (isOpen) {
            openIds.add(id);
            absentSince.delete(id);
        } else {
            if (openIds.has(id) && !absentSince.has(id)) absentSince.set(id, Date.now());
            openIds.delete(id);
        }
    }

    function applyOpenSet(next) {
        const now = Date.now();
        openIds.forEach(id => {
            if (!next.has(id) && !absentSince.has(id)) absentSince.set(id, now);
        });
        next.forEach(id => absentSince.delete(id));
        openIds = next;
    }

    // Spots the bot is deliberately leaving alone, kept across restarts. After
    // a restart, an open spot missing from this list opened (or was still
    // being chased) while the browser was away, so it is treated as new.
    const OPEN_SEEN_KEY = 'sg_open_seen';
    let openSeenSavedAt = 0;

    function saveOpenSeen() {
        const now = Date.now();
        if (now - openSeenSavedAt < 2000) return;
        openSeenSavedAt = now;
        const ids = [...openIds].filter(id => alreadyOpen.has(id) || skipped(id) || unavailable.has(id));
        gmSet(OPEN_SEEN_KEY, JSON.stringify({ at: now, ids }));
    }

    function loadOpenSeen() {
        try {
            const seen = JSON.parse(gmGet(OPEN_SEEN_KEY, 'null'));
            if (seen && Array.isArray(seen.ids) && Date.now() - seen.at < CONFIG.openSeenMaxMs) return new Set(seen.ids);
        } catch (e) {}
        return null;
    }

    function takeBaseline(next) {
        baselineReady = true;
        const seen = loadOpenSeen();
        next.forEach(id => {
            if (seen && !seen.has(id)) arrivedLive.add(id);
            if (!arrivedLive.has(id)) alreadyOpen.add(id);
        });
        const fresh = [];
        arrivedLive.forEach(id => {
            if (next.has(id) && !alreadyOpen.has(id)) fresh.push(id);
        });
        arrivedLive.clear();
        return fresh;
    }

    // ==========================================
    // 7. SUPABASE WATCH
    // ==========================================

    function spotsLeft(campaignId) {
        const url = `${CONFIG.supabaseUrl}/rest/v1/campaign_capacity?select=spots_left&campaign_id=eq.${campaignId}`;
        return fetch(url, {
            cache: 'no-store',
            headers: {
                apikey: CONFIG.supabaseKey,
                Authorization: `Bearer ${CONFIG.supabaseKey}`,
                Accept: 'application/json'
            }
        }).then(async response => {
            if (!response.ok) return null;
            const rows = await response.json();
            if (!Array.isArray(rows) || !rows.length) return 0;
            const count = Number(rows[0].spots_left);
            return Number.isFinite(count) ? count : null;
        }).catch(() => null);
    }

    async function countDropped(campaignId, before) {
        if (before == null) return false;
        for (let attempt = 0; attempt < 3; attempt++) {
            const now = await spotsLeft(campaignId);
            if (now != null && now < before) return true;
            if (attempt < 2) await sleep(300);
        }
        return false;
    }

    function replyClip(text) {
        return String(text || '').replace(/<[^>]+>/g, ' ').replace(/\s+/g, ' ').trim().slice(0, 180);
    }

    function fetchOpenSpots(timeoutMs) {
        const url = `${CONFIG.supabaseUrl}/rest/v1/campaign_capacity?select=campaign_id,spots_left&spots_left=gt.0`;
        const ctrl = timeoutMs ? new AbortController() : null;
        const timer = ctrl ? setTimeout(() => ctrl.abort(), timeoutMs) : null;
        const opts = {
            cache: 'no-store',
            headers: {
                apikey: CONFIG.supabaseKey,
                Authorization: `Bearer ${CONFIG.supabaseKey}`,
                Accept: 'application/json'
            }
        };
        if (ctrl) opts.signal = ctrl.signal;
        return fetch(url, opts).then(async response => {
            if (!response.ok) return null;
            const rows = await response.json();
            return Array.isArray(rows) ? rows : null;
        }).catch(() => null).finally(() => {
            if (timer) clearTimeout(timer);
        });
    }

    let pollCount = 0;
    let pollTotalMs = 0;

    function notePoll(ms) {
        pollCount += 1;
        if (pollCount > 60) return;
        pollTotalMs += ms;
        if (pollCount === 60) console.log(`[sg] spot check takes ${Math.round(pollTotalMs / 60)}ms on average, every ${CONFIG.capacityPollMs}ms`);
    }

    async function pollCapacity() {
        if (capacityInflight >= CONFIG.capacityMaxInflight || isLoginPage()) return;
        capacityInflight++;
        const seq = ++capacitySeq;
        const pollStarted = Date.now();
        try {
            const rows = await fetchOpenSpots(CONFIG.capacityFetchTimeoutMs);
            if (!rows) return;
            // Out-of-order reply: a newer poll already applied fresher data.
            if (seq < capacityAppliedSeq) return;
            capacityAppliedSeq = seq;
            capacityOkAt = Date.now();
            spotCounts.clear();
            rows.forEach(row => {
                const n = Number(row && row.spots_left);
                if (row && row.campaign_id && n > 0) spotCounts.set(row.campaign_id, n);
            });
            const next = new Set(rows.map(row => row && row.campaign_id).filter(Boolean));
            next.forEach(id => noteSeen(id, 'poll'));
            notePoll(Date.now() - pollStarted);
            applyOpenSet(next);
            settle();
            const first = !baselineReady;
            const fresh = first ? takeBaseline(next) : null;
            saveOpenSeen();
            if (sessionPause || isSnagPage() || Date.now() < vercelPauseUntil) return;
            if (first) {
                fresh.forEach(id => consider(id));
                return;
            }
            openIds.forEach(id => consider(id));
            recatchArmed.forEach(id => {
                if (claimed.has(id) || holdingFull.has(id) || pursuing.has(id) || retries.has(id)) return;
                sentThisOpen.delete(id);
                pursue(id);
            });
        } catch (e) {
        } finally {
            capacityInflight--;
        }
    }

    function initRealtime() {
        const generation = ++wsGeneration;
        if (heartbeatTimer) {
            clearInterval(heartbeatTimer);
            heartbeatTimer = 0;
        }
        if (realtimeSocket) {
            try {
                realtimeSocket.onclose = null;
                realtimeSocket.close();
            } catch (e) {}
        }

        const wsUrl = `wss://${CONFIG.supabaseUrl.replace(/^https?:\/\//, '')}/realtime/v1/websocket?apikey=${CONFIG.supabaseKey}&vsn=1.0.0`;
        try {
            realtimeSocket = new WebSocket(wsUrl);
            window.__sgWs = realtimeSocket;

            realtimeSocket.onopen = () => {
                if (generation !== wsGeneration) return;
                setHud('WATCHING');
                realtimeSocket.send(JSON.stringify({
                    topic: 'realtime:public:campaign_capacity',
                    event: 'phx_join',
                    payload: {
                        config: {
                            postgres_changes: [
                                { event: 'UPDATE', schema: 'public', table: 'campaign_capacity' },
                                { event: 'INSERT', schema: 'public', table: 'campaign_capacity' }
                            ]
                        }
                    },
                    ref: '1'
                }));
                heartbeatTimer = setInterval(() => {
                    if (generation !== wsGeneration) return;
                    if (realtimeSocket && realtimeSocket.readyState === WebSocket.OPEN) {
                        realtimeSocket.send(JSON.stringify({
                            topic: 'phoenix',
                            event: 'heartbeat',
                            payload: {},
                            ref: 'hb'
                        }));
                    }
                }, 30000);
            };

            realtimeSocket.onmessage = event => {
                if (generation !== wsGeneration) return;
                try {
                    const data = JSON.parse(event.data);
                    if (data.event === 'system' || (data.event === 'phx_reply' && data.ref === '1')) {
                        console.log(`[sg] live updates: ${replyClip(JSON.stringify(data.payload))}`);
                    }
                    if (data.event !== 'postgres_changes' || !data.payload || !data.payload.data) return;
                    const change = data.payload.data;
                    const record = change.record;
                    if (!record || !record.campaign_id) return;
                    const spots = Number(record.spots_left);
                    if (spots > 0) {
                        const lag = Date.now() - Date.parse(change.commit_timestamp);
                        noteSeen(record.campaign_id, Number.isFinite(lag) ? `live update (${lag}ms after it opened)` : 'live update');
                    }
                    rememberPresence(record.campaign_id, spots > 0);
                    settle();
                    if (!(spots > 0)) return;
                    if (!baselineReady) {
                        if (String(change.type || '').toUpperCase() === 'INSERT') arrivedLive.add(record.campaign_id);
                        return;
                    }
                    consider(record.campaign_id);
                } catch (e) {}
            };

            realtimeSocket.onerror = () => {
                if (generation === wsGeneration) setHud('WS ERROR');
            };

            realtimeSocket.onclose = () => {
                if (generation !== wsGeneration) return;
                setHud('WS CLOSED');
                setTimeout(() => {
                    if (generation === wsGeneration) initRealtime();
                }, 1000);
            };
        } catch (e) {
            setHud('WS INIT FAILED');
        }
    }

    function harvest() {
        if (!document.querySelectorAll || isLoginPage()) return;
        const cards = document.querySelectorAll(CARD_SELECTOR);
        for (let i = 0; i < cards.length; i++) {
            const id = getCampaignId(cards[i]);
            if (!id) continue;
            const text = cards[i].innerText || '';
            if (ENTERED_RE.test(text)) {
                markEntered(id);
                continue;
            }
            if (!formCache.has(id)) extractDomForm(id);
            const match = text.match(/open to everyone in (\d+) seconds/i);
            if (match) {
                noteWindow(id, Date.now() + Number(match[1]) * 1000, false, false);
                learnTiming(id);
            }
        }

        const here = pageCampaignId();
        if (here && document.documentElement) readPriority(document.documentElement.innerHTML, here);
        const pageText = document.body && document.body.innerText || '';
        if (here && ENTERED_RE.test(pageText)) markEntered(here);
        const pageMatch = pageText.match(/open to everyone in (\d+) seconds/i);
        if (here && pageMatch) {
            noteWindow(here, Date.now() + Number(pageMatch[1]) * 1000, false, false);
            learnTiming(here);
        }
    }

    function armTick() {
        settle();
        releaseExpiredHolds();
        const now = Date.now();
        let soonest = null;
        let waitingSpot = false;

        windows.forEach((info, campaignId) => {
            if (skipped(campaignId)) return;
            if (claimed.has(campaignId) || unavailable.has(campaignId) || holdingFull.has(campaignId)) return;
            if (info.hasPriority) {
                if (openIds.has(campaignId)) consider(campaignId);
                return;
            }
            const left = info.endsAt - now;
            if (left > armLeadMs()) {
                if (left <= CONFIG.warmAheadMs) warmBefore(campaignId, info.endsAt);
                if (soonest == null || left < soonest) soonest = left;
                return;
            }
            if (openIds.has(campaignId)) consider(campaignId);
            else waitingSpot = true;
        });

        if (saveInflight.size || pursuing.size) return;

        if (now < vercelPauseUntil || siteBlocked()) {
            if (siteBlocked() && now >= vercelPauseUntil) noteVercelLimit();
            const left = Math.max(0, vercelPauseUntil - now);
            showArmLabel(`PAUSED ${Math.ceil(left / 1000)}s`);
            return;
        }
        if (soonest != null && !sessionPause) {
            showArmLabel(`ARMED ${Math.max(0, Math.ceil(soonest / 1000))}s`);
            return;
        }
        if (waitingSpot && !sessionPause) {
            showArmLabel('WAITING FOR SPOT');
            return;
        }
        const holdLeft = nextHoldLeft(now);
        if (holdLeft != null && !sessionPause) {
            showArmLabel(`HOLD ${formatLeft(holdLeft)}`);
            return;
        }
        if (lastArmLabel && !sessionPause) showArmLabel('READY');
    }

    function maintenance() {
        try {
            if (unavailable.size > 1000) unavailable.clear();
            if (notifiedActive.size > 1000) notifiedActive.clear();
            if (notifiedPriority.size > 1000) notifiedPriority.clear();
            if (apiWarned.size > 1000) apiWarned.clear();
            if (alertLastSent.size > 1000) alertLastSent.clear();
            if (lastFullVerdict.size > 1000) lastFullVerdict.clear();
            if (alertNextCheck.size > 1000) alertNextCheck.clear();
        } catch (e) {}
    }

    // ==========================================
    // 7c. SAFE TESTS
    // ==========================================

    function formatLeft(ms) {
        if (ms == null) return 'no session cookie';
        const sign = ms < 0 ? '-' : '';
        const abs = Math.abs(ms);
        const min = Math.floor(abs / 60000);
        const sec = Math.floor((abs % 60000) / 1000);
        return `${sign}${min}m ${sec}s`;
    }

    function countSaveButtons() {
        let count = 0;
        if (!document.querySelectorAll) return 0;
        document.querySelectorAll(CARD_SELECTOR).forEach(card => {
            card.querySelectorAll('button, input[type="submit"], a, [role="button"]').forEach(control => {
                const label = (
                    control.innerText ||
                    control.value ||
                    control.getAttribute('aria-label') ||
                    ''
                ).trim().toLowerCase();
                if (/\b(save spot|save|claim spot|claim|saving)\b/.test(label)) count += 1;
            });
        });
        return count;
    }

    function snagPlan() {
        const session = readSession();
        const left = expiryLeft(session);
        if (session && left > CONFIG.dangerBelowMs) return 'Click Try again once. Stay logged in.';
        if (!gmGet('sg_auto', 1)) return 'Auto login is paused.';
        const creds = savedLogin();
        if (!creds.username || !creds.password) return 'Ask you to save a login.';
        if (Number(gmGet('sg_login_fails', 0)) >= 3) return 'Stop. The saved login already failed 3 times.';
        if (session && session.refresh_token && Number(gmGet('sg_rotate_fails', 0)) < 2) {
            return 'Renew the token once. Open the login page only if that fails.';
        }
        return `Open /login and submit @${creds.username}.`;
    }

    function runSafeTests() {
        const session = readSession();
        const left = expiryLeft(session);
        const creds = savedLogin();
        const cards = document.querySelectorAll ? document.querySelectorAll(CARD_SELECTOR).length : 0;
        const buttons = countSaveButtons();
        let chime = 'played';
        try { playSuccessChime(); }
        catch (e) { chime = 'blocked'; }

        try {
            if (typeof GM_notification === 'function') {
                GM_notification({
                    title: 'SubsGigs test',
                    text: 'Desktop notification works.',
                    timeout: 3000
                });
            }
        } catch (e) {}

        const lines = [
            'Safe test. No spot was saved and the login was not changed.',
            '',
            `Session: ${formatLeft(left)}`,
            `Saved username: ${creds.username ? '@' + creds.username : 'not saved'}`,
            `Password stored: ${creds.password ? 'yes' : 'no'}`,
            `Auto login: ${gmGet('sg_auto', 1) ? 'on' : 'paused'}`,
            `Cards on this page: ${cards}`,
            `Save buttons visible: ${buttons}`,
            `Forms already read: ${formCache.size}`,
            `Campaigns skipped as already entered: ${entered.size}`,
            `If the snag screen showed up: ${snagPlan()}`,
            `Chime: ${chime}. If you heard nothing, click the page once, then run the test again.`
        ];

        setHud('SAFE TEST');
        fetchOpenSpots().then(rows => {
            const ids = (Array.isArray(rows) ? rows : []).map(row => row.campaign_id).filter(Boolean);
            lines.push(`Open spots from API: ${ids.length}`);
            if (ids.length) lines.push(ids.slice(0, 5).join('\n'));
            lines.push('This test did not save any of them.');
            alert(lines.join('\n'));
        });
    }

    // ==========================================
    // 7d. SPOT ALERTS
    // ==========================================
    // The only alert the runner sends to Telegram besides "Spot saved".
    // One alert per campaign each time it opens up, and only when ALL of
    // these are true:
    //   - campaign_capacity lists it with spots_left > 0 in a fresh poll,
    //     and a direct re-read just before sending still says so
    //   - it is live for this account: past live_at, and not inside a
    //     priority window you have no access to
    //   - the server has not just told the bot it is full
    //   - it is not already entered, release-blocked, held by you or
    //     marked unavailable
    //   - it has stayed open for CONFIG.alertSettleMs, which skips blips
    //     and lets the bot's own save land first

    function alertNote(campaignId) {
        if (sessionPause) return 'Bot is paused (login). Grab it yourself.';
        if (Date.now() < vercelPauseUntil) return 'Bot is rate-limited by Vercel. Grab it yourself.';
        const info = windows.get(campaignId);
        if (alreadyOpen.has(campaignId) && !(info && info.hasPriority)) {
            return 'It was already open, so the bot will not auto-save it.';
        }
        return '';
    }

    // { ok: true }  live for this account right now
    // { ok: false, retryAt } not yet (before live_at, or priority-only window)
    async function liveStatus(campaignId) {
        const now = Date.now();
        const rows = await supabaseGet(`/rest/v1/campaigns?select=live_at,priority_access_window_seconds&id=eq.${campaignId}&limit=1`);
        if (rows && rows[0]) {
            const liveAt = Date.parse(rows[0].live_at);
            const seconds = Number(rows[0].priority_access_window_seconds) || 0;
            if (Number.isFinite(liveAt)) {
                if (liveAt > now) return { ok: false, retryAt: liveAt };
                const publicAt = liveAt + seconds * 1000;
                if (seconds > 0 && publicAt > now && !userHasPriority) return { ok: false, retryAt: publicAt };
                return { ok: true, known: true };
            }
        }
        // Lookup failed: fall back to the countdown the page shows.
        const countdown = windows.get(campaignId);
        if (countdown && !countdown.hasPriority && countdown.endsAt > now) {
            return { ok: false, retryAt: countdown.endsAt };
        }
        return { ok: true, known: false };
    }

    async function verifyAndAlert(campaignId) {
        if (window.__sgSpotsAvailableAlerts === false) return;
        alertChecking.add(campaignId);
        try {
            const left = await spotsLeft(campaignId);
            if (!(left > 0)) {
                alertNextCheck.set(campaignId, Date.now() + CONFIG.alertRecheckMs);
                return;
            }
            const live = await liveStatus(campaignId);
            if (!live.ok) {
                const t = Date.now();
                alertNextCheck.set(campaignId, Math.max(t + 500, Math.min(live.retryAt + 100, t + 30000)));
                return;
            }

            // State may have moved while the reads were in flight.
            const now = Date.now();
            if (alertSentThisOpen.has(campaignId) || !spotCounts.has(campaignId)) return;
            if (skipped(campaignId) || claimed.has(campaignId) || unavailable.has(campaignId) || holdingFull.has(campaignId)) return;
            if (now - (lastFullVerdict.get(campaignId) || 0) < CONFIG.alertFullQuietMs) return;

            alertSentThisOpen.add(campaignId);
            alertLastSent.set(campaignId, now);
            const lines = [`${location.origin}/campaigns/${campaignId}`];
            const note = alertNote(campaignId);
            if (note) lines.push(note);
            if (!live.known && !alertLiveUnknownLogged) {
                alertLiveUnknownLogged = true;
                console.log('[sg] live_at lookup unavailable, alerting on capacity + page countdown only');
            }
            console.log(`[sg] spot alert ${campaignId} spots=${left} live=${live.known ? 'checked' : 'unverified'}`);
            desktopNotice(`Spots available: ${left}`, lines.join('\n'));
        } catch (e) {
        } finally {
            alertChecking.delete(campaignId);
        }
    }

    function alertTick() {
        try {
            const now = Date.now();
            if (!baselineReady || !reservationsReady) return;
            if (now - capacityOkAt > CONFIG.alertFreshMs) return; // capacity feed is stale

            // How long has each campaign had spots?
            spotCounts.forEach((n, id) => {
                alertGoneSince.delete(id);
                if (!alertOpenSince.has(id)) alertOpenSince.set(id, now);
            });
            [...alertOpenSince.keys()].forEach(id => {
                if (spotCounts.has(id)) return;
                const since = alertGoneSince.get(id);
                if (since == null) {
                    alertGoneSince.set(id, now);
                    return;
                }
                if (now - since >= CONFIG.absentMs) {
                    // Closed long enough that the next opening is a new one.
                    alertOpenSince.delete(id);
                    alertGoneSince.delete(id);
                    alertSentThisOpen.delete(id);
                    alertNextCheck.delete(id);
                }
            });

            spotCounts.forEach((n, id) => {
                if (alertChecking.has(id) || alertSentThisOpen.has(id)) return;
                if (skipped(id) || claimed.has(id) || unavailable.has(id) || holdingFull.has(id)) return;
                if (saveInflight.has(id) || pursuing.has(id)) return;
                if (now - alertOpenSince.get(id) < CONFIG.alertSettleMs) return;
                if (now - (lastFullVerdict.get(id) || 0) < CONFIG.alertFullQuietMs) return;
                if (now - (alertLastSent.get(id) || 0) < CONFIG.alertCooldownMs) return;
                if (now < (alertNextCheck.get(id) || 0)) return;
                verifyAndAlert(id);
            });
        } catch (e) {}
    }

    // ==========================================
    // 8. INIT
    // ==========================================

    try {
        if (typeof GM_registerMenuCommand === 'function') {
            GM_registerMenuCommand('Run safe tests', () => runSafeTests());

            GM_registerMenuCommand('Save SubsGigs login', () => {
                const username = prompt('X username', gmGet('sg_user', ''));
                if (!username) return;
                const password = prompt('SubsGigs password. Stored in Tampermonkey only.');
                if (!password) return;
                gmSet('sg_user', username.trim().replace(/^@/, ''));
                gmSet('sg_pass', password);
                gmSet('sg_login_fails', 0);
                gmSet('sg_auto', 1);
                alert('Saved. Auto login is on.');
            });

            GM_registerMenuCommand('Forget saved login', () => {
                gmSet('sg_user', '');
                gmSet('sg_pass', '');
                gmSet('sg_login_fails', 0);
                alert('Saved login removed.');
            });

            GM_registerMenuCommand('Pause or resume auto login', () => {
                const next = gmGet('sg_auto', 1) ? 0 : 1;
                gmSet('sg_auto', next);
                alert(next ? 'Auto login is on.' : 'Auto login is paused. The script will not sign you back in.');
            });


            GM_registerMenuCommand('Test audio chime', () => playSuccessChime());

            GM_registerMenuCommand('Forget entered campaigns', () => {
                entered.clear();
                gmSet(ENTERED_KEY, '[]');
                alert('Entered list cleared.');
            });

            GM_registerMenuCommand('Forget released-twice campaigns', () => {
                blocked.clear();
                releaseCounts = {};
                gmSet(BLOCKED_KEY, '[]');
                saveReleaseCounts();
                alert('Release limit cleared. The bot can save spots on those campaigns again.');
            });

            GM_registerMenuCommand('Clear script memory', () => {
                claimed.clear();
                claimedUntil.clear();
                gmSet(SELF_SAVED_KEY, '[]');
                gmSet('sg_claimed', '[]');
                alreadyOpen.clear();
                arrivedLive.clear();
                if (openIds.size) openIds.forEach(id => alreadyOpen.add(id));
                else baselineReady = false;
                unavailable.clear();
                holdingFull.clear();
                sawEmpty.clear();
                fullSince.clear();
                recatchArmed.clear();
                optimisticTried.clear();
                notifiedActive.clear();
                notifiedPriority.clear();
                sentThisOpen.clear();
                apiWarned.clear();
                formCache.clear();
                formMiss.clear();
                alertSentThisOpen.clear();
                alertLastSent.clear();
                alertNextCheck.clear();
                lastFullVerdict.clear();
                if (!sessionPause) renderHUD('MEMORY CLEARED');
                syncReservations();
                alert('Memory cleared. The badge follows the site release time again.');
            });
        }
    } catch (e) {}

    window.addEventListener('click', () => {
        if (!audioCtx) {
            const AudioContextClass = window.AudioContext || window.webkitAudioContext;
            if (AudioContextClass) audioCtx = new AudioContextClass();
        }
        if (audioCtx && audioCtx.state === 'suspended') audioCtx.resume();
    }, { once: true });

    function preconnect(href) {
        try {
            if (!document.head) return;
            const link = document.createElement('link');
            link.rel = 'preconnect';
            link.href = href;
            link.crossOrigin = 'anonymous';
            document.head.appendChild(link);
        } catch (e) {}
    }

    // Fixed cadence: START a capacity poll every capacityPollMs no matter how
    // long earlier ones take. pollCapacity() itself caps how many run at once
    // (capacityMaxInflight) and skips the tick when the cap is reached.
    function capacityLoop() {
        pollCapacity();
        setInterval(pollCapacity, CONFIG.capacityPollMs);
    }

    async function boot() {
        loadClaimed();
        loadEntered();
        loadReleaseLimit();
        createHUD();
        preconnect(CONFIG.supabaseUrl);
        evaluateSession();
        await syncProfile();
        await syncReservations();
        harvest();
        initRealtime();
        capacityLoop();

        setInterval(harvest, CONFIG.harvestMs);
        setInterval(syncReservations, 2000);
        setInterval(maintenance, CONFIG.maintenanceInterval);
        setInterval(evaluateSession, 20000);
        setInterval(watchPage, 500);
        setInterval(armTick, CONFIG.armTickMs);
        setInterval(alertTick, CONFIG.alertTickMs);
    }

    hookPageFetch();
    evaluateSession();

    if (document.readyState === 'loading') {
        document.addEventListener('DOMContentLoaded', boot, { once: true });
    } else {
        boot();
    }
})();
