"use strict";
/* Parkbegleiter: Karte, Wegsuche, Live-Daten und Vorschlaege. Daten: data.js (window.PARK) */
const P = window.PARK, $ = s => document.querySelector(s);
const API = "https://api.themeparks.wiki/v1/entity/639738d3-9574-4f60-ab5b-4c392901320b/";
const NEAR_MIN = 5;          // bis zu so vielen Gehminuten gilt eine Attraktion als fusslaeufig
const VL_BUFFER = 5;         // so viele Minuten vor Ende des VirtualLine-Fensters am Eingang sein
const VL_STAY = 15;          // angenommene Dauer an der Attraktion mit VirtualLine: Restwartezeit und Fahrt
const RIDE_MIN = 6;          // angenommene Dauer einer Fahrt inkl. Ein- und Ausstieg
const NO_LIVE_WAIT = 5;      // angenommene Wartezeit, wenn es keine Live-Daten gibt
const SHOW_BUFFER = 8;       // so viele Minuten vor Showbeginn am Ort sein
const PACE = { slow: .9, normal: 1.15, fast: 1.4 }; // Meter pro Sekunde
const ART = { A: "Achterbahn", I: "Themenfahrt", W: "Wasserfahrt", F: "Fahrgeschäft", K: "Kinder & Spielen", X: "Winter-Extra" };
const RIDE = Object.fromEntries(P.rides.map(r => [r.id, r]));
const esc = s => String(s).replace(/[&<>"]/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));

/* ---------- Zustand ---------- */
const DEF = { log: {}, runs: {}, nx: {}, ord: null, rest: [], tday: "", vl: {}, hide: {}, wish: {}, done: {}, plan: {}, man: null, gps: false, brk: null, set: { pace: "normal", prefer: "train", ep: true, pb: true, mb: true, hotel: false, w_ep: null, w_pb: null, w_mb: null, kid: 0, ageA: 0, ageB: 0, theme: "auto", rails: true, areas: true, only: false, demo: false } };
const load = (k, d) => { try { return JSON.parse(localStorage.getItem(k)) ?? d; } catch { return d; } };
const store = (k, v) => { try { localStorage.setItem(k, JSON.stringify(v)); } catch { /* privater Modus */ } };
const S = { ...DEF, ...load("pb-state", {}) }; S.set = { ...DEF.set, ...S.set };
if (!S.v) { S.set.prefer = S.set.prefer === "fast" ? "fast" : "train"; S.v = 2; } // neue Stufe "So oft es geht" ist Standard
for (const k in S.plan) if (!Array.isArray(S.plan[k])) S.plan[k] = [S.plan[k]]; // aelterer Stand: eine Uhrzeit je Show
const save = () => store("pb-state", S);
/* Gefahrenes: S.runs[id] = Uhrzeiten aller Fahrten. "Erledigt" zaehlt eine Fahrt dazu und nimmt den Stern weg, ein neuer Stern plant die naechste. S.done gibt es nur fuer Lokale */
const runs = id => S.runs[id] || [], isDone = id => runs(id).length > 0 && !S.wish[id] && !vlOf(id);
const snapshot = (...ks) => { const o = JSON.parse(JSON.stringify(Object.fromEntries(ks.map(k => [k, S[k]])))); return () => { Object.assign(S, o); save(); update(); }; };
for (const id in S.done) if (RIDE[id]) { S.runs[id] ||= [S.done[id]]; delete S.done[id]; delete S.wish[id]; } // Stand bis pb-19: Haken an der Attraktion
delete S.left; if (S.ord) S.ord = S.ord.filter(k => !k.includes("#"));
/* true: vor dem Zeitraum der VirtualLine gefahren, Reservierung und Stern bleiben */
function rode(id) {
  const v = vlOf(id), m = minNow(), keep = !!v && m < v.am - VL_BUFFER; S.runs[id] = [...runs(id), hm(m)]; logPut({ k: "ride", id, m }); if (keep) return true;
  delete S.vl[id]; delete S.wish[id]; if (S.ord) { S.ord = S.ord.filter(k => k !== id); if (!S.ord.some(k => RIDE[k])) S.ord = null; } return false; // neuer Stern kommt wieder hinten dran
}
function unrode(id) { const x = runs(id).slice(0, -1); if (x.length) S.runs[id] = x; else delete S.runs[id]; logDrop(id); }
let live = load("pb-live", null), sched = load("pb-sched", null), netOk = true;
let rodeAt = 0, searching = false, trail = [], inSheet = false, tab = "now", view = null, filter = "all", query = "", sort = "near", gps = null, gpsErr = "", pick = false, routeMode = "best";

/* ---------- Zeit (immer Ortszeit des Parks) ---------- */
const t0 = Date.now();
const fmtP = new Intl.DateTimeFormat("sv-SE", { timeZone: "Europe/Berlin", dateStyle: "short", timeStyle: "short" });
const real = () => { const [d, t] = fmtP.format(Date.now()).split(" "); return { d, m: mins(t) }; };
const mins = t => +t.slice(0, 2) * 60 + +t.slice(3, 5);
const hm = m => { m = Math.round(m); return String(Math.floor(m / 60) % 24).padStart(2, "0") + ":" + String(m % 60).padStart(2, "0"); };
const now = () => S.set.demo ? { d: real().d, m: 13 * 60 + (Date.now() - t0) / 60000 } : real();
const berlin = iso => { const [d, t] = fmtP.format(new Date(iso)).split(" "); return { d, m: mins(t) }; };
function hours(day = now().d, early = S.set.hotel) {
  if (S.set.demo) return { o: 660, c: 1140 };
  const x = (sched?.schedule || []).filter(s => s.date === day), n = x.find(s => s.type === "OPERATING"), h = x.find(s => s.type === "EXTRA_HOURS");
  if (!n) return null;
  return { o: Math.min(berlin(n.openingTime).m, early && h ? berlin(h.openingTime).m : 1e9), c: berlin(n.closingTime).m };
}
const isOpen = () => { const h = hours(), m = now().m; return h ? m >= h.o && m < h.c : m >= 660 && m < 1140; };

/* ---------- Live-Daten ---------- */
let L = {};
const index = () => { L = Object.fromEntries((live?.data || []).map(x => [x.id, x])); };
index();
const age = () => live ? (Date.now() - live.at) / 60000 : Infinity;
async function getJson(path) {
  const r = await fetch(API + path, { signal: AbortSignal.timeout(15000) });
  if (!r.ok) throw new Error(r.status);
  return r.json();
}
/* Wartezeiten von heute je Stunde: Verlauf von themeparks.wiki (haengt bis zu einer Stunde nach), Luecken fuellen die selbst gesehenen Live-Werte.
   DAY = { d, at: letzter Abruf, h: { id: { Stunde: Min } }, o: { id: { Stunde: [Summe, Anzahl] } } } */
let DAY = JSON.parse(localStorage.getItem("pb-day") || "null"), dayTry = 0;
const dayNow = () => DAY?.d === real().d ? DAY : (DAY = { d: real().d, at: 0, h: {}, o: {} });
function seeLive() {
  const D = dayNow(), H = Math.floor(real().m / 60);
  for (const r of P.rides) { const l = L[r.id]; if (l?.s === "OPERATING" && l.w != null) { const o = (D.o[r.id] ||= {})[H] ||= [0, 0]; o[0] += l.w; o[1]++; } }
  store("pb-day", D);
}
async function loadDay() {
  const D = dayNow(), n = real(), h = hours(n.d), t = Date.now(); if (S.set.demo || !h || n.m < h.o + 15 || t - D.at < 12e5 || t - dayTry < 3e5 || (D.at && berlin(D.at).m > h.c + 70)) return;
  dayTry = t;
  try {
    const j = await getJson("history?date=" + n.d), base = Math.floor(t / 6e4) * 6e4 - n.m * 6e4, min = x => (Date.parse(x.time) - base) / 6e4, all = j.entities.filter(e => e.history), out = {};
    const end = all.reduce((a, e) => e.history.length ? Math.max(a, min(e.history.at(-1))) : a, 0);
    for (const e of all) if (RIDE[e.id]) {
      const ev = [...(e.opening ? [e.opening] : []), ...e.history].map(x => [min(x), x.status === "OPERATING" ? x.queue?.STANDBY?.waitTime : null]).sort((a, b) => a[0] - b[0]);
      for (let H = Math.floor(h.o / 60); H * 60 < h.c; H++) {
        let sum = 0, len = 0; ev.forEach(([a, w], i) => { const d = Math.min(ev[i + 1]?.[0] ?? end, H * 60 + 60) - Math.max(a, H * 60); if (d > 0 && w != null) { sum += d * w; len += d; } });
        if (len >= 10) (out[e.id] ||= {})[H] = Math.round(sum / len);
      }
    }
    if (DAY !== D) return; D.h = out; D.at = t; store("pb-day", D); if (view?.k === "ride") update();
  } catch { /* ohne Netz: selbst gesehene Werte reichen */ }
}
async function refresh() {
  loadWx().then(() => { drawWx(); if (tab === "trip" || view?.k === "wx") update(); });
  try {
    const j = await getJson("live"), old = L;
    live = { at: Date.now(), data: j.liveData.map(x => ({ id: x.id, s: x.status, w: x.queue?.STANDBY?.waitTime ?? null, u: x.lastUpdated, t: (x.showtimes || []).map(t => [t.startTime, t.endTime]) })) };
    netOk = true; index(); store("pb-live", live); if (isOpen() && !S.set.demo) seeLive();
    if (!S.set.demo && isOpen()) for (const r of P.rides) if (S.wish[r.id] && old[r.id] && L[r.id] && old[r.id].s !== L[r.id].s) {
      if (L[r.id].s === "OPERATING") toast(`${r.name} ist wieder offen.`); else if (old[r.id].s === "OPERATING") toast(`${r.name} ist gerade zu.`);
    }
    for (const k in S.plan) if (timesToday() && S.plan[k].some(p => !timesOf(k).some(t => t.t === p))) toast(`Showzeit geändert: ${P.shows[k]?.name}. Bitte neu wählen.`);
  } catch { netOk = false; }
  if (!sched || sched.day !== real().d) try { sched = { ...(await getJson("schedule")), day: real().d }; store("pb-sched", sched); } catch { /* Standardzeiten */ }
  loadDay();
  update();
}
/* Zustand einer Attraktion: s = open | down | closed | plan (Park zu), w = Wartezeit oder null */
function stat(r) {
  const l = L[r.id];
  if (S.set.demo) { if (r.winter) return { s: "closed", w: null }; const n = parseInt(r.id.slice(0, 4), 16); return n % 17 === 0 ? { s: "down", w: null } : { s: "open", w: l ? (r.art === "A" ? 15 + n % 50 : n % 25) : null }; }
  if (r.winter && l?.s !== "OPERATING") return { s: "closed", w: null };
  if (!isOpen()) return { s: "plan", w: null };
  if (!l || berlin(live.at).d !== now().d) return { s: "open", w: null };
  if (l.s === "OPERATING") return { s: "open", w: l.w };
  return { s: l.s === "DOWN" ? "down" : "closed", w: null };
}
const timesToday = () => !S.set.demo && (live?.data || []).some(x => P.shows[x.id] && x.t.some(t => berlin(t[0]).d === now().d));
function timesOf(id) {
  if (timesToday()) return (L[id]?.t || []).map(t => ({ a: berlin(t[0]), b: berlin(t[1] || t[0]) })).filter(x => x.a.d === now().d).map(x => ({ t: hm(x.a.m), m: x.a.m, e: x.b.m })).sort((a, b) => a.m - b.m);
  return (P.vorschau.zeiten[id] || []).map(([a, b]) => ({ t: a, m: mins(a), e: mins(b) }));
}
const showIds = () => Object.keys(P.shows).filter(id => !S.hide[id] && timesOf(id).length);

/* ---------- Wegsuche ---------- */
const N = P.graph.n.length, adj = Array.from({ length: N }, () => []);
for (const [a, b, d] of P.graph.e) { adj[a].push(b, d); adj[b].push(a, d); }
function dijkstra(src) {
  const D = new Float64Array(N).fill(Infinity), prev = new Int32Array(N).fill(-1), h = [[0, src]]; D[src] = 0;
  const up = i => { while (i) { const p = (i - 1) >> 1; if (h[p][0] <= h[i][0]) break; [h[p], h[i]] = [h[i], h[p]]; i = p; } };
  const down = () => { let i = 0; for (;;) { let c = 2 * i + 1; if (c >= h.length) break; if (c + 1 < h.length && h[c + 1][0] < h[c][0]) c++; if (h[i][0] <= h[c][0]) break; [h[c], h[i]] = [h[i], h[c]]; i = c; } };
  while (h.length) {
    const [d, u] = h[0], x = h.pop(); if (h.length) { h[0] = x; down(); }
    if (d > D[u]) continue;
    const e = adj[u]; for (let i = 0; i < e.length; i += 2) { const v = e[i], n = d + e[i + 1]; if (n < D[v]) { D[v] = n; prev[v] = u; h.push([n, v]); up(h.length - 1); } }
  }
  return { D, prev };
}
const cache = new Map();
const from = n => { if (!cache.has(n)) { if (cache.size > 160) cache.clear(); cache.set(n, dijkstra(n)); } return cache.get(n); };
const dist = (a, b) => { const dy = (a[0] - b[0]) * 111195, dx = (a[1] - b[1]) * 74010; return Math.hypot(dx, dy); };
function nearest(ll) { let b = 1e9, n = 0; for (let i = 0; i < N; i++) { const d = dist(ll, P.graph.n[i]); if (d < b) { b = d; n = i; } } return { node: n, off: b }; }
function me() {
  if (gps && gps.in) return { ...gps, kind: "gps" };
  if (S.man) return { ...S.man, kind: "man" };
  return { ll: P.start.ll, node: P.start.node, off: 0, kind: "start" };
}
const walkM = (a, b) => from(a.node).D[b.node] + (a.off || 0) + (b.off || 0);
const walkMin = m => m / (S.brk ? PACE.slow : PACE[S.set.pace]) / 60; // in der Pause gemuetlich rechnen
/* Wartezeit an der Station: Live-Wert, sonst eigener Wert aus den Einstellungen, sonst Vorgabe der Linie */
const lineWait = ln => S.set["w_" + ln.id] ?? ln.wait;
function stWait(s) {
  const l = L[s.api], ln = P.lines[s.line];
  if (S.set.demo || !isOpen() || !l || berlin(live.at).d !== now().d) return { w: lineWait(ln), live: false };
  if (l.s !== "OPERATING") return { closed: true };
  return l.w == null ? { w: lineWait(ln), live: false } : { w: Math.max(2, l.w), live: true };
}
const stopsOf = ln => ln.order.map(i => P.stations[i]).filter(s => !s.hotel || S.set.hotel);
/* Wie stark Laufen gegenueber Bahnfahren zaehlt (k) und wie viel laenger die Bahn dauern darf (cap, Minuten) */
const PREFER = { fast: { k: 1, cap: 0 }, less: { k: 1.8, cap: 8 }, train: { k: 4, cap: 20 } };
/* Verbindungen: best = Vorschlag, quick = schnellste, walk = zu Fuss, trains = sinnvolle Bahnen (Vorschlag, wenigster Fussweg, schnellste) */
function travel(a, b) {
  const wm = walkM(a, b), walk = { mode: "walk", m: wm, t: walkMin(wm) }, { k, cap } = PREFER[S.set.prefer], all = [];
  for (const ln of Object.values(P.lines)) if (S.set[ln.id]) for (const x of stopsOf(ln)) {
    const w = stWait(x); if (w.closed) continue;
    const m1 = walkM(a, x); if (m1 > wm) continue;
    for (const y of stopsOf(ln)) {
      if (x === y || stWait(y).closed) continue;
      const m2 = walkM(y, b), f = (ln.frac[ln.order.indexOf(y.id)] - ln.frac[ln.order.indexOf(x.id)] + 1) % 1, ride = f * ln.loop;
      const t = walkMin(m1 + m2) + w.w + ride, c = walkMin(m1 + m2) * k + w.w + ride;
      if (m1 + m2 < wm - 120 && t < walk.t + 20) all.push({ mode: "train", ln, x, y, m1, m2, wait: w.w, waitLive: w.live, ride, t, c, m: m1 + m2 });
    }
  }
  const min = f => all.reduce((p, q) => !p || q[f] < p[f] ? q : p, null), top = min("c");
  const use = top && walk.t > NEAR_MIN && top.c < walk.t * k && top.t < walk.t + cap;
  const trains = [...new Set([top, min("m"), min("t")])].filter(Boolean);
  return { best: use ? top : walk, quick: trains.reduce((p, q) => q.t < p.t ? q : p, walk), walk, trains };
}
/* Weg zu einer Show: der bevorzugte, solange er rechtzeitig ankommt, sonst der schnellste */
const trip = sh => { const t = travel(me(), sh.show); return t.best.t <= sh.m - SHOW_BUFFER - now().m ? t.best : t.quick; };
let TR = {};
const travelTo = r => TR[r.id] || (TR[r.id] = travel(me(), r));
const reach = o => o.mode === "train" ? o.ln.id : o.t <= NEAR_MIN ? "near" : "far";
const mm = t => Math.max(1, Math.round(t)) + " Min";
const viaTxt = o => o.mode === "train" ? `<span class="via" style="--v:var(--${o.ln.id})">${o.ln.name}</span> ab ${esc(o.x.name)}, ${mm(o.t)}` : `${mm(o.t)} zu Fuß`;

/* ---------- Vorschlaege ---------- */
/* Passt die Attraktion fuer alle Kinder (Alter von/bis) und die kleinste Person? */
const ages = () => { const a = S.set.ageA || S.set.ageB, b = S.set.ageB || S.set.ageA; return a ? [Math.min(a, b), Math.max(a, b)] : null; };
function unfit(r) {
  const g = ages(), k = S.set.kid;
  if (g && ((r.age && g[0] < r.age) || (r.bis && g[1] > r.bis))) return "Alter passt nicht";
  return k && ((r.min && k < r.min) || (r.max && k > r.max)) ? "Größe passt nicht" : "";
}
let showAll = false;
const hidden = r => !!S.hide[r.id] || (!showAll && !S.wish[r.id] && !runs(r.id).length && !!unfit(r)); // hide: selbst ausgeblendet
/* Erwartete Wartezeit um Minute m: Durchschnitt der letzten Tage je halbe Stunde (P.rides[].typ, ab 11:00), dazwischen gleitend */
function typ(r, m) { const a = r.typ; if (!a) return null; const x = Math.max(0, Math.min(a.length - 1, (m - 675) / 30)), i = Math.floor(x); return a[i] + ((a[i + 1] ?? a[i]) - a[i]) * (x - i); }
const rideWait = r => stat(r).w ?? typ(r, (isOpen() ? now().m : hours(tourDay())?.o ?? 660) + travelTo(r).best.t) ?? NO_LIVE_WAIT;
/* Wartezeit bei Ankunft um m: bald gilt der Live-Wert, spaeter die Erfahrung, angepasst daran, wie voll es dort gerade ist */
function waitAt(r, m) {
  const lv = stat(r).w, n = now().m, dt = m - n; if (lv == null) return typ(r, m) ?? NO_LIVE_WAIT; if (dt <= 40 || !r.typ || S.set.demo) return lv;
  return Math.max(0, typ(r, m) + Math.max(0, 1 - (dt - 40) / 110) * (lv - typ(r, n)));
}
/* Naechste geplante Show. Bei mehreren Wunschzeiten zaehlt die frueheste, die noch zu schaffen ist; alt = Ausweichzeit */
function nextShow() {
  const m = now().m; let b = null;
  for (const id in S.plan) {
    const s = P.shows[id]; if (!s) continue;
    const x = timesOf(id).filter(t => S.plan[id].includes(t.t) && t.m > m); if (!x.length) continue;
    const w = travelTo({ ...s, id }).quick.t; const v = [...vlAll(), ...eatAll()], ok = t => m + w <= t.m + 2;
    let i = x.findIndex(t => ok(t) && !v.some(f => clash(f, s, t))); if (i < 0) i = x.findIndex(ok); if (i < 0) i = 0;
    if (!b || x[i].m < b.m) b = { ...x[i], id, show: s, alt: x[i + 1]?.t };
  }
  return b;
}
/* Wunschzeit ist vorbei, spaetere sind noch markiert: nachfragen, ob die Show schon gesehen wurde */
/* VirtualLine-Reservierungen: S.vl[id] = { d, a: "HH:MM", b: "HH:MM" }. Wer nach b kommt, verliert den Platz. */
const vlOf = id => { const v = S.vl[id]; return v && v.d === now().d && mins(v.b) >= now().m ? { ...v, am: mins(v.a), bm: mins(v.b) } : null; };
/* m ist so gesetzt, dass wie bei Shows "m - SHOW_BUFFER" die spaeteste Ankunft ergibt */
const vlFix = id => { const v = vlOf(id); return v && { kind: "vl", id, show: RIDE[id], t: v.a, a: v.am, b: v.bm, bt: v.b, m: v.bm - VL_BUFFER + SHOW_BUFFER }; };
const vlAll = () => Object.keys(S.vl).filter(id => RIDE[id]).map(vlFix).filter(Boolean).sort((x, y) => x.m - y.m);
/* Passen Reservierung und Show weder in der einen noch in der anderen Reihenfolge zusammen? */
const clash = (v, show, x) => v.a + (v.stay ?? VL_STAY) + leg(show, v) > x.m - SHOW_BUFFER && Math.max(x.e, x.m) + leg(show, v) > v.b - VL_BUFFER;
const leg = (x, f) => f.any ? 0 : travel(x, f.show).quick.t; // Weg zu einem Termin; Essen ohne festes Lokal gibt es ueberall
/* Eingeplantes Essen als fester Termin, m wie bei vlFix. Bis 10 Minuten zu spaet gelten noch als vereinbar */
const eatFix = p => { const f = FOOD[p.f], a = mins(p.at), at = me(); return { kind: "eat", id: p.id, p, any: !f, show: f ? { ...f, ort: P.areas[f.area].name } : { id: "", name: "Essen", ort: "Lokal noch offen", ll: at.ll, node: at.node, off: 0 }, t: p.at, a, stay: p.min, b: a + 10 + VL_BUFFER, m: a + SHOW_BUFFER }; };
const eatAll = () => rests().filter(p => p.eat).map(eatFix);
/* Alle festen Termine, der naechste zuerst */
const fixes = () => isOpen() ? [nextShow(), ...vlAll(), ...eatAll()].filter(Boolean).sort((x, y) => x.m - y.m) : [];
const nextFix = () => fixes()[0] || null;
const due = f => (f.kind ? f.a : f.m - SHOW_BUFFER) - trip(f).t; // Zeitpunkt zum Losgehen
function askVl() { const id = Object.keys(S.vl).find(id => RIDE[id] && S.vl[id].d === now().d && mins(S.vl[id].b) < now().m); return id && { id, ...S.vl[id] }; }
/* Heute schon vergangene Uhrzeit, die fuer den naechsten Besuchstag vorgemerkt ist: S.nx["Show@Zeit"] = Tag des Vormerkens */
const isNx = (id, t) => S.nx[id + "@" + t] === now().d;
const nxOnly = id => (S.plan[id] || []).filter(t => isNx(id, t));
function askSeen() {
  const m = now().m;
  for (const id in S.plan) { const x = timesOf(id).filter(t => S.plan[id].includes(t.t)), p = x.filter(t => t.m + 5 <= m && !isNx(id, t.t)).at(-1); if (p && P.shows[id] && x.some(t => t.m > m)) return { id, t: p.t }; }
  return null;
}
const spont = () => !isOpen() ? [] : P.rides.filter(r => !S.hide[r.id] && !S.wish[r.id] && !runs(r.id).length && !unfit(r) && stat(r).s === "open" && stat(r).w != null && stat(r).w <= 10 && travelTo(r).walk.t <= NEAR_MIN).sort((a, b) => stat(a).w + travelTo(a).walk.t - stat(b).w - travelTo(b).walk.t);

/* ---------- Wetter ---------- */
/* Open-Meteo, 15-Minuten-Schritte, immer fuer den Park (feste Koordinaten, der eigene Standort wird nicht gesendet) */
const WXURL = "https://api.open-meteo.com/v1/forecast?latitude=48.266&longitude=7.722&timezone=Europe%2FBerlin&forecast_days=3&hourly=precipitation_probability&minutely_15=temperature_2m,apparent_temperature,precipitation,snowfall,weather_code,wind_gusts_10m,is_day";
let wx = load("pb-wx", null), wxIx = {};
const wxIndex = () => { wxIx = Object.fromEntries((wx?.m.time || []).map((t, i) => [t, i])); }; wxIndex();
async function loadWx() {
  if (wx && Date.now() - wx.at < 9e5) return;
  try {
    const r = await fetch(WXURL, { signal: AbortSignal.timeout(15000) }); if (!r.ok) throw new Error(r.status);
    const j = await r.json(); if (!j.minutely_15?.time?.length) throw new Error("leer");
    wx = { at: Date.now(), m: j.minutely_15, p: j.hourly.precipitation_probability }; wxIndex(); store("pb-wx", wx);
  } catch { /* letzte Vorhersage bleibt */ }
}
const WXP = {
  sun: ["sonnig", '<circle cx="12" cy="12" r="4.2"/><path d="M12 2.500v2.500M12 19v2.500M2.500 12H5M19 12h2.500M5.300 5.300l1.800 1.800M16.900 16.900l1.800 1.800M5.300 18.700l1.800-1.800M16.900 7.100l1.800-1.800"/>'],
  moon: ["klar", '<path d="M19.500 14.500A8 8 0 0 1 9.500 4.500a8 8 0 1 0 10 10z"/>'],
  part: ["teils sonnig", '<path d="M8 3v1.500M3 8h1.500M4.500 4.500l1 1M11.700 4.500l-1 1M5.200 10.200A3.300 3.300 0 0 1 11 6.500"/><path d="M8.500 19.500h8.300a3.700 3.700 0 0 0 .5-7.400 5.200 5.200 0 0 0-10-.4 4 4 0 0 0 1.200 7.800z"/>'],
  cloud: ["bewölkt", '<path d="M7 18.500h10a4 4 0 0 0 .5-8 5.700 5.700 0 0 0-11-.4A4.300 4.300 0 0 0 7 18.500z"/>'],
  fog: ["neblig", '<path d="M7 13.500h10a3.500 3.500 0 0 0 .4-7 5 5 0 0 0-9.700-.3A3.800 3.800 0 0 0 7 13.500zM5 17h14M7.500 20.500h9"/>'],
  drop: ["vielleicht Tropfen", '<path d="M7 14h10a3.700 3.700 0 0 0 .5-7.400 5.300 5.300 0 0 0-10.200-.4A4 4 0 0 0 7 14zM12 17.500v2"/>'],
  rain: ["Regen", '<path d="M7 14h10a3.700 3.700 0 0 0 .5-7.400 5.300 5.300 0 0 0-10.200-.4A4 4 0 0 0 7 14zM8.500 17l-1.200 3.500M12.700 17l-1.200 3.500M16.900 17l-1.200 3.500"/>'],
  snow: ["Schnee", '<path d="M7 13h10a3.700 3.700 0 0 0 .5-7.400 5.300 5.300 0 0 0-10.200-.4A4 4 0 0 0 7 13zM8 17h.01M12 16.500h.01M16 17h.01M10 20.500h.01M14 20.500h.01"/>'],
  ice: ["Glätte durch Eisregen", '<path d="M7 13h10a3.700 3.700 0 0 0 .5-7.400 5.300 5.300 0 0 0-10.200-.4A4 4 0 0 0 7 13zM9 16.500V19M15 16.500V19M5 21.500h14"/>'],
  storm: ["Gewitter", '<path d="M7 13.500h10a3.700 3.700 0 0 0 .5-7.400 5.300 5.300 0 0 0-10.200-.4A4 4 0 0 0 7 13.500zM12.800 14l-3 4h3.700l-2.500 4"/>'],
};
/* Wetter am Tag d zur Minute m. Regen zaehlt erst ab messbarer Menge, sehr kleine Mengen nur bei passendem Regenrisiko; meldet der Wetterdienst Regen ohne Menge, sind es "vielleicht Tropfen" */
function wxAt(d, m) {
  const q = Math.floor(m / 15) * 15, i = wxIx[`${d}T${hm(q)}`]; if (i == null || q >= 1440) return null;
  const M = wx.m, c = M.weather_code[i], n = Math.min(i + 1, M.time.length - 1), mm = M.precipitation[n] || 0, pr = wx.p[Math.floor(i / 4)]; // Mengen gelten fuer die 15 Minuten davor
  const snow = M.snowfall[n] > 0 || (mm > 0 && [71, 73, 75, 77, 85, 86].includes(c));
  const k = c >= 95 ? "storm" : [56, 57, 66, 67].includes(c) ? "ice" : snow ? "snow" : mm >= .2 || (mm >= .1 && (pr == null || pr >= 25)) ? "rain" : mm > 0 || c >= 51 ? "drop" : c >= 45 ? "fog" : c === 3 ? "cloud" : c === 2 ? "part" : M.is_day[i] ? "sun" : "moon";
  return { k, wet: ["storm", "ice", "snow", "rain"].includes(k), t: Math.round(M.temperature_2m[i]), f: Math.round(M.apparent_temperature[i]), g: Math.round(M.wind_gusts_10m[i]), p: pr };
}
/* Schlechtestes Wetter im Zeitraum a bis b, damit ein kurzer Schauer nicht untergeht */
const WORST = ["storm", "ice", "snow", "rain", "drop", "fog", "cloud", "part", "sun", "moon"];
function wxSpan(d, a, b) { let w = null; for (let m = Math.floor(a / 15) * 15; m < Math.max(b, a + 1); m += 15) { const x = wxAt(d, m); if (x && (!w || WORST.indexOf(x.k) < WORST.indexOf(w.k))) w = x; } return w; }
const wxPic = k => `<svg class="wi ${k}" viewBox="0 0 24 24" role="img" aria-label="${WXP[k][0]}">${WXP[k][1]}</svg>`;
/* Naechste spuerbare Aenderung in den kommenden 3 Stunden: zuerst Regen und Schnee, sonst Sonne und Wolken. Zwei trockene Viertelstunden gelten noch nicht als trocken */
function wxNext(d, m) {
  const at = i => { const x = Math.floor(m / 15) * 15 + i * 15; return x < 1440 ? wxAt(d, x) : wxAt(nextDay(d), x - 1440); }, a = at(0); if (!a) return null;
  const left = i => Math.max(1, Math.ceil(m / 15 + 1e-9) * 15 - m + (i - 1) * 15), dry = i => [0, 1, 2].every(j => !at(i + j)?.wet);
  for (let i = 1; i <= 12; i++) { const x = at(i); if (!x) break; if (a.wet ? dry(i) : x.wet) return { txt: a.wet ? "trocken" : WXP[x.k][0].replace("Glätte durch ", ""), min: left(i) }; if (a.wet && x.wet && (a.k === "snow") !== (x.k === "snow")) return { txt: WXP[x.k][0].replace("Glätte durch ", ""), min: left(i) }; }
  if (a.wet) return { txt: "hält an" };
  const sun = x => ["sun", "part"].includes(x.k), day = x => wx.m.is_day[wxIx[`${d}T${hm(Math.floor(x / 15) * 15)}`]];
  for (let i = 1; i <= 12; i++) { const x = at(i), y = at(i + 1); if (!x || !y || !day(m) || !day(m + i * 15)) break; if (sun(x) !== sun(a) && sun(y) !== sun(a)) return { txt: sun(x) ? "Sonne" : "Wolken", min: left(i) }; }
  return { txt: "bleibt trocken" };
}
const inMin = x => x < 60 ? `in ${Math.round(x)} Min` : `in ${Math.floor(x / 60)}${x % 60 >= 30 ? "½" : ""} Std`;
function drawWx() {
  const el = $("#wx"), n = real(), a = wxAt(n.d, n.m); el.hidden = !a; if (!a) return;
  const x = wxNext(n.d, n.m), h = wxPic(a.k) + `<span>${a.t}°</span>`; el.classList.toggle("soon", !a.wet && !!x?.min && !["Sonne", "Wolken"].includes(x.txt)); // Punkt: bald Regen oder Schnee
  if (el._h !== h) { el._h = h; el.innerHTML = h; } el.setAttribute("aria-label", `Wetter: ${WXP[a.k][0]}, ${a.t} Grad${x ? `, ${x.txt}${x.min ? ` ${inMin(x.min)}` : ""}` : ""}. Vorhersage öffnen`);
}
/* Zeiten mit Regen oder Schnee am Tag d, zusammengefasst */
function wetSpans(d, a, b) {
  const o = []; for (let m = Math.floor(a / 15) * 15; m < b; m += 15) { const x = wxAt(d, m); if (!x?.wet) continue; const l = o.at(-1); if (l && m - l.b <= 30 && l.k === x.k) l.b = m + 15; else o.push({ k: x.k, a: m, b: m + 15 }); }
  return o;
}
function wxLine(d, a, b) {
  const t = []; for (let m = a; m < b; m += 30) { const x = wxAt(d, m); if (x) t.push(x); } if (!t.length) return "";
  const lo = Math.min(...t.map(x => x.t)), hi = Math.max(...t.map(x => x.t)), w = wetSpans(d, a, b), g = Math.max(...t.map(x => x.g));
  return `${lo === hi ? lo : `${lo} bis ${hi}`}°, ${w.length ? w.slice(0, 3).map(x => `${WXP[x.k][0]} ${hm(x.a)} bis ${hm(x.b)}`).join(", ") + (w.length > 3 ? " und später" : "") : t.some(x => x.k === "drop") ? "vielleicht ein paar Tropfen" : "trocken"}${g >= 50 ? `, Böen bis ${g} km/h` : ""}`;
}
function vWx() {
  const n = real(), out = [n.d, nextDay(n.d)].map((d, i) => {
    const h = hours(d) || { o: 660, c: 1140 }, from = i ? h.o : Math.max(h.o, Math.floor(n.m / 60) * 60); if (from >= h.c) return "";
    const rows = []; for (let m = from; m < h.c; m += 60) { const x = wxSpan(d, i ? m : Math.max(m, n.m), m + 60), y = wxAt(d, m); if (x && y) rows.push(`<li class="row wxr"><b>${hm(m)}</b>${wxPic(x.k)}<span class="tx"><strong>${WXP[x.k][0][0].toUpperCase() + WXP[x.k][0].slice(1)}</strong><small>gefühlt ${y.f}°${x.p != null && !(x.wet && x.p < 30) ? ` · Regenrisiko ${x.p} %` : ""}${y.g >= 50 ? ` · Böen ${y.g} km/h` : ""}</small></span><span class="w">${y.t}°</span></li>`); }
    return rows.length ? `<h3>${i ? "Morgen" : "Heute"}</h3><p class="muted">${wxLine(d, from, h.c)}</p><ul>${rows.join("")}</ul>` : "";
  }).join("");
  return { h: `${back}<h2>Wetter im Park</h2>${out || "<p>Noch keine Vorhersage geladen.</p>"}<p class="muted" style="margin-top:14px">${wx ? `Vorhersage von ${berlin(wx.at).d === n.d ? "" : `${berlin(wx.at).d.slice(8)}.${berlin(wx.at).d.slice(5, 7)}., `}${hm(berlin(wx.at).m)} Uhr. ` : ""}Daten: <a href="https://open-meteo.com/" target="_blank" rel="noopener">Open-Meteo</a>. Bei starkem Wind, Regen oder Kälte können Achterbahnen schließen.</p>` };
}

/* ---------- Pause ---------- */
const FOOD = Object.fromEntries(P.food.map(f => [f.id, f]));
function fstat(f) {
  if (f.zu && L[f.id]?.s !== "OPERATING") return "closed"; // seit Wochen zu
  if (S.set.demo) return parseInt(f.id.slice(0, 4), 16) % 6 ? "open" : "closed";
  if (!isOpen()) return "plan";
  const l = L[f.id]; if (!l || berlin(live.at).d !== now().d) return "unknown";
  return l.s === "OPERATING" ? "open" : "closed";
}
const MODES = [["all", "Alles"], ["meal", "Restaurant"], ["cafe", "Café"], ["snack", "Imbiss"]]; // dazu "rest": Pause mit Sitzbaenken
const inMode = (f, m) => m === "all" || (m === "meal" ? f.art === "R" : m === "cafe" ? f.art === "C" || f.pics.includes("K") : m === "snack" ? f.art === "S" : f.drin > 0);
const fits = f => { const b = S.brk; return !S.hide[f.id] && inMode(f, b.mode) && (b.mode === "rest" || ((!b.drin || f.drin) && (!b.pic || f.pics.includes(b.pic)))); };
function places() {
  const a = me(), o = { open: 0, plan: 0, unknown: 1 };
  return P.food.filter(f => fits(f) && fstat(f) !== "closed").map(f => ({ f, s: fstat(f), m: walkM(a, f) })).sort((x, y) => o[x.s] - o[y.s] || x.m - y.m);
}
/* Naechste Toiletten; doppelt erfasste Haeuschen (unter 25 m auseinander) nur einmal */
function nearWc() {
  const a = me(), out = [];
  for (const x of P.wc.map((w, i) => ({ ...w, i, name: "Toilette", wc: 1, m: walkM(a, w) })).sort((x, y) => x.m - y.m)) { if (!out.some(o => map.distance(o.ll, x.ll) < 25)) out.push(x); if (out.length === 4) break; }
  return out;
}
/* Sitzbaenke nach Fussweg; Baenke, die direkt beieinander stehen (unter 8 m), zaehlen als ein Platz mit n Baenken */
function benches(max = 5) {
  const a = me(), out = [];
  for (const x of P.bank.map((w, i) => ({ ...w, i, n: 1, t0: 1, m: walkM(a, w) })).sort((x, y) => x.m - y.m)) { const o = out.find(o => map.distance(o.ll, x.ll) < 8); if (o) o.n++; else out.push(x); if (out.length > max) break; }
  return out.slice(0, max);
}
const bank = n => n > 1 ? `${n} Sitzbänke` : "Sitzbank";
const resting = () => S.brk?.mode === "rest";
function ranking() {
  const n = now().m, fx = fixes(), p = isOpen() ? pauses()[0] : null, close = isOpen() ? hours()?.c : null;
  return P.rides.filter(r => S.wish[r.id] && !vlOf(r.id)).map(r => {
    const st = stat(r), tr = travelTo(r).best, wait = rideWait(r), total = tr.t + wait;
    const late = fx.some(f => n + total + RIDE_MIN + leg(r, f) > f.m - SHOW_BUFFER);
    const after = close && n + travelTo(r).quick.t > close;
    return { r, st, tr, wait, total, late, off: st.s === "down" || st.s === "closed" || after, score: total - (S.wish[r.id] === 2 ? 15 : 0) + (late ? 500 : 0) + (p && n + total + RIDE_MIN > p.m + REST_LATE ? 200 : 0) };
  }).sort((a, b) => a.off - b.off || ordOf(a.r.id) - ordOf(b.r.id) || a.score - b.score);
}

/* ---------- Protokoll fuer den Tagesrueckblick ---------- */
/* S.log[Tag] = [{ k: ride | show | eat | rest, id, m: Minute, e: Ende }], die letzten 14 Tage. Testmodus getrennt unter "demo". Immer neue Objekte, damit "Rueckgaengig" nur den alten Stand einsetzen muss */
const logDay = () => S.set.demo ? "demo" : now().d, logOf = (d = logDay()) => S.log[d] || [], minNow = () => Math.round(now().m);
function logSet(x, d = logDay()) { const o = { ...S.log, [d]: x }, k = Object.keys(o).filter(k => k !== "demo" && o[k].length).sort().slice(-14); S.log = Object.fromEntries([...k, ...(o.demo && S.set.demo ? ["demo"] : [])].map(k => [k, o[k]])); }
/* Dasselbe zweimal gemeldet ("Wir essen jetzt", danach "Erledigt") ist ein Eintrag, es gilt die fruehere Uhrzeit */
function logPut(x) {
  const same = y => y.k === x.k && x.k !== "ride" && (x.k === "eat" ? (y.id === x.id || !y.id) && x.m - y.m < 120 : y.id === x.id && y.m === x.m), o = logOf().find(same);
  logSet([...logOf().filter(y => y !== o), { ...o, ...x, m: o && x.k === "eat" ? o.m : x.m }]);
}
const logDrop = id => { const x = logOf().reduce((a, y) => y.id === id && (!a || y.m >= a.m) ? y : a, null); logSet(logOf().filter(y => y !== x)); }; // nur der letzte Eintrag
/* Pause oder Essen beenden. keep: laesst sich ueber den Knopf auf der Karte wieder aufnehmen */
function endBrk(keep) {
  const b = S.brk, m = minNow(), o = b && logOf().find(y => y.k === "eat" && y.m === Math.round(b.m));
  if (b && resting() && m - b.m >= 5) logPut({ k: "rest", id: "", m: Math.round(b.m), e: m }); else if (o && m > o.m) logSet(logOf().map(y => y === o ? { ...o, e: m } : y));
  S.last = keep && b ? { ...b, z: m } : null; S.brk = null;
}
/* Gegessen: Lokal f abhaken und das geplante Essen p als gemacht merken. Liefert das Rueckgaengig */
function eaten(f, p) {
  const o = { done: S.done, rest: S.rest, log: S.log, brk: S.brk }, m = minNow();
  if (f) S.done = { ...S.done, [f]: hm(m) }; if (p) S.rest = S.rest.map(x => x.id === p.id ? { ...x, dn: now().d } : x);
  logPut({ k: "eat", id: f || "", m }); if (S.brk && !resting() && !S.brk.min) S.brk = null;
  return () => { Object.assign(S, o); save(); update(); };
}

/* ---------- Tagesplan ---------- */
/* Spielt den Tag durch: gleiche Regeln wie "Jetzt", nur Schritt fuer Schritt weiter. S.ord = eigene Reihenfolge der Fahrten und Essen ohne feste Uhrzeit (sonst automatisch),
   S.rest = geplante Pausen und Essen [{ id, at: "HH:MM", min, dn: Tag, an dem sie gemacht oder ausgelassen wurde, eat: 1 = Essen (Uhrzeit fest, at "" = egal), f: Lokal oder "" }], S.tday = Tag, an dem "Morgen" gewaehlt wurde */
let TOUR = null;
const nextDay = d => new Date(Date.parse(d + "T12:00:00Z") + 864e5).toISOString().slice(0, 10);
const ahead = () => !isOpen() || S.tday === now().d;
const tourDay = () => { const n = now(); return isOpen() ? S.tday === n.d ? nextDay(n.d) : n.d : n.m < (hours()?.o ?? 660) ? n.d : nextDay(n.d); };
const ordOf = (id, o = S.ord) => { const i = o ? o.indexOf(id) : -1; return i < 0 ? 1e6 : i; };
const rests = all => S.rest.filter(p => p.at && (all || p.dn !== now().d && now().m <= mins(p.at) + 60)).map(p => ({ ...p, m: mins(p.at) })).sort((a, b) => a.m - b.m);
/* Essen mit "Uhrzeit egal" (at leer): steht mit seiner id wie eine Fahrt in der Reihenfolge, planTour sucht den ersten Platz */
const flex = all => S.rest.filter(p => p.eat && !p.at && (all || p.dn !== now().d));
const mealOf = id => [...rests(ahead()), ...flex(ahead())].find(p => p.eat && p.f === id);
const pauses = all => rests(all).filter(p => !p.eat);
const REST_EARLY = 10, REST_LATE = 30; // eine Pause darf so viele Minuten frueher bzw. spaeter beginnen
const tour = () => TOUR ||= planTour(S.ord, new Map());
const LAST_MIN = 25; // wer spaeter als so viele Minuten vor Parkschluss ankommt, riskiert die Fahrt
const AREA_AGAIN = 12; // so viele Minuten Umweg ist es wert, nicht noch einmal in einen Bereich zurueckzukommen
const SLACK_WORTH = .3; // Reserve vor einer Show ist etwas wert: lieber dort Luft als in Schlangen
const lateFee = x => x.k === "eat" ? 1500 : S.wish[x.id] === 2 ? 4000 : runs(x.id).length ? 700 : 1000; // Tag zu voll: noch nie Gefahrenes geht vor, ausser mit Muss
/* Wie gut ist ein Tag? Kleiner ist besser. Zu spaet gekommene Fahrten, geplatzte Termine, Dauer und Fussweg, dazu die Lage von Essen ohne feste Uhrzeit.
   Was am Ende nicht mehr in den Tag passt, zaehlt nur als verpasst, nicht mit Dauer und Weg. suche.js rechnet genauso: Regeln immer an beiden Stellen aendern */
function tourCost(T) {
  let z = T.items.length; while (z && (T.items[z - 1].k === "ride" || isFlex(T.items[z - 1]))) z--;
  const f = T.items.slice(z).findIndex(x => x.over), it = f < 0 ? T.items : T.items.slice(0, z + f);
  let c = T.miss.length * 9000 + (f < 0 ? T.end : it.at(-1)?.e ?? T.t1) - T.t1 + it.reduce((a, x) => a + (x.tr?.t || 0), 0) * .3 + T.items.slice(it.length).reduce((a, x) => a + lateFee(x), 0), last = "";
  const been = new Set(); for (const x of it) { const a = x.x?.area; if (a && a !== last) { if (been.has(a)) c += AREA_AGAIN; been.add(a); last = a; } } // Themenbereiche moeglichst am Stueck
  it.forEach((x, i) => {
    if (x.k === "ride") c += x.over ? lateFee(x) : Math.max(0, x.arr - T.h.c + LAST_MIN) * (S.wish[x.id] === 2 ? 100 : 4);
    else if (x.k === "show") c += (x.arr > x.s - SHOW_BUFFER + 1 ? 60 : 0) - x.slack * SLACK_WORTH;
    else if (x.k === "eat" && x.p.at) c += Math.max(0, x.lateBy - 1) * 20;
    else if (x.k === "eat") {
      const big = x.p.min >= 40 || x.x?.art === "R", win = big ? [[705, 840], [1050, 1110]] : [[750, 1050]]; // Mahlzeit mittags oder abends, Snack dazwischen
      c += Math.min(...win.map(([a, b]) => Math.max(0, a - x.s, x.s - b))) * .4 + (x.over ? lateFee(x) : 0) + (i && i === T.items.length - 1 ? 10 : 0);
      for (const y of it) if (y !== x && y.k === "eat") c += Math.max(0, 90 - (y.s >= x.s ? y.s - x.e : x.s - y.e)) * .5; // Abstand zum anderen Essen
    }
  });
  return c;
}
const isFlex = x => x.k === "eat" && !x.p.at, seqOf = T => T.items.filter(x => x.k === "ride" || isFlex(x)).map(x => x.id);
/* Tag durchspielen. Essen ohne feste Uhrzeit, das noch nicht in der Reihenfolge steht, kommt an die guenstigste Stelle */
function planTour(order, memo) {
  let T = simulate(order, memo);
  for (const p of flex(ahead()).filter(p => !order?.includes(p.id)).sort((a, b) => b.min - a.min)) {
    const q = seqOf(T), z = T.items.filter(x => x.k === "ride" || isFlex(x)).findIndex(x => x.over), n = z < 0 ? q.length : z; let best = null;
    for (let k = 0; k <= n; k++) { const U = simulate([...q.slice(0, k), p.id, ...q.slice(k)], memo), c = tourCost(U); if (!best || c < best.c - .01) best = { c, U }; }
    T = best.U;
  }
  return T;
}
function simulate(order, memo) {
  const n = now(), pre = ahead(), day = tourDay(), h = hours(day) || { o: 660, c: 1140 }, items = [], skip = [], miss = [];
  const node = (k, x) => ({ k, x }), hop = (a, b) => { const k = a.k + ">" + b.k; let o = memo.get(k); if (!o) memo.set(k, o = travel(a.x, b.x)); return o; }, HERE = { best: { t: 0 }, quick: { t: 0 } }, hp = (a, b) => b ? hop(a, b) : HERE;
  let t = pre ? h.o : n.m, pos = node("", day === n.d ? me() : { ll: P.start.ll, node: P.start.node, off: 0 });
  if (S.brk && !pre) t += Math.max(0, (S.brk.min || 0) - (n.m - S.brk.m));
  const t1 = t, today = day === n.d, wait = (r, m) => pre ? typ(r, m) ?? NO_LIVE_WAIT : waitAt(r, m);
  let rem = P.rides.filter(r => S.wish[r.id] && !(today && vlOf(r.id))).filter(r => { const s = stat(r).s, off = pre ? r.winter && s === "closed" : s === "down" || s === "closed"; if (off) skip.push(r); return !off; });
  const pos0 = new Map((order || []).map((id, i) => [id, i])), at = x => pos0.get(x.id) ?? 1e6;
  if (order) rem.push(...flex(pre).filter(p => pos0.has(p.id)).map(p => ({ id: p.id, meal: p, f: FOOD[p.f], fn: FOOD[p.f] ? node(p.f, FOOD[p.f]) : null })));
  rem = rem.map((x, i) => [x, i]).sort((a, b) => at(a[0]) - at(b[0]) || a[1] - b[1]).map(x => x[0]);
  let vls = today ? vlAll().map(f => ({ ...f, nd: node(f.id, f.show) })) : [], ps = pauses(pre), eats = rests(pre).filter(p => p.eat).map(p => ({ ...eatFix(p), nd: FOOD[p.f] ? node(p.f, FOOD[p.f]) : null }));
  let shows = Object.keys(S.plan).filter(id => P.shows[id]).map(id => ({ id, show: P.shows[id], nd: node(id, P.shows[id]), ts: timesOf(id).filter(x => S.plan[id].includes(x.t) && (pre || x.m > n.m)) })).filter(s => s.ts.length);
  const put = (o, nd) => { items.push(o); t = o.e; if (nd) pos = nd; };
  for (let guard = 0; guard < 300; guard++) {
    let sh = null;
    for (const s of [...shows]) {
      const w = hop(pos, s.nd).quick.t, ok = x => t + w <= x.m + 2, x = s.ts.find(x => ok(x) && ![...vls, ...eats].some(f => clash(f, s.show, x))) || s.ts.find(ok);
      if (!x) { miss.push(s.show.name); shows = shows.filter(y => y !== s); } else if (!sh || x.m < sh.m) sh = { ...x, id: s.id, show: s.show, nd: s.nd };
    }
    vls = vls.filter(f => t + hop(pos, f.nd).quick.t <= f.b || (miss.push(`VirtualLine ${f.show.name}`), false));
    const fx = [sh, ...vls, ...eats].filter(Boolean).sort((x, y) => x.m - y.m), f = fx[0], p = ps[0];
    const way = f && (hp(pos, f.nd).best.t <= f.m - SHOW_BUFFER - t ? hp(pos, f.nd).best : hp(pos, f.nd).quick);
    const cand = (rem.length && at(rem[0]) < 1e6 ? rem.slice(0, 1) : rem).map(r => { // mit Reihenfolge zaehlt nur der Naechste
      const nd = r.meal ? r.fn : node(r.id, r), tr = hp(pos, nd).best, w = r.meal ? 0 : wait(r, t + tr.t), e = t + tr.t + w + (r.meal ? r.meal.min : RIDE_MIN), late = fx.some(y => e + hp(nd || pos, y.nd).quick.t > y.m - SHOW_BUFFER), soft = !!p && e > p.m + REST_LATE;
      return { r, nd, tr, w, e, late, soft, score: tr.t + w - (S.wish[r.id] === 2 ? 15 : 0) + (late ? 500 : 0) + (soft ? 200 : 0), i: at(r) };
    });
    const top = cand.reduce((a, b) => !a || b.i < a.i || (b.i === a.i && b.score < a.score) ? b : a, null);
    const due = p && t >= p.m - REST_EARLY, fits = p && (!f || Math.max(t, p.m - REST_LATE) + p.min + hp(pos, f.nd).quick.t <= f.m - SHOW_BUFFER);
    const what = f?.kind === "vl" && t >= f.a - way.t ? "fix" : due ? fits ? "rest" : "fix" : top && !top.late && !(top.soft && fits) ? "ride" : fits ? "rest" : f ? "fix" : top ? "ride" : "";
    if (!what) break;
    if (what === "ride" && top.r.meal) { const arr = t + top.tr.t; rem = rem.filter(r => r !== top.r); put({ k: "eat", id: top.r.id, x: top.r.f, p: top.r.meal, tr: top.tr, arr, wait: 0, slack: 0, s: arr, e: top.e, lateBy: 0, over: top.e > h.c }, top.nd); }
    else if (what === "ride") { const arr = t + top.tr.t; rem = rem.filter(r => r !== top.r); put({ k: "ride", id: top.r.id, x: top.r, tr: top.tr, arr, wait: top.w, slack: 0, s: arr + top.w, e: top.e, over: arr > h.c }, top.nd); }
    else if (what === "rest") { const s = Math.max(t, p.m - REST_LATE); ps = ps.slice(1); put({ k: "rest", id: p.id, p, arr: s, wait: 0, slack: s - t, s, e: s + p.min }); }
    else if (f.kind === "vl") { const a = t + way.t, s = Math.max(a, f.a); vls = vls.filter(y => y.id !== f.id); put({ k: "vl", id: f.id, x: f.show, f, tr: way, arr: s, wait: 0, slack: s - a, s, e: s + VL_STAY }, f.nd); }
    else if (f.kind === "eat") { const a = t + way.t, s = Math.max(a, f.a); eats = eats.filter(y => y.id !== f.id); put({ k: "eat", id: f.id, x: FOOD[f.p.f], p: f.p, tr: way, arr: s, wait: 0, slack: s - a, s, e: s + f.stay, lateBy: s - f.a }, f.nd); }
    else { const a = t + way.t; shows = shows.filter(y => y.id !== f.id); put({ k: "show", id: f.id, x: f.show, tr: way, arr: a, wait: 0, slack: Math.max(0, f.m - a), s: f.m, e: Math.max(f.e, f.m + 5, a) }, f.nd); }
  }
  const nr = new Map(); items.filter(x => x.x).forEach((x, i) => { x.n = i + 1; nr.set(x.x, x); });
  const sum = fn => items.reduce((a, x) => a + fn(x), 0), walk = sum(x => x.tr?.t || 0), queue = sum(x => x.wait), slack = sum(x => x.slack), rest = sum(x => x.k === "rest" || x.k === "eat" ? x.e - x.s : 0);
  return { items, skip, miss, nr, pre, day, h, t1, end: t, total: t - t1, walk, queue, slack, rest, fun: t - t1 - walk - queue - slack - rest, over: items.filter(x => x.over && x.k === "ride").length };
}
/* Der Tag in Zahlen fuer suche.js: Wege zwischen allen Orten, Wartezeit je Minute, Termine. ids = Fahrten und Essen, die in der Reihenfolge stehen */
function planInst(ids) {
  const n = now(), pre = ahead(), day = tourDay(), h = hours(day) || { o: 660, c: 1140 }, today = day === n.d, X = [], areas = {};
  const nd = x => x ? X.push(x) - 1 : -1, ar = a => a ? areas[a] ||= Object.keys(areas).length + 1 : 0, wait = (r, m) => pre ? typ(r, m) ?? NO_LIVE_WAIT : waitAt(r, m);
  nd(today ? me() : { ll: P.start.ll, node: P.start.node, off: 0 });
  let t0 = pre ? h.o : n.m; if (S.brk && !pre) t0 += Math.max(0, (S.brk.min || 0) - (n.m - S.brk.m));
  const M0 = Math.floor(t0), len = Math.max(60, h.c + 420 - M0), items = ids.map(id => {
    const r = RIDE[id]; if (r) return { nd: nd(r), ar: ar(r.area), st: RIDE_MIN, w: Float64Array.from({ length: len }, (_, i) => wait(r, M0 + i)), over: lateFee({ k: "ride", id }) };
    const p = S.rest.find(p => p.id === id), f = FOOD[p.f]; return { nd: nd(f), ar: ar(f?.area), st: p.min, meal: p.min >= 40 || f?.art === "R" ? 2 : 1, over: lateFee({ k: "eat" }) };
  });
  const fix = [...(today ? vlAll().map(f => ({ ...f, k: 1, st: VL_STAY, x: f.show })) : []), ...rests(pre).filter(p => p.eat).map(p => { const f = eatFix(p); return { ...f, k: 2, st: f.stay, x: FOOD[p.f] }; })];
  const shows = Object.keys(S.plan).filter(id => P.shows[id]).map(id => ({ nd: nd(P.shows[id]), ar: ar(P.shows[id].area), ts: timesOf(id).filter(x => S.plan[id].includes(x.t) && (pre || x.m > n.m)).map(x => ({ m: x.m, e: x.e, cl: fix.reduce((a, f, i) => a | (clash(f, P.shows[id], x) ? 1 << i : 0), 0) })) })).filter(s => s.ts.length);
  const ev = fix.map(f => ({ k: f.k, m: f.m, a: f.a, b: f.b ?? 0, st: f.st, nd: nd(f.x), ar: ar(f.x?.area) })), B = [], Q = []; for (const a of X) for (const b of X) { const o = travel(a, b); B.push(o.best.t); Q.push(o.quick.t); }
  return { t0, C: h.c, N: X.length, B, Q, items, fix: ev, shows, ps: pauses(pre).map(p => ({ m: p.m, min: p.min })), sb: SHOW_BUFFER, last: LAST_MIN, again: AREA_AGAIN, early: REST_EARLY, lateR: REST_LATE, slack: SLACK_WORTH };
}
/* Mehrere unabhaengige Suchlaeufe gleichzeitig im Hintergrund. Sind sich nach der Haelfte alle einig, ist schon Schluss. Liefert [] wenn der Browser das nicht kann */
function searchAll(I, starts, ms, tell) {
  const W = Math.max(1, Math.min(4, (navigator.hardwareConcurrency || 4) - 1)), ws = [], got = [], half = [];
  return new Promise(res => {
    let open = W; const end = () => { clearTimeout(guard); ws.forEach(w => w.terminate()); res(got.filter(Boolean)); }, off = () => { if (!--open) end(); }, guard = setTimeout(end, ms + 4000);
    try {
      for (let i = 0; i < W; i++) {
        const w = new Worker("suche.js"); ws.push(w); let live = true; w.onerror = () => { if (live) { live = false; off(); } };
        w.onmessage = ({ data: d }) => { got[i] = d; if (d.p >= .5) half[i] ??= d.c; tell(Math.min(...ws.map((_, k) => got[k]?.p ?? 0))); if (d.done) { live = false; off(); } else if (W > 2 && half.filter(c => c != null).length === W && Math.max(...half) - Math.min(...half) < .5) end(); };
        w.postMessage({ I, starts, seed: i + 1 + Math.floor(Math.random() * 1e6) * W, ms });
      }
    } catch { end(); }
  });
}
/* Sucht die Reihenfolge, mit der am meisten (vor allem jedes Muss) in den Tag passt und die am fruehesten fertig ist */
async function bestOrder(ms, tell = () => {}) {
  const memo = new Map(), old = tour(), own = seqOf(old), n = own.length, ix = new Map(own.map((id, i) => [id, i])); ms ??= Math.min(5000, 600 + n * 140) * (old.items.some(x => x.over) ? 1.6 : 1); // zu voller Tag: Auswahl ist schwieriger
  const block = o => { const g = new Map(); for (const id of o) { const a = RIDE[id]?.area ?? id; g.set(a, [...(g.get(a) || []), id]); } return [...g.values()].flat(); };
  await new Promise(r => setTimeout(r)); const auto = seqOf(planTour(null, memo)), I = planInst(own), K = planer(I), starts = [own, block(auto), auto, block(own)].map(o => o.map(id => ix.get(id)));
  const got = n > 1 ? await searchAll(I, starts, ms, tell) : [];
  if (n > 1 && !got.length) { // ohne Hintergrund-Rechnen: hier in kleinen Haeppchen
    const s = K.search(starts, Math.floor(Math.random() * 1e9)); let used = 0; while (used < ms) { const t = performance.now(); let d = 0; while (d < 40) { s.step(Math.min(1, (used + d) / ms), 200); d = performance.now() - t; } used += d; tell(used / ms); await new Promise(r => setTimeout(r)); } got.push(s.best);
  }
  const best = [...starts.map(o => ({ o, c: K.cost(o) })), ...got].reduce((a, b) => b.c < a.c - .01 ? b : a), T = simulate(K.polish(best.o).map(i => own[i]), memo), c = tourCost(T);
  return { T, c, ids: seqOf(T), old, win: tourCost(old) - c };
}
const tick = id => { const n = runs(id).length; return n > 1 ? `<span>✓<sup>${n}</sup></span>` : "✓"; }, ran = id => { const n = isDone(id) || view?.k === "day" ? 0 : runs(id).length; return n ? `<u class="nr ran">✓<sup>${n}</sup></u>` : ""; }; // wieder geplant: so oft schon gefahren
const badge = x => { const o = view?.k === "day" ? DAYNR.get(x) : !S.brk && tour().nr.get(x); return o ? `<u class="nr ${o.over ? "zu" : ""}">${o.ns ? o.ns.join("·") : o.n}</u>` : ""; };
const times = n => n === 1 ? "einmal" : `${n}-mal`;
const dur = m => { m = Math.max(0, Math.round(m)); const h = Math.floor(m / 60), r = m % 60; return h ? `${h} Std${r ? ` ${r} Min` : ""}` : `${r} Min`; };
/* Symbole der Zusammenfassung: Breite, Linien, Flaechen */
const head = (x, y, r) => `M${x - r} ${y}a${r} ${r} 0 1 0 ${2 * r} 0a${r} ${r} 0 1 0 ${-2 * r} 0z`, man = x => head(x, 5, 2.5) + `M${x - 3} 10.500a2 2 0 0 1 2-2h2a2 2 0 0 1 2 2V15h-1v6h-4v-6h-1z`;
const SUM = {
  walk: [18, "M9.500 9.500L6.500 14l3 2.500 1 5M7.500 14.500L4.500 21M9.500 9.500l2.500 3 3 .8M9 9l-3.500 1.500-1 3", head(11, 4.5, 2.3)],
  queue: [24, "", man(4) + man(12) + man(20)],
  ride: [28, "M1.500 20.500C6 20.500 6 5 11.500 5S16 15 20 15s3.500-4 6.500-4M11.500 9v11.500M6.500 15v5.500M16 14v6.500M20.500 18.500v2M25 14.500v6", ""],
  eat: [20, "M5 3v18M2 3v5a3 3 0 0 0 6 0V3M15 21V3c-2.500 1.500-3.500 5-3.500 9.500H15", ""], idle: [20, "M10 21a8 8 0 1 0 0-16 8 8 0 0 0 0 16zM10 9v4l2.500 2M7.500 2.500h5", ""],
};
function vPlan() {
  const T = tour(), n = now(), op = isOpen(), it = T.items, rides = it.filter(x => x.k === "ride"), spare = T.h.c - T.end, line = wxLine(T.day, T.t1, Math.min(T.end, T.h.c)), when = T.day === n.d ? "heute" : "morgen";
  const dd = d => `${+d.slice(8)}.${+d.slice(5, 7)}.`, best = rides.length > 1 ? actBtn("best", "", SYM.best, searching ? "Sucht …" : "Ordnen", "Beste Reihenfolge suchen", null, "go1").replace("<button", searching ? "<button disabled" : "<button") : "";
  const bar = `<h2 class="sr">Plan</h2><div class="acts five">${best}${actBtn("rest", "", SYM_BANK, "Pause", "Pause einplanen")}${actBtn("meal", "", PIC.M[1], "Essen", "Essen einplanen")}${hasDay() ? actBtn("day", "", SYM.day, "Rückblick", "Tagesrückblick") : ""}</div>`;
  let h = bar + (op ? `<div class="seg slim"><button type="button" data-act="tday" data-v="" aria-pressed="${!T.pre}">Heute</button><button type="button" data-act="tday" data-v="1" aria-pressed="${T.pre}">Morgen</button></div>` : `<p class="muted" style="margin-bottom:8px">Für ${when} ab ${hm(T.h.o)}, Start am Haupteingang.</p>`);
  if (!it.length) return { h: h + `<div class="next"><h2>Noch nichts geplant</h2><p>Markiere Attraktionen mit einem Stern und wähle Showzeiten. Hier siehst du dann Reihenfolge, Uhrzeiten und Gesamtdauer.</p><div class="btns"><button type="button" class="btn main" data-tab="rides">Attraktionen auswählen</button></div></div>` };
  h += T.over ? `<div class="alert"><strong>Überplant: ${T.over === 1 ? "1 Attraktion passt" : `${T.over} Attraktionen passen`} nicht mehr</strong><br>Für alles bräuchtet ihr etwa ${dur(T.end - T.h.c)} mehr. Nimm etwas heraus oder schiebe Wichtiges nach oben.</div>`
    : spare < 0 && it.at(-1).k === "ride" ? `<div class="alert"><strong>Das wird sehr knapp</strong><br>Bei der letzten Attraktion wärt ihr vor Parkschluss, aber erst nach ${hm(T.h.c)} fertig. Ob ihr dann noch fahren könnt, entscheidet der Park.</div>`
    : spare < 45 && spare >= 0 ? `<div class="alert"><strong>Das wird knapp</strong><br>Nur ${dur(spare)} Reserve bis Parkschluss. Toilette, Umwege und längere Schlangen sind nicht eingerechnet.</div>` : "";
  const part = (d, t, v) => v >= 1 ? `<span title="${t}"><svg viewBox="0 0 ${d[0]} 24" style="width:${d[0] * 25 / 24}px" aria-hidden="true"><path d="${d[1]}"/><path class="fl2" d="${d[2]}"/></svg><span class="sr">${t}</span><b>${dur(v)}</b></span>` : "";
  h += `<div class="next tight"><h2>${T.over ? `Gesamt ${dur(T.total)}` : `Fertig gegen ${hm(T.end)}`}</h2><p class="sum">${T.over ? `Zeit habt ihr ${dur(T.h.c - T.t1)}, Parkschluss ${hm(T.h.c)}` : `${dur(T.total)}, ${spare >= 45 ? `danach ${dur(spare)} frei bis ${hm(T.h.c)}` : `Parkschluss ${hm(T.h.c)}`}`}</p><p class="parts">${part(SUM.walk, "Wege", T.walk)}${part(SUM.queue, "Warten", T.queue)}${part(SUM.ride, "Fahrten und Shows", T.fun)}${part(SUM.eat, "Pausen und Essen", T.rest)}${part(SUM.idle, "Leerlauf", T.slack)}</p>${line ? `<button type="button" class="wxl" data-act="wx">${wxPic(wxSpan(T.day, T.t1, Math.min(T.end, T.h.c)).k)}<span>${line}</span></button>` : ""}</div>`;
  const ord = x => runs(x.id).length ? ` <em>${runs(x.id).length + 1}. Fahrt</em>` : "";
  const seq = seqOf(T); let cut = false; const ar = (x, d, off) => `<button type="button" class="ico mv" data-act="mv" data-id="${x.id}" data-d="${d}" ${off ? "disabled" : ""} aria-label="${esc(x.x?.name || "Essen")} ${d < 0 ? "früher" : "später"}"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="${d < 0 ? "M6 15l6-6 6 6" : "M6 9l6 6 6-6"}"/></svg></button>`;
  h += `<ol class="trip">${it.map(x => {
    let o = ""; if (x.over && !cut) { cut = true; o = `<li class="cut">Ab hier hat der Park zu (${hm(T.h.c)})</li>`; }
    if (x.slack >= 10) o += `<li class="gap">${dur(x.slack)} Luft</li>`;
    const w = x.over ? null : wxSpan(T.day, x.arr, x.e), time = b => `<span class="tz"><b>${hm(x.k === "show" || x.k === "eat" ? x.s : x.arr)}</b><span class="nw">${b}${w ? wxPic(w.k) : ""}</span></span>`;
    if (x.k === "rest") return o + `<li class="row">${time(`<span class="num">${BANK}</span>`)}<button type="button" class="go" data-act="rest" data-id="${x.id}"><span class="tx"><strong>Pause, ${dur(x.p.min)}</strong><small>gewünscht um ${x.p.at} · bis ${hm(x.e)}</small></span></button></li>`;
    if (x.k === "eat") return o + `<li class="row">${time(`<span class="num ${x.x ? "st" : ""}">${x.n || pic("M")}</span>`)}<button type="button" class="go" data-act="meal" data-id="${x.id}"><span class="tx"><strong>${x.x ? esc(x.x.name) : "Essen, Lokal noch offen"}</strong>${x.x ? `<small>${viaTxt(x.tr)}</small>` : ""}<small>${pic("M")}${x.p.min ? `Essen, ${dur(x.p.min)} · bis ${hm(x.e)}` : "Nur mitnehmen"}${x.p.at ? "" : " · Uhrzeit egal"}</small>${x.over ? `<small class="late">Passt nicht mehr vor Parkschluss.</small>` : ""}${x.lateBy >= 3 ? `<small class="late">Geplant um ${x.p.at}, ihr kommt etwa ${dur(x.lateBy)} später an.</small>` : ""}</span></button>${isFlex(x) ? ar(x, -1, seq[0] === x.id) + ar(x, 1, seq.at(-1) === x.id) : ""}</li>`;
    const i = seq.indexOf(x.id), sub = x.k === "ride" ? `${x.wait >= 1 ? `etwa ${x.wait < 8 ? Math.round(x.wait) : Math.round(x.wait / 5) * 5} Min warten` : "ohne Warten"} · fertig ${hm(x.e)}` : x.k === "vl" ? `<b class="vlt">VirtualLine ${x.f.t} bis ${x.f.bt}</b>` : `${esc(x.x.ort)} · bis ${hm(x.e)}`;
    return o + `<li class="row ${x.over ? "ov" : ""}">${time(`<span class="num st">${x.n}</span>`)}<button type="button" class="go" data-act="${x.k === "show" ? "show" : "ride"}" data-id="${x.id}"><span class="tx"><strong>${esc(x.x.name)}${x.k === "show" ? "" : ord(x)}</strong><small>${viaTxt(x.tr)}</small><small>${sub}</small></span></button>${x.k === "ride" ? ar(x, -1, !i) + ar(x, 1, i === seq.length - 1) : ""}</li>`;
  }).join("")}</ol>`;
  if (T.miss.length) h += `<h3>Nicht zu schaffen</h3><p>${T.miss.map(esc).join(", ")}</p>`;
  if (T.skip.length) h += `<h3>Nicht eingeplant, weil ${T.pre ? "im Winter" : "gerade"} zu</h3><ul>${T.skip.map(r => rideRow(r)).join("")}</ul>`;
  return { h: h + `<details class="src muted"><summary>So werden die Zeiten geschätzt</summary><p>${T.pre ? `Die Wartezeit ist der Durchschnitt der Tage vom ${dd(P.typ[0])} bis ${dd(P.typ[1])} zur jeweiligen Uhrzeit. An eurem Tag kann es voller oder leerer sein.` : `Für die nächste halbe Stunde gelten die Live-Wartezeiten, für später der Durchschnitt der Tage vom ${dd(P.typ[0])} bis ${dd(P.typ[1])} zur jeweiligen Uhrzeit, angepasst an heute.`} Pro Fahrt zählen ${RIDE_MIN} Minuten. ${T.pre && Object.keys(S.plan).length ? "Showzeiten können sich morgen noch ändern." : ""} Mit den Pfeilen verschiebst du Attraktionen. Shows, VirtualLine und Essen mit fester Uhrzeit bleiben, wo sie sind.</p></details>` };
}

/* ---------- Karte ---------- */
const parkB = L_bounds(P.base.park);
function L_bounds(x) { return window.L.latLngBounds(x.flat(2)); }
const Lf = window.L;
const map = Lf.map("map", { zoomControl: false, attributionControl: false, zoomSnap: .25, minZoom: 13, maxZoom: 20, maxBoundsViscosity: 1, renderer: Lf.svg({ padding: .6 }), bounceAtZoomLimits: false });
map.setView(parkB.getCenter(), 16, { animate: false });
const poly = (x, c) => Lf.polygon(x, { className: c, stroke: false, interactive: false, smoothFactor: .6 }).addTo(map);
const line = (x, c, w, o = {}) => Lf.polyline(x, { className: c, weight: w, interactive: false, smoothFactor: .6, ...o }).addTo(map);
poly(P.base.green, "l-green"); poly(P.base.park, "l-park").setStyle({ fillOpacity: .75 }); poly(P.base.green, "l-green"); poly(P.base.water, "l-water");
const roads = line(P.base.road, "l-road", 5);
poly(P.base.plaza, "l-plaza"); const paths = line(P.base.path, "l-path", 3); poly(P.base.build, "l-build"); const tracks = line(P.base.coaster, "l-coaster", 1.6);
const areaLy = {}; // ueber Wegen und Gebaeuden, damit jedes Land eine durchgehende Farbe hat
for (const [k, a] of Object.entries(P.areas)) {
  const g = Lf.polygon(a.poly, { className: "l-area", weight: 2 }).addTo(map);
  g.getElement()?.style.setProperty("--h", a.hue); g.on("click", e => { if (!pick) { Lf.DomEvent.stop(e); open({ k: "area", id: k }); } });
  areaLy[k] = g;
}
const rails = Object.values(P.lines).map(l => line(l.track, "l-rail l-" + l.id, 3.5));
const areaLb = Lf.layerGroup(Object.values(P.areas).map(a => Lf.marker(a.c, { interactive: false, keyboard: false, icon: Lf.divIcon({ className: "", iconSize: null, html: `<div class="al" style="--h:${a.hue}">${esc(a.name)}</div>` }) })));
/* Geoeffnetes Land: alles andere liegt unter einem Schleier, das Land bekommt einen kraeftigen Rand und sein Namensschild */
const areaHi = Lf.layerGroup().addTo(map); let areaOn = null;
function drawArea(k) {
  if (k === areaOn) return; areaOn = k; areaHi.clearLayers(); if (!k) return;
  const a = P.areas[k], add = (x, c, o) => { const g = Lf.polygon(x, { className: c, interactive: false, ...o }).addTo(areaHi); g.getElement()?.style.setProperty("--h", a.hue); };
  add([[[48.2, 7.6], [48.2, 7.85], [48.34, 7.85], [48.34, 7.6]], ...a.poly.map(p => p[0])], "l-veil", { stroke: false }); add(a.poly, "l-sel0", { weight: 9, fill: false }); add(a.poly, "l-sel", { weight: 4.5 });
  const top = a.poly.flat(2).reduce((p, q) => q[0] > p[0] ? q : p);
  Lf.marker(top, { interactive: false, keyboard: false, zIndexOffset: 5500, icon: Lf.divIcon({ className: "", iconSize: null, html: `<div class="at" style="--h:${a.hue}"><b>${esc(a.name)}</b></div>` }) }).addTo(areaHi);
}
const wcLy = Lf.layerGroup(P.wc.map(w => Lf.marker(w.ll, { interactive: false, keyboard: false, icon: Lf.divIcon({ className: "", iconSize: null, html: '<div class="wc"><i>WC</i></div>' }) })));
const foodMk = {}, rideMk = {}, stMk = {}, gateMk = {}, venue = {};
const mk = (ll, title, fn, z = 0) => { const m = Lf.marker(ll, { icon: Lf.divIcon({ className: "", iconSize: null, html: "" }), title, alt: title, zIndexOffset: z }).addTo(map); m.on("click", e => pick ? setPoint(ll) : fn(e)); m._h = ""; return m; };
const setMk = (m, h, z) => { if (m._h !== h) { m._h = h; m.setIcon(Lf.divIcon({ className: "", iconSize: null, html: h })); } if (z != null) m.setZIndexOffset(z); };
for (const s of Object.values(P.stations)) stMk[s.id] = mk(s.ll, `${P.lines[s.line].name}, Station ${s.name}`, () => open({ k: "station", id: s.id }), 200);
for (const g of P.gates) gateMk[g.id] = mk(g.ll, g.hotel ? "Hoteleingang, Ein- und Ausgang für Hotelgäste" : "Haupteingang, Ein- und Ausgang", () => open({ k: "gate", id: g.id }), 1200);
for (const r of P.rides) rideMk[r.id] = mk(r.ll, r.name, () => open({ k: "ride", id: r.id }));
const accC = Lf.circle(P.start.ll, { radius: 0, className: "l-acc", weight: 1, interactive: false }).addTo(map);
const meMk = Lf.marker(P.start.ll, { interactive: false, keyboard: false, zIndexOffset: 5000, icon: Lf.divIcon({ className: "", iconSize: null, html: '<div class="me"></div>' }) }).addTo(map);
const routeLy = Lf.layerGroup().addTo(map);
const wide = () => innerWidth >= 800;
let topPx = 30; // Unterkante von Quellenzeile und Hinweis, misst limit()
const pad = () => wide() ? { paddingTopLeft: [420, topPx], paddingBottomRight: [70, 20] } : { paddingTopLeft: [14, topPx], paddingBottomRight: [64, Math.min(sheetH(), innerHeight * .55) + 96] };
/* Grenzen der Karte: Im freien Teil (ohne Bogen, Leiste und Knoepfe) liegt immer der Park, mit hoechstens EDGE Pixeln Rand. Pixel bedeuten je Zoomstufe
   etwas anderes, Leaflet kennt aber nur eine feste Grenze. Deshalb rechnet _limitCenter sie fuer die Zoomstufe aus, auf die es gerade geht */
const EDGE = 36;
const parkLL = () => Lf.latLngBounds([P.start, ...P.rides, ...P.food, ...P.wc, ...Object.values(P.shows), ...Object.values(P.stations).filter(s => !s.hotel || S.set.hotel), me()].map(x => x.ll).concat(view?.k === "area" ? P.areas[view.id].poly.flat(2) : [])); // ein geoeffnetes Land ragt teils ueber die Attraktionen hinaus
function edges(z) {
  const q = pad(), [l, t] = q.paddingTopLeft, [r, b] = q.paddingBottomRight, B = parkLL(), nw = map.project(B.getNorthWest(), z), se = map.project(B.getSouthEast(), z);
  return Lf.latLngBounds(map.unproject([nw.x - EDGE - l, nw.y - EDGE - t], z), map.unproject([se.x + EDGE + r, se.y + EDGE + b], z));
}
map._limitCenter = (c, z, b) => Lf.Map.prototype._limitCenter.call(map, c, z, b && edges(z));
/* Nach jeder Aenderung am freien Teil (Bogen, Fenstergroesse). Kleinster Zoom: der ganze Park passt bei halb offenem Bogen hinein */
function limit() {
  topPx = Math.ceil($("#top").getBoundingClientRect().bottom) + 2;
  const q = pad(), [l, t] = q.paddingTopLeft, [r] = q.paddingBottomRight, b = wide() ? 20 : snaps()[1] + 96, z = map.getZoom(); map.options.minZoom = 13;
  const m = map.getBoundsZoom(parkLL(), false, Lf.point(l + r, t + b)); map.options.maxBounds = edges(z); map.setMinZoom(m); map.setMaxBounds(edges(map.getZoom()));
}
map.on("zoomend", () => { if (map.options.maxBounds) map.options.maxBounds = edges(map.getZoom()); });
const padTop = n => { const q = pad(); return { ...q, paddingTopLeft: [q.paddingTopLeft[0], q.paddingTopLeft[1] + n] }; };
const fitPark = () => map.fitBounds(Lf.latLngBounds([P.start, ...P.rides].map(r => r.ll)).pad(.03), padTop(40)); // oben Platz fuer den hohen Zielmarker
function centerOn(ll) { const z = Math.max(map.getZoom(), 17.75), o = wide() ? [-200, 0] : [0, Math.min(sheetH(), innerHeight * .55) / 2]; map.setView(map.unproject(map.project(ll, z).add(o), z), z, { animate: false }); } // in einem Schritt, sonst greift die Grenze dazwischen

/* Ziel: Ende der gezeigten Route, sonst der naechste Vorschlag. Eigener Marker, damit es sich von allen anderen abhebt */
let goal = null, goalMk = null; const benchMk = [];
const BANK = '<svg class="bk" viewBox="0 0 24 24" aria-hidden="true"><path d="M4.5 5h15v5h-15zM8 10v4M16 10v4M2.5 14h19M5.5 14v5.5M18.5 14v5.5"/></svg>';
function openGoal() {
  if (view && view.k !== "area" && view.k !== "station") return; // Details des Ziels sind schon offen
  const id = goal.id;
  open(RIDE[id] ? { k: "ride", id } : FOOD[id] ? { k: "place", id } : SPOT[goal.id] ? { k: "spot", id: goal.id } : goal.wc ? { k: "wc", id: goal.i } : goal.t0 ? { k: "bench", id: goal.i } : { k: "show", id: Object.keys(P.shows).find(k => P.shows[k] === goal) });
}
/* Bahnhof: Zug von vorn, als Flaeche, damit er auch in klein lesbar ist */
const TRAIN = '<svg class="tr" viewBox="0 0 24 24" aria-hidden="true"><path fill-rule="evenodd" d="M7 2h10a4 4 0 0 1 4 4v8.500a4 4 0 0 1-4 4H7a4 4 0 0 1-4-4V6a4 4 0 0 1 4-4zM6.200 6v4.800h11.600V6zM9.200 14.500a1.500 1.500 0 1 0-3 0 1.500 1.500 0 0 0 3 0zM17.800 14.500a1.500 1.500 0 1 0-3 0 1.500 1.500 0 0 0 3 0z"/><path class="g" d="M7.500 19L5 22.500M16.500 19l2.500 3.500"/></svg>';
/* Eingaenge: Torbogen, fuer Hotelgaeste ein Bett */
const GATE = { main: '<svg class="tr" viewBox="0 0 24 24" aria-hidden="true"><path d="M3 21.500V11a9 9 0 0 1 18 0v10.500h-5V12a4 4 0 0 0-8 0v9.500z"/></svg>', hotel: '<svg class="tr" viewBox="0 0 24 24" aria-hidden="true"><path d="M2 5h2.800v8.200h6V8H18a4 4 0 0 1 4 4v7.500h-2.800v-3H4.800v3H2zM7.800 7.600a2.100 2.100 0 1 1 0 4.200 2.100 2.100 0 0 1 0-4.200z"/></svg>' };
/* Shops und Services auf der Karte: was dicht beieinander liegt (unter 16 m), teilt sich ein Schild mit mehreren Symbolen */
const SPOT = Object.fromEntries([...P.shops, ...P.serv].map(x => [x.id, x])), spotGr = [];
for (const x of Object.values(SPOT)) if (x.ll) { const g = spotGr.find(g => map.distance(g.ll, x.ll) < 16); g ? g.l.push(x) : spotGr.push({ ll: x.ll, l: [x], lo: P.gates.some(y => map.distance(y.ll, x.ll) < 16) }); } // lo: unter das Eingangsschild
function drawSpots(z, dn, land) {
  const k = view?.k, t = k === "svc" ? svcTab === "shop" && "shop" : k === "spot" && SPOT[view.id].typ, all = z >= 17.9 && !S.brk;
  for (const g of spotGr) {
    const l = dn ? [] : g.l.filter(x => x !== goal && (!x.hotel || S.set.hotel) && (t ? x.typ === t : land ? x.area === land : all));
    if (!l.length) { g.mk?.remove(); continue; }
    g.mk ||= mk(g.ll, "", e => open({ k: "spot", id: e.originalEvent?.target.closest?.("[data-s]")?.dataset.s || g.mk._id })); if (!g.mk._map) g.mk.addTo(map);
    g.mk._id = l[0].id; g.mk.options.title = g.mk.options.alt = l.map(spotName).join(", ");
    setMk(g.mk, `<div class="sp ${t ? "on" : ""} ${z < 16 ? "tiny" : ""} ${g.lo ? "lo" : ""}">${l.map(x => `<i data-s="${x.id}">${sym(SV[x.typ][1])}</i>`).join("")}</div>`, t ? 900 : -300);
  }
}
function drawGoal(tiny, list, v, eats) {
  if (!goal) { goalMk?.remove(); return; }
  const r = RIDE[goal.id], n = list.findIndex(x => x.f === goal) + 1, st = r && stat(r), show = !r && !FOOD[goal.id] && !goal.wc && goal.name;
  const name = goal.name || "Sitzbank", tx = r ? isDone(r.id) ? tick(r.id) : vlOf(r.id) ? S.vl[r.id].a : st.s === "closed" || st.s === "down" ? "×" : st.w ?? "★" : goal.wc ? "WC" : goal.t0 ? BANK : goal.line ? TRAIN : GATE[goal.id] || (goal.typ && SV[goal.typ] && sym(SV[goal.typ][1])) || n || (e => e && (e.p.at || hm(e.s)))(eats.find(x => x.x === goal)) || (show && v ? hm(v.m) : "●");
  goalMk ||= mk(goal.ll, "", openGoal, 6000); if (!goalMk._map) goalMk.addTo(map);
  goalMk.setLatLng(goal.ll); goalMk.options.title = goalMk.options.alt = `Ziel: ${name}`;
  setMk(goalMk, `<div class="goal ${tiny ? "tiny" : ""}${view?.k === "area" && goal.area !== view.id ? " away" : ""}"><svg viewBox="0 0 48 60" aria-hidden="true"><path d="M24 58C17 46 3 38 3 23a21 21 0 0 1 42 0c0 15-14 23-21 35z"/></svg><i class="${!goal.t0 && !goal.line && !GATE[goal.id] && !SPOT[goal.id] && String(tx).length > 3 && !(r && isDone(r.id)) ? "long" : ""}">${tx}</i>${badge(goal)}${r ? ran(r.id) : ""}<b>${esc(name)}</b></div>`);
}
/* Karte nur mit dem Plan: Attraktionen mit Stern oder VirtualLine, gewaehlte Shows, geplantes Essen. Ist der Plan leer, geht der Filter von selbst aus */
const planned = r => !!(S.wish[r.id] || vlOf(r.id)), hasPlan = () => P.rides.some(r => planned(r) && !hidden(r)) || tour().items.length > 0;
function drawMap() {
  if (S.set.only && !hasPlan()) { S.set.only = false; save(); } const only = S.set.only, oB = $("#only"); oB.classList.toggle("on", only); oB.setAttribute("aria-pressed", only);
  const z = map.getZoom(), big = z >= 17.4, names = z >= 18.1, tiny = z < 16, sel = view?.k === "ride" ? view.id : null, land = view?.k === "area" ? view.id : null, away = x => land && x.area !== land ? " away" : "";
  drawArea(land); $("#map").classList.toggle("land", !!land); $("#map").classList.toggle("fern", tiny);
  const dn = view?.k === "day" ? DAYNR : null, list = S.brk && !resting() && !dn ? places() : [], eats = dn ? [...dn].filter(([x]) => FOOD[x.id]).map(([x, o]) => ({ x, p: {}, s: o.s })) : S.brk ? [] : tour().items.filter(x => x.k === "eat" && x.x), hot = $("#flash").hidden ? null : flashId;
  for (const k in foodMk) if (goal?.id === k || !(list.some(x => x.f.id === k) || eats.some(x => x.x.id === k))) { foodMk[k].remove(); delete foodMk[k]; }
  list.forEach((x, i) => { const f = x.f; if (f === goal) return; foodMk[f.id] ||= mk(f.ll, f.name, () => open({ k: "place", id: f.id }), 2500); setMk(foodMk[f.id], `<div class="pl ${view?.id === f.id ? "sel" : ""} ${i > 7 ? "mini" : ""}"><i>${i + 1}</i></div>`); });
  eats.forEach(x => { if (x.x !== goal) { foodMk[x.x.id] ||= mk(x.x.ll, x.x.name, () => open({ k: "place", id: x.x.id }), 2500); setMk(foodMk[x.x.id], `<div class="pl ${view?.id === x.x.id ? "sel" : ""}"><i>${pic("M")}</i>${badge(x.x)}</div>`); } });
  if (resting() && !dn) {
    const top = benches().map(b => b.i);
    P.bank.forEach((b, i) => { const m = benchMk[i] ||= mk(b.ll, "Sitzbank", () => open({ k: "bench", id: i }), 1500), n = top.indexOf(i); if (goal?.t0 && goal.i === i) return void m.remove(); if (!m._map) m.addTo(map); setMk(m, `<div class="bm ${n >= 0 ? "near" : ""} ${tiny ? "tiny" : ""}"><i>${BANK}</i>${n >= 0 ? `<b>${n + 1}</b>` : ""}</div>`, n >= 0 ? 2500 : 1500); });
  } else benchMk.forEach(m => m?.remove());
  for (const r of P.rides) {
    const gone = dn ? !dn.has(r) : r === goal || (sel !== r.id && (hidden(r) || S.brk || (only && hot !== r.id && !planned(r)))); if (gone) { rideMk[r.id].remove(); continue; } if (!rideMk[r.id]._map) rideMk[r.id].addTo(map);
    const st = stat(r), w = S.wish[r.id], d = isDone(r.id), off = st.s === "closed" || st.s === "down", o = travelTo(r).best;
    const c = ["mk", (big || w || sel === r.id || hot === r.id) && "big", hot === r.id && "hot", w && "wish", tiny && "tiny", (off || d) && "state", off && !d && "off", d && "done", sel === r.id && "sel"].filter(Boolean).join(" ") + away(r);
    const show = big || w || d || off || sel === r.id || hot === r.id, tx = !show ? "" : d ? tick(r.id) : vlOf(r.id) ? S.vl[r.id].a : off ? "×" : st.w != null ? st.w : w ? "★" : "";
    setMk(rideMk[r.id], `<div class="${c}" style="--c:var(--${reach(o)})"><i${show && d && runs(r.id).length > 1 ? ' class="rep"' : ""}>${tx}</i>${badge(r)}${ran(r.id)}${names || sel === r.id ? `<b>${esc(r.name)}</b>` : ""}</div>`, sel === r.id ? 3000 : w ? 1000 : off ? -200 : 0);
  }
  $("#map").classList.toggle("no-rails", !S.set.rails); $("#map").classList.toggle("no-areas", !S.set.areas);
  for (const k in P.lines) $("#map").classList.toggle("no-" + k, !S.set[k] && !(view?.k === "station" && P.stations[view.id].line === k)); // in den Einstellungen abgewaehlt: nur zu sehen, wenn die Station offen ist
  for (const s of Object.values(P.stations)) {
    const m = stMk[s.id]; if ((s.hotel && !S.set.hotel) || (!(S.set.rails && S.set[s.line]) && !(view?.k === "station" && view.id === s.id) && way?.x !== s && way?.y !== s)) { m.remove(); continue; } if (!m._map) m.addTo(map);
    setMk(m, `<div class="st ${big ? "big" : tiny ? "tiny" : ""}${away(s)}" style="--c:var(--${s.line})"><i>${TRAIN}${big ? esc(P.lines[s.line].name) : ""}</i></div>`);
  }
  for (const g of P.gates) {
    const m = gateMk[g.id]; if (g === goal || (g.hotel && !S.set.hotel)) { m.remove(); continue; } if (!m._map) m.addTo(map);
    setMk(m, `<div class="gt ${g.hotel ? "r" : ""} ${view?.k === "gate" && view.id === g.id ? "sel" : ""}${away({ area: g.hotel ? "ES" : "DE" })}"><i>${GATE[g.id]}${g.hotel ? "Hoteleingang" : "Ein-/Ausgang"}</i></div>`);
  }
  // Showorte: ein Marker je Ort mit der naechsten Zeit
  const m = now().m, byV = {};
  for (const id of dn ? Object.keys(P.shows) : showIds()) { const s = P.shows[id], tp = dn ? dn.get(s) : !S.brk && tour().nr.get(s); if (dn && !tp) continue; const nx = tp ? { m: tp.s } : timesOf(id).find(t => t.m > m || (!isOpen() && m > 1140)); if (!nx) continue; const k = s.ll.join(); const plan = tp ? nx : timesOf(id).find(t => t.m > m && S.plan[id]?.includes(t.t)); const v = byV[k]; if (!v || (plan && !v.plan) || (nx.m < v.m && !v.plan)) byV[k] = { id, m: plan ? plan.m : nx.m, plan: !!plan, ll: s.ll, ort: s.ort }; }
  drawSpots(z, dn, land);
  const gk = goal?.ll.join(), gv = byV[gk]; delete byV[gk]; drawGoal(tiny, list, gv, eats);
  for (const k in venue) if (!byV[k] || !((big && !only) || byV[k].plan)) { venue[k].remove(); delete venue[k]; }
  for (const k in byV) if ((big && !only) || byV[k].plan) { const v = byV[k]; if (!venue[k]) { venue[k] = mk(v.ll, `Show: ${v.ort}`, () => open({ k: "show", id: venue[k]._id }), 400); } venue[k]._id = v.id; setMk(venue[k], `<div class="sh ${v.plan ? "plan" : ""}${away(P.shows[v.id])}"><i>${hm(v.m)}</i>${v.plan ? badge(P.shows[v.id]) : ""}</div>`); }
  big || tiny ? areaLb.remove() : areaLb.addTo(map); z >= 17.9 || view?.k === "wc" ? wcLy.addTo(map) : wcLy.remove();
  const p = me(); meMk.setLatLng(p.ll); accC.setLatLng(p.ll).setRadius(p.kind === "gps" ? p.acc : 0);
  meMk.getElement()?.firstChild?.classList.toggle("guess", p.kind !== "gps");
}
map.on("zoomend", () => { const f = 2 ** (map.getZoom() - 17); paths.setStyle({ weight: Math.min(14, 3.2 * f) }); roads.setStyle({ weight: Math.min(18, 5 * f) }); tracks.setStyle({ weight: Math.max(1, Math.min(4, 1.6 * f)) }); rails.forEach(r => r.setStyle({ weight: Math.max(2.5, Math.min(6, 3.2 * f)) })); drawMap(); });
function setPoint(ll) {
  const n = nearest(ll); if (n.off > 120) return toast("Dieser Punkt liegt außerhalb des Parks. Tippe noch einmal.");
  pick = false; $("#map").style.cursor = ""; S.man = { ll, ...n }; stopGps(); S.gps = false; save(); if (!wide()) setSheet(1); moved(); toast("Standort gesetzt.");
}
map.on("click contextmenu", e => { if (pick || e.type === "contextmenu") setPoint([e.latlng.lat, e.latlng.lng]); });

function pathLL(a, b) { const { prev } = from(a.node), o = [b.ll]; for (let n = b.node; n >= 0; n = prev[n]) o.push(P.graph.n[n]); o.push(a.ll); return o.reverse(); }
function trackPart(ln, x, y) {
  const t = ln.track, cum = [0]; for (let i = 1; i < t.length; i++) cum.push(cum[i - 1] + dist(t[i - 1], t[i]));
  const T = cum.at(-1), f = s => ln.frac[ln.order.indexOf(s.id)] * T, a = f(x), b = f(y);
  const cut = (p, q) => { const at = v => { let i = cum.findIndex(c => c >= v); if (i < 1) return t[Math.max(i, 0)]; const k = (v - cum[i - 1]) / (cum[i] - cum[i - 1] || 1); return [0, 1].map(j => t[i - 1][j] + (t[i][j] - t[i - 1][j]) * k); }; return [at(p), ...t.filter((_, i) => cum[i] > p && cum[i] < q), at(q)]; };
  return b > a ? cut(a, b) : [...cut(a, T), ...cut(0, b)];
}
let way = null; // gezeigter Weg: seine Stationen bleiben sichtbar, auch wenn die Bahnen ausgeblendet sind
function drawRoute(o, to, fit) {
  routeLy.clearLayers(); way = o; if (!o) return;
  const a = me(), segs = o.mode === "walk" ? [["l-route", pathLL(a, to)]] : [["l-route", pathLL(a, o.x)], ["l-" + o.ln.id, trackPart(o.ln, o.x, o.y)], ["l-route", pathLL(o.y, to)]];
  for (const [c, ll] of segs) { const w = c === "l-route"; Lf.polyline(ll, { className: "l-case", weight: w ? 9 : 12, interactive: false }).addTo(routeLy); Lf.polyline(ll, { className: c, weight: w ? 5 : 7, dashArray: w ? "1 9" : null, lineCap: "round", interactive: false }).addTo(routeLy); }
  if (fit) { const q = pad(); map.fitBounds(Lf.latLngBounds(segs.flatMap(s => s[1])).pad(.05), { ...q, paddingTopLeft: [q.paddingTopLeft[0] + 20, q.paddingTopLeft[1] + 75] }); } // oben Platz fuer den hohen Zielmarker
}

/* ---------- Standort ---------- */
let watch = null;
function startGps(center) {
  if (!navigator.geolocation) return toast("Dieser Browser liefert keinen Standort.");
  if (watch != null) { if (gps) gps.in ? centerOn(gps.ll) : toast("Du bist nicht im Park. Ich rechne ab dem Haupteingang."); return; }
  let first = center; $("#gps").classList.add("on");
  watch = navigator.geolocation.watchPosition(p => {
    const ll = [p.coords.latitude, p.coords.longitude], n = nearest(ll), was = gps, inn = n.off < 120; gpsErr = "";
    gps = { ll, acc: p.coords.accuracy, node: n.node, off: Math.min(n.off, 60), in: inn };
    S.gps = true; if (inn) S.man = null; save();
    if (first) { first = false; inn ? centerOn(ll) : toast("Du bist nicht im Park. Ich rechne ab dem Haupteingang."); }
    if (!was || was.in !== inn || dist(was.at, ll) > 12) { gps.at = ll; moved(); } else { gps.at = was.at; gps.node = was.node; gps.off = was.off; if (inn) { meMk.setLatLng(ll); accC.setLatLng(ll).setRadius(gps.acc); } }
  }, e => {
    if (e.code === 1) { stopGps(); S.gps = false; save(); gpsErr = "Standort nicht erlaubt"; toast("Standort ist nicht freigegeben. Erlaube ihn in den Browser-Einstellungen oder setze ihn unter Einstellungen von Hand."); }
    else gpsErr = "Kein GPS-Signal";
    drawStatus();
  }, { enableHighAccuracy: true, maximumAge: 5000, timeout: 20000 });
}
function stopGps() { if (watch != null) navigator.geolocation.clearWatch(watch); watch = null; gps = null; $("#gps").classList.remove("on"); }
function moved() { TR = {}; update(); }

/* ---------- Oberflaeche ---------- */
const I = {
  star: '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 3.5l2.6 5.4 5.9.8-4.3 4.1 1 5.9-5.2-2.8-5.2 2.8 1-5.900L3.5 9.700l5.900-.8z"/></svg>',
  chk: on => `<svg viewBox="0 0 24 24" aria-hidden="true"><rect x="4" y="4" width="16" height="16" rx="5"/>${on ? '<path d="M8 12.300l2.800 2.700L16 9.500"/>' : ""}</svg>`,
};
function waitBox(r) {
  const s = stat(r);
  if (s.s === "down") return '<span class="w x">Störung</span>';
  if (s.s === "closed") return `<span class="w x">${r.winter ? "Winter zu" : "zu"}</span>`;
  return s.w != null ? `<span class="w">${s.w}<small>Min warten</small></span>` : "";
}
const ridden = id => { const n = runs(id).length; return n ? ` · <b class="okt">✓ ${times(n)} gefahren</b>` : ""; };
function rideRow(r, o = {}) {
  const w = S.wish[r.id], tr = travelTo(r).best;
  const btn = o.check ? `<button type="button" class="ico chk" data-act="done" data-id="${r.id}" aria-label="${esc(r.name)} erledigt">${I.chk()}</button>`
    : `<button type="button" class="ico star ${w ? "on" : ""} ${w === 2 ? "must" : ""}" data-act="wish" data-id="${r.id}" aria-pressed="${!!w}" aria-label="${esc(r.name)} auf die Wunschliste">${I.star}</button>`;
  return `<li class="row ${isDone(r.id) ? "done" : ""}">${btn}<button type="button" class="go" data-act="ride" data-id="${r.id}"><span class="tx"><strong>${esc(r.name)}</strong><small>${esc(P.areas[r.area].name)} · ${viaTxt(tr)}${unfit(r) ? " · " + unfit(r) : ""}${vlOf(r.id) ? ` · <b class="vlt">VirtualLine ${S.vl[r.id].a} bis ${S.vl[r.id].b}</b>` : ""}${o.note ? " · " + o.note : ""}${ridden(r.id)}</small></span>${waitBox(r)}</button></li>`;
}
const nextStops = (ln, x, y) => { const s = stopsOf(ln), i = s.indexOf(x), o = []; for (let k = 1; k < s.length; k++) { const n = s[(i + k) % s.length]; if (n === y) break; o.push(n.name); } return o; };
function steps(o, name, extra = "") {
  const li = (c, v, a, b) => `<li class="${c}" style="--v:var(--${v})"><strong>${a}</strong><small>${b}</small></li>`;
  const m = x => Math.round(x / 10) * 10 + " m", arr = `Ankunft etwa ${hm(now().m + o.t)}${extra}`;
  if (o.mode === "walk") return `<ol class="steps">${li("", "far", "Zu Fuß gehen", `${mm(o.t)}, ${m(o.m)}`)}${li("", "far", esc(name), arr)}</ol>`;
  const via = nextStops(o.ln, o.x, o.y);
  return `<ol class="steps">${li("", "far", `Zur Station ${esc(o.x.name)}`, `${mm(walkMin(o.m1))} zu Fuß, ${m(o.m1)}`)}${li("ride", o.ln.id, `In ${o.ln.id === "ep" ? "den EP-Express" : o.ln.id === "pb" ? "die Panoramabahn" : "die Monorail"} einsteigen`, `${o.waitLive ? "aktuell" : "geschätzt"} ${mm(o.wait)} warten, ${mm(o.ride)} fahren${via.length ? `, über ${via.map(esc).join(" und ")}` : ", nächster Halt"}`)}${li("", "far", `In ${esc(o.y.name)} aussteigen`, `${mm(walkMin(o.m2))} zu Fuß, ${m(o.m2)}`)}${li("", "far", esc(name), arr)}</ol>`;
}
function routeBlock(to, name) {
  const t = travel(me(), to), cur = routeMode === "walk" ? t.walk : t.trains.find(x => x.x.id + x.y.id === routeMode) || t.best;
  const p = me().kind, opt = (k, o, l) => o ? `<button type="button" class="opt" data-act="mode" data-m="${k}" aria-pressed="${cur === o}"><span>${l}<small>${Math.round(o.m / 10) * 10} m Fußweg</small></span><b>${mm(o.t)}</b></button>` : "";
  return { cur, html: `<h3>Weg ab ${p === "gps" ? "deinem Standort" : p === "man" ? "dem gesetzten Punkt" : "Haupteingang"}</h3><div class="opts">${opt("walk", t.walk, "Zu Fuß")}${t.trains.map(x => opt(x.x.id + x.y.id, x, `${x.ln.name}: ${esc(x.x.name)} bis ${esc(x.y.name)}`)).join("")}</div>${steps(cur, name)}` };
}
const legend = () => `<p class="legend"><span class="lg-goal">Ziel</span><span class="lg-wish">Wunsch</span><span style="--v:var(--near)">bis ${NEAR_MIN} Min zu Fuß</span><span style="--v:var(--far)">weiter zu Fuß</span>${Object.values(P.lines).map(l => S.set[l.id] ? `<span style="--v:var(--${l.id})">${l.name}</span>` : "").join("")}<span style="--v:var(--off)">zu</span></p>`;

const skipBtn = sh => nb("skip", `data-id="${sh.id}" data-t="${sh.t}"`, SYM.x, sh.alt ? `Auslassen, lieber ${sh.alt}` : "Show auslassen");
const PIC = {
  M: ["Mahlzeit", "M7 3v18M4 3v5a3 3 0 0 0 6 0V3M17 21V3c-2.5 1.5-3.5 5-3.5 9.5H17"], F: ["Fingerfood", "M4 10.5C4 7 7.5 5 12 5s8 2 8 5.5zM3 14h18M5 17.5h14c0 1.5-1 2.5-2.5 2.5h-9C6 20 5 19 5 17.5z"],
  K: ["Kaffee", "M4 9h13v6a5 5 0 0 1-5 5H9a5 5 0 0 1-5-5zM17 10.5h1.5a2.5 2.5 0 0 1 0 5H17M8 3v3M12.5 3v3"], T: ["Kuchen, Gebäck", "M3 12l12-7c3.5 1 6 3.5 6 7zM3 12v7h18v-7M3 15.5h18"],
  S: ["Süßes, Eis", "M7 10a5 5 0 1 1 10 0M5.5 10h13L12 21.5z"], D: ["Getränke", "M6 4h12l-1.5 16h-9zM6.700 10h10.600"],
};
const pic = k => `<svg viewBox="0 0 24 24" aria-hidden="true"><path d="${PIC[k][1]}"/></svg>`;
const pics = f => f.pics ? `<span class="pics" role="img" aria-label="${[...f.pics].map(k => PIC[k][0]).join(", ")}">${[...f.pics].map(k => `<span title="${PIC[k][0]}">${pic(k)}</span>`).join("")}</span>` : "";
const segBrk = (k, o) => `<div class="seg">${o.map(([v, l]) => `<button type="button" data-act="brk" data-k="${k}" data-v="${v}" aria-pressed="${String(S.brk[k]) === v}">${l}</button>`).join("")}</div>`;
const seat = f => f.drin === 2 ? "Plätze drinnen" : f.drin ? "vermutlich Plätze drinnen" : "eher draußen";
const KIND = { R: "Restaurant", C: "Café/Bar", S: "Imbiss" }, OPEN = { open: "offen", unknown: "Öffnung unbekannt", closed: "zu", plan: "" };
const placeRow = (x, n) => `<li class="row">${n ? `<span class="num">${n}</span>` : ""}<button type="button" class="go" data-act="place" data-id="${x.f.id}"><span class="tx"><strong>${esc(x.f.name)}</strong><small>${[S.done[x.f.id] && "✓ erledigt", KIND[x.f.art], seat(x.f), OPEN[x.s]].filter(Boolean).join(" · ")}</small><small>${esc(x.f.note)}</small>${pics(x.f)}</span><span class="w">${Math.max(1, Math.round(walkMin(x.m)))}<small>Min zu Fuß</small></span></button></li>`;
function vBreak() {
  const b = S.brk, ps = places(), since = Math.max(0, Math.round(now().m - b.m)), sh = nextFix(), bs = benches(), rest = b.mode === "rest", zu = P.food.filter(f => !f.zu && fits(f) && fstat(f) === "closed").length;
  let h = `<div class="brk"><h2>${rest ? "Pause" : "Essen und Trinken"}${(rest || b.min) && since > 0 ? ` seit ${since} Min` : ""}${b.min ? `${since > 0 ? " von" : ","} ${b.min}${since > 0 ? "" : " Min"}` : ""}</h2><button type="button" class="btn main" data-act="brkend">${rest ? "Pause beenden" : "Fertig"}</button></div>${rest ? "" : segBrk("mode", MODES)}`;
  if (!rest) h += `<div class="pf"><button type="button" class="chip" data-act="brk" data-k="drin" aria-pressed="${!!b.drin}">Drinnen</button>${Object.keys(PIC).map(k => `<button type="button" class="chip" data-act="brk" data-k="pic" data-v="${k}" aria-pressed="${b.pic === k}">${pic(k)}${PIC[k][0]}</button>`).join("")}</div>`;
  if (sh) { const leave = sh.m - SHOW_BUFFER - trip(sh).t; h += `<p class="muted" style="margin-top:12px">${sh.kind === "vl" ? `VirtualLine für ${esc(sh.show.name)}: ${sh.t} bis ${sh.bt}.` : sh.kind === "eat" ? `Essen geplant: ${sh.any ? "" : `${esc(sh.show.name)}, `}${sh.t} Uhr.` : `${esc(sh.show.name)} beginnt um ${sh.t}.`} ${leave > now().m ? `Ihr habt Zeit bis ${hm(leave)}.` : "Dafür müsstet ihr jetzt los."}</p>`; }
  if (rest) {
    h += `<h3>Nächste Sitzbänke</h3><ul>${bs.map((x, i) => `<li class="row"><span class="num">${i + 1}</span><button type="button" class="go" data-act="bench" data-id="${x.i}"><span class="tx"><strong>${bank(x.n)}</strong><small>draußen · ${Math.max(10, Math.round(x.m / 10) * 10)} m</small></span><span class="w">${Math.max(1, Math.round(walkMin(x.m)))}<small>Min zu Fuß</small></span></button></li>`).join("")}</ul>`;
    h += `<div class="btns"><button type="button" class="btn" data-act="indoor">Lieber drinnen sitzen: Cafés und Restaurants</button></div>`;
    return { h, route: bs[0] && { mode: "walk", m: bs[0].m, t: walkMin(bs[0].m) }, to: bs[0] };
  }
  h += `<h3>${{ cafe: "Kaffee und Kuchen", meal: "Restaurants", snack: "Imbisse", all: "Alles zu essen und zu trinken" }[b.mode]}: ${ps.length} ${isOpen() || S.set.demo ? "zur Auswahl" : "im Park"}</h3>`;
  h += ps.length ? `<ul>${ps.map((x, i) => placeRow(x, i + 1)).join("")}</ul><p class="muted" style="margin-top:12px">${zu ? `${zu} weitere ${zu === 1 ? "hat" : "haben"} gerade zu. ` : ""}Die Symbole zeigen, was der Park zum Angebot schreibt. Gehzeiten sind gemütlich gerechnet.</p><p class="muted src"><a href="https://www.europapark.de/de/unbeschwert-schlemmen-und-geniessen" target="_blank" rel="noopener">Vegetarisch, vegan, glutenfrei: Übersicht des Parks</a></p>` : `<p style="margin-top:8px">Dazu ist gerade nichts offen. Nimm einen Filter heraus oder wähle „Alles“.</p>`;
  const t = ps[0]; return { h, route: t && { mode: "walk", m: t.m, t: walkMin(t.m) }, to: t?.f };
}
const PARKURL = "https://www.europapark.de/de/freizeitpark/gastronomie/", ext = (u, t) => `<a class="btn" href="${esc(u)}" target="_blank" rel="noopener">${t}${sym("M9 5h10v10M19 5L6 18")}</a>`;
function vPlace(id) {
  const f = FOOD[id], s = fstat(f), pl = mealOf(id), rb = routeBlock(f, f.name);
  return { h: `${back}<h2>${esc(f.name)}</h2>${facts([[PIC[{ R: "M", C: "K", S: "F" }[f.art]][1], KIND[f.art]], [FCT.pin, P.areas[f.area].name], f.drin ? [INF.in, seat(f)] : [SYM_BANK, seat(f)]])}<p><strong>${{ open: "Hat gerade offen", closed: "Gerade zu", unknown: "Öffnung unbekannt", plan: "Park ist geschlossen" }[s]}</strong></p><p class="muted">${esc(f.note)}</p>${f.pics ? `<p class="pl2">${[...f.pics].map(k => `<span>${pic(k)}${PIC[k][0]}</span>`).join("")}</p>` : ""}${pl ? `<p>Eingeplant: <strong>${pl.at ? `${pl.at} Uhr` : (x => x ? `gegen ${hm(x.s)} Uhr` : "Uhrzeit egal")(tour().items.find(x => x.id === pl.id))}, ${pl.min ? dur(pl.min) : "nur mitnehmen"}</strong>${pl.at ? "" : " (Uhrzeit egal, richtet sich nach eurem Plan)"}</p>` : ""}<div class="acts">${actBtn("mealat", id, INF.dt, pl ? "Ändern" : "Einplanen", pl ? "Geplantes Essen ändern" : "Essen hier einplanen", !!pl)}${actBtn("done", id, SYM.done, "Erledigt", "Erledigt", !!S.done[id], "done")}${hideBtn(id)}</div>${f.url ? `<div class="btns lnk">${f.menu ? ext(f.menu, f.mt) : ""}${ext(PARKURL + f.url, "Fotos und Angebot")}</div><p class="muted src">${f.menu ? `Öffnet die ${f.mt}, die der Park verlinkt, und seine Seite zum Lokal.` : "Öffnet die Seite des Parks. Eine Speisekarte gibt es dort für dieses Lokal nicht."} Dafür braucht ihr Netz.</p>` : ""}${rb.html}`, route: rb.cur, to: f };
}
function vWc(id) {
  const ws = nearWc(), w = ws.find(x => x.i === +id) || (id != null && id !== "" ? { ...P.wc[id], i: +id, name: "Toilette", wc: 1, m: walkM(me(), P.wc[id]) } : ws[0]), o = { mode: "walk", m: w.m, t: walkMin(w.m) }, rest = ws.filter(x => x.i !== w.i).slice(0, 3);
  return { h: `${back}<h2>${w.i === ws[0].i ? "Nächste Toilette" : "Toilette"}</h2><p class="sum"><strong>${mm(o.t)} zu Fuß</strong>${w.bf ? ", rollstuhlgerecht" : ""}</p>${steps(o, "Toilette")}<h3>Weitere in der Nähe</h3><ul>${rest.map(x => `<li class="row"><button type="button" class="go" data-act="wc" data-id="${x.i}"><span class="tx"><strong>Toilette</strong><small>${Math.round(x.m / 10) * 10} m Fußweg${x.bf ? " · rollstuhlgerecht" : ""}</small></span><span class="w">${Math.max(1, Math.round(walkMin(x.m)))}<small>Min zu Fuß</small></span></button></li>`).join("")}</ul>`, route: o, to: w };
}
/* Shops und Services: Shops nach Fussweg, Services je Art mit dem naechsten Standort. Ohne ll ist nur der Themenbereich bekannt, diese stehen am Ende */
const SV = {
  shop: ["Shop", "M5 8.500h14l1 12H4zM8.500 11.500V7a3.500 3.500 0 0 1 7 0v4.500"], aid: ["Erste Hilfe", "M9 3.500h6V9h5.500v6H15v5.500H9V15H3.500V9H9z"], info: ["Information", "M12 21a9 9 0 1 0 0-18 9 9 0 0 0 0 18zM12 11v5.500M12 7.400v.1"],
  lock: ["Schließfächer", "M6 10.500h12v10H6zM8.500 10.500v-3a3.500 3.500 0 0 1 7 0v3M12 14v3"], atm: ["Geldautomat", "M18 6.500A7.300 7.300 0 1 0 18 17.500M3.500 10.300h9.500M3.500 13.700h9.500"],
  pram: ["Kinderwagenverleih", "M3.500 11.500h16a8 8 0 0 1-16 0zM11.500 11.500v-8a8 8 0 0 1 8 8M3.500 11.500L2 8M7.500 21.500a.8.8 0 1 0 0-.1zM15.500 21.500a.8.8 0 1 0 0-.1z"],
  baby: ["Wickelraum", "M9 9.500h6l1 3V20a1.500 1.500 0 0 1-1.500 1.500h-5A1.500 1.500 0 0 1 8 20v-7.500zM9.500 9.500V7h5v2.500M11 7c0-2 .3-4 1-4s1 2 1 4M8 15h3.500M8 18h3.500"],
  smoke: ["Raucherbereich", "M2.500 15h13v4.500h-13zM11.500 15v4.500M18.500 15v4.500M21.500 15v4.500M18.500 12c0-3-3-2.500-3-5 0-1.500.8-2 .8-3.500M21.500 12c0-3.500-2.500-4-2.500-6.500"],
  aed: ["Defibrillator", "M12 20.500C5 15.500 3 12 3 8.800A4.600 4.600 0 0 1 12 7a4.600 4.600 0 0 1 9 1.800c0 3.200-2 6.700-9 11.700zM12.800 8.500l-2.600 4h3.600l-2.600 4"],
  pill: ["Arzneimittelautomat", "M5 13.500L13.500 5a3.900 3.900 0 0 1 5.500 5.500L10.500 19A3.900 3.900 0 0 1 5 13.500zM9.300 9.300l5.500 5.500"], post: ["Briefkasten", "M3 5.500h18v13H3zM3.500 6.500l8.500 7 8.500-7"],
  coin: ["Souvenirmünzen", "M12 20.500a8.500 8.500 0 1 0 0-17 8.500 8.500 0 0 0 0 17zM12 7.500l1.300 2.800 3 .4-2.200 2.100.5 3-2.600-1.500-2.600 1.500.5-3-2.200-2.100 3-.4z"],
};
const SVT = { smoke: "Rauchen ist im Park nur in acht ausgewiesenen Bereichen erlaubt, auch E-Zigaretten.", aed: "Im Notfall 112 anrufen und Mitarbeiter ansprechen.", coin: "Automat, der Münzen mit Parkmotiv prägt." };
let svcTab = "shop";
const spotName = x => x.typ === "shop" ? x.name : `${SV[x.typ][0]}, ${x.name}`;
const spots = l => { const a = me(); return l.filter(x => !x.hotel || S.set.hotel).map(x => ({ x, m: x.ll ? walkM(a, x) : Infinity })).sort((p, q) => (p.m > q.m) - (p.m < q.m)); };
const spotRow = ({ x, m }, name, sub) => `<li class="row"><button type="button" class="go" data-act="spot" data-id="${x.id}"><span class="svi">${sym(SV[x.typ][1])}</span><span class="tx"><strong>${esc(name)}</strong>${sub ? `<small>${esc(sub)}</small>` : ""}</span>${x.ll ? `<span class="w">${Math.max(1, Math.round(walkMin(m)))}<small>Min zu Fuß</small></span>` : ""}</button></li>`;
const areaSub = (x, n = P.areas[x.area].name) => [n !== x.name && n, !x.ll && "genauer Ort unbekannt"].filter(Boolean).join(" · ");
function vSvc() {
  const shop = svcTab === "shop", seg = `<div class="seg slim">${[["shop", "Shops"], ["serv", "Services"]].map(([v, l]) => `<button type="button" data-act="svctab" data-v="${v}" aria-pressed="${svcTab === v}">${l}</button>`).join("")}</div>`;
  const rows = shop ? spots(P.shops).map(o => spotRow(o, o.x.name, areaSub(o.x))) : Object.keys(SV).slice(1).map(t => { const l = spots(P.serv.filter(x => x.typ === t)); return spotRow(l[0], SV[t][0], l[0].x.name + (l.length > 1 ? ` · ${l.length - 1} weitere` : "")); });
  return { h: `${back}<h2>Shops und Services</h2>${seg}<ul>${rows.join("")}</ul><p class="muted" style="margin-top:12px">${shop ? "Einkäufe bringt der Park auf Wunsch kostenlos zum Haupteingang oder in die Europa-Park-Hotels. Zuletzt galt: bis 16:30 Uhr kaufen, ab 18:30 Uhr abholen." : "Hier steht jeweils der nächste Standort. Nach dem Antippen zeigt die Karte alle."}</p>` };
}
function vSpot(id) {
  const x = SPOT[id], shop = x.typ === "shop", near = x.ll && walkM(me(), x) < 15, rb = x.ll && !near ? routeBlock(x, spotName(x)) : null, more = shop ? [] : spots(P.serv.filter(y => y.typ === x.typ && y !== x));
  return { h: `${back}<h2>${esc(shop ? x.name : SV[x.typ][0])}</h2>${facts([shop ? [SV.shop[1], "Shop"] : [SV[x.typ][1], x.name], x.name !== P.areas[x.area].name && [FCT.pin, P.areas[x.area].name]])}${x.txt ? `<p>${esc(x.txt)}</p>` : ""}${SVT[x.typ] ? `<p class="muted">${SVT[x.typ]}</p>` : ""}`
    + (!x.ll ? `<p>Den genauen Ort kennen wir nicht, nur den Bereich.</p><div class="btns"><button type="button" class="btn" data-act="area" data-id="${x.area}">${esc(P.areas[x.area].name)} auf der Karte zeigen</button></div>` : near ? me().kind === "start" ? "" : `<p class="muted">Ihr seid schon da.</p>` : rb.html)
    + (more.length ? `<h3>Weitere Standorte</h3><ul>${more.map(o => spotRow(o, o.x.name, areaSub(o.x))).join("")}</ul>` : ""), route: rb?.cur, to: rb ? x : null };
}
/* Uebersicht der VirtualLine-Reservierungen */
function vVls() {
  const n = now().m, op = isOpen(), m = nextShow(), btn = (act, id, t, c = "") => `<button type="button" class="btn${c}" data-act="${act}" data-id="${id}">${t}</button>`;
  const list = vlAll().sort((a, b) => a.a - b.a), past = Object.keys(S.vl).filter(id => RIDE[id] && S.vl[id].d === now().d && mins(S.vl[id].b) < n);
  const info = f => { const go = due(f), last = f.b - VL_BUFFER - trip(f).t; return !op ? "" : go > n + 1 ? ` Gegen ${hm(go)} losgehen.` : last >= n ? ` <strong>Jetzt los, spätestens um ${hm(last)}.</strong>` : " <strong>Jetzt sofort los, es wird knapp.</strong>"; };
  const card = (id, h) => `<div class="show"><button type="button" class="hd" data-act="ride" data-id="${id}"><strong>${esc(RIDE[id].name)}</strong><small class="muted">${esc(P.areas[RIDE[id].area].name)}</small></button>${h}</div>`;
  return { h: `${back}<h2>VirtualLine</h2>${op && m ? clashes().map(t => `<div class="alert"><strong>Das wird zeitlich eng</strong><br>${t}</div>`).join("") : ""}`
    + (list.length ? list.map(f => card(f.id, `<p><strong>${f.t} bis ${f.bt} Uhr.</strong>${info(f)}</p><div class="btns">${btn("vl", f.id, "Ändern")}${btn("vldel", f.id, "Entfernen")}</div>`)).join("") : `<p class="muted">Noch keine Reservierung eingetragen. Reserviert wird in der offiziellen Europa-Park-App.</p>`)
    + `<div class="btns" style="margin-top:14px"><button type="button" class="btn main" data-act="vl">${list.length ? "Weitere eintragen" : "VirtualLine eintragen"}</button></div>`
    + (past.length ? `<h3>Zeitraum vorbei</h3>${past.map(id => card(id, `<p class="muted">${S.vl[id].a} bis ${S.vl[id].b} Uhr. Seid ihr gefahren?</p><div class="btns">${btn("done", id, "Ja, abhaken")}${btn("vldel", id, "Nein")}</div>`)).join("")}` : "") };
}
function vBench(id) {
  const bs = benches(), x = P.bank[id], b = bs.find(o => o.i === +id) || (x ? { ...x, i: +id, n: 1, t0: 1, m: walkM(me(), x) } : bs[0]), rb = routeBlock(b, "Sitzbank");
  return { h: `${back}<h2>${bank(b.n)}</h2><p class="muted">Draußen. Ob gerade ein Platz frei ist, weiß die App nicht.</p>${rb.html}`, route: rb.cur, to: b };
}
/* Hinweis auf der Karte: nah und kaum Wartezeit */
let flashId = null, flashAt = 0; const flashSeen = {};
function flash() {
  const el = $("#flash"), sp = spont(), sh = nextFix(), t = Date.now();
  const quiet = S.brk || view || me().kind === "start" || (!wide() && snap === 2) || (sh && due(sh) - now().m < 20);
  if (flashId && (!sp.some(r => r.id === flashId) || t - flashAt > 180000)) { flashSeen[flashId] = t; flashId = null; }
  if (!flashId && !quiet && t - flashAt > 480000) { const r = sp.find(r => !flashSeen[r.id] || t - flashSeen[r.id] > 3600000); if (r) { flashId = r.id; flashAt = t; } }
  const on = flashId && !quiet; if (!on) { el.hidden = true; return; }
  const r = RIDE[flashId], h = `<button type="button" class="fl" data-act="ride" data-id="${r.id}"><small>Spontan mitnehmen?</small><strong>${esc(r.name)}</strong><span>${mm(travelTo(r).walk.t)} zu Fuß, ${stat(r).w ? `${stat(r).w} Min warten` : "keine Wartezeit"}</span></button><button type="button" class="ico" data-act="noflash" aria-label="Hinweis schließen"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M6 6l12 12M18 6L6 18"/></svg></button>`;
  if (el._h !== h) { el._h = h; el.innerHTML = h; } el.hidden = false;
}
/* Hinweise auf Reservierungen, die sich mit der eingeplanten Show nicht vertragen */
function clashes() {
  const s = nextShow(); if (!s) return [];
  return [...vlAll(), ...eatAll()].filter(f => clash(f, s.show, s)).map(f => `${f.kind === "eat" ? `Essen${f.any ? "" : ` bei ${esc(f.show.name)}`} (${f.t} Uhr, ${dur(f.stay)})` : `VirtualLine ${esc(f.show.name)} (${f.t} bis ${f.bt} Uhr)`} und ${esc(s.show.name)} (${s.t} Uhr) lassen sich kaum verbinden.`);
}
/* Kopf der Karte "Als Naechstes": Name, rechts Details und Abhaken als Symbole */
const nb = (act, data, d, label, c = "") => `<button type="button" class="nb ${c}" data-act="${act}" ${data} aria-label="${esc(label)}" title="${esc(label)}">${sym(d)}</button>`;
const nextHead = (over, name, act, id, done, more = "") => `<div class="nh"><div><p class="muted">${over}</p><h2>${esc(name)}</h2></div>${more}${nb(act, `data-id="${id}"`, SYM.info, `Details zu ${name}`)}${done ? nb("done", `data-id="${id}"`, SYM.done, `${name} erledigt`, "ok") : ""}</div>`;
const askBox = (title, sub, btns, c = "ask") => `<div class="${c}"><div class="nh"><div><strong>${title}</strong></div>${btns}</div>${sub ? `<p class="muted">${sub}</p>` : ""}</div>`;
const eatBtn = p => p.min ? nb("restgo", `data-id="${p.id}"`, PIC.M[1], "Wir essen jetzt", "ok") : nb("mealdone", `data-id="${p.id}"`, SYM.done, "Erledigt", "ok"); // nur mitnehmen: gleich abhaken
function vNow() {
  if (S.brk) return vBreak();
  const rk = ranking(), n = now().m, op = isOpen(), sh = op ? nextFix() : null, vl = sh?.kind === "vl", all = P.rides.filter(r => S.wish[r.id]), fin = P.rides.filter(r => isDone(r.id)).sort((a, b) => mins(runs(b.id).at(-1)) - mins(runs(a.id).at(-1))), dn = fin.length;
  let h = "", route = null, to = null; const seen = op && askSeen(), old = op && askVl();
  if (old) h += askBox(`${esc(RIDE[old.id].name)}: Eure VirtualLine bis ${old.b} Uhr ist vorbei. Seid ihr gefahren?`, "", nb("done", `data-id="${old.id}"`, SYM.done, "Ja, abhaken", "ok") + nb("vldel", `data-id="${old.id}"`, SYM.x, "Nein"));
  if (seen) h += askBox(`Habt ihr „${esc(P.shows[seen.id].name)}“ um ${seen.t} gesehen?`, "", nb("seen", `data-id="${seen.id}" data-t="${seen.t}"`, SYM.done, "Ja, abhaken", "ok") + nb("unseen", `data-id="${seen.id}"`, SYM.x, "Nein, später"));
  const pr = op && pauses().find(p => n >= p.m - REST_EARLY);
  if (pr) h += askBox(`Zeit für eure Pause: ${pr.at} Uhr, ${dur(pr.min)}`, "", nb("restgo", `data-id="${pr.id}"`, SYM_BANK, "Pause starten", "ok") + nb("restskip", `data-id="${pr.id}"`, SYM.x, "Auslassen"));
  const bad = clashes()[0]; if (op && bad) h += `<div class="alert"><strong>Das wird zeitlich eng</strong><br>${bad}</div>`;
  const fm = op && !ahead() && tour().items[0]; // Essen ohne feste Uhrzeit ist laut Plan jetzt dran
  const eatAsk = (t, sub, f, p, any) => askBox(t, sub, nb(any ? "eat" : "place", `data-id="${f}"`, any ? SYM.find : FCT.pin, any ? "Lokal aussuchen" : "Weg zeigen") + eatBtn(p) + nb("restskip", `data-id="${p.id}"`, SYM.x, "Auslassen"));
  if (fm?.k === "eat" && !fm.p.at && !fm.over) h += eatAsk(fm.x ? `Jetzt passt ${esc(fm.x.name)} gut` : "Jetzt passt eine Essenspause gut", `${fm.x ? `${viaTxt(fm.tr)}, ` : ""}${fm.p.min ? `${dur(fm.p.min)} eingeplant` : "nur mitnehmen"}. Fahrt ihr erst weiter, rückt es nach hinten.`, fm.p.f, fm.p, !fm.x);
  if (!op && logOf().length) h += `<div class="next" style="margin-bottom:12px"><p class="muted">Euer Tag im Park</p><h2>${tally(logOf())}</h2><div class="btns"><button type="button" class="btn main" data-act="day">Rückblick ansehen</button></div></div>`;
  const asks = h, go = rk.filter(x => !x.off), top = go[0], vlGo = vl && (n >= due(sh) || !top || top.late); // jetzt zur Reservierung
  if (vl && !vlGo) h += `<p class="muted" style="margin-bottom:10px">VirtualLine: ${esc(sh.show.name)}, ${sh.t} bis ${sh.bt} Uhr. Gegen ${hm(due(sh))} losgehen.</p>`;
  else if (sh?.kind === "eat") {
    const t = trip(sh), leave = sh.a - t.t, nm = esc(sh.show.name);
    h += leave - n < 15 ? eatAsk(sh.any ? `Zeit fürs Essen um ${sh.t} Uhr` : `${leave <= n ? "Jetzt los" : `In ${mm(leave - n)} los`}: ${nm}, ${sh.t} Uhr`, "", sh.show.id, sh.p, sh.any)
      : `<p class="muted" style="margin-bottom:10px">Essen um ${sh.t} Uhr${sh.any ? ", Lokal noch offen" : `: ${nm}. Spätestens ${hm(leave)} losgehen`}.</p>`;
  }
  else if (sh && !vl) {
    const t = trip(sh), leave = sh.m - SHOW_BUFFER - t.t;
    if (leave - n < 15) h += askBox(`${leave <= n ? "Jetzt los" : `In ${mm(leave - n)} los`}: ${esc(sh.show.name)}`, `${sh.t} Uhr, ${esc(sh.show.ort)}. ${viaTxt(t)}${sh.alt ? `. Ausweichtermin: ${sh.alt}` : ""}`, nb("show", `data-id="${sh.id}"`, FCT.pin, "Weg zeigen") + skipBtn(sh), "alert");
    else h += `<p class="muted" style="margin-bottom:10px">Deine nächste Show: ${esc(sh.show.name)}, ${sh.t} Uhr. Spätestens ${hm(leave)} losgehen.${sh.alt ? ` Ausweichtermin: ${sh.alt}.` : ""}</p>`;
  }
  if (vlGo) {
    const t = trip(sh), wait = Math.round(due(sh) - n), last = sh.b - VL_BUFFER - t.t, st = stat(sh.show); route = t; to = sh.show;
    h += `<div class="next">${nextHead("Als Nächstes mit VirtualLine", sh.show.name, "ride", sh.id, 1)}<p class="sum"><strong>${sh.t} bis ${sh.bt} Uhr</strong>, ${esc(P.areas[sh.show.area].name)}. ${wait > 1 ? `${top ? `Vorher passt ${S.ord ? esc(top.r.name) : "keine Fahrt von deiner Liste"} ${S.ord ? "nicht mehr" : "mehr"} sicher hinein. ` : ""}Losgehen reicht um ${hm(due(sh))}.` : last >= n ? `Jetzt los, spätestens um ${hm(last)}.` : "Jetzt sofort los, es wird knapp."}${st.s === "down" || st.s === "closed" ? ` <span style="color:var(--warn)">Wird gerade als ${st.s === "down" ? "gestört" : "geschlossen"} gemeldet.</span>` : ""}</p>${steps(t, sh.show.name)}</div>`;
  }
  else if (!all.length && dn) h += `<div class="next"><h2>Alles geschafft!</h2><p>${dn === 1 ? "1 Attraktion" : `${dn} Attraktionen`} gefahren. Ihr wollt noch einmal? Tippt auf den Stern, dann ist die Attraktion wieder im Plan.</p></div>`;
  else if (!all.length) h += `<div class="next"><h2>Stell deine Wunschliste zusammen</h2><p>Markiere unter „Attraktionen“ alles mit einem Stern, was du fahren möchtest. Hier steht dann immer, was als Nächstes am besten passt.</p><div class="btns"><button type="button" class="btn main" data-tab="rides">Attraktionen auswählen</button></div></div>`;
  else if (!top) h += `<div class="next"><h2>Gerade ist nichts davon offen</h2><p>Sobald eine Attraktion deiner Liste öffnet, steht sie hier.</p></div>`;
  else if (top.late && sh.kind === "eat") {
    if (!sh.any) { route = trip(sh); to = FOOD[sh.show.id]; }
    h += `<div class="next"><p class="muted">Als Nächstes</p><h2>${sh.any ? "Essen" : esc(sh.show.name)}</h2><p class="sum">Geplant um ${sh.t} Uhr, ${esc(sh.show.ort)}. Vorher passt ${S.ord ? `${esc(top.r.name)} nicht mehr` : "keine Fahrt von deiner Liste mehr"} sicher hinein.</p>${sh.any ? "" : steps(route, sh.show.name)}</div>`;
  }
  else if (top.late) {
    const t = trip(sh); route = t; to = sh.show;
    h = asks + `<div class="next">${nextHead("Als Nächstes", sh.show.name, "show", sh.id, 0, skipBtn(sh))}<p class="sum">Beginn ${sh.t} Uhr, ${esc(sh.show.ort)}. Vorher passt ${S.ord ? `${esc(top.r.name)} nicht mehr` : "keine Fahrt von deiner Liste mehr"} sicher hinein.</p>${steps(t, sh.show.ort)}</div>`;
  }
  else {
    route = top.tr; to = top.r;
    const tx = top.st.w != null ? `${mm(top.tr.t)} Weg und ${top.st.w} Min warten` : `${mm(top.tr.t)} Weg${op ? ", keine Live-Wartezeit" : ""}`;
    h += `<div class="next">${nextHead(op ? "Als Nächstes" : "Guter Start ab " + (me().kind === "start" ? "Haupteingang" : "hier"), top.r.name, "ride", top.r.id, 1)}<p class="sum">${esc(P.areas[top.r.area].name)}. ${tx}.${unfit(top.r) ? ` <span style="color:var(--warn)">${unfit(top.r)}.</span>` : ""}</p>${steps(top.tr, top.r.name, top.st.w != null ? `, dran gegen ${hm(n + top.total)}` : "")}</div>`;
  }
  const rest = top?.late || vlGo ? go : go.slice(1), off = rk.filter(x => x.off);
  const nrOf = x => tour().nr.get(x.r)?.n ?? 999; rest.sort((a, b) => nrOf(a) - nrOf(b));
  const res = vlAll().filter(f => !(vlGo && f.id === sh.id));
  if (res.length) h += `<h3>Mit VirtualLine reserviert</h3><ul>${res.map(f => rideRow(f.show, { check: 1 })).join("")}</ul>`;
  if (rest.length) h += `<h3>Danach laut Plan</h3><ul>${rest.map(x => rideRow(x.r, { check: 1, note: x.late ? "knapp vor dem Termin" : "" })).join("")}</ul>`;
  const was = dn ? `<h3>Gefahren: ${dn}</h3><ul>${fin.map(r => rideRow(r)).join("")}</ul>` : ""; if (!all.length) h += was;
  if (op) {
    const near = spont().slice(0, 3);
    if (near.length) h += `<h3>Spontan: nah und kaum Wartezeit</h3><ul>${near.map(r => rideRow(r)).join("")}</ul>`;
  }
  if (off.length) h += `<h3>Gerade nicht möglich</h3><ul>${off.map(x => rideRow(x.r, { check: 1 })).join("")}</ul>`;
  if (all.length) h += was;
  return { h: h + legend(), route, to };
}
const FILT = { all: "Alle", wish: "Wunschliste", ran: "Gefahren", A: "Achterbahnen", I: "Themenfahrten", F: "Fahrgeschäfte", W: "Wasser", K: "Kinder", X: "Winter-Extras" };
const SORT = { near: "Nächste zuerst", wait: "Kürzeste Wartezeit", area: "Nach Bereich" };
function vRides() {
  const q = query.trim().toLowerCase();
  let x = P.rides.filter(r => (filter === "all" || (filter === "wish" ? S.wish[r.id] : filter === "ran" ? runs(r.id).length : r.art === filter)) && (!q || (r.name + " " + P.areas[r.area].name + " " + r.nr).toLowerCase().includes(q)));
  const own = x.filter(r => S.hide[r.id]).length, out = x.filter(r => !S.hide[r.id] && unfit(r) && !S.wish[r.id] && !runs(r.id).length).length; x = x.filter(r => !hidden(r));
  const off = r => ["down", "closed"].includes(stat(r).s) ? 1 : 0;
  const head = `<p class="muted">${x.length} Attraktionen.${Object.keys(S.wish).length ? "" : " Stern antippen: Wunsch, nochmal antippen: Muss, danach wieder aus."}${own ? ` Selbst ausgeblendet: ${own}, zurückholen in den Einstellungen.` : ""}</p>${out ? `<button type="button" class="btn slim" data-act="showall">${showAll ? "Unpassende wieder ausblenden" : `${out} unpassende ausgeblendet. Anzeigen`}</button>` : ""}`;
  if (sort === "area") { const g = Object.groupBy ? Object.groupBy(x, r => r.area) : x.reduce((o, r) => ((o[r.area] ||= []).push(r), o), {}); return { h: head + Object.keys(g).sort((a, b) => P.areas[a].name.localeCompare(P.areas[b].name, "de")).map(a => `<h3>${esc(P.areas[a].name)}</h3><ul>${g[a].map(r => rideRow(r)).join("")}</ul>`).join("") }; }
  x.sort((a, b) => off(a) - off(b) || (sort === "wait" ? (stat(a).w ?? 999) - (stat(b).w ?? 999) : 0) || travelTo(a).best.t - travelTo(b).best.t);
  return { h: head + (x.length ? `<ul>${x.map(r => rideRow(r)).join("")}</ul>` : `<p>Nichts gefunden. ${filter === "wish" ? "Markiere Attraktionen mit einem Stern." : filter === "ran" && !q ? "Tippe bei einer Attraktion auf „Erledigt“, dann steht sie hier." : ""}</p>`) };
}
const expanded = new Set();
function showCard(id, head = true) {
  const s = P.shows[id], ts = timesOf(id), m = now().m, op = isOpen(), t = travelTo({ ...s, id }).best, nx = ts.find(x => x.m > m), past = x => op && x.m <= m, on = x => !!S.plan[id]?.includes(x.t), left = ts.filter(x => !past(x));
  const all = !head || expanded.has(id) || ts.length < 8, few = left.length ? left : ts, vis = all ? ts : ts.filter(x => on(x) || few.indexOf(x) > -1 && few.indexOf(x) < 4), more = ts.length - vis.length;
  return `<div class="show">${head ? `<button type="button" class="hd" data-act="show" data-id="${id}"><strong>${esc(s.name)}</strong><small class="muted">${esc(s.ort)} · ${viaTxt(t)}${op && nx && m + t.t > nx.m ? ` · ${nx.t} schaffst du nicht mehr` : ""}${left.length ? "" : " · heute vorbei"}</small></button>` : left.length ? "" : `<p class="muted" style="margin:6px 0">Heute vorbei</p>`}<div class="times">${vis.map(x => `<button type="button" class="time${past(x) ? " past" : ""}" data-act="plan" data-id="${id}" data-t="${x.t}" aria-pressed="${on(x)}"${past(x) ? ` aria-label="${x.t}, heute vorbei, für den nächsten Tag vormerken"` : ""}>${x.t}</button>`).join("")}${more ? `<button type="button" class="time" data-act="more" data-id="${id}" aria-label="${more} weitere Zeiten zeigen">+${more}</button>` : ""}</div></div>`;
}
const preview = () => timesToday() || S.set.demo ? "" : `<div class="alert">Für heute liegen keine Showzeiten vor. Du siehst die Zeiten vom ${P.vorschau.datum.slice(8)}.${P.vorschau.datum.slice(5, 7)}. als Vorschau, sie können abweichen.</div>`;
function vShows() {
  const m = now().m, op = isOpen(), nx = id => { const p = timesOf(id).find(t => S.plan[id]?.includes(t.t) && (!op || t.m > m))?.m; return p ? p - 2000 : op ? timesOf(id).find(t => t.m > m)?.m ?? 5000 : timesOf(id)[0].m; };
  const tip = [!Object.keys(S.plan).length && "Tippe alle Uhrzeiten an, die euch passen. Die App führt euch zur nächsten, die anderen sind Ausweichtermine.", op && expanded.size && "Graue Zeiten sind heute vorbei. Antippen merkt sie für den nächsten Tag vor."].filter(Boolean).join(" ");
  return { h: preview() + `${tip ? `<p class="muted">${tip}</p>` : ""}` + showIds().sort((a, b) => nx(a) - nx(b)).map(id => showCard(id)).join("") };
}
/* Hund und Kinderwagen: steht im Reiter Bahnen und bei jeder Station */
const PAW = "M12 12.500c-3 0-5.500 2.600-5.500 5.200 0 1.500 1.200 2.500 2.600 2.500 1.100 0 1.900-.5 2.900-.5s1.800.5 2.900.5c1.400 0 2.600-1 2.600-2.500 0-2.600-2.500-5.200-5.500-5.200zM5 13a1.700 2.100 0 1 0 0-4.200 1.700 2.100 0 0 0 0 4.200zM9.300 8.400a1.700 2.200 0 1 0 0-4.400 1.700 2.200 0 0 0 0 4.400zM14.700 8.400a1.700 2.200 0 1 0 0-4.400 1.700 2.200 0 0 0 0 4.400zM19 13a1.700 2.100 0 1 0 0-4.200 1.700 2.100 0 0 0 0 4.200z";
const withUs = l => `${facts([[PAW, "Nur Assistenzhunde"], [SV.pram[1], "Kinderwagen: vor Ort fragen"]])}<p class="muted">Zum Kinderwagen macht der Park keine Angabe. ${l.zug}</p>`;
function vLines() {
  return { h: `<p class="muted">EP-Express und Panoramabahn fahren nur in eine Richtung. Die Reihenfolge unten ist die Fahrtrichtung.</p>` + Object.values(P.lines).map(l => `<section class="line" style="--v:var(--${l.id})"><h2>${l.name}</h2>${photo({ ...l, nr: "bahn-" + l.id })}${withUs(l)}<p class="muted">${S.set[l.id] ? "" : "In den Einstellungen abgeschaltet. "}Ganze Runde ${l.id === "mb" ? "gut 7" : l.loop} Min</p><ol>${stopsOf(l).map(s => { const w = stWait(s); return `<li><button type="button" data-act="station" data-id="${s.id}"><span><strong>${esc(s.name)}</strong> <small class="muted">${mm(walkMin(walkM(me(), s)))} zu Fuß</small></span><span class="muted">${w.closed ? "zu" : w.live ? w.w + " Min warten" : ""}</span></button></li>`; }).join("")}</ol></section>`).join("") };
}
const back = '<button type="button" class="back" data-act="back">‹ Zurück</button>';
/* Knopf mit Symbol und kurzem Wort darunter */
const SYM = {
  best: "M4 20L14.500 9.500M12.500 7.500l4 4M18 2.500v5M15.500 5h5M20.500 12v4M18.500 14h4M7.500 4v4M5.500 6h4", day: "M4.500 6h15v14h-15zM4.500 10.500h15M8.500 3.500v4M15.500 3.500v4M9 15l2.200 2.200 4-4",
  x: "M6 6l12 12M18 6L6 18", minus: "M5.500 12h13", find: "M10.500 17a6.500 6.500 0 1 0 0-13 6.500 6.500 0 0 0 0 13zM15.500 15.500L20.500 20.500",
  info: "M12 21a9 9 0 1 0 0-18 9 9 0 0 0 0 18zM12 11v5.5M12 7.400v.1", edit: "M4 20l1-4.500L16 4.500l3.500 3.500L8.500 19zM13.500 7l3.500 3.500",
  star: "M12 3.5l2.6 5.4 5.9.8-4.3 4.1 1 5.9-5.2-2.8-5.2 2.8 1-5.900L3.5 9.700l5.900-.8z", done: "M4.500 12.500l5 5L19.500 7", vl: "M4 6.500h16v3.500a2 2 0 0 0 0 4v3.500H4V14a2 2 0 0 0 0-4zM14 6.500v2M14 11v2M14 15.500v2",
  hide: "M3 3l18 18M9.900 5.700A9.500 9.500 0 0 1 12 5.500c5 0 8.300 4 9.500 6.500a14 14 0 0 1-2.800 3.700M6.300 7.300A14 14 0 0 0 2.500 12c1.200 2.500 4.500 6.500 9.500 6.500a9.600 9.600 0 0 0 4.500-1.100M9.900 9.900a3 3 0 0 0 4.200 4.200", show: "M2.500 12C3.700 9.500 7 5.500 12 5.500s8.300 4 9.500 6.500c-1.200 2.500-4.500 6.500-9.500 6.500S3.700 14.500 2.500 12zM15 12a3 3 0 1 1-6 0 3 3 0 0 1 6 0z",
};
const sym = d => `<svg viewBox="0 0 24 24" aria-hidden="true"><path d="${d}"/></svg>`;
const actBtn = (act, id, d, word, label, on = null, c = "") => `<button type="button" class="act ${c}${on ? " on" : ""}" data-act="${act}" data-id="${id}" aria-label="${esc(label)}"${on == null ? "" : ` aria-pressed="${on}"`}>${sym(d)}<span>${word}</span></button>`;
const hideBtn = id => S.hide[id] ? actBtn("hide", id, SYM.show, "Einblenden", "Einblenden") : actBtn("hide", id, SYM.hide, "Ausblenden", "Ausblenden");
/* Kurzangaben unter dem Namen: Piktogramm und Text */
const FCT = {
  A: "M2.500 19.500h4c5.500 0 9.500-3.500 9.500-8.500a4.500 4.500 0 0 0-9 0c0 5 4 8.500 9.500 8.500h5", I: "M3.500 8h4v4h9V8h4v8.500h-17zM8 19.500a1 1 0 1 0 0-.1zM16 19.500a1 1 0 1 0 0-.1z", W: "M3.500 12.500h17L18 17H6zM11 12.500V4l5.500 5.500H11M3 20.500c1.500-1.200 3-1.200 4.500 0s3 1.200 4.500 0 3-1.200 4.500 0 3 1.200 4.500 0",
  F: "M12 17.500a7.200 7.200 0 1 0 0-14.400 7.200 7.200 0 0 0 0 14.400zM12 3v14.500M4.800 10.300h14.400M12 10.300L7.500 21.500M12 10.300l4.500 11.200", K: "M4.500 21V4h4.500v3.500c0 6 4 10 11 10.500v3M4.500 8.500H9M4.500 12.500h5.500M4.500 16.500H12", X: "M12 2.500v19M3.800 7.200l16.400 9.600M20.200 7.200L3.800 16.800M9.500 4.500L12 7l2.500-2.500M9.500 19.500L12 17l2.500 2.500",
  pin: "M12 21.500c4.500-5 7-8.500 7-12a7 7 0 1 0-14 0c0 3.500 2.500 7 7 12zM12 12a2.500 2.500 0 1 0 0-5 2.500 2.500 0 0 0 0 5z", ort: "M3 4h18M4.500 4c0 7 0 11-1.500 16h4c2.500-4 3.500-9.500 3.500-16M19.500 4c0 7 0 11 1.500 16h-4c-2.500-4-3.500-9.500-3.500-16",
};
const SYM_BANK = "M4.500 5h15v5h-15zM8 10v4M16 10v4M2.500 14h19M5.500 14v5.500M18.500 14v5.500";
const facts = x => `<ul class="fct">${x.filter(Boolean).map(([d, t, c = ""]) => `<li class="${c}">${sym(d)}<span>${esc(t)}</span></li>`).join("")}</ul>`;
/* Eigene Piktogramme fuer "Mehr Infos" */
const INF = {
  h: "M7 3v18M4.500 5.500L7 3l2.500 2.500M4.500 18.500L7 21l2.500-2.500M13 4h7M13 9h4M13 14h7M13 19h4", mx: "M4 4h16M12 20V8M8.500 11.500L12 8l3.500 3.500", age: "M12 11.500a4 4 0 1 0 0-8 4 4 0 0 0 0 8zM5 20.500c.5-4 3.300-6 7-6s6.500 2 7 6", duo: "M8.500 9a3 3 0 1 0 0-6 3 3 0 0 0 0 6zM17 13a2.200 2.200 0 1 0 0-4.400 2.200 2.200 0 0 0 0 4.400zM3 20.500v-3.500a5 5 0 0 1 9-3M13.500 20.500v-1.500a3.500 3.500 0 0 1 7 0v1.500",
  sw: "M11 6.500a2 2 0 1 0 0-4 2 2 0 0 0 0 4zM9 21.500v-6H7.500l1.500-6.500h3c0 2 4 2.500 4 5.500 0 1.500-1.500 2-3 2v5", bs: "M4 8h12l-3-3M20 16H8l3 3", sr: "M9 8a3 3 0 1 0 0-6 3 3 0 0 0 0 6zM4 21v-5a5 5 0 0 1 9-3M15 17h6M18.500 14.500L21 17l-2.500 2.500",
  in: "M3.500 11L12 4l8.500 7M6 9.500V20h12V9.500", ia: "M9 11V5.500a1.500 1.500 0 0 1 3 0V11l5.500 1.500c1 .3 1.500 1 1.300 2L18 20.500H9.500L6 15.500c-.7-1.200.8-2.300 1.800-1.400L9 15", vr: "M3 8h18v9h-5.500L13.500 14.500h-3L8.500 17H3zM7 12h1.500M15.500 12H17",
  t: "M4 9.500v5h3.500L12 18.500v-13L7.500 9.500zM15.500 9a4 4 0 0 1 0 6M18 6.500a7.500 7.500 0 0 1 0 11", H: "M3 20l6.500-11 4 6 2-3L21 20zM9.500 9V3.500l4 1.700-4 1.800", g: "M12 3v13M7 11.500l5 5 5-5M5 20.500h14", e: "M3 4v16M21 4v16M6 12h4M14 12h4M8 9.500l2.500 2.500L8 14.500M16 9.500L13.500 12l2.500 2.500", d: "M19.500 14.500A8 8 0 1 1 9.500 4.500a6.500 6.500 0 0 0 10 10z",
  l: "M12 7.500a4.500 4.500 0 1 0 0 9 4.500 4.500 0 0 0 0-9zM12 2v2.500M12 19.500V22M2 12h2.500M19.500 12H22M5 5l1.700 1.700M17.300 17.300L19 19M19 5l-1.700 1.700M6.700 17.300L5 19", n: "M4 8c2-2 4-2 6 0s4 2 6 0 3-1.500 4-1M4 13c2-2 4-2 6 0s4 2 6 0 3-1.500 4-1M4 18c2-2 4-2 6 0s4 2 6 0 3-1.500 4-1", f: "M12 21v-9M12 12a3 3 0 1 0-3-3 3 3 0 1 0 3 3zM12 12a3 3 0 1 0 3-3M12 18c2.500 0 4-1.500 4.500-3.500", u: "M12 3v11M12 18.500v.5", w: "M12 3c3.500 4.500 6 7.500 6 11a6 6 0 0 1-12 0c0-3.500 2.500-6.500 6-11z",
  dt: "M12 21a8 8 0 1 0 0-16 8 8 0 0 0 0 16zM12 9v4l2.500 2M9.500 2.500h5", m: "M12 21V4M7 9l5-5 5 5M5 21h14", kmh: "M4.500 18a9 9 0 1 1 15 0M12 14l4-5",
};
const FXN = { l: ["l", "Lichteffekte"], t: ["t", "Laute Töne"], n: ["n", "Rauch, Nebel"], d: ["d", "Dunkelheit"], h: ["H", "Höhe"], u: ["u", "Überraschungen"], g: ["g", "g-Kräfte"], e: ["e", "Enge Räume"], f: ["f", "Düfte"], w: ["w", "Man wird nass"] };
function infoBox(r) {
  const f = r.inf, id = "i" + r.id, on = expanded.has(id); if (!f) return "";
  const pt = ([k, t, c = ""]) => `<li class="${c}">${sym(INF[k])}<span>${t}</span></li>`, grp = (t, x) => x.length ? `<h4>${t}</h4><ul class="pk">${x.map(pt).join("")}</ul>` : "";
  const mx = r.max || f.mx, bis = r.bis, rules = [r.min && ["h", `Ab ${r.min} cm`], mx && ["mx", `Bis ${mx} cm`], (r.age || bis) && ["age", r.age && bis ? `${r.age} bis ${bis} Jahre` : bis ? `Bis ${bis} Jahre` : `Ab ${r.age} Jahren`],
    (f.bc || f.ba) && ["duo", `${[f.bc && `Unter ${f.bc} cm`, f.ba && `unter ${f.ba} Jahren`].filter(Boolean).join(" oder ").replace(/^u/, "U")} nur mit Erwachsenen`],
    f.sw != null && ["sw", ["Für Schwangere geeignet", "Für Schwangere nicht empfohlen", "Für Schwangere verboten"][f.sw], f.sw ? "no" : ""], f.bs && ["bs", "Baby-Switch: Eltern wechseln sich ab"], f.sr && ["sr", "Single Rider: eigene Schlange für Einzelne"]].filter(Boolean);
  const fx = [f.in && ["in", "Drinnen"], f.ia && ["ia", "Zum Mitmachen"], f.vr && ["vr", "Mit VR-Brille"], ...[...(f.fx || "")].map(k => FXN[k])].filter(Boolean);
  const dat = [f.dt && ["dt", `${f.dt} Min Fahrt`], f.m && ["m", `${f.m} m hoch`], f.kmh && ["kmh", `${f.kmh} km/h`], f.g && ["g", `${f.g} g`]].filter(Boolean);
  if (!rules.length && !fx.length && !dat.length) return "";
  return `<button type="button" class="mehr" data-act="info" data-id="${r.id}" aria-expanded="${on}" aria-controls="inf">Mehr Infos${sym("M6 9l6 6 6-6")}</button><div id="inf"${on ? "" : " hidden"}>${grp("Wer darf mit?", rules)}${grp("Was euch erwartet", fx)}${grp("Zahlen", dat)}<p class="muted src">Angaben laut Europa-Park vom 30.12.2026. Es gilt die Tafel am Eingang. <a href="https://www.europapark.de/de/freizeitpark/attraktionen/${f.url}" target="_blank" rel="noopener">Seite des Parks öffnen</a></p></div>`;
}
/* Freies Foto mit Nachweis, sonst ein Symbol je Art */
const KSYM = { A: "M2 19c3 0 4-13 8-13s3 9 6 9 3-5 6-5M2 19h20M10 6v13M16 15v4", I: "M4 20v-8a8 8 0 0 1 16 0v8M4 20h16M9 20v-5a3 3 0 0 1 6 0v5", W: "M4 12h16l-2 5H6zM12 12V4l5 5h-5M3 21c1.500-1.300 3-1.300 4.500 0s3 1.300 4.500 0 3-1.300 4.500 0 3 1.300 4.500 0", F: "M12 3v18M4 9c2-4 14-4 16 0zM6 9v5M18 9v5M5 14h2v2H5zM17 14h2v2h-2zM8 21h8", K: "M5 20V8l5-4v16M10 9c5 0 4 10 10 10M5 12h5M5 16h5", X: "M12 2.500v19M4 7l16 10M20 7L4 17M9.500 4L12 6.500 14.500 4M9.500 20L12 17.500l2.500 2.500" };
const photo = r => r.img ? `<figure class="foto"><img src="bilder/${r.nr}.webp" width="${r.img.w}" height="${r.img.h}" alt="${esc(r.name)}" decoding="async"><figcaption>Foto: <a href="${esc(r.img.src)}" target="_blank" rel="noopener">${esc(r.img.by)}</a>, ${r.img.url ? `<a href="${esc(r.img.url)}" target="_blank" rel="noopener">${esc(r.img.lic)}</a>` : esc(r.img.lic)}, Ausschnitt</figcaption></figure>` : `<div class="foto leer" aria-hidden="true">${sym(KSYM[r.art])}</div>`;
function setHide(id, on) {
  const o = { wish: S.wish[id], plan: S.plan[id], vl: S.vl[id] }; if (on) { S.hide[id] = 1; delete S.vl[id]; delete S.wish[id]; delete S.plan[id]; } else delete S.hide[id];
  save(); return () => { if (on) delete S.hide[id]; else S.hide[id] = 1; for (const k in o) if (o[k]) S[k][id] = o[k]; save(); update(); };
}
const nameOf = id => (RIDE[id] || P.shows[id] || FOOD[id])?.name;
/* Wartezeit ueber den Tag: breiter Balken = letzte Tage, schmaler Balken davor = heute. Stunde antippen zeigt die Werte */
let hourSel = null;
const usualH = (r, H) => { const a = r.typ, i = (H - 11) * 2; return a && i >= 0 && a[i] != null ? Math.round((a[i] + (a[i + 1] ?? a[i])) / 2) : null; };
function todayH(r, H) {
  const n = now(), cur = Math.floor(n.m / 60); if (H > cur) return null;
  if (S.set.demo) { const u = usualH(r, H); return u == null ? null : H === cur ? stat(r).w : Math.round(u * (.7 + (parseInt(r.id.slice(0, 2), 16) + H * 37) % 60 / 100)); }
  if (H === cur && isOpen() && stat(r).w != null) return stat(r).w;
  const D = dayNow(), o = D.o[r.id]?.[H]; return D.h[r.id]?.[H] ?? (o ? Math.round(o[0] / o[1]) : null);
}
function waits(r) {
  if (!r.typ) return ""; const n = now(), h = hours(n.d) || { o: 660, c: 1140 }, op = isOpen(), cur = Math.floor(n.m / 60), x = [];
  for (let H = 11; H * 60 < Math.max(h.c, 1140); H++) x.push({ H, u: usualH(r, H), t: todayH(r, H) });
  const some = x.some(y => y.t != null), max = Math.max(...x.flatMap(y => [y.u || 0, y.t || 0])), step = max > 90 ? 60 : max > 45 ? 30 : max > 20 ? 15 : 10, top = Math.max(step, Math.ceil(max / step) * step), pc = v => (v / top * 100).toFixed(1) + "%";
  const both = x.filter(y => y.t != null && y.u != null), avg = k => both.reduce((a, y) => a + y[k], 0) / both.length, d = both.length ? Math.round(avg("t") - avg("u")) : 0, same = Math.abs(d) < Math.max(4, avg("u") * .15);
  const sel = x.find(y => y.H === hourSel) || (op && x.find(y => y.H === cur)) || x.reduce((a, y) => (y.u ?? 0) > (a.u ?? 0) ? y : a), live = y => op && y.H === cur;
  const say = y => [y.u != null && `sonst etwa ${y.u} Min`, y.t != null && `${live(y) ? "jetzt" : "heute"} ${y.t} Min`].filter(Boolean).join(", ") || "keine Angabe";
  const grid = []; for (let v = step; v <= top; v += step) grid.push(`<i style="--y:${pc(v)}"><span>${v}</span></i>`);
  return `<section class="wt"><h3>Wartezeit über den Tag</h3>${both.length ? `<p><strong>${same ? "Heute etwa wie sonst" : `Heute im Schnitt ${Math.abs(d)} Min ${d > 0 ? "länger" : "kürzer"} als sonst`}</strong></p>` : ""}`
    + `<div class="wt-c"><div class="wt-g" aria-hidden="true">${grid.join("")}</div>${x.map(y => `<button type="button" class="wt-b${live(y) ? " now" : ""}" data-act="hour" data-h="${y.H}" aria-pressed="${y === sel}" aria-label="${y.H} bis ${y.H + 1} Uhr: ${say(y)}"><span>${y.u != null ? `<u style="height:${pc(y.u)}"></u>` : ""}${y.t != null ? `<b style="height:${pc(y.t)}"></b>` : ""}</span><small>${y.H}</small></button>`).join("")}</div>`
    + `<p class="wt-v"><strong>${sel.H} bis ${sel.H + 1} Uhr:</strong> ${say(sel)}</p><p class="wt-k muted"><span class="ku">Letzte Tage</span>${some ? `<span class="kt">Heute</span>` : `<span>Heute noch keine Werte</span>`}</p></section>`;
}
const counter = id => {
  const x = runs(id), t = x.filter(t => t !== "00:00"); return x.length ? `<div class="cnt"><div><strong>Gefahren</strong>${t.length ? `<small class="muted">${t.join(", ")} Uhr</small>` : ""}</div><button type="button" class="nb" data-act="fewer" data-id="${id}" aria-label="Letzte Fahrt wieder entfernen" title="Letzte Fahrt entfernen">${sym(SYM.minus)}</button><b role="status">${x.length}</b></div>` : "";
};
function vRide(id) {
  const r = RIDE[id], s = stat(r), rb = routeBlock(r, r.name), w = S.wish[id], v = vlOf(id);
  const no = unfit(r), f = facts([[FCT[r.art], ART[r.art]], [FCT.pin, P.areas[r.area].name], r.min && [INF.h, `ab ${r.min} cm`, no === "Größe passt nicht" && S.set.kid < r.min ? "no" : ""], r.max && [INF.mx, `bis ${r.max} cm`, no === "Größe passt nicht" && S.set.kid > r.max ? "no" : ""],
    (r.age || r.bis) && [INF.age, r.age && r.bis ? `${r.age} bis ${r.bis} Jahre` : r.bis ? `bis ${r.bis} Jahre` : `ab ${r.age} Jahren`, no === "Alter passt nicht" ? "no" : ""]]);
  const st = s.s === "open" ? s.w != null ? `${s.w} Min Wartezeit` : "Keine Live-Wartezeit" : s.s === "down" ? "Gerade gestört" : s.s === "closed" ? r.winter ? "Im Winter geschlossen" : "Gerade geschlossen" : "Park ist geschlossen";
  return { h: `${back}<h2>${esc(r.name)}</h2>${photo(r)}${r.txt ? `<p class="txt">${esc(r.txt)}</p>` : ""}${f}<p><strong>${st}</strong></p>${v ? `<p>Mit VirtualLine reserviert: <strong>${v.a} bis ${v.b} Uhr</strong></p>` : ""}${r.note && !r.bis ? `<p class="muted">${esc(r.note)}</p>` : ""}${unfit(r) ? `<div class="alert" style="margin-top:8px">${unfit(r)}. Prüfe die Angaben in den Einstellungen oder vor Ort.</div>` : ""}<div class="acts">${actBtn("wish", id, SYM.star, w === 2 ? "Muss" : "Wunsch", w === 2 ? "Muss ich fahren" : w ? "Auf der Wunschliste" : runs(id).length ? "Noch einmal fahren" : "Auf die Wunschliste", !!w, "star" + (w === 2 ? " must" : ""))}${actBtn("done", id, SYM.done, "Erledigt", "Erledigt, Fahrt zählen", null, "done")}${r.vl ? actBtn("vl", id, SYM.vl, "VirtualLine", v ? "VirtualLine ändern" : "VirtualLine eintragen", !!v) : ""}${hideBtn(id)}</div>${counter(id)}${waits(r)}${infoBox(r)}${rb.html}`, route: rb.cur, to: r };
}
function vShow(id) { const s = P.shows[id], rb = routeBlock(s, s.ort); return { h: `${back}<h2>${esc(s.name)}</h2>${facts([[FCT.ort, s.ort], s.ort !== P.areas[s.area].name && [FCT.pin, P.areas[s.area].name]])}${s.txt ? `<p class="txt">${esc(s.txt)}</p>` : ""}${preview()}${showCard(id, false)}<div class="acts">${hideBtn(id)}</div>${rb.html}`, route: rb.cur, to: s }; }
function vStation(id) {
  const s = P.stations[id], l = P.lines[s.line], w = stWait(s), t = { mode: "walk", m: walkM(me(), s) }; t.t = walkMin(t.m);
  const to = stopsOf(l).filter(x => x !== s).map(x => ({ x, r: ((l.frac[l.order.indexOf(x.id)] - l.frac[l.order.indexOf(id)] + 1) % 1) * l.loop })).sort((a, b) => a.r - b.r);
  return { h: `${back}<h2>${l.name}: ${esc(s.name)}</h2><p>${w.closed ? "Gerade geschlossen" : w.live ? `${w.w} Min Wartezeit` : "Keine Live-Wartezeit"}. ${mm(t.t)} zu Fuß.</p>${photo({ ...l, nr: "bahn-" + l.id })}<h3>Von hier aus erreichst du</h3><ul>${to.map(o => `<li class="row"><button type="button" class="go" data-act="station" data-id="${o.x.id}"><span class="tx"><strong>${esc(o.x.name)}</strong></span><span class="w">${Math.round(o.r)}<small>Min Fahrt</small></span></button></li>`).join("")}</ul><h3>Hund und Kinderwagen</h3>${withUs(l)}`, route: t, to: s };
}
function vGate(id) {
  const g = P.gates.find(x => x.id === id), here = walkM(me(), g) < 15, rb = here ? null : routeBlock(g, g.name), day = (w, d) => { const h = hours(d, !!g.hotel); return h ? `<strong>${w} ${hm(h.o)} bis ${hm(h.c)} Uhr</strong>` : sched ? `<strong>${w} geschlossen</strong>` : ""; };
  const t = [day("Heute", now().d), day("Morgen", nextDay(now().d))].filter(Boolean).join("<br>") || "<strong>Öffnungszeit noch nicht geladen</strong>", [l, bad] = liveTxt();
  return { h: `${back}<h2>${g.name}</h2><p>${g.hotel ? "Ein- und Ausgang für Gäste der Europa-Park-Hotels. Er liegt im Bereich Spanien, neben dem Hotel „El Andaluz“." : "Ein- und Ausgang des Parks."}</p><p>${t}</p>${g.hotel ? "" : `<p class="muted"><span${bad ? ' style="color:var(--warn)"' : ""}>${l}</span><br>${posTxt()}</p>`}${!here ? rb.html : me().kind === "start" ? "" : `<p class="muted">Ihr seid schon da.</p>`}`, route: rb?.cur, to: here ? null : g };
}
function vArea(id) {
  const a = P.areas[id], rs = P.rides.filter(r => r.area === id && !hidden(r)), c = { ...nearest(a.c) };
  const st = Object.values(P.stations).filter(s => S.set[s.line] && (!s.hotel || S.set.hotel)).map(s => ({ s, m: walkM(c, s) })).sort((x, y) => (y.s.area === id) - (x.s.area === id) || x.m - y.m).slice(0, 3);
  const sh = showIds().filter(i => P.shows[i].area === id), sp = spots(Object.values(SPOT).filter(x => x.area === id));
  return { h: `${back}<h2>${esc(a.name)}</h2>${st.length ? "<h3>Nächste Stationen</h3>" : ""}<ul>${st.map(({ s, m }) => `<li class="row"><button type="button" class="go" data-act="station" data-id="${s.id}"><span class="tx"><strong>${esc(s.name)}</strong><small><span class="via" style="--v:var(--${s.line})">${P.lines[s.line].name}</span>${s.area === id ? " · in diesem Bereich" : ""}</small></span><span class="w">${Math.max(1, Math.round(walkMin(m)))}<small>Min zu Fuß</small></span></button></li>`).join("")}</ul><h3>Attraktionen</h3><ul>${rs.map(r => rideRow(r)).join("")}</ul>${sh.length ? `<h3>Shows</h3>${sh.map(i => showCard(i)).join("")}` : ""}${sp.length ? `<h3>Shops und Services</h3><ul>${sp.map(o => spotRow(o, o.x.typ === "shop" ? o.x.name : SV[o.x.typ][0], [o.x.typ === "shop" ? "Shop" : o.x.name !== a.name && o.x.name, !o.x.ll && "genauer Ort unbekannt"].filter(Boolean).join(" · "))).join("")}</ul>` : ""}` };
}
/* Tagesrueckblick: was wann gemacht wurde, dazu der Weg auf der Karte. DAYNR = Nummern fuer die Marker */
let DAYNR = new Map();
const spot = y => RIDE[y.id] || P.shows[y.id] || FOOD[y.id] || null, byTime = d => logOf(d).map((y, i) => ({ ...y, i })).sort((a, b) => a.m - b.m);
const dayName = d => d === "demo" ? "Testmodus" : new Intl.DateTimeFormat("de-DE", { weekday: "long", day: "numeric", month: "long", timeZone: "UTC" }).format(new Date(d + "T12:00:00Z"));
const tally = x => { const c = k => x.filter(y => y.k === k).length, o = (n, a, z) => n && `${n} ${n === 1 ? a : z}`; const u = new Set(x.filter(y => y.k === "ride").map(y => y.id)).size; return [u && o(u, "Attraktion", "Attraktionen") + (c("ride") > u ? ` (${c("ride")} Fahrten)` : ""), o(c("show"), "Show", "Shows"), c("eat") && (c("eat") === 1 ? "einmal gegessen" : `${c("eat")}-mal gegessen`), o(c("rest"), "Pause", "Pausen")].filter(Boolean).join(", "); };
/* Geplante Shows, deren Zeit heute vorbei ist und die noch niemand bestaetigt hat */
const maybe = () => Object.keys(S.plan).filter(id => P.shows[id]).flatMap(id => timesOf(id).filter(t => S.plan[id].includes(t.t) && t.m + 5 <= now().m && !isNx(id, t.t)).map(t => ({ id, t: t.t }))).filter(x => isOpen() || timesToday());
const hasDay = () => logOf().length || Object.keys(S.log).some(d => S.log[d].length);
function vDay(id) {
  const d = id || logDay(), x = byTime(d), today = d === logDay(), ask = today ? maybe() : [], old = Object.keys(S.log).filter(k => k !== d && k !== "demo" && S.log[k].length).sort().reverse(); DAYNR = new Map(); let n = 0;
  const li = y => {
    const s = spot(y), nr = s ? ++n : 0, nm = s?.name || (y.k === "rest" ? "Pause" : "Essen"); if (s) DAYNR.has(s) ? DAYNR.get(s).ns.push(nr) : DAYNR.set(s, { n: nr, ns: [nr], s: y.m });
    const sub = [y.k === "show" ? s.ort : s && P.areas[s.area].name, y.k === "eat" && s && "Essen", y.e > y.m && (y.k === "show" ? `bis ${hm(y.e)}` : dur(y.e - y.m))].filter(Boolean).map(esc).join(" · ");
    const pc = s?.img ? `<img src="bilder/${s.nr}.webp" alt="" width="56" height="56" decoding="async">` : sym(y.k === "ride" ? KSYM[s.art] : y.k === "show" ? FCT.ort : y.k === "eat" ? PIC.M[1] : SYM_BANK);
    return `<li class="${y.k}"><span class="dz"><b>${hm(y.m)}</b>${nr ? `<i>${nr}</i>` : ""}</span><${s ? `button type="button" class="go" data-act="${{ ride: "ride", show: "show", eat: "place" }[y.k]}" data-id="${y.id}"` : `div class="go"`}><span class="dp">${pc}</span><span class="tx"><strong>${esc(nm)}</strong>${sub ? `<small>${sub}</small>` : ""}</span></${s ? "button" : "div"}><button type="button" class="ico" data-act="logedit" data-d="${d}" data-i="${y.i}" aria-label="${esc(nm)}, ${hm(y.m)}: Uhrzeit ändern oder entfernen">${sym(SYM.edit)}</button></li>`;
  };
  const rows = x.map(li).join(""), st = x.map(spot).filter(Boolean), m = st.reduce((a, s, i) => i ? a + walkM(st[i - 1], s) : 0, 0), last = Math.max(...x.map(y => y.e || y.m)), ph = [...new Set(st.filter(s => s.img))];
  let h = `${back}<h2>${today ? "Euer Tag" : dayName(d)}</h2>` + (x.length ? `<p class="muted">${today ? `${dayName(d)}, ` : ""}${hm(x[0].m)} bis ${hm(last)} Uhr</p><p class="dsum"><strong>${tally(x)}</strong>${m > 200 ? `<br>Von Punkt zu Punkt etwa ${(m / 1000).toFixed(1).replace(".", ",")} km` : ""}</p><ol class="day">${rows}</ol>` : `<p style="margin-top:8px">${today ? "Hier entsteht euer Tagesrückblick. Hakt Attraktionen und Lokale ab, dann stehen sie hier mit Uhrzeit." : "Für diesen Tag ist nichts mehr eingetragen."}</p>`);
  if (ask.length) h += `<h3>Auch gesehen?</h3>${ask.map(a => `<div class="dask"><span><strong>${esc(P.shows[a.id].name)}</strong><small class="muted">${a.t} Uhr</small></span><button type="button" class="btn" data-act="seen" data-id="${a.id}" data-t="${a.t}" aria-label="${esc(P.shows[a.id].name)} um ${a.t} gesehen">Ja</button><button type="button" class="btn" data-act="skip" data-id="${a.id}" data-t="${a.t}" aria-label="${esc(P.shows[a.id].name)} um ${a.t} nicht gesehen">Nein</button></div>`).join("")}`;
  if (x.length) h += `<p class="muted src">Die Uhrzeit ist die, zu der ihr abgehakt habt. Mit dem Stift ändert ihr sie.</p>`;
  if (old.length) h += `<h3>Frühere Tage</h3><ul>${old.map(k => `<li class="row"><button type="button" class="go" data-act="day" data-id="${k}"><span class="tx"><strong>${dayName(k)}</strong><small>${tally(S.log[k])}</small></span></button></li>`).join("")}</ul>`;
  if (ph.length) h += `<details class="muted src"><summary>Fotonachweise</summary>${ph.map(s => `${esc(s.name)}: <a href="${esc(s.img.src)}" target="_blank" rel="noopener">${esc(s.img.by)}</a>, ${s.img.url ? `<a href="${esc(s.img.url)}" target="_blank" rel="noopener">${esc(s.img.lic)}</a>` : esc(s.img.lic)}`).join("<br>")}</details>`;
  return { h, day: st };
}
/* Weg des Tages auf der Karte, entlang der Fusswege */
function drawDay(st, fit) {
  const ll = st.slice(1).flatMap((s, i) => pathLL(st[i], s)); if (ll.length) for (const [c, w] of [["l-case", 8], ["l-day", 4]]) Lf.polyline(ll, { className: c, weight: w, lineCap: "round", interactive: false }).addTo(routeLy);
  if (fit && st.length) map.fitBounds(Lf.latLngBounds(st.map(s => s.ll)).pad(.12), { ...pad(), maxZoom: 18 });
}
/* Uhrzeit eines Eintrags aendern oder ihn entfernen */
function drawLog(d, i) {
  const y = logOf(d)[i]; if (!y) return; $("#dlg-t").textContent = spot(y)?.name || (y.k === "rest" ? "Pause" : "Essen");
  $("#dlg-body").innerHTML = `<fieldset><legend><label for="lt">Uhrzeit</label></legend><input id="lt" type="time" value="${hm(y.m)}"></fieldset><p id="le" class="alert" role="alert" hidden></p><div class="btns" style="margin:18px 0 6px"><button type="button" class="btn main" data-act="logsave" data-d="${d}" data-i="${i}">Speichern</button><button type="button" class="btn" data-act="logdel" data-d="${d}" data-i="${i}">Aus dem Rückblick entfernen</button></div>`;
  $("#dlg").showModal();
}
function saveLog(d, i, del) {
  const o = { log: S.log, done: S.done, runs: S.runs }, y = logOf(d)[i], v = $("#lt").value.slice(0, 5), m = v && mins(v), err = del ? "" : !v ? "Trage eine Uhrzeit ein." : d === logDay() && m > now().m ? "Diese Uhrzeit kommt erst noch." : "";
  if (err) { $("#le").textContent = err; $("#le").hidden = false; return; }
  logSet(del ? logOf(d).filter(z => z !== y) : logOf(d).map(z => z === y ? { ...y, m, ...(y.e ? { e: y.e + m - y.m } : {}) } : z), d);
  if (y.k === "ride" && d === logDay()) { const x = runs(y.id), k = x.indexOf(hm(y.m)); if (k >= 0) { const z = del ? x.filter((_, j) => j !== k) : x.map((t, j) => j === k ? v : t).sort(); S.runs = { ...S.runs, [y.id]: z }; if (!z.length) delete S.runs[y.id]; } }
  else if (!del && d === logDay() && S.done[y.id]) S.done = { ...S.done, [y.id]: v };
  save(); $("#dlg").close(); update(); toast(del ? "Aus dem Rückblick entfernt." : "Uhrzeit geändert.", "Rückgängig", () => { Object.assign(S, o); save(); update(); });
}
/* Menue unten: markiert = offen */
const drawTabs = () => document.querySelectorAll("#tabs button").forEach(x => x.dataset.tab === tab && !view && snap ? x.setAttribute("aria-current", "page") : x.removeAttribute("aria-current"));
function render(fit) {
  const b = $("#body"), top = b.scrollTop, side = $(".pf")?.scrollLeft;
  const v = view ? { ride: vRide, show: vShow, station: vStation, gate: vGate, area: vArea, place: vPlace, bench: vBench, wc: vWc, svc: vSvc, spot: vSpot, vls: vVls, wx: vWx, day: vDay }[view.k](view.id) : { now: vNow, trip: vPlan, rides: vRides, shows: vShows, lines: vLines }[tab]();
  $("#tools").hidden = !!view || tab !== "rides";
  b.innerHTML = v.h; if (side && $(".pf")) $(".pf").scrollLeft = side; b.scrollTop = fit === undefined ? top : 0;
  drawTabs();
  goal = v.day ? null : v.to || (view || tab !== "now" ? vNow().to : null) || null;
  drawRoute(v.route, v.to, fit === true && !!view); if (v.day) drawDay(v.day, fit === true);
}
function drawChips() { $("#chips").innerHTML = `<button type="button" class="chip" data-act="sort">${SORT[sort]} ⇅</button>` + Object.entries(FILT).map(([k, v]) => `<button type="button" class="chip" data-act="filter" data-f="${k}" aria-pressed="${filter === k}">${v}</button>`).join(""); }
const drawLayers = () => document.querySelectorAll("#ctrl [data-k]").forEach(x => x.setAttribute("aria-pressed", !!S.set[x.dataset.k]));
/* Stand der Live-Daten und des Standorts: steht beim Haupteingang. Auf der Karte erscheint nur, was die Wartezeiten unzuverlaessig macht */
function liveTxt() {
  if (S.set.demo) return ["Testmodus, Zeiten ausgedacht", true];
  if (!live) return netOk ? ["Lade Live-Daten …", false] : ["Offline, noch keine Live-Daten", true];
  const b = berlin(live.at); return [`Live-Daten von ${hm(b.m)} Uhr${b.d !== real().d ? " (nicht heute)" : ""}`, age() > 10 && isOpen()];
}
const posTxt = () => { const p = me().kind; return gpsErr || (p === "gps" ? `GPS auf ${Math.round(gps.acc)} m genau` : p === "man" ? "Standort von Hand gesetzt" : gps ? "Nicht im Park, Start am Haupteingang" : "GPS aus, Start am Haupteingang"); };
function drawStatus() {
  const el = $("#status"), [t, bad] = liveTxt(), w = bad ? t : S.gps && gpsErr ? gpsErr : "", on = el.hidden;
  if (el.textContent !== w) el.textContent = w; el.hidden = !w; if (on !== el.hidden && map.options.maxBounds) limit();
}
/* Knoepfe am Kartenrand und Wetter: markiert = offen, noch einmal tippen schliesst. barFrom = Reiter und Bogen vor dem Oeffnen, dorthin geht es zurueck */
const BAR = { vls: "#vl", svc: "#svc", wc: "#wc", wx: "#wx", pause: "#pause", eat: "#eat" }; let barFrom = null;
const barOn = a => a === "pause" || a === "eat" ? !!S.brk && resting() === (a === "pause") && !["wc", "vls", "wx"].includes(view?.k) && !barOn("svc") : view?.k === a || (a === "svc" && view?.k === "spot" && trail.some(x => x.v.k === a)), barAny = () => Object.keys(BAR).some(barOn);
function barClose(a) {
  const f = barFrom, brk = a === "pause" || a === "eat"; if (brk) { view = null; if (f) tab = f.tab; endBrk(true); save(); moved(); } else while (barOn(a)) goBack();
  if (f?.snap === 0) setSheet(0); if (brk) fitPark();
}
function update(fit) { TOUR = null; if (!view) trail = []; $("#body").classList.toggle("in", !!view); navSoon(); for (const a in BAR) { const x = $(BAR[a]), on = barOn(a); x.classList.toggle("on", on); x.setAttribute("aria-pressed", on); } if (!barAny()) barFrom = null; drawStatus(); drawWx(); render(fit); flash(); drawMap(); }
function open(v, fit = true) {
  routeMode = "best"; hourSel = null; const same = view && view.k === v.k && view.id === v.id; if (!view) mainTop = $("#body").scrollTop; else if (inSheet && !same) trail.push({ v: view, top: $("#body").scrollTop });
  view = v; if (snap === 0) setSheet(1); update(fit); if (v.k === "area" && fit) map.fitBounds(areaLy[v.id].getBounds().pad(.04), padTop(34)); // oben Platz fuer das Namensschild
}
/* Zurueck: trail = Ansichten unter der offenen (aus der Liste heraus geoeffnet; ein Tipp auf der Karte ersetzt nur die offene) */
document.addEventListener("click", e => { inSheet = !!e.target.closest?.("#body"); }, true);
function goBack() { const o = trail.pop(); routeMode = "best"; hourSel = null; view = o ? o.v : null; update(false); $("#body").scrollTop = o ? o.top : mainTop; }
/* Zurueck-Geste des Handys: je offener Ebene (Ansichten, Fenster) ein Eintrag im Verlauf. syncNav gleicht den Verlauf an, popstate schliesst die oberste Ebene */
let navN = history.state?.n || 0, navWait = false, navT = 0;
const layers = () => (view ? trail.length + 1 : 0) + ($("#dlg").open ? 1 : 0);
function syncNav() {
  navT = 0; if (navWait) return; const n = layers();
  if (navN > n) { navWait = true; history.go(n - navN); } else while (navN < n) history.pushState({ n: ++navN }, "");
}
const navSoon = () => { navT ||= setTimeout(syncNav, 0); };
addEventListener("popstate", e => {
  if (location.hash.length > 1) return; navN = e.state?.n || 0;
  if (navWait) { navWait = false; return navSoon(); }
  for (let k = layers() - navN; k > 0; k--) if ($("#dlg").open) $("#dlg").close(); else goBack();
  navSoon();
});
$("#dlg").addEventListener("close", navSoon);
document.addEventListener("click", navSoon);
/* Nach rechts wischen in einer offenen Ansicht: der Inhalt folgt dem Finger, ab einem Viertel der Breite geht es zurueck */
{
  const b = $("#body"); let x0 = null, y0, dx = 0, on = false; const end = go => { if (x0 === null) return; x0 = null; b.classList.remove("zieh"); b.style.transform = ""; if (go) { goBack(); navSoon(); } on = false; dx = 0; };
  b.addEventListener("touchstart", e => { if (x0 !== null || e.touches.length > 1) return end(false); if (!view || e.target.closest(".pf,input,select")) return; x0 = e.touches[0].clientX; y0 = e.touches[0].clientY; dx = 0; on = false; }, { passive: true });
  b.addEventListener("touchmove", e => {
    if (x0 === null) return; dx = e.touches[0].clientX - x0; const dy = Math.abs(e.touches[0].clientY - y0);
    if (!on) { if (dy > 10 && dy > dx * .7) return end(false); if (dx < 12) return; on = true; b.classList.add("zieh"); }
    b.style.transform = `translateX(${Math.max(0, dx)}px)`;
  }, { passive: true });
  b.addEventListener("touchend", () => end(on && dx > Math.min(120, b.clientWidth * .25)));
  b.addEventListener("touchcancel", () => end(false));
}
let mainTop = 0; // Scrollstand der Hauptansicht, waehrend Details offen sind
function fitBreak() { const x = resting() ? benches().map(b => b.ll) : places().slice(0, 5).map(p => p.f.ll); if (x.length) map.fitBounds(Lf.latLngBounds([me().ll, ...x]).pad(.15), { ...pad(), maxZoom: 18.5 }); }
let tt;
function toast(txt, label, fn, ms) {
  const d = document.createElement("div"); d.append(txt);
  if (label) { const b = document.createElement("button"); b.type = "button"; b.textContent = label; b.onclick = () => { fn(); d.remove(); }; d.append(b); if (ms) { const x = document.createElement("button"); x.type = "button"; x.textContent = "Nein"; x.onclick = () => d.remove(); d.append(x); } } else d.style.paddingRight = "16px";
  const box = $("#toast"); while (box.children.length > 1) box.firstChild.remove(); box.append(d); setTimeout(() => d.remove(), ms || (label ? 9000 : 5000)); return d;
}

/* Frage in einer Meldung (d aus toast): verschwindet nach 5 Sekunden von selbst, der Rest der Meldung bleibt. Aeltere Meldungen weichen */
function toastAsk(d, q, fn) {
  const s = document.createElement("span"), btn = (l, f) => { const b = document.createElement("button"); b.type = "button"; b.textContent = l; b.onclick = f; return b; };
  while (d.previousSibling) d.previousSibling.remove(); s.className = "tq"; s.append(q, btn("Ja", () => { d.remove(); fn(); }), btn("Nein", () => s.remove())); d.classList.add("ask"); d.append(s); setTimeout(() => s.remove(), 5000);
}
/* Beste Reihenfolge suchen. ask = nach "Erledigt" angeboten: Fortschritt steht dann in einer Meldung, weil der Plan nicht offen sein muss */
function reorder(ask) {
  if (searching) return; searching = true; const b = $("#body [data-act=best]"), info = ask && toast("Plan wird neu berechnet …", null, null, 15000); if (b) b.disabled = true;
  const say = t => { const x = $("#body [data-act=best] span"); if (x) x.textContent = t; if (info) info.firstChild.data = `Plan wird neu berechnet … ${t.includes("%") ? t : ""}`; }; say("Sucht …"); const key = () => JSON.stringify([S.wish, S.done, S.hide, S.plan, S.vl, S.rest, S.ord, S.tday, S.set, S.runs]), k = key(), o = S.ord;
  bestOrder(null, p => searching && say(`${Math.round(p * 100)} %`)).then(r => {
    searching = false; info?.remove(); const a = r.old, z = r.T; update(); if (key() !== k) return ask ? toast("Inzwischen hat sich euer Plan geändert.", "Neu berechnen", () => reorder(true)) : toast("Du hast währenddessen etwas geändert. Bitte noch einmal suchen.");
    if (r.win < 2) return toast("Deine Reihenfolge ist schon die beste, die ich finde.");
    S.ord = [...r.ids, ...a.skip.map(x => x.id)]; save(); update();
    const late = T => T.items.filter(x => x.over).length, w = late(a) - late(z);
    toast(`Neue Reihenfolge: ${[w > 0 && `${w} ${w === 1 ? "Punkt passt" : "Punkte passen"} mehr in den Tag`, a.total - z.total >= 2 && `${dur(a.total - z.total)} kürzer`, a.walk - z.walk >= 2 && `${dur(a.walk - z.walk)} weniger Weg`, a.queue - z.queue >= 2 && `${dur(a.queue - z.queue)} weniger anstehen`].filter(Boolean).slice(0, 2).join(", ") || "weniger hin und her oder Wichtiges zuerst"}.`, "Rückgängig", () => { S.ord = o; save(); update(); });
  });
}

/* ---------- Bogen ---------- */
const snaps = () => { const h = innerHeight; return [28, Math.round(h * .42), Math.round(h * .84) - 58]; };
let snap = 1;
const sheetH = () => wide() ? 0 : snaps()[snap];
function setSheet(i) { snap = i; $("#sheet").classList.toggle("zu", i === 0); queueMicrotask(flash); document.documentElement.style.setProperty("--sheet", snaps()[i] + "px"); limit(); drawTabs(); }
{
  const g = $("#grip"), sh = $("#sheet"); let y0 = null, h0, mv = false;
  g.addEventListener("pointerdown", e => { mv = false; if (wide()) return; sh.classList.remove("zu"); y0 = e.clientY; h0 = sh.offsetHeight; mv = false; g.setPointerCapture(e.pointerId); });
  g.addEventListener("pointermove", e => { if (y0 == null) return; const d = y0 - e.clientY; if (Math.abs(d) > 5) { mv = true; sh.classList.add("drag"); } if (mv) document.documentElement.style.setProperty("--sheet", Math.max(28, Math.min(snaps()[2], h0 + d)) + "px"); });
  const end = () => { if (y0 == null) return; y0 = null; sh.classList.remove("drag"); sh.classList.toggle("zu", snap === 0); if (mv) { const h = sh.offsetHeight, s = snaps(); setSheet(s.reduce((b, x, i) => Math.abs(x - h) < Math.abs(s[b] - h) ? i : b, 0)); } };
  g.addEventListener("pointerup", end); g.addEventListener("pointercancel", end);
  g.addEventListener("click", () => { if (!mv) setSheet(wide() ? +!snap : (snap + 1) % 3); mv = false; });
}

/* ---------- Einstellungen und Teilen ---------- */
const seg = (k, o) => `<div class="seg">${Object.entries(o).map(([v, l]) => `<button type="button" data-act="set" data-k="${k}" data-v="${v}" aria-pressed="${String(S.set[k]) === v}">${l}</button>`).join("")}</div>`;
function drawSettings() {
  $("#dlg-t").textContent = "Einstellungen";
  const hid = Object.keys(S.hide).filter(nameOf).sort((a, b) => nameOf(a).localeCompare(nameOf(b), "de"));
  $("#dlg-body").innerHTML = `
  <fieldset><legend>Standort</legend><div class="btns" style="margin-top:0"><button type="button" class="btn" data-act="gps2">GPS verwenden</button><button type="button" class="btn" data-act="pick">Auf der Karte setzen</button></div></fieldset>
  <fieldset><legend>Bahn statt laufen</legend>${seg("prefer", { fast: "Nur wenn schneller", less: "Ausgewogen", train: "So oft es geht" })}<p class="muted" style="margin-top:6px">${{ fast: "Bahn nur, wenn sie Zeit spart.", less: "Bahn, wenn sie höchstens 8 Minuten länger dauert und den Fußweg deutlich verkürzt.", train: "Bahn, auch wenn sie bis zu 20 Minuten länger dauert. Bis 5 Gehminuten geht es zu Fuß." }[S.set.prefer]}</p></fieldset>
  <fieldset><legend>Diese Bahnen nutzen</legend><p class="muted" style="margin-bottom:4px">Abgewählte Bahnen verschwinden auch von der Karte.</p>${Object.values(P.lines).map(l => `<label class="sw tight"><span class="via" style="--v:var(--${l.id})">${l.name}</span><input type="checkbox" data-set="${l.id}" ${S.set[l.id] ? "checked" : ""}></label>`).join("")}</fieldset>
  <fieldset><legend>Wartezeit an der Bahn</legend>${Object.values(P.lines).map(l => `<label class="sw tight"><span class="via" style="--v:var(--${l.id})">${l.name}</span><span class="min"><input type="number" inputmode="numeric" min="0" max="30" data-wait="${l.id}" value="${S.set["w_" + l.id] ?? ""}" placeholder="${l.wait}"> Min</span></label>`).join("")}<p class="muted" style="margin-top:6px">Leer gilt die graue Zahl. Meldet der Park eine aktuelle Wartezeit, zählt diese. Bisher gibt es sie nur für den EP-Express.</p></fieldset>
  <fieldset><legend>Gehtempo</legend>${seg("pace", { slow: "Gemütlich", normal: "Normal", fast: "Flott" })}</fieldset>
  <fieldset><legend>Alter der Kinder</legend><div class="two"><label>von <input id="ageA" type="number" inputmode="numeric" min="0" max="17" value="${S.set.ageA || ""}" placeholder="Jahre"></label><label>bis <input id="ageB" type="number" inputmode="numeric" min="0" max="17" value="${S.set.ageB || ""}" placeholder="Jahre"></label></div><p class="muted" style="margin-top:6px">Bei einem Kind reicht „von“. Was nicht für alle passt, verschwindet aus Liste und Karte. Eure Wünsche bleiben sichtbar.</p></fieldset>
  <fieldset><legend><label for="kid">Größe der kleinsten Person in cm (optional)</label></legend><input id="kid" type="number" inputmode="numeric" min="60" max="210" value="${S.set.kid || ""}" placeholder="z. B. 118"></fieldset>
  <label class="sw"><span>Hotelgast<small>Mit Hoteleingang, Station „Hotels“ und früherem Einlass</small></span><input type="checkbox" data-set="hotel" ${S.set.hotel ? "checked" : ""}></label>
  <fieldset><legend>Darstellung</legend>${seg("theme", { auto: "Automatisch", light: "Hell", dark: "Dunkel" })}</fieldset>
  <fieldset><legend>Stand teilen</legend><p class="muted" style="margin-bottom:8px">Bringt andere Handys auf deinen Stand: Wünsche, Besuchtes, Shows, VirtualLine, Reihenfolge, Pausen, Essen und Ausgeblendetes. Der Stand dort wird ersetzt.</p><div class="btns" style="margin:0 0 8px">${navigator.share ? `<button type="button" class="btn main" data-act="send">Teilen</button>` : ""}<button type="button" class="btn" data-act="share">Link kopieren</button></div><div class="imp"><input id="imp" type="text" placeholder="Link von anderen" aria-label="Link mit Stand einfügen" autocomplete="off">${navigator.clipboard?.readText ? `<button type="button" class="btn" data-act="paste">Einfügen</button>` : ""}</div></fieldset>
  <label class="sw"><span>Testmodus<small>Zum Ausprobieren zu Hause, mit ausgedachten Wartezeiten</small></span><input type="checkbox" data-set="demo" ${S.set.demo ? "checked" : ""}></label>
  <fieldset><legend>Ausgeblendet</legend>${hid.length ? `<ul class="hid">${hid.map(k => `<li><span>${esc(nameOf(k))}</span><button type="button" class="btn" data-act="unhide" data-id="${k}" aria-label="${esc(nameOf(k))} einblenden">Einblenden</button></li>`).join("")}</ul>${hid.length > 1 ? `<div class="btns"><button type="button" class="btn" data-act="unhide">Alle ${hid.length} wieder einblenden</button></div>` : ""}` : `<p class="muted">Nichts. Attraktionen, Shows und Lokale blendest du in ihren Details aus.</p>`}</fieldset>
  <div class="btns" style="margin-top:20px"><button type="button" class="btn" data-act="tut">Einführung ansehen</button><button type="button" class="btn" data-act="newday">Neuer Tag: Gefahrenes und Shows zurücksetzen</button></div>`;
}
/* Reservierung eintragen, aendern oder entfernen */
function drawVl(id) {
  $("#dlg-t").textContent = "VirtualLine"; const v = S.vl[id]?.d === now().d ? S.vl[id] : null;
  $("#dlg-body").innerHTML = `<p class="muted" style="margin-top:14px">Reserviert wird in der offiziellen Europa-Park-App. Trage hier den Zeitraum ein, den sie dir zuteilt.</p>
  <fieldset><legend><label for="vlr">Attraktion</label></legend><select id="vlr">${P.rides.filter(r => r.vl).sort((a, b) => a.name.localeCompare(b.name, "de")).map(r => `<option value="${r.id}" ${r.id === id ? "selected" : ""}>${esc(r.name)}</option>`).join("")}</select></fieldset>
  <fieldset><legend>Zeitraum</legend><div class="two"><label>von <input id="vla" type="time" value="${v?.a || ""}"></label><label>bis <input id="vlb" type="time" value="${v?.b || ""}"></label></div></fieldset>
  <p id="vle" class="alert" role="alert" hidden></p><div class="btns" style="margin:18px 0 6px"><button type="button" class="btn main" data-act="vlsave" data-id="${v ? id : ""}">Speichern</button>${v ? `<button type="button" class="btn" data-act="vldel" data-id="${id}">Reservierung entfernen</button>` : ""}</div>`;
}
function saveVl(old) {
  const id = $("#vlr").value, a = $("#vla").value.slice(0, 5), b = $("#vlb").value.slice(0, 5), r = RIDE[id];
  const err = !a || !b ? "Trage beide Uhrzeiten ein." : mins(b) <= mins(a) ? "„Bis“ muss nach „von“ liegen." : mins(b) < now().m ? "Dieser Zeitraum ist schon vorbei." : "";
  if (err) { $("#vle").textContent = err; $("#vle").hidden = false; return; }
  if (old && old !== id) delete S.vl[old]; // beim Aendern andere Attraktion gewaehlt
  S.vl[id] = { d: now().d, a, b }; S.wish[id] ||= 1; delete S.hide[id]; save(); $("#dlg").close(); moved();
  toast(clash(vlFix(id), ...(s => s ? [s.show, s] : [r, { m: 1e4, e: 0 }])(nextShow())) ? "Eingetragen. Achtung, das passt kaum zu deiner Show." : `${r.name}: ${a} bis ${b} Uhr eingetragen.`);
}
/* Pause einplanen, aendern oder entfernen */
function drawRest(id) {
  $("#dlg-t").textContent = "Pause einplanen"; const p = S.rest.find(p => p.id === id), min = p?.min ?? 30;
  $("#dlg-body").innerHTML = `<fieldset><legend><label for="pa">Uhrzeit</label></legend><input id="pa" type="time" value="${p?.at || "13:00"}"></fieldset>
  <fieldset><legend><label for="pm">Dauer</label></legend><select id="pm">${[15, 20, 30, 45, 60, 90].map(x => `<option value="${x}" ${x === min ? "selected" : ""}>${dur(x)}</option>`).join("")}</select></fieldset>
  <p class="muted" style="margin-top:12px">Die Pause richtet sich nach euren Fahrten und kann bis zu ${REST_LATE} Minuten früher oder später liegen, neben Shows auch mehr. Sitzbänke findet ihr dann über den Pause-Knopf auf der Karte.</p>
  <p id="pe" class="alert" role="alert" hidden></p><div class="btns" style="margin:18px 0 6px"><button type="button" class="btn main" data-act="restsave" data-id="${p ? id : ""}">Speichern</button>${p ? `<button type="button" class="btn" data-act="restdel" data-id="${id}">Pause entfernen</button>` : ""}</div>`;
}
function saveRest(id) {
  const at = $("#pa").value.slice(0, 5), min = +$("#pm").value, err = !at ? "Trage eine Uhrzeit ein." : !ahead() && mins(at) < now().m ? "Diese Uhrzeit ist schon vorbei." : "";
  if (err) { $("#pe").textContent = err; $("#pe").hidden = false; return; }
  S.rest = [...S.rest.filter(p => p.id !== id), { id: id || "p" + Date.now().toString(36), at, min }]; save(); $("#dlg").close(); update(); toast(`Pause um ${at} Uhr eingeplant.`);
}
/* Essen einplanen: feste Uhrzeit oder egal, auf Wunsch mit bestimmtem Lokal */
const whenNote = any => `${any ? "Die App legt das Essen dorthin, wo es wenig Umweg macht und zu euren Terminen passt. Ändert sich der Plan, rückt es mit." : "Diese Uhrzeit bleibt fest, auch wenn du die Reihenfolge neu suchen lässt."} Einen Tisch reserviert die App nicht. Öffnungszeiten einzelner Lokale kennt sie auch nicht, manche schließen früher als der Park.`;
const mealNote = id => { const f = FOOD[id]; return f ? `${f.note ? esc(f.note).replace(/\.?$/, ". ") : ""}${seat(f)[0].toUpperCase() + seat(f).slice(1)}.` : "Ihr sucht unterwegs aus, was gerade passt und in der Nähe ist."; };
function drawMeal(id, food = "") {
  const p = S.rest.find(p => p.id === id), sel = p ? p.f : food, min = p?.min ?? (FOOD[sel]?.art === "S" ? 20 : 45), any = !!p && !p.at;
  $("#dlg-t").textContent = "Essen einplanen";
  const grp = Object.entries({ R: "Restaurants", C: "Cafés und Bars", S: "Imbisse" }).map(([k, t]) => `<optgroup label="${t}">${P.food.filter(f => f.art === k && (f.id === sel || (!f.zu && !S.hide[f.id]))).sort((a, b) => a.name.localeCompare(b.name, "de")).map(f => `<option value="${f.id}" ${f.id === sel ? "selected" : ""}>${esc(f.name)} (${esc(P.areas[f.area].name)})</option>`).join("")}</optgroup>`).join("");
  $("#dlg-body").innerHTML = `<fieldset><legend><label for="mf">Wo?</label></legend><select id="mf"><option value="">Noch offen, entscheiden wir unterwegs</option>${grp}</select><p id="mn" class="muted" style="margin-top:6px">${mealNote(sel)}</p></fieldset>
  <fieldset><legend>Wann?</legend><div class="two"><label id="mal" ${any ? "hidden" : ""}>um <input id="ma" type="time" value="${p?.at || "12:30"}"></label><label>für <select id="mm">${[0, 5, 10, 15, 20, 30, 45, 60, 75, 90, 120].map(x => `<option value="${x}" ${x === min ? "selected" : ""}>${dur(x)}</option>`).join("")}</select></label></div><p class="muted" style="margin-top:6px">0 Min heißt: am Stand mitnehmen und gleich weiter.</p><label class="sw"><span>Uhrzeit egal<small>Zum Beispiel für einen Snack</small></span><input type="checkbox" id="mx" ${any ? "checked" : ""}></label></fieldset>
  <p id="mw" class="muted" style="margin-top:12px">${whenNote(any)}</p>
  <p id="me" class="alert" role="alert" hidden></p><div class="btns" style="margin:18px 0 6px"><button type="button" class="btn main" data-act="mealsave" data-id="${p ? id : ""}">Speichern</button>${p && !ahead() ? `<button type="button" class="btn" data-act="mealdone" data-id="${id}">Erledigt</button>` : ""}${p ? `<button type="button" class="btn" data-act="restdel" data-id="${id}">Entfernen</button>` : ""}${p && FOOD[p.f] ? `<button type="button" class="btn" data-act="mealgo" data-id="${p.f}">Lokal ansehen</button>` : ""}</div>`;
}
function saveMeal(id) {
  const any = $("#mx").checked, at = any ? "" : $("#ma").value.slice(0, 5), min = +$("#mm").value, f = $("#mf").value, h = hours(tourDay()) || { o: 660, c: 1140 }, m = at && mins(at);
  const other = at && rests(ahead()).find(p => p.eat && p.id !== id && m < p.m + p.min && p.m < m + min);
  const err = any ? "" : !at ? "Trage eine Uhrzeit ein." : m < h.o || m >= h.c ? `Der Park hat von ${hm(h.o)} bis ${hm(h.c)} offen.` : !ahead() && m < now().m ? "Diese Uhrzeit ist schon vorbei. Für morgen wähle im Plan zuerst „Morgen“." : other ? `Um ${other.at} Uhr ist schon ein Essen geplant (${dur(other.min)}).` : "";
  if (err) { $("#me").textContent = err; $("#me").hidden = false; return; }
  const key = id || "e" + Date.now().toString(36), miss = tour().miss.length;
  S.rest = [...S.rest.filter(p => p.id !== key), { id: key, at, min, eat: 1, f }]; if (f) delete S.hide[f]; save(); $("#dlg").close(); update();
  const T = tour(), x = T.items.find(x => x.id === key);
  toast(`${FOOD[f]?.name || "Essen"} ${any ? `eingeplant, zurzeit gegen ${hm(x.s)}` : `um ${at} Uhr eingeplant`}.${x?.over ? " Achtung, das passt nicht mehr vor Parkschluss." : T.miss.length > miss ? ` Achtung, dann schafft ihr nicht mehr: ${T.miss.at(-1)}.` : x?.lateBy >= 3 ? ` Achtung, ihr kommt etwa ${dur(x.lateBy)} später an.` : ""}`);
}
/* Ganzer Stand als Link: w Wuensche (! = Muss), s Shows mit Zeiten, d besucht (mit Uhrzeit), h ausgeblendet, v VirtualLine, r alle Uhrzeiten mehrfach gefahrener oder wieder geplanter, o eigene Reihenfolge (~i = Essen Nr. i aus p), p Pausen und Essen (Zeit_Dauer, bei Essen dazu _Lokal oder _-, Zeit 0 = egal), t Zeitpunkt.
   Fahrten stehen mit ihrer Parkplan-Nummer drin, Shows und Lokale mit den ersten 8 Zeichen ihrer ID. */
const code = id => RIDE[id]?.nr ?? id.slice(0, 8);
const byCode = Object.fromEntries([...P.rides.map(r => r.id), ...Object.keys(P.shows), ...P.food.map(f => f.id)].map(id => [code(id), id]));
const shareHash = () => "#w=" + Object.entries(S.wish).filter(([k]) => RIDE[k]).map(([k, w]) => code(k) + (w === 2 ? "!" : "")).join(",")
  + "&s=" + Object.entries(S.plan).map(([k, t]) => code(k) + "@" + t.join("_")).join(",")
  + "&d=" + [...Object.entries(S.done).filter(([k]) => FOOD[k]), ...P.rides.filter(r => isDone(r.id)).map(r => [r.id, runs(r.id).at(-1)])].map(([k, t]) => code(k) + "@" + t).join(",")
  + "&r=" + P.rides.map(r => r.id).filter(id => runs(id).length > (isDone(id) ? 1 : 0)).map(id => code(id) + "@" + runs(id).join("_")).join(",")
  + "&h=" + Object.keys(S.hide).filter(nameOf).map(code).join(",") + "&v=" + vlAll().map(f => code(f.id) + "@" + f.t + "_" + f.bt).join(",") + "&o=" + (S.ord || []).map(k => RIDE[k] ? S.wish[k] && code(k) : (i => i >= 0 && "~" + i)(S.rest.filter(p => p.dn !== now().d).findIndex(p => p.id === k))).filter(Boolean).join(",") + "&p=" + S.rest.filter(p => p.dn !== now().d).map(p => (p.at || "0") + "_" + p.min + (p.eat ? "_" + (p.f ? code(p.f) : "-") : "")).join(",") + "&t=" + Math.floor(Date.now() / 60000).toString(36);
const shareUrl = () => location.href.split("#")[0] + shareHash();
function importHash(txt) {
  const m = /#(w=\S*)/.exec(txt); if (!m) return false;
  const q = {}; for (const x of m[1].split("&")) { const i = x.indexOf("="); try { q[x.slice(0, i)] = decodeURIComponent(x.slice(i + 1)); } catch { return false; } }
  const list = k => (q[k] || "").split(",").filter(Boolean), n = { wish: {}, plan: {}, done: {}, hide: {}, vl: {}, runs: {} };
  for (const c of list("w")) { const id = byCode[c.replace("!", "")]; if (RIDE[id]) n.wish[id] = c.endsWith("!") ? 2 : 1; }
  for (const c of list("s")) { const [k, t] = c.split("@"), id = byCode[k]; if (P.shows[id] && /^\d\d:\d\d(_\d\d:\d\d)*$/.test(t)) n.plan[id] = t.split("_"); }
  for (const c of list("d")) { const [k, t] = c.split("@"), id = byCode[k]; const z = /^\d\d:\d\d$/.test(t) ? t : "00:00"; if (RIDE[id]) { n.runs[id] = [z]; delete n.wish[id]; } else if (FOOD[id]) n.done[id] = z; }
  for (const c of list("r")) { const [k, t] = c.split("@"), id = byCode[k]; if (RIDE[id] && /^\d\d:\d\d(_\d\d:\d\d)*$/.test(t)) n.runs[id] = t.split("_"); }
  for (const c of list("h")) if (byCode[c]) n.hide[byCode[c]] = 1;
  const at = /^[0-9a-z]{5,6}$/.test(q.t) ? parseInt(q.t, 36) * 60000 : 0;
  for (const c of list("v")) { const [k, t] = c.split("@"), id = byCode[k]; if (RIDE[id] && /^\d\d:\d\d_\d\d:\d\d$/.test(t)) n.vl[id] = { d: at ? berlin(at).d : real().d, a: t.slice(0, 5), b: t.slice(6) }; }
  if (q.v == null) n.vl = S.vl;
  const ord = list("o").map(c => /^~\d+$/.test(c) ? "s" + c.slice(1) : byCode[c]).filter(id => RIDE[id] || /^s\d+$/.test(id)); n.ord = q.o == null ? S.ord : ord.length ? ord : null;
  n.rest = q.p == null ? S.rest : list("p").map(x => /^(\d\d:\d\d|0(?=_\d+_))_(\d{1,3})(?:_([\w-]+))?$/.exec(x)).filter(Boolean).map((x, i) => ({ id: "s" + i, at: x[1] === "0" ? "" : x[1], min: +x[2], ...(x[3] ? { eat: 1, f: FOOD[byCode[x[3]]] ? byCode[x[3]] : "" } : {}) }));
  if (q.d == null) { n.done = S.done; n.runs = S.runs; n.hide = Object.fromEntries(Object.entries(S.hide).filter(([k]) => !n.wish[k] && !n.plan[k])); } // aelterer Link ohne besucht/ausgeblendet
  const c = o => Object.keys(o).length; if (!c(n.wish) && !c(n.plan) && !(q.d && c(n.done) + c(n.runs)) && !(q.h && c(n.hide)) && !(q.v && c(n.vl))) return false;
  const b = at ? berlin(at) : null, when = b ? ` von ${b.d === real().d ? "" : `${b.d.slice(8)}.${b.d.slice(5, 7)}., `}${hm(b.m)} Uhr` : "";
  $("#toast").replaceChildren();
  const one = (x, a, z) => `${x} ${x === 1 ? a : z}`;
  toast(`Stand${when} übernehmen? Ersetzt deinen: ${one(c(n.wish), "Wunsch", "Wünsche")}, ${c(n.done) + c(n.runs)} besucht, ${one(c(n.plan), "Show", "Shows")}, ${c(n.hide)} ausgeblendet${c(n.vl) ? `, ${c(n.vl)} VirtualLine` : ""}${n.rest.some(p => !p.eat) ? `, ${one(n.rest.filter(p => !p.eat).length, "Pause", "Pausen")}` : ""}${n.rest.some(p => p.eat) ? `, ${n.rest.filter(p => p.eat).length} Essen` : ""}.`, "Übernehmen", () => {
    const o = { wish: S.wish, plan: S.plan, done: S.done, hide: S.hide, vl: S.vl, ord: S.ord, rest: S.rest, log: S.log, runs: S.runs }; Object.assign(S, n); if (q.d != null && b?.d === real().d && !S.set.demo) logSet([...logOf().filter(y => y.k === "show" || y.k === "rest" || !y.id), ...[...new Set([...Object.keys(n.done), ...Object.keys(n.runs)])].flatMap(id => (n.runs[id] || [n.done[id]]).filter(t => t !== "00:00").map(t => ({ k: RIDE[id] ? "ride" : "eat", id, m: mins(t) })))]); if (timesToday()) for (const k in S.plan) for (const t of S.plan[k]) if (mins(t) <= now().m) S.nx[k + "@" + t] ||= now().d; save(); update();
    toast("Stand übernommen.", "Rückgängig", () => { Object.assign(S, o); save(); update(); });
  }, 120000);
  return true;
}
function takeHash() { if (location.hash && importHash(location.hash)) history.replaceState(null, "", location.pathname); }
addEventListener("hashchange", takeHash); // Link bei schon offener App
const dark = matchMedia("(prefers-color-scheme: dark)");
const theme = () => { document.documentElement.dataset.theme = S.set.theme === "auto" ? (dark.matches ? "dark" : "light") : S.set.theme; };
dark.addEventListener("change", theme);

/* ---------- Ereignisse ---------- */
document.addEventListener("click", e => {
  const b = e.target.closest("[data-act],[data-tab]"); if (!b) return;
  const { act, id, tab: tb } = b.dataset;
  if (tb) {
    const same = tb === tab && !view && !S.brk && b.closest("#tabs"); if (same && snap) { document.activeElement?.blur(); return setSheet(0); } // noch einmal tippen schliesst, die Stelle in der Liste bleibt
    tab = tb; view = null; if (S.brk) { endBrk(true); save(); moved(); } if (snap === 0) setSheet(1); update(same ? undefined : false); if (tb === "trip") fitPark(); return;
  }
  if (BAR[act] && b.closest("#ctrl")) { if (barOn(act)) return snap ? barClose(act) : setSheet(1); if (!barAny()) barFrom = { snap, tab }; } // zugeklappt: erst wieder zeigen
  if (act === "wish") { const w = S.wish[id]; delete S.hide[id]; if (!w) S.wish[id] = 1; else if (w === 1) S.wish[id] = 2; else delete S.wish[id]; save(); update(); }
  else if ((act === "done" && FOOD[id] && !S.done[id]) || act === "mealdone") {
    const p = act === "mealdone" ? S.rest.find(p => p.id === id) : ahead() ? null : mealOf(id), f = act === "done" ? id : p?.f, undo = eaten(f, p);
    save(); if ($("#dlg").open) $("#dlg").close(); view = null; tab = "now"; update(false); toast(`${FOOD[f]?.name || "Essen"} abgehakt.`, "Rückgängig", undo);
  }
  else if (act === "done") {
    if (FOOD[id]) { delete S.done[id]; logDrop(id); save(); return update(); }
    if (Date.now() - rodeAt < 700) return; rodeAt = Date.now(); // doppelt getippt zaehlt einmal
    const undo = snapshot("runs", "wish", "vl", "ord", "log"), keep = rode(id), n = runs(id).length; save(); update(view ? undefined : false);
    const t = toast(`${RIDE[id].name} erledigt, ${times(n)} gefahren.${keep ? " Die VirtualLine-Reservierung bleibt." : ""}`, "Rückgängig", undo); if (!searching && seqOf(tour()).length > 1) toastAsk(t, "Plan neu berechnen?", () => reorder(true));
  }
  else if (act === "ride" || act === "show" || act === "station" || act === "gate" || act === "place" || act === "bench" || act === "wc" || act === "svc" || act === "spot" || act === "area" || act === "vls" || act === "wx" || act === "day") open({ k: act, id });
  else if (act === "svctab") { svcTab = b.dataset.v; update(false); }
  else if (act === "logedit") drawLog(b.dataset.d, +b.dataset.i);
  else if (act === "logsave" || act === "logdel") saveLog(b.dataset.d, +b.dataset.i, act === "logdel");
  else if (act === "back") goBack();
  else if (act === "hour") { hourSel = +b.dataset.h; render(); $(`#body [data-h="${hourSel}"]`)?.focus({ preventScroll: true }); }
  else if (act === "mode") { routeMode = b.dataset.m; render(true); drawMap(); }
  else if (act === "only") { if (!S.set.only && !hasPlan()) return toast("Noch nichts geplant. Markiere zuerst Attraktionen mit einem Stern."); S.set.only = !S.set.only; save(); drawMap(); toast(S.set.only ? "Die Karte zeigt nur euren Plan." : "Die Karte zeigt wieder alles."); }
  else if (act === "layer") { const k = b.dataset.k; S.set[k] = !S.set[k]; save(); drawLayers(); drawMap(); }
  else if (act === "plan") { const t = b.dataset.t, x = S.plan[id] || [], add = !x.includes(t), n = add ? [...x, t].sort() : x.filter(y => y !== t), late = add && timesToday() && mins(t) <= now().m;
    if (n.length) S.plan[id] = n; else delete S.plan[id]; delete S.nx[id + "@" + t]; if (late) S.nx[id + "@" + t] = now().d; delete S.hide[id]; save(); update();
    if (late) toast(`${t} Uhr ist heute vorbei. Für den nächsten Tag vorgemerkt.`); }
  else if (act === "skip" || act === "seen" || act === "unseen") {
    const old = S.plan[id], lg = S.log, m = now().m, st = act === "seen" && mins(b.dataset.t); if (act === "seen") logPut({ k: "show", id, m: st, e: timesOf(id).find(x => x.m === st)?.e }); const n = act === "seen" ? nxOnly(id) : old.filter(t => isNx(id, t) || (act === "skip" ? t !== b.dataset.t : mins(t) > m)), nx = n.find(t => mins(t) > m);
    if (n.length) S.plan[id] = n; else delete S.plan[id]; save(); update(false);
    toast(act === "seen" ? "Show abgehakt." : nx ? `Neuer Termin: ${nx} Uhr.` : "Show ausgelassen.", "Rückgängig", () => { S.plan[id] = old; S.log = lg; save(); update(); });
  }
  else if (act === "pause" || act === "eat") { const eat = act === "eat"; if (!S.brk) { const l = S.last; S.brk = l && l.d === now().d && now().m - (l.z ?? l.m) < 15 && now().m >= l.m ? l : { d: now().d, m: now().m, mode: "rest", drin: false, pic: "" }; }
    if (eat && resting()) S.brk.mode = "all"; else if (!eat) S.brk.mode = "rest"; if ($("#dlg").open) $("#dlg").close(); save(); tab = "now"; view = null; if (snap !== 1) setSheet(1); moved(); fitBreak(); }
  else if (act === "brk") { const k = b.dataset.k, v = b.dataset.v; if (k === "drin") S.brk.drin = !S.brk.drin; else S.brk[k] = k === "pic" && S.brk.pic === v ? "" : v; save(); update(); fitBreak(); }
  else if (act === "indoor") { Object.assign(S.brk, { mode: "all", drin: true, pic: "" }); save(); update(false); fitBreak(); }
  else if (act === "brkend") { endBrk(); save(); moved(); fitPark(); toast("Weiter geht’s."); }
  else if (act === "hide") {
    const on = !S.hide[id], undo = setHide(id, on);
    if (on && view) goBack(); else update();
    toast(on ? `„${nameOf(id)}“ ist ausgeblendet.` : "Wieder eingeblendet.", "Rückgängig", undo);
  }
  else if (act === "unhide") { if (id) delete S.hide[id]; else S.hide = {}; save(); drawSettings(); update(); }
  else if (act === "vl") { drawVl(id); $("#dlg").showModal(); }
  else if (act === "vlsave") saveVl(id);
  else if (act === "vldel") { const o = S.vl[id]; delete S.vl[id]; save(); $("#dlg").close(); moved(); toast("Reservierung entfernt.", "Rückgängig", () => { S.vl[id] = o; save(); moved(); }); }
  else if (act === "tday") { S.tday = b.dataset.v ? now().d : ""; save(); update(); }
  else if (act === "mv") {
    const cur = seqOf(tour()), i = cur.indexOf(id), j = i + +b.dataset.d; if (i < 0 || !cur[j]) return;
    [cur[i], cur[j]] = [cur[j], cur[i]]; S.ord = [...cur, ...tour().skip.map(r => r.id)]; save(); update();
    ($(`#body .mv[data-id="${id}"][data-d="${b.dataset.d}"]:not(:disabled)`) || $(`#body .mv[data-id="${id}"]:not(:disabled)`))?.focus({ preventScroll: true });
  }
  else if (act === "best") reorder();
  else if (act === "fewer") { const undo = snapshot("runs", "log"); unrode(id); save(); update(); toast("Letzte Fahrt entfernt.", "Rückgängig", undo); }
  else if (act === "rest") { drawRest(id); $("#dlg").showModal(); }
  else if (act === "restsave") saveRest(id);
  else if (act === "meal") { drawMeal(id); $("#dlg").showModal(); }
  else if (act === "mealat") { drawMeal(mealOf(id)?.id, id); $("#dlg").showModal(); }
  else if (act === "mealsave") saveMeal(id);
  else if (act === "mealgo") { $("#dlg").close(); open({ k: "place", id }); }
  else if (act === "restdel" || act === "restskip") {
    const o = S.rest, wd = o.find(p => p.id === id)?.eat ? "Essen" : "Pause"; S.rest = act === "restdel" ? o.filter(p => p.id !== id) : o.map(p => p.id === id ? { ...p, dn: now().d } : p); save(); if ($("#dlg").open) $("#dlg").close(); update();
    toast(`${wd} ${act === "restdel" ? "entfernt" : "ausgelassen"}.`, "Rückgängig", () => { S.rest = o; save(); update(); });
  }
  else if (act === "restgo") { const p = S.rest.find(p => p.id === id); S.rest = S.rest.map(x => x === p ? { ...x, dn: now().d } : x); S.brk = { d: now().d, m: now().m, mode: p.eat ? "all" : "rest", drin: false, pic: "", min: p.min }; if (p.eat) logPut({ k: "eat", id: p.f, m: minNow() }); save(); tab = "now"; view = null; if (snap !== 1) setSheet(1); moved(); fitBreak(); }
  else if (act === "showall") { showAll = !showAll; update(); }
  else if (act === "noflash") { flashSeen[flashId] = Date.now(); flashId = null; update(); }
  else if (act === "info") { const k = "i" + id; if (!expanded.delete(k)) expanded.add(k); render(); $(".mehr")?.focus({ preventScroll: true }); }
  else if (act === "tut") { $("#dlg").close(); tutorial(); }
  else if (act === "more") { expanded.add(id); render(); }
  else if (act === "filter") { filter = b.dataset.f; drawChips(); render(false); }
  else if (act === "sort") { const k = Object.keys(SORT); sort = k[(k.indexOf(sort) + 1) % k.length]; drawChips(); render(false); }
  else if (act === "locate") startGps(true);
  else if (act === "gps2") { $("#dlg").close(); S.man = null; save(); moved(); startGps(true); }
  else if (act === "pick") { $("#dlg").close(); pick = true; $("#map").style.cursor = "crosshair"; if (!wide()) setSheet(0); toast("Tippe auf der Karte auf deinen Standort."); }
  else if (act === "settings") { drawSettings(); $("#dlg").showModal(); }
  else if (act === "set") { S.set[b.dataset.k] = b.dataset.v; save(); theme(); drawSettings(); moved(); }
  else if (act === "send") navigator.share({ title: "Parkbegleiter", text: "Unser Stand im Europa-Park", url: shareUrl() }).catch(e => { if (e.name !== "AbortError") toast("Teilen klappt hier nicht. Nutze „Link kopieren“."); });
  else if (act === "paste") navigator.clipboard.readText().then(x => { if (importHash(x)) $("#dlg").close(); else { $("#imp").value = ""; $("#imp").placeholder = "Kein Link kopiert"; } }, () => $("#imp").focus());
  else if (act === "share") { const u = shareUrl(); navigator.clipboard?.writeText(u).then(() => { b.textContent = "Kopiert"; }, () => { $("#imp").value = u; $("#imp").select(); }) ?? ($("#imp").value = u); }
  else if (act === "newday") { const o = { done: S.done, runs: S.runs, plan: S.plan, vl: S.vl, rest: S.rest, nx: S.nx }, keep = {};
    for (const k in S.plan) { const x = S.plan[k].filter(t => S.nx[k + "@" + t]); if (x.length) keep[k] = x; } // vorgemerkte Zeiten bleiben
    S.done = {}; S.runs = {}; S.plan = keep; S.vl = {}; S.rest = S.rest.map(({ dn, ...p }) => p); S.brk = S.last = null; save(); $("#dlg").close(); update(); toast("Zurückgesetzt. Offene Wünsche, Pausen und Essen bleiben.", "Rückgängig", () => { Object.assign(S, o); save(); update(); }); }
});
$("#q").addEventListener("input", e => { query = e.target.value; render(false); });
$("#q").addEventListener("focus", () => { if (!wide()) setSheet(2); });
$("#dlg").addEventListener("change", e => {
  const t = e.target;
  if (t.id === "mx") { $("#mal").hidden = t.checked; $("#mw").textContent = whenNote(t.checked); $("#me").hidden = true; return; } if (t.id === "mf") { $("#mn").textContent = ""; $("#mn").innerHTML = mealNote(t.value); return; } if (t.dataset.set) S.set[t.dataset.set] = t.checked; else if (t.dataset.wait) { const v = t.value.trim() === "" ? null : Math.min(30, Math.max(0, Math.round(+t.value) || 0)); S.set["w_" + t.dataset.wait] = v; t.value = v ?? ""; } else if (t.id === "kid" || t.id === "ageA" || t.id === "ageB") S.set[t.id] = Math.max(0, +t.value || 0);
  else if (t.id === "imp") { if (importHash(t.value)) $("#dlg").close(); return; } else return;
  save(); moved();
});
// Enter in einem Feld soll den Dialog nicht ungespeichert schliessen
$("#dlg").addEventListener("keydown", e => { if (e.key === "Enter" && e.target.matches("input")) { e.preventDefault(); e.target.blur(); } });
if (!("closedBy" in HTMLDialogElement.prototype)) $("#dlg").addEventListener("click", e => { const r = $("#dlg").getBoundingClientRect(); if (e.target === $("#dlg") && (e.clientY < r.top || e.clientY > r.bottom || e.clientX < r.left || e.clientX > r.right)) $("#dlg").close(); });
document.addEventListener("visibilitychange", () => { if (!document.hidden && age() > 1.5) refresh(); });
addEventListener("online", refresh);
addEventListener("resize", () => { map.invalidateSize(); setSheet(snap); });
setInterval(() => { if (!document.hidden) refresh(); }, 120000);
setInterval(() => { if (!document.hidden) { TR = {}; update(); } }, 30000);

/* ---------- Einfuehrung ---------- */
const mini = (n, x, y, d, c = "") => `<b class="tm ${c}" style="left:${x}%;top:${y}%;--d:${d}s">${n}</b>`;
const step = (n, w, d, c = "", more = "") => `<li style="--d:${d}s"><b class="tm ${c}">${n}${more}</b><span>${w}</span></li>`, sumPic = ([w, a, b], t, d) => `<span style="--d:${d}s"><svg viewBox="0 0 ${w} 24" style="width:${w * 28 / 24}px"><path d="${a}"/><path class="fl2" d="${b}"/></svg>${t}</span>`;
const TUT = [
  ["Die Karte", "Jeder Kreis ist eine Attraktion. Die Zahl darin ist die Wartezeit in Minuten. Tippe einen Kreis an, um mehr zu sehen. Öffnungszeiten stehen beim Schild „Ein-/Ausgang“.", `<div class="t-map">${mini(5, 22, 58, .2)}${mini(35, 50, 28, .5)}${mini(15, 76, 62, .8, "tap")}</div>`],
  ["Eure Wünsche", "Tippe auf den Stern: einmal für „Wunsch“, zweimal für „Muss“, beim dritten Mal ist die Attraktion wieder raus. „Ausblenden“ entfernt, was nichts für euch ist.", `<div class="t-star">${sym(SYM.star)}<span class="w1">Wunsch</span><span class="w2">Muss</span></div>`],
  ["Was machen wir jetzt?", "Unter „Jetzt“ steht euer nächstes Ziel, passend zu Weg, Wartezeit und Shows. Die Karte zeigt, wie ihr hinkommt, zu Fuß oder mit der Bahn.", `<svg class="t-way" viewBox="0 0 260 110"><path class="ln" d="M28 84C80 84 70 34 128 40s50 44 98-10" pathLength="100"/><circle class="me" cx="28" cy="84" r="8"/><path class="fl" d="M226 30V8M226 8h18l-4 6 4 6h-18"/></svg>`],
  ["Gefahren? Erledigt!", "Nach der Fahrt tippt ihr auf „Erledigt“. Die App zählt mit, und auf der Karte erscheint ein Haken. Noch einmal fahren? Einfach wieder den Stern antippen.", `<ol class="t-ran">${step(25, "Geplant", .1, "t-w")}${step("✓", "Erledigt", .6, "t-k")}${step(20, "Nochmal", 1.1, "t-w", "<u>✓<sup>1</sup></u>")}${step("<i>✓<sup>2</sup></i>", "Erledigt", 1.6, "t-k")}</ol>`],
  ["Shows", "Tippe alle Uhrzeiten an, die euch passen. Die App führt euch rechtzeitig hin. Graue Zeiten sind heute vorbei, die könnt ihr für den nächsten Tag vormerken.", `<div class="t-times"><span class="time past">12:30</span><span class="time pick">14:00</span><span class="time">15:30</span></div>`],
  ["Der Plan", "Unter „Plan“ steht euer ganzer Tag. Die Symbole zeigen, wofür die Zeit draufgeht. „Ordnen“ sucht die beste Reihenfolge, mit den Pfeilen verschiebt ihr selbst. Auch Pausen und Essen plant ihr dort ein.", `<div class="t-sum">${sumPic(SUM.walk, "Wege", .1)}${sumPic(SUM.queue, "Anstehen", .35)}${sumPic(SUM.ride, "Fahrten", .6)}${sumPic(SUM.eat, "Essen", .85)}</div>`],
  ["Euer Tag", "Was ihr abhakt, auch Cafés und Restaurants, steht mit Uhrzeit im „Rückblick“. Ihr findet ihn im Plan, mit eurem Weg auf der Karte.", `<ol class="t-day"><li style="--d:.1s"><b>10:20</b>${sym(KSYM.A)}<span>Achterbahn</span></li><li style="--d:.5s"><b>12:30</b>${pic("M")}<span>Mittagessen</span></li><li style="--d:.9s"><b>14:00</b>${sym(FCT.ort)}<span>Show</span></li></ol>`],
  ["Am Kartenrand", "Hier findet ihr Wetter, Toiletten, Sitzbänke, Essen, Shops, Services und VirtualLine. Noch einmal tippen schließt sie wieder. Zug und Flagge blenden Bahnen und Bereiche aus, die Liste zeigt nur euren Plan.", `<div class="t-side"><b>${$("#ctrl .l1").innerHTML}</b><b>${$("#ctrl .l2").innerHTML}</b><b>${$("#only").innerHTML}</b><b>WC</b><b>${sym(SYM_BANK)}</b><b>${pic("M")}</b><b>${sym(SV.shop[1])}</b><b>VL</b></div>`],
  ["Euer Standort", "Mit eurem Standort stimmen die Wege genau. Er bleibt auf diesem Handy. Ohne Standort rechnet die App ab dem Haupteingang.", `<div class="t-map"><b class="t-me"></b></div>`],
];
function tutorial(i = 0) {
  const d = $("#tut"), [t, x, pic] = TUT[i], last = i === TUT.length - 1;
  d.innerHTML = `<div class="tut-top"><span class="muted">${i + 1} von ${TUT.length}</span><button type="button" class="btn quiet" data-t="x">${last ? "Schließen" : "Überspringen"}</button></div><div class="tut-pic" aria-hidden="true">${pic}</div><h1 id="tut-t" tabindex="-1">${t}</h1><p>${x}</p><div class="dots" aria-hidden="true">${TUT.map((_, k) => `<i${k === i ? ' class="on"' : ""}></i>`).join("")}</div><div class="btns">${last && !S.gps ? `<button type="button" class="btn" data-t="gps">Standort einschalten</button>` : i ? `<button type="button" class="btn" data-t="${i - 1}">Zurück</button>` : ""}<button type="button" class="btn main" data-t="${last ? "x" : i + 1}">${last ? "Los geht’s" : "Weiter"}</button></div>`;
  if (!d.open) d.showModal(); $("#tut-t").focus();
}
$("#tut").addEventListener("click", e => {
  const k = e.target.closest("[data-t]")?.dataset.t; if (!k) return;
  if (k === "x" || k === "gps") { localStorage.setItem("pb-tut", "1"); $("#tut").close(); if (k === "gps") startGps(true); } else tutorial(+k);
});
$("#tut").addEventListener("close", () => localStorage.setItem("pb-tut", "1"));

/* Fotos nach dem Start in Ruhe fuer offline ablegen */
async function keepPhotos() {
  if (!("caches" in window) || navigator.connection?.saveData) return;
  try {
    const box = "pbfoto-1"; for (const k of await caches.keys()) if (k.startsWith("pbfoto-") && k !== box) await caches.delete(k);
    const c = await caches.open(box), u = [...P.rides.filter(r => r.img).map(r => r.nr), ...Object.keys(P.lines).map(k => "bahn-" + k)].map(n => `bilder/${n}.webp`), have = new Set((await c.keys()).map(q => decodeURI(new URL(q.url).pathname).split("/").pop()));
    for (const x of u) if (!have.has(x.slice(7))) { const q = await fetch(x); if (q.ok) await c.put(x, q); }
  } catch { /* ohne Netz: beim naechsten Start weiter */ }
}

/* ---------- Start ---------- */
if (S.brk && S.brk.mode !== "rest" && !MODES.some(m => m[0] === S.brk.mode)) S.brk.mode = "all"; // aelterer Stand
if (S.brk && (S.brk.d !== now().d || now().m - S.brk.m > 180 || now().m < S.brk.m)) S.brk = null; // alte Pause verfaellt
theme(); drawStatus(); setSheet(1); drawChips(); drawLayers(); fitPark(); map.fire("zoomend"); update(false); refresh();
if (S.gps) startGps(false);
const linked = location.hash.length > 1; takeHash();
if (!linked && !localStorage.getItem("pb-tut")) tutorial(); // beim ersten Start, aber nicht ueber einem geteilten Stand
setTimeout(keepPhotos, 4000);
if ("serviceWorker" in navigator && location.protocol.startsWith("http")) {
  const had = !!navigator.serviceWorker.controller;
  navigator.serviceWorker.addEventListener("controllerchange", () => { if (had) toast("Neue Version geladen.", "Aktualisieren", () => location.reload()); });
  navigator.serviceWorker.register("sw.js");
}
