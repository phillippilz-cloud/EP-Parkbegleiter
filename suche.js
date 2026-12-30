/* Reihenfolge-Suche. Laeuft im Hintergrund (Web Worker) und kennt nur Zahlen: I kommt aus planInst in app.js.
   Die Regeln sind dieselben wie in simulate und tourCost (app.js). Wer dort etwas aendert, muss es hier mitziehen.
   Verfahren: simuliertes Abkuehlen. Eine zufaellige kleine Aenderung an der Reihenfolge wird behalten, wenn sie besser ist, anfangs auch, wenn sie
   schlechter ist, damit die Suche nicht in der erstbesten Loesung haengen bleibt. Schnell wird es dadurch, dass nur ab der ersten geaenderten Stelle neu
   gerechnet und abgebrochen wird, sobald klar ist, dass die Aenderung nichts taugt. */
function planer(I) {
  const { t0, C, N, items, fix, shows, ps, sb: SB, last: LAST, again: AGAIN, early: EARLY, lateR: LATER, slack: SLACK } = I, B = Float64Array.from(I.B), Q = Float64Array.from(I.Q), M0 = Math.floor(t0);
  const L = items.length, F = fix.length, A = F + shows.length, NP = ps.length, ev = [...fix, ...shows], bit = x => x.ar ? 1 << x.ar : 0;
  /* Punkte: Ort, Bereich, Dauer, Essen (1 Snack, 2 Mahlzeit), Strafe wenn zu spaet, Wartezeit je Minute */
  const ND = Int16Array.from(items, x => x.nd), AR = Int32Array.from(items, bit), ST = Float64Array.from(items, x => x.st), ME = Uint8Array.from(items, x => x.meal || 0), OV = Float64Array.from(items, x => x.over);
  const WL = items.reduce((a, x) => x.w ? Math.max(a, x.w.length) : a, 2), W = new Float64Array(L * WL); items.forEach((x, i) => { if (x.w) W.set(x.w, i * WL); });
  /* Termine: erst Reservierungen (k 1) und Essen mit Uhrzeit (k 2), dann Shows mit ihren Uhrzeiten s0[s]..s0[s+1] */
  const fN = Int16Array.from(ev, x => x.nd), fA = Int32Array.from(ev, bit), fK = Uint8Array.from(fix, x => x.k), fM = Float64Array.from(fix, x => x.m), fa = Float64Array.from(fix, x => x.a), fb = Float64Array.from(fix, x => x.b), fS = Float64Array.from(fix, x => x.st);
  const s0 = [], tM = [], tE = [], tC = []; for (const s of shows) { s0.push(tM.length); for (const x of s.ts) { tM.push(x.m); tE.push(x.e); tC.push(x.cl); } } s0.push(tM.length);
  const pM = ps.map(p => p.m), pL = ps.map(p => p.min), ALL = A ? (2 ** A - 1) | 0 : 0, FM = (1 << F) - 1;
  /* Untere Schranken: LB = so viel kostet ein Punkt mindestens, most[m] = so viele Punkte passen hoechstens in m Minuten */
  const LB = new Float64Array(L), short = []; let LS = 0; const omin = L ? Math.min(...OV) : 0;
  for (let i = 0; i < L; i++) {
    let w = ME[i] ? 0 : 1e9, b = ND[i] < 0 ? 0 : 1e9; if (!ME[i]) for (let k = 0; k < WL; k++) w = Math.min(w, W[i * WL + k]); if (b) for (let j = 0; j < N; j++) if (j !== ND[i]) b = Math.min(b, B[j * N + ND[i]]); if (b > 1e8) b = 0;
    LB[i] = Math.min(ST[i] + w + b * 1.3, OV[i] * .3); LS += LB[i]; short.push(b + w + ST[i]);
  }
  short.sort((x, y) => x - y); const H = Math.max(1, Math.ceil(C - t0) + 1), most = new Int16Array(H + 1); for (let m = 0, k = 0, u = 0; m <= H; m++) { while (k < L && u + short[k] <= m + 1) u += short[k++]; most[m] = k + 1; }
  /* Bis zu dieser Minute kommt garantiert nichts dazwischen (Termin, Pause, Parkschluss), auch nicht vom entferntesten Punkt aus */
  const far = Float64Array.from(fN, x => { let m = 0; if (x >= 0) for (let j = 0; j < N; j++) m = Math.max(m, Q[j * N + x], B[j * N + x]); return m; });
  function limit(on, pi) {
    let l = C - LAST; if (pi < NP) l = Math.min(l, pM[pi] - EARLY - .001);
    for (let k = 0; k < F; k++) if (on >> k & 1) l = Math.min(l, fM[k] - SB - far[k], fK[k] === 1 ? Math.min(fa[k], fb[k]) - far[k] - .001 : 1e9);
    for (let s = F; s < A; s++) if (on >> s & 1) l = Math.min(l, tM[s0[s - F]] - SB - far[s]);
    return l;
  }
  /* Eine Kette merkt sich zu ihrer aktuellen Reihenfolge den Stand vor jeder Stelle */
  function chain() {
    const f64 = n => new Float64Array(n), i32 = n => new Int32Array(n), cT = f64(L + 1), cC = f64(L + 1), cW = f64(L + 1), cR = f64(L + 1), cP = i32(L + 1), cA = i32(L + 1), cO = i32(L + 1), cB = i32(L + 1), cN = i32(L + 1), cQ = i32(L + 1), cI = i32(L + 1), kS = f64(F + L + 1), kE = f64(F + L + 1), jS = f64(F + L + 1), jE = f64(F + L + 1);
    cT[0] = t0; cO[0] = ALL; cR[0] = LS; let day = L; // day: so viele Punkte der gemerkten Reihenfolge schafft man vor Parkschluss
    /* Kosten der Reihenfolge o, die bis Stelle from der gemerkten gleicht. Ueber thr: Infinity. rec: als aktuelle Reihenfolge merken */
    function run(o, from, thr, rec) {
      if (from > day) from = day; if (rec) day = L; let i = from, t = cT[i], c = cC[i], walk = cW[i], R = cR[i], pos = cP[i], la = cA[i], on = cO[i], been = cB[i], nm = cN[i], cnt = cQ[i], pi = cI[i], tail = false, lim = limit(on, pi);
      const mS = rec ? kS : jS, mE = rec ? kE : jE; if (!rec) for (let k = 0; k < nm; k++) { jS[k] = kS[k]; jE[k] = kE[k]; }
      for (let guard = 0; guard < 300; guard++) {
        while (i < L) { // freie Strecke: nur Weg, Warten, Fahren
          const x = o[i]; if (ME[x]) break; const a = ND[x], tr = B[pos * N + a], m = t + tr - M0; let k = m | 0; const g = m - k; if (k > WL - 2) k = WL - 2; k += x * WL; const e = t + tr + W[k] + (W[k + 1] - W[k]) * g + ST[x]; if (e > lim) break;
          i++; walk += tr; cnt++; tail = false; const r = AR[x]; if (r !== la && r) { if (been & r) c += AGAIN; been |= r; la = r; } pos = a; t = e; R -= LB[x];
          if (rec) { cT[i] = t; cC[i] = c; cW[i] = walk; cR[i] = R; cP[i] = pos; cA[i] = la; cO[i] = on; cB[i] = been; cN[i] = nm; cQ[i] = cnt; cI[i] = pi; } else if (c + t - t0 + walk * .3 + R > thr) return Infinity;
        }
        const on0 = on; let f = -1, fm = 1e9, fe = 0, sh = -1, sm = 1e9; // naechster Termin; was nicht mehr zu schaffen ist, gilt als verpasst
        for (let s = F; s < A; s++) if (on >> s & 1) {
          const v = t + Q[pos * N + fN[s]] - 2, z = s0[s - F + 1]; let g = -1, g2 = -1; for (let x = s0[s - F]; x < z; x++) if (v <= tM[x]) { if (g2 < 0) g2 = x; if (!(tC[x] & on & FM)) { g = x; break; } }
          if (g < 0) g = g2; if (g < 0) { on &= ~(1 << s); c += 9000; } else if (tM[g] < sm) { sm = tM[g]; fe = tE[g]; sh = s; }
        }
        for (let k = 0; k < F; k++) if (on >> k & 1 && fK[k] === 1 && t + Q[pos * N + fN[k]] > fb[k]) { on &= ~(1 << k); c += 9000; }
        if (sh >= 0) { f = sh; fm = sm; } for (let k = 0; k < F; k++) if (on >> k & 1 && fM[k] < fm) { f = k; fm = fM[k]; }
        let way = 0; if (f >= 0 && fN[f] >= 0) { way = B[pos * N + fN[f]]; if (way > fm - SB - t) way = Q[pos * N + fN[f]]; }
        const p = pi < NP; let e = 0, tr = 0, late = false, soft = false, a = pos, x = -1; // naechster Punkt: passt er vor den Termin?
        if (i < L) {
          x = o[i]; if (ND[x] >= 0) { a = ND[x]; tr = B[pos * N + a]; } let w = 0; if (!ME[x]) { const m = t + tr - M0; let k = m | 0; if (k > WL - 2) k = WL - 2; k += x * WL; w = W[k] + (W[k + 1] - W[k]) * (m - Math.floor(m)); }
          e = t + tr + w + ST[x]; if (sh >= 0 && e + Q[a * N + fN[sh]] > sm - SB) late = true; else for (let k = 0; k < F; k++) if (on >> k & 1 && e + (fN[k] < 0 ? 0 : Q[a * N + fN[k]]) > fM[k] - SB) { late = true; break; }
          soft = p && e > pM[pi] + LATER;
          if (!on && !p && (ME[x] ? e : t + tr) > C) { let u = 0; for (let k = i; k < L; k++) u += OV[o[k]]; if (rec) day = i; const z = c + t - t0 + walk * .3 + u; return z > thr ? Infinity : z; } // ab hier hat der Park zu
        }
        const due = p && t >= pM[pi] - EARLY, fits = p && (f < 0 || Math.max(t, pM[pi] - LATER) + pL[pi] + (fN[f] < 0 ? 0 : Q[pos * N + fN[f]]) <= fm - SB);
        const what = f >= 0 && f < F && fK[f] === 1 && t >= fa[f] - way ? 3 : due ? fits ? 2 : 3 : x >= 0 && !late && !(soft && fits) ? 1 : fits ? 2 : f >= 0 ? 3 : x >= 0 ? 1 : 0;
        if (!what) break; if (on !== on0) lim = limit(on, pi);
        if (what === 1) {
          i++; walk += tr; cnt++; tail = false; const r = AR[x]; if (r && r !== la) { if (been & r) c += AGAIN; been |= r; la = r; } const arr = t + tr; pos = a; t = e; R -= LB[x];
          if (ME[x]) {
            let d; if (ME[x] === 2) { const d1 = arr < 705 ? 705 - arr : arr > 840 ? arr - 840 : 0, d2 = arr < 1050 ? 1050 - arr : arr > 1110 ? arr - 1110 : 0; d = d1 < d2 ? d1 : d2; } else d = arr < 750 ? 750 - arr : arr > 1050 ? arr - 1050 : 0;
            c += d * .4 + (e > C ? OV[x] : 0); tail = cnt > 1; for (let k = 0; k < nm; k++) { const g = 90 - (arr - mE[k]); if (g > 0) c += g * (mS[k] < 0 ? .5 : 1); } mS[nm] = arr; mE[nm++] = e;
          } else if (arr > C) c += OV[x]; else if (arr > C - LAST) c += (arr - C + LAST) * (OV[x] > 1000 ? 100 : 4);
          if (rec) { cT[i] = t; cC[i] = c; cW[i] = walk; cR[i] = R; cP[i] = pos; cA[i] = la; cO[i] = on; cB[i] = been; cN[i] = nm; cQ[i] = cnt; cI[i] = pi; }
          else { const v = c + t - t0 + walk * .3; if (v + R > thr) return Infinity; const q = L - i - (t < C ? most[C - t | 0] : 0); if (q > 0 && v + q * omin > thr) return Infinity; }
        } else if (what === 2) { t = Math.max(t, pM[pi] - LATER) + pL[pi]; pi++; lim = limit(on, pi); cnt++; tail = false; }
        else {
          const z = t + way; on &= ~(1 << f); lim = limit(on, pi); walk += way; cnt++; tail = false; const r = fA[f]; if (r && r !== la) { if (been & r) c += AGAIN; been |= r; la = r; } if (fN[f] >= 0) pos = fN[f];
          if (f >= F) { if (z > fm - SB + 1) c += 60; if (z < fm) c -= SLACK * (fm - z); t = Math.max(fe, fm + 5, z); }
          else if (fK[f] === 1) t = Math.max(z, fa[f]) + fS[f];
          else { const s = Math.max(z, fa[f]); t = s + fS[f]; if (s > fa[f] + 1) c += (s - fa[f] - 1) * 20; for (let k = 0; k < nm; k++) if (mS[k] >= 0) { const g = 90 - (s - mE[k]); if (g > 0) c += g * .5; } mS[nm] = -1; mE[nm++] = t; }
        }
      }
      const z = c + t - t0 + walk * .3 + (tail ? 10 : 0); return z > thr ? Infinity : z;
    }
    return { run, day: () => day, at: i => ({ t: cT[i], pos: cP[i] }) };
  }
  const K0 = chain(), cost = o => K0.run(o, 0, Infinity, false), leg = (i, j) => ND[i] < 0 || ND[j] < 0 ? 5 : B[ND[i] * N + ND[j]] + (AR[i] === AR[j] ? 0 : 3);
  const near = Array.from({ length: L }, (_, i) => Int16Array.from(Array.from({ length: L }, (_, j) => j).filter(j => j !== i).sort((x, y) => leg(i, x) - leg(i, y)).slice(0, 6)));
  /* Ein Suchlauf. starts = Reihenfolgen zum Anfangen, step(p, k): k Versuche beim Fortschritt p (0 bis 1), best = bisher bestes Ergebnis */
  function search(starts, seed, rounds = 2) {
    let z = seed * 2654435761 >>> 0 || 1; const rnd = () => { z ^= z << 13; z >>>= 0; z ^= z >>> 17; z ^= z << 5; z >>>= 0; return z / 4294967296; }, ri = n => rnd() * n | 0;
    const { run, day: dayOf } = chain(), cur = new Int16Array(L), tmp = new Int16Array(L), P = new Int16Array(L), best = { o: null, c: Infinity }; let cc = 0, day = L, from = 0, to = 0, round = -1;
    const keep = () => { day = dayOf(); if (cc < best.c - 1e-6) { best.c = cc; best.o = Array.from(cur); } };
    const load = x => { cur.set(x); tmp.set(x); for (let i = 0; i < L; i++) P[cur[i]] = i; cc = run(cur, 0, Infinity, true); keep(); };
    /* Aenderungen stehen in tmp, betroffen sind die Stellen from bis to. shift: Abschnitt [i, i+n) beginnt danach bei j */
    const shift = (i, n, j, rev) => { if (j === i && !rev) return false; from = i < j ? i : j; to = (i > j ? i : j) + n; let w = from; if (j > i) for (let k = i + n; k < j + n; k++) tmp[w++] = cur[k]; if (rev) for (let k = i + n - 1; k >= i; k--) tmp[w++] = cur[k]; else for (let k = i; k < i + n; k++) tmp[w++] = cur[k]; if (j < i) for (let k = j; k < i; k++) tmp[w++] = cur[k]; return true; };
    const swap = (i, j) => { if (i === j) return false; if (i > j) { const q = i; i = j; j = q; } from = i; to = j + 1; for (let k = i; k <= j; k++) tmp[k] = cur[k]; tmp[i] = cur[j]; tmp[j] = cur[i]; return true; };
    const len = () => { let l = 1; while (l < 9 && rnd() < .62) l++; return l; }, inDay = () => day < L ? ri(Math.min(L, day + 1)) : ri(L), by = nb => nb[rnd() * rnd() * nb.length | 0];
    function move() {
      if (day < L && rnd() < .3) { // Tag zu voll: etwas von draussen ersetzt einen Punkt im Tag oder kommt dazu
        const j = day + ri(L - day); if (!day) return shift(j, 1, 0, false); const a = P[by(near[cur[j]])], i = rnd() < .5 && a < day ? a : ri(day); return rnd() < .5 ? swap(i, j) : shift(j, 1, rnd() < .5 ? i : i + 1, false);
      }
      const u = rnd();
      if (u < .45) { // Abschnitt neben einen nahen Nachbarn
        const i = inDay(), b = P[by(near[cur[i]])], rev = rnd() < .3, after = rnd() < .5, first = after !== rev, n = Math.min(len(), first ? L - i : i + 1), s = first ? i : i - n + 1; if (b >= s && b < s + n) return false;
        return shift(s, n, after ? b < s ? b + 1 : b - n + 1 : b < s ? b : b - n, rev && n > 1);
      }
      if (u < .7) { const n = Math.min(L - 1, len()), i = Math.min(inDay(), L - n); return shift(i, n, ri(L - n + 1), n > 1 && rnd() < .3); } // Abschnitt irgendwohin
      if (u < .8) { const n = Math.min(L, 2 + ri(Math.min(L - 1, 14))), i = Math.min(inDay(), L - n); return shift(i, n, i, true); } // Abschnitt umdrehen
      if (u < .9) return swap(inDay(), ri(L)); // zwei Punkte tauschen
      let i = inDay(), j = i + 1; const r = AR[cur[i]]; while (i > 0 && AR[cur[i - 1]] === r) i--; while (j < L && AR[cur[j]] === r) j++; const n = j - i; return n < L && shift(i, n, ri(L - n + 1), n > 1 && rnd() < .3); // ganzen Themenbereich versetzen
    }
    function step(p, k) {
      const q = Math.min(rounds - 1, p * rounds | 0); if (q !== round) { round = q; load(starts[(q + seed) % starts.length]); } if (L < 2) return;
      const T = 600 * (.4 / 600) ** Math.min(1, p * rounds - q);
      for (; k; k--) {
        if (!move()) continue; const c = run(tmp, from, cc - T * Math.log(rnd() + 1e-12), false); if (c === Infinity) { for (let i = from; i < to; i++) tmp[i] = cur[i]; continue; }
        for (let i = from; i < to; i++) P[cur[i] = tmp[i]] = i; cc = run(cur, from, Infinity, true); keep();
      }
    }
    return { step, best };
  }
  /* Letzter Schliff: jeden Punkt einmal ueberall probieren. Was nicht mehr in den Tag passt, kommt danach auf kurzem Weg hintereinander */
  function polish(o) {
    let x = o.slice(), c = cost(x); const relocate = (lo, f) => { for (let ok = true; ok;) { ok = false; for (let i = lo; i < L; i++) for (let j = lo; j < L; j++) { if (i === j) continue; const y = x.slice(); y.splice(j, 0, ...y.splice(i, 1)); const v = f(y); if (v < c - .01) { x = y; c = v; ok = true; } } } };
    relocate(0, cost); K0.run(Int16Array.from(x), 0, Infinity, true); const d = K0.day(), { pos } = K0.at(d), full = c; if (d >= L - 1) return x; const was = x;
    const rest = y => { let p = pos, l = 0, s = 0; const b = new Set(); for (let k = d; k < L; k++) { const a = y[k]; if (ND[a] >= 0) { s += B[p * N + ND[a]]; p = ND[a]; } if (AR[a] && AR[a] !== l) { if (b.has(AR[a])) s += AGAIN; b.add(l = AR[a]); } } return s; };
    c = rest(x); relocate(d, rest); return cost(x) <= full + .01 ? x : was;
  }
  return { cost, search, polish, L };
}
/* Im Hintergrund: { I, starts, seed, ms } rein, Zwischenstaende { p, c, o } und am Ende { done: 1 } raus */
if (typeof WorkerGlobalScope !== "undefined") onmessage = ({ data: { I, starts, seed, ms } }) => {
  const S = planer(I).search(starts, seed), t = performance.now(); let p = 0, told = 0;
  while (p < 1) { S.step(p, 300); p = Math.min(1, (performance.now() - t) / ms); if (p - told >= .1 && p < 1) postMessage({ p: told = p, c: S.best.c, o: S.best.o }); }
  postMessage({ p: 1, c: S.best.c, o: S.best.o, done: 1 });
};
if (typeof module !== "undefined") module.exports = { planer };
