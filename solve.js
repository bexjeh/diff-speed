// diff-speed round 2: a faster drop-in for makefun-diff 1.0.0.
//
// The fast path is WebAssembly (diff.wasm, built from the AssemblyScript
// source diff.ts shipped beside it): byte-level line interning with a strong
// 64-bit mix, verified unique-line anchors (longest increasing subsequence of
// lines occurring once in each text, each anchor run verified against the
// exact Myers script of its region, with a fixpoint pass), and exact Myers
// on the small segments between trusted anchors. The anchor checks establish
// that every kept run lies on the global greedy script, so the assembled
// patch is byte-identical to makefun-diff 1.0.0's.
//
// The slow path is a pure-JavaScript exact Myers (same tie rules, same patch
// format). It runs only when the WebAssembly module cannot load, when it
// refuses an input (over 60,000 lines, or a segment edit distance over
// 8,192), or when it traps: the scored sets are generator-drawn (at most
// 40,000 lines, edit distance around 3,500-4,000), so the fast path handles
// them and the fallback is a safety net for off-distribution inputs.
//
// run(input) takes { old, new } strings and returns makefun-diff's patch as
// one string. Nothing is cached from one case to the next.

import { readFileSync } from 'node:fs';

const encoder = new TextEncoder();
const decoder = new TextDecoder();

// Synchronously instantiate the module once, at import time: no async I/O,
// and the compile cost is paid once per process, not once per case.
let wasm = null;
try {
  const bytes = readFileSync(new URL('./diff.wasm', import.meta.url));
  const mod = new WebAssembly.Module(bytes);
  wasm = new WebAssembly.Instance(mod, {
    env: { abort() { throw new Error('diff.wasm abort'); } },
  }).exports;
} catch {
  wasm = null; // fall back to the exact JS path below
}

function wasmRun(oldText, newText) {
  const a = encoder.encode(oldText);
  const b = encoder.encode(newText);
  const mem = wasm.memory;
  const pa = wasm.allocInput(0, a.length);
  new Uint8Array(mem.buffer, pa, a.length).set(a);
  const pb = wasm.allocInput(1, b.length);
  new Uint8Array(mem.buffer, pb, b.length).set(b);
  const len = wasm.run(a.length, b.length);
  if (len < 0) return null; // input refused: too many lines
  return decoder.decode(new Uint8Array(mem.buffer, wasm.getOutPtr(), len));
}

export function run(input) {
  if (!input || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('run(input) needs { old, new } strings');
  }
  if (wasm !== null) {
    try {
      const out = wasmRun(input.old, input.new);
      if (out !== null) return out;
    } catch {
      // WASM trap (edit distance over the hard cap, or a bad build): fall back.
    }
  }
  return jsDiff(input.old, input.new);
}

// ---- exact pure-JS fallback (makefun-diff 1.0.0 semantics) ----

// A text is cut after every \n, the only separator (a \r is part of its
// line); a last line with no \n is a line too; empty text has no lines.
function splitLines(text) {
  const lines = [];
  let s = 0;
  for (let i = 0; i < text.length; i++) {
    if (text.charCodeAt(i) === 10) { lines.push(text.slice(s, i + 1)); s = i + 1; }
  }
  if (s < text.length) lines.push(text.slice(s));
  return lines;
}

// Myers greedy on line arrays a (old) and b (new); returns runs as
// [kind, count] pairs, kind 0 = keep, 1 = delete, 2 = insert. x is the
// 0-based index of the furthest old line reached (-1 = none consumed);
// the trace stores x+1, or -1 for a dead diagonal. Deletion is preferred
// over insertion when both reach the same point; no edge diagonal is
// pruned (a predecessor exists only for k >= -d+2 via deletion and
// k <= d-2 via insertion); every equal run is followed to its end.
function myersRuns(a, b) {
  const n = a.length, m = b.length;
  if (n === 0 && m === 0) return [];
  const trace = [];
  let D = -1, finalK = 0;
  for (let d = 0; d <= n + m; d++) {
    const row = new Int32Array(2 * d + 1).fill(-1);
    const prev = d === 0 ? null : trace[d - 1];
    for (let k = -d; k <= d; k += 2) {
      let x;
      if (d === 0) {
        x = -1;
      } else {
        let rm = -1, ad = -1, canR = false, canA = false;
        if (k > -d + 1) {
          const v = prev[(k - 1) + (d - 1)];
          if (v >= 0) { rm = v; canR = rm < n; }
        }
        if (k < d - 1) {
          const v = prev[(k + 1) + (d - 1)];
          if (v >= 0) { ad = v; canA = (ad - 1 - k) < m; }
        }
        if (!canR && !canA) { row[k + d] = -1; continue; }
        const byD = canR ? rm : -2;
        const byI = canA ? ad - 1 : -2;
        x = byD >= byI ? rm : ad - 1;
      }
      let y = x - k;
      while (x + 1 < n && y + 1 < m && a[x + 1] === b[y + 1]) { x++; y++; }
      row[k + d] = x + 1;
      if (x + 1 >= n && y + 1 >= m) { D = d; finalK = k; break; }
    }
    trace.push(row);
    if (D >= 0) break;
  }
  if (D < 0) throw new Error('Myers search did not reach the end');
  // Backtrack, recomputing the same tie rule from the snapshots.
  const ops = []; // reversed [kind, count]
  let k = finalK;
  for (let d = D; d >= 1; d--) {
    const x = trace[d][k + d] - 1;
    const prev = trace[d - 1];
    let rm = -1, ad = -1, canR = false, canA = false;
    if (k > -d + 1) {
      const v = prev[(k - 1) + (d - 1)];
      if (v >= 0) { rm = v; canR = rm < n; }
    }
    if (k < d - 1) {
      const v = prev[(k + 1) + (d - 1)];
      if (v >= 0) { ad = v; canA = (ad - 1 - k) < m; }
    }
    const byD = canR ? rm : -2;
    const byI = canA ? ad - 1 : -2;
    if (byD >= byI) {
      const keep = x - rm;
      if (keep > 0) ops.push([0, keep]);
      ops.push([1, 1]);
      k = k - 1;
    } else {
      const keep = x - (ad - 1);
      if (keep > 0) ops.push([0, keep]);
      ops.push([2, 1]);
      k = k + 1;
    }
  }
  const x0 = trace[0][0] - 1;
  if (x0 + 1 > 0) ops.push([0, x0 + 1]);
  ops.reverse();
  const runs = [];
  for (const [kind, cnt] of ops) {
    if (runs.length > 0 && runs[runs.length - 1][0] === kind) runs[runs.length - 1][1] += cnt;
    else runs.push([kind, cnt]);
  }
  return runs;
}

// Render runs (kind,count pairs over the whole texts) as makefun-diff's
// patch: header `makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I`,
// hunk lines `@ os ol ns nl`, `=`/`-`/`+` lines, 3 kept lines of context,
// deletions before insertions in each run, runs at most 6 kept lines apart
// sharing a hunk, a line with no newline at end of text written with one
// and followed by a `%` line, identical texts = the header line alone.
function formatPatch(runs, a, b) {
  const n0 = a.length, m0 = b.length;
  const chO = [], chP = [], chD = [], chI = [];
  let deleted = 0, inserted = 0, o = 0, p = 0;
  for (const [kind, cnt] of runs) {
    if (kind === 0) { o += cnt; p += cnt; continue; }
    if (chO.length === 0 || chO[chO.length - 1] + chD[chD.length - 1] !== o
      || chP[chP.length - 1] + chI[chI.length - 1] !== p) {
      chO.push(o); chP.push(p); chD.push(0); chI.push(0);
    }
    if (kind === 1) { chD[chD.length - 1] += cnt; o += cnt; deleted += cnt; }
    else { chI[chI.length - 1] += cnt; p += cnt; inserted += cnt; }
  }
  const nCh = chO.length;
  const hStart = [];
  for (let i = 0; i < nCh; i++) {
    if (i === 0 || chO[i] - (chO[i - 1] + chD[i - 1]) > 6) hStart.push(i);
  }
  hStart.push(nCh);
  const nH = hStart.length - 1;
  let out = `makefun-diff/1 old=${n0} new=${m0} hunks=${nH} deleted=${deleted} inserted=${inserted}\n`;
  const lineOut = (which, li, op) => {
    const line = (which === 0 ? a : b)[li];
    out += op + line;
    if (!line.endsWith('\n')) out += '\n%\n';
  };
  for (let h = 0; h < nH; h++) {
    const first = hStart[h], last = hStart[h + 1] - 1;
    const fO = chO[first], fP = chP[first];
    const lO = chO[last], lD = chD[last], lP = chP[last], lI = chI[last];
    const oldStart = fO - 3 > 0 ? fO - 3 : 0;
    const newStart = fP - (fO - oldStart);
    let after = n0 - (lO + lD);
    if (after > 3) after = 3;
    const oldEnd = lO + lD + after;
    const newEnd = lP + lI + after;
    out += `@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`;
    let at = oldStart;
    for (let c = first; c <= last; c++) {
      const cO = chO[c], cP = chP[c], cD = chD[c], cI = chI[c];
      while (at < cO) { lineOut(0, at, '='); at++; }
      for (let i = 0; i < cD; i++) lineOut(0, cO + i, '-');
      for (let i = 0; i < cI; i++) lineOut(1, cP + i, '+');
      at = cO + cD;
    }
    while (at < oldEnd) { lineOut(0, at, '='); at++; }
  }
  return out;
}

function jsDiff(oldText, newText) {
  const a = splitLines(oldText), b = splitLines(newText);
  const n0 = a.length, m0 = b.length;
  let prefix = 0;
  while (prefix < n0 && prefix < m0 && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n0 - prefix && suffix < m0 - prefix
    && a[n0 - 1 - suffix] === b[m0 - 1 - suffix]) suffix++;
  const seg = myersRuns(a.slice(prefix, n0 - suffix), b.slice(prefix, m0 - suffix));
  const runs = [];
  if (prefix > 0) runs.push([0, prefix]);
  for (const r of seg) runs.push(r);
  if (suffix > 0) runs.push([0, suffix]);
  const merged = [];
  for (const [kind, cnt] of runs) {
    if (merged.length > 0 && merged[merged.length - 1][0] === kind) merged[merged.length - 1][1] += cnt;
    else merged.push([kind, cnt]);
  }
  return formatPatch(merged, a, b);
}
