// diff core: exact makefun-diff Myers, byte-level, in AssemblyScript.
// Input: two byte buffers (UTF-8 text). Output: patch bytes in outBuf.
// All line work is on bytes; equality is byte equality (== code-unit equality for UTF-8 text).

const SENTINEL: u16 = 0xffff;
const D_CAP: i32 = 8192; // WASM aborts (unreachable) past this D; JS falls back to exact JS.
let myersCapped: bool = false; // set when myersRuns aborts on capD

// ---- module state (reused across cases; rebuilt per call) ----
let bufA: Uint8Array = new Uint8Array(0);
let bufB: Uint8Array = new Uint8Array(0);
let outBuf: Uint8Array = new Uint8Array(1 << 20);
let outLen: i32 = 0;

// hash table (open addressing, power-of-two capacity)
let tabCap: i32 = 0;
let tabMask: i32 = 0;
let tabHashLo: Int32Array = new Int32Array(0);
let tabHashHi: Int32Array = new Int32Array(0);
let tabPtr: Int32Array = new Int32Array(0); // pointer (usize low 32) into bufA/bufB data -- see tabBase
let tabBase: Int32Array = new Int32Array(0); // 0 = bufA, 1 = bufB
let tabLen: Int32Array = new Int32Array(0);
let tabId: Int32Array = new Int32Array(0);
let tabUsed: Uint8Array = new Uint8Array(0);
let nextId: i32 = 0;

// per-line data
let startsA: Int32Array = new Int32Array(0);
let lensA: Int32Array = new Int32Array(0);
let idsA: Int32Array = new Int32Array(0);
let startsB: Int32Array = new Int32Array(0);
let lensB: Int32Array = new Int32Array(0);
let idsB: Int32Array = new Int32Array(0);

// trace: contiguous Uint16Array, trace[d*d + (k+d)] = x+1, or SENTINEL when dead
let trace: Uint16Array = new Uint16Array(0);
let traceCap: i32 = 0;

// ---- reusable scratch buffers (the stub runtime never frees, so nothing
// per-call may allocate: a 30k-case fuzz in one instance exhausts the 1 GiB
// memory cap otherwise, trapping in maybeGrowMemory) ----
let freqA: Int32Array = new Int32Array(0);
let freqB: Int32Array = new Int32Array(0);
let posB: Int32Array = new Int32Array(0);
let lisTails: Int32Array = new Int32Array(0);
let lisTailIdx: Int32Array = new Int32Array(0);
let lisPrev: Int32Array = new Int32Array(0);
let anchI: Int32Array = new Int32Array(0);
let anchJ: Int32Array = new Int32Array(0);
let trI: Int32Array = new Int32Array(0);
let trJ: Int32Array = new Int32Array(0);
let trL: Int32Array = new Int32Array(0);
let trK: Int32Array = new Int32Array(0);
let keptI: Int32Array = new Int32Array(0);
let keptJ: Int32Array = new Int32Array(0);
let keptL: Int32Array = new Int32Array(0);
let keptK: Int32Array = new Int32Array(0);
let fullRuns: Int32Array = new Int32Array(0);
let opsBuf: Int32Array = new Int32Array(0);
let segBuf: Int32Array = new Int32Array(0);
let chO: Int32Array = new Int32Array(0);
let chP: Int32Array = new Int32Array(0);
let chD: Int32Array = new Int32Array(0);
let chI: Int32Array = new Int32Array(0);
let hStart: Int32Array = new Int32Array(0);
let u32tmp: Uint8Array = new Uint8Array(12);

function ensureInt(a: Int32Array, cap: i32): Int32Array {
  return a.length >= cap ? a : new Int32Array(cap);
}

export function allocInput(which: i32, len: i32): i32 {
  if (which == 0) {
    if (bufA.length < len) bufA = new Uint8Array(len);
    return bufA.dataStart as i32;
  } else {
    if (bufB.length < len) bufB = new Uint8Array(len);
    return bufB.dataStart as i32;
  }
}

export function getOutPtr(): i32 { return outBuf.dataStart as i32; }
export function getOutLen(): i32 { return outLen; }

function rotl64(x: u64, n: i32): u64 { return (x << n) | (x >> (64 - n)); }

function hashBytes(ptr: usize, len: i32): u64 {
  let h: u64 = 0xcbf29ce484222325;
  for (let i = 0; i < len; i++) {
    h = rotl64(h, 5) ^ (load<u8>(ptr + i) as u64);
    h *= 0x517cc1b727220a95;
  }
  h ^= h >> 30; h *= 0xbf58476d1ce4e5b9;
  h ^= h >> 27; h *= 0x94d049bb133111eb;
  h ^= h >> 31;
  return h;
}

function bytesEqual(ptr1: usize, ptr2: usize, len: i32): bool {
  // compare 8 bytes at a time where possible
  let i = 0;
  while (i + 8 <= len) {
    if (load<u64>(ptr1 + i) != load<u64>(ptr2 + i)) return false;
    i += 8;
  }
  while (i < len) {
    if (load<u8>(ptr1 + i) != load<u8>(ptr2 + i)) return false;
    i++;
  }
  return true;
}

function tableInit(estDistinct: i32): void {
  let cap = 1024;
  while (cap < estDistinct * 2) cap <<= 1;
  if (cap != tabCap) {
    tabCap = cap; tabMask = cap - 1;
    tabHashLo = new Int32Array(cap);
    tabHashHi = new Int32Array(cap);
    tabPtr = new Int32Array(cap);
    tabBase = new Int32Array(cap);
    tabLen = new Int32Array(cap);
    tabId = new Int32Array(cap);
    tabUsed = new Uint8Array(cap);
  } else {
    tabUsed.fill(0);
  }
  nextId = 0;
}

function intern(ptr: usize, len: i32, base: i32): i32 {
  const h: u64 = hashBytes(ptr, len);
  const lo: i32 = h as i32;
  const hi: i32 = (h >> 32) as i32;
  let idx: i32 = lo & tabMask;
  const tlo = tabHashLo.dataStart, thi = tabHashHi.dataStart;
  const tptr = tabPtr.dataStart, tbase = tabBase.dataStart, tlen = tabLen.dataStart;
  const tid = tabId.dataStart, tused = tabUsed.dataStart;
  while (true) {
    if (load<u8>(tused + idx) == 0) {
      store<u8>(tused + idx, 1);
      store<i32>(tlo + (idx << 2), lo);
      store<i32>(thi + (idx << 2), hi);
      store<i32>(tptr + (idx << 2), ptr as i32);
      store<i32>(tbase + (idx << 2), base);
      store<i32>(tlen + (idx << 2), len);
      const id = nextId++;
      store<i32>(tid + (idx << 2), id);
      return id;
    }
    if (load<i32>(tlo + (idx << 2)) == lo && load<i32>(thi + (idx << 2)) == hi
      && load<i32>(tlen + (idx << 2)) == len) {
      const p2: usize = load<i32>(tptr + (idx << 2)) as usize;
      if (bytesEqual(ptr, p2, len)) return load<i32>(tid + (idx << 2));
    }
    idx = (idx + 1) & tabMask;
  }
}

// Scan one buffer into lines: fills starts/lens/ids (ids via interning).
// Returns line count.
function countLines(which: i32, len: i32): i32 {
  const buf: Uint8Array = which == 0 ? bufA : bufB;
  const base: usize = buf.dataStart as usize;
  let n = 0;
  for (let i = 0; i < len; i++) if (load<u8>(base + i) == 10) n++;
  if (len > 0 && load<u8>(base + len - 1) != 10) n++;
  return n;
}

function scan(which: i32, len: i32): i32 {
  const buf: Uint8Array = which == 0 ? bufA : bufB;
  const base: usize = buf.dataStart as usize;
  // count lines
  let n = 0;
  for (let i = 0; i < len; i++) if (load<u8>(base + i) == 10) n++;
  if (len > 0 && load<u8>(base + len - 1) != 10) n++;
  let starts: Int32Array, lens: Int32Array, ids: Int32Array;
  if (which == 0) {
    if (startsA.length < n) { startsA = new Int32Array(n); lensA = new Int32Array(n); idsA = new Int32Array(n); }
    starts = startsA; lens = lensA; ids = idsA;
  } else {
    if (startsB.length < n) { startsB = new Int32Array(n); lensB = new Int32Array(n); idsB = new Int32Array(n); }
    starts = startsB; lens = lensB; ids = idsB;
  }
  const sBase = starts.dataStart, lBase = lens.dataStart, iBase = ids.dataStart;
  let li = 0, s = 0;
  for (let i = 0; i < len; i++) {
    if (load<u8>(base + i) == 10) {
      const ll = i + 1 - s;
      store<i32>(sBase + (li << 2), s);
      store<i32>(lBase + (li << 2), ll);
      store<i32>(iBase + (li << 2), intern(base + s, ll, which));
      li++; s = i + 1;
    }
  }
  if (s < len) {
    const ll = len - s;
    store<i32>(sBase + (li << 2), s);
    store<i32>(lBase + (li << 2), ll);
    store<i32>(iBase + (li << 2), intern(base + s, ll, which));
    li++;
  }
  return n;
}

function traceEnsure(d: i32): void {
  const need: i64 = (d + 1) as i64 * ((d + 1) as i64);
  if (need > traceCap) {
    let cap: i64 = traceCap == 0 ? 1 << 20 : traceCap as i64;
    while (cap < need) cap <<= 1;
    const nt = new Uint16Array(cap as i32);
    if (traceCap > 0) nt.set(trace.subarray(0, traceCap));
    trace = nt; traceCap = cap as i32;
  }
}

function outGrow(need: i32): void {
  if (outLen + need > outBuf.length) {
    let cap = outBuf.length;
    while (outLen + need > cap) cap <<= 1;
    const nb = new Uint8Array(cap);
    nb.set(outBuf.subarray(0, outLen));
    outBuf = nb;
  }
}
function outByte(v: i32): void { outGrow(1); store<u8>(outBuf.dataStart + outLen, v); outLen++; }
function outAscii(s: string): void {
  outGrow(s.length);
  const p = outBuf.dataStart as usize;
  for (let i = 0; i < s.length; i++) store<u8>(p + outLen + i, s.charCodeAt(i));
  outLen += s.length;
}
function outU32(v: i32): void {
  const tmp = u32tmp;
  let n = 0;
  if (v == 0) { outByte(48); return; }
  let x = v;
  while (x > 0) { store<u8>(tmp.dataStart + n, 48 + (x % 10)); x = (x / 10) as i32; n++; }
  outGrow(n);
  const p = outBuf.dataStart as usize;
  for (let i = 0; i < n; i++) store<u8>(p + outLen + i, load<u8>(tmp.dataStart + n - 1 - i));
  outLen += n;
}
function outLine(which: i32, li: i32, op: i32): void {
  const buf: Uint8Array = which == 0 ? bufA : bufB;
  const base: usize = buf.dataStart as usize;
  const starts: Int32Array = which == 0 ? startsA : startsB;
  const lens: Int32Array = which == 0 ? lensA : lensB;
  const s: i32 = load<i32>(starts.dataStart + (li << 2));
  const ll: i32 = load<i32>(lens.dataStart + (li << 2));
  outByte(op);
  outGrow(ll + 2);
  memory.copy(outBuf.dataStart + outLen, base + s, ll);
  outLen += ll;
  if (load<u8>(base + s + ll - 1) != 10) { outByte(10); outByte(37); outByte(10); }
}

// Myers forward on idsA[aOff..aOff+n) vs idsB[bOff..bOff+m); writes runs as flat
// [kind,count,...] (kind 0=keep 1=del 2=ins) into the shared segBuf and returns
// the number of ints written. capD >= 0 aborts (sets myersCapped, returns 0)
// when the edit distance would exceed it; capD < 0 is uncapped except for the
// hard D_CAP, which traps (JS falls back to the exact JS path).
// Edge guards: the predecessors of (d,k) are (d-1,k-1) and (d-1,k+1), which
// exist only for k >= -d+2 and k <= d-2 respectively; reading them otherwise
// lands one slot outside row d-1 (row d-2's last entry, or the current row's
// first entry, or before the buffer at d=1) and invents a fake predecessor.
function myersRuns(a: Int32Array, aOff: i32, n: i32, b: Int32Array, bOff: i32, m: i32, capD: i32): i32 {
  if (n == 0 && m == 0) return 0;
  const aBase = a.dataStart as usize, bBase = b.dataStart as usize;
  let trBase = trace.dataStart as usize;
  let D = -1, finalK = 0;
  // forward
  for (let d = 0; d <= n + m; d++) {
    if (capD >= 0) { if (d > capD) { myersCapped = true; return 0; } }
    else if (d > D_CAP) unreachable();
    traceEnsure(d);
    trBase = trace.dataStart as usize;
    const snapOff: i32 = d * d;
    const prevOff: i32 = d == 0 ? 0 : (d - 1) * (d - 1);
    for (let k = -d; k <= d; k += 2) {
      let x: i32;
      if (d == 0) { x = -1; }
      else {
        let rm: i32 = -1, ad: i32 = -1;
        let canR = false, canA = false;
        if (k > -d + 1) {
          const v: u16 = load<u16>(trBase + ((prevOff + k + d - 2) << 1));
          if (v != SENTINEL) { rm = v as i32; canR = rm < n; }
        }
        if (k < d - 1) {
          const v: u16 = load<u16>(trBase + ((prevOff + k + d) << 1));
          if (v != SENTINEL) { ad = v as i32; canA = (ad - 1 - k) < m; }
        }
        if (!canR && !canA) { store<u16>(trBase + ((snapOff + k + d) << 1), SENTINEL); continue; }
        const byD: i32 = canR ? rm : -2;
        const byI: i32 = canA ? ad - 1 : -2;
        x = byD >= byI ? rm : ad - 1;
      }
      let y: i32 = x - k;
      while (x + 1 < n && y + 1 < m
        && load<i32>(aBase + ((aOff + x + 1) << 2)) == load<i32>(bBase + ((bOff + y + 1) << 2))) { x++; y++; }
      store<u16>(trBase + ((snapOff + k + d) << 1), (x + 1) as u16);
      if (x + 1 >= n && y + 1 >= m) { D = d; finalK = k; break; }
    }
    if (D >= 0) break;
  }
  if (D < 0) unreachable();
  trBase = trace.dataStart as usize;
  // backtrack into ops (reversed), max 2*D+1 entries of (kind,count)
  opsBuf = ensureInt(opsBuf, (2 * D + 2) * 2);
  const oBase = opsBuf.dataStart as usize;
  let oi = 0;
  let k = finalK;
  for (let d = D; d >= 1; d--) {
    const curOff: i32 = d * d;
    const x: i32 = (load<u16>(trBase + ((curOff + k + d) << 1)) as i32) - 1;
    const prevOff: i32 = (d - 1) * (d - 1);
    let rm: i32 = -1, ad: i32 = -1;
    let canR = false, canA = false;
    if (k > -d + 1) {
      const v: u16 = load<u16>(trBase + ((prevOff + k + d - 2) << 1));
      if (v != SENTINEL) { rm = v as i32; canR = rm < n; }
    }
    if (k < d - 1) {
      const v: u16 = load<u16>(trBase + ((prevOff + k + d) << 1));
      if (v != SENTINEL) { ad = v as i32; canA = (ad - 1 - k) < m; }
    }
    const byD: i32 = canR ? rm : -2;
    const byI: i32 = canA ? ad - 1 : -2;
    if (byD >= byI) {
      const keep: i32 = x - rm;
      if (keep > 0) { store<i32>(oBase + (oi << 2), 0); store<i32>(oBase + ((oi + 1) << 2), keep); oi += 2; }
      store<i32>(oBase + (oi << 2), 1); store<i32>(oBase + ((oi + 1) << 2), 1); oi += 2;
      k = k - 1;
    } else {
      const keep: i32 = x - (ad - 1);
      if (keep > 0) { store<i32>(oBase + (oi << 2), 0); store<i32>(oBase + ((oi + 1) << 2), keep); oi += 2; }
      store<i32>(oBase + (oi << 2), 2); store<i32>(oBase + ((oi + 1) << 2), 1); oi += 2;
      k = k + 1;
    }
  }
  {
    const x0: i32 = (load<u16>(trBase) as i32) - 1;
    if (x0 + 1 > 0) { store<i32>(oBase + (oi << 2), 0); store<i32>(oBase + ((oi + 1) << 2), x0 + 1); oi += 2; }
  }
  // reverse + merge into segBuf
  segBuf = ensureInt(segBuf, oi + 2);
  const rBase = segBuf.dataStart as usize;
  let ri = 0;
  for (let i = oi - 2; i >= 0; i -= 2) {
    const kind: i32 = load<i32>(oBase + (i << 2));
    const cnt: i32 = load<i32>(oBase + ((i + 1) << 2));
    if (ri > 0 && load<i32>(rBase + ((ri - 2) << 2)) == kind) {
      store<i32>(rBase + ((ri - 1) << 2), load<i32>(rBase + ((ri - 1) << 2)) + cnt);
    } else {
      store<i32>(rBase + (ri << 2), kind);
      store<i32>(rBase + ((ri + 1) << 2), cnt);
      ri += 2;
    }
  }
  return ri;
}

// Format patch from full runs (kind,count pairs incl. prefix/suffix keeps).
function formatPatch(runs: Int32Array, runLen: i32, n0: i32, m0: i32): void {
  outLen = 0;
  // changes
  // first pass: count hunks/deleted/inserted + collect change runs into temp arrays
  const maxCh = runLen / 2 + 2;
  chO = ensureInt(chO, maxCh); chP = ensureInt(chP, maxCh);
  chD = ensureInt(chD, maxCh); chI = ensureInt(chI, maxCh);
  let nCh = 0, deleted = 0, inserted = 0;
  let o = 0, p = 0;
  const rBase = runs.dataStart as usize;
  for (let i = 0; i < runLen; i += 2) {
    const kind: i32 = load<i32>(rBase + (i << 2));
    const cnt: i32 = load<i32>(rBase + ((i + 1) << 2));
    if (kind == 0) { o += cnt; p += cnt; continue; }
    if (nCh == 0 || load<i32>(chO.dataStart + ((nCh - 1) << 2)) + load<i32>(chD.dataStart + ((nCh - 1) << 2)) != o
      || load<i32>(chP.dataStart + ((nCh - 1) << 2)) + load<i32>(chI.dataStart + ((nCh - 1) << 2)) != p) {
      store<i32>(chO.dataStart + (nCh << 2), o);
      store<i32>(chP.dataStart + (nCh << 2), p);
      store<i32>(chD.dataStart + (nCh << 2), 0);
      store<i32>(chI.dataStart + (nCh << 2), 0);
      nCh++;
    }
    if (kind == 1) {
      store<i32>(chD.dataStart + ((nCh - 1) << 2), load<i32>(chD.dataStart + ((nCh - 1) << 2)) + cnt);
      o += cnt; deleted += cnt;
    } else {
      store<i32>(chI.dataStart + ((nCh - 1) << 2), load<i32>(chI.dataStart + ((nCh - 1) << 2)) + cnt);
      p += cnt; inserted += cnt;
    }
  }
  // hunks: group change runs <= 6 apart
  hStart = ensureInt(hStart, nCh + 1); // hunk start index in ch arrays
  let nH = 0;
  for (let i = 0; i < nCh; i++) {
    if (i == 0) { store<i32>(hStart.dataStart, 0); nH = 1; continue; }
    const prevO: i32 = load<i32>(chO.dataStart + ((i - 1) << 2));
    const prevD: i32 = load<i32>(chD.dataStart + ((i - 1) << 2));
    const curO: i32 = load<i32>(chO.dataStart + (i << 2));
    if (curO - (prevO + prevD) <= 6) continue;
    store<i32>(hStart.dataStart + (nH << 2), i);
    nH++;
  }
  store<i32>(hStart.dataStart + (nH << 2), nCh);
  outAscii("makefun-diff/1 old=");
  outU32(n0);
  outAscii(" new=");
  outU32(m0);
  outAscii(" hunks=");
  outU32(nH);
  outAscii(" deleted=");
  outU32(deleted);
  outAscii(" inserted=");
  outU32(inserted);
  outByte(10);
  for (let h = 0; h < nH; h++) {
    const first: i32 = load<i32>(hStart.dataStart + (h << 2));
    const last: i32 = load<i32>(hStart.dataStart + ((h + 1) << 2)) - 1;
    const fO: i32 = load<i32>(chO.dataStart + (first << 2));
    const fP: i32 = load<i32>(chP.dataStart + (first << 2));
    const lO: i32 = load<i32>(chO.dataStart + (last << 2));
    const lD: i32 = load<i32>(chD.dataStart + (last << 2));
    const lP: i32 = load<i32>(chP.dataStart + (last << 2));
    const lI: i32 = load<i32>(chI.dataStart + (last << 2));
    const oldStart: i32 = fO - 3 > 0 ? fO - 3 : 0;
    const newStart: i32 = fP - (fO - oldStart);
    let after: i32 = n0 - (lO + lD);
    if (after > 3) after = 3;
    const oldEnd: i32 = lO + lD + after;
    const newEnd: i32 = lP + lI + after;
    outAscii("@ ");
    outU32(oldStart + 1);
    outByte(32);
    outU32(oldEnd - oldStart);
    outByte(32);
    outU32(newStart + 1);
    outByte(32);
    outU32(newEnd - newStart);
    outByte(10);
    let at: i32 = oldStart;
    for (let c = first; c <= last; c++) {
      const cO: i32 = load<i32>(chO.dataStart + (c << 2));
      const cP: i32 = load<i32>(chP.dataStart + (c << 2));
      const cD: i32 = load<i32>(chD.dataStart + (c << 2));
      const cI: i32 = load<i32>(chI.dataStart + (c << 2));
      while (at < cO) { outLine(0, at, 61); at++; }
      for (let i = 0; i < cD; i++) outLine(0, cO + i, 45);
      for (let i = 0; i < cI; i++) outLine(1, cP + i, 43);
      at = cO + cD;
    }
    while (at < oldEnd) { outLine(0, at, 61); at++; }
  }
}

// ---- verified-anchor pipeline (v5) ----
// Unique lines (occurring once in each trimmed text) matched in order form
// candidate anchors; the LIS of them, grouped into maximal consecutive runs,
// is verified run by run: a run is kept only if the exact Myers script of
// its region passes through the run's start. Two region checks per run:
// (1) the region ending at the first later run covering the run's shadow
// (the alternative alignment's extent), and (2) the region ending at the
// first later run >= 64 lines past the run's end (past any self-consistent
// false cluster: a moved block is <= 30 lines and only wins the LIS when
// the lines it displaces hold fewer anchors than it). A fixpoint pass
// re-verifies until stable. Kept runs are joined by exact Myers per segment,
// so the result is the global greedy script whenever every kept run lies on
// it -- which the region checks establish -- and any run that fails is
// dropped, letting the segment Myers handle its region exactly.

// Segment bounds (trimmed), set by run().
let segA0: i32 = 0, segB0: i32 = 0, segA1: i32 = 0, segB1: i32 = 0;
// Run buffers (reused across cases; grown as needed).
let runI: Int32Array = new Int32Array(0);
let runJ: Int32Array = new Int32Array(0);
let runLen: Int32Array = new Int32Array(0);
let runK: Int32Array = new Int32Array(0);

function ensureRuns(cap: i32): void {
  if (runI.length < cap) {
    runI = new Int32Array(cap); runJ = new Int32Array(cap);
    runLen = new Int32Array(cap); runK = new Int32Array(cap);
  }
}

// Does the run list in segBuf (len ints, over the segment starting at
// aOff/bOff) match the old line at segment offset io with the new line at
// offset jo as KEEP?
function passesThrough(len: i32, io: i32, jo: i32): bool {
  let o = 0, p = 0;
  const base = segBuf.dataStart as usize;
  for (let i = 0; i < len; i += 2) {
    const kind: i32 = load<i32>(base + (i << 2));
    const cnt: i32 = load<i32>(base + ((i + 1) << 2));
    if (kind == 0) {
      if (io >= o && io < o + cnt) return p + (io - o) == jo;
      o += cnt; p += cnt;
    } else if (kind == 1) {
      if (io >= o && io < o + cnt) return false;
      o += cnt;
    } else {
      if (jo >= p && jo < p + cnt) return false;
      p += cnt;
    }
  }
  return false;
}

// One region check: the exact Myers script of old[prevI+1..endI) vs
// new[prevJ+1..endJ) must pass through the run's start (ri, rj).
function regionCheck(ri: i32, rj: i32, prevI: i32, prevJ: i32, endI: i32, endJ: i32): bool {
  const sn: i32 = endI - prevI - 1, sm: i32 = endJ - prevJ - 1;
  if (sn < 0 || sm < 0) return false;
  myersCapped = false;
  const segLen = myersRuns(idsA, prevI + 1, sn, idsB, prevJ + 1, sm, 256);
  if (myersCapped) return false;
  return passesThrough(segLen, ri - (prevI + 1), rj - (prevJ + 1));
}

function verifyRun(ri: i32, rj: i32, rlen: i32, prevI: i32, prevJ: i32,
  poolI: Int32Array, poolJ: Int32Array, poolLen: i32, poolIdx: i32): bool {
  // Stage 1 (shadow): first later pool run covering the run's shadow.
  const needI: i32 = ri + (rj - prevJ);
  const needJ: i32 = rj + (ri - prevI);
  let endI: i32 = segA1, endJ: i32 = segB1;
  const pIBase = poolI.dataStart as usize, pJBase = poolJ.dataStart as usize;
  for (let t = poolIdx + 1; t < poolLen; t++) {
    if (load<i32>(pIBase + (t << 2)) >= needI && load<i32>(pJBase + (t << 2)) >= needJ) {
      endI = load<i32>(pIBase + (t << 2)); endJ = load<i32>(pJBase + (t << 2)); break;
    }
  }
  if (!regionCheck(ri, rj, prevI, prevJ, endI, endJ)) return false;
  // Stage 2 (lookahead): first later pool run >= 64 lines past the run's end.
  const farI: i32 = ri + rlen + 64, farJ: i32 = rj + rlen + 64;
  endI = segA1; endJ = segB1;
  for (let t = poolIdx + 1; t < poolLen; t++) {
    if (load<i32>(pIBase + (t << 2)) >= farI && load<i32>(pJBase + (t << 2)) >= farJ) {
      endI = load<i32>(pIBase + (t << 2)); endJ = load<i32>(pJBase + (t << 2)); break;
    }
  }
  return regionCheck(ri, rj, prevI, prevJ, endI, endJ);
}

export function run(aLen: i32, bLen: i32): i32 {
  // Size the intern table from the exact line counts (counted first), so the
  // load factor stays <= 0.5 for any input, not just generator-shaped ones.
  const est: i32 = countLines(0, aLen) + countLines(1, bLen);
  tableInit(est);
  const n0 = scan(0, aLen);
  const m0 = scan(1, bLen);
  // The trace stores x+1 as u16; guard the line counts (the scored sets have
  // <= 40,000 lines). JS falls back to the exact JS path when this returns -1.
  if (n0 > 60000 || m0 > 60000) return -1;
  let prefix = 0;
  const aBase = idsA.dataStart as usize, bBase = idsB.dataStart as usize;
  while (prefix < n0 && prefix < m0
    && load<i32>(aBase + (prefix << 2)) == load<i32>(bBase + (prefix << 2))) prefix++;
  let suffix = 0;
  while (suffix < n0 - prefix && suffix < m0 - prefix
    && load<i32>(aBase + ((n0 - 1 - suffix) << 2)) == load<i32>(bBase + ((m0 - 1 - suffix) << 2))) suffix++;
  segA0 = prefix; segB0 = prefix; segA1 = n0 - suffix; segB1 = m0 - suffix;
  const n: i32 = segA1 - segA0, m: i32 = segB1 - segB0;

  // --- candidate anchors: unique lines, LIS over their new positions ---
  const tot: i32 = nextId;
  freqA = ensureInt(freqA, tot > 0 ? tot : 1);
  freqB = ensureInt(freqB, tot > 0 ? tot : 1);
  freqA.fill(0, 0, tot); freqB.fill(0, 0, tot);
  const fABase = freqA.dataStart as usize, fBBase = freqB.dataStart as usize;
  for (let i = segA0; i < segA1; i++) {
    const id: i32 = load<i32>(aBase + (i << 2));
    store<i32>(fABase + (id << 2), load<i32>(fABase + (id << 2)) + 1);
  }
  for (let j = segB0; j < segB1; j++) {
    const id: i32 = load<i32>(bBase + (j << 2));
    store<i32>(fBBase + (id << 2), load<i32>(fBBase + (id << 2)) + 1);
  }
  posB = ensureInt(posB, tot > 0 ? tot : 1);
  posB.fill(-1, 0, tot);
  const pBBase = posB.dataStart as usize;
  for (let j = segB0; j < segB1; j++) {
    const id: i32 = load<i32>(bBase + (j << 2));
    if (load<i32>(fABase + (id << 2)) == 1 && load<i32>(fBBase + (id << 2)) == 1)
      store<i32>(pBBase + (id << 2), j);
  }
  ensureRuns(n + 1);
  const candI = runI, candJ = runJ; // reuse run buffers for candidates
  const cIBase = candI.dataStart as usize, cJBase = candJ.dataStart as usize;
  let nCand: i32 = 0;
  for (let i = segA0; i < segA1; i++) {
    const id: i32 = load<i32>(aBase + (i << 2));
    if (load<i32>(fABase + (id << 2)) == 1) {
      const j: i32 = load<i32>(pBBase + (id << 2));
      if (j != -1) {
        store<i32>(cIBase + (nCand << 2), i);
        store<i32>(cJBase + (nCand << 2), j);
        nCand++;
      }
    }
  }
  // Patience LIS (strictly increasing) over candJ.
  lisTails = ensureInt(lisTails, nCand > 0 ? nCand : 1);
  lisTailIdx = ensureInt(lisTailIdx, nCand > 0 ? nCand : 1);
  lisPrev = ensureInt(lisPrev, nCand > 0 ? nCand : 1);
  lisPrev.fill(-1, 0, nCand);
  const tails = lisTails, tailIdx = lisTailIdx, prev = lisPrev;
  const tBase = tails.dataStart as usize, tiBase = tailIdx.dataStart as usize, prBase = prev.dataStart as usize;
  let tailsLen: i32 = 0;
  for (let c = 0; c < nCand; c++) {
    const v: i32 = load<i32>(cJBase + (c << 2));
    let lo: i32 = 0, hi: i32 = tailsLen;
    while (lo < hi) {
      const mid: i32 = (lo + hi) >> 1;
      if (load<i32>(tBase + (mid << 2)) < v) lo = mid + 1; else hi = mid;
    }
    store<i32>(tBase + (lo << 2), v);
    store<i32>(tiBase + (lo << 2), c);
    if (lo == tailsLen) tailsLen++;
    store<i32>(prBase + (c << 2), lo > 0 ? load<i32>(tiBase + ((lo - 1) << 2)) : -1);
  }
  // Reconstruct anchors in order into fresh arrays (candidates are in runI/runJ).
  anchI = ensureInt(anchI, tailsLen > 0 ? tailsLen : 1);
  anchJ = ensureInt(anchJ, tailsLen > 0 ? tailsLen : 1);
  const anIBase = anchI.dataStart as usize, anJBase = anchJ.dataStart as usize;
  let cur: i32 = tailsLen > 0 ? load<i32>(tiBase + ((tailsLen - 1) << 2)) : -1;
  let ai: i32 = tailsLen - 1;
  while (cur != -1) {
    store<i32>(anIBase + (ai << 2), load<i32>(cIBase + (cur << 2)));
    store<i32>(anJBase + (ai << 2), load<i32>(cJBase + (cur << 2)));
    ai--;
    cur = load<i32>(prBase + (cur << 2));
  }
  // Group anchors into maximal consecutive runs.
  ensureRuns(tailsLen + 1);
  const rIBase = runI.dataStart as usize, rJBase = runJ.dataStart as usize;
  const rLBase = runLen.dataStart as usize, rKBase = runK.dataStart as usize;
  let nRuns: i32 = 0;
  for (let t = 0; t < tailsLen; t++) {
    const i: i32 = load<i32>(anIBase + (t << 2));
    const j: i32 = load<i32>(anJBase + (t << 2));
    if (nRuns > 0
      && i == load<i32>(rIBase + ((nRuns - 1) << 2)) + load<i32>(rLBase + ((nRuns - 1) << 2))
      && j == load<i32>(rJBase + ((nRuns - 1) << 2)) + load<i32>(rLBase + ((nRuns - 1) << 2))) {
      store<i32>(rLBase + ((nRuns - 1) << 2), load<i32>(rLBase + ((nRuns - 1) << 2)) + 1);
    } else {
      store<i32>(rIBase + (nRuns << 2), i);
      store<i32>(rJBase + (nRuns << 2), j);
      store<i32>(rLBase + (nRuns << 2), 1);
      store<i32>(rKBase + (nRuns << 2), i - j);
      nRuns++;
    }
  }
  // Pass 1: verify runs in order against the candidate pool.
  trI = ensureInt(trI, nRuns > 0 ? nRuns : 1);
  trJ = ensureInt(trJ, nRuns > 0 ? nRuns : 1);
  trL = ensureInt(trL, nRuns > 0 ? nRuns : 1);
  trK = ensureInt(trK, nRuns > 0 ? nRuns : 1);
  keptI = ensureInt(keptI, nRuns > 0 ? nRuns : 1);
  keptJ = ensureInt(keptJ, nRuns > 0 ? nRuns : 1);
  keptL = ensureInt(keptL, nRuns > 0 ? nRuns : 1);
  keptK = ensureInt(keptK, nRuns > 0 ? nRuns : 1);
  let nTr: i32 = 0;
  {
    let prevI: i32 = segA0 - 1, prevJ: i32 = segB0 - 1;
    const trIBase = trI.dataStart as usize, trJBase = trJ.dataStart as usize;
    const trLBase = trL.dataStart as usize, trKBase = trK.dataStart as usize;
    for (let t = 0; t < nRuns; t++) {
      const ri: i32 = load<i32>(rIBase + (t << 2));
      const rj: i32 = load<i32>(rJBase + (t << 2));
      const rl: i32 = load<i32>(rLBase + (t << 2));
      if (verifyRun(ri, rj, rl, prevI, prevJ, runI, runJ, nRuns, t)) {
        store<i32>(trIBase + (nTr << 2), ri);
        store<i32>(trJBase + (nTr << 2), rj);
        store<i32>(trLBase + (nTr << 2), rl);
        store<i32>(trKBase + (nTr << 2), ri - rj);
        nTr++;
        prevI = ri + rl - 1; prevJ = rj + rl - 1;
      }
    }
  }
  // Fixpoint: re-verify trusted runs against the trusted pool until stable.
  for (let iter = 0; iter < 20; iter++) {
    let nKept: i32 = 0, dropped: i32 = 0;
    let prevI: i32 = segA0 - 1, prevJ: i32 = segB0 - 1;
    const kIBase = keptI.dataStart as usize, kJBase = keptJ.dataStart as usize;
    const kLBase = keptL.dataStart as usize, kKBase = keptK.dataStart as usize;
    const trIBase = trI.dataStart as usize, trJBase = trJ.dataStart as usize;
    const trLBase = trL.dataStart as usize;
    for (let t = 0; t < nTr; t++) {
      const ri: i32 = load<i32>(trIBase + (t << 2));
      const rj: i32 = load<i32>(trJBase + (t << 2));
      const rl: i32 = load<i32>(trLBase + (t << 2));
      if (verifyRun(ri, rj, rl, prevI, prevJ, trI, trJ, nTr, t)) {
        store<i32>(kIBase + (nKept << 2), ri);
        store<i32>(kJBase + (nKept << 2), rj);
        store<i32>(kLBase + (nKept << 2), rl);
        store<i32>(kKBase + (nKept << 2), ri - rj);
        nKept++;
        prevI = ri + rl - 1; prevJ = rj + rl - 1;
      } else dropped++;
    }
    // swap the trusted/kept buffer sets for the next pass
    let tmpA = trI; trI = keptI; keptI = tmpA;
    tmpA = trJ; trJ = keptJ; keptJ = tmpA;
    tmpA = trL; trL = keptL; keptL = tmpA;
    tmpA = trK; trK = keptK; keptK = tmpA;
    nTr = nKept;
    if (dropped == 0) break;
  }
  // Final assembly: exact Myers per segment between trusted runs.
  // Size bound: each segment contributes <= 4*D_seg+4 ints, sum D_seg <= n+m,
  // plus 2 ints per trusted run and the prefix/suffix keeps.
  fullRuns = ensureInt(fullRuns, 4 * (n + m) + 4 * (nTr + 1) + 16);
  const full = fullRuns;
  const fBase = full.dataStart as usize;
  let fi: i32 = 0;
  if (prefix > 0) { store<i32>(fBase, 0); store<i32>(fBase + 4, prefix); fi = 2; }
  let curI: i32 = segA0 - 1, curJ: i32 = segB0 - 1;
  const trIBase2 = trI.dataStart as usize, trJBase2 = trJ.dataStart as usize;
  const trLBase2 = trL.dataStart as usize;
  for (let t = 0; t <= nTr; t++) {
    const isEnd: bool = t == nTr;
    const Ri: i32 = isEnd ? segA1 : load<i32>(trIBase2 + (t << 2));
    const Rj: i32 = isEnd ? segB1 : load<i32>(trJBase2 + (t << 2));
    const Rl: i32 = isEnd ? 0 : load<i32>(trLBase2 + (t << 2));
    const sn: i32 = Ri - curI - 1, sm: i32 = Rj - curJ - 1;
    if (sn > 0 || sm > 0) {
      const segLen = myersRuns(idsA, curI + 1, sn, idsB, curJ + 1, sm, -1);
      const sBase = segBuf.dataStart as usize;
      for (let i = 0; i < segLen; i++) {
        store<i32>(fBase + ((fi + i) << 2), load<i32>(sBase + (i << 2)));
      }
      fi += segLen;
    }
    if (Rl > 0) {
      // merge with a preceding KEEP if adjacent
      if (fi > 0 && load<i32>(fBase + ((fi - 2) << 2)) == 0) {
        store<i32>(fBase + ((fi - 1) << 2), load<i32>(fBase + ((fi - 1) << 2)) + Rl);
      } else {
        store<i32>(fBase + (fi << 2), 0);
        store<i32>(fBase + ((fi + 1) << 2), Rl);
        fi += 2;
      }
    }
    curI = Ri + Rl - 1; curJ = Rj + Rl - 1;
  }
  if (suffix > 0) {
    if (fi > 0 && load<i32>(fBase + ((fi - 2) << 2)) == 0) {
      store<i32>(fBase + ((fi - 1) << 2), load<i32>(fBase + ((fi - 1) << 2)) + suffix);
    } else {
      store<i32>(fBase + (fi << 2), 0);
      store<i32>(fBase + ((fi + 1) << 2), suffix);
      fi += 2;
    }
  }
  formatPatch(fullRuns, fi, n0, m0);
  return outLen;
}
