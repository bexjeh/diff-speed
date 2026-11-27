// diff-speed: a faster drop-in for makefun-diff 1.0.0.
//
// Returns exactly makefun-diff's patch of { old, new } as one string, by the
// rule in the competition: lines are cut on '\n' only (a last line without
// '\n' is a line too, and two lines are equal only with their newline, or its
// absence, included); the common prefix is kept, then the common suffix of
// what is left; between them Myers's greedy forward search, furthest x per
// diagonal, deletion winning ties, no edge-diagonal pruning, snakes followed
// to the end; the patch is the makefun-diff/1 header, hunks with 3 kept lines
// of context, runs at most 6 kept lines apart sharing a hunk, deletions
// before insertions, and a '%' line after a line with no trailing newline.
//
// Speed comes from working on interned line ids (Int32Array) instead of
// strings: both texts share one Map<string, number> so equal lines get equal
// ids, the Myers search runs on typed arrays with one compact V row per d
// (slot j+1 holds diagonal k = 2j - d), and the patch is built as pieces
// joined once at the end. Deterministic: no clock, random, environment or
// I/O reads, nothing cached between cases.

/** The patch's first word. */
const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

const KEEP = 0;
const DELETE = -1;
const INSERT = 1;

/**
 * Myers's greedy search on the trimmed middle (a, b) as id arrays.
 * Returns the op sequence in order: 0 keep, -1 delete one old line,
 * 1 insert one new line. Exact reference semantics: for d = 0, 1, 2, ...
 * and k = -d..d step 2, the furthest x on k is one old line past the
 * (d-1)-point on k-1 (a deletion) or the (d-1)-point on k+1 (an insertion),
 * whichever lies further into the old text, the deletion when both reach the
 * same point; a move past either text's end is no candidate; every snake of
 * equal lines is followed to the end. The first path to reach both ends is
 * the script.
 */
function myersOps(a, b) {
  const N = a.length;
  const M = b.length;
  // An empty side is all insertions or all deletions.
  if (N === 0) {
    const ops = new Int8Array(M);
    ops.fill(INSERT);
    return ops;
  }
  if (M === 0) {
    const ops = new Int8Array(N);
    ops.fill(DELETE);
    return ops;
  }

  // Every d's V row, compact: row d is an Int32Array of length d + 3, slot
  // j + 1 holds the furthest x on diagonal k = 2j - d (j = 0..d); slots 0
  // and d + 2 are -1 pads, so the neighbours of any k are always in range
  // and a missing path reads as -1. Backtracking re-reads these rows.
  const rows = [];
  let x = 0;
  while (x < N && x < M && a[x] === b[x]) x++;
  const v0 = new Int32Array(3);
  v0[0] = -1;
  v0[1] = x;
  v0[2] = -1;
  rows.push(v0);
  if (x === N && x === M) return new Int8Array(0);

  const kFin = N - M;
  let D = -1;
  let kEnd = 0;
  outer: for (let d = 1; d <= N + M; d++) {
    const prev = rows[d - 1];
    const cur = new Int32Array(d + 3);
    // Only the two pad slots and the rare no-candidate slots need -1: every
    // other slot is written by the loop below, so no full fill is needed.
    cur[0] = -1;
    cur[d + 2] = -1;
    for (let j = 0, k = -d; j <= d; j++, k += 2) {
      const pd = prev[j]; // furthest x on diagonal k - 1 at depth d - 1
      const pi = prev[j + 1]; // furthest x on diagonal k + 1 at depth d - 1
      // Deletion: one old line past pd, valid while pd < N. Insertion: the
      // same x as pi, valid while its y, pi - (k + 1), is under M.
      let xDel = -2;
      let xIns = -2;
      if (pd >= 0 && pd < N) xDel = pd + 1;
      if (pi >= 0 && pi - k <= M) xIns = pi;
      if (xDel === -2 && xIns === -2) {
        cur[j + 1] = -1;
        continue;
      }
      // Deletion wins ties (xDel >= xIns).
      let nx = xDel >= xIns ? xDel : xIns;
      let ny = nx - k;
      while (nx < N && ny < M && a[nx] === b[ny]) {
        nx++;
        ny++;
      }
      cur[j + 1] = nx;
      if (nx === N && k === kFin) {
        D = d;
        kEnd = k;
        rows.push(cur);
        break outer;
      }
    }
    rows.push(cur);
  }
  if (D < 0) throw new Error('diff-speed: the search ended without reaching both ends');

  // Backtrack from (D, kEnd), recomputing each step's deletion-vs-insertion
  // choice with the same rule, and fill the ops from the end backwards.
  const ops = new Int8Array(N + M);
  let w = N + M;
  let k = kEnd;
  for (let d = D; d >= 1; d--) {
    const cur = rows[d];
    const prev = rows[d - 1];
    const j = (k + d) / 2;
    const xEnd = cur[j + 1];
    const pd = prev[j];
    const pi = prev[j + 1];
    let xDel = -2;
    let xIns = -2;
    if (pd >= 0 && pd < N) xDel = pd + 1;
    if (pi >= 0 && pi - k <= M) xIns = pi;
    const isDel = xDel >= xIns;
    const xPre = isDel ? xDel : xIns;
    for (let t = xEnd - 1; t >= xPre; t--) ops[--w] = KEEP;
    ops[--w] = isDel ? DELETE : INSERT;
    k = isDel ? k - 1 : k + 1;
  }
  const x0 = rows[0][1];
  for (let t = x0 - 1; t >= 0; t--) ops[--w] = KEEP;
  return ops.subarray(w);
}

/** make.fun's own patch of input.old into input.new, as one string. */
export function run(input) {
  const oldText = input.old;
  const newText = input.new;

  // Intern both texts' lines in one shared Map, keyed by the line's part
  // (the text before its '\n'). Only a text's last line can lack its '\n',
  // so only those two lines need ids distinct from the same part with one:
  // each bare last line gets a fresh id (shared when both bare last lines
  // have the same part). All other lines end with '\n' and are equal exactly
  // when their parts are equal.
  const map = new Map();
  let nextId = 0;
  const intern = (text) => {
    const parts = text.split('\n');
    const last = parts.length - 1;
    const bare = parts[last] !== '';
    const L = bare ? parts.length : last;
    const ids = new Int32Array(L);
    for (let i = 0; i < L; i++) {
      const p = parts[i];
      let id = map.get(p);
      if (id === undefined) {
        id = nextId++;
        map.set(p, id);
      }
      ids[i] = id;
    }
    return { parts, ids, bare, L };
  };
  const old = intern(oldText);
  const neu = intern(newText);
  // Each bare last line gets a fresh id (unique: nextId only grows), shared
  // only when both bare last lines have the same part. A fresh id is always
  // safe: the only line a bare last line may equal is the other text's bare
  // last line with the same part.
  let newBareShared = false;
  if (old.bare) {
    old.ids[old.L - 1] = nextId++;
    if (neu.bare && neu.parts[neu.L - 1] === old.parts[old.L - 1]) {
      neu.ids[neu.L - 1] = old.ids[old.L - 1];
      newBareShared = true;
    }
  }
  if (neu.bare && !newBareShared) neu.ids[neu.L - 1] = nextId++;

  const a = old.ids;
  const b = neu.ids;
  const n = a.length;
  const m = b.length;

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const ops = myersOps(a.subarray(prefix, n - suffix), b.subarray(prefix, m - suffix));

  // The runs of the edit script: [{ kind, count }], in order.
  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const lastRun = runs[runs.length - 1];
    if (lastRun !== undefined && lastRun.kind === kind) lastRun.count += count;
    else runs.push({ kind, count });
  };
  pushRun(KEEP, prefix);
  let curKind = 0;
  let curCount = 0;
  for (let i = 0; i < ops.length; i++) {
    const o = ops[i];
    if (o === curKind) {
      curCount++;
    } else {
      pushRun(curKind, curCount);
      curKind = o;
      curCount = 1;
    }
  }
  pushRun(curKind, curCount);
  pushRun(KEEP, suffix);

  // The change runs: each a stretch of deletions and insertions between two
  // kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const aParts = old.parts;
  const bParts = neu.parts;
  // The patch is built as pieces and joined once: each covered line is
  // pushed as three pieces (its op, its part, its terminator), so no
  // intermediate per-line string is ever built. A line that ends its text
  // with no newline is terminated by '\n%\n' instead of '\n'.
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push('=', aParts[at], at === n - 1 && old.bare ? '\n%\n' : '\n');
      for (let i = 0; i < c.dels; i++) {
        const idx = c.o + i;
        out.push('-', aParts[idx], idx === n - 1 && old.bare ? '\n%\n' : '\n');
      }
      for (let i = 0; i < c.ins; i++) {
        const idx = c.p + i;
        out.push('+', bParts[idx], idx === m - 1 && neu.bare ? '\n%\n' : '\n');
      }
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push('=', aParts[at], at === n - 1 && old.bare ? '\n%\n' : '\n');
  }
  return out.join('');
}
