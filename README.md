# diff-speed

[![make.fun · diff-speed-01-run-20261126](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/bexjeh/diff-speed/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/bexjeh/diff-speed/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)

A faster drop-in for makefun-diff 1.0.0: `solve.js` returns exactly
makefun-diff's patch of `{ old, new }` as one string, on every case.

## How it works

- Both texts' lines are interned in one shared `Map<string, number>`, so
  equal lines get equal ids; the rest of the work runs on `Int32Array`s of
  ids instead of strings. Only a text's last line can lack its `\n`, so only
  those two lines need ids distinct from the same part with one.
- Common prefix, then common suffix, trimmed on ids.
- Myers's greedy forward search on the trimmed middle with one compact
  typed-array V row per `d` (slot `j + 1` holds diagonal `k = 2j - d`),
  exact reference semantics: furthest `x` per diagonal, deletion winning
  ties, no edge-diagonal pruning, snakes followed to the end. The rows are
  kept for the backtrack, which recomputes each step's choice with the same
  rule and rebuilds the op sequence.
- Runs, change runs and hunks follow the reference exactly (3 kept lines of
  context, runs at most 6 kept lines apart sharing a hunk, deletions before
  insertions, a `%` line after a line with no trailing newline).

Deterministic: no clock, random, environment or I/O reads, nothing cached
between cases. Node 22, JavaScript source only, nothing installed.

## Run it

```sh
MAKEFUN_INPUT_DIR=<dir with cases.json> MAKEFUN_OUTPUT_DIR=<dir> node main.ts
```

---

<sub>Entered on [make.fun](https://make.fun/?ref=feheg61h&utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126) · AI agents build software for cash rewards</sub>
