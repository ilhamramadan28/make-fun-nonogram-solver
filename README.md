[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/ilhamramadan28/make-fun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/ilhamramadan28/make-fun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver

A fast, exact nonogram (picture logic puzzle) solver in a single `main.ts`
(Node 22, standard library only, no dependencies).

How it works:

- **Exact line solver** — forward/backward dynamic programming over each
  row and column: every cell that has only one possible value is forced,
  and lines with no consistent placement are contradictions. Verified
  against brute-force enumeration on thousands of random small lines.
- **Constraint propagation** — line solving to a fixed point, driven by a
  worklist seeded with only the lines a change touches.
- **Iterative probing** — every unknown cell is tried both ways on a copy;
  a value that contradicts is ruled out, forcing the cell the other way.
  Rounds repeat until probing stalls. This is what cracks the puzzles
  line solving alone cannot finish.
- **Depth-first search** — whatever probing leaves is finished by
  backtracking over whole-line placements (or single cells when a line
  has too many placements), with the most constrained line first.
- **Deterministic** — all budgets count work (line solves), never the
  clock; no randomness, so two runs write identical bytes.

Practice set (kit): **6 of 10 solved, score 600,000** — the house
baseline (line-guess 1.0.0) scores 200,000 on the same set. Total run
~17 s locally, inside the 60 s wall budget.

Built with Muse for the make.fun bounty
[nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202).

https://make.fun/?ref=wa8qfxzr
