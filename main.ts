// Nonogram solver: exact line DP (forward/backward tables) + constraint
// propagation + iterative probing (try each unknown cell both ways; a value
// that contradicts is ruled out) + depth-first search over whole-line
// placements for whatever probing leaves. Deterministic: all budgets
// count work (line solves), never the clock; no randomness, no
// environment reads, same bytes on every run.
import { chmodSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Work budgets (counted in line solves, deterministic across runs).
// Kept tight: the grader holds the whole set to 60 s, and a puzzle that
// probing cannot crack must not burn the set's budget. The 40-50 tier
// needs ~680k nodes to crack by probing (measured on practice i006), so
// the per-puzzle cap lets one such puzzle through while the total cap
// bounds the whole run to ~20 s locally.
const NODES_PER_PUZZLE = 700000;
const NODES_TOTAL = 900000;
// A probe round that forces fewer cells than this is stalling: probing
// has run out of leverage on this puzzle, so stop and save the budget.
const PROBE_STALL_BELOW = 10;
// Do not spend DFS nodes on a puzzle probing left this unsolved: the
// search tree is hopeless at that size, and the partial grid is a valid
// (if scoreless) answer.
const DFS_MAX_UNKNOWN = 400;

// Scratch buffers reused by every lineSolve call (single-threaded, the
// calls are sequential, so sharing is safe). Lines are at most 70 cells
// with at most 70 blocks; stride 73 covers every (i, j).
const STRIDE = 73;
const _q = new Uint8Array(STRIDE * STRIDE);
const _A = new Uint8Array(STRIDE * STRIDE);
const _B = new Uint8Array(STRIDE * STRIDE);
const _bad = new Int16Array(STRIDE + 1);
const _vs = new Int16Array(STRIDE + 1);
const _canE = new Uint8Array(STRIDE);
const _canF = new Uint8Array(STRIDE);

interface Puzzle {
  W: number;
  H: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s: string | undefined): number[] => {
    const t = (s ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  for (let r = 0; r < H; r++) rows.push(clue(lines[1 + r]));
  const cols: number[][] = [];
  for (let c = 0; c < W; c++) cols.push(clue(lines[1 + H + c]));
  return { W: W, H: H, rows: rows, cols: cols };
}

// Solve one line in place: known[i] is -1 unknown, 0 empty, 1 filled.
// Returns placements count (capped at 65), 0 means contradiction.
// Forces every cell that has only one possible value; changed lists the
// indices whose value was forced (only cells that were unknown before).
// Solve one line in place: known[i] is -1 unknown, 0 empty, 1 filled.
// Returns placements count (capped at 65), 0 means contradiction.
// Forces every cell that has only one possible value; changed lists the
// indices whose value was forced (only cells that were unknown before).
// Tables live in flat module scratch buffers with direct indexing (no
// per-call closures) because this runs hundreds of thousands of times.
function lineSolve(n: number, clue: number[], known: Int8Array): { count: number; changed: number[] } {
  const k = clue.length;
  const S = STRIDE;
  // Only the cells the DPs read must start zeroed: row n of q (blocks
  // left but no cells), row 0 of A/B, and the B[*][0] column (never
  // written by the loop but read by the next row's A). Everything else
  // the loops below write before they read. (Filling the whole tables
  // each call was the dominant cost.)
  for (let j = 0; j < k; j++) _q[n * S + j] = 0;
  _A.fill(0, 0, S);
  _B.fill(0, 0, S);
  // Prefix sums of "cannot fill", computed once and used by every DP
  // below instead of re-scanning block ranges cell by cell.
  _bad[0] = 0;
  for (let i = 0; i < n; i++) _bad[i + 1] = _bad[i] + (known[i] === 0 ? 1 : 0);
  const fillable = (a: number, b: number): boolean => _bad[b + 1] - _bad[a] === 0;
  // q[i][j]: blocks j..k-1 fit in cells [i..n) with cell i-1 empty (or i==0).
  _q[n * S + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * S;
    const next = base + S;
    _q[base + k] = known[i] !== 1 && _q[next + k] ? 1 : 0;
    const ki = known[i];
    for (let j = k - 1; j >= 0; j--) {
      let v = 0;
      if (ki !== 1 && _q[next + j]) v = 1;
      const len = clue[j];
      const e = i + len;
      if (e <= n && fillable(i, e - 1)) {
        if (e === n) { if (j + 1 === k) v = 1; }
        else if (known[e] !== 1 && _q[(e + 1) * S + j + 1]) v = 1;
      }
      _q[base + j] = v;
    }
  }
  // A[i][j]: ways (capped at 65) to place the first j blocks in cells
  // [0..i) with cell i-1 empty (or i==0). B[i][j]: ways to place them
  // with the j-th block ending exactly at i-1. Total placements is
  // A[n][k] + B[n][k]. (A alone cannot count placements that end on a
  // filled cell, and a naive prefix DP over-counts by letting a block
  // end where the next block's separator must be.)
  const CAP = 65;
  _A[0] = 1;
  for (let i = 1; i <= n; i++) {
    const base = i * S;
    const prev = base - S;
    const kim = known[i - 1];
    _B[base] = 0;
    for (let j = 0; j <= k; j++) {
      let av = 0;
      if (kim !== 1) {
        av = _A[prev + j] + _B[prev + j];
        if (av > CAP) av = CAP;
      }
      _A[base + j] = av;
      if (j >= 1) {
        const len = clue[j - 1];
        const s = i - len;
        let bv = 0;
        if (s >= 0 && fillable(s, i - 1)) {
          if (s === 0) bv = j - 1 === 0 ? 1 : 0;
          else bv = _A[s * S + j - 1];
        }
        _B[base + j] = bv > CAP ? CAP : bv;
      }
    }
  }
  let count = _A[n * S + k] + _B[n * S + k];
  if (count > CAP) count = CAP;
  const changed: number[] = [];
  if (count === 0) return { count: 0, changed: changed };
  // canEmpty[i]: some j with (A[i][j] + B[i][j] > 0) && q[i+1][j] — the
  // first j blocks fit in [0..i) in any ending state, cell i is empty.
  // canFilled[i]: some block j starting at s in [i-len+1, i] with a valid
  // placement around it (A[s][j] gives the clean separator before it).
  _canE.fill(0, 0, n);
  _canF.fill(0, 0, n);
  for (let i = 0; i < n; i++) {
    const base = i * S;
    const next = base + S;
    for (let j = 0; j <= k; j++) {
      if ((_A[base + j] + _B[base + j] > 0) && _q[next + j]) { _canE[i] = 1; break; }
    }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    // validStart[s] for this block, plus its prefix sums.
    _vs[0] = 0;
    for (let s = 0; s + len <= n; s++) {
      let ok = 0;
      if (_A[s * S + j] > 0 && _bad[s + len] - _bad[s] === 0) {
        const e = s + len;
        if (e === n) { if (j + 1 === k) ok = 1; }
        else if (known[e] !== 1 && _q[(e + 1) * S + j + 1]) ok = 1;
      }
      _vs[s + 1] = _vs[s] + ok;
    }
    for (let s = n - len + 1; s <= n; s++) _vs[s] = _vs[n - len + 1];
    for (let i = 0; i < n; i++) {
      if (_canF[i]) continue;
      const lo = i - len + 1 < 0 ? 0 : i - len + 1;
      const hi = i < n - len ? i : n - len;
      if (lo <= hi && _vs[hi + 1] - _vs[lo] > 0) _canF[i] = 1;
    }
  }
  for (let i = 0; i < n; i++) {
    if (!_canE[i] && !_canF[i]) return { count: 0, changed: changed };
    if (known[i] === -1) {
      if (!_canE[i]) { known[i] = 1; changed.push(i); }
      else if (!_canF[i]) { known[i] = 0; changed.push(i); }
    }
  }
  return { count: count, changed: changed };
}

// Enumerate every placement of one line consistent with known cells.
// Caller only uses this when the capped count is small (<= 64).
function enumPlacements(n: number, clue: number[], known: Int8Array): Int8Array[] {
  const k = clue.length;
  const out: Int8Array[] = [];
  const line = new Int8Array(n);
  const sufMin = new Array(k + 1).fill(0);
  for (let j = k - 1; j >= 0; j--) sufMin[j] = sufMin[j + 1] + clue[j] + 1;
  const rec = (j: number, pos: number): void => {
    if (out.length > 64) return;
    if (j === k) {
      for (let t = pos; t < n; t++) if (known[t] === 1) return;
      out.push(Int8Array.from(line));
      return;
    }
    const len = clue[j];
    const need = sufMin[j] - 1;
    for (let s = pos; s + need <= n; s++) {
      let ok = true;
      for (let t = pos; t < s; t++) if (known[t] === 1) { ok = false; break; }
      if (!ok) break;
      for (let t = s; t < s + len; t++) if (known[t] === 0) { ok = false; break; }
      if (!ok) continue;
      const after = s + len;
      if (j + 1 < k) {
        if (after >= n || known[after] === 1) continue;
        for (let t = s; t < after; t++) line[t] = 1;
        rec(j + 1, after + 1);
        for (let t = s; t < after; t++) line[t] = 0;
      } else {
        let ok2 = true;
        for (let t = after; t < n; t++) if (known[t] === 1) { ok2 = false; break; }
        if (!ok2) continue;
        for (let t = s; t < after; t++) line[t] = 1;
        out.push(Int8Array.from(line));
        for (let t = s; t < after; t++) line[t] = 0;
      }
      if (out.length > 64) return;
    }
  };
  rec(0, 0);
  return out;
}

interface Budget { nodes: number; max: number; }

interface Solver {
  W: number;
  H: number;
  rows: number[][];
  cols: number[][];
  grid: Int8Array;
  budget: Budget;
}

// Propagate until fixpoint, starting from the seeded lines only. The
// caller guarantees the grid is already at a fixpoint outside the seeds,
// so a worklist seeded with just the changed lines reaches the global
// fixpoint. Returns 0 ok, 1 contradiction, 2 budget out.
function propagate(s: Solver, seedRows: number[], seedCols: number[]): number {
  const { W, H, grid } = s;
  const rowQ: number[] = [];
  const colQ: number[] = [];
  const inR = new Uint8Array(H);
  const inC = new Uint8Array(W);
  for (const r of seedRows) if (!inR[r]) { rowQ.push(r); inR[r] = 1; }
  for (const c of seedCols) if (!inC[c]) { colQ.push(c); inC[c] = 1; }
  const tmp = new Int8Array(Math.max(W, H));
  while (rowQ.length > 0 || colQ.length > 0) {
    while (rowQ.length > 0) {
      const r = rowQ.pop() as number;
      inR[r] = 0;
      for (let c = 0; c < W; c++) tmp[c] = grid[r * W + c];
      const res = lineSolve(W, s.rows[r], tmp);
      s.budget.nodes++;
      if (s.budget.nodes > s.budget.max) return 2;
      if (res.count === 0) return 1;
      for (const c of res.changed) {
        grid[r * W + c] = tmp[c];
        if (!inC[c]) { colQ.push(c); inC[c] = 1; }
      }
    }
    while (colQ.length > 0) {
      const c = colQ.pop() as number;
      inC[c] = 0;
      for (let r = 0; r < H; r++) tmp[r] = grid[r * W + c];
      const res = lineSolve(H, s.cols[c], tmp);
      s.budget.nodes++;
      if (s.budget.nodes > s.budget.max) return 2;
      if (res.count === 0) return 1;
      for (const r of res.changed) {
        grid[r * W + c] = tmp[r];
        if (!inR[r]) { rowQ.push(r); inR[r] = 1; }
      }
    }
  }
  return 0;
}

// One probing pass: for every unknown cell, try both values on a copy
// with seeded propagation; a value that contradicts is ruled out, so the
// cell is forced to the other value. Returns forced count, or -1 when
// the budget ran out mid-pass (cells forced so far stay forced: sound).
function probeRound(s: Solver): number {
  const { W, H, grid } = s;
  let forced = 0;
  for (let idx = 0; idx < grid.length; idx++) {
    if (grid[idx] !== -1) continue;
    const r = Math.floor(idx / W);
    const c = idx % W;
    let contra1 = false;
    let contra0 = false;
    for (const v of [1, 0]) {
      const copy = Int8Array.from(grid);
      const s2: Solver = { W: W, H: H, rows: s.rows, cols: s.cols, grid: copy, budget: s.budget };
      copy[idx] = v;
      const st = propagate(s2, [r], [c]);
      if (st === 1) { if (v === 1) contra1 = true; else contra0 = true; }
      else if (st === 2) return -1;
    }
    if (contra1 && !contra0) { grid[idx] = 0; forced++; }
    else if (contra0 && !contra1) { grid[idx] = 1; forced++; }
  }
  return forced;
}

// Propagate + probe rounds until nothing more is forced (or solved, or
// contradiction, or budget out, or probing stalls). Returns 0
// stalled/solved, 1 contradiction, 2 budget out.
function probeFixpoint(s: Solver, allRows: number[], allCols: number[]): number {
  for (;;) {
    const st = propagate(s, allRows, allCols);
    if (st !== 0) return st;
    if (isSolved(s)) return 0;
    const f = probeRound(s);
    if (f < 0) return 2;
    if (f === 0 || f < PROBE_STALL_BELOW) return 0;
  }
}

function isSolved(s: Solver): boolean {
  for (let i = 0; i < s.grid.length; i++) if (s.grid[i] === -1) return false;
  return true;
}

// Count placements of a line (capped at 65) from its current known cells.
function countLine(n: number, clue: number[], known: Int8Array): number {
  return lineSolve(n, clue, known).count;
}

function dfs(s: Solver, seedRows: number[], seedCols: number[]): boolean {
  const st = propagate(s, seedRows, seedCols);
  if (st !== 0) return false;
  if (isSolved(s)) return true;
  const { W, H, grid } = s;
  const tmp = new Int8Array(Math.max(W, H));
  // Branch-line choice, cheap: take the few lines with the fewest unknown
  // cells, count placements for those only, and pick the smallest count.
  const rowUnk = new Int16Array(H);
  const colUnk = new Int16Array(W);
  for (let r = 0; r < H; r++) {
    let u = 0;
    for (let c = 0; c < W; c++) if (grid[r * W + c] === -1) u++;
    rowUnk[r] = u;
  }
  for (let c = 0; c < W; c++) {
    let u = 0;
    for (let r = 0; r < H; r++) if (grid[r * W + c] === -1) u++;
    colUnk[c] = u;
  }
  const candRows: number[] = [];
  const candCols: number[] = [];
  for (let r = 0; r < H; r++) if (rowUnk[r] > 0) candRows.push(r);
  for (let c = 0; c < W; c++) if (colUnk[c] > 0) candCols.push(c);
  candRows.sort((a, b) => rowUnk[a] - rowUnk[b]);
  candCols.sort((a, b) => colUnk[a] - colUnk[b]);
  // Counts are capped at 65, so the initial best must sit above the cap
  // (65 itself means "many", not exactly 65) or capped lines are never
  // picked at all.
  let bestCount = 66;
  let bestIsRow = true;
  let bestIdx = -1;
  for (let i = 0; i < Math.min(6, candRows.length); i++) {
    const r = candRows[i];
    for (let c = 0; c < W; c++) tmp[c] = grid[r * W + c];
    const cnt = countLine(W, s.rows[r], tmp);
    if (cnt === 0) return false;
    if (cnt > 1 && cnt < bestCount) { bestCount = cnt; bestIsRow = true; bestIdx = r; }
  }
  for (let i = 0; i < Math.min(6, candCols.length); i++) {
    const c = candCols[i];
    for (let r = 0; r < H; r++) tmp[r] = grid[r * W + c];
    const cnt = countLine(H, s.cols[c], tmp);
    if (cnt === 0) return false;
    if (cnt > 1 && cnt < bestCount) { bestCount = cnt; bestIsRow = false; bestIdx = c; }
  }
  if (bestIdx < 0) return true;
  const saved = Int8Array.from(grid);
  if (bestCount <= 64) {
    let placements: Int8Array[];
    if (bestIsRow) {
      for (let c = 0; c < W; c++) tmp[c] = grid[bestIdx * W + c];
      placements = enumPlacements(W, s.rows[bestIdx], tmp);
    } else {
      for (let r = 0; r < H; r++) tmp[r] = grid[r * W + bestIdx];
      placements = enumPlacements(H, s.cols[bestIdx], tmp);
    }
    if (placements.length === 0) { grid.set(saved); return false; }
    for (const pl of placements) {
      grid.set(saved);
      const changedCols: number[] = [];
      const changedRows: number[] = [];
      if (bestIsRow) {
        for (let c = 0; c < W; c++) {
          if (pl[c] !== saved[bestIdx * W + c]) changedCols.push(c);
          grid[bestIdx * W + c] = pl[c];
        }
        if (dfs(s, [bestIdx], changedCols)) return true;
      } else {
        for (let r = 0; r < H; r++) {
          if (pl[r] !== saved[r * W + bestIdx]) changedRows.push(r);
          grid[r * W + bestIdx] = pl[r];
        }
        if (dfs(s, changedRows, [bestIdx])) return true;
      }
    }
    grid.set(saved);
    return false;
  }
  // Too many placements: branch on one unknown cell of that line, picking
  // the cell whose crossing line is most constrained.
  let br = -1;
  let bc = -1;
  let bestCross = 1e9;
  if (bestIsRow) {
    for (let c = 0; c < W; c++) {
      if (grid[bestIdx * W + c] !== -1) continue;
      const cross = rowUnk[bestIdx] + colUnk[c];
      if (cross < bestCross) { bestCross = cross; br = bestIdx; bc = c; }
    }
  } else {
    for (let r = 0; r < H; r++) {
      if (grid[r * W + bestIdx] !== -1) continue;
      const cross = rowUnk[r] + colUnk[bestIdx];
      if (cross < bestCross) { bestCross = cross; br = r; bc = bestIdx; }
    }
  }
  for (const v of [1, 0]) {
    grid.set(saved);
    grid[br * W + bc] = v;
    if (dfs(s, [br], [bc])) return true;
  }
  grid.set(saved);
  return false;
}

function solvePuzzle(puz: Puzzle, budget: Budget): Int8Array {
  const s: Solver = {
    W: puz.W,
    H: puz.H,
    rows: puz.rows,
    cols: puz.cols,
    grid: new Int8Array(puz.W * puz.H).fill(-1),
    budget: budget,
  };
  const startNodes = budget.nodes;
  budget.max = Math.min(startNodes + NODES_PER_PUZZLE, NODES_TOTAL);
  const allRows: number[] = [];
  const allCols: number[] = [];
  for (let r = 0; r < puz.H; r++) allRows.push(r);
  for (let c = 0; c < puz.W; c++) allCols.push(c);
  const st = probeFixpoint(s, allRows, allCols);
  if (st === 0 && !isSolved(s)) {
    let unk = 0;
    for (let i = 0; i < s.grid.length; i++) if (s.grid[i] === -1) unk++;
    if (unk <= DFS_MAX_UNKNOWN) {
      const ok = dfs(s, allRows, allCols);
      void ok;
    }
  }
  return s.grid;
}

function main(): void {
  const budget: Budget = { nodes: 0, max: NODES_TOTAL };
  const ids = readdirSync(IN, { withFileTypes: true })
    .filter((e) => e.isDirectory())
    .map((e) => e.name)
    .sort();
  for (const id of ids) {
    const puz = parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
    const grid = solvePuzzle(puz, budget);
    const lines: string[] = [];
    for (let r = 0; r < puz.H; r++) {
      let row = '';
      for (let c = 0; c < puz.W; c++) row += grid[r * puz.W + c] === 1 ? '#' : '.';
      lines.push(row);
    }
    const outDir = join(OUT, id);
    mkdirSync(outDir, { recursive: true });
    const outFile = join(outDir, 'solution.txt');
    writeFileSync(outFile, lines.join('\n') + '\n');
    chmodSync(outFile, 0o644);
  }
}

main();
