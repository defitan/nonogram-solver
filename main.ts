import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
function readPuzzle(text) {
const lines = text.trim().split('\n');
const [width, height] = lines[0].split(' ').map(Number);
const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
const rows = lines.slice(1, 1 + height).map(clue);
const cols = lines.slice(1 + height, 1 + height + width).map(clue);
return { width, height, rows, cols };
}
function gridText(puzzle, grid) {
const out = [];
for (let y = 0; y < puzzle.height; y++) {
let row = '';
for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
out.push(row);
}
return out.join('\n') + '\n';
}
function solveLine(line, clue, out, sc) {
const L = line.length;
const k = clue.length;
const { emptyBefore, filledBefore, fwd, bwd, canEmpty, fillMark } = sc;
for (let i = 0; i < L; i++) {
emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
}
const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
const W1 = L + 1;
fwd.fill(0, 0, (k + 1) * W1);
bwd.fill(0, 0, (k + 1) * (L + 2));
for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
for (let j = 1; j <= k; j++) {
const len = clue[j - 1];
const base = j * W1;
const prev = (j - 1) * W1;
for (let i = 1; i <= L; i++) {
let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
const s = i - len;
if (!ok && s >= 0 && noEmpty(s, i)) {
if (j === 1) ok = fwd[s] === 1;
else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
}
fwd[base + i] = ok ? 1 : 0;
}
}
if (fwd[k * W1 + L] !== 1) return false;
const W2 = L + 2;
for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
for (let j = k - 1; j >= 0; j--) {
const len = clue[j];
const base = j * W2;
const next = (j + 1) * W2;
for (let i = L - 1; i >= 0; i--) {
let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
const e = i + len;
if (!ok && e <= L && noEmpty(i, e)) {
if (j === k - 1) ok = bwd[k * W2 + e] === 1;
else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
}
bwd[base + i] = ok ? 1 : 0;
}
}
canEmpty.fill(0, 0, L);
fillMark.fill(0, 0, L + 1);
for (let c = 0; c < L; c++) {
if (line[c] === FILLED) continue;
for (let j = 0; j <= k; j++) {
if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
canEmpty[c] = 1;
break;
}
}
}
for (let j = 0; j < k; j++) {
const len = clue[j];
for (let s = 0; s + len <= L; s++) {
if (!noEmpty(s, s + len)) continue;
const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
if (!left) continue;
const e = s + len;
const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
if (!right) continue;
fillMark[s]++;
fillMark[e]--;
}
}
let run = 0;
for (let c = 0; c < L; c++) {
run += fillMark[c];
const f = run > 0;
const e = canEmpty[c] === 1;
if (!f && !e) return false;
out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
}
return true;
}
function lineClueOf(cells) {
const out = [];
let run = 0;
for (const c of cells) {
if (c === FILLED) run++;
else if (run > 0) {
out.push(run);
run = 0;
}
}
if (run > 0) out.push(run);
return out;
}
function verify(puzzle, grid) {
const { width: W, height: H, rows, cols } = puzzle;
const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
for (let y = 0; y < H; y++) if (!same(lineClueOf(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
const col = new Int8Array(H);
for (let x = 0; x < W; x++) {
for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
if (!same(lineClueOf(col), cols[x])) return false;
}
return true;
}
class Solver {
constructor(puzzle) {
this.p = puzzle;
const { width: W, height: H, rows, cols } = puzzle;
let maxK = 0;
for (const c of rows) maxK = Math.max(maxK, c.length);
for (const c of cols) maxK = Math.max(maxK, c.length);
const maxL = Math.max(W, H);
this.sc = {
emptyBefore: new Int32Array(maxL + 1),
filledBefore: new Int32Array(maxL + 1),
fwd: new Uint8Array((maxK + 1) * (maxL + 1)),
bwd: new Uint8Array((maxK + 1) * (maxL + 2)),
canEmpty: new Uint8Array(maxL),
fillMark: new Int32Array(maxL + 1),
};
this.rowBuf = new Int8Array(W);
this.rowOut = new Int8Array(W);
this.colBuf = new Int8Array(H);
this.colOut = new Int8Array(H);
this.work = 0; // line solves spent: the deterministic budget unit
this.best = null; // most-settled grid seen (for the unsolved fallback answer)
this.bestUnknown = Infinity;
}
noteBest(grid) {
let u = 0;
for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) u++;
if (u < this.bestUnknown) {
this.bestUnknown = u;
this.best = grid.slice();
}
}
lineSolve(grid, dirtyRows, dirtyCols, budget) {
const { width: W, height: H, rows, cols } = this.p;
const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
const { rowBuf, rowOut, colBuf, colOut } = this;
for (let more = true; more; ) {
more = false;
for (let y = 0; y < H; y++) {
if (!rowDirty[y]) continue;
rowDirty[y] = 0;
let unknown = 0;
for (let x = 0; x < W; x++) {
rowBuf[x] = grid[y * W + x];
if (rowBuf[x] === UNKNOWN) unknown++;
}
if (unknown === 0) continue;
if (++this.work > budget) return 'stuck';
if (!solveLine(rowBuf, rows[y], rowOut, this.sc)) return 'contradiction';
for (let x = 0; x < W; x++) {
if (rowOut[x] !== rowBuf[x]) {
grid[y * W + x] = rowOut[x];
colDirty[x] = 1;
more = true;
}
}
}
for (let x = 0; x < W; x++) {
if (!colDirty[x]) continue;
colDirty[x] = 0;
let unknown = 0;
for (let y = 0; y < H; y++) {
colBuf[y] = grid[y * W + x];
if (colBuf[y] === UNKNOWN) unknown++;
}
if (unknown === 0) continue;
if (++this.work > budget) return 'stuck';
if (!solveLine(colBuf, cols[x], colOut, this.sc)) return 'contradiction';
for (let y = 0; y < H; y++) {
if (colOut[y] !== colBuf[y]) {
grid[y * W + x] = colOut[y];
rowDirty[y] = 1;
more = true;
}
}
}
}
for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
return verify(this.p, grid) ? 'solved' : 'contradiction';
}
trial(grid, cell, value, budget) {
const { width: W, height: H } = this.p;
const g = grid.slice();
g[cell] = value;
const dr = new Uint8Array(H);
const dc = new Uint8Array(W);
dr[(cell / W) | 0] = 1;
dc[cell % W] = 1;
const status = this.lineSolve(g, dr, dc, budget);
return { grid: g, status };
}
probe(grid, budget) {
let status = this.lineSolve(grid, null, null, budget);
if (status !== 'stuck' || this.work > budget) return status;
for (let moved = true; moved; ) {
moved = false;
for (let cell = 0; cell < grid.length; cell++) {
if (grid[cell] !== UNKNOWN) continue;
const a = this.trial(grid, cell, FILLED, budget);
if (a.status === 'solved') {
grid.set(a.grid);
return 'solved';
}
if (this.work > budget) return 'stuck';
const b = this.trial(grid, cell, EMPTY, budget);
if (this.work > budget) return 'stuck';
if (b.status === 'solved' && a.status === 'contradiction') {
grid.set(b.grid);
return 'solved';
}
if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
let changed = false;
if (a.status === 'contradiction') {
grid.set(b.grid);
changed = true;
} else if (b.status === 'contradiction') {
grid.set(a.grid);
changed = true;
} else {
for (let i = 0; i < grid.length; i++) {
if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
grid[i] = a.grid[i];
changed = true;
}
}
if (changed) {
status = this.lineSolve(grid, null, null, budget);
if (status !== 'stuck') return status;
}
}
if (changed) moved = true;
}
}
return 'stuck';
}
branchCell(grid) {
const { width: W, height: H } = this.p;
let best = -1;
let bestCount = Infinity;
for (let y = 0; y < H; y++) {
let n = 0;
let first = -1;
for (let x = 0; x < W; x++) {
if (grid[y * W + x] === UNKNOWN) {
n++;
if (first < 0) first = y * W + x;
}
}
if (n > 0 && n < bestCount) {
bestCount = n;
best = first;
}
}
for (let x = 0; x < W; x++) {
let n = 0;
let first = -1;
for (let y = 0; y < H; y++) {
if (grid[y * W + x] === UNKNOWN) {
n++;
if (first < 0) first = y * W + x;
}
}
if (n > 0 && n < bestCount) {
bestCount = n;
best = first;
}
}
return best;
}
search(grid, budget) {
const visit = (g, depth) => {
if (this.work > budget) return null;
const status = this.probe(g, budget);
this.noteBest(g);
if (this.work > budget || status === 'contradiction') return null;
if (status === 'solved') return g;
if (depth >= 3000) return null;
const cell = this.branchCell(g);
if (cell < 0) return null;
for (const v of [FILLED, EMPTY]) {
const g2 = g.slice();
g2[cell] = v;
const r = visit(g2, depth + 1);
if (r) return r;
if (this.work > budget) return null;
}
return null;
};
return visit(grid.slice(), 0);
}
solve(budget) {
const grid = new Int8Array(this.p.width * this.p.height);
const sol = this.search(grid, budget);
if (sol) return sol;
return this.best ?? grid;
}
}
function tierCap(cells) {
if (cells <= 1000) return 80000;
if (cells <= 2600) return 300000;
return 100000;
}
const GLOBAL_CAP = 750000;
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const instances = [];
for (const id of readdirSync(I).sort()) {
try {
const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
instances.push({ id, puzzle, cells: puzzle.width * puzzle.height });
} catch {
}
}
instances.sort((a, b) => a.cells - b.cells || (a.id < b.id ? -1 : 1));
let globalWork = 0;
for (const { id, puzzle, cells } of instances) {
let grid = null;
try {
const budget = Math.min(tierCap(cells), Math.max(0, GLOBAL_CAP - globalWork));
const solver = new Solver(puzzle);
grid = solver.solve(budget);
globalWork += solver.work;
} catch {
grid = null;
}
if (!grid) grid = new Int8Array(puzzle.width * puzzle.height);
mkdirSync(join(O, id), { recursive: true });
writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
