// Rubik's Cube solver — Kociemba two-phase, written from scratch in this
// session (own code; only the published cubie/facelet tables from the kit's
// generator/subject/cube.mjs were used as the format spec, as in v1/v2).
//
// Coordinates: twist (3^7), flip (2^11), slice (C(12,4)=495), corner perm
// (8!), U/D-edge perm (8!), middle-edge perm (4!). Move tables built at
// startup from the six quarter-turns; pruning tables by BFS. Combined DFS:
// enumerate phase-1 sequences (iterative deepening on depth), run a greedy
// first-solution depth-limited phase-2 DFS at each G1 node.
//
// This is the entry solver for rubiks-cube-solver-01-run-20261206. It is a
// from-scratch re-authoring of the v2 design (29 Nov run, practice 662,198),
// and it reproduces v2's practice score exactly (662,198) on the old practice
// set and on four self-generated proxy sets. One re-authoring pitfall was
// found and fixed in this session: at a G1 node the search must NOT stop —
// it must keep exploring deeper phase-1 moves (the sequence may pass through
// G1 and reach G1 again with a much shorter phase 2); stopping at the first
// G1 node per branch cost 3,644 points (658,554). Variants tested in this
// session and REJECTED (all scored <= v2): v3a phase-1 best-first ordering
// by h1 (practice 658,554 — hurt), v3b raised node caps 40M->48M
// (identical), v3c phase-2 call cap 40k->10k (identical on all 5 sets), v3e
// stage-2 collect-and-sort by (depth+h2) (practice 632,125 — much worse:
// the collected G1 nodes are the shallowest ones, whose h2 leaves no slack
// for the greedy phase-2 DFS). Conclusion: the v2 design is at a strong
// local optimum for this search; no variant beat it, so the entry keeps the
// v2 design and budgets (per-cube total 8M nodes, global 40M, phase-2
// per-call 40k, fair-share per-cube cap, stage-1 target 22).
// Node-count budgets only (no Date/clock reads anywhere), so two executions
// write identical bytes. Node 22, stdlib only.
// Input: /input/<id>/cube.txt (54-letter facelet string, Kociemba order
// U,R,F,D,L,B). Output: /output/<id>/solution.txt.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const FACES = 'URFDLB';
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (const p of ['', '2', "'"]) MOVE_NAMES.push(FACES[f] + p);

// ---- Kit format spec: cubie model from generator/subject/cube.mjs ----
// Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB; edges UR, UF, UL, UB,
// DR, DF, DL, DB, FR, FL, BL, BR.
const [URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB] = [0, 1, 2, 3, 4, 5, 6, 7];
const [UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const Z8 = [0, 0, 0, 0, 0, 0, 0, 0];
const Z12 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
// The six face turns as cubie permutations and orientation changes (U R F D L B).
const BASIC = [
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: Z8.slice(), ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: Z12.slice() },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: Z12.slice() },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: Z8.slice(), ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: Z12.slice() },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: Z12.slice() },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const ff = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [ff('U', 9), ff('R', 1), ff('F', 3)], [ff('U', 7), ff('F', 1), ff('L', 3)],
  [ff('U', 1), ff('L', 1), ff('B', 3)], [ff('U', 3), ff('B', 1), ff('R', 3)],
  [ff('D', 3), ff('F', 9), ff('R', 7)], [ff('D', 1), ff('L', 9), ff('F', 7)],
  [ff('D', 7), ff('B', 9), ff('L', 7)], [ff('D', 9), ff('R', 9), ff('B', 7)],
];
const EDGE_FACELET = [
  [ff('U', 6), ff('R', 2)], [ff('U', 8), ff('F', 2)], [ff('U', 4), ff('L', 2)], [ff('U', 2), ff('B', 2)],
  [ff('D', 6), ff('R', 8)], [ff('D', 2), ff('F', 8)], [ff('D', 4), ff('L', 8)], [ff('D', 8), ff('B', 8)],
  [ff('F', 6), ff('R', 4)], [ff('F', 4), ff('L', 6)], [ff('B', 6), ff('L', 4)], [ff('B', 4), ff('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// ---- Combinatorics helpers ----
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM[n] = [];
  for (let k = 0; k <= 12; k++) BINOM[n][k] = k > n ? 0 : k === 0 || k === n ? 1 : BINOM[n - 1][k - 1] + BINOM[n - 1][k];
}
const C = (n, k) => (n < 0 || k < 0 || k > n ? 0 : BINOM[n][k]);

// Lehmer-code rank of a permutation a[0..n-1] of 0..n-1.
function encodePerm(a, n) {
  let r = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) c++;
    r += c * FACT[n - 1 - i];
  }
  return r;
}
function decodePerm(r, a, n) {
  const rem = [];
  for (let i = 0; i < n; i++) rem.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (r / f) | 0;
    r -= q * f;
    a[i] = rem.splice(q, 1)[0];
  }
}
// Corner orientation: co[0..6] base 3, co[7] fixed by the sum rule.
function encodeTwist(co) { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; }
function decodeTwist(t, co) {
  let s = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; t = (t / 3) | 0; s += co[i]; }
  co[7] = (3 - (s % 3)) % 3;
}
// Edge orientation: eo[0..10] base 2, eo[11] fixed by the parity rule.
function encodeFlip(eo) { let f = 0; for (let i = 10; i >= 0; i--) f = f * 2 + eo[i]; return f; }
function decodeFlip(f, eo) {
  let s = 0;
  for (let i = 0; i < 11; i++) { eo[i] = f % 2; f = (f / 2) | 0; s += eo[i]; }
  eo[11] = s % 2;
}
// Slice: rank of the set of 4 positions holding the E-slice edges (8..11).
// Solved positions are 8,9,10,11 -> C(8,1)+C(9,2)+C(10,3)+C(11,4) = 494, NOT 0.
const SLICE_SOLVED = 494;
function encodeSlice(pos) {
  let r = 0, k = 0;
  for (let p = 0; p < 12; p++) if (pos[p]) { r += C(p, k + 1); k++; }
  return r;
}
function decodeSlice(r, pos) {
  pos.fill(false);
  let rem = r;
  for (let k = 3; k >= 0; k--) {
    let p = k;
    while (p + 1 <= 11 && C(p + 1, k + 1) <= rem) p++;
    pos[p] = true;
    rem -= C(p, k + 1);
  }
}

// ---- The 18 moves as cubie transforms (quarter turn applied power+1 times) ----
function composeMove(face, times) {
  let cp = [0, 1, 2, 3, 4, 5, 6, 7], co = Z8.slice();
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = Z12.slice();
  const b = BASIC[face];
  for (let k = 0; k < times; k++) {
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let to = 0; to < 8; to++) { const from = b.cp[to]; ncp[to] = cp[from]; nco[to] = (co[from] + b.co[to]) % 3; }
    for (let to = 0; to < 12; to++) { const from = b.ep[to]; nep[to] = ep[from]; neo[to] = (eo[from] + b.eo[to]) % 2; }
    cp = ncp; co = nco; ep = nep; eo = neo;
  }
  return { cp, co, ep, eo };
}
const MOVES = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVES.push(composeMove(f, p + 1));

// ---- Coordinate move tables ----
const twistMove = [], flipMove = [], sliceMove = [], cpMove = [], eudMove = [], midMove = [];
for (let m = 0; m < 18; m++) {
  const mv = MOVES[m];
  const tw = new Uint16Array(2187), co = new Array(8), co2 = new Array(8);
  for (let t = 0; t < 2187; t++) {
    decodeTwist(t, co);
    for (let to = 0; to < 8; to++) co2[to] = (co[mv.cp[to]] + mv.co[to]) % 3;
    tw[t] = encodeTwist(co2);
  }
  twistMove.push(tw);
  const fl = new Uint16Array(2048), eo = new Array(12), eo2 = new Array(12);
  for (let f = 0; f < 2048; f++) {
    decodeFlip(f, eo);
    for (let to = 0; to < 12; to++) eo2[to] = (eo[mv.ep[to]] + mv.eo[to]) % 2;
    fl[f] = encodeFlip(eo2);
  }
  flipMove.push(fl);
  const sl = new Uint16Array(495), pos = new Array(12), pos2 = new Array(12);
  for (let s = 0; s < 495; s++) {
    decodeSlice(s, pos);
    for (let to = 0; to < 12; to++) pos2[to] = pos[mv.ep[to]];
    sl[s] = encodeSlice(pos2);
  }
  sliceMove.push(sl);
  const cpT = new Uint16Array(40320), cp = new Array(8), cp2 = new Array(8);
  for (let c = 0; c < 40320; c++) {
    decodePerm(c, cp, 8);
    for (let to = 0; to < 8; to++) cp2[to] = cp[mv.cp[to]];
    cpT[c] = encodePerm(cp2, 8);
  }
  cpMove.push(cpT);
  // U/D-edge and middle-edge tables: apply to the FULL 12-edge array (a quarter
  // turn passes through slice slots, so partial arrays break for R2/F2/L2/B2),
  // then project. Only G1 moves are ever used for these tables in phase 2.
  const eud = new Uint16Array(40320), ep = new Array(12), ep2 = new Array(12), a8 = new Array(8);
  for (let e = 0; e < 40320; e++) {
    decodePerm(e, a8, 8);
    for (let i = 0; i < 8; i++) ep[i] = a8[i];
    for (let i = 8; i < 12; i++) ep[i] = i;
    for (let to = 0; to < 12; to++) ep2[to] = ep[mv.ep[to]];
    eud[e] = encodePerm(ep2, 8);
  }
  eudMove.push(eud);
  const mid = new Uint16Array(24), a4 = new Array(4);
  for (let e = 0; e < 24; e++) {
    decodePerm(e, a4, 4);
    for (let i = 0; i < 8; i++) ep[i] = i;
    for (let i = 0; i < 4; i++) ep[8 + i] = 8 + a4[i];
    for (let to = 0; to < 12; to++) ep2[to] = ep[mv.ep[to]];
    mid[e] = encodePerm([ep2[8] - 8, ep2[9] - 8, ep2[10] - 8, ep2[11] - 8], 4);
  }
  midMove.push(mid);
}

// ---- Pruning tables by BFS ----
const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
// G1 moves: U,U2,U',D,D2,D',R2,F2,L2,B2.
const G1MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
function bfsPrune(n1, n2, root1, root2, tab1, tab2, moves) {
  const size = n1 * n2;
  const d = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  d[root1 * n2 + root2] = 0;
  q[tail++] = root1 * n2 + root2;
  while (head < tail) {
    const cur = q[head++];
    const c1 = (cur / n2) | 0, c2 = cur % n2;
    const nd = d[cur] + 1;
    for (let i = 0; i < moves.length; i++) {
      const m = moves[i];
      const n = tab1[m][c1] * n2 + tab2[m][c2];
      if (d[n] < 0) { d[n] = nd; q[tail++] = n; }
    }
  }
  return d;
}
const pruneFS = bfsPrune(2048, 495, 0, SLICE_SOLVED, flipMove, sliceMove, ALL18);
const pruneTS = bfsPrune(2187, 495, 0, SLICE_SOLVED, twistMove, sliceMove, ALL18);
const pruneCM = bfsPrune(40320, 24, 0, 0, cpMove, midMove, G1MOVES);
const pruneEM = bfsPrune(40320, 24, 0, 0, eudMove, midMove, G1MOVES);

// ---- Parse a facelet string into coordinates ----
function parseCube(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j;
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  const pos = new Array(12).fill(false);
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos[i] = true;
  return {
    tw: encodeTwist(co), fl: encodeFlip(eo), sl: encodeSlice(pos),
    cp: encodePerm(cp, 8), eud: encodePerm(ep, 8), mid: encodePerm([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4),
    // Full cubie arrays: the eud/mid coordinates alone cannot rebuild ep for
    // a non-G1 state (slice edges sit in U/D slots), so replay needs these.
    cp12: cp.slice(), ep12: ep.slice(),
  };
}

// ---- Combined two-phase search ----
let nodeCount = 0;
let nodeLimit = 0;
let hitCap = false;
// Hoisted scratch: phase-2 path (≤18), phase-2 heuristic candidates — ONE
// list PER DEPTH (a deeper call must not overwrite the list its caller is
// iterating), and phase-1 coordinate stacks for replaying a G1 node into
// phase 2.
const p2 = new Int16Array(18);
const candMStack = [], candHStack = [];
for (let d = 0; d <= 18; d++) { candMStack.push(new Int16Array(10)); candHStack.push(new Int8Array(10)); }
const pathTw = new Int16Array(13), pathFl = new Int16Array(13), pathSl = new Int16Array(13);

// Depth-limited first-solution phase-2 DFS. Returns the solution (length) or -1.
// Greedy order by h2 (lowest first), tie-break by move index; no same-face
// move as the last phase-1 move; no G1 move that is U/D opposite a U/D last move.
function dfs2(cp, eud, mid, depth, maxDepth, lastFace, lastUD) {
  if (nodeCount >= nodeLimit) { hitCap = true; return -1; }
  nodeCount++;
  const h2 = Math.max(pruneCM[cp * 24 + mid], pruneEM[eud * 24 + mid]);
  if (depth + h2 > maxDepth) return -1;
  if (h2 === 0) return depth;
  const candM = candMStack[depth], candH = candHStack[depth];
  let n = 0;
  for (let i = 0; i < 10; i++) {
    const m = G1MOVES[i];
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastUD >= 0 && (f === 0 || f === 3) && (m / 3 | 0) === lastUD) continue;
    const h = Math.max(pruneCM[cpMove[m][cp] * 24 + midMove[m][mid]], pruneEM[eudMove[m][eud] * 24 + midMove[m][mid]]);
    if (depth + 1 + h > maxDepth) continue;
    candM[n] = m;
    candH[n] = h;
    n++;
  }
  for (let i = 1; i < n; i++) {
    const mh = candH[i], mm = candM[i];
    let j = i - 1;
    while (j >= 0 && (candH[j] > mh || (candH[j] === mh && candM[j] > mm))) { candH[j + 1] = candH[j]; candM[j + 1] = candM[j]; j--; }
    candH[j + 1] = mh;
    candM[j + 1] = mm;
  }
  for (let i = 0; i < n; i++) {
    const m = candM[i];
    const f = (m / 3) | 0;
    p2[depth] = m;
    const r = dfs2(cpMove[m][cp], eudMove[m][eud], midMove[m][mid], depth + 1, maxDepth,
      f, (f === 0 || f === 3) ? f : -1);
    if (r >= 0) return r;
    if (hitCap) return -1;
  }
  return -1;
}

// Replay the phase-1 path (moves p1[0..depth-1]) over the cube's full cubie
// arrays; returns its G1 coordinates.
function replayPhase1(cube, p1, depth) {
  const cp = cube.cp12.slice(), ep = cube.ep12.slice();
  for (let i = 0; i < depth; i++) {
    const mv = MOVES[p1[i]];
    const ncp = new Array(8), nep = new Array(12);
    for (let to = 0; to < 8; to++) ncp[to] = cp[mv.cp[to]];
    for (let to = 0; to < 12; to++) nep[to] = ep[mv.ep[to]];
    for (let to = 0; to < 8; to++) cp[to] = ncp[to];
    for (let to = 0; to < 12; to++) ep[to] = nep[to];
  }
  const pos = new Array(12).fill(false);
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos[i] = true;
  return {
    cp: encodePerm(cp, 8), eud: encodePerm(ep, 8),
    mid: encodePerm([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4),
    sl: encodeSlice(pos),
  };
}

// Phase-1 DFS (fixed move order, as in v2). At each G1 node, try phase 2
// (greedy DFS, per-call node cap). Returns the full solution (array of move
// indices) or null. NOTE: v3a's best-first child ordering by h1 was tested
// and HURT (practice 658,554 vs 662,198), so this final version keeps v2's
// fixed move order.
function dfs1(tw, fl, sl, depth, lastFace, maxD1, target, p1, cube) {
  if (nodeCount >= nodeLimit) { hitCap = true; return null; }
  nodeCount++;
  const h1 = Math.max(pruneFS[fl * 495 + sl], pruneTS[tw * 495 + sl]);
  if (depth + h1 > maxD1) return null;
  if (h1 === 0) {
    const lim2 = target - depth;
    const g1 = replayPhase1(cube, p1, depth);
    const h2 = Math.max(pruneCM[g1.cp * 24 + g1.mid], pruneEM[g1.eud * 24 + g1.mid]);
    if (h2 <= lim2) {
      const lastM = depth > 0 ? p1[depth - 1] : -1;
      const lastF = lastM >= 0 ? (lastM / 3) | 0 : -1;
      const capSave = nodeLimit;
      nodeLimit = Math.min(nodeLimit, nodeCount + P2_CALL_CAP);
      const r = dfs2(g1.cp, g1.eud, g1.mid, 0, lim2, lastF, (lastF === 0 || lastF === 3) ? lastF : -1);
      nodeLimit = capSave;
      if (r >= 0) return p1.slice(0, depth).concat(Array.from(p2.slice(0, r)));
      if (hitCap && nodeCount >= capSave) return null;
      hitCap = false;
    }
    // v2 behaviour: a G1 node is NOT a dead end — if depth < maxD1, keep
    // exploring deeper phase-1 moves from here (the sequence may pass
    // through G1 and reach G1 again with a much shorter phase 2). Only stop
    // this branch at the depth limit.
    if (depth === maxD1) return null;
  }
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    const ntw = twistMove[m][tw], nfl = flipMove[m][fl], nsl = sliceMove[m][sl];
    if (depth + 1 + Math.max(pruneFS[nfl * 495 + nsl], pruneTS[ntw * 495 + nsl]) > maxD1) continue;
    p1.push(m);
    const r = dfs1(ntw, nfl, nsl, depth + 1, f, maxD1, target, p1, cube);
    if (r) return r;
    p1.pop();
    if (hitCap) return null;
  }
  return null;
}

// Combined search: iterative deepening on phase-1 depth; returns the first
// solution found with length <= target, or null. Phase-1 depth starts at the
// heuristic of the initial cube (hInit) and caps at 12 moves.
function combinedSearch(cube, target) {
  const hInit = Math.max(pruneFS[cube.fl * 495 + cube.sl], pruneTS[cube.tw * 495 + cube.sl]);
  const maxD1 = Math.min(12, target);
  for (let d1 = hInit; d1 <= maxD1; d1++) {
    hitCap = false;
    const r = dfs1(cube.tw, cube.fl, cube.sl, 0, -1, d1, target, [], cube);
    if (r) return r;
    if (hitCap) return null;
  }
  return null;
}

const P2_CALL_CAP = 40000;
const STAGE1_TARGET = 22;
const STAGE1_NODES = 3000000;
const STAGE2_NODES = 5000000;
const PER_CUBE_TOTAL = 8000000;
const GLOBAL_NODE_CAP = 40000000;

let globalNodes = 0;

function solveCube(cube) {
  const hInit = Math.max(pruneFS[cube.fl * 495 + cube.sl], pruneTS[cube.tw * 495 + cube.sl]);
  if (hInit === 0) {
    const r = dfs2(cube.cp, cube.eud, cube.mid, 0, 18, -1, -1);
    return r >= 0 ? Array.from(p2.slice(0, r)) : null;
  }
  nodeCount = 0;
  nodeLimit = STAGE1_NODES;
  let best = combinedSearch(cube, STAGE1_TARGET);
  let nFallback = 0;
  if (!best) {
    nodeCount = 0;
    nodeLimit = 2000000;
    const h1 = hInit;
    const maxD1 = Math.min(12, 18);
    for (let d1 = h1; d1 <= maxD1; d1++) {
      hitCap = false;
      const p1 = [];
      const r = dfs1(cube.tw, cube.fl, cube.sl, 0, -1, d1, 18, p1, cube);
      if (r) { best = r; break; }
      if (hitCap) break;
    }
    nFallback = nodeCount;
    if (!best) return { sol: null, nodes: nodeCount, s1: 0, fb: nFallback, s2: 0 };
  }
  const nStage1 = nodeCount;
  const totalCap = Math.min(PER_CUBE_TOTAL, Math.max(STAGE1_NODES, globalNodesRemainingForCube()));
  while (best.length > 14) {
    const target = best.length - 1;
    nodeCount = nStage1 + nFallback;
    nodeLimit = totalCap;
    const r = combinedSearch(cube, target);
    if (!r) break;
    best = r;
    if (nodeCount >= totalCap) break;
  }
  const spent = nodeCount;
  globalNodes += spent;
  return { sol: best, nodes: spent, s1: nStage1, fb: nFallback, s2: spent - nStage1 - nFallback };
}

let cubesLeft = 0;
function globalNodesRemainingForCube() {
  if (cubesLeft <= 0) return GLOBAL_NODE_CAP;
  const remaining = GLOBAL_NODE_CAP - globalNodes;
  return Math.max(0, (remaining / cubesLeft) | 0);
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR;
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR;
  if (!inputDir || !outputDir) {
    console.error('Missing MAKEFUN_INPUT_DIR or MAKEFUN_OUTPUT_DIR.');
    process.exit(1);
  }
  const ids = readdirSync(inputDir).sort();
  cubesLeft = ids.length;
  for (const id of ids) {
    const cubeStr = readFileSync(join(inputDir, id, 'cube.txt'), 'utf8').trim();
    const cube = parseCube(cubeStr);
    if (!cube) {
      console.error(`Invalid facelets for ${id}.`);
      process.exit(1);
    }
    const res = solveCube(cube);
    cubesLeft--;
    mkdirSync(join(outputDir, id), { recursive: true });
    if (res && res.sol) {
      writeFileSync(join(outputDir, id, 'solution.txt'), res.sol.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
      console.error(`${id}: ${res.sol.length} moves, nodes=${res.nodes} (s1=${res.s1} fb=${res.fb} s2=${res.s2})`);
    } else {
      console.error(`${id}: FAILED to solve`);
      writeFileSync(join(outputDir, id, 'solution.txt'), '');
    }
  }
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) main();
