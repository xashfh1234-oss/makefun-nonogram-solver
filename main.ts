import { mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";

const inDir = process.env.MAKEFUN_INPUT_DIR ?? "/input";
const outDir = process.env.MAKEFUN_OUTPUT_DIR ?? "/output";

interface PuzzleData {
  id: string;
  W: number;
  H: number;
  N: number;
  clues: number[][];
  lines: number[][];
  slack: number[];
  grid: Uint8Array;
  solved: boolean;
}

function dpLine(line: Uint8Array, clue: number[], len: number, k: number): Uint8Array {
  const stride = len + 1;
  const f = new Uint8Array((k + 1) * stride);
  const empPref = new Uint8Array(stride);
  f[0] = 1;
  for (let j = 1; j <= len; j++) {
    empPref[j] = empPref[j - 1] + (line[j - 1] === 2 ? 1 : 0);
    f[j] = f[j - 1] && line[j - 1] !== 1 ? 1 : 0;
  }
  for (let i = 1; i <= k; i++) {
    const b = clue[i - 1];
    const row = i * stride;
    const prevRow = (i - 1) * stride;
    for (let j = 1; j <= len; j++) {
      let ok = line[j - 1] !== 1 && f[row + j - 1] ? 1 : 0;
      if (!ok && j >= b) {
        const st = j - b;
        if (empPref[j] === empPref[st]) {
          ok = st === 0 ? f[prevRow] : line[st - 1] !== 1 ? f[prevRow + st - 1] : 0;
        }
      }
      f[row + j] = ok;
    }
  }
  return f;
}

function propagate(p: PuzzleData, grid: Uint8Array, queue: number[]): boolean {
  const { W, H, clues, lines } = p;
  const inQ = new Uint8Array(H + W);
  for (const q of queue) inQ[q] = 1;
  for (let qi = 0; qi < queue.length; qi++) {
    const li = queue[qi];
    inQ[li] = 0;
    const idx = lines[li];
    const len = idx.length;
    const clue = clues[li];
    const k = clue.length;
    const line = new Uint8Array(len);
    const revLine = new Uint8Array(len);
    for (let j = 0; j < len; j++) {
      const v = grid[idx[j]];
      line[j] = v;
      revLine[len - 1 - j] = v;
    }
    const stride = len + 1;
    const f = dpLine(line, clue, len, k);
    if (!f[k * stride + len]) return false;
    const revClue = clue.slice().reverse();
    const b = dpLine(revLine, revClue, len, k);

    const canEmpty = new Uint8Array(len);
    for (let j = 0; j < len; j++) {
      if (line[j] === 1) continue;
      for (let i = 0; i <= k; i++) {
        if (f[i * stride + j] && b[(k - i) * stride + len - j - 1]) {
          canEmpty[j] = 1;
          break;
        }
      }
    }
    const empPref = new Uint8Array(stride);
    for (let j = 0; j < len; j++) empPref[j + 1] = empPref[j] + (line[j] === 2 ? 1 : 0);
    const diff = new Int16Array(stride);
    for (let i = 0; i < k; i++) {
      const bl = clue[i];
      const prevRow = i * stride;
      const revRow = (k - i - 1) * stride;
      for (let st = 0, en = bl; en <= len; st++, en++) {
        if (
          empPref[st] === empPref[en] &&
          (st === 0 ? f[prevRow] : line[st - 1] !== 1 && f[prevRow + st - 1]) &&
          (en === len ? b[revRow] : line[en] !== 1 && b[revRow + len - en - 1])
        ) {
          diff[st]++;
          diff[en]--;
        }
      }
    }
    let acc = 0;
    for (let j = 0; j < len; j++) {
      acc += diff[j];
      if (!line[j]) {
        if (!acc && !canEmpty[j]) return false;
        if (!acc || !canEmpty[j]) {
          const cell = idx[j];
          grid[cell] = acc ? 1 : 2;
          const other = li < H ? H + (cell % W) : Math.floor(cell / W);
          if (!inQ[other]) {
            inQ[other] = 1;
            queue.push(other);
          }
        }
      }
    }
  }
  return true;
}

function solveFP1(p: PuzzleData, maxProps: number): Uint8Array | null {
  const { W, H, N, slack } = p;
  let props = 0;
  const prop = (g: Uint8Array, q: number[]) => {
    if (props++ >= maxProps) return false;
    return propagate(p, g, q);
  };
  const countUnknown = (g: Uint8Array) => {
    let c = 0;
    for (let i = 0; i < N; i++) if (!g[i]) c++;
    return c;
  };
  const rec = (grid: Uint8Array, queue: number[]): Uint8Array | null => {
    if (!prop(grid, queue)) return null;
    while (true) {
      if (props >= maxProps) return null;
      const rem = new Int16Array(H + W);
      const unk: number[] = [];
      for (let r = 0; r < H; r++) {
        for (let c = 0; c < W; c++) {
          const idx = r * W + c;
          if (!grid[idx]) {
            rem[r]++;
            rem[H + c]++;
            unk.push(idx);
          }
        }
      }
      if (!unk.length) return grid;

      const knownBase = N - unk.length;
      const adj = (idx: number) => {
        const r = Math.floor(idx / W);
        const c = idx % W;
        let s = r === 0 || r === H - 1 || c === 0 || c === W - 1 ? 1 : 0;
        if (r > 0 && grid[idx - W]) s++;
        if (r + 1 < H && grid[idx + W]) s++;
        if (c > 0 && grid[idx - 1]) s++;
        if (c + 1 < W && grid[idx + 1]) s++;
        return s;
      };
      unk.sort((a, b) => {
        const adjDiff = (adj(b) > 0 ? 1 : 0) - (adj(a) > 0 ? 1 : 0);
        if (adjDiff) return adjDiff;
        const ra = Math.floor(a / W), ca = a % W;
        const rb = Math.floor(b / W), cb = b % W;
        return (
          slack[ra] + slack[H + ca] - (slack[rb] + slack[H + cb]) ||
          rem[ra] + rem[H + ca] - (rem[rb] + rem[H + cb])
        );
      });

      let forced = false;
      let bestScore = -1;
      let bestPair: [Uint8Array, Uint8Array] | null = null;
      const limit = Math.min(unk.length, 64);
      for (let i = 0; i < limit; i++) {
        if (props >= maxProps) return null;
        const cell = unk[i];
        const r = Math.floor(cell / W);
        const c = cell % W;
        const g1 = grid.slice();
        g1[cell] = 1;
        const ok1 = prop(g1, [r, H + c]);
        const g2 = grid.slice();
        g2[cell] = 2;
        const ok2 = prop(g2, [r, H + c]);

        if (!ok1 && !ok2) return null;
        if (!ok1) {
          grid = g2;
          forced = true;
          break;
        }
        if (!ok2) {
          grid = g1;
          forced = true;
          break;
        }

        const nq: number[] = [];
        const inNQ = new Uint8Array(H + W);
        for (let k = 0; k < N; k++) {
          if (g1[k] && g1[k] === g2[k] && !grid[k]) {
            grid[k] = g1[k];
            const kr = Math.floor(k / W), kc = k % W;
            if (!inNQ[kr]) { inNQ[kr] = 1; nq.push(kr); }
            if (!inNQ[H + kc]) { inNQ[H + kc] = 1; nq.push(H + kc); }
          }
        }
        if (nq.length) {
          if (!prop(grid, nq)) return null;
          forced = true;
          break;
        }

        const gain1 = N - countUnknown(g1) - knownBase;
        const gain2 = N - countUnknown(g2) - knownBase;
        const score = Math.min(gain1, gain2) * 1e4 + gain1 + gain2;
        if (score > bestScore) {
          bestScore = score;
          bestPair = gain1 >= gain2 ? [g1, g2] : [g2, g1];
          if (Math.min(gain1, gain2) >= 20) break;
        }
      }
      if (forced) continue;
      if (!bestPair) return null;
      for (const branch of bestPair) {
        const res = rec(branch, []);
        if (res) return res;
      }
      return null;
    }
  };
  return rec(p.grid.slice(), []);
}

class CDCL {
  numVars: number;
  clauses: (Int32Array | null)[] = [];
  lbd: number[] = [];
  watches: number[][];
  binWatches: number[][];
  assign: Int8Array;
  level: Int32Array;
  reason: Int32Array;
  binReason: Int32Array;
  trail: number[] = [];
  trailLim: number[] = [];
  qhead = 0;
  activity: Float64Array;
  varInc = 1.0;
  seen: Uint8Array;
  seenLvl: Uint32Array;
  lvlStamp = 0;
  phase: Int8Array;
  unsat = false;
  heap: Int32Array;
  heapPos: Int32Array;
  heapLen = 0;
  origClauses = -1;
  reduceLimit = 2000;
  conflBin0 = -1;
  conflBin1 = -1;

  constructor(numVars: number) {
    this.numVars = numVars;
    this.watches = Array.from({ length: (numVars + 1) * 2 }, () => []);
    this.binWatches = Array.from({ length: (numVars + 1) * 2 }, () => []);
    this.assign = new Int8Array(numVars + 1).fill(-1);
    this.level = new Int32Array(numVars + 1);
    this.reason = new Int32Array(numVars + 1).fill(-1);
    this.binReason = new Int32Array(numVars + 1).fill(-1);
    this.activity = new Float64Array(numVars + 1);
    this.seen = new Uint8Array(numVars + 1);
    this.seenLvl = new Uint32Array(numVars + 1);
    this.phase = new Int8Array(numVars + 1);
    this.heap = new Int32Array(numVars + 1);
    this.heapPos = new Int32Array(numVars + 1).fill(-1);
    for (let v = 1; v <= numVars; v++) this.pushHeap(v);
  }

  siftUp(i: number) {
    const v = this.heap[i];
    const act = this.activity[v];
    while (i > 0) {
      const p = (i - 1) >> 1;
      const pv = this.heap[p];
      if (this.activity[pv] >= act) break;
      this.heap[i] = pv;
      this.heapPos[pv] = i;
      i = p;
    }
    this.heap[i] = v;
    this.heapPos[v] = i;
  }

  siftDown(i: number) {
    const v = this.heap[i];
    const act = this.activity[v];
    const half = this.heapLen >> 1;
    while (i < half) {
      let c = (i << 1) + 1;
      let cv = this.heap[c];
      const r = c + 1;
      if (r < this.heapLen && this.activity[this.heap[r]] > this.activity[cv]) {
        c = r;
        cv = this.heap[r];
      }
      if (act >= this.activity[cv]) break;
      this.heap[i] = cv;
      this.heapPos[cv] = i;
      i = c;
    }
    this.heap[i] = v;
    this.heapPos[v] = i;
  }

  pushHeap(v: number) {
    if (this.heapPos[v] >= 0) return;
    const i = this.heapLen++;
    this.heap[i] = v;
    this.heapPos[v] = i;
    this.siftUp(i);
  }

  popHeap(): number {
    const top = this.heap[0];
    this.heapPos[top] = -1;
    this.heapLen--;
    if (this.heapLen > 0) {
      const last = this.heap[this.heapLen];
      this.heap[0] = last;
      this.heapPos[last] = 0;
      this.siftDown(0);
    }
    return top;
  }

  val(lit: number): number {
    const a = this.assign[lit >> 1];
    return a < 0 ? -1 : a ^ (lit & 1);
  }

  enqueue(lit: number, rsn: number, binLit = -1): boolean {
    const v = lit >> 1;
    const s = 1 ^ (lit & 1);
    const cur = this.assign[v];
    if (cur >= 0) return cur === s;
    this.assign[v] = s;
    this.level[v] = this.trailLim.length;
    this.reason[v] = rsn;
    this.binReason[v] = binLit;
    this.phase[v] = s;
    this.trail.push(lit);
    return true;
  }

  addClause(lits: number[]): boolean {
    if (this.unsat) return false;
    const c: number[] = [];
    for (const l of lits) {
      const vl = this.val(l);
      if (vl === 1) return true;
      if (vl === -1) c.push(l);
    }
    if (c.length === 0) {
      this.unsat = true;
      return false;
    }
    if (c.length === 1) {
      if (!this.enqueue(c[0], -1)) {
        this.unsat = true;
        return false;
      }
      return true;
    }
    if (c.length === 2) {
      this.binWatches[c[0]].push(c[1]);
      this.binWatches[c[1]].push(c[0]);
      return true;
    }
    const ci = this.clauses.length;
    this.clauses.push(Int32Array.from(c));
    this.lbd.push(0);
    this.watches[c[0]].push(ci, c[1]);
    this.watches[c[1]].push(ci, c[0]);
    return true;
  }

  propagate(): number {
    this.conflBin0 = -1;
    while (this.qhead < this.trail.length) {
      const p = this.trail[this.qhead++];
      const falseLit = p ^ 1;
      const bw = this.binWatches[falseLit];
      for (let i = 0; i < bw.length; i++) {
        const other = bw[i];
        const vo = this.val(other);
        if (vo === 0) {
          this.conflBin0 = falseLit;
          this.conflBin1 = other;
          return -2;
        }
        if (vo === -1) this.enqueue(other, -2, falseLit);
      }
      const ws = this.watches[falseLit];
      let i = 0;
      while (i < ws.length) {
        const ci = ws[i];
        const blocker = ws[i + 1];
        if (this.val(blocker) === 1) {
          i += 2;
          continue;
        }
        const c = this.clauses[ci];
        if (!c) {
          ws[i] = ws[ws.length - 2];
          ws[i + 1] = ws[ws.length - 1];
          ws.length -= 2;
          continue;
        }
        if (c[0] === falseLit) {
          c[0] = c[1];
          c[1] = falseLit;
        }
        if (this.val(c[0]) === 1) {
          ws[i + 1] = c[0];
          i += 2;
          continue;
        }
        let found = false;
        for (let k = 2; k < c.length; k++) {
          if (this.val(c[k]) !== 0) {
            c[1] = c[k];
            c[k] = falseLit;
            this.watches[c[1]].push(ci, c[0]);
            ws[i] = ws[ws.length - 2];
            ws[i + 1] = ws[ws.length - 1];
            ws.length -= 2;
            found = true;
            break;
          }
        }
        if (found) continue;
        if (this.val(c[0]) === 0) return ci;
        this.enqueue(c[0], ci);
        i += 2;
      }
    }
    return -1;
  }

  bump(v: number) {
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) {
      for (let i = 1; i <= this.numVars; i++) this.activity[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    if (this.heapPos[v] >= 0) this.siftUp(this.heapPos[v]);
  }

  backtrack(lvl: number) {
    while (this.trailLim.length > lvl) {
      const start = this.trailLim.pop()!;
      while (this.trail.length > start) {
        const lit = this.trail.pop()!;
        const v = lit >> 1;
        this.assign[v] = -1;
        this.reason[v] = -1;
        this.pushHeap(v);
      }
    }
    this.qhead = this.trail.length;
  }

  analyze(confl: number): [number[], number, number] {
    const learnt = [-1];
    let pathC = 0;
    let p = -1;
    let idx = this.trail.length - 1;
    const curLvl = this.trailLim.length;
    do {
      if (confl === -2) {
        const q = p === -1 ? this.conflBin0 : this.binReason[p >> 1];
        const lits = p === -1 ? [this.conflBin0, this.conflBin1] : [q];
        for (const lit of lits) {
          const v = lit >> 1;
          if (!this.seen[v] && this.level[v] > 0) {
            this.seen[v] = 1;
            this.bump(v);
            if (this.level[v] >= curLvl) pathC++;
            else learnt.push(lit);
          }
        }
      } else {
        const c = this.clauses[confl]!;
        const start = p === -1 ? 0 : 1;
        for (let j = start; j < c.length; j++) {
          const q = c[j];
          const v = q >> 1;
          if (!this.seen[v] && this.level[v] > 0) {
            this.seen[v] = 1;
            this.bump(v);
            if (this.level[v] >= curLvl) pathC++;
            else learnt.push(q);
          }
        }
      }
      while (!this.seen[this.trail[idx--] >> 1]);
      p = this.trail[idx + 1];
      confl = this.reason[p >> 1];
      this.seen[p >> 1] = 0;
      pathC--;
    } while (pathC > 0);
    learnt[0] = p ^ 1;
    for (let j = 1; j < learnt.length; j++) this.seen[learnt[j] >> 1] = 0;
    let btLvl = 0;
    if (learnt.length > 1) {
      let maxI = 1;
      for (let j = 2; j < learnt.length; j++) {
        if (this.level[learnt[j] >> 1] > this.level[learnt[maxI] >> 1]) maxI = j;
      }
      const tmp = learnt[1];
      learnt[1] = learnt[maxI];
      learnt[maxI] = tmp;
      btLvl = this.level[learnt[1] >> 1];
    }
    this.lvlStamp++;
    let lbdVal = 0;
    for (let j = 0; j < learnt.length; j++) {
      const lv = this.level[learnt[j] >> 1];
      if (lv > 0 && this.seenLvl[lv] !== this.lvlStamp) {
        this.seenLvl[lv] = this.lvlStamp;
        lbdVal++;
      }
    }
    return [learnt, btLvl, lbdVal];
  }

  reduceDB() {
    const cands: number[] = [];
    for (let ci = this.origClauses; ci < this.clauses.length; ci++) {
      const c = this.clauses[ci];
      if (!c || this.lbd[ci] <= 2) continue;
      if (this.reason[c[0] >> 1] === ci) continue;
      cands.push(ci);
    }
    cands.sort((a, b) => this.lbd[b] - this.lbd[a]);
    const delCount = cands.length >> 1;
    for (let i = 0; i < delCount; i++) this.clauses[cands[i]] = null;
    for (let l = 0; l < this.watches.length; l++) {
      const ws = this.watches[l];
      let j = 0;
      for (let i = 0; i < ws.length; i += 2) {
        if (this.clauses[ws[i]]) {
          ws[j++] = ws[i];
          ws[j++] = ws[i + 1];
        }
      }
      ws.length = j;
    }
  }

  pickBranch(): number {
    while (this.heapLen > 0) {
      const v = this.popHeap();
      if (this.assign[v] === -1) return (v << 1) | (this.phase[v] ? 0 : 1);
    }
    return 0;
  }

  solve(maxConflicts: number): boolean {
    if (this.unsat) return false;
    if (this.origClauses < 0) this.origClauses = this.clauses.length;
    let conflicts = 0;
    let restIdx = 0;
    const luby = (x: number) => {
      let size = 1, seq = 0;
      while (size < x + 1) { seq++; size = 2 * size + 1; }
      while (size - 1 !== x) { size = (size - 1) >> 1; seq--; x = x % size; }
      return 1 << seq;
    };
    let nextRestart = luby(restIdx) * 64;
    let conflSinceRestart = 0;

    while (true) {
      const confl = this.propagate();
      if (confl !== -1) {
        conflicts++;
        conflSinceRestart++;
        if (this.trailLim.length === 0) return false;
        if (conflicts >= maxConflicts) return false;
        const [learnt, btLvl, lbdVal] = this.analyze(confl);
        this.backtrack(btLvl);
        if (learnt.length === 1) {
          this.enqueue(learnt[0], -1);
        } else if (learnt.length === 2) {
          this.binWatches[learnt[0]].push(learnt[1]);
          this.binWatches[learnt[1]].push(learnt[0]);
          this.enqueue(learnt[0], -2, learnt[1]);
        } else {
          const ci = this.clauses.length;
          this.clauses.push(Int32Array.from(learnt));
          this.lbd.push(lbdVal);
          this.watches[learnt[0]].push(ci, learnt[1]);
          this.watches[learnt[1]].push(ci, learnt[0]);
          this.enqueue(learnt[0], ci);
        }
        this.varInc *= 1.05;
        if (conflicts >= this.reduceLimit) {
          this.reduceDB();
          this.reduceLimit += 500;
        }
        if (conflSinceRestart >= nextRestart) {
          this.backtrack(0);
          restIdx++;
          nextRestart = luby(restIdx) * 64;
          conflSinceRestart = 0;
        }
      } else {
        const lit = this.pickBranch();
        if (!lit) return true;
        this.trailLim.push(this.trail.length);
        this.enqueue(lit, -1);
      }
    }
  }
}

function buildCNF(p: PuzzleData): CDCL {
  const { W, H, N, clues, lines, grid } = p;
  let nextVar = N + 1;
  const lineBlocks: { starts: number[]; vars: number[]; prefs: number[]; len: number }[][] = [];

  for (let li = 0; li < H + W; li++) {
    const idx = lines[li];
    const L = idx.length;
    const clue = clues[li];
    const k = clue.length;
    const line = new Uint8Array(L);
    const revLine = new Uint8Array(L);
    for (let j = 0; j < L; j++) {
      line[j] = grid[idx[j]];
      revLine[L - 1 - j] = line[j];
    }
    const stride = L + 1;
    const f = dpLine(line, clue, L, k);
    const b = dpLine(revLine, clue.slice().reverse(), L, k);
    const empPref = new Uint8Array(stride);
    for (let j = 0; j < L; j++) empPref[j + 1] = empPref[j] + (line[j] === 2 ? 1 : 0);

    const blocks: { starts: number[]; vars: number[]; prefs: number[]; len: number }[] = [];
    for (let i = 0; i < k; i++) {
      const bl = clue[i];
      const starts: number[] = [];
      const vars: number[] = [];
      const prevRow = i * stride;
      const revRow = (k - i - 1) * stride;
      for (let st = 0, en = bl; en <= L; st++, en++) {
        if (
          empPref[st] === empPref[en] &&
          (st === 0 ? f[prevRow] : line[st - 1] !== 1 && f[prevRow + st - 1]) &&
          (en === L ? b[revRow] : line[en] !== 1 && b[revRow + L - en - 1])
        ) {
          starts.push(st);
          vars.push(nextVar++);
        }
      }
      const prefs: number[] = [];
      if (starts.length > 1) {
        prefs.push(vars[0]);
        for (let t = 1; t < starts.length - 1; t++) prefs.push(nextVar++);
      }
      blocks.push({ starts, vars, prefs, len: bl });
    }
    lineBlocks.push(blocks);
  }

  const sat = new CDCL(nextVar - 1);
  for (let c = 0; c < N; c++) {
    if (grid[c] === 1) sat.addClause([(c + 1) << 1]);
    else if (grid[c] === 2) sat.addClause([((c + 1) << 1) | 1]);
  }

  for (let li = 0; li < H + W; li++) {
    const idx = lines[li];
    const L = idx.length;
    const blocks = lineBlocks[li];
    const cover: number[][] = Array.from({ length: L }, () => []);

    for (let i = 0; i < blocks.length; i++) {
      const { starts, vars, prefs, len } = blocks[i];
      const m = starts.length;
      if (m === 0) { sat.unsat = true; return sat; }
      if (m === 1) {
        sat.addClause([vars[0] << 1]);
      } else {
        for (let t = 1; t < m - 1; t++) {
          const prevP = prefs[t - 1] << 1;
          const curP = prefs[t] << 1;
          const s = vars[t] << 1;
          sat.addClause([prevP ^ 1, curP]);
          sat.addClause([s ^ 1, curP]);
          sat.addClause([curP ^ 1, prevP, s]);
          sat.addClause([prevP ^ 1, s ^ 1]);
        }
        const lastP = prefs[m - 2] << 1;
        const lastS = vars[m - 1] << 1;
        sat.addClause([lastP ^ 1, lastS ^ 1]);
        sat.addClause([lastP, lastS]);
      }

      if (i + 1 < blocks.length) {
        const nextB = blocks[i + 1];
        for (let u = 0; u < nextB.starts.length; u++) {
          const maxSt = nextB.starts[u] - len - 1;
          let hi = starts.length - 1;
          while (hi >= 0 && starts[hi] > maxSt) hi--;
          const ns = nextB.vars[u] << 1;
          if (hi < 0) sat.addClause([ns ^ 1]);
          else if (hi < m - 1) sat.addClause([ns ^ 1, prefs[hi] << 1]);
        }
      }

      for (let t = 0; t < m; t++) {
        const st = starts[t];
        const sv = vars[t] << 1;
        for (let q = st; q < st + len; q++) {
          const cellLit = (idx[q] + 1) << 1;
          if (!grid[idx[q]]) sat.addClause([sv ^ 1, cellLit]);
          cover[q].push(sv);
        }
      }
    }

    for (let q = 0; q < L; q++) {
      if (!grid[idx[q]]) {
        const cellLit = (idx[q] + 1) << 1;
        sat.addClause([cellLit ^ 1, ...cover[q]]);
      }
    }
  }
  return sat;
}

const puzzles: PuzzleData[] = [];
for (const id of readdirSync(inDir).sort()) {
  const raw = readFileSync(`${inDir}/${id}/puzzle.txt`, "utf8").trim().split("\n");
  const [W, H] = raw.shift()!.split(" ").map(Number);
  const clues = raw.map((s) => (s.trim() === "0" ? [] : s.trim().split(/\s+/).map(Number)));
  const lines = clues.map((_, i) =>
    Array.from({ length: i < H ? W : H }, (__, j) => (i < H ? i * W + j : j * W + i - H))
  );
  const slack = clues.map(
    (c, i) => (i < H ? W : H) - (c.reduce((a, b) => a + b, 0) + Math.max(0, c.length - 1))
  );
  const N = W * H;
  const p: PuzzleData = { id, W, H, N, clues, lines, slack, grid: new Uint8Array(N), solved: false };
  propagate(p, p.grid, Array.from({ length: H + W }, (_, i) => i));
  const fp1 = solveFP1(p, N <= 2500 ? 50000 : 300);
  if (fp1) {
    p.grid = fp1;
    p.solved = true;
  }
  puzzles.push(p);
}

const unsolved = puzzles
  .filter((p) => !p.solved)
  .map((p) => ({ p, sat: buildCNF(p) }))
  .sort((a, b) => a.sat.numVars - b.sat.numVars);

// Pass A: quick deterministic budget on all unsolved puzzles
for (const item of unsolved) {
  if (item.sat.solve(8000)) {
    for (let c = 0; c < item.p.N; c++) item.p.grid[c] = item.sat.assign[c + 1] === 1 ? 1 : 2;
    item.p.solved = true;
  }
}

// Pass B: larger deterministic budget on the smallest unsolved puzzle
const stillUnsolved = unsolved.filter((x) => !x.p.solved);
for (const item of stillUnsolved.slice(0, 1)) {
  if (item.sat.solve(80000)) {
    for (let c = 0; c < item.p.N; c++) item.p.grid[c] = item.sat.assign[c + 1] === 1 ? 1 : 2;
    item.p.solved = true;
  }
}

for (const p of puzzles) {
  if (!p.solved) continue;
  mkdirSync(`${outDir}/${p.id}`, { recursive: true });
  const out =
    Array.from({ length: p.H }, (_, r) =>
      Array.from(p.grid.slice(r * p.W, (r + 1) * p.W), (v) => (v === 1 ? "#" : ".")).join("")
    ).join("\n") + "\n";
  writeFileSync(`${outDir}/${p.id}/solution.txt`, out);
}
