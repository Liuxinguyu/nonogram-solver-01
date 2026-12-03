import { mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
// A dirty-line visit costs one unit. A weighted message update costs three.
const PUZZLE_WORK = 1_500_000;
let totalWork = 4_000_000;

function solve(width, height, clues) {
  const lines = clues.map((blocks, line) => {
    const row = line < height;
    const length = row ? width : height;
    const offsets = [0];
    for (let j = 0; j < blocks.length; j++) {
      offsets.push(offsets[j] + blocks[j] + Number(j + 1 < blocks.length));
    }
    // A DP column counts extra blanks beyond the mandatory separators.
    const stride = length - offsets.at(-1) + 1;
    return {
      blocks, length, stride, offsets, cache: new Map(),
      start: row ? line * width : line - height,
      step: row ? 1 : width,
    };
  });

  const maxStride = Math.max(width, height) + 1;
  const stateCount = Math.max(...lines.map(({ blocks, stride }) => (blocks.length + 1) * stride));
  const forward = new Uint8Array(stateCount);
  const backward = new Uint8Array(stateCount);
  const emptyPrefix = new Uint16Array(maxStride);
  const canPlace = new Uint8Array(stateCount);
  const lineCells = new Uint8Array(maxStride);
  const fillDelta = new Int16Array(maxStride);
  const lineResult = new Uint8Array(maxStride);
  const canEmpty = new Uint8Array(maxStride);
  let puzzleWork = PUZZLE_WORK;

  function propagate(grid, changedCells, reasons) {
    const queue = [];
    const pending = new Uint8Array(lines.length);
    function enqueue(line) {
      if (!pending[line]) {
        pending[line] = 1;
        queue.push(line);
      }
    }
    if (changedCells === null) {
      for (let line = 0; line < lines.length; line++) enqueue(line);
    } else {
      for (const cell of changedCells) {
        enqueue(Math.floor(cell / width));
        enqueue(height + cell % width);
      }
    }
    let deductions = 0;

    for (let head = 0; head < queue.length; head++) {
      const line = queue[head];
      pending[line] = 0;
      const { blocks, length, stride, offsets, start, step, cache } = lines[line];
      if (stride <= 0) return 0n;
      if (puzzleWork <= 0 || totalWork <= 0) return 'budget';
      puzzleWork--;
      totalWork--;
      let key = '';
      let unknown = 0;
      for (let i = 0; i < length; i++) {
        const value = grid[start + i * step];
        lineCells[i] = value;
        unknown += !value;
        key += String.fromCharCode(48 + value);
      }
      let result = cache.get(key);
      if (result === undefined) {
        result = solveLine(blocks, length, stride, offsets);
        if (cache.size >= 2000) cache.clear();
        cache.set(key, result);
      }
      let reason = 0n;
      // Every deduction from this line is justified by its current assignments.
      if (result === null || result.some(value => value !== 0)) {
        for (let i = 0; i < length; i++) {
          const cell = start + i * step;
          if (grid[cell]) reason |= reasons[cell];
        }
      }
      if (result === null) return reason;
      for (let i = 0; i < length && unknown; i++) {
        const value = result[i];
        if (!value) continue;
        grid[start + i * step] = value;
        reasons[start + i * step] = reason;
        unknown--;
        deductions++;
        enqueue(line < height ? height + i : i);
      }
    }
    return deductions;
  }

  // A state is (blocks consumed, extra blanks consumed). Forward and backward
  // reachability identify exactly the edges that occur in a valid line.
  function solveLine(blocks, length, stride, offsets) {
    const states = (blocks.length + 1) * stride;
    for (let i = 0; i < length; i++) {
      emptyPrefix[i + 1] = emptyPrefix[i] + Number(lineCells[i] === EMPTY);
    }
    const terminal = states - 1;
    forward.fill(0, 0, states);
    backward.fill(0, 0, states);
    canPlace.fill(0, 0, states);
    forward[0] = backward[terminal] = 1;
    for (let block = 0; block <= blocks.length; block++) {
      const base = block * stride;
      const offset = offsets[block];
      for (let slack = 0; slack < stride; slack++) {
        const state = base + slack;
        if (!forward[state]) continue;
        const i = offset + slack;
        if (slack + 1 < stride && lineCells[i] !== FILLED) forward[state + 1] = 1;
        if (block === blocks.length) continue;
        const end = i + blocks[block];
        const separator = block + 1 < blocks.length;
        if (emptyPrefix[end] === emptyPrefix[i] && (!separator || lineCells[end] !== FILLED)) {
          canPlace[state] = 1;
          forward[state + stride] = 1;
        }
      }
    }
    if (!forward[terminal]) return null;

    fillDelta.fill(0, 0, length + 1);
    canEmpty.fill(0, 0, length);
    for (let block = blocks.length; block >= 0; block--) {
      const base = block * stride;
      const offset = offsets[block];
      for (let slack = stride - 1; slack >= 0; slack--) {
        const state = base + slack;
        if (!forward[state]) continue;
        const i = offset + slack;
        if (slack + 1 < stride && backward[state + 1] && lineCells[i] !== FILLED) {
          backward[state] = 1;
          canEmpty[i] = 1;
        }
        if (!canPlace[state] || !backward[state + stride]) continue;
        backward[state] = 1;
        const end = i + blocks[block];
        fillDelta[i]++;
        fillDelta[end]--;
        if (block + 1 < blocks.length) canEmpty[end] = 1;
      }
    }

    let fill = 0;
    for (let i = 0; i < length; i++) {
      fill += fillDelta[i];
      lineResult[i] = lineCells[i] || (fill && canEmpty[i]) ? UNKNOWN : fill ? FILLED : EMPTY;
    }
    return lineResult.slice(0, length);
  }

  function candidates(grid) {
    const rowUnknown = new Uint8Array(height);
    const colUnknown = new Uint8Array(width);
    const unknown = [];
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      unknown.push(cell);
      rowUnknown[Math.floor(cell / width)]++;
      colUnknown[cell % width]++;
    }
    const priority = cell => {
      const x = cell % width;
      const y = Math.floor(cell / width);
      const neighbors = Number(x === 0 || grid[cell - 1] !== UNKNOWN) +
        Number(x === width - 1 || grid[cell + 1] !== UNKNOWN) +
        Number(y === 0 || grid[cell - width] !== UNKNOWN) +
        Number(y === height - 1 || grid[cell + width] !== UNKNOWN);
      return (4 - neighbors) * (width + height) + rowUnknown[y] + colUnknown[x];
    };
    return unknown.map(cell => [cell, priority(cell)])
      .sort((a, b) => a[1] - b[1] || a[0] - b[0]);
  }

  const cellCount = width * height;
  const messages = [new Float64Array(cellCount), new Float64Array(cellCount)];
  const prefix = new Float64Array(maxStride);
  const waysIn = new Float64Array(stateCount);
  const waysOut = new Float64Array(stateCount);
  const weights = new Float64Array(stateCount);
  const mass = new Float64Array(maxStride);

  // Weight paths using odds from the perpendicular lines. Messages omit the
  // receiving line's previous contribution and only influence branch order.
  function updateMessages(grid, axis) {
    for (let line = axis ? height : 0; line < (axis ? lines.length : height); line++) {
      const { blocks, length, stride, offsets, start, step } = lines[line];
      const states = (blocks.length + 1) * stride;
      if (puzzleWork < 3 || totalWork < 3) return false;
      puzzleWork -= 3;
      totalWork -= 3;
      prefix[0] = 1;
      for (let i = 0; i < length; i++) {
        const cell = start + i * step;
        const value = grid[cell];
        lineCells[i] = value;
        emptyPrefix[i + 1] = emptyPrefix[i] + (value === EMPTY);
        prefix[i + 1] = prefix[i] * Math.exp(value ? 0 : messages[1 - axis][cell]);
      }
      waysIn.fill(0, 0, states);
      waysOut.fill(0, 0, states);
      weights.fill(0, 0, states);
      mass.fill(0, 0, length + 1);
      waysIn[0] = waysOut[states - 1] = 1;
      for (let block = 0; block <= blocks.length; block++) {
        for (let slack = 0; slack < stride; slack++) {
          const state = block * stride + slack;
          if (!waysIn[state]) continue;
          const i = offsets[block] + slack;
          if (slack + 1 < stride && lineCells[i] !== FILLED) waysIn[state + 1] += waysIn[state];
          if (block === blocks.length) continue;
          const end = i + blocks[block];
          if (emptyPrefix[i] !== emptyPrefix[end] || (block < blocks.length - 1 && lineCells[end] === FILLED)) continue;
          weights[state] = prefix[end] / prefix[i];
          waysIn[state + stride] += weights[state] * waysIn[state];
        }
      }
      const total = waysIn[states - 1];
      for (let block = blocks.length; block >= 0; block--) {
        for (let slack = stride - 1; slack >= 0; slack--) {
          const state = block * stride + slack;
          if (!waysIn[state]) continue;
          const i = offsets[block] + slack;
          if (slack + 1 < stride && lineCells[i] !== FILLED) waysOut[state] += waysOut[state + 1];
          if (!weights[state]) continue;
          const tail = weights[state] * waysOut[state + stride];
          waysOut[state] += tail;
          const joint = waysIn[state] * tail / total;
          mass[i] += joint;
          mass[i + blocks[block]] -= joint;
        }
      }
      let fill = 0;
      for (let i = 0; i < length; i++) {
        fill += mass[i];
        if (lineCells[i]) continue;
        const cell = start + i * step;
        const probability = Math.min(1 - 1e-12, Math.max(1e-12, fill));
        const odds = Math.log(probability / (1 - probability)) - messages[1 - axis][cell];
        messages[axis][cell] = Math.max(-8, Math.min(8, (messages[axis][cell] + odds) / 2));
      }
    }
    return true;
  }

  const initial = new Uint8Array(cellCount);
  const rootReasons = Array(cellCount).fill(0n);
  if (typeof propagate(initial, null, rootReasons) !== 'number') return initial;
  let grid = initial.slice();
  let reasons = rootReasons.slice();
  const decisions = [];
  let changed = -1;
  let refresh = true;
  while (puzzleWork > 0 && totalWork > 0) {
    const result = changed < 0 ? 0 : propagate(grid, [changed], reasons);
    if (result === 'budget' || result === 0n) break;
    if (typeof result === 'bigint') {
      // The latest implicated decision must flip under the earlier causes.
      const depth = result.toString(2).length - 1;
      const decision = decisions[depth];
      decisions.length = depth;
      ({ grid, reasons, cell: changed } = decision);
      grid[changed] = 3 - decision.value;
      reasons[changed] = result ^ (1n << BigInt(depth));
      refresh = true;
      continue;
    }
    const unknown = candidates(grid);
    if (!unknown.length) return grid;
    for (let iteration = 0; iteration < (changed < 0 ? 10 : refresh ? 3 : 1); iteration++) {
      if (!updateMessages(grid, 0) || !updateMessages(grid, 1)) break;
    }
    refresh = false;
    let chosen = -1;
    let bestOdds = 0;
    for (const [i] of unknown) {
      const odds = messages[0][i] + messages[1][i];
      if (chosen < 0 || Math.abs(odds) > Math.abs(bestOdds)) {
        chosen = i;
        bestOdds = odds;
      }
    }
    const value = bestOdds >= 0 ? FILLED : EMPTY;
    const bit = 1n << BigInt(decisions.length);
    decisions.push({ grid: grid.slice(), reasons: reasons.slice(), cell: chosen, value });
    grid[chosen] = value;
    reasons[chosen] = bit;
    changed = chosen;
  }
  return initial;
}

const input = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const output = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(input).sort()) {
  const [dimensions, ...clueLines] = readFileSync(join(input, id, 'puzzle.txt'), 'utf8').trim().split('\n');
  const [width, height] = dimensions.trim().split(/\s+/).map(Number);
  const clues = clueLines.map(line => line.trim() === '0' ? [] : line.trim().split(/\s+/).map(Number));
  const grid = solve(width, height, clues);
  const rows = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) row += grid[y * width + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(output, id), { recursive: true });
  writeFileSync(join(output, id, 'solution.txt'), rows.join('\n') + '\n');
}
