// BEGIN GENERATED PARITY HARNESS
import { appendFileSync, readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { randomInt } from 'node:crypto';
import { createInterface } from 'node:readline';
import { inspect } from 'node:util';
import { test } from 'node:test';

type Json = boolean | number | string | Json[] | { [key: string]: Json };
type Shape = 'Nat' | 'Bool' | 'String' | [Shape] | { [key: string]: Shape } | { $enum: string[] };
type InputGuide = { inputs: Json[]; nats: number[]; strings: string[] };

const SLUG = 'orders-refunds';
const SCHEMA: Shape = {"daysSinceDelivery":"Nat","finalSale":"Bool","paidCents":"Nat","reason":{"$enum":["changedMind","wrongSize","damaged"]}};
const GUIDE: InputGuide = {"inputs":[],"nats":[0,1,2,29,30,31,32,59,60,61,62,2498,2499,2500,2501,4998,4999,5000,5001],"strings":["changedMind","damaged","wrongSize"]};
const SCENARIOS: [Json, Json][] = [[{"daysSinceDelivery":1,"finalSale":true,"paidCents":4999,"reason":"wrongSize"},{"refundCents":0}],[{"daysSinceDelivery":30,"finalSale":false,"paidCents":4999,"reason":"changedMind"},{"refundCents":4999}],[{"daysSinceDelivery":31,"finalSale":false,"paidCents":4999,"reason":"changedMind"},{"refundCents":2499}],[{"daysSinceDelivery":60,"finalSale":false,"paidCents":5000,"reason":"wrongSize"},{"refundCents":2500}],[{"daysSinceDelivery":61,"finalSale":false,"paidCents":4999,"reason":"wrongSize"},{"refundCents":0}],[{"daysSinceDelivery":0,"finalSale":false,"paidCents":0,"reason":"changedMind"},{"refundCents":0}],[{"daysSinceDelivery":60,"finalSale":true,"paidCents":4999,"reason":"damaged"},{"refundCents":4999}],[{"daysSinceDelivery":61,"finalSale":false,"paidCents":4999,"reason":"damaged"},{"refundCents":0}]];
const INVALID_INPUTS: string[] = ["[]","{\"__unexpected\":null,\"daysSinceDelivery\":1,\"finalSale\":true,\"paidCents\":4999,\"reason\":\"wrongSize\"}","{\"finalSale\":true,\"paidCents\":4999,\"reason\":\"wrongSize\"}","{\"daysSinceDelivery\":true,\"finalSale\":true,\"paidCents\":4999,\"reason\":\"wrongSize\"}","{\"daysSinceDelivery\":-1,\"finalSale\":true,\"paidCents\":4999,\"reason\":\"wrongSize\"}","{\"daysSinceDelivery\":1.5,\"finalSale\":true,\"paidCents\":4999,\"reason\":\"wrongSize\"}","{\"daysSinceDelivery\":9007199254740992,\"finalSale\":true,\"paidCents\":4999,\"reason\":\"wrongSize\"}","{\"daysSinceDelivery\":1,\"paidCents\":4999,\"reason\":\"wrongSize\"}","{\"daysSinceDelivery\":1,\"finalSale\":1,\"paidCents\":4999,\"reason\":\"wrongSize\"}","{\"daysSinceDelivery\":1,\"finalSale\":true,\"reason\":\"wrongSize\"}","{\"daysSinceDelivery\":1,\"finalSale\":true,\"paidCents\":true,\"reason\":\"wrongSize\"}","{\"daysSinceDelivery\":1,\"finalSale\":true,\"paidCents\":-1,\"reason\":\"wrongSize\"}","{\"daysSinceDelivery\":1,\"finalSale\":true,\"paidCents\":1.5,\"reason\":\"wrongSize\"}","{\"daysSinceDelivery\":1,\"finalSale\":true,\"paidCents\":9007199254740992,\"reason\":\"wrongSize\"}","{\"daysSinceDelivery\":1,\"finalSale\":true,\"paidCents\":4999}","{\"daysSinceDelivery\":1,\"finalSale\":true,\"paidCents\":4999,\"reason\":{\"tag\":null}}","{\"daysSinceDelivery\":1,\"finalSale\":true,\"paidCents\":4999,\"reason\":\"__invalid_enum__\"}"];
const MAX_SAFE_INT = Number.MAX_SAFE_INTEGER;
const TIMEOUT_MS = 30_000;

/**
 * Values the sampler favours, and inputs every run compares. `bluffproof verify` names a file
 * with the constants of the Lean model. Without an entry there, the constants of the feature
 * are used.
 */
function loadInputGuide(): InputGuide {
  const path = process.env.BLUFFPROOF_PARITY_INPUTS;
  if (!path) return GUIDE;
  return (JSON.parse(readFileSync(path, 'utf8')) as Record<string, InputGuide>)[SLUG] ?? GUIDE;
}

const clampNat = (value: number): number => Math.min(MAX_SAFE_INT, Math.max(0, value));

/** The runs of neighbours in `length` items, longest runs first, as [start, end]. */
function* windows(length: number): Generator<[number, number]> {
  for (let size = length; size > 0; size = Math.floor(size / 2)) {
    for (let start = 0; start + size <= length; start += size) yield [start, start + size];
  }
}

/**
 * `items` without one run of neighbours. A run equal to the one before it is left out, because
 * the same items remain.
 */
function* shorter<T>(items: T[]): Generator<T[]> {
  const texts = items.map((item) => JSON.stringify(item));
  for (const [start, end] of windows(items.length)) {
    const before = start - (end - start);
    const repeated = before >= 0 &&
      texts.slice(start, end).every((text, index) => text === texts[before + index]);
    if (!repeated) yield [...items.slice(0, start), ...items.slice(end)];
  }
}

/** `items` with each item in one run of neighbours replaced by `plain`. */
function* plainer<T>(items: T[], plain: T): Generator<T[]> {
  const text = JSON.stringify(plain);
  const plains = items.map((item) => JSON.stringify(item) === text);
  for (const [start, end] of windows(items.length)) {
    if (plains.slice(start, end).includes(false)) {
      const run = Array.from({ length: end - start }, () => plain);
      yield [...items.slice(0, start), ...run, ...items.slice(end)];
    }
  }
}

/** The simplest value of `shape`. */
function plainest(shape: Shape): Json {
  if (shape === 'Nat') return 0;
  if (shape === 'Bool') return false;
  if (shape === 'String') return '';
  if (Array.isArray(shape)) return [];
  if (Array.isArray(shape.$enum)) return shape.$enum[0]!;
  return Object.fromEntries(
    Object.entries(shape).map(([key, field]) => [key, plainest(field as Shape)]),
  );
}

/** The values one step simpler than `value`, the largest steps first. */
function* simpler(shape: Shape, value: Json): Generator<Json> {
  if (shape === 'Nat') {
    for (let step = value as number; step > 0; step = Math.floor(step / 2)) {
      yield (value as number) - step;
    }
  } else if (shape === 'Bool') {
    if (value) yield false;
  } else if (shape === 'String') {
    const chars = [...(value as string)];
    for (const kept of shorter(chars)) yield kept.join('');
    for (const changed of plainer(chars, 'a')) yield changed.join('');
  } else if (Array.isArray(shape)) {
    const items = value as Json[];
    yield* shorter(items);
    yield* plainer(items, plainest(shape[0]));
    for (const [index, old] of items.entries()) {
      for (const next of simpler(shape[0], old)) {
        yield [...items.slice(0, index), next, ...items.slice(index + 1)];
      }
    }
  } else if (Array.isArray(shape.$enum)) {
    yield* shape.$enum.slice(0, (shape.$enum as string[]).indexOf(value as string));
  } else {
    const fields = value as { [key: string]: Json };
    for (const [key, field] of Object.entries(shape)) {
      for (const next of simpler(field as Shape, fields[key]!)) yield { ...fields, [key]: next };
    }
  }
}

/** A new 32-bit seed for each run, or the one in `BLUFFPROOF_PARITY_SEED`. */
function freshParitySeed(): number {
  const chosen = process.env.BLUFFPROOF_PARITY_SEED;
  const seed = chosen === undefined ? randomInt(2 ** 32) : Number(chosen);
  assert(Number.isInteger(seed) && seed >= 0 && seed < 2 ** 32,
    'BLUFFPROOF_PARITY_SEED must be a whole number that fits 32 bits');
  return seed;
}

/** Returns `below(n)`, which picks a number from 0 to n - 1. */
function randomBelow(seed: number, stream: number): (limit: number) => number {
  let state = Math.imul(seed ^ (seed >>> 16), 0x45d9f3b) ^ stream;
  const next = () => {
    state = (state + 0x6D2B79F5) | 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return (t ^ (t >>> 14)) >>> 0;
  };
  return (limit) => ((next() & 0x1fffff) * 2 ** 32 + next()) % Math.max(1, limit);
}

/**
 * Draws one input. `nats` and `strings` hold the values already placed in it, so fields can
 * equal each other, differ by one, or add up to one another.
 */
function sampleInput(
  shape: Shape,
  below: (limit: number) => number,
  guide: InputGuide,
  nats: number[] = [],
  strings: string[] = [],
): Json {
  const pick = <T>(items: T[], fallback: T): T => items[below(items.length)] ?? fallback;
  const knownNat = () => {
    const guided = pick(guide.nats, 0);
    return below(2) === 0 ? guided : pick(nats, guided);
  };
  const nat = (): number => {
    const kind = below(8);
    if (kind === 0) return below(2) * MAX_SAFE_INT;
    if (kind === 1) return below(16);
    if (kind <= 3) return clampNat(knownNat() + below(3) - 1);
    if (kind === 4) {
      const [left, right] = [knownNat(), knownNat()];
      return clampNat((below(2) === 0 ? left + right : Math.abs(left - right)) + below(3) - 1);
    }
    return below(2 ** below(54));
  };
  const text = (): string => {
    const kind = below(8);
    if (kind === 0) return '';
    if (kind === 1) return 'a"b\\é\n😀';
    if (kind === 2) return pick(['a', 'é', '😀', 'e\u0301'], 'a').repeat(below(64));
    const digits = String(below(MAX_SAFE_INT));
    if (kind <= 4) return pick(guide.strings, digits);
    return kind === 5 ? pick(strings, digits) : digits;
  };
  if (shape === 'Nat') {
    const value = nat();
    nats.push(value);
    return value;
  }
  if (shape === 'Bool') return below(2) === 1;
  if (shape === 'String') {
    const value = text();
    strings.push(value);
    return value;
  }
  if (Array.isArray(shape)) {
    return Array.from({ length: below(16) }, () => sampleInput(shape[0], below, guide, nats, strings));
  }
  if (Array.isArray(shape.$enum)) return String(shape.$enum[below(shape.$enum.length)]);
  return Object.fromEntries(Object.entries(shape).map(
    ([key, field]) => [key, sampleInput(field as Shape, below, guide, nats, strings)],
  ));
}

function validate(value: Json): void {
  if (typeof value === 'number') assert(Number.isSafeInteger(value) && value >= 0);
  else if (typeof value === 'object') {
    assert(value !== null);
    for (const field of Object.values(value)) validate(field);
  }
}

async function withDeadline<T>(operation: Promise<T>, message: string): Promise<T> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    return await Promise.race([
      operation,
      new Promise<never>((_, reject) => {
        timer = setTimeout(() => reject(new Error(message)), TIMEOUT_MS);
      }),
    ]);
  } finally {
    clearTimeout(timer);
  }
}

class Oracle {
  private readonly child;
  private readonly reader;
  private readonly replies;
  private readonly exit;

  constructor(binary: string) {
    const child = spawn(binary, [], { stdio: ['pipe', 'pipe', 'inherit'] });
    this.child = child;
    this.reader = createInterface({ input: child.stdout });
    this.replies = this.reader[Symbol.asyncIterator]();
    this.exit = new Promise<number | null>((resolve) => {
      child.once('error', () => resolve(null));
      child.once('close', (code) => resolve(code));
    });
    // The write callback reports EPIPE for a request whose oracle has exited.
    child.stdin.on('error', () => {});
  }

  async query(input: string): Promise<Json> {
    // The oracle reads a literal U+FFFD as a sign of invalid UTF-8.
    const escaped = input.replaceAll('\uFFFD', '\\ufffd');
    const write = new Promise<void>((resolve, reject) => {
      this.child.stdin.write(`{"spec":"${SLUG}","input":${escaped}}\n`, (err) => {
        if (err) reject(err);
        else resolve();
      });
    });
    const [result] = await withDeadline(
      Promise.all([this.replies.next(), write]),
      `oracle timed out for ${input}`,
    );
    assert(!result.done, `missing oracle reply for ${input}`);
    const reply = JSON.parse(result.value) as Json;
    validate(reply);
    return reply;
  }

  async finish(): Promise<void> {
    this.child.stdin.end();
    const [eof, code] = await withDeadline(
      Promise.all([this.replies.next(), this.exit]),
      'oracle did not exit within 30 seconds of closing stdin',
    );
    assert(eof.done, 'unexpected oracle output after closing stdin');
    assert.equal(code, 0, 'oracle exited unsuccessfully');
  }

  async abort(): Promise<void> {
    this.child.stdin.destroy();
    this.reader.close();
    if (this.child.exitCode === null && this.child.signalCode === null) this.child.kill('SIGKILL');
    await withDeadline(this.exit, 'oracle did not terminate after cleanup').catch(() => {});
  }
}
// END GENERATED PARITY HARNESS

import { refundCents, type ReturnRequest } from '../src/refund.ts';

function evaluate(input: Json): Json {
  return { refundCents: refundCents(input as unknown as ReturnRequest) };
}

// BEGIN GENERATED PARITY TESTS
function canonicalize(value: Json): Json {
  if (Array.isArray(value)) return value.map(canonicalize);
  if (typeof value !== 'object') return value;
  return Object.fromEntries(
    Object.keys(value).sort().map(key => [key, canonicalize(value[key]!)]),
  );
}

/** `actual` as JSON, or as Node shows it when JSON hides how it differs from `expected`. */
function shown(actual: Json, expected: Json): string {
  let hidden = 'which is not JSON';
  try {
    if (JSON.stringify(canonicalize(actual)) !== JSON.stringify(canonicalize(expected))) {
      return String(JSON.stringify(actual));
    }
    hidden = 'evaluate must return plain objects and arrays, without undefined fields or -0';
  } catch {
    // A BigInt or a cycle has no JSON.
  }
  const all = { depth: null, maxArrayLength: null, maxStringLength: null };
  return `${inspect(actual, { ...all, breakLength: Infinity, compact: true })} (${hidden})`;
}

function assertParity(input: string, actual: Json, expected: Json): void {
  try {
    assert.deepEqual(actual, expected);
  } catch {
    throw new Error([
      `counterexample input: ${input}`,
      `expected: ${JSON.stringify(expected)}`,
      `actual: ${shown(actual, expected)}`,
    ].join('\n'));
  }
}

test('matches Lean oracle', async () => {
  const binary = process.env.BLUFFPROOF_ORACLE_BIN;
  if (!binary) return;
  const oracle = new Oracle(binary);
  const report = process.env.BLUFFPROOF_PARITY_REPORT;
  const run = process.env.BLUFFPROOF_PARITY_RUN;
  let comparisons = 0;
  function writeReport(row: { [key: string]: Json }): void {
    if (report) {
      const line = canonicalize({ spec: SLUG, harness: 'typescript', ...row });
      appendFileSync(report, JSON.stringify(line) + '\n');
    }
  }
  /** Compares evaluate with `expected`, and returns a message when they disagree. */
  function difference(raw: string, expected: Json, record: boolean): string | undefined {
    // evaluate gets its own copy, so a change it makes to its input cannot reach the comparison.
    const given = JSON.parse(raw) as Json;
    let actual: Json;
    try {
      actual = evaluate(given);
    } catch (error) {
      const cause = `threw ${String(error)}`;
      return `counterexample input: ${raw}\nexpected: ${JSON.stringify(expected)}\nactual: ${cause}`;
    }
    try {
      assertParity(raw, actual, expected);
    } catch (error) {
      let { message } = error as Error;
      const all = { depth: null, maxArrayLength: null, maxStringLength: null };
      if (inspect(given, all) !== inspect(JSON.parse(raw), all)) {
        message += '\nnote: evaluate changed the input it was given';
      }
      return message;
    }
    if (record) {
      writeReport({ input: JSON.parse(raw) as Json, actual });
      comparisons++;
    }
    return undefined;
  }
  /** Compares evaluate with the oracle, and returns a message when they disagree. */
  async function mismatch(input: Json, record = false): Promise<string | undefined> {
    const raw = JSON.stringify(input);
    return difference(raw, await oracle.query(raw), record);
  }
  /** Shrinks a failing input, hands it to `bluffproof verify` to save, and fails the test. */
  async function failParity(input: Json, seed: number): Promise<never> {
    let best = input;
    let message = await mismatch(best);
    assert(message, `evaluate gave two different results for input ${JSON.stringify(best)}`);
    let candidates = simpler(SCHEMA, best);
    for (let budget = 10_000; budget > 0; budget--) {
      const next = candidates.next();
      if (next.done) break;
      const found = await mismatch(next.value);
      if (found) {
        [best, message] = [next.value, found];
        candidates = simpler(SCHEMA, best);
      }
    }
    const failures = process.env.BLUFFPROOF_PARITY_FAILURES;
    if (failures) appendFileSync(failures, JSON.stringify({ spec: SLUG, input: best }) + '\n');
    const repeat = `seed: ${seed} (set BLUFFPROOF_PARITY_SEED=${seed} to repeat this run)`;
    throw new Error(`${message}\n${repeat}`);
  }
  try {
    // The last record says that every comparison was made, so code that ends the process early
    // cannot pass.
    if (run) writeReport({ run, event: 'started' });
    for (const [input, expected] of SCENARIOS) {
      const raw = JSON.stringify(input);
      assertParity(raw, await oracle.query(raw), expected);
      const message = difference(raw, expected, true);
      if (message) throw new Error(message);
    }
    const guide = loadInputGuide();
    const seed = freshParitySeed();
    for (const input of guide.inputs) {
      if (await mismatch(input, true)) await failParity(input, seed);
    }
    for (const start of [0, seed]) {
      for (let offset = 0; offset < 500; offset++) {
        const input = sampleInput(SCHEMA, randomBelow(start, offset), guide);
        if (await mismatch(input, true)) await failParity(input, seed);
      }
    }
    for (const input of INVALID_INPUTS) {
      const result = await oracle.query(input);
      if (typeof result !== 'object' || !('error' in result) ||
          typeof result.error !== 'string' || Object.keys(result).length !== 1) {
        assertParity(input, result, { error: '<wire rejection>' });
      }
    }
    await oracle.finish();
    if (run) writeReport({ run, event: 'finished', comparisons });
  } catch (error) {
    await oracle.abort();
    throw error;
  }
});
// END GENERATED PARITY TESTS
