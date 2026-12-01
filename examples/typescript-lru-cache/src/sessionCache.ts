import { LRUCache } from "lru-cache";

export type OpKind = "set" | "get" | "peek" | "delete";

export interface CacheOp {
  kind: OpKind;
  key: number;
  value: number;
}

export interface CacheEntry {
  key: number;
  value: number;
}

export interface StepResult {
  found: number | null;
  deleted: boolean;
}

export interface SpecInput {
  capacity: number;
  ops: CacheOp[];
}

export interface SpecOutput {
  steps: StepResult[];
  entries: CacheEntry[];
}

function assertSafeNonNegInt(field: string, value: number): void {
  if (!Number.isSafeInteger(value) || value < 0) {
    throw new RangeError(
      `${field} must be a safe integer in 0 .. ${Number.MAX_SAFE_INTEGER}, got ${String(value)}`
    );
  }
}

function validateInput(input: SpecInput): void {
  assertSafeNonNegInt("capacity", input.capacity);
  if (input.capacity < 1) {
    throw new RangeError(`capacity must be at least 1, got ${String(input.capacity)}`);
  }
  if (!Array.isArray(input.ops)) {
    throw new TypeError("ops must be an array");
  }
  for (let i = 0; i < input.ops.length; i += 1) {
    const op = input.ops[i];
    assertSafeNonNegInt(`ops[${i}].key`, op.key);
    assertSafeNonNegInt(`ops[${i}].value`, op.value);
    if (
      op.kind !== "set" &&
      op.kind !== "get" &&
      op.kind !== "peek" &&
      op.kind !== "delete"
    ) {
      throw new TypeError(`ops[${i}].kind is invalid: ${String(op.kind)}`);
    }
  }
}

export function evaluateSessionCache(input: SpecInput): SpecOutput {
  validateInput(input);

  const cache = new LRUCache<number, number>({ max: input.capacity });
  const steps: StepResult[] = [];

  for (const op of input.ops) {
    switch (op.kind) {
      case "set":
        cache.set(op.key, op.value);
        steps.push({ found: null, deleted: false });
        break;
      case "get": {
        const value = cache.get(op.key);
        steps.push({ found: value === undefined ? null : value, deleted: false });
        break;
      }
      case "peek": {
        const value = cache.peek(op.key);
        steps.push({ found: value === undefined ? null : value, deleted: false });
        break;
      }
      case "delete": {
        const deleted = cache.delete(op.key);
        steps.push({ found: null, deleted });
        break;
      }
    }
  }

  const entries: CacheEntry[] = [];
  for (const [key, value] of cache.entries()) {
    entries.push({ key, value });
  }

  return { steps, entries };
}
