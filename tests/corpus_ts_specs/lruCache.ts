import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type CacheOpKind, type CacheOp } from "../../ts/specs/lruCache.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"capacity":2,"ops":[{"kind":"put","key":1,"value":10},{"kind":"put","key":2,"value":20},{"kind":"get","key":1,"value":999},{"kind":"put","key":3,"value":30},{"kind":"get","key":2,"value":0},{"kind":"put","key":1,"value":99},{"kind":"get","key":1,"value":0}]}',
  '{"capacity":0,"ops":[{"kind":"put","key":7,"value":42},{"kind":"get","key":7,"value":0}]}',
  '{"capacity":9007199254740991,"ops":[{"kind":"put","key":42,"value":0},{"kind":"get","key":42,"value":5}]}',
  '{"capacity":1,"ops":[{"kind":"put","key":5,"value":1},{"kind":"put","key":5,"value":2},{"kind":"put","key":6,"value":3},{"kind":"get","key":5,"value":0}]}',
];

export const invalidInputs: string[] = [
  '{"capacity":2,"ops":[],"extra":1}',
  '{"capacity":9007199254740992,"ops":[]}',
  '{"capacity":2,"ops":[{"kind":"put","key":-1,"value":1}]}',
  '{"capacity":1.5,"ops":[]}',
  '{"capacity":2,"ops":[{"kind":"get","key":1e1,"value":-0}]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT) },
  { weight: 5, arbitrary: fc.integer({ min: 0, max: 12 }) },
  { weight: 1, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const opArb: fc.Arbitrary<CacheOp> = fc.record({
  kind: fc.constantFrom<CacheOpKind>("get", "put"),
  key: fc.oneof(
    { weight: 4, arbitrary: fc.integer({ min: 0, max: 7 }) },
    { weight: 1, arbitrary: safeUintArb },
  ),
  value: safeUintArb,
});

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    capacity: fc.oneof(
      { weight: 1, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT) },
      { weight: 5, arbitrary: fc.integer({ min: 1, max: 6 }) },
    ),
    ops: fc.array(opArb, { minLength: 0, maxLength: 24 }),
  })
  .map((input) => JSON.stringify(input));
