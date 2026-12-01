import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type OpKind, type CacheOp } from "../../ts/specs/lfuCache.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"capacity":3,"ops":[]}',
  '{"capacity":2,"ops":[{"kind":"put","key":1,"value":10},{"kind":"put","key":2,"value":20},{"kind":"get","key":1,"value":0},{"kind":"put","key":3,"value":30},{"kind":"get","key":2,"value":0},{"kind":"put","key":3,"value":35},{"kind":"put","key":4,"value":40}]}',
  '{"capacity":0,"ops":[{"kind":"put","key":7,"value":99},{"kind":"get","key":7,"value":0}]}',
  '{"capacity":1,"ops":[{"kind":"put","key":9007199254740991,"value":9007199254740990},{"kind":"get","key":9007199254740991,"value":0},{"kind":"put","key":5,"value":12}]}',
];

export const invalidInputs: string[] = [
  '{"capacity":2,"ops":[],"extra":1}',
  '{"capacity":9007199254740992,"ops":[]}',
  '{"capacity":1,"ops":[{"kind":"put","key":-1,"value":5}]}',
  '{"capacity":1.5,"ops":[]}',
  '{"capacity":1,"ops":[{"kind":"get","key":1e1,"value":-0}]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 12 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const opArb: fc.Arbitrary<CacheOp> = fc.record({
  kind: fc.constantFrom<OpKind>("get", "put"),
  key: fc.oneof(
    { weight: 5, arbitrary: fc.integer({ min: 0, max: 7 }) },
    { weight: 1, arbitrary: safeUintArb },
  ),
  value: safeUintArb,
});

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    capacity: fc.oneof(
      { weight: 1, arbitrary: fc.constant(0) },
      { weight: 5, arbitrary: fc.integer({ min: 1, max: 5 }) },
      { weight: 1, arbitrary: safeUintArb },
    ),
    ops: fc.array(opArb, { minLength: 0, maxLength: 24 }),
  })
  .map((input) => JSON.stringify(input));
