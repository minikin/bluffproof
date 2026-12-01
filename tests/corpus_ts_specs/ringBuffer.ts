import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type OpKind, type RingOp } from "../../ts/specs/ringBuffer.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"capacity":3,"ops":[{"kind":"push","value":10},{"kind":"push","value":20},{"kind":"push","value":30},{"kind":"push","value":40},{"kind":"pushOverwrite","value":50},{"kind":"pop","value":0},{"kind":"pop","value":0},{"kind":"pop","value":0},{"kind":"pop","value":0}]}',
  '{"capacity":0,"ops":[{"kind":"push","value":1},{"kind":"pushOverwrite","value":2},{"kind":"pop","value":0}]}',
  '{"capacity":2,"ops":[{"kind":"pushOverwrite","value":7},{"kind":"pushOverwrite","value":8},{"kind":"pushOverwrite","value":9},{"kind":"pop","value":0}]}',
  '{"capacity":9007199254740991,"ops":[{"kind":"push","value":9007199254740991},{"kind":"pushOverwrite","value":42},{"kind":"pop","value":0}]}',
];

export const invalidInputs: string[] = [
  '{"capacity":2,"ops":[],"extra":1}',
  '{"capacity":9007199254740992,"ops":[]}',
  '{"capacity":2,"ops":[{"kind":"push","value":-1}]}',
  '{"capacity":2.5,"ops":[]}',
  '{"capacity":1e1,"ops":[{"kind":"pop","value":-0}]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 200 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const opArb: fc.Arbitrary<RingOp> = fc.record({
  kind: fc.constantFrom<OpKind>("push", "pushOverwrite", "pop"),
  value: safeUintArb,
});

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    capacity: fc.oneof(
      { weight: 1, arbitrary: fc.constant(0) },
      { weight: 5, arbitrary: fc.integer({ min: 1, max: 6 }) },
      { weight: 1, arbitrary: fc.constant(MAX_SAFE_INT) },
      { weight: 1, arbitrary: safeUintArb },
    ),
    ops: fc.array(opArb, { minLength: 0, maxLength: 24 }),
  })
  .map((input) => JSON.stringify(input));
