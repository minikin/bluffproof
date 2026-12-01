import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type CounterOpKind, type CounterOp } from "../../ts/specs/gCounter.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"initial":[2,5,1],"operations":[]}',
  '{"initial":[1,0,2],"operations":[{"op":"increment","replica":1,"delta":4,"peer":[]},{"op":"increment","replica":5,"delta":3,"peer":[]},{"op":"merge","replica":0,"delta":0,"peer":[0,7,1]},{"op":"merge","replica":0,"delta":0,"peer":[3,2,2,5]},{"op":"increment","replica":3,"delta":2,"peer":[]}]}',
  '{"initial":[],"operations":[{"op":"increment","replica":0,"delta":2,"peer":[]},{"op":"merge","replica":0,"delta":0,"peer":[4,1]},{"op":"increment","replica":0,"delta":0,"peer":[]}]}',
  '{"initial":[9007199254740990,5],"operations":[{"op":"increment","replica":0,"delta":10,"peer":[]},{"op":"merge","replica":0,"delta":0,"peer":[1,100]}]}',
];

export const invalidInputs: string[] = [
  '{"initial":[1],"operations":[],"extra":1}',
  '{"initial":[9007199254740992],"operations":[]}',
  '{"initial":[1],"operations":[{"op":"increment","replica":0,"delta":-1,"peer":[]}]}',
  '{"initial":[1.5],"operations":[]}',
  '{"initial":[0],"operations":[{"op":"merge","replica":1e1,"delta":-0,"peer":[]}]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 100 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const vecArb: fc.Arbitrary<number[]> = fc.array(safeUintArb, {
  minLength: 0,
  maxLength: 6,
});

const opArb: fc.Arbitrary<CounterOp> = fc.record({
  op: fc.constantFrom<CounterOpKind>("increment", "merge"),
  replica: fc.oneof(
    { weight: 4, arbitrary: fc.integer({ min: 0, max: 7 }) },
    { weight: 1, arbitrary: safeUintArb },
  ),
  delta: safeUintArb,
  peer: vecArb,
});

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    initial: vecArb,
    operations: fc.array(opArb, { minLength: 0, maxLength: 20 }),
  })
  .map((input) => JSON.stringify(input));
