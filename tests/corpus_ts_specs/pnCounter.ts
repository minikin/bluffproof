import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type PnOpKind, type PnState, type PnOp } from "../../ts/specs/pnCounter.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"initial":{"p":[5,1],"n":[2,8]},"operations":[]}',
  '{"initial":{"p":[2,0],"n":[1,0]},"operations":[{"op":"increment","replica":1,"delta":5,"peer":{"p":[],"n":[]}},{"op":"decrement","replica":0,"delta":9,"peer":{"p":[],"n":[]}},{"op":"decrement","replica":4,"delta":3,"peer":{"p":[],"n":[]}},{"op":"merge","replica":0,"delta":0,"peer":{"p":[1,7,2],"n":[3,1]}},{"op":"increment","replica":2,"delta":4,"peer":{"p":[],"n":[]}}]}',
  '{"initial":{"p":[],"n":[]},"operations":[{"op":"increment","replica":0,"delta":2,"peer":{"p":[],"n":[]}},{"op":"merge","replica":0,"delta":0,"peer":{"p":[1,3],"n":[5]}},{"op":"decrement","replica":0,"delta":2,"peer":{"p":[],"n":[]}}]}',
  '{"initial":{"p":[9007199254740990,4],"n":[10]},"operations":[{"op":"increment","replica":0,"delta":5,"peer":{"p":[],"n":[]}},{"op":"decrement","replica":0,"delta":2,"peer":{"p":[],"n":[]}}]}',
];

export const invalidInputs: string[] = [
  '{"initial":{"p":[1],"n":[0]},"operations":[],"extra":1}',
  '{"initial":{"p":[9007199254740992],"n":[0]},"operations":[]}',
  '{"initial":{"p":[1],"n":[0]},"operations":[{"op":"increment","replica":0,"delta":-1,"peer":{"p":[],"n":[]}}]}',
  '{"initial":{"p":[1.5],"n":[0]},"operations":[]}',
  '{"initial":{"p":[0],"n":[0]},"operations":[{"op":"merge","replica":1e1,"delta":-0,"peer":{"p":[],"n":[]}}]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 100 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const vecArb: fc.Arbitrary<number[]> = fc.array(safeUintArb, {
  minLength: 0,
  maxLength: 5,
});

const stateArb: fc.Arbitrary<PnState> = fc.record({
  p: vecArb,
  n: vecArb,
});

const opArb: fc.Arbitrary<PnOp> = fc.record({
  op: fc.constantFrom<PnOpKind>("increment", "decrement", "merge"),
  replica: fc.oneof(
    { weight: 4, arbitrary: fc.integer({ min: 0, max: 6 }) },
    { weight: 1, arbitrary: safeUintArb },
  ),
  delta: safeUintArb,
  peer: stateArb,
});

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    initial: stateArb,
    operations: fc.array(opArb, { minLength: 0, maxLength: 16 }),
  })
  .map((input) => JSON.stringify(input));
