import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type SetOpKind, type TwoPhaseState, type SetOp } from "../../ts/specs/twoPhaseSet.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"initial":{"addSet":[5,2,5,1],"removeSet":[2,9]},"operations":[]}',
  '{"initial":{"addSet":[10],"removeSet":[]},"operations":[{"op":"add","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"lookup","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"remove","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"add","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"lookup","element":20,"peer":{"addSet":[],"removeSet":[]}},{"op":"merge","element":20,"peer":{"addSet":[20,30],"removeSet":[10]}},{"op":"lookup","element":30,"peer":{"addSet":[],"removeSet":[]}}]}',
  '{"initial":{"addSet":[],"removeSet":[]},"operations":[{"op":"remove","element":7,"peer":{"addSet":[],"removeSet":[]}},{"op":"add","element":7,"peer":{"addSet":[],"removeSet":[]}},{"op":"lookup","element":7,"peer":{"addSet":[],"removeSet":[]}},{"op":"add","element":3,"peer":{"addSet":[],"removeSet":[]}}]}',
  '{"initial":{"addSet":[9007199254740991,0],"removeSet":[]},"operations":[{"op":"lookup","element":9007199254740991,"peer":{"addSet":[],"removeSet":[]}},{"op":"merge","element":9007199254740991,"peer":{"addSet":[1],"removeSet":[9007199254740991]}},{"op":"lookup","element":9007199254740991,"peer":{"addSet":[],"removeSet":[]}}]}',
];

export const invalidInputs: string[] = [
  '{"initial":{"addSet":[1],"removeSet":[]},"operations":[],"extra":1}',
  '{"initial":{"addSet":[9007199254740992],"removeSet":[]},"operations":[]}',
  '{"initial":{"addSet":[1],"removeSet":[]},"operations":[{"op":"add","element":-1,"peer":{"addSet":[],"removeSet":[]}}]}',
  '{"initial":{"addSet":[1.5],"removeSet":[]},"operations":[]}',
  '{"initial":{"addSet":[0],"removeSet":[]},"operations":[{"op":"lookup","element":1e1,"peer":{"addSet":[],"removeSet":[-0]}}]}',
];

const elemArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT) },
  { weight: 5, arbitrary: fc.integer({ min: 0, max: 15 }) },
  { weight: 1, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const setArrArb: fc.Arbitrary<number[]> = fc.array(elemArb, {
  minLength: 0,
  maxLength: 5,
});

const stateArb: fc.Arbitrary<TwoPhaseState> = fc.record({
  addSet: setArrArb,
  removeSet: setArrArb,
});

const opArb: fc.Arbitrary<SetOp> = fc.record({
  op: fc.constantFrom<SetOpKind>("add", "remove", "lookup", "merge"),
  element: elemArb,
  peer: stateArb,
});

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    initial: stateArb,
    operations: fc.array(opArb, { minLength: 0, maxLength: 18 }),
  })
  .map((input) => JSON.stringify(input));
