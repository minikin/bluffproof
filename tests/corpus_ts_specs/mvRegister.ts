import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, MAX_REPLICAS, type RegisterOpKind, type Sibling, type RegisterOp } from "../../ts/specs/mvRegister.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"nodeCount":2,"initial":[],"operations":[{"kind":"write","replica":0,"value":10,"peer":[]},{"kind":"merge","replica":0,"value":0,"peer":[{"value":20,"versionClock":[0,1]}]},{"kind":"merge","replica":0,"value":0,"peer":[{"value":5,"versionClock":[1,0]},{"value":30,"versionClock":[1,1]}]},{"kind":"write","replica":1,"value":40,"peer":[]},{"kind":"write","replica":2,"value":99,"peer":[]}]}',
  '{"nodeCount":2,"initial":[{"value":25,"versionClock":[1,2,99]},{"value":15,"versionClock":[1]},{"value":15,"versionClock":[1,2]}],"operations":[]}',
  '{"nodeCount":1,"initial":[{"value":7,"versionClock":[9007199254740991]}],"operations":[{"kind":"write","replica":0,"value":8,"peer":[]}]}',
  '{"nodeCount":100,"initial":[{"value":3,"versionClock":[1,2]}],"operations":[{"kind":"write","replica":0,"value":9,"peer":[]}]}',
];

export const invalidInputs: string[] = [
  '{"nodeCount":2,"initial":[],"operations":[],"extra":1}',
  '{"nodeCount":2,"initial":[{"value":9007199254740992,"versionClock":[0,0]}],"operations":[]}',
  '{"nodeCount":2,"initial":[],"operations":[{"kind":"write","replica":-1,"value":1,"peer":[]}]}',
  '{"nodeCount":1.5,"initial":[],"operations":[]}',
  '{"nodeCount":2,"initial":[{"value":1,"versionClock":[1e1,-0]}],"operations":[]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 5, arbitrary: fc.integer({ min: 0, max: 20 }) },
  { weight: 1, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const siblingArb: fc.Arbitrary<Sibling> = fc.record({
  value: safeUintArb,
  versionClock: fc.array(safeUintArb, { minLength: 0, maxLength: 5 }),
});

const opArb: fc.Arbitrary<RegisterOp> = fc.record({
  kind: fc.constantFrom<RegisterOpKind>("write", "merge"),
  replica: fc.oneof(
    { weight: 4, arbitrary: fc.integer({ min: 0, max: 5 }) },
    { weight: 1, arbitrary: safeUintArb },
  ),
  value: safeUintArb,
  peer: fc.array(siblingArb, { minLength: 0, maxLength: 4 }),
});

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    nodeCount: fc.oneof(
      { weight: 1, arbitrary: fc.constantFrom(0, MAX_REPLICAS, MAX_SAFE_INT) },
      { weight: 5, arbitrary: fc.integer({ min: 1, max: 5 }) },
    ),
    initial: fc.array(siblingArb, { minLength: 0, maxLength: 4 }),
    operations: fc.array(opArb, { minLength: 0, maxLength: 12 }),
  })
  .map((input) => JSON.stringify(input));
