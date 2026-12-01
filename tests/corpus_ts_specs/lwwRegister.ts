import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type LwwOpKind, type LwwOp } from "../../ts/specs/lwwRegister.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"initial":{"value":7,"timestamp":3,"nodeId":2},"operations":[]}',
  '{"initial":{"value":10,"timestamp":5,"nodeId":2},"operations":[{"op":"write","value":20,"timestamp":4,"nodeId":9},{"op":"write","value":30,"timestamp":5,"nodeId":1},{"op":"merge","value":40,"timestamp":5,"nodeId":4},{"op":"write","value":50,"timestamp":5,"nodeId":4},{"op":"merge","value":15,"timestamp":8,"nodeId":0}]}',
  '{"initial":{"value":100,"timestamp":1,"nodeId":3},"operations":[{"op":"merge","value":99,"timestamp":1,"nodeId":3},{"op":"write","value":100,"timestamp":1,"nodeId":3},{"op":"write","value":0,"timestamp":2,"nodeId":0}]}',
  '{"initial":{"value":0,"timestamp":9007199254740990,"nodeId":1},"operations":[{"op":"write","value":9007199254740991,"timestamp":9007199254740990,"nodeId":5},{"op":"merge","value":42,"timestamp":9007199254740991,"nodeId":0},{"op":"write","value":99,"timestamp":9007199254740991,"nodeId":0}]}',
];

export const invalidInputs: string[] = [
  '{"initial":{"value":1,"timestamp":0,"nodeId":0},"operations":[],"extra":1}',
  '{"initial":{"value":9007199254740992,"timestamp":0,"nodeId":0},"operations":[]}',
  '{"initial":{"value":1,"timestamp":0,"nodeId":0},"operations":[{"op":"write","value":1,"timestamp":-1,"nodeId":0}]}',
  '{"initial":{"value":1.5,"timestamp":0,"nodeId":0},"operations":[]}',
  '{"initial":{"value":0,"timestamp":0,"nodeId":0},"operations":[{"op":"merge","value":1,"timestamp":1e1,"nodeId":-0}]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 100 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const smallOrSafeArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 12 }) },
  { weight: 2, arbitrary: safeUintArb },
);

const opArb: fc.Arbitrary<LwwOp> = fc.record({
  op: fc.constantFrom<LwwOpKind>("write", "merge"),
  value: safeUintArb,
  timestamp: smallOrSafeArb,
  nodeId: smallOrSafeArb,
});

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    initial: fc.record({
      value: safeUintArb,
      timestamp: smallOrSafeArb,
      nodeId: smallOrSafeArb,
    }),
    operations: fc.array(opArb, { minLength: 0, maxLength: 24 }),
  })
  .map((input) => JSON.stringify(input));
