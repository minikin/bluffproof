import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type VNode } from "../../ts/specs/consistentHash.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"vnodes":[{"hash":10,"nodeId":2},{"hash":25,"nodeId":1},{"hash":40,"nodeId":2},{"hash":70,"nodeId":3}],"keyHash":30,"replicationFactor":3}',
  '{"vnodes":[{"hash":5,"nodeId":10},{"hash":15,"nodeId":10},{"hash":30,"nodeId":20}],"keyHash":99,"replicationFactor":5}',
  '{"vnodes":[],"keyHash":42,"replicationFactor":3}',
  '{"vnodes":[{"hash":100,"nodeId":7},{"hash":9007199254740991,"nodeId":9}],"keyHash":9007199254740991,"replicationFactor":0}',
];

export const invalidInputs: string[] = [
  '{"vnodes":[],"keyHash":0,"replicationFactor":1,"extra":1}',
  '{"vnodes":[{"hash":9007199254740992,"nodeId":1}],"keyHash":0,"replicationFactor":1}',
  '{"vnodes":[{"hash":10,"nodeId":-1}],"keyHash":0,"replicationFactor":1}',
  '{"vnodes":[{"hash":10.5,"nodeId":1}],"keyHash":0,"replicationFactor":1}',
  '{"vnodes":[],"keyHash":1e1,"replicationFactor":-0}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 200 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const nodeIdArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 5 }) },
  { weight: 1, arbitrary: safeUintArb },
);

const vnodeArb: fc.Arbitrary<VNode> = fc.record({
  hash: safeUintArb,
  nodeId: nodeIdArb,
});

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    vnodes: fc.array(vnodeArb, { minLength: 0, maxLength: 16 }),
    sortInput: fc.boolean(),
    keyHash: safeUintArb,
    replicationFactor: fc.oneof(
      { weight: 1, arbitrary: fc.constant(0) },
      { weight: 4, arbitrary: fc.integer({ min: 1, max: 8 }) },
      { weight: 1, arbitrary: safeUintArb },
    ),
  })
  .map(({ vnodes, sortInput, keyHash, replicationFactor }) => {
    const arranged = sortInput
      ? [...vnodes].sort((a, b) => (a.hash < b.hash ? -1 : a.hash > b.hash ? 1 : 0))
      : vnodes;
    return JSON.stringify({
      vnodes: arranged,
      keyHash,
      replicationFactor,
    });
  });
