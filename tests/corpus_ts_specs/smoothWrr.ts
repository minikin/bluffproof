import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type NodeWeight, type RouteRequest } from "../../ts/specs/smoothWrr.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"nodes":[{"nodeId":10,"weight":5},{"nodeId":20,"weight":1},{"nodeId":30,"weight":1}],"requests":[{"requestId":1},{"requestId":2},{"requestId":3},{"requestId":4},{"requestId":5},{"requestId":6},{"requestId":7}]}',
  '{"nodes":[{"nodeId":1,"weight":3},{"nodeId":2,"weight":0}],"requests":[{"requestId":1}]}',
  '{"nodes":[{"nodeId":101,"weight":9007199254740991},{"nodeId":102,"weight":9007199254740991}],"requests":[{"requestId":9}]}',
  '{"nodes":[],"requests":[{"requestId":1}]}',
];

export const invalidInputs: string[] = [
  '{"nodes":[],"requests":[],"extra":1}',
  '{"nodes":[{"nodeId":1,"weight":9007199254740992}],"requests":[]}',
  '{"nodes":[{"nodeId":1,"weight":-1}],"requests":[]}',
  '{"nodes":[{"nodeId":1,"weight":1.5}],"requests":[]}',
  '{"nodes":[{"nodeId":1e1,"weight":1}],"requests":[{"requestId":-0}]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 1, max: 20 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const nodeArb: fc.Arbitrary<NodeWeight> = fc.record({
  nodeId: safeUintArb,
  weight: fc.oneof(
    { weight: 1, arbitrary: fc.constant(0) },
    { weight: 6, arbitrary: fc.integer({ min: 1, max: 20 }) },
    { weight: 2, arbitrary: fc.constantFrom(MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  ),
});

const reqArb: fc.Arbitrary<RouteRequest> = fc.record({
  requestId: safeUintArb,
});

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    nodes: fc.array(nodeArb, { minLength: 0, maxLength: 6 }),
    requests: fc.array(reqArb, { minLength: 0, maxLength: 20 }),
  })
  .map((input) => JSON.stringify(input));
