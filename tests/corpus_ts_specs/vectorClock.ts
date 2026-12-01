import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type OpKind } from "../../ts/specs/vectorClock.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"initialClocks":[[0,0,0],[0,0,0],[0,0,0]],"operations":[{"kind":"tick","nodeA":0,"nodeB":0},{"kind":"tick","nodeA":1,"nodeB":0},{"kind":"compare","nodeA":0,"nodeB":1},{"kind":"merge","nodeA":2,"nodeB":0},{"kind":"compare","nodeA":2,"nodeB":0},{"kind":"compare","nodeA":2,"nodeB":2},{"kind":"merge","nodeA":2,"nodeB":1},{"kind":"tick","nodeA":2,"nodeB":0},{"kind":"compare","nodeA":0,"nodeB":2},{"kind":"compare","nodeA":1,"nodeB":2},{"kind":"tick","nodeA":2,"nodeB":0},{"kind":"compare","nodeA":0,"nodeB":2}]}',
  '{"initialClocks":[[9007199254740991,2,99],[1]],"operations":[{"kind":"tick","nodeA":0,"nodeB":0},{"kind":"tick","nodeA":5,"nodeB":0},{"kind":"merge","nodeA":1,"nodeB":0},{"kind":"tick","nodeA":1,"nodeB":0},{"kind":"compare","nodeA":1,"nodeB":0}]}',
  '{"initialClocks":[],"operations":[{"kind":"tick","nodeA":0,"nodeB":0},{"kind":"merge","nodeA":0,"nodeB":0},{"kind":"compare","nodeA":0,"nodeB":0}]}',
  '{"initialClocks":[[2,5],[7,1]],"operations":[{"kind":"compare","nodeA":0,"nodeB":1},{"kind":"merge","nodeA":0,"nodeB":1},{"kind":"compare","nodeA":0,"nodeB":1},{"kind":"compare","nodeA":1,"nodeB":0}]}',
];

export const invalidInputs: string[] = [
  '{"initialClocks":[[0]],"operations":[],"extra":1}',
  '{"initialClocks":[[9007199254740992]],"operations":[]}',
  '{"initialClocks":[[-1]],"operations":[]}',
  '{"initialClocks":[[1.5]],"operations":[]}',
  '{"initialClocks":[[1e1]],"operations":[]}',
  '{"initialClocks":[[-0]],"operations":[]}',
  '{"initialClocks":[[0]],"operations":[{"kind":"tick","nodeA":0,"nodeB":0,"extra":1}]}',
];

const safeClockValArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 32 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const opKindArb: fc.Arbitrary<OpKind> = fc.constantFrom("tick", "merge", "compare");

export const inputJsonArb: fc.Arbitrary<string> = fc
  .integer({ min: 0, max: 5 })
  .chain((nodeCount) => {
    const rowArb = fc.oneof(
      { weight: 4, arbitrary: fc.array(safeClockValArb, { minLength: nodeCount, maxLength: nodeCount }) },
      { weight: 1, arbitrary: fc.array(safeClockValArb, { minLength: 0, maxLength: nodeCount + 2 }) },
    );
    const clocksArb = fc.array(rowArb, { minLength: nodeCount, maxLength: nodeCount });
    const nodeIdxArb =
      nodeCount === 0
        ? fc.integer({ min: 0, max: 2 })
        : fc.oneof(
            { weight: 5, arbitrary: fc.integer({ min: 0, max: nodeCount - 1 }) },
            { weight: 1, arbitrary: fc.integer({ min: nodeCount, max: nodeCount + 2 }) },
          );
    const opArb = fc.record({
      kind: opKindArb,
      nodeA: nodeIdxArb,
      nodeB: nodeIdxArb,
    });
    const opsArb = fc.array(opArb, { minLength: 0, maxLength: 16 });
    return fc
      .record({ initialClocks: clocksArb, operations: opsArb })
      .map((input) => JSON.stringify(input));
  });
