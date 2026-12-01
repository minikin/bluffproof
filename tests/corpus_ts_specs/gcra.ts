import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type Config, type Request } from "../../ts/specs/gcra.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"config":{"emissionInterval":7,"delayTolerance":11},"requests":[{"timestampMs":100,"cost":3},{"timestampMs":110,"cost":1},{"timestampMs":116,"cost":1},{"timestampMs":117,"cost":0},{"timestampMs":140,"cost":2}]}',
  '{"config":{"emissionInterval":9007199254740991,"delayTolerance":5},"requests":[{"timestampMs":10,"cost":2},{"timestampMs":9007199254740991,"cost":1}]}',
  '{"config":{"emissionInterval":0,"delayTolerance":3},"requests":[{"timestampMs":50,"cost":99},{"timestampMs":40,"cost":5}]}',
  '{"config":{"emissionInterval":9007199254740991,"delayTolerance":0},"requests":[]}',
];

export const invalidInputs: string[] = [
  '{"config":{"emissionInterval":7,"delayTolerance":11,"extra":1},"requests":[]}',
  '{"config":{"emissionInterval":9007199254740992,"delayTolerance":11},"requests":[]}',
  '{"config":{"emissionInterval":7,"delayTolerance":11},"requests":[{"timestampMs":100,"cost":-1}]}',
  '{"config":{"emissionInterval":1.5,"delayTolerance":11},"requests":[]}',
  '{"config":{"emissionInterval":1e1,"delayTolerance":11},"requests":[]}',
  '{"config":{"emissionInterval":-0,"delayTolerance":11},"requests":[]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 3, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT) },
  { weight: 3, arbitrary: fc.integer({ min: 0, max: 128 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const configArb: fc.Arbitrary<Config> = fc.record({
  emissionInterval: fc.oneof(
    { weight: 1, arbitrary: fc.constantFrom(0, MAX_SAFE_INT) },
    { weight: 3, arbitrary: fc.integer({ min: 0, max: 64 }) },
    { weight: 1, arbitrary: safeUintArb },
  ),
  delayTolerance: fc.oneof(
    { weight: 1, arbitrary: fc.constantFrom(0, MAX_SAFE_INT) },
    { weight: 3, arbitrary: fc.integer({ min: 0, max: 256 }) },
    { weight: 1, arbitrary: safeUintArb },
  ),
});

type TimeOp =
  | { kind: "same" }
  | { kind: "forward"; delta: number }
  | { kind: "skew"; delta: number }
  | { kind: "exact"; ts: number };

const timeOpArb: fc.Arbitrary<TimeOp> = fc.oneof(
  { weight: 2, arbitrary: fc.constant({ kind: "same" as const }) },
  {
    weight: 4,
    arbitrary: fc
      .integer({ min: 1, max: 100 })
      .map((delta) => ({ kind: "forward" as const, delta })),
  },
  {
    weight: 3,
    arbitrary: fc
      .integer({ min: 1, max: 100 })
      .map((delta) => ({ kind: "skew" as const, delta })),
  },
  {
    weight: 2,
    arbitrary: safeUintArb.map((ts) => ({ kind: "exact" as const, ts })),
  },
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .tuple(
    configArb,
    fc.integer({ min: 0, max: 1000 }),
    fc.oneof(
      { weight: 1, arbitrary: fc.constant([] as { cost: number; timeOp: TimeOp }[]) },
      {
        weight: 9,
        arbitrary: fc.array(
          fc.record({
            cost: fc.oneof(
              { weight: 2, arbitrary: fc.constantFrom(0, 1) },
              { weight: 3, arbitrary: fc.integer({ min: 0, max: 16 }) },
              { weight: 1, arbitrary: safeUintArb },
            ),
            timeOp: timeOpArb,
          }),
          { minLength: 1, maxLength: 24 },
        ),
      },
    ),
  )
  .map(([config, startMs, items]) => {
    let cursorMs = startMs;
    const requests: Request[] = items.map(({ cost, timeOp }) => {
      let timestampMs: number;
      if (timeOp.kind === "same") {
        timestampMs = cursorMs;
      } else if (timeOp.kind === "forward") {
        cursorMs = Math.min(MAX_SAFE_INT, cursorMs + timeOp.delta);
        timestampMs = cursorMs;
      } else if (timeOp.kind === "skew") {
        timestampMs = Math.max(0, cursorMs - timeOp.delta);
      } else {
        if (timeOp.ts > cursorMs) {
          cursorMs = timeOp.ts;
        }
        timestampMs = timeOp.ts;
      }
      return { timestampMs, cost };
    });
    return JSON.stringify({ config, requests });
  });
