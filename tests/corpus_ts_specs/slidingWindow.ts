import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type Config, type Request } from "../../ts/specs/slidingWindow.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"config":{"windowMs":7,"maxWeight":5},"requests":[{"timestampMs":2,"cost":3},{"timestampMs":9,"cost":2},{"timestampMs":10,"cost":3},{"timestampMs":25,"cost":5}]}',
  '{"config":{"windowMs":100,"maxWeight":10},"requests":[{"timestampMs":150,"cost":4},{"timestampMs":80,"cost":7},{"timestampMs":150,"cost":6}]}',
  '{"config":{"windowMs":9007199254740991,"maxWeight":9007199254740991},"requests":[{"timestampMs":1,"cost":9007199254740991},{"timestampMs":9007199254740991,"cost":1}]}',
  '{"config":{"windowMs":0,"maxWeight":4},"requests":[{"timestampMs":10,"cost":2},{"timestampMs":10,"cost":3},{"timestampMs":11,"cost":4}]}',
];

export const invalidInputs: string[] = [
  '{"config":{"windowMs":7,"maxWeight":5,"extra":1},"requests":[]}',
  '{"config":{"windowMs":9007199254740992,"maxWeight":5},"requests":[]}',
  '{"config":{"windowMs":7,"maxWeight":5},"requests":[{"timestampMs":2,"cost":-1}]}',
  '{"config":{"windowMs":7.5,"maxWeight":5},"requests":[]}',
  '{"config":{"windowMs":1e1,"maxWeight":5},"requests":[]}',
  '{"config":{"windowMs":-0,"maxWeight":5},"requests":[]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 3, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT) },
  { weight: 3, arbitrary: fc.integer({ min: 0, max: 128 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const configArb: fc.Arbitrary<Config> = fc.record({
  windowMs: fc.oneof(
    { weight: 1, arbitrary: fc.constantFrom(0, MAX_SAFE_INT) },
    { weight: 3, arbitrary: fc.integer({ min: 1, max: 500 }) },
    { weight: 1, arbitrary: safeUintArb },
  ),
  maxWeight: fc.oneof(
    { weight: 1, arbitrary: fc.constantFrom(0, MAX_SAFE_INT) },
    { weight: 3, arbitrary: fc.integer({ min: 0, max: 50 }) },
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
      .integer({ min: 0, max: 1000 })
      .map((delta) => ({ kind: "forward" as const, delta })),
  },
  {
    weight: 3,
    arbitrary: fc
      .integer({ min: 1, max: 500 })
      .map((delta) => ({ kind: "skew" as const, delta })),
  },
  {
    weight: 2,
    arbitrary: safeUintArb.map((ts) => ({ kind: "exact" as const, ts })),
  },
);

export const inputJsonArb: fc.Arbitrary<string> = configArb
  .chain((config) => {
    const nearMax = Math.min(MAX_SAFE_INT, config.maxWeight + 5);
    const stepArb = fc.record({
      cost: fc.oneof(
        { weight: 2, arbitrary: fc.constantFrom(0, 1) },
        { weight: 3, arbitrary: fc.integer({ min: 0, max: nearMax }) },
        { weight: 1, arbitrary: safeUintArb },
      ),
      timeOp: timeOpArb,
    });
    const reqsArb = fc.oneof(
      { weight: 1, arbitrary: fc.constant([] as Request[]) },
      {
        weight: 9,
        arbitrary: fc.tuple(fc.integer({ min: 0, max: 1000 }), fc.array(stepArb, { minLength: 1, maxLength: 24 })).map(([startMs, items]) => {
          let cursorMs = startMs;
          return items.map(({ cost, timeOp }) => {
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
        }),
      },
    );
    return reqsArb.map((requests) => ({ config, requests }));
  })
  .map((input) => JSON.stringify(input));
