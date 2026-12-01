import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type Config, type Op } from "../../ts/specs/leakyBucket.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"config":{"capacity":10,"leakPerMs":3,"initialTimeMs":100},"ops":[{"id":1,"timestampMs":100,"amount":7},{"id":2,"timestampMs":102,"amount":5},{"id":3,"timestampMs":102,"amount":6},{"id":4,"timestampMs":95,"amount":3}]}',
  '{"config":{"capacity":0,"leakPerMs":9007199254740991,"initialTimeMs":10},"ops":[{"id":1,"timestampMs":9007199254740991,"amount":0},{"id":2,"timestampMs":9007199254740991,"amount":1}]}',
  '{"config":{"capacity":15,"leakPerMs":4,"initialTimeMs":50},"ops":[{"id":10,"timestampMs":51,"amount":11},{"id":11,"timestampMs":56,"amount":5},{"id":12,"timestampMs":58,"amount":16}]}',
  '{"config":{"capacity":0,"leakPerMs":0,"initialTimeMs":9007199254740991},"ops":[]}',
];

export const invalidInputs: string[] = [
  '{"config":{"capacity":10,"leakPerMs":3,"initialTimeMs":100,"extra":1},"ops":[]}',
  '{"config":{"capacity":9007199254740992,"leakPerMs":3,"initialTimeMs":100},"ops":[]}',
  '{"config":{"capacity":10,"leakPerMs":3,"initialTimeMs":100},"ops":[{"id":1,"timestampMs":100,"amount":-1}]}',
  '{"config":{"capacity":10,"leakPerMs":1.5,"initialTimeMs":100},"ops":[]}',
  '{"config":{"capacity":10,"leakPerMs":1e1,"initialTimeMs":100},"ops":[]}',
  '{"config":{"capacity":10,"leakPerMs":-0,"initialTimeMs":100},"ops":[]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 3, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT) },
  { weight: 3, arbitrary: fc.integer({ min: 0, max: 128 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const configArb: fc.Arbitrary<Config> = fc.record({
  capacity: safeUintArb,
  leakPerMs: safeUintArb,
  initialTimeMs: safeUintArb,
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

export const inputJsonArb: fc.Arbitrary<string> = configArb
  .chain((config) => {
    const nearCap = Math.min(MAX_SAFE_INT, config.capacity + 10);
    const stepArb = fc.record({
      id: fc.oneof(fc.integer({ min: 0, max: 5 }), safeUintArb),
      amount: fc.oneof(
        fc.constantFrom(0, 1, config.capacity),
        fc.integer({ min: 0, max: nearCap }),
        safeUintArb,
      ),
      timeOp: timeOpArb,
    });
    const opsArb = fc.oneof(
      { weight: 1, arbitrary: fc.constant([] as Op[]) },
      {
        weight: 9,
        arbitrary: fc.array(stepArb, { minLength: 1, maxLength: 24 }).map((items) => {
          let highestMs = config.initialTimeMs;
          return items.map(({ id, amount, timeOp }) => {
            let timestampMs: number;
            if (timeOp.kind === "same") {
              timestampMs = highestMs;
            } else if (timeOp.kind === "forward") {
              highestMs = Math.min(MAX_SAFE_INT, highestMs + timeOp.delta);
              timestampMs = highestMs;
            } else if (timeOp.kind === "skew") {
              timestampMs = Math.max(0, highestMs - timeOp.delta);
            } else {
              if (timeOp.ts > highestMs) {
                highestMs = timeOp.ts;
              }
              timestampMs = timeOp.ts;
            }
            return { id, timestampMs, amount };
          });
        }),
      },
    );
    return opsArb.map((ops) => ({ config, ops }));
  })
  .map((input) => JSON.stringify(input));
