import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, MAX_REL_TS, MAX_WORKER_ID, MAX_SEQ_CAP, type Config, type AllocRequest } from "../../ts/specs/snowflakeId.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"config":{"epochMs":1000,"workerId":5,"initialTimeMs":1010,"maxSeq":2},"requests":[{"requestId":1,"timestampMs":1010},{"requestId":2,"timestampMs":1010},{"requestId":3,"timestampMs":1010},{"requestId":4,"timestampMs":1005},{"requestId":5,"timestampMs":1015}]}',
  '{"config":{"epochMs":500,"workerId":300,"initialTimeMs":400,"maxSeq":0},"requests":[{"requestId":10,"timestampMs":450},{"requestId":11,"timestampMs":450}]}',
  '{"config":{"epochMs":0,"workerId":1,"initialTimeMs":34359738367,"maxSeq":1},"requests":[{"requestId":1,"timestampMs":34359738367},{"requestId":2,"timestampMs":34359738367},{"requestId":3,"timestampMs":34359738367}]}',
  '{"config":{"epochMs":9007199254740991,"workerId":9007199254740991,"initialTimeMs":0,"maxSeq":9007199254740991},"requests":[]}',
];

export const invalidInputs: string[] = [
  '{"config":{"epochMs":0,"workerId":1,"initialTimeMs":0,"maxSeq":1,"extra":1},"requests":[]}',
  '{"config":{"epochMs":0,"workerId":1,"initialTimeMs":9007199254740992,"maxSeq":1},"requests":[]}',
  '{"config":{"epochMs":0,"workerId":1,"initialTimeMs":0,"maxSeq":1},"requests":[{"requestId":1,"timestampMs":-1}]}',
  '{"config":{"epochMs":0,"workerId":1,"initialTimeMs":1.5,"maxSeq":1},"requests":[]}',
  '{"config":{"epochMs":1e1,"workerId":-0,"initialTimeMs":0,"maxSeq":1},"requests":[]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_REL_TS, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 5_000 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const configArb: fc.Arbitrary<Config> = fc.record({
  epochMs: fc.oneof(
    { weight: 4, arbitrary: fc.integer({ min: 0, max: 5_000 }) },
    { weight: 2, arbitrary: safeUintArb },
  ),
  workerId: fc.oneof(
    { weight: 4, arbitrary: fc.integer({ min: 0, max: 300 }) },
    { weight: 1, arbitrary: fc.constantFrom(0, MAX_WORKER_ID, MAX_SAFE_INT) },
  ),
  initialTimeMs: safeUintArb,
  maxSeq: fc.oneof(
    { weight: 4, arbitrary: fc.integer({ min: 0, max: 5 }) },
    { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SEQ_CAP, MAX_SAFE_INT) },
  ),
});

export const inputJsonArb: fc.Arbitrary<string> = configArb
  .chain((config) =>
    fc
      .array(
        fc.oneof(
          { weight: 2, arbitrary: fc.constant({ kind: "same" as const }) },
          {
            weight: 3,
            arbitrary: fc
              .integer({ min: 1, max: 20 })
              .map((d) => ({ kind: "fwd" as const, d })),
          },
          {
            weight: 2,
            arbitrary: fc
              .integer({ min: 1, max: 20 })
              .map((d) => ({ kind: "skew" as const, d })),
          },
          {
            weight: 2,
            arbitrary: safeUintArb.map((t) => ({ kind: "exact" as const, t })),
          },
        ),
        { minLength: 0, maxLength: 24 },
      )
      .map((ops) => {
        let clock = Math.max(config.initialTimeMs, config.epochMs);
        const requests: AllocRequest[] = ops.map((op, idx) => {
          let timestampMs: number;
          if (op.kind === "same") {
            timestampMs = clock;
          } else if (op.kind === "fwd") {
            clock = Math.min(MAX_SAFE_INT, clock + op.d);
            timestampMs = clock;
          } else if (op.kind === "skew") {
            timestampMs = Math.max(0, clock - op.d);
          } else {
            clock = Math.max(clock, op.t);
            timestampMs = op.t;
          }
          return { requestId: idx + 1, timestampMs };
        });
        return JSON.stringify({ config, requests });
      }),
  );
