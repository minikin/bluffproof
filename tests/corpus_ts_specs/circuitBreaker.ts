import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type EventKind, type BreakerEvent } from "../../ts/specs/circuitBreaker.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"config":{"failureThreshold":2,"openTimeoutMs":50,"halfOpenSuccesses":3},"events":[{"kind":"probe","timestampMs":10},{"kind":"failure","timestampMs":20},{"kind":"failure","timestampMs":35},{"kind":"probe","timestampMs":84},{"kind":"success","timestampMs":84},{"kind":"probe","timestampMs":85},{"kind":"success","timestampMs":90},{"kind":"failure","timestampMs":97},{"kind":"probe","timestampMs":147},{"kind":"success","timestampMs":150},{"kind":"success","timestampMs":160},{"kind":"success","timestampMs":170}]}',
  '{"config":{"failureThreshold":0,"openTimeoutMs":25,"halfOpenSuccesses":0},"events":[{"kind":"failure","timestampMs":100},{"kind":"probe","timestampMs":60},{"kind":"success","timestampMs":125}]}',
  '{"config":{"failureThreshold":3,"openTimeoutMs":100,"halfOpenSuccesses":2},"events":[{"kind":"failure","timestampMs":9007199254740990},{"kind":"failure","timestampMs":9007199254740990},{"kind":"success","timestampMs":9007199254740990},{"kind":"failure","timestampMs":9007199254740991},{"kind":"failure","timestampMs":9007199254740991},{"kind":"failure","timestampMs":9007199254740991},{"kind":"probe","timestampMs":9007199254740991}]}',
  '{"config":{"failureThreshold":3,"openTimeoutMs":40,"halfOpenSuccesses":2},"events":[]}',
];

export const invalidInputs: string[] = [
  '{"config":{"failureThreshold":2,"openTimeoutMs":50,"halfOpenSuccesses":3,"extra":1},"events":[]}',
  '{"config":{"failureThreshold":9007199254740992,"openTimeoutMs":50,"halfOpenSuccesses":3},"events":[]}',
  '{"config":{"failureThreshold":2,"openTimeoutMs":50,"halfOpenSuccesses":3},"events":[{"kind":"probe","timestampMs":-1}]}',
  '{"config":{"failureThreshold":2,"openTimeoutMs":1.5,"halfOpenSuccesses":3},"events":[]}',
  '{"config":{"failureThreshold":2,"openTimeoutMs":1e1,"halfOpenSuccesses":3},"events":[]}',
  '{"config":{"failureThreshold":2,"openTimeoutMs":-0,"halfOpenSuccesses":3},"events":[]}',
];

const thresholdArb = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT) },
  { weight: 6, arbitrary: fc.integer({ min: 1, max: 6 }) },
);

const timeoutArb = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT) },
  { weight: 5, arbitrary: fc.integer({ min: 0, max: 200 }) },
  { weight: 1, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const eventKindArb: fc.Arbitrary<EventKind> = fc.constantFrom(
  "probe",
  "success",
  "failure",
);

const timeStepArb = fc.oneof(
  { weight: 2, arbitrary: fc.constant({ mode: "same" as const, val: 0 }) },
  {
    weight: 4,
    arbitrary: fc
      .integer({ min: 1, max: 150 })
      .map((val) => ({ mode: "forward" as const, val })),
  },
  {
    weight: 2,
    arbitrary: fc
      .integer({ min: 1, max: 60 })
      .map((val) => ({ mode: "skew" as const, val })),
  },
  {
    weight: 2,
    arbitrary: fc
      .oneof(
        fc.constantFrom(0, MAX_SAFE_INT),
        fc.integer({ min: 0, max: MAX_SAFE_INT }),
      )
      .map((val) => ({ mode: "exact" as const, val })),
  },
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    config: fc.record({
      failureThreshold: thresholdArb,
      openTimeoutMs: timeoutArb,
      halfOpenSuccesses: thresholdArb,
    }),
    rawEvents: fc.array(
      fc.record({ kind: eventKindArb, step: timeStepArb }),
      { minLength: 0, maxLength: 24 },
    ),
  })
  .map(({ config, rawEvents }) => {
    let highTs = 0;
    const events: BreakerEvent[] = rawEvents.map(({ kind, step: tsStep }) => {
      let timestampMs: number;
      if (tsStep.mode === "same") {
        timestampMs = highTs;
      } else if (tsStep.mode === "forward") {
        highTs = Math.min(MAX_SAFE_INT, highTs + tsStep.val);
        timestampMs = highTs;
      } else if (tsStep.mode === "skew") {
        timestampMs = Math.max(0, highTs - tsStep.val);
      } else {
        if (tsStep.val > highTs) {
          highTs = tsStep.val;
        }
        timestampMs = tsStep.val;
      }
      return { kind, timestampMs };
    });
    return JSON.stringify({ config, events });
  });
