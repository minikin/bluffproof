import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type EventKind } from "../../ts/specs/aimdBackoff.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":100,"maxBackoffMs":350},"events":[{"kind":"ack"},{"kind":"ack"},{"kind":"ack"},{"kind":"ack"},{"kind":"loss"},{"kind":"loss"},{"kind":"loss"},{"kind":"ack"}]}',
  '{"config":{"minCwnd":20,"maxCwnd":5,"initSsthresh":4,"baseBackoffMs":900,"maxBackoffMs":150},"events":[{"kind":"loss"},{"kind":"ack"}]}',
  '{"config":{"minCwnd":0,"maxCwnd":5,"initSsthresh":3,"baseBackoffMs":0,"maxBackoffMs":50},"events":[{"kind":"ack"},{"kind":"loss"},{"kind":"loss"}]}',
  '{"config":{"minCwnd":3,"maxCwnd":9007199254740991,"initSsthresh":9007199254740991,"baseBackoffMs":5000000000000000,"maxBackoffMs":9007199254740991},"events":[{"kind":"loss"},{"kind":"loss"}]}',
];

export const invalidInputs: string[] = [
  '{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":100,"maxBackoffMs":350,"extra":1},"events":[]}',
  '{"config":{"minCwnd":2,"maxCwnd":9007199254740992,"initSsthresh":7,"baseBackoffMs":100,"maxBackoffMs":350},"events":[]}',
  '{"config":{"minCwnd":-1,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":100,"maxBackoffMs":350},"events":[]}',
  '{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":1.5,"maxBackoffMs":350},"events":[]}',
  '{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":1e1,"maxBackoffMs":350},"events":[]}',
  '{"config":{"minCwnd":2,"maxCwnd":12,"initSsthresh":7,"baseBackoffMs":-0,"maxBackoffMs":350},"events":[]}',
];

function safeUintArb(smallCap: number): fc.Arbitrary<number> {
  return fc.oneof(
    { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT) },
    { weight: 5, arbitrary: fc.integer({ min: 0, max: smallCap }) },
    { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
  );
}

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    config: fc.record({
      minCwnd: safeUintArb(32),
      maxCwnd: safeUintArb(128),
      initSsthresh: safeUintArb(128),
      baseBackoffMs: safeUintArb(500),
      maxBackoffMs: safeUintArb(5_000),
    }),
    events: fc.array(
      fc.record({ kind: fc.constantFrom<EventKind>("ack", "loss") }),
      { minLength: 0, maxLength: 24 },
    ),
  })
  .map((payload) => JSON.stringify(payload));
