import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type EventKind, type Event, type SpecInput } from "../../ts/specs/twoPhaseCommit.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"participantCount":2,"events":[{"kind":"startPrepare","participantId":0},{"kind":"voteYes","participantId":0},{"kind":"voteYes","participantId":0},{"kind":"voteYes","participantId":1},{"kind":"timeout","participantId":0}]}',
  '{"participantCount":3,"events":[{"kind":"startPrepare","participantId":0},{"kind":"voteYes","participantId":0},{"kind":"voteNo","participantId":2},{"kind":"voteYes","participantId":1}]}',
  '{"participantCount":0,"events":[{"kind":"voteYes","participantId":0},{"kind":"startPrepare","participantId":0},{"kind":"voteYes","participantId":0},{"kind":"timeout","participantId":0},{"kind":"voteNo","participantId":0}]}',
  '{"participantCount":9007199254740991,"events":[{"kind":"startPrepare","participantId":0},{"kind":"voteYes","participantId":9007199254740990},{"kind":"voteYes","participantId":9007199254740991}]}',
];

export const invalidInputs: string[] = [
  '{"participantCount":2,"events":[],"extra":1}',
  '{"participantCount":9007199254740992,"events":[]}',
  '{"participantCount":2,"events":[{"kind":"voteYes","participantId":-1}]}',
  '{"participantCount":1.5,"events":[]}',
  '{"participantCount":1e1,"events":[]}',
  '{"participantCount":-0,"events":[]}',
  '{"participantCount":2,"events":[{"kind":"startPrepare","participantId":0,"extra":1}]}',
];

const participantCountArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT) },
  { weight: 5, arbitrary: fc.integer({ min: 1, max: 6 }) },
  { weight: 1, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const eventKindArb: fc.Arbitrary<EventKind> = fc.oneof(
  { weight: 1, arbitrary: fc.constant("startPrepare" as const) },
  { weight: 3, arbitrary: fc.constant("voteYes" as const) },
  { weight: 1, arbitrary: fc.constant("voteNo" as const) },
  { weight: 1, arbitrary: fc.constant("timeout" as const) },
);

export const inputJsonArb: fc.Arbitrary<string> = participantCountArb.chain(
  (participantCount) => {
    const pidArb =
      participantCount === 0
        ? fc.integer({ min: 0, max: 2 })
        : fc.oneof(
            {
              weight: 5,
              arbitrary: fc.integer({ min: 0, max: participantCount - 1 }),
            },
            {
              weight: 1,
              arbitrary: fc.integer({
                min: participantCount,
                max: Math.min(MAX_SAFE_INT, participantCount + 2),
              }),
            },
          );
    const evArb = fc.record({ kind: eventKindArb, participantId: pidArb });
    return fc
      .record({
        startFirst: fc.boolean(),
        rest: fc.array(evArb, { minLength: 0, maxLength: 16 }),
      })
      .map(({ startFirst, rest }) => {
        const events: Event[] = startFirst
          ? [{ kind: "startPrepare", participantId: 0 }, ...rest]
          : rest;
        const payload: SpecInput = { participantCount, events };
        return JSON.stringify(payload);
      });
  },
);
