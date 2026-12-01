import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type EventKind } from "../../ts/specs/lamportClock.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  JSON.stringify({
    initialClocks: [0, 5, 2],
    events: [
      { nodeIdx: 0, kind: "local", remoteClock: 99 },
      { nodeIdx: 0, kind: "send", remoteClock: 40 },
      { nodeIdx: 1, kind: "recv", remoteClock: 2 },
      { nodeIdx: 2, kind: "recv", remoteClock: 10 },
    ],
  }),
  JSON.stringify({
    initialClocks: [MAX_SAFE_INT, 3],
    events: [
      { nodeIdx: 0, kind: "local", remoteClock: 0 },
      { nodeIdx: 1, kind: "recv", remoteClock: MAX_SAFE_INT },
      { nodeIdx: 2, kind: "send", remoteClock: 0 },
    ],
  }),
  JSON.stringify({
    initialClocks: [],
    events: [{ nodeIdx: 0, kind: "local", remoteClock: 0 }],
  }),
  JSON.stringify({
    initialClocks: [0, MAX_SAFE_INT],
    events: [{ nodeIdx: 0, kind: "recv", remoteClock: MAX_SAFE_INT - 1 }],
  }),
];

export const invalidInputs: string[] = [
  '{"initialClocks":[],"events":[],"extra":1}',
  '{"initialClocks":[9007199254740992],"events":[]}',
  '{"initialClocks":[-1],"events":[]}',
  '{"initialClocks":[0],"events":[{"nodeIdx":0,"kind":"local","remoteClock":1.5}]}',
  '{"initialClocks":[0],"events":[{"nodeIdx":0,"kind":"local","remoteClock":1e1}]}',
  '{"initialClocks":[0],"events":[{"nodeIdx":0,"kind":"local","remoteClock":-0}]}',
];

const safeClockArb = fc.oneof(
  fc.constant(0),
  fc.constant(1),
  fc.constant(MAX_SAFE_INT - 1),
  fc.constant(MAX_SAFE_INT),
  fc.integer({ min: 0, max: 100 }),
  fc.integer({ min: 0, max: MAX_SAFE_INT }),
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .integer({ min: 0, max: 6 })
  .chain((nodeCount) => {
    const nodeIdxArb =
      nodeCount === 0
        ? fc.integer({ min: 0, max: 2 })
        : fc.integer({ min: 0, max: nodeCount });
    return fc.record({
      initialClocks: fc.array(safeClockArb, {
        minLength: nodeCount,
        maxLength: nodeCount,
      }),
      events: fc.array(
        fc.record({
          nodeIdx: nodeIdxArb,
          kind: fc.constantFrom<EventKind>("local", "send", "recv"),
          remoteClock: safeClockArb,
        }),
        { minLength: 0, maxLength: 10 },
      ),
    });
  })
  .map((payload) => JSON.stringify(payload));
