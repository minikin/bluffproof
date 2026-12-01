import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type Interval } from "../../ts/specs/intervalMerge.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"intervals":[{"start":10,"stop":15},{"start":2,"stop":5},{"start":4,"stop":4},{"start":9,"stop":3},{"start":5,"stop":8},{"start":12,"stop":14}]}',
  '{"intervals":[{"start":0,"stop":0},{"start":7,"stop":7},{"start":12,"stop":5}]}',
  '{"intervals":[{"start":9007199254740985,"stop":9007199254740991},{"start":0,"stop":9007199254740985}]}',
  '{"intervals":[{"start":3,"stop":7},{"start":3,"stop":5},{"start":8,"stop":9},{"start":1,"stop":2}]}',
  '{"intervals":[]}',
];

export const invalidInputs: string[] = [
  '{"intervals":[],"extra":1}',
  '{"intervals":[{"start":0,"stop":9007199254740992}]}',
  '{"intervals":[{"start":-1,"stop":5}]}',
  '{"intervals":[{"start":1.5,"stop":5}]}',
  '{"intervals":[{"start":1e1,"stop":20}]}',
  '{"intervals":[{"start":-0,"stop":5}]}',
  '{"intervals":[{"start":1,"stop":5,"extra":0}]}',
];

const endpointArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 40 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const intervalArb: fc.Arbitrary<Interval> = fc
  .tuple(endpointArb, fc.integer({ min: 0, max: 20 }), endpointArb, fc.integer({ min: 0, max: 5 }))
  .map(([start, delta, altStop, mode]) => {
    if (mode === 0) {
      return { start, stop: start };
    }
    if (mode === 1) {
      return { start, stop: altStop };
    }
    const stop = Math.min(MAX_SAFE_INT, start + delta);
    return { start, stop };
  });

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    intervals: fc.array(intervalArb, { minLength: 0, maxLength: 18 }),
  })
  .map((input) => JSON.stringify(input));
