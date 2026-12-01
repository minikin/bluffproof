import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, allDigits, computeCheckDigit } from "../../ts/specs/luhnChecksum.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"payload":[7,9,9,2,7,3,9,8,7,1],"candidate":[7,9,9,2,7,3,9,8,7,1,3]}',
  '{"payload":[],"candidate":[]}',
  '{"payload":[4,9,9,2,7,3,9,8,7,1],"candidate":[4,9,9,2,7,3,9,8,7,1,7]}',
  '{"payload":[1,10,3],"candidate":[9007199254740991]}',
];

export const invalidInputs: string[] = [
  '{"payload":[1],"candidate":[1],"extra":1}',
  '{"payload":[9007199254740992],"candidate":[]}',
  '{"payload":[1],"candidate":[-1]}',
  '{"payload":[1.5],"candidate":[]}',
  '{"payload":[1e1],"candidate":[-0]}',
];

const digitOrOobArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 16, arbitrary: fc.integer({ min: 0, max: 9 }) },
  { weight: 1, arbitrary: fc.constantFrom(10, 99, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
);

const digitArrArb: fc.Arbitrary<number[]> = fc.array(digitOrOobArb, {
  minLength: 0,
  maxLength: 18,
});

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    payload: digitArrArb,
    mode: fc.integer({ min: 0, max: 4 }),
    corruptPos: fc.nat(),
    corruptDelta: fc.integer({ min: 1, max: 9 }),
    fallbackCand: digitArrArb,
  })
  .map(({ payload, mode, corruptPos, corruptDelta, fallbackCand }) => {
    let candidate: number[];
    if (mode === 0) {
      candidate = [];
    } else if (mode <= 2 && allDigits(payload)) {
      const full = [...payload, computeCheckDigit(payload)];
      if (mode === 2 && full.length > 0) {
        const idx = corruptPos % full.length;
        full[idx] = (full[idx] + corruptDelta) % 10;
      }
      candidate = full;
    } else {
      candidate = fallbackCand;
    }
    return JSON.stringify({ payload, candidate });
  });
