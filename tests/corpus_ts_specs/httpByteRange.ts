import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type RangeKind, type SpecInput } from "../../ts/specs/httpByteRange.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"entityLen":1000,"kind":"bounds","start":500,"end":1500}',
  '{"entityLen":1000,"kind":"suffix","start":77,"end":250}',
  '{"entityLen":50,"kind":"suffix","start":0,"end":9007199254740991}',
  '{"entityLen":9007199254740991,"kind":"open","start":9007199254740990,"end":123}',
  '{"entityLen":10,"kind":"bounds","start":8,"end":3}',
  '{"entityLen":0,"kind":"open","start":0,"end":0}',
];

export const invalidInputs: string[] = [
  '{"entityLen":100,"kind":"bounds","start":0,"end":10,"extra":1}',
  '{"entityLen":9007199254740992,"kind":"bounds","start":0,"end":10}',
  '{"entityLen":100,"kind":"bounds","start":-1,"end":10}',
  '{"entityLen":100,"kind":"bounds","start":1.5,"end":10}',
  '{"entityLen":100,"kind":"bounds","start":0,"end":1e1}',
  '{"entityLen":-0,"kind":"open","start":0,"end":0}',
  '{"entityLen":100,"kind":"unknown","start":0,"end":10}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 1024 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    entityLen: safeUintArb,
    kind: fc.constantFrom<RangeKind>("bounds", "suffix", "open"),
    startMode: fc.integer({ min: 0, max: 4 }),
    endMode: fc.integer({ min: 0, max: 4 }),
    fallbackStart: safeUintArb,
    fallbackEnd: safeUintArb,
    delta: fc.integer({ min: 0, max: 64 }),
  })
  .map(({ entityLen, kind, startMode, endMode, fallbackStart, fallbackEnd, delta }) => {
    const start =
      startMode === 0
        ? 0
        : startMode === 1
          ? Math.max(0, entityLen - 1)
          : startMode === 2
            ? entityLen
            : startMode === 3
              ? Math.min(MAX_SAFE_INT, entityLen + 1)
              : fallbackStart;

    const end =
      endMode === 0
        ? 0
        : endMode === 1
          ? start
          : endMode === 2
            ? Math.max(0, entityLen - 1)
            : endMode === 3
              ? Math.min(MAX_SAFE_INT, start + delta)
              : fallbackEnd;

    const payload: SpecInput = { entityLen, kind, start, end };
    return JSON.stringify(payload);
  });
