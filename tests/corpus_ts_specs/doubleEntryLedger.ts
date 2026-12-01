import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type Transfer } from "../../ts/specs/doubleEntryLedger.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"initialBalances":[100,40,10],"transfers":[{"fromIdx":0,"toIdx":1,"amount":35},{"fromIdx":1,"toIdx":1,"amount":5},{"fromIdx":2,"toIdx":0,"amount":11},{"fromIdx":0,"toIdx":3,"amount":5},{"fromIdx":1,"toIdx":2,"amount":25}]}',
  '{"initialBalances":[20,9007199254740985],"transfers":[{"fromIdx":0,"toIdx":1,"amount":0},{"fromIdx":0,"toIdx":1,"amount":10},{"fromIdx":0,"toIdx":1,"amount":6}]}',
  '{"initialBalances":[],"transfers":[{"fromIdx":0,"toIdx":1,"amount":5}]}',
  '{"initialBalances":[0,50,9007199254740991],"transfers":[]}',
];

export const invalidInputs: string[] = [
  '{"initialBalances":[10],"transfers":[],"extra":1}',
  '{"initialBalances":[9007199254740992],"transfers":[]}',
  '{"initialBalances":[10,20],"transfers":[{"fromIdx":0,"toIdx":1,"amount":-1}]}',
  '{"initialBalances":[1.5],"transfers":[]}',
  '{"initialBalances":[10,20],"transfers":[{"fromIdx":1e1,"toIdx":1,"amount":5}]}',
  '{"initialBalances":[10,20],"transfers":[{"fromIdx":-0,"toIdx":1,"amount":5}]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 200 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .array(safeUintArb, { minLength: 0, maxLength: 6 })
  .chain((initialBalances) => {
    const idxArb =
      initialBalances.length > 0
        ? fc.oneof(
            { weight: 5, arbitrary: fc.integer({ min: 0, max: initialBalances.length - 1 }) },
            { weight: 1, arbitrary: fc.integer({ min: initialBalances.length, max: initialBalances.length + 2 }) },
          )
        : fc.integer({ min: 0, max: 2 });
    const txArb: fc.Arbitrary<Transfer> = fc.record({
      fromIdx: idxArb,
      toIdx: idxArb,
      amount: safeUintArb,
    });
    return fc
      .array(txArb, { minLength: 0, maxLength: 16 })
      .map((transfers) => JSON.stringify({ initialBalances, transfers }));
  });
