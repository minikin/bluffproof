import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type TotpAttempt, type SpecInput } from "../../ts/specs/totpWindow.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":99},"attempts":[{"nowSec":3005,"candidateStep":100},{"nowSec":3015,"candidateStep":100},{"nowSec":3030,"candidateStep":101},{"nowSec":3030,"candidateStep":100},{"nowSec":3030,"candidateStep":103}]}',
  '{"config":{"stepSec":30,"windowSteps":2,"lastAcceptedStep":0},"attempts":[{"nowSec":29,"candidateStep":0},{"nowSec":29,"candidateStep":2},{"nowSec":120,"candidateStep":3}]}',
  '{"config":{"stepSec":0,"windowSteps":1,"lastAcceptedStep":50},"attempts":[{"nowSec":3000,"candidateStep":100}]}',
  '{"config":{"stepSec":1,"windowSteps":5,"lastAcceptedStep":9007199254740989},"attempts":[{"nowSec":9007199254740990,"candidateStep":9007199254740991}]}',
  '{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":42},"attempts":[]}',
];

export const invalidInputs: string[] = [
  '{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":0},"attempts":[],"extra":1}',
  '{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":9007199254740992},"attempts":[]}',
  '{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":0},"attempts":[{"nowSec":-1,"candidateStep":0}]}',
  '{"config":{"stepSec":30,"windowSteps":1,"lastAcceptedStep":1.5},"attempts":[]}',
  '{"config":{"stepSec":1e1,"windowSteps":1,"lastAcceptedStep":0},"attempts":[]}',
  '{"config":{"stepSec":30,"windowSteps":-0,"lastAcceptedStep":0},"attempts":[]}',
  '{"config":{"stepSec":30,"windowSteps":1},"attempts":[]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 200 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const stepSecArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 1, arbitrary: fc.constantFrom(0, 1) },
  { weight: 3, arbitrary: fc.constant(30) },
  { weight: 1, arbitrary: safeUintArb },
);

const windowStepsArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 3, arbitrary: fc.integer({ min: 0, max: 4 }) },
  { weight: 1, arbitrary: safeUintArb },
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    stepSec: stepSecArb,
    windowSteps: windowStepsArb,
    lastAcceptedStep: safeUintArb,
    attemptSpecs: fc.array(
      fc.record({
        nowMode: fc.integer({ min: 0, max: 3 }),
        candMode: fc.integer({ min: 0, max: 5 }),
        fallbackNow: safeUintArb,
        fallbackCand: safeUintArb,
      }),
      { minLength: 0, maxLength: 12 },
    ),
  })
  .map(({ stepSec, windowSteps, lastAcceptedStep, attemptSpecs }) => {
    let cursor =
      stepSec === 0
        ? 0
        : Math.min(MAX_SAFE_INT, Math.min(lastAcceptedStep, 1_000_000) * stepSec);
    const attempts: TotpAttempt[] = attemptSpecs.map((spec) => {
      let nowSec: number;
      if (spec.nowMode === 0) {
        nowSec = cursor;
      } else if (spec.nowMode === 1) {
        cursor = Math.min(MAX_SAFE_INT, cursor + Math.min(stepSec, 120));
        nowSec = cursor;
      } else if (spec.nowMode === 2) {
        nowSec = Math.max(0, cursor - Math.min(stepSec, 60));
      } else {
        nowSec = spec.fallbackNow;
      }

      const curStep = stepSec === 0 ? 0 : Math.floor(nowSec / stepSec);
      const boundedWin = Math.min(windowSteps, 10);
      let candidateStep: number;
      if (spec.candMode === 0) {
        candidateStep = Math.max(0, curStep - boundedWin);
      } else if (spec.candMode === 1) {
        candidateStep = curStep;
      } else if (spec.candMode === 2) {
        candidateStep = Math.min(MAX_SAFE_INT, curStep + 1);
      } else if (spec.candMode === 3) {
        candidateStep = Math.min(MAX_SAFE_INT, curStep + boundedWin);
      } else if (spec.candMode === 4) {
        candidateStep = Math.min(MAX_SAFE_INT, curStep + boundedWin + 1);
      } else {
        candidateStep = spec.fallbackCand;
      }

      return { nowSec, candidateStep };
    });

    const payload: SpecInput = {
      config: { stepSec, windowSteps, lastAcceptedStep },
      attempts,
    };
    return JSON.stringify(payload);
  });
