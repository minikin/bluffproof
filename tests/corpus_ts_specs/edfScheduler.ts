import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type TaskSpec } from "../../ts/specs/edfScheduler.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"tasks":[{"taskId":20,"deadline":10,"execTime":3},{"taskId":10,"deadline":5,"execTime":2},{"taskId":5,"deadline":10,"execTime":4},{"taskId":99,"deadline":1,"execTime":0}],"stepTicks":7}',
  '{"tasks":[{"taskId":3,"deadline":4,"execTime":3}],"stepTicks":10}',
  '{"tasks":[{"taskId":8,"deadline":2,"execTime":5},{"taskId":2,"deadline":2,"execTime":0}],"stepTicks":0}',
  '{"tasks":[{"taskId":1,"deadline":9007199254740991,"execTime":9007199254740991}],"stepTicks":9007199254740990}',
  '{"tasks":[],"stepTicks":5}',
];

export const invalidInputs: string[] = [
  '{"tasks":[],"stepTicks":5,"extra":1}',
  '{"tasks":[{"taskId":1,"deadline":2,"execTime":9007199254740992}],"stepTicks":1}',
  '{"tasks":[{"taskId":1,"deadline":-1,"execTime":2}],"stepTicks":1}',
  '{"tasks":[],"stepTicks":1.5}',
  '{"tasks":[{"taskId":1e1,"deadline":1,"execTime":1}],"stepTicks":-0}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 25 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const taskArb: fc.Arbitrary<TaskSpec> = fc.record({
  taskId: fc.oneof(
    { weight: 4, arbitrary: fc.integer({ min: 0, max: 10 }) },
    { weight: 1, arbitrary: safeUintArb },
  ),
  deadline: fc.oneof(
    { weight: 4, arbitrary: fc.integer({ min: 0, max: 15 }) },
    { weight: 1, arbitrary: safeUintArb },
  ),
  execTime: fc.oneof(
    { weight: 1, arbitrary: fc.constant(0) },
    { weight: 4, arbitrary: fc.integer({ min: 1, max: 20 }) },
    { weight: 1, arbitrary: safeUintArb },
  ),
});

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    tasks: fc.array(taskArb, { minLength: 0, maxLength: 10 }),
    stepTicks: fc.oneof(
      { weight: 1, arbitrary: fc.constant(0) },
      { weight: 4, arbitrary: fc.integer({ min: 1, max: 50 }) },
      { weight: 1, arbitrary: safeUintArb },
    ),
  })
  .map((input) => JSON.stringify(input));
