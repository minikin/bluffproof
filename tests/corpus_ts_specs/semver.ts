import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type Version, type BumpKind } from "../../ts/specs/semver.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"left":{"major":1,"minor":2,"patch":3},"right":{"major":1,"minor":5,"patch":0},"caretBase":{"major":1,"minor":2,"patch":0},"bumpKind":"major"}',
  '{"left":{"major":0,"minor":2,"patch":5},"right":{"major":0,"minor":2,"patch":3},"caretBase":{"major":0,"minor":2,"patch":0},"bumpKind":"minor"}',
  '{"left":{"major":0,"minor":0,"patch":3},"right":{"major":0,"minor":0,"patch":3},"caretBase":{"major":0,"minor":0,"patch":3},"bumpKind":"patch"}',
  '{"left":{"major":9007199254740991,"minor":4,"patch":7},"right":{"major":9007199254740991,"minor":4,"patch":8},"caretBase":{"major":9007199254740991,"minor":0,"patch":0},"bumpKind":"major"}',
  '{"left":{"major":0,"minor":0,"patch":0},"right":{"major":0,"minor":1,"patch":0},"caretBase":{"major":0,"minor":0,"patch":0},"bumpKind":"patch"}',
];

export const invalidInputs: string[] = [
  '{"left":{"major":1,"minor":2,"patch":3,"extra":1},"right":{"major":1,"minor":5,"patch":0},"caretBase":{"major":1,"minor":2,"patch":0},"bumpKind":"major"}',
  '{"left":{"major":9007199254740992,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"minor"}',
  '{"left":{"major":-1,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"patch"}',
  '{"left":{"major":1.5,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"major"}',
  '{"left":{"major":1e1,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"major"}',
  '{"left":{"major":-0,"minor":0,"patch":0},"right":{"major":1,"minor":0,"patch":0},"caretBase":{"major":1,"minor":0,"patch":0},"bumpKind":"major"}',
];

const componentArb = fc.oneof(
  fc.constantFrom(0, 1, 2, 10, MAX_SAFE_INT - 1, MAX_SAFE_INT),
  fc.integer({ min: 0, max: 1_000 }),
  fc.integer({ min: 0, max: MAX_SAFE_INT }),
);

const versionArb: fc.Arbitrary<Version> = fc.record({
  major: componentArb,
  minor: componentArb,
  patch: componentArb,
});

const bumpKindArb: fc.Arbitrary<BumpKind> = fc.constantFrom(
  "major",
  "minor",
  "patch",
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    left: versionArb,
    right: versionArb,
    caretBase: versionArb,
    bumpKind: bumpKindArb,
  })
  .map((payload) => JSON.stringify(payload));
