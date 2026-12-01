import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type ValueKind, type PatchOp } from "../../ts/specs/jsonMergePatch.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  JSON.stringify({
    target: [
      { key: "b", kind: "str", uintVal: 0, strVal: "old", boolVal: false },
      { key: "a", kind: "uint", uintVal: 1, strVal: "", boolVal: false },
    ],
    patch: [
      { key: "b", op: "setStr", uintVal: 0, strVal: "new", boolVal: false },
      { key: "a", op: "deleteNull", uintVal: 0, strVal: "", boolVal: false },
      { key: "c", op: "setBool", uintVal: 0, strVal: "", boolVal: true },
    ],
  }),
  JSON.stringify({
    target: [
      { key: "z", kind: "uint", uintVal: 7, strVal: "noise", boolVal: true },
      { key: "z", kind: "uint", uintVal: 9, strVal: "", boolVal: false },
    ],
    patch: [
      { key: "missing", op: "deleteNull", uintVal: 0, strVal: "", boolVal: false },
      { key: "a", op: "setUint", uintVal: MAX_SAFE_INT, strVal: "", boolVal: false },
      { key: "a", op: "deleteNull", uintVal: 0, strVal: "", boolVal: false },
    ],
  }),
  JSON.stringify({ target: [], patch: [] }),
  JSON.stringify({
    target: [{ key: "k", kind: "bool", uintVal: 0, strVal: "", boolVal: false }],
    patch: [
      { key: "k", op: "setBool", uintVal: 0, strVal: "", boolVal: true },
      { key: "k", op: "setUint", uintVal: 42, strVal: "", boolVal: false },
      { key: "k", op: "deleteNull", uintVal: 0, strVal: "", boolVal: false },
    ],
  }),
];

export const invalidInputs: string[] = [
  '{"target":[],"patch":[],"extra":1}',
  '{"target":[{"key":"k","kind":"uint","uintVal":9007199254740992,"strVal":"","boolVal":false}],"patch":[]}',
  '{"target":[{"key":"k","kind":"uint","uintVal":-1,"strVal":"","boolVal":false}],"patch":[]}',
  '{"target":[],"patch":[{"key":"k","op":"setUint","uintVal":1.5,"strVal":"","boolVal":false}]}',
  '{"target":[],"patch":[{"key":"k","op":"setUint","uintVal":1e1,"strVal":"","boolVal":false}]}',
  '{"target":[],"patch":[{"key":"k","op":"setUint","uintVal":-0,"strVal":"","boolVal":false}]}',
];

const keyArb = fc.oneof(
  fc.constantFrom("", "a", "b", "c", "k", "m", "x", "z", "alpha", "zeta"),
  fc.string({ minLength: 0, maxLength: 6 }),
);

const safeUintArb = fc.oneof(
  fc.constant(0),
  fc.constant(1),
  fc.constant(MAX_SAFE_INT - 1),
  fc.constant(MAX_SAFE_INT),
  fc.integer({ min: 0, max: MAX_SAFE_INT }),
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    target: fc.array(
      fc.record({
        key: keyArb,
        kind: fc.constantFrom<ValueKind>("uint", "str", "bool"),
        uintVal: safeUintArb,
        strVal: keyArb,
        boolVal: fc.boolean(),
      }),
      { minLength: 0, maxLength: 6 },
    ),
    patch: fc.array(
      fc.record({
        key: keyArb,
        op: fc.constantFrom<PatchOp>("setUint", "setStr", "setBool", "deleteNull"),
        uintVal: safeUintArb,
        strVal: keyArb,
        boolVal: fc.boolean(),
      }),
      { minLength: 0, maxLength: 8 },
    ),
  })
  .map((payload) => JSON.stringify(payload));
