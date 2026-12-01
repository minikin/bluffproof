import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, formatPointer, type ValueKind, type AstNode } from "../../ts/specs/jsonPointer.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  JSON.stringify({
    nodes: [
      {
        kind: "obj",
        boolVal: false,
        uintVal: 0,
        strVal: "",
        arrElems: [],
        objEntries: [
          { key: "a/b", nodeIdx: 1 },
          { key: "m~n", nodeIdx: 2 },
        ],
      },
      {
        kind: "arr",
        boolVal: false,
        uintVal: 0,
        strVal: "",
        arrElems: [3],
        objEntries: [],
      },
      {
        kind: "str",
        boolVal: false,
        uintVal: 0,
        strVal: "tilde",
        arrElems: [],
        objEntries: [],
      },
      {
        kind: "uint",
        boolVal: false,
        uintVal: 42,
        strVal: "",
        arrElems: [],
        objEntries: [],
      },
    ],
    rootIdx: 0,
    pointer: "/a~1b/0",
    rawTokens: ["a/b", "m~n", "~1"],
  }),
  JSON.stringify({
    nodes: [
      {
        kind: "obj",
        boolVal: false,
        uintVal: 0,
        strVal: "",
        arrElems: [],
        objEntries: [
          { key: "~1", nodeIdx: 1 },
          { key: "", nodeIdx: 2 },
        ],
      },
      {
        kind: "bool",
        boolVal: true,
        uintVal: 0,
        strVal: "",
        arrElems: [],
        objEntries: [],
      },
      {
        kind: "str",
        boolVal: false,
        uintVal: 0,
        strVal: "empty",
        arrElems: [],
        objEntries: [],
      },
    ],
    rootIdx: 0,
    pointer: "/~01",
    rawTokens: [""],
  }),
  JSON.stringify({
    nodes: [
      {
        kind: "arr",
        boolVal: false,
        uintVal: 0,
        strVal: "",
        arrElems: [1],
        objEntries: [],
      },
      {
        kind: "str",
        boolVal: false,
        uintVal: 0,
        strVal: "item",
        arrElems: [],
        objEntries: [],
      },
    ],
    rootIdx: 0,
    pointer: "/01",
    rawTokens: [],
  }),
  JSON.stringify({
    nodes: [
      {
        kind: "arr",
        boolVal: false,
        uintVal: 0,
        strVal: "",
        arrElems: [1],
        objEntries: [],
      },
      {
        kind: "str",
        boolVal: false,
        uintVal: 0,
        strVal: "item",
        arrElems: [],
        objEntries: [],
      },
    ],
    rootIdx: 0,
    pointer: "/bad~2",
    rawTokens: ["x"],
  }),
  JSON.stringify({
    nodes: [
      {
        kind: "uint",
        boolVal: false,
        uintVal: MAX_SAFE_INT,
        strVal: "",
        arrElems: [],
        objEntries: [],
      },
    ],
    rootIdx: 0,
    pointer: "",
    rawTokens: ["/", "~", "~01"],
  }),
];

export const invalidInputs: string[] = [
  '{"nodes":[],"rootIdx":0,"pointer":"","rawTokens":[],"extra":1}',
  '{"nodes":[],"rootIdx":9007199254740992,"pointer":"","rawTokens":[]}',
  '{"nodes":[],"rootIdx":-1,"pointer":"","rawTokens":[]}',
  '{"nodes":[],"rootIdx":1.5,"pointer":"","rawTokens":[]}',
  '{"nodes":[],"rootIdx":1e1,"pointer":"","rawTokens":[]}',
  '{"nodes":[],"rootIdx":-0,"pointer":"","rawTokens":[]}',
];

const tokenArb = fc.oneof(
  fc.constant(""),
  fc.constant("0"),
  fc.constant("1"),
  fc.constant("01"),
  fc.constant("-"),
  fc.constant("a/b"),
  fc.constant("m~n"),
  fc.constant("~1"),
  fc.constant("~01"),
  fc.constant("99999999999999999999"),
  fc.string({ minLength: 0, maxLength: 8 }),
);

const safeUintArb = fc.oneof(
  fc.constant(0),
  fc.constant(1),
  fc.constant(MAX_SAFE_INT - 1),
  fc.constant(MAX_SAFE_INT),
  fc.integer({ min: 0, max: MAX_SAFE_INT }),
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .integer({ min: 1, max: 6 })
  .chain((nodeCount) => {
    const idxArb = fc.integer({ min: 0, max: nodeCount });
    const nodeArb: fc.Arbitrary<AstNode> = fc.record({
      kind: fc.constantFrom<ValueKind>("null", "bool", "uint", "str", "arr", "obj"),
      boolVal: fc.boolean(),
      uintVal: safeUintArb,
      strVal: tokenArb,
      arrElems: fc.array(idxArb, { minLength: 0, maxLength: 4 }),
      objEntries: fc.array(
        fc.record({ key: tokenArb, nodeIdx: idxArb }),
        { minLength: 0, maxLength: 4 },
      ),
    });
    const pointerArb = fc.oneof(
      fc.constant(""),
      fc.constant("invalid"),
      fc.constant("/bad~2"),
      fc.constant("/bad~"),
      fc.array(tokenArb, { minLength: 0, maxLength: 4 }).map(formatPointer),
    );
    return fc.record({
      nodes: fc.array(nodeArb, { minLength: nodeCount, maxLength: nodeCount }),
      rootIdx: idxArb,
      pointer: pointerArb,
      rawTokens: fc.array(tokenArb, { minLength: 0, maxLength: 4 }),
    });
  })
  .map((payload) => JSON.stringify(payload));
