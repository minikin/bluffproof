import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire } from "../../ts/specs/utf8Validator.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"bytes":[65,195,169,226,130,172,240,159,152,128]}',
  '{"bytes":[65,192,175]}',
  '{"bytes":[237,160,128]}',
  '{"bytes":[244,144,128,128]}',
  '{"bytes":[195,169,226,130]}',
  '{"bytes":[65,128]}',
  '{"bytes":[]}',
  '{"bytes":[65,256]}',
];

export const invalidInputs: string[] = [
  '{"bytes":[],"extra":1}',
  '{"bytes":[9007199254740992]}',
  '{"bytes":[-1]}',
  '{"bytes":[1.5]}',
  '{"bytes":[1e1]}',
  '{"bytes":[-0]}',
];

function encodeScalar(cp: number): number[] {
  if (cp <= 0x7f) {
    return [cp];
  }
  if (cp <= 0x7ff) {
    return [0xc0 + Math.floor(cp / 64), 0x80 + (cp % 64)];
  }
  if (cp <= 0xffff) {
    return [
      0xe0 + Math.floor(cp / 4096),
      0x80 + (Math.floor(cp / 64) % 64),
      0x80 + (cp % 64),
    ];
  }
  return [
    0xf0 + Math.floor(cp / 262144),
    0x80 + (Math.floor(cp / 4096) % 64),
    0x80 + (Math.floor(cp / 64) % 64),
    0x80 + (cp % 64),
  ];
}

const scalarArb = fc.oneof(
  fc.integer({ min: 0, max: 0x7f }),
  fc.integer({ min: 0x80, max: 0x7ff }),
  fc.integer({ min: 0x800, max: 0xd7ff }),
  fc.integer({ min: 0xe000, max: 0xffff }),
  fc.integer({ min: 0x10000, max: 0x10ffff }),
);

const validUtf8Arb = fc
  .array(scalarArb, { minLength: 0, maxLength: 6 })
  .map((cps) => cps.flatMap(encodeScalar));

const edgeCaseBytesArb = fc.constantFrom<number[]>(
  [],
  [0x80],
  [0xc0, 0xaf],
  [0xe0, 0x80, 0xaf],
  [0xf0, 0x80, 0x80, 0xaf],
  [0xed, 0xa0, 0x80],
  [0xed, 0xbf, 0xbf],
  [0xf4, 0x90, 0x80, 0x80],
  [0xf8, 0x88, 0x80, 0x80],
  [0x41, 0xe2, 0x82],
  [0x41, 0x100],
  [MAX_SAFE_INT],
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .oneof(
    validUtf8Arb,
    edgeCaseBytesArb,
    fc.array(fc.integer({ min: 0, max: 255 }), { minLength: 0, maxLength: 10 }),
  )
  .map((bytes) => JSON.stringify({ bytes }));
