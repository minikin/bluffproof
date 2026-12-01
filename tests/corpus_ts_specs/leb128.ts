import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, encodeUleb128 } from "../../ts/specs/leb128.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"value":624485,"bytes":[128,0]}',
  '{"value":9007199254740991,"bytes":[255,255,255,255,255,255,255,15]}',
  '{"value":0,"bytes":[128,128,128,128,128,128,128,16]}',
  '{"value":128,"bytes":[129,255]}',
  '{"value":127,"bytes":[]}',
  '{"value":1,"bytes":[0,0]}',
  '{"value":42,"bytes":[256]}',
];

export const invalidInputs: string[] = [
  '{"value":0,"bytes":[],"extra":1}',
  '{"value":9007199254740992,"bytes":[]}',
  '{"value":0,"bytes":[-1]}',
  '{"value":1.5,"bytes":[0]}',
  '{"value":1e1,"bytes":[0]}',
  '{"value":-0,"bytes":[0]}',
];

const valueArb = fc.oneof(
  fc.constantFrom(0, 1, 127, 128, 16_384, 624_485, MAX_SAFE_INT - 1, MAX_SAFE_INT),
  fc.integer({ min: 0, max: MAX_SAFE_INT }),
);

const bytesArb = fc.oneof(
  valueArb.map((v) => encodeUleb128(v)),
  fc.constantFrom<number[]>(
    [],
    [128, 0],
    [128, 128, 0],
    [128],
    [0, 0],
    [256],
    [255, 255, 255, 255, 255, 255, 255, 16],
  ),
  fc.array(fc.integer({ min: 0, max: 255 }), { minLength: 0, maxLength: 10 }),
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    value: valueArb,
    bytes: bytesArb,
  })
  .map((payload) => JSON.stringify(payload));
