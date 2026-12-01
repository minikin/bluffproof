import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "leb128";

export type DecodeStatus =
  | "ok"
  | "emptyInput"
  | "byteOutOfRange"
  | "truncated"
  | "trailingBytes"
  | "overlongEncoding"
  | "valueOverflow";

export interface SpecInput {
  value: number;
  bytes: number[];
}

export interface SpecOutput {
  encodedBytes: number[];
  decodedValid: boolean;
  decodedValue: number;
  decodeStatus: DecodeStatus;
  roundTripValue: number;
  roundTripOk: boolean;
}

export interface DecodeResult {
  valid: boolean;
  value: number;
  status: DecodeStatus;
}

const TOP_KEYS = ["value", "bytes"] as const;
const MAX_SAFE_BIGINT = BigInt(MAX_SAFE_INT);

export function encodeUleb128(value: number): number[] {
  assertSafeUint("value", value);
  let remaining = BigInt(value);
  const out: number[] = [];
  for (;;) {
    if (remaining < 128n) {
      out.push(Number(remaining));
      break;
    }
    out.push(Number(remaining % 128n) + 128);
    remaining /= 128n;
  }
  return out;
}

function checkStructure(bytes: readonly number[]): DecodeStatus {
  let prevHasCont = false;
  for (let idx = 0; idx < bytes.length; idx += 1) {
    const byte = bytes[idx];
    if (byte < 128) {
      if (idx + 1 < bytes.length) {
        return "trailingBytes";
      }
      if (prevHasCont && byte === 0) {
        return "overlongEncoding";
      }
      return "ok";
    }
    prevHasCont = true;
  }
  return "truncated";
}

export function decodeBytes(bytes: readonly number[]): DecodeResult {
  if (bytes.length === 0) {
    return { valid: false, value: 0, status: "emptyInput" };
  }
  for (let idx = 0; idx < bytes.length; idx += 1) {
    assertSafeUint(`bytes[${idx}]`, bytes[idx]);
  }
  if (bytes.some((b) => b > 255)) {
    return { valid: false, value: 0, status: "byteOutOfRange" };
  }
  const status = checkStructure(bytes);
  if (status !== "ok") {
    return { valid: false, value: 0, status };
  }
  if (bytes.length > 8) {
    return { valid: false, value: 0, status: "valueOverflow" };
  }

  let pow = 1n;
  let acc = 0n;
  for (const byte of bytes) {
    acc += BigInt(byte % 128) * pow;
    pow *= 128n;
  }
  if (acc > MAX_SAFE_BIGINT) {
    return { valid: false, value: 0, status: "valueOverflow" };
  }
  return { valid: true, value: Number(acc), status: "ok" };
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  assertSafeUint("value", input.value);
  if (!Array.isArray(input.bytes)) {
    throw new RangeError("payload.bytes must be an array");
  }
  for (let idx = 0; idx < input.bytes.length; idx += 1) {
    assertSafeUint(`bytes[${idx}]`, input.bytes[idx]);
  }

  const encodedBytes = encodeUleb128(input.value);
  const dec = decodeBytes(input.bytes);
  const rt = decodeBytes(encodedBytes);
  return {
    encodedBytes,
    decodedValid: dec.valid,
    decodedValue: dec.value,
    decodeStatus: dec.status,
    roundTripValue: rt.value,
    roundTripOk: rt.valid && rt.value === input.value,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
