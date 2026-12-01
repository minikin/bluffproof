import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "utf8-validator";

export type ValidationStatus =
  | "valid"
  | "byteOutOfRange"
  | "unexpectedContinuation"
  | "invalidLeadByte"
  | "truncatedSequence"
  | "nonContinuationByte"
  | "overlongEncoding"
  | "surrogateCodepoint"
  | "codepointOutOfRange";

export interface SpecInput {
  bytes: number[];
}

export interface SpecOutput {
  valid: boolean;
  codepoints: number[];
  status: ValidationStatus;
  consumedBytes: number;
  errorIndex: number;
}

const TOP_KEYS = ["bytes"] as const;

function isContinuation(byte: number): boolean {
  return byte >= 0x80 && byte <= 0xbf;
}

function failAt(
  status: ValidationStatus,
  consumedBytes: number,
  errorIndex: number,
): SpecOutput {
  return {
    valid: false,
    codepoints: [],
    status,
    consumedBytes,
    errorIndex,
  };
}

export function validateUtf8Bytes(bytes: readonly number[]): SpecOutput {
  for (let idx = 0; idx < bytes.length; idx += 1) {
    assertSafeUint(`bytes[${idx}]`, bytes[idx]);
  }
  for (let idx = 0; idx < bytes.length; idx += 1) {
    if (bytes[idx] > 255) {
      return failAt("byteOutOfRange", 0, idx);
    }
  }

  const codepoints: number[] = [];
  let idx = 0;
  while (idx < bytes.length) {
    const b0 = bytes[idx];
    if (b0 <= 0x7f) {
      codepoints.push(b0);
      idx += 1;
    } else if (b0 <= 0xbf) {
      return failAt("unexpectedContinuation", idx, idx);
    } else if (b0 <= 0xdf) {
      if (idx + 1 >= bytes.length) {
        return failAt("truncatedSequence", idx, idx);
      }
      const b1 = bytes[idx + 1];
      if (!isContinuation(b1)) {
        return failAt("nonContinuationByte", idx, idx + 1);
      }
      const cp = (b0 - 0xc0) * 64 + (b1 - 0x80);
      if (cp < 0x80) {
        return failAt("overlongEncoding", idx, idx);
      }
      codepoints.push(cp);
      idx += 2;
    } else if (b0 <= 0xef) {
      if (idx + 1 >= bytes.length) {
        return failAt("truncatedSequence", idx, idx);
      }
      const b1 = bytes[idx + 1];
      if (!isContinuation(b1)) {
        return failAt("nonContinuationByte", idx, idx + 1);
      }
      if (idx + 2 >= bytes.length) {
        return failAt("truncatedSequence", idx, idx);
      }
      const b2 = bytes[idx + 2];
      if (!isContinuation(b2)) {
        return failAt("nonContinuationByte", idx, idx + 2);
      }
      const cp = (b0 - 0xe0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80);
      if (cp < 0x800) {
        return failAt("overlongEncoding", idx, idx);
      }
      if (cp >= 0xd800 && cp <= 0xdfff) {
        return failAt("surrogateCodepoint", idx, idx);
      }
      codepoints.push(cp);
      idx += 3;
    } else if (b0 <= 0xf7) {
      if (idx + 1 >= bytes.length) {
        return failAt("truncatedSequence", idx, idx);
      }
      const b1 = bytes[idx + 1];
      if (!isContinuation(b1)) {
        return failAt("nonContinuationByte", idx, idx + 1);
      }
      if (idx + 2 >= bytes.length) {
        return failAt("truncatedSequence", idx, idx);
      }
      const b2 = bytes[idx + 2];
      if (!isContinuation(b2)) {
        return failAt("nonContinuationByte", idx, idx + 2);
      }
      if (idx + 3 >= bytes.length) {
        return failAt("truncatedSequence", idx, idx);
      }
      const b3 = bytes[idx + 3];
      if (!isContinuation(b3)) {
        return failAt("nonContinuationByte", idx, idx + 3);
      }
      const cp =
        (b0 - 0xf0) * 262144 +
        (b1 - 0x80) * 4096 +
        (b2 - 0x80) * 64 +
        (b3 - 0x80);
      if (cp < 0x10000) {
        return failAt("overlongEncoding", idx, idx);
      }
      if (cp > 0x10ffff) {
        return failAt("codepointOutOfRange", idx, idx);
      }
      codepoints.push(cp);
      idx += 4;
    } else {
      return failAt("invalidLeadByte", idx, idx);
    }
  }

  return {
    valid: true,
    codepoints,
    status: "valid",
    consumedBytes: bytes.length,
    errorIndex: 0,
  };
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  if (!Array.isArray(input.bytes)) {
    throw new RangeError("payload.bytes must be an array");
  }
  return validateUtf8Bytes(input.bytes);
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
