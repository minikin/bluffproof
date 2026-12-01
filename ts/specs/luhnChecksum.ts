import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "luhn-checksum";

export type LuhnStatus =
  | "ok"
  | "emptyInput"
  | "digitOutOfRange"
  | "checksumMismatch";

export interface SpecInput {
  payload: number[];
  candidate: number[];
}

export interface SpecOutput {
  payloadStatus: LuhnStatus;
  checkDigit: number;
  withCheckDigit: number[];
  withCheckDigitValid: boolean;
  candidateStatus: LuhnStatus;
  candidateValid: boolean;
  candidateSumMod10: number;
}

const TOP_KEYS = ["payload", "candidate"] as const;

function validateUintArray(arr: unknown, ctx: string): asserts arr is number[] {
  if (!Array.isArray(arr)) {
    throw new RangeError(`${ctx} must be an array`);
  }
  for (let i = 0; i < arr.length; i += 1) {
    assertSafeUint(`${ctx}[${i}]`, arr[i]);
  }
}

export function allDigits(digits: readonly number[]): boolean {
  return digits.every((d) => d <= 9);
}

function doubleDigit(d: number): number {
  const twice = 2 * d;
  return twice > 9 ? twice - 9 : twice;
}

function luhnSumRev(digits: readonly number[], startDouble: boolean): bigint {
  let doubleNext = startDouble;
  let total = 0n;
  for (let i = digits.length - 1; i >= 0; i -= 1) {
    const d = digits[i];
    total += BigInt(doubleNext ? doubleDigit(d) : d);
    doubleNext = !doubleNext;
  }
  return total;
}

export function luhnSum(digits: readonly number[]): bigint {
  return luhnSumRev(digits, false);
}

export function computeCheckDigit(payload: readonly number[]): number {
  const rem = Number(luhnSumRev(payload, true) % 10n);
  return (10 - rem) % 10;
}

export function isValidLuhn(digits: readonly number[]): boolean {
  return (
    digits.length > 0 &&
    allDigits(digits) &&
    luhnSum(digits) % 10n === 0n
  );
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  validateUintArray(input.payload, "payload");
  validateUintArray(input.candidate, "candidate");

  let payloadStatus: LuhnStatus;
  let checkDigit: number;
  let withCheckDigit: number[];
  let withCheckDigitValid: boolean;
  if (allDigits(input.payload)) {
    checkDigit = computeCheckDigit(input.payload);
    withCheckDigit = [...input.payload, checkDigit];
    withCheckDigitValid = isValidLuhn(withCheckDigit);
    payloadStatus = "ok";
  } else {
    payloadStatus = "digitOutOfRange";
    checkDigit = 0;
    withCheckDigit = [];
    withCheckDigitValid = false;
  }

  let candidateStatus: LuhnStatus;
  let candidateValid: boolean;
  let candidateSumMod10: number;
  if (input.candidate.length === 0) {
    candidateStatus = "emptyInput";
    candidateValid = false;
    candidateSumMod10 = 0;
  } else if (!allDigits(input.candidate)) {
    candidateStatus = "digitOutOfRange";
    candidateValid = false;
    candidateSumMod10 = 0;
  } else {
    const rem = Number(luhnSum(input.candidate) % 10n);
    if (rem === 0) {
      candidateStatus = "ok";
      candidateValid = true;
      candidateSumMod10 = 0;
    } else {
      candidateStatus = "checksumMismatch";
      candidateValid = false;
      candidateSumMod10 = rem;
    }
  }

  return {
    payloadStatus,
    checkDigit,
    withCheckDigit,
    withCheckDigitValid,
    candidateStatus,
    candidateValid,
    candidateSumMod10,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
