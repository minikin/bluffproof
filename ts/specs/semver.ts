import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "semver";

export interface Version {
  major: number;
  minor: number;
  patch: number;
}

export type VersionOrder = "lt" | "eq" | "gt";
export type BumpKind = "major" | "minor" | "patch";

export interface SpecInput {
  left: Version;
  right: Version;
  caretBase: Version;
  bumpKind: BumpKind;
}

export interface SpecOutput {
  comparison: VersionOrder;
  bumpedLeft: Version;
  leftMatchesCaret: boolean;
  rightMatchesCaret: boolean;
  bumpedMatchesCaret: boolean;
}

const TOP_KEYS = ["left", "right", "caretBase", "bumpKind"] as const;
const VERSION_KEYS = ["major", "minor", "patch"] as const;

function validateVersion(ctx: string, value: unknown): asserts value is Version {
  assertExactKeys(ctx, value, VERSION_KEYS);
  assertSafeUint(`${ctx}.major`, value.major);
  assertSafeUint(`${ctx}.minor`, value.minor);
  assertSafeUint(`${ctx}.patch`, value.patch);
}

function validateBumpKind(value: unknown): asserts value is BumpKind {
  if (value !== "major" && value !== "minor" && value !== "patch") {
    throw new RangeError(
      `field 'bumpKind' must be 'major', 'minor', or 'patch', got ${String(value)}`,
    );
  }
}

function satInc(n: number): number {
  return n < MAX_SAFE_INT ? n + 1 : MAX_SAFE_INT;
}

export function compareVersions(left: Version, right: Version): VersionOrder {
  if (left.major < right.major) {
    return "lt";
  }
  if (right.major < left.major) {
    return "gt";
  }
  if (left.minor < right.minor) {
    return "lt";
  }
  if (right.minor < left.minor) {
    return "gt";
  }
  if (left.patch < right.patch) {
    return "lt";
  }
  if (right.patch < left.patch) {
    return "gt";
  }
  return "eq";
}

export function bumpVersion(version: Version, kind: BumpKind): Version {
  if (kind === "major") {
    return { major: satInc(version.major), minor: 0, patch: 0 };
  }
  if (kind === "minor") {
    return { major: version.major, minor: satInc(version.minor), patch: 0 };
  }
  return { major: version.major, minor: version.minor, patch: satInc(version.patch) };
}

export function matchesCaret(candidate: Version, base: Version): boolean {
  if (base.major > 0) {
    return (
      candidate.major === base.major &&
      (candidate.minor > base.minor ||
        (candidate.minor === base.minor && candidate.patch >= base.patch))
    );
  }
  if (base.minor > 0) {
    return (
      candidate.major === 0 &&
      candidate.minor === base.minor &&
      candidate.patch >= base.patch
    );
  }
  return (
    candidate.major === 0 &&
    candidate.minor === 0 &&
    candidate.patch === base.patch
  );
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  validateVersion("left", input.left);
  validateVersion("right", input.right);
  validateVersion("caretBase", input.caretBase);
  validateBumpKind(input.bumpKind);

  const bumpedLeft = bumpVersion(input.left, input.bumpKind);
  return {
    comparison: compareVersions(input.left, input.right),
    bumpedLeft,
    leftMatchesCaret: matchesCaret(input.left, input.caretBase),
    rightMatchesCaret: matchesCaret(input.right, input.caretBase),
    bumpedMatchesCaret: matchesCaret(bumpedLeft, input.caretBase),
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
