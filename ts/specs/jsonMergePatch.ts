import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "json-merge-patch";

export type ValueKind = "uint" | "str" | "bool";
export type PatchOp = "setUint" | "setStr" | "setBool" | "deleteNull";
export type PatchOutcome = "added" | "updated" | "removed" | "noopDelete";

export interface MapEntry {
  key: string;
  kind: ValueKind;
  uintVal: number;
  strVal: string;
  boolVal: boolean;
}

export interface PatchEntry {
  key: string;
  op: PatchOp;
  uintVal: number;
  strVal: string;
  boolVal: boolean;
}

export interface PatchTrace {
  key: string;
  op: PatchOp;
  outcome: PatchOutcome;
}

export interface SpecInput {
  target: MapEntry[];
  patch: PatchEntry[];
}

export interface SpecOutput {
  initialEntryCount: number;
  finalEntries: MapEntry[];
  finalEntryCount: number;
  traces: PatchTrace[];
  addedCount: number;
  updatedCount: number;
  removedCount: number;
  noopDeleteCount: number;
}

const VALID_KINDS = new Set<string>(["uint", "str", "bool"]);
const VALID_OPS = new Set<string>(["setUint", "setStr", "setBool", "deleteNull"]);
const TOP_KEYS = ["target", "patch"] as const;
const TARGET_KEYS = ["key", "kind", "uintVal", "strVal", "boolVal"] as const;
const PATCH_KEYS = ["key", "op", "uintVal", "strVal", "boolVal"] as const;

function compareCodePoints(a: string, b: string): number {
  let i = 0;
  let j = 0;
  while (i < a.length && j < b.length) {
    const ca = a.codePointAt(i) ?? 0;
    const cb = b.codePointAt(j) ?? 0;
    if (ca < cb) {
      return -1;
    }
    if (ca > cb) {
      return 1;
    }
    i += ca > 0xffff ? 2 : 1;
    j += cb > 0xffff ? 2 : 1;
  }
  if (i < a.length) {
    return 1;
  }
  if (j < b.length) {
    return -1;
  }
  return 0;
}

function validateInput(input: unknown): asserts input is SpecInput {
  assertExactKeys("payload", input, TOP_KEYS);
  if (!Array.isArray(input.target)) {
    throw new RangeError("payload.target must be an array");
  }
  for (let i = 0; i < input.target.length; i += 1) {
    const ctx = `target[${i}]`;
    const entry = input.target[i];
    assertExactKeys(ctx, entry, TARGET_KEYS);
    if (typeof entry.key !== "string") {
      throw new RangeError(`${ctx}.key must be a string`);
    }
    if (typeof entry.kind !== "string" || !VALID_KINDS.has(entry.kind)) {
      throw new RangeError(`${ctx}.kind must be a valid ValueKind`);
    }
    assertSafeUint(`${ctx}.uintVal`, entry.uintVal);
    if (typeof entry.strVal !== "string") {
      throw new RangeError(`${ctx}.strVal must be a string`);
    }
    if (typeof entry.boolVal !== "boolean") {
      throw new RangeError(`${ctx}.boolVal must be a boolean`);
    }
  }
  if (!Array.isArray(input.patch)) {
    throw new RangeError("payload.patch must be an array");
  }
  for (let i = 0; i < input.patch.length; i += 1) {
    const ctx = `patch[${i}]`;
    const entry = input.patch[i];
    assertExactKeys(ctx, entry, PATCH_KEYS);
    if (typeof entry.key !== "string") {
      throw new RangeError(`${ctx}.key must be a string`);
    }
    if (typeof entry.op !== "string" || !VALID_OPS.has(entry.op)) {
      throw new RangeError(`${ctx}.op must be a valid PatchOp`);
    }
    assertSafeUint(`${ctx}.uintVal`, entry.uintVal);
    if (typeof entry.strVal !== "string") {
      throw new RangeError(`${ctx}.strVal must be a string`);
    }
    if (typeof entry.boolVal !== "boolean") {
      throw new RangeError(`${ctx}.boolVal must be a boolean`);
    }
  }
}

function normalizeEntry(entry: MapEntry): MapEntry {
  if (entry.kind === "uint") {
    return { key: entry.key, kind: "uint", uintVal: entry.uintVal, strVal: "", boolVal: false };
  }
  if (entry.kind === "str") {
    return { key: entry.key, kind: "str", uintVal: 0, strVal: entry.strVal, boolVal: false };
  }
  return { key: entry.key, kind: "bool", uintVal: 0, strVal: "", boolVal: entry.boolVal };
}

function patchToEntry(patch: PatchEntry): MapEntry {
  if (patch.op === "setUint") {
    return { key: patch.key, kind: "uint", uintVal: patch.uintVal, strVal: "", boolVal: false };
  }
  if (patch.op === "setStr") {
    return { key: patch.key, kind: "str", uintVal: 0, strVal: patch.strVal, boolVal: false };
  }
  if (patch.op === "setBool") {
    return { key: patch.key, kind: "bool", uintVal: 0, strVal: "", boolVal: patch.boolVal };
  }
  return { key: patch.key, kind: "uint", uintVal: 0, strVal: "", boolVal: false };
}

function upsertSorted(entries: MapEntry[], entry: MapEntry): boolean {
  for (let i = 0; i < entries.length; i += 1) {
    const cmp = compareCodePoints(entry.key, entries[i].key);
    if (cmp < 0) {
      entries.splice(i, 0, entry);
      return true;
    }
    if (cmp === 0) {
      entries[i] = entry;
      return false;
    }
  }
  entries.push(entry);
  return true;
}

function deleteSorted(entries: MapEntry[], key: string): boolean {
  for (let i = 0; i < entries.length; i += 1) {
    const cmp = compareCodePoints(key, entries[i].key);
    if (cmp < 0) {
      return false;
    }
    if (cmp === 0) {
      entries.splice(i, 1);
      return true;
    }
  }
  return false;
}

export function evaluate(input: unknown): SpecOutput {
  validateInput(input);
  const map: MapEntry[] = [];
  for (const entry of input.target) {
    upsertSorted(map, normalizeEntry(entry));
  }
  const initialEntryCount = map.length;

  const traces: PatchTrace[] = [];
  let addedCount = 0;
  let updatedCount = 0;
  let removedCount = 0;
  let noopDeleteCount = 0;

  for (const patch of input.patch) {
    let outcome: PatchOutcome;
    if (patch.op === "deleteNull") {
      if (deleteSorted(map, patch.key)) {
        removedCount += 1;
        outcome = "removed";
      } else {
        noopDeleteCount += 1;
        outcome = "noopDelete";
      }
    } else if (upsertSorted(map, patchToEntry(patch))) {
      addedCount += 1;
      outcome = "added";
    } else {
      updatedCount += 1;
      outcome = "updated";
    }
    traces.push({ key: patch.key, op: patch.op, outcome });
  }

  return {
    initialEntryCount,
    finalEntries: map,
    finalEntryCount: map.length,
    traces,
    addedCount,
    updatedCount,
    removedCount,
    noopDeleteCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed);
}
