import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "json-pointer";

export type ValueKind = "null" | "bool" | "uint" | "str" | "arr" | "obj";

export type LookupStatus =
  | "ok"
  | "invalidPointer"
  | "invalidEscape"
  | "danglingRef"
  | "notFound"
  | "invalidIndex"
  | "outOfBounds"
  | "typeMismatch";

export interface ObjEntry {
  key: string;
  nodeIdx: number;
}

export interface AstNode {
  kind: ValueKind;
  boolVal: boolean;
  uintVal: number;
  strVal: string;
  arrElems: number[];
  objEntries: ObjEntry[];
}

export interface SpecInput {
  nodes: AstNode[];
  rootIdx: number;
  pointer: string;
  rawTokens: string[];
}

export interface SpecOutput {
  status: LookupStatus;
  found: boolean;
  matchedNodeIdx: number;
  matchedKind: ValueKind;
  matchedBoolVal: boolean;
  matchedUintVal: number;
  matchedStrVal: string;
  parsedTokens: string[];
  escapedPointer: string;
  roundTripOk: boolean;
}

const VALID_KINDS = new Set<string>(["null", "bool", "uint", "str", "arr", "obj"]);
const TOP_KEYS = ["nodes", "rootIdx", "pointer", "rawTokens"] as const;
const NODE_KEYS = [
  "kind",
  "boolVal",
  "uintVal",
  "strVal",
  "arrElems",
  "objEntries",
] as const;
const ENTRY_KEYS = ["key", "nodeIdx"] as const;

function validateInput(input: unknown): asserts input is SpecInput {
  assertExactKeys("payload", input, TOP_KEYS);
  assertSafeUint("payload.rootIdx", input.rootIdx);
  if (typeof input.pointer !== "string") {
    throw new RangeError("payload.pointer must be a string");
  }
  if (!Array.isArray(input.rawTokens)) {
    throw new RangeError("payload.rawTokens must be an array");
  }
  for (let i = 0; i < input.rawTokens.length; i += 1) {
    if (typeof input.rawTokens[i] !== "string") {
      throw new RangeError(`payload.rawTokens[${i}] must be a string`);
    }
  }
  if (!Array.isArray(input.nodes)) {
    throw new RangeError("payload.nodes must be an array");
  }
  for (let i = 0; i < input.nodes.length; i += 1) {
    const ctx = `nodes[${i}]`;
    const node = input.nodes[i];
    assertExactKeys(ctx, node, NODE_KEYS);
    if (typeof node.kind !== "string" || !VALID_KINDS.has(node.kind)) {
      throw new RangeError(`${ctx}.kind must be a valid ValueKind`);
    }
    if (typeof node.boolVal !== "boolean") {
      throw new RangeError(`${ctx}.boolVal must be a boolean`);
    }
    assertSafeUint(`${ctx}.uintVal`, node.uintVal);
    if (typeof node.strVal !== "string") {
      throw new RangeError(`${ctx}.strVal must be a string`);
    }
    if (!Array.isArray(node.arrElems)) {
      throw new RangeError(`${ctx}.arrElems must be an array`);
    }
    for (let j = 0; j < node.arrElems.length; j += 1) {
      assertSafeUint(`${ctx}.arrElems[${j}]`, node.arrElems[j]);
    }
    if (!Array.isArray(node.objEntries)) {
      throw new RangeError(`${ctx}.objEntries must be an array`);
    }
    for (let j = 0; j < node.objEntries.length; j += 1) {
      const entryCtx = `${ctx}.objEntries[${j}]`;
      const entry = node.objEntries[j];
      assertExactKeys(entryCtx, entry, ENTRY_KEYS);
      if (typeof entry.key !== "string") {
        throw new RangeError(`${entryCtx}.key must be a string`);
      }
      assertSafeUint(`${entryCtx}.nodeIdx`, entry.nodeIdx);
    }
  }
}

function escapeToken(token: string): string {
  let out = "";
  for (const ch of token) {
    if (ch === "~") {
      out += "~0";
    } else if (ch === "/") {
      out += "~1";
    } else {
      out += ch;
    }
  }
  return out;
}

export function formatPointer(tokens: readonly string[]): string {
  let out = "";
  for (const tok of tokens) {
    out += `/${escapeToken(tok)}`;
  }
  return out;
}

function unescapeToken(
  raw: string,
): { ok: true; value: string } | { ok: false; status: LookupStatus } {
  let out = "";
  const chars = Array.from(raw);
  let i = 0;
  while (i < chars.length) {
    const ch = chars[i];
    if (ch === "~") {
      const next = chars[i + 1];
      if (next === "0") {
        out += "~";
        i += 2;
      } else if (next === "1") {
        out += "/";
        i += 2;
      } else {
        return { ok: false, status: "invalidEscape" };
      }
    } else {
      out += ch;
      i += 1;
    }
  }
  return { ok: true, value: out };
}

function parsePointer(
  pointer: string,
): { ok: true; tokens: string[] } | { ok: false; status: LookupStatus } {
  if (pointer === "") {
    return { ok: true, tokens: [] };
  }
  if (!pointer.startsWith("/")) {
    return { ok: false, status: "invalidPointer" };
  }
  const rawParts = pointer.slice(1).split("/");
  const tokens: string[] = [];
  for (const part of rawParts) {
    const res = unescapeToken(part);
    if (!res.ok) {
      return res;
    }
    tokens.push(res.value);
  }
  return { ok: true, tokens };
}

function parseArrayIndex(
  token: string,
): { ok: true; index: bigint } | { ok: false; status: LookupStatus } {
  if (token === "-") {
    return { ok: false, status: "notFound" };
  }
  if (token === "0") {
    return { ok: true, index: 0n };
  }
  if (!/^[1-9][0-9]*$/.test(token)) {
    return { ok: false, status: "invalidIndex" };
  }
  return { ok: true, index: BigInt(token) };
}

function lookupTokens(
  nodes: readonly AstNode[],
  startIdx: number,
  tokens: readonly string[],
): { ok: true; nodeIdx: number; node: AstNode } | { ok: false; status: LookupStatus } {
  let curIdx = startIdx;
  for (const tok of tokens) {
    if (curIdx >= nodes.length) {
      return { ok: false, status: "danglingRef" };
    }
    const node = nodes[curIdx];
    if (node.kind === "obj") {
      const entry = node.objEntries.find((item) => item.key === tok);
      if (entry === undefined) {
        return { ok: false, status: "notFound" };
      }
      curIdx = entry.nodeIdx;
    } else if (node.kind === "arr") {
      const idxRes = parseArrayIndex(tok);
      if (!idxRes.ok) {
        return idxRes;
      }
      if (idxRes.index >= BigInt(node.arrElems.length)) {
        return { ok: false, status: "outOfBounds" };
      }
      curIdx = node.arrElems[Number(idxRes.index)];
    } else {
      return { ok: false, status: "typeMismatch" };
    }
  }
  if (curIdx >= nodes.length) {
    return { ok: false, status: "danglingRef" };
  }
  return { ok: true, nodeIdx: curIdx, node: nodes[curIdx] };
}

function arraysEqual(a: readonly string[], b: readonly string[]): boolean {
  if (a.length !== b.length) {
    return false;
  }
  for (let i = 0; i < a.length; i += 1) {
    if (a[i] !== b[i]) {
      return false;
    }
  }
  return true;
}

function projectFailure(
  status: LookupStatus,
  parsedTokens: string[],
  escapedPointer: string,
  roundTripOk: boolean,
): SpecOutput {
  return {
    status,
    found: false,
    matchedNodeIdx: 0,
    matchedKind: "null",
    matchedBoolVal: false,
    matchedUintVal: 0,
    matchedStrVal: "",
    parsedTokens,
    escapedPointer,
    roundTripOk,
  };
}

export function evaluate(input: unknown): SpecOutput {
  validateInput(input);
  const escapedPointer = formatPointer(input.rawTokens);
  const rtParsed = parsePointer(escapedPointer);
  const roundTripOk = rtParsed.ok && arraysEqual(rtParsed.tokens, input.rawTokens);

  const parsed = parsePointer(input.pointer);
  if (!parsed.ok) {
    return projectFailure(parsed.status, [], escapedPointer, roundTripOk);
  }

  const lookup = lookupTokens(input.nodes, input.rootIdx, parsed.tokens);
  if (!lookup.ok) {
    return projectFailure(lookup.status, parsed.tokens, escapedPointer, roundTripOk);
  }

  const { nodeIdx, node } = lookup;
  return {
    status: "ok",
    found: true,
    matchedNodeIdx: nodeIdx,
    matchedKind: node.kind,
    matchedBoolVal: node.kind === "bool" ? node.boolVal : false,
    matchedUintVal: node.kind === "uint" ? node.uintVal : 0,
    matchedStrVal: node.kind === "str" ? node.strVal : "",
    parsedTokens: parsed.tokens,
    escapedPointer,
    roundTripOk,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed);
}
