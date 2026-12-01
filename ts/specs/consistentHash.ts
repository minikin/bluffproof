import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "consistent-hash";

export interface VNode {
  hash: number;
  nodeId: number;
}

export interface SpecInput {
  vnodes: VNode[];
  keyHash: number;
  replicationFactor: number;
}

export interface SpecOutput {
  replicas: number[];
  distinctNodeCount: number;
  returnedCount: number;
  startIndex: number;
  wrappedStart: boolean;
}

const TOP_KEYS = ["vnodes", "keyHash", "replicationFactor"] as const;
const VNODE_KEYS = ["hash", "nodeId"] as const;

function validateVNode(raw: unknown, ctx: string): asserts raw is VNode {
  assertExactKeys(ctx, raw, VNODE_KEYS);
  assertSafeUint(`${ctx}.hash`, raw.hash);
  assertSafeUint(`${ctx}.nodeId`, raw.nodeId);
}

function findStart(keyHash: number, ring: readonly VNode[]): [number, boolean] {
  if (ring.length === 0) {
    return [0, false];
  }
  for (let i = 0; i < ring.length; i += 1) {
    if (keyHash <= ring[i].hash) {
      return [i, false];
    }
  }
  return [0, true];
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  if (!Array.isArray(input.vnodes)) {
    throw new RangeError("payload.vnodes must be an array");
  }
  for (let i = 0; i < input.vnodes.length; i += 1) {
    validateVNode(input.vnodes[i], `vnodes[${i}]`);
  }
  assertSafeUint("payload.keyHash", input.keyHash);
  assertSafeUint("payload.replicationFactor", input.replicationFactor);

  const ring = [...input.vnodes].sort((a, b) =>
    a.hash < b.hash ? -1 : a.hash > b.hash ? 1 : 0,
  );
  const [startIndex, wrappedStart] = findStart(input.keyHash, ring);

  const distinctSet = new Set<number>();
  for (const vnode of ring) {
    distinctSet.add(vnode.nodeId);
  }
  const distinctNodeCount = distinctSet.size;
  const limit = Math.min(input.replicationFactor, distinctNodeCount);

  const replicas: number[] = [];
  if (limit > 0 && ring.length > 0) {
    const selected = new Set<number>();
    const rotated = [...ring.slice(startIndex), ...ring.slice(0, startIndex)];
    for (const vnode of rotated) {
      if (replicas.length >= limit) {
        break;
      }
      if (!selected.has(vnode.nodeId)) {
        selected.add(vnode.nodeId);
        replicas.push(vnode.nodeId);
      }
    }
  }

  return {
    replicas,
    distinctNodeCount,
    returnedCount: replicas.length,
    startIndex,
    wrappedStart,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
