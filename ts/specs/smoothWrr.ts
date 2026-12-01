import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "smooth-wrr";

export type ConfigStatus = "valid" | "emptyNodes" | "zeroWeight";
export type WeightSign = "nonNegative" | "negative";

export interface NodeWeight {
  nodeId: number;
  weight: number;
}

export interface RouteRequest {
  requestId: number;
}

export interface SignedWeight {
  sign: WeightSign;
  magnitudeCapped: number;
  overflowed: boolean;
}

export interface WrrStep {
  requestId: number;
  selectedIndex: number;
  selectedNodeId: number;
  currentWeights: SignedWeight[];
}

export interface SpecInput {
  nodes: NodeWeight[];
  requests: RouteRequest[];
}

export interface SpecOutput {
  status: ConfigStatus;
  totalWeightCapped: number;
  totalWeightOverflowed: boolean;
  selectedNodeIds: number[];
  finalWeights: SignedWeight[];
  steps: WrrStep[];
  zeroSumInvariant: boolean;
}

const TOP_KEYS = ["nodes", "requests"] as const;
const NODE_KEYS = ["nodeId", "weight"] as const;
const REQ_KEYS = ["requestId"] as const;

function validateNode(node: unknown, ctx: string): asserts node is NodeWeight {
  assertExactKeys(ctx, node, NODE_KEYS);
  assertSafeUint(`${ctx}.nodeId`, node.nodeId);
  assertSafeUint(`${ctx}.weight`, node.weight);
}

function validateRequest(req: unknown, ctx: string): asserts req is RouteRequest {
  assertExactKeys(ctx, req, REQ_KEYS);
  assertSafeUint(`${ctx}.requestId`, req.requestId);
}

export function toSignedWeight(value: bigint): SignedWeight {
  const cap = BigInt(MAX_SAFE_INT);
  const sign: WeightSign = value < 0n ? "negative" : "nonNegative";
  const mag = value < 0n ? -value : value;
  return {
    sign,
    magnitudeCapped: Number(mag < cap ? mag : cap),
    overflowed: mag > cap,
  };
}

function stepWeights(
  nodes: readonly NodeWeight[],
  totalWeight: bigint,
  cw: bigint[],
): number {
  for (let i = 0; i < nodes.length; i += 1) {
    cw[i] += BigInt(nodes[i].weight);
  }
  let bestIdx = 0;
  let bestVal = cw[0];
  for (let i = 1; i < cw.length; i += 1) {
    if (cw[i] > bestVal) {
      bestIdx = i;
      bestVal = cw[i];
    }
  }
  cw[bestIdx] -= totalWeight;
  return bestIdx;
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  if (!Array.isArray(input.nodes)) {
    throw new RangeError("payload.nodes must be an array");
  }
  for (let i = 0; i < input.nodes.length; i += 1) {
    validateNode(input.nodes[i], `nodes[${i}]`);
  }
  if (!Array.isArray(input.requests)) {
    throw new RangeError("payload.requests must be an array");
  }
  for (let i = 0; i < input.requests.length; i += 1) {
    validateRequest(input.requests[i], `requests[${i}]`);
  }

  if (input.nodes.length === 0) {
    return {
      status: "emptyNodes",
      totalWeightCapped: 0,
      totalWeightOverflowed: false,
      selectedNodeIds: [],
      finalWeights: [],
      steps: [],
      zeroSumInvariant: true,
    };
  }
  if (input.nodes.some((n) => n.weight === 0)) {
    return {
      status: "zeroWeight",
      totalWeightCapped: 0,
      totalWeightOverflowed: false,
      selectedNodeIds: [],
      finalWeights: [],
      steps: [],
      zeroSumInvariant: true,
    };
  }

  let totalWeight = 0n;
  for (const node of input.nodes) {
    totalWeight += BigInt(node.weight);
  }
  const cap = BigInt(MAX_SAFE_INT);
  const totalWeightCapped = Number(totalWeight < cap ? totalWeight : cap);
  const totalWeightOverflowed = totalWeight > cap;

  const cw: bigint[] = new Array(input.nodes.length).fill(0n);
  const selectedNodeIds: number[] = [];
  const steps: WrrStep[] = [];

  for (const req of input.requests) {
    const bestIdx = stepWeights(input.nodes, totalWeight, cw);
    const nodeId = input.nodes[bestIdx].nodeId;
    selectedNodeIds.push(nodeId);
    steps.push({
      requestId: req.requestId,
      selectedIndex: bestIdx,
      selectedNodeId: nodeId,
      currentWeights: cw.map(toSignedWeight),
    });
  }

  const zeroSumInvariant = cw.reduce((acc, w) => acc + w, 0n) === 0n;

  return {
    status: "valid",
    totalWeightCapped,
    totalWeightOverflowed,
    selectedNodeIds,
    finalWeights: cw.map(toSignedWeight),
    steps,
    zeroSumInvariant,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
