import {
  MAX_SAFE_INT,
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "double-entry-ledger";

export type TransferStatus =
  | "applied"
  | "outOfBounds"
  | "selfTransfer"
  | "insufficientBalance"
  | "balanceOverflow";

export interface Transfer {
  fromIdx: number;
  toIdx: number;
  amount: number;
}

export interface TransferStep {
  fromIdx: number;
  toIdx: number;
  amount: number;
  status: TransferStatus;
  applied: boolean;
  balances: number[];
}

export interface SpecInput {
  initialBalances: number[];
  transfers: Transfer[];
}

export interface SpecOutput {
  accountCount: number;
  finalBalances: number[];
  initialTotal: number;
  finalTotal: number;
  steps: TransferStep[];
  appliedCount: number;
  rejectedCount: number;
}

const TOP_KEYS = ["initialBalances", "transfers"] as const;
const TRANSFER_KEYS = ["fromIdx", "toIdx", "amount"] as const;

function validateBalances(raw: unknown): asserts raw is number[] {
  if (!Array.isArray(raw)) {
    throw new RangeError("initialBalances must be an array");
  }
  for (let i = 0; i < raw.length; i += 1) {
    assertSafeUint(`initialBalances[${i}]`, raw[i]);
  }
}

function validateTransfer(raw: unknown, ctx: string): asserts raw is Transfer {
  assertExactKeys(ctx, raw, TRANSFER_KEYS);
  assertSafeUint(`${ctx}.fromIdx`, raw.fromIdx);
  assertSafeUint(`${ctx}.toIdx`, raw.toIdx);
  assertSafeUint(`${ctx}.amount`, raw.amount);
}

export function clampedTotal(balances: readonly number[]): number {
  const cap = BigInt(MAX_SAFE_INT);
  let sum = 0n;
  for (const bal of balances) {
    sum += BigInt(bal);
    if (sum >= cap) {
      return MAX_SAFE_INT;
    }
  }
  return Number(sum);
}

export function stepTransfer(
  balances: number[],
  tx: Transfer,
): TransferStep {
  let status: TransferStatus;
  if (tx.fromIdx >= balances.length || tx.toIdx >= balances.length) {
    status = "outOfBounds";
  } else if (tx.fromIdx === tx.toIdx) {
    status = "selfTransfer";
  } else if (balances[tx.fromIdx] < tx.amount) {
    status = "insufficientBalance";
  } else {
    const credited = BigInt(balances[tx.toIdx]) + BigInt(tx.amount);
    if (credited > BigInt(MAX_SAFE_INT)) {
      status = "balanceOverflow";
    } else {
      balances[tx.fromIdx] -= tx.amount;
      balances[tx.toIdx] = Number(credited);
      status = "applied";
    }
  }

  return {
    fromIdx: tx.fromIdx,
    toIdx: tx.toIdx,
    amount: tx.amount,
    status,
    applied: status === "applied",
    balances: [...balances],
  };
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  validateBalances(input.initialBalances);
  if (!Array.isArray(input.transfers)) {
    throw new RangeError("transfers must be an array");
  }
  for (let i = 0; i < input.transfers.length; i += 1) {
    validateTransfer(input.transfers[i], `transfers[${i}]`);
  }

  const initialTotal = clampedTotal(input.initialBalances);
  const balances = [...input.initialBalances];
  const steps: TransferStep[] = [];
  let appliedCount = 0;
  let rejectedCount = 0;

  for (const tx of input.transfers) {
    const rec = stepTransfer(balances, tx);
    if (rec.applied) {
      appliedCount += 1;
    } else {
      rejectedCount += 1;
    }
    steps.push(rec);
  }

  return {
    accountCount: input.initialBalances.length,
    finalBalances: balances,
    initialTotal,
    finalTotal: clampedTotal(balances),
    steps,
    appliedCount,
    rejectedCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
