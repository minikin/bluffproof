import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "ring-buffer";

export type OpKind = "push" | "pushOverwrite" | "pop";
export type StepOutcome =
  | "pushed"
  | "overwritten"
  | "popped"
  | "rejectedFull"
  | "rejectedEmpty";

export interface RingOp {
  kind: OpKind;
  value: number;
}

export interface StepRecord {
  kind: OpKind;
  outcome: StepOutcome;
  hasValue: boolean;
  value: number;
  len: number;
}

export interface SpecInput {
  capacity: number;
  ops: RingOp[];
}

export interface SpecOutput {
  finalItems: number[];
  finalLen: number;
  poppedValues: number[];
  droppedValues: number[];
  steps: StepRecord[];
  pushedCount: number;
  overwrittenCount: number;
  poppedCount: number;
  rejectedCount: number;
}

const TOP_KEYS = ["capacity", "ops"] as const;
const OP_KEYS = ["kind", "value"] as const;
const VALID_KINDS = new Set<string>(["push", "pushOverwrite", "pop"]);

function validateOp(raw: unknown, ctx: string): asserts raw is RingOp {
  assertExactKeys(ctx, raw, OP_KEYS);
  if (typeof raw.kind !== "string" || !VALID_KINDS.has(raw.kind)) {
    throw new RangeError(`${ctx}.kind must be push, pushOverwrite, or pop`);
  }
  assertSafeUint(`${ctx}.value`, raw.value);
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  assertSafeUint("payload.capacity", input.capacity);
  if (!Array.isArray(input.ops)) {
    throw new RangeError("payload.ops must be an array");
  }
  for (let i = 0; i < input.ops.length; i += 1) {
    validateOp(input.ops[i], `ops[${i}]`);
  }

  const queue: number[] = [];
  const poppedValues: number[] = [];
  const droppedValues: number[] = [];
  const steps: StepRecord[] = [];
  let pushedCount = 0;
  let overwrittenCount = 0;
  let poppedCount = 0;
  let rejectedCount = 0;

  for (const op of input.ops) {
    if (op.kind === "push") {
      if (queue.length < input.capacity) {
        queue.push(op.value);
        pushedCount += 1;
        steps.push({
          kind: op.kind,
          outcome: "pushed",
          hasValue: false,
          value: 0,
          len: queue.length,
        });
      } else {
        rejectedCount += 1;
        steps.push({
          kind: op.kind,
          outcome: "rejectedFull",
          hasValue: false,
          value: 0,
          len: queue.length,
        });
      }
    } else if (op.kind === "pushOverwrite") {
      if (input.capacity === 0) {
        rejectedCount += 1;
        steps.push({
          kind: op.kind,
          outcome: "rejectedFull",
          hasValue: false,
          value: 0,
          len: queue.length,
        });
      } else if (queue.length < input.capacity) {
        queue.push(op.value);
        pushedCount += 1;
        steps.push({
          kind: op.kind,
          outcome: "pushed",
          hasValue: false,
          value: 0,
          len: queue.length,
        });
      } else {
        const oldest = queue.shift();
        if (oldest !== undefined) {
          queue.push(op.value);
          droppedValues.push(oldest);
          overwrittenCount += 1;
          steps.push({
            kind: op.kind,
            outcome: "overwritten",
            hasValue: true,
            value: oldest,
            len: queue.length,
          });
        } else {
          rejectedCount += 1;
          steps.push({
            kind: op.kind,
            outcome: "rejectedFull",
            hasValue: false,
            value: 0,
            len: 0,
          });
        }
      }
    } else {
      const oldest = queue.shift();
      if (oldest !== undefined) {
        poppedValues.push(oldest);
        poppedCount += 1;
        steps.push({
          kind: op.kind,
          outcome: "popped",
          hasValue: true,
          value: oldest,
          len: queue.length,
        });
      } else {
        rejectedCount += 1;
        steps.push({
          kind: op.kind,
          outcome: "rejectedEmpty",
          hasValue: false,
          value: 0,
          len: 0,
        });
      }
    }
  }

  return {
    finalItems: queue,
    finalLen: queue.length,
    poppedValues,
    droppedValues,
    steps,
    pushedCount,
    overwrittenCount,
    poppedCount,
    rejectedCount,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
