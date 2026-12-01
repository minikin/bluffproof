import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type LeaseOpKind, type LeaseOp } from "../../ts/specs/leaseLock.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"operations":[]}',
  '{"operations":[{"op":"acquire","clientId":1,"nowMs":100,"ttlMs":15},{"op":"renew","clientId":2,"nowMs":105,"ttlMs":10},{"op":"renew","clientId":1,"nowMs":108,"ttlMs":12},{"op":"acquire","clientId":3,"nowMs":119,"ttlMs":5},{"op":"renew","clientId":1,"nowMs":120,"ttlMs":10},{"op":"acquire","clientId":3,"nowMs":120,"ttlMs":7},{"op":"release","clientId":3,"nowMs":123,"ttlMs":0}]}',
  '{"operations":[{"op":"acquire","clientId":0,"nowMs":50,"ttlMs":0},{"op":"acquire","clientId":0,"nowMs":50,"ttlMs":20},{"op":"release","clientId":1,"nowMs":40,"ttlMs":0},{"op":"renew","clientId":0,"nowMs":30,"ttlMs":25},{"op":"release","clientId":0,"nowMs":75,"ttlMs":0}]}',
  '{"operations":[{"op":"acquire","clientId":9007199254740991,"nowMs":9007199254740990,"ttlMs":9007199254740991},{"op":"acquire","clientId":2,"nowMs":9007199254740991,"ttlMs":10}]}',
];

export const invalidInputs: string[] = [
  '{"operations":[],"extra":1}',
  '{"operations":[{"op":"acquire","clientId":1,"nowMs":9007199254740992,"ttlMs":10}]}',
  '{"operations":[{"op":"acquire","clientId":1,"nowMs":-1,"ttlMs":10}]}',
  '{"operations":[{"op":"acquire","clientId":1,"nowMs":10,"ttlMs":1.5}]}',
  '{"operations":[{"op":"acquire","clientId":1,"nowMs":1e1,"ttlMs":-0}]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 500 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const clientIdArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 5, arbitrary: fc.integer({ min: 0, max: 4 }) },
  { weight: 1, arbitrary: fc.constant(MAX_SAFE_INT) },
  { weight: 2, arbitrary: safeUintArb },
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .array(
    fc.record({
      op: fc.constantFrom<LeaseOpKind>("acquire", "renew", "release"),
      clientId: clientIdArb,
      timeStep: fc.oneof(
        { weight: 2, arbitrary: fc.constant({ kind: "same" as const }) },
        {
          weight: 4,
          arbitrary: fc
            .integer({ min: 1, max: 60 })
            .map((d) => ({ kind: "fwd" as const, d })),
        },
        {
          weight: 2,
          arbitrary: fc
            .integer({ min: 1, max: 40 })
            .map((d) => ({ kind: "skew" as const, d })),
        },
        {
          weight: 2,
          arbitrary: safeUintArb.map((t) => ({ kind: "exact" as const, t })),
        },
      ),
      ttlMs: fc.oneof(
        { weight: 1, arbitrary: fc.constant(0) },
        { weight: 5, arbitrary: fc.integer({ min: 1, max: 50 }) },
        { weight: 2, arbitrary: safeUintArb },
      ),
    }),
    { minLength: 0, maxLength: 24 },
  )
  .map((specs) => {
    let clock = 0;
    const operations: LeaseOp[] = specs.map(({ op, clientId, timeStep, ttlMs }) => {
      let nowMs: number;
      if (timeStep.kind === "same") {
        nowMs = clock;
      } else if (timeStep.kind === "fwd") {
        clock = Math.min(MAX_SAFE_INT, clock + timeStep.d);
        nowMs = clock;
      } else if (timeStep.kind === "skew") {
        nowMs = Math.max(0, clock - timeStep.d);
      } else {
        clock = Math.max(clock, timeStep.t);
        nowMs = timeStep.t;
      }
      return { op, clientId, nowMs, ttlMs };
    });
    return JSON.stringify({ operations });
  });
