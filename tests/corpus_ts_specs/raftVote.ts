import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type RequestVote, type SpecInput } from "../../ts/specs/raftVote.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"initialState":{"currentTerm":2,"votedFor":null,"lastLogTerm":2,"lastLogIndex":5},"requests":[{"term":1,"candidateId":10,"lastLogTerm":3,"lastLogIndex":1},{"term":2,"candidateId":11,"lastLogTerm":2,"lastLogIndex":5},{"term":2,"candidateId":12,"lastLogTerm":3,"lastLogIndex":9},{"term":2,"candidateId":11,"lastLogTerm":2,"lastLogIndex":5},{"term":3,"candidateId":12,"lastLogTerm":2,"lastLogIndex":4},{"term":3,"candidateId":13,"lastLogTerm":3,"lastLogIndex":1},{"term":3,"candidateId":11,"lastLogTerm":3,"lastLogIndex":2}]}',
  '{"initialState":{"currentTerm":4,"votedFor":9,"lastLogTerm":3,"lastLogIndex":100},"requests":[{"term":5,"candidateId":1,"lastLogTerm":4,"lastLogIndex":0}]}',
  '{"initialState":{"currentTerm":9007199254740991,"votedFor":7,"lastLogTerm":10,"lastLogIndex":50},"requests":[{"term":9007199254740991,"candidateId":8,"lastLogTerm":99,"lastLogIndex":99},{"term":9007199254740991,"candidateId":7,"lastLogTerm":10,"lastLogIndex":49}]}',
  '{"initialState":{"currentTerm":0,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}',
];

export const invalidInputs: string[] = [
  '{"initialState":{"currentTerm":0,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[],"extra":1}',
  '{"initialState":{"currentTerm":9007199254740992,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}',
  '{"initialState":{"currentTerm":0,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[{"term":-1,"candidateId":1,"lastLogTerm":0,"lastLogIndex":0}]}',
  '{"initialState":{"currentTerm":1.5,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}',
  '{"initialState":{"currentTerm":1e1,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}',
  '{"initialState":{"currentTerm":-0,"votedFor":null,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}',
  '{"initialState":{"currentTerm":0,"lastLogTerm":0,"lastLogIndex":0},"requests":[]}',
];

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 20 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const candidateIdArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 4, arbitrary: fc.integer({ min: 0, max: 4 }) },
  { weight: 1, arbitrary: safeUintArb },
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    currentTerm: safeUintArb,
    votedFor: fc.option(candidateIdArb, { nil: null }),
    lastLogTerm: safeUintArb,
    lastLogIndex: safeUintArb,
    reqSpecs: fc.array(
      fc.record({
        termOp: fc.integer({ min: 0, max: 4 }),
        candidateId: candidateIdArb,
        logTermOp: fc.integer({ min: 0, max: 3 }),
        logIndexOp: fc.integer({ min: 0, max: 3 }),
        fallbackTerm: safeUintArb,
        fallbackLogTerm: safeUintArb,
        fallbackLogIndex: safeUintArb,
      }),
      { minLength: 0, maxLength: 16 },
    ),
  })
  .map(({ currentTerm, votedFor, lastLogTerm, lastLogIndex, reqSpecs }) => {
    let cursor = currentTerm;
    const requests: RequestVote[] = reqSpecs.map((spec) => {
      let term: number;
      if (spec.termOp === 0) {
        term = Math.max(0, cursor - 1);
      } else if (spec.termOp === 1 || spec.termOp === 2) {
        term = cursor;
      } else if (spec.termOp === 3) {
        cursor = Math.min(MAX_SAFE_INT, cursor + 1);
        term = cursor;
      } else {
        term = spec.fallbackTerm;
      }

      const reqLastLogTerm =
        spec.logTermOp === 0
          ? Math.max(0, lastLogTerm - 1)
          : spec.logTermOp === 1
            ? lastLogTerm
            : spec.logTermOp === 2
              ? Math.min(MAX_SAFE_INT, lastLogTerm + 1)
              : spec.fallbackLogTerm;

      const reqLastLogIndex =
        spec.logIndexOp === 0
          ? Math.max(0, lastLogIndex - 1)
          : spec.logIndexOp === 1
            ? lastLogIndex
            : spec.logIndexOp === 2
              ? Math.min(MAX_SAFE_INT, lastLogIndex + 1)
              : spec.fallbackLogIndex;

      return {
        term,
        candidateId: spec.candidateId,
        lastLogTerm: reqLastLogTerm,
        lastLogIndex: reqLastLogIndex,
      };
    });

    const payload: SpecInput = {
      initialState: {
        currentTerm,
        votedFor,
        lastLogTerm,
        lastLogIndex,
      },
      requests,
    };
    return JSON.stringify(payload);
  });
