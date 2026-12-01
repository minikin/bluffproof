import fc from "fast-check";
import { MAX_SAFE_INT } from "../../ts/wire.js";
import { SPEC_SLUG, evaluateWire, type OrSetOpKind, type TagPair, type OrSetOp } from "../../ts/specs/orSet.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"initial":{"live":[],"tombstones":[]},"operations":[]}',
  '{"initial":{"live":[{"elem":10,"tag":1}],"tombstones":[]},"operations":[{"kind":"add","elem":20,"peerLive":[],"peerTombstones":[]},{"kind":"remove","elem":10,"peerLive":[],"peerTombstones":[]},{"kind":"remove","elem":99,"peerLive":[],"peerTombstones":[]},{"kind":"merge","elem":0,"peerLive":[{"elem":10,"tag":3},{"elem":30,"tag":4}],"peerTombstones":[{"elem":20,"tag":2}]}]}',
  '{"initial":{"live":[],"tombstones":[]},"operations":[{"kind":"add","elem":5,"peerLive":[],"peerTombstones":[]},{"kind":"remove","elem":5,"peerLive":[],"peerTombstones":[]},{"kind":"add","elem":5,"peerLive":[],"peerTombstones":[]}]}',
  '{"initial":{"live":[{"elem":7,"tag":9007199254740991},{"elem":7,"tag":9007199254740991}],"tombstones":[{"elem":8,"tag":4}]},"operations":[{"kind":"add","elem":9,"peerLive":[],"peerTombstones":[]},{"kind":"merge","elem":0,"peerLive":[{"elem":8,"tag":4}],"peerTombstones":[]}]}',
];

export const invalidInputs: string[] = [
  '{"initial":{"live":[],"tombstones":[]},"operations":[],"extra":1}',
  '{"initial":{"live":[{"elem":1,"tag":9007199254740992}],"tombstones":[]},"operations":[]}',
  '{"initial":{"live":[],"tombstones":[]},"operations":[{"kind":"add","elem":-1,"peerLive":[],"peerTombstones":[]}]}',
  '{"initial":{"live":[{"elem":1.5,"tag":0}],"tombstones":[]},"operations":[]}',
  '{"initial":{"live":[],"tombstones":[]},"operations":[{"kind":"remove","elem":1e1,"peerLive":[],"peerTombstones":[]}]}',
];

const elemArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, MAX_SAFE_INT) },
  { weight: 5, arbitrary: fc.integer({ min: 0, max: 7 }) },
  { weight: 1, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const tagArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 2, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT - 1, MAX_SAFE_INT) },
  { weight: 5, arbitrary: fc.integer({ min: 1, max: 30 }) },
  { weight: 1, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const pairArb: fc.Arbitrary<TagPair> = fc.record({
  elem: elemArb,
  tag: tagArb,
});

const opArb: fc.Arbitrary<OrSetOp> = fc.record({
  kind: fc.constantFrom<OrSetOpKind>("add", "remove", "merge"),
  elem: elemArb,
  peerLive: fc.array(pairArb, { minLength: 0, maxLength: 4 }),
  peerTombstones: fc.array(pairArb, { minLength: 0, maxLength: 4 }),
});

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    initial: fc.record({
      live: fc.array(pairArb, { minLength: 0, maxLength: 5 }),
      tombstones: fc.array(pairArb, { minLength: 0, maxLength: 4 }),
    }),
    operations: fc.array(opArb, { minLength: 0, maxLength: 14 }),
  })
  .map((input) => JSON.stringify(input));
