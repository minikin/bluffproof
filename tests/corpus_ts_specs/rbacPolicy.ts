import fc from "fast-check";
import { SPEC_SLUG, evaluateWire, type Effect } from "../../ts/specs/rbacPolicy.js";

export { SPEC_SLUG, evaluateWire };
export const boundaryInputs: string[] = [
  '{"rules":[{"effect":"allow","action":"s3:*","resource":"arn:aws:s3:::bucket/*"},{"effect":"deny","action":"s3:DeleteObject","resource":"arn:aws:s3:::bucket/*"},{"effect":"allow","action":"*","resource":"*"}],"query":{"action":"s3:DeleteObject","resource":"arn:aws:s3:::bucket/secret.txt"}}',
  '{"rules":[{"effect":"deny","action":"s3:Put*","resource":"arn:aws:s3:::bucket/*"},{"effect":"allow","action":"s3:Get*","resource":"arn:aws:s3:::bucket/logs/*.json"}],"query":{"action":"s3:GetObject","resource":"arn:aws:s3:::bucket/logs/app.json"}}',
  '{"rules":[{"effect":"allow","action":"ec2:*","resource":"prod/*"},{"effect":"allow","action":"s3:GetObject","resource":"dev/*"}],"query":{"action":"ec2:StartInstances","resource":"staging/vm-1"}}',
  '{"rules":[],"query":{"action":"iam:ListUsers","resource":"*"}}',
];

export const invalidInputs: string[] = [
  '{"rules":[],"query":{"action":"read","resource":"doc"},"extra":1}',
  '{"rules":[],"query":{"action":"read","resource":"doc"},"extra":9007199254740992}',
  '{"rules":[],"query":{"action":-1,"resource":"doc"}}',
  '{"rules":[],"query":{"action":1.5,"resource":"doc"}}',
  '{"rules":[],"query":{"action":1e1,"resource":"doc"}}',
  '{"rules":[],"query":{"action":-0,"resource":"doc"}}',
  '{"rules":[{"effect":"permit","action":"*","resource":"*"}],"query":{"action":"read","resource":"doc"}}',
];

const patternChars = ["a", "b", "*", ":", "/"] as const;
const smallWildcardStrArb: fc.Arbitrary<string> = fc
  .array(fc.constantFrom(...patternChars), { minLength: 0, maxLength: 8 })
  .map((chars) => chars.join(""));

const actionArb: fc.Arbitrary<string> = fc.oneof(
  {
    weight: 3,
    arbitrary: fc.constantFrom(
      "",
      "*",
      "s3:*",
      "s3:Get*",
      "s3:GetObject",
      "s3:PutObject",
      "s3:DeleteObject",
      "ec2:RunInstances",
      "iam:*",
    ),
  },
  { weight: 1, arbitrary: smallWildcardStrArb },
);

const resourceArb: fc.Arbitrary<string> = fc.oneof(
  {
    weight: 3,
    arbitrary: fc.constantFrom(
      "",
      "*",
      "bucket/*",
      "bucket/logs/*",
      "bucket/logs/app.json",
      "bucket/secret.txt",
      "prod/*",
      "prod/db",
      "*.json",
    ),
  },
  { weight: 1, arbitrary: smallWildcardStrArb },
);

export const inputJsonArb: fc.Arbitrary<string> = fc
  .record({
    rules: fc.array(
      fc.record({
        effect: fc.constantFrom<Effect>("allow", "deny"),
        action: actionArb,
        resource: resourceArb,
      }),
      { minLength: 0, maxLength: 12 },
    ),
    query: fc.record({
      action: actionArb,
      resource: resourceArb,
    }),
  })
  .map((payload) => JSON.stringify(payload));
