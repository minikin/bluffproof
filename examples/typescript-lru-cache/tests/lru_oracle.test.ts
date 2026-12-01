import { spawn, type ChildProcessWithoutNullStreams } from "node:child_process";
import path from "node:path";
import readline from "node:readline";
import { fileURLToPath } from "node:url";
import fc from "fast-check";
import { afterAll, beforeAll, describe, expect, it } from "vitest";
import {
  evaluateSessionCache,
  type CacheOp,
  type OpKind,
  type SpecInput,
  type SpecOutput,
} from "../src/sessionCache.js";

type OracleWireResponse = SpecOutput | { error: string };

interface PendingRequest {
  resolve: (value: OracleWireResponse) => void;
  reject: (err: Error) => void;
}

class OracleClient {
  private readonly child: ChildProcessWithoutNullStreams;
  private readonly rl: readline.Interface;
  private readonly pending: PendingRequest[] = [];
  private stderrChunks: string[] = [];
  private closed = false;

  constructor(binPath: string) {
    this.child = spawn(binPath, [], { stdio: ["pipe", "pipe", "pipe"] });
    this.rl = readline.createInterface({
      input: this.child.stdout,
      crlfDelay: Infinity,
    });

    this.child.stderr.on("data", (chunk: Buffer) => {
      this.stderrChunks.push(chunk.toString("utf8"));
    });

    this.rl.on("line", (line: string) => {
      const next = this.pending.shift();
      if (!next) {
        return;
      }
      try {
        const parsed = JSON.parse(line) as OracleWireResponse;
        next.resolve(parsed);
      } catch (err) {
        next.reject(
          new Error(
            `invalid JSON from oracle: ${err instanceof Error ? err.message : String(err)}: ${line}`
          )
        );
      }
    });

    const failPending = (reason: string) => {
      this.closed = true;
      while (this.pending.length > 0) {
        const next = this.pending.shift();
        next?.reject(new Error(reason));
      }
    };

    this.child.on("error", (err) => {
      failPending(`oracle process error: ${err.message}`);
    });

    this.child.on("exit", (code, signal) => {
      const stderrText = this.stderrChunks.join("").trim();
      failPending(
        `oracle process exited unexpectedly (code=${String(code)}, signal=${String(signal)})${
          stderrText ? `: ${stderrText}` : ""
        }`
      );
    });
  }

  sendRaw(envelope: unknown): Promise<OracleWireResponse> {
    if (this.closed) {
      return Promise.reject(new Error("oracle process is already closed"));
    }
    return new Promise((resolve, reject) => {
      this.pending.push({ resolve, reject });
      this.child.stdin.write(`${JSON.stringify(envelope)}\n`, (err) => {
        if (err) {
          const idx = this.pending.findIndex((entry) => entry.resolve === resolve);
          if (idx >= 0) {
            this.pending.splice(idx, 1);
          }
          reject(err);
        }
      });
    });
  }

  async query(input: SpecInput): Promise<SpecOutput> {
    const response = await this.sendRaw({
      spec: "lru-session-cache",
      input,
    });
    if ("error" in response) {
      throw new Error(`oracle error: ${response.error}`);
    }
    return response;
  }

  async close(): Promise<void> {
    if (this.closed) {
      return;
    }
    this.closed = true;
    const exitPromise = new Promise<void>((resolve) => {
      this.child.once("exit", () => resolve());
    });
    this.rl.close();
    this.child.stdin.end();
    await Promise.race([
      exitPromise,
      new Promise<void>((resolve) => {
        setTimeout(() => {
          if (!this.child.killed) {
            this.child.kill("SIGTERM");
          }
          resolve();
        }, 2000);
      }),
    ]);
  }
}

function resolveOracleBin(): string {
  const fromEnv = process.env.BLUFFPROOF_ORACLE_BIN;
  if (fromEnv && fromEnv.trim().length > 0) {
    return fromEnv;
  }
  const here = path.dirname(fileURLToPath(import.meta.url));
  return path.resolve(here, "../formal/.lake/build/bin/bluffproof-oracle");
}

const opKindArb: fc.Arbitrary<OpKind> = fc.constantFrom("set", "get", "peek", "delete");

const opArb: fc.Arbitrary<CacheOp> = fc.record({
  kind: opKindArb,
  key: fc.integer({ min: 0, max: 7 }),
  value: fc.integer({ min: 0, max: 1000 }),
});

const specInputArb: fc.Arbitrary<SpecInput> = fc.record({
  capacity: fc.integer({ min: 1, max: 6 }),
  ops: fc.array(opArb, { minLength: 0, maxLength: 25 }),
});

describe("lru-session-cache differential verification against Lean oracle", () => {
  let oracle: OracleClient;

  beforeAll(() => {
    oracle = new OracleClient(resolveOracleBin());
  });

  afterAll(async () => {
    await oracle.close();
  });

  it("matches Lean oracle across 1000 random traces", async () => {
    await fc.assert(
      fc.asyncProperty(specInputArb, async (input) => {
        const expected = await oracle.query(input);
        const actual = evaluateSessionCache(input);
        expect(actual).toEqual(expected);
      }),
      { numRuns: 1000 }
    );
  });

  it("matches Lean oracle on eviction, get promotion vs peek, and delete", async () => {
    const traces: SpecInput[] = [
      {
        capacity: 2,
        ops: [
          { kind: "set", key: 1, value: 10 },
          { kind: "set", key: 2, value: 20 },
          { kind: "set", key: 3, value: 30 },
        ],
      },
      {
        capacity: 2,
        ops: [
          { kind: "set", key: 1, value: 10 },
          { kind: "set", key: 2, value: 20 },
          { kind: "peek", key: 1, value: 0 },
          { kind: "get", key: 1, value: 0 },
          { kind: "set", key: 3, value: 30 },
        ],
      },
      {
        capacity: 2,
        ops: [
          { kind: "set", key: 1, value: 10 },
          { kind: "set", key: 2, value: 20 },
          { kind: "delete", key: 1, value: 0 },
          { kind: "delete", key: 1, value: 0 },
          { kind: "get", key: 1, value: 0 },
        ],
      },
    ];

    for (const trace of traces) {
      const expected = await oracle.query(trace);
      const actual = evaluateSessionCache(trace);
      expect(actual).toEqual(expected);
    }
  });

  it("rejects capacity 0 in both the Lean oracle and TypeScript wrapper", async () => {
    const response = await oracle.sendRaw({
      spec: "lru-session-cache",
      input: { capacity: 0, ops: [] },
    });
    expect(response).toEqual({
      error: expect.stringContaining("capacity must be at least 1"),
    });
    expect(() => evaluateSessionCache({ capacity: 0, ops: [] })).toThrow(RangeError);
  });
});
