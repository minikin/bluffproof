import { spawn, type ChildProcessByStdio } from "node:child_process";
import readline from "node:readline";
import type { Readable, Writable } from "node:stream";
import fc from "fast-check";
import { afterAll, beforeAll, describe, expect, it } from "vitest";
import {
  MAX_SAFE_INT,
  evaluate as evaluateTokenBucket,
  evaluateWire,
  type Config,
  type OracleRequest,
  type OracleResponse,
  type Request,
} from "../ts/tokenBucket.js";
import { reportComparison, resolveOracleBin } from "./oracle_bin.js";

function evaluate(request: OracleRequest): OracleResponse {
  const actual = evaluateTokenBucket(request);
  reportComparison("token-bucket", JSON.stringify(request), actual);
  return actual;
}

const ORACLE_QUERY_TIMEOUT_MS = 30_000;

interface PendingWaiter {
  resolve: (line: string) => void;
  reject: (reason: Error) => void;
  timer: NodeJS.Timeout;
}

class LeanOracleClient {
  private readonly binaryPath: string;
  private proc: ChildProcessByStdio<Writable, Readable, null> | null = null;
  private rl: readline.Interface | null = null;
  private readonly pending: PendingWaiter[] = [];
  private writeChain: Promise<void> = Promise.resolve();
  private fatalError: Error | null = null;
  private closing = false;
  private exited = false;
  private exitPromise: Promise<void> | null = null;

  constructor(binaryPath: string) {
    this.binaryPath = binaryPath;
  }

  async start(): Promise<void> {
    // Inherit stderr so unexpected Lean diagnostics surface immediately instead of filling an unread pipe.
    const proc = spawn(this.binaryPath, [], {
      stdio: ["pipe", "pipe", "inherit"],
    });
    this.proc = proc;

    const rl = readline.createInterface({
      input: proc.stdout,
      crlfDelay: Infinity,
    });
    this.rl = rl;

    this.exitPromise = new Promise<void>((resolveExit) => {
      proc.once("close", (code, signal) => {
        this.exited = true;
        if (!this.closing) {
          this.failAll(
            new Error(
              `Lean oracle exited unexpectedly (code=${String(code)}, signal=${String(signal)})`,
            ),
          );
        }
        resolveExit();
      });
    });

    proc.on("error", (err) => {
      if (proc.pid === undefined) {
        this.exited = true;
      }
      this.failAll(new Error(`Lean oracle process error: ${err.message}`));
    });

    proc.stdin.on("error", (err) => {
      if (!this.closing) {
        this.failAll(new Error(`Lean oracle stdin error: ${err.message}`));
      }
    });

    rl.on("line", (line: string) => {
      const waiter = this.pending.shift();
      if (!waiter) {
        if (!this.closing) {
          this.fatalError = new Error(
            `Lean oracle emitted unexpected stdout line: ${line}`,
          );
        }
        return;
      }
      clearTimeout(waiter.timer);
      waiter.resolve(line);
    });

    rl.on("close", () => {
      if (!this.closing) {
        this.failAll(new Error("Lean oracle stdout stream closed unexpectedly"));
      }
    });

    await new Promise<void>((resolveStart, rejectStart) => {
      const onSpawn = () => {
        cleanup();
        resolveStart();
      };
      const onError = (err: Error) => {
        cleanup();
        rejectStart(
          new Error(
            `Failed to start Lean oracle at ${this.binaryPath}: ${err.message}`,
          ),
        );
      };
      const onEarlyExit = (
        code: number | null,
        signal: NodeJS.Signals | null,
      ) => {
        cleanup();
        rejectStart(
          new Error(
            `Lean oracle exited during startup (code=${String(code)}, signal=${String(signal)})`,
          ),
        );
      };
      const cleanup = () => {
        proc.off("spawn", onSpawn);
        proc.off("error", onError);
        proc.off("exit", onEarlyExit);
      };
      proc.once("spawn", onSpawn);
      proc.once("error", onError);
      proc.once("exit", onEarlyExit);
    });
  }

  sendRawLine(rawLine: string): Promise<string> {
    return new Promise<string>((resolve, reject) => {
      // Serialize queue insertion and stdin writes so FIFO pending waiters always match line order.
      this.writeChain = this.writeChain.then(
        () =>
          new Promise<void>((stepDone) => {
            if (this.fatalError) {
              reject(this.fatalError);
              stepDone();
              return;
            }
            if (this.closing || this.exited || !this.proc) {
              reject(new Error("Lean oracle process is not running"));
              stepDone();
              return;
            }

            const proc = this.proc;
            const payload = `${rawLine}\n`;
            const waiter: PendingWaiter = {
              resolve,
              reject,
              timer: setTimeout(() => {
                const idx = this.pending.indexOf(waiter);
                if (idx !== -1) {
                  this.pending.splice(idx, 1);
                }
                const timeoutErr = new Error(
                  `Lean oracle timed out after ${ORACLE_QUERY_TIMEOUT_MS}ms waiting for response`,
                );
                if (!this.exited && proc.exitCode === null && proc.signalCode === null) {
                  proc.kill("SIGKILL");
                }
                reject(timeoutErr);
                this.failAll(timeoutErr);
              }, ORACLE_QUERY_TIMEOUT_MS),
            };
            this.pending.push(waiter);

            let settledStep = false;
            const finishStep = () => {
              if (!settledStep) {
                settledStep = true;
                proc.stdin.off("drain", onDrain);
                proc.stdin.off("error", onStreamAbort);
                proc.stdin.off("close", onStreamAbort);
                stepDone();
              }
            };
            const onDrain = () => {
              finishStep();
            };
            const onStreamAbort = () => {
              finishStep();
            };

            const canWriteMore = proc.stdin.write(payload, "utf8", (err) => {
              if (err) {
                clearTimeout(waiter.timer);
                const idx = this.pending.indexOf(waiter);
                if (idx !== -1) {
                  this.pending.splice(idx, 1);
                }
                reject(
                  new Error(
                    `Failed to write to Lean oracle stdin: ${err.message}`,
                  ),
                );
                finishStep();
              }
            });

            if (canWriteMore) {
              finishStep();
            } else {
              proc.stdin.once("drain", onDrain);
              proc.stdin.once("error", onStreamAbort);
              proc.stdin.once("close", onStreamAbort);
            }
          }),
      );
    });
  }

  async evaluate(req: OracleRequest): Promise<OracleResponse> {
    // The envelope names the route, so `bluffproof verify` can credit the reply to TokenBucket.
    const line = await this.sendRawLine(JSON.stringify({ spec: "token-bucket", input: req }));
    let parsed: unknown;
    try {
      parsed = JSON.parse(line);
    } catch (err) {
      const message = err instanceof Error ? err.message : String(err);
      throw new Error(`Lean oracle emitted invalid JSON (${message}): ${line}`);
    }

    if (
      parsed !== null &&
      typeof parsed === "object" &&
      "error" in parsed &&
      !("decisions" in parsed)
    ) {
      const errorField = (parsed as { error: unknown }).error;
      throw new Error(`Lean oracle returned error: ${String(errorField)}`);
    }

    return parsed as OracleResponse;
  }

  async close(): Promise<void> {
    this.closing = true;
    while (this.pending.length > 0) {
      const waiter = this.pending.shift();
      if (waiter) {
        clearTimeout(waiter.timer);
        waiter.reject(new Error("Lean oracle closed with pending requests"));
      }
    }

    if (this.rl) {
      this.rl.close();
      this.rl = null;
    }

    const proc = this.proc;
    if (!proc) {
      return;
    }

    if (!proc.stdin.destroyed && !proc.stdin.writableEnded) {
      proc.stdin.end();
    }

    if (
      this.exited ||
      proc.exitCode !== null ||
      proc.signalCode !== null ||
      proc.pid === undefined
    ) {
      this.proc = null;
      return;
    }

    let termTimer: NodeJS.Timeout | undefined;
    let killTimer: NodeJS.Timeout | undefined;
    let hardDeadlineTimer: NodeJS.Timeout | undefined;

    await new Promise<void>((resolve) => {
      let resolved = false;
      const done = () => {
        if (resolved) return;
        resolved = true;
        if (termTimer) clearTimeout(termTimer);
        if (killTimer) clearTimeout(killTimer);
        if (hardDeadlineTimer) clearTimeout(hardDeadlineTimer);
        resolve();
      };

      void this.exitPromise?.then(done);

      termTimer = setTimeout(() => {
        if (!this.exited && proc.exitCode === null && proc.signalCode === null) {
          proc.kill("SIGTERM");
          killTimer = setTimeout(() => {
            if (
              !this.exited &&
              proc.exitCode === null &&
              proc.signalCode === null
            ) {
              proc.kill("SIGKILL");
            }
            done();
          }, 1000);
        }
      }, 2000);

      hardDeadlineTimer = setTimeout(() => {
        if (!this.exited && proc.exitCode === null && proc.signalCode === null) {
          proc.kill("SIGKILL");
        }
        done();
      }, 3500);
    });

    this.proc = null;
  }

  private failAll(err: Error): void {
    if (!this.fatalError) {
      this.fatalError = err;
    }
    while (this.pending.length > 0) {
      const waiter = this.pending.shift();
      if (waiter) {
        clearTimeout(waiter.timer);
        waiter.reject(this.fatalError);
      }
    }
  }
}

const safeUintArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 3, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT) },
  { weight: 3, arbitrary: fc.integer({ min: 0, max: 100 }) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const requestIdArb: fc.Arbitrary<number> = fc.oneof(
  { weight: 5, arbitrary: fc.integer({ min: 0, max: 5 }) },
  { weight: 1, arbitrary: fc.constantFrom(0, 1, MAX_SAFE_INT) },
  { weight: 2, arbitrary: fc.integer({ min: 0, max: MAX_SAFE_INT }) },
);

const configArb: fc.Arbitrary<Config> = fc
  .record({
    capacity: safeUintArb,
    refillPerMs: safeUintArb,
    initialTimeMs: safeUintArb,
    forceOverfill: fc.boolean(),
  })
  .chain(({ capacity, refillPerMs, initialTimeMs, forceOverfill }) => {
    const initialTokensArb =
      forceOverfill && capacity < MAX_SAFE_INT
        ? fc.oneof(
            fc.constant(capacity + 1),
            fc.constant(MAX_SAFE_INT),
            fc.integer({ min: capacity + 1, max: MAX_SAFE_INT }),
          )
        : safeUintArb;

    return initialTokensArb.map((initialTokens) => ({
      capacity,
      initialTokens,
      refillPerMs,
      initialTimeMs,
    }));
  });

type TimeOp =
  | { kind: "same" }
  | { kind: "forwardSmall"; delta: number }
  | { kind: "skewBack"; delta: number }
  | { kind: "exact"; ts: number };

const timeOpArb: fc.Arbitrary<TimeOp> = fc.oneof(
  { weight: 2, arbitrary: fc.constant({ kind: "same" as const }) },
  {
    weight: 4,
    arbitrary: fc
      .integer({ min: 1, max: 100 })
      .map((delta) => ({ kind: "forwardSmall" as const, delta })),
  },
  {
    weight: 3,
    arbitrary: fc
      .integer({ min: 1, max: 100 })
      .map((delta) => ({ kind: "skewBack" as const, delta })),
  },
  {
    weight: 2,
    arbitrary: safeUintArb.map((ts) => ({ kind: "exact" as const, ts })),
  },
);

function costArbFor(capacity: number): fc.Arbitrary<number> {
  const nearCap = Math.min(MAX_SAFE_INT, capacity + 10);
  return fc.oneof(
    { weight: 2, arbitrary: fc.constantFrom(0, 1, capacity, MAX_SAFE_INT) },
    { weight: 4, arbitrary: fc.integer({ min: 0, max: nearCap }) },
    { weight: 2, arbitrary: safeUintArb },
  );
}

function requestsArbFor(config: Config): fc.Arbitrary<Request[]> {
  const stepSpecArb = fc.record({
    requestId: requestIdArb,
    cost: costArbFor(config.capacity),
    timeOp: timeOpArb,
  });

  const nonEmptyArb = fc
    .array(stepSpecArb, { minLength: 1, maxLength: 24 })
    .map((specs) => {
      let highestMs = config.initialTimeMs;
      return specs.map(({ requestId, cost, timeOp }) => {
        let timestampMs: number;
        if (timeOp.kind === "same") {
          timestampMs = highestMs;
        } else if (timeOp.kind === "forwardSmall") {
          const next = Math.min(MAX_SAFE_INT, highestMs + timeOp.delta);
          highestMs = next;
          timestampMs = next;
        } else if (timeOp.kind === "skewBack") {
          timestampMs = Math.max(0, highestMs - timeOp.delta);
        } else {
          if (timeOp.ts > highestMs) {
            highestMs = timeOp.ts;
          }
          timestampMs = timeOp.ts;
        }
        return { requestId, timestampMs, cost };
      });
    });

  return fc.oneof(
    { weight: 1, arbitrary: fc.constant([] as Request[]) },
    { weight: 9, arbitrary: nonEmptyArb },
  );
}

const oracleRequestArb: fc.Arbitrary<OracleRequest> = configArb.chain(
  (config) => requestsArbFor(config).map((requests) => ({ config, requests })),
);

describe("Lean oracle differential tests for tokenBucket", () => {
  const oracleBin = resolveOracleBin();
  const oracle = new LeanOracleClient(oracleBin);

  beforeAll(async () => {
    await oracle.start();
  });

  afterAll(async () => {
    await oracle.close();
  });

  it("matches on empty request lists including initialTokens > capacity", async () => {
    const cases: OracleRequest[] = [
      {
        config: {
          capacity: 10,
          initialTokens: 4,
          refillPerMs: 2,
          initialTimeMs: 100,
        },
        requests: [],
      },
      {
        config: {
          capacity: 5,
          initialTokens: 99,
          refillPerMs: 3,
          initialTimeMs: 50,
        },
        requests: [],
      },
    ];

    for (const input of cases) {
      const tsResp = evaluate(input);
      const oracleResp = await oracle.evaluate(input);
      expect(tsResp).toStrictEqual(oracleResp);
      expect(tsResp.decisions).toStrictEqual([]);
    }
  });

  it("allows cost === 0 when capacity === 0 and denies positive costs", async () => {
    const input: OracleRequest = {
      config: {
        capacity: 0,
        initialTokens: 10,
        refillPerMs: 5,
        initialTimeMs: 10,
      },
      requests: [
        { requestId: 1, timestampMs: 20, cost: 0 },
        { requestId: 2, timestampMs: 25, cost: 1 },
        { requestId: 1, timestampMs: 30, cost: 0 },
      ],
    };

    const tsResp = evaluate(input);
    const oracleResp = await oracle.evaluate(input);
    expect(tsResp).toStrictEqual(oracleResp);
    expect(tsResp.decisions.map((d) => d.outcome)).toStrictEqual([
      "allowed",
      "denied",
      "duplicate",
    ]);
    expect(tsResp.finalState).toStrictEqual({
      tokens: 0,
      lastRefillMs: 25,
      seenIds: [1],
    });
  });

  it("clamps initialTokens > capacity and handles clock skew monotonically", async () => {
    const input: OracleRequest = {
      config: {
        capacity: 5,
        initialTokens: 99,
        refillPerMs: 3,
        initialTimeMs: 50,
      },
      requests: [
        { requestId: 7, timestampMs: 20, cost: 5 },
        { requestId: 8, timestampMs: 50, cost: 1 },
        { requestId: 9, timestampMs: 49, cost: 0 },
      ],
    };

    const tsResp = evaluate(input);
    const oracleResp = await oracle.evaluate(input);
    expect(tsResp).toStrictEqual(oracleResp);
  });

  it("matches spec scenario 1 and asymmetric denial-skew trace", async () => {
    const scenario1: OracleRequest = {
      config: {
        capacity: 10,
        initialTokens: 4,
        refillPerMs: 2,
        initialTimeMs: 100,
      },
      requests: [
        { requestId: 1, timestampMs: 102, cost: 6 },
        { requestId: 2, timestampMs: 102, cost: 5 },
        { requestId: 1, timestampMs: 105, cost: 1 },
        { requestId: 2, timestampMs: 104, cost: 5 },
      ],
    };
    const deniedSkew: OracleRequest = {
      config: {
        capacity: 100,
        initialTokens: 4,
        refillPerMs: 2,
        initialTimeMs: 100,
      },
      requests: [
        { requestId: 1, timestampMs: 103, cost: 50 },
        { requestId: 2, timestampMs: 101, cost: 7 },
        { requestId: 3, timestampMs: 103, cost: 99 },
      ],
    };

    expect(evaluate(scenario1)).toStrictEqual(await oracle.evaluate(scenario1));
    const deniedSkewResp = evaluate(deniedSkew);
    expect(deniedSkewResp).toStrictEqual(await oracle.evaluate(deniedSkew));
    expect(deniedSkewResp.allowedCount).toBe(1);
    expect(deniedSkewResp.deniedCount).toBe(2);
    expect(deniedSkewResp.duplicateCount).toBe(0);
  });

  it("short-circuits duplicate replays before advancing clock or refilling", async () => {
    const input: OracleRequest = {
      config: {
        capacity: 10,
        initialTokens: 5,
        refillPerMs: 1,
        initialTimeMs: 0,
      },
      requests: [
        { requestId: 42, timestampMs: 0, cost: 5 },
        { requestId: 42, timestampMs: 1000, cost: 0 },
        { requestId: 43, timestampMs: 2, cost: 3 },
      ],
    };

    expect(evaluate(input)).toStrictEqual(await oracle.evaluate(input));
  });

  it("clamps MAX_SAFE_INTEGER intermediate refill products without overflow or precision loss", async () => {
    const cases: OracleRequest[] = [
      {
        config: {
          capacity: 0,
          initialTokens: 0,
          refillPerMs: MAX_SAFE_INT,
          initialTimeMs: 0,
        },
        requests: [{ requestId: 1, timestampMs: MAX_SAFE_INT, cost: 0 }],
      },
      {
        config: {
          capacity: MAX_SAFE_INT,
          initialTokens: 1,
          refillPerMs: MAX_SAFE_INT,
          initialTimeMs: 0,
        },
        requests: [{ requestId: 1, timestampMs: MAX_SAFE_INT, cost: MAX_SAFE_INT }],
      },
    ];

    for (const input of cases) {
      expect(evaluate(input)).toStrictEqual(await oracle.evaluate(input));
    }
  });

  it("rejects out-of-range, non-canonical numbers, and unknown fields across TS and Lean oracle", async () => {
    const invalidWireLines = [
      '{"config":{"capacity":9007199254740992,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[]}',
      '{"config":{"capacity":9007199254740990.5,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[]}',
      '{"config":{"capacity":10,"initialTokens":0,"refillPerMs":1.0,"initialTimeMs":0},"requests":[]}',
      '{"config":{"capacity":10,"initialTokens":0,"refillPerMs":1e1,"initialTimeMs":0},"requests":[]}',
      '{"config":{"capacity":10,"initialTokens":0,"refillPerMs":-0,"initialTimeMs":0},"requests":[]}',
      '{"config":{"capacity":0,"initialTokens":-1,"refillPerMs":0,"initialTimeMs":0},"requests":[]}',
      '{"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[{"requestId":"3","timestampMs":0,"cost":0}]}',
      '{"extra":1,"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[]}',
      '{"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0,"extra":1},"requests":[]}',
      '{"config":{"capacity":10,"initialTokens":0,"refillPerMs":0,"initialTimeMs":0},"requests":[{"requestId":1,"timestampMs":0,"cost":0,"extra":1}]}',
    ];

    for (const rawJson of invalidWireLines) {
      expect(() => evaluateWire(rawJson)).toThrow(RangeError);
      const rawReply = await oracle.sendRawLine(rawJson);
      const parsed = JSON.parse(rawReply) as Record<string, unknown>;
      expect(parsed.error).toBeDefined();
    }

    expect(() =>
      evaluate({
        config: {
          capacity: 10,
          initialTokens: -0,
          refillPerMs: 0,
          initialTimeMs: 0,
        },
        requests: [],
      }),
    ).toThrow(RangeError);
  });

  it("preserves FIFO ordering when concurrent evaluations are dispatched", async () => {
    const inputs: OracleRequest[] = Array.from({ length: 16 }, (_, idx) => ({
      config: {
        capacity: 10,
        initialTokens: idx % 12,
        refillPerMs: 1,
        initialTimeMs: 100,
      },
      requests: [
        { requestId: idx, timestampMs: 100 + idx, cost: 3 },
        { requestId: idx, timestampMs: 110 + idx, cost: 1 },
      ],
    }));

    const oracleResponses = await Promise.all(
      inputs.map((input) => oracle.evaluate(input)),
    );
    inputs.forEach((input, idx) => {
      expect(evaluate(input)).toStrictEqual(oracleResponses[idx]);
    });
  });

  it(
    "matches the Lean oracle across 1000 fast-check generated traces",
    { timeout: 30_000 },
    async () => {
      await fc.assert(
        fc.asyncProperty(oracleRequestArb, async (input) => {
          const tsResp = evaluate(input);
          const oracleResp = await oracle.evaluate(input);
          expect(tsResp).toStrictEqual(oracleResp);
        }),
        { numRuns: 1000 },
      );
    },
  );
});
