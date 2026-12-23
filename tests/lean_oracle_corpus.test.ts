import { spawn, type ChildProcessByStdio } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import readline from "node:readline";
import type { Readable, Writable } from "node:stream";
import fc from "fast-check";
import { afterAll, beforeAll, describe, expect, it } from "vitest";

import * as tokenBucket from "../ts/tokenBucket.js";
import { reportComparison, resolveOracleBin } from "./oracle_bin.js";

import * as leakyBucket from "./corpus_ts_specs/leakyBucket.js";
import * as gcra from "./corpus_ts_specs/gcra.js";
import * as slidingWindow from "./corpus_ts_specs/slidingWindow.js";
import * as circuitBreaker from "./corpus_ts_specs/circuitBreaker.js";
import * as aimdBackoff from "./corpus_ts_specs/aimdBackoff.js";
import * as ipv4Cidr from "./corpus_ts_specs/ipv4Cidr.js";
import * as semver from "./corpus_ts_specs/semver.js";
import * as leb128 from "./corpus_ts_specs/leb128.js";
import * as utf8Validator from "./corpus_ts_specs/utf8Validator.js";
import * as jsonPointer from "./corpus_ts_specs/jsonPointer.js";
import * as jsonMergePatch from "./corpus_ts_specs/jsonMergePatch.js";
import * as lamportClock from "./corpus_ts_specs/lamportClock.js";
import * as vectorClock from "./corpus_ts_specs/vectorClock.js";
import * as raftVote from "./corpus_ts_specs/raftVote.js";
import * as twoPhaseCommit from "./corpus_ts_specs/twoPhaseCommit.js";
import * as leaseLock from "./corpus_ts_specs/leaseLock.js";
import * as snowflakeId from "./corpus_ts_specs/snowflakeId.js";
import * as gCounter from "./corpus_ts_specs/gCounter.js";
import * as pnCounter from "./corpus_ts_specs/pnCounter.js";
import * as lwwRegister from "./corpus_ts_specs/lwwRegister.js";
import * as twoPhaseSet from "./corpus_ts_specs/twoPhaseSet.js";
import * as orSet from "./corpus_ts_specs/orSet.js";
import * as mvRegister from "./corpus_ts_specs/mvRegister.js";
import * as lruCache from "./corpus_ts_specs/lruCache.js";
import * as lfuCache from "./corpus_ts_specs/lfuCache.js";
import * as smoothWrr from "./corpus_ts_specs/smoothWrr.js";
import * as edfScheduler from "./corpus_ts_specs/edfScheduler.js";
import * as consistentHash from "./corpus_ts_specs/consistentHash.js";
import * as ringBuffer from "./corpus_ts_specs/ringBuffer.js";
import * as luhnChecksum from "./corpus_ts_specs/luhnChecksum.js";
import * as httpByteRange from "./corpus_ts_specs/httpByteRange.js";
import * as rbacPolicy from "./corpus_ts_specs/rbacPolicy.js";
import * as totpWindow from "./corpus_ts_specs/totpWindow.js";
import * as doubleEntryLedger from "./corpus_ts_specs/doubleEntryLedger.js";
import * as intervalMerge from "./corpus_ts_specs/intervalMerge.js";

interface CorpusSpecModule {
  SPEC_SLUG: string;
  evaluateWire: (rawInputJson: string) => unknown;
  boundaryInputs: string[];
  invalidInputs: string[];
  inputJsonArb: fc.Arbitrary<string>;
}

const CORPUS_SPECS: readonly CorpusSpecModule[] = [
  leakyBucket,
  gcra,
  slidingWindow,
  circuitBreaker,
  aimdBackoff,
  ipv4Cidr,
  semver,
  leb128,
  utf8Validator,
  jsonPointer,
  jsonMergePatch,
  lamportClock,
  vectorClock,
  raftVote,
  twoPhaseCommit,
  leaseLock,
  snowflakeId,
  gCounter,
  pnCounter,
  lwwRegister,
  twoPhaseSet,
  orSet,
  mvRegister,
  lruCache,
  lfuCache,
  smoothWrr,
  edfScheduler,
  consistentHash,
  ringBuffer,
  luhnChecksum,
  httpByteRange,
  rbacPolicy,
  totpWindow,
  doubleEntryLedger,
  intervalMerge,
];

const ORACLE_QUERY_TIMEOUT_MS = 30_000;

interface PendingWaiter {
  resolve: (line: string) => void;
  reject: (reason: Error) => void;
  timer: NodeJS.Timeout;
}

class CorpusOracleClient {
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
    // Inherit stderr so unexpected diagnostics surface without deadlocking a full pipe.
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
      const cleanup = () => {
        proc.off("spawn", onSpawn);
        proc.off("error", onError);
        proc.off("exit", onEarlyExit);
      };
      const onSpawn = () => {
        cleanup();
        resolveStart();
      };
      const onError = (err: Error) => {
        cleanup();
        rejectStart(
          new Error(`Failed to start Lean oracle at ${this.binaryPath}: ${err.message}`),
        );
      };
      const onEarlyExit = (code: number | null, signal: NodeJS.Signals | null) => {
        cleanup();
        rejectStart(
          new Error(
            `Lean oracle exited during startup (code=${String(code)}, signal=${String(signal)})`,
          ),
        );
      };
      proc.once("spawn", onSpawn);
      proc.once("error", onError);
      proc.once("exit", onEarlyExit);
    });
  }

  sendRawLine(rawLine: string): Promise<string> {
    return new Promise<string>((resolve, reject) => {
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
            const onDrain = () => finishStep();
            const onStreamAbort = () => finishStep();

            const canWriteMore = proc.stdin.write(`${rawLine}\n`, "utf8", (err) => {
              if (err) {
                clearTimeout(waiter.timer);
                const idx = this.pending.indexOf(waiter);
                if (idx !== -1) {
                  this.pending.splice(idx, 1);
                }
                reject(new Error(`Failed to write to Lean oracle stdin: ${err.message}`));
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

  async queryEnvelope(slug: string, rawInputJson: string): Promise<Record<string, unknown>> {
    const line = await this.sendRawLine(
      `{"spec":${JSON.stringify(slug)},"input":${rawInputJson}}`,
    );
    const parsed = JSON.parse(line) as unknown;
    if (parsed === null || typeof parsed !== "object" || Array.isArray(parsed)) {
      throw new Error(`Lean oracle returned non-object JSON for ${slug}: ${line}`);
    }
    return parsed as Record<string, unknown>;
  }

  async close(): Promise<void> {
    this.closing = true;
    while (this.pending.length > 0) {
      const waiter = this.pending.shift();
      if (waiter) {
        clearTimeout(waiter.timer);
        waiter.reject(new Error("Lean oracle client closed before reply"));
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
            if (!this.exited && proc.exitCode === null && proc.signalCode === null) {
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

function normalizeJsonValue(value: unknown): unknown {
  return JSON.parse(JSON.stringify(value)) as unknown;
}

describe("Bluffproof Lean oracle corpus differential suite (specs 02..36)", () => {
  const oracleBin = resolveOracleBin();
  const oracle = new CorpusOracleClient(oracleBin);

  beforeAll(async () => {
    await oracle.start();
  });

  afterAll(async () => {
    await oracle.close();
  });

  it("rejects malformed or unknown multiplexer envelopes", async () => {
    const badLines = [
      '{"spec":"nonexistent-spec","input":{}}',
      '{"spec":"leaky-bucket","input":{},"extra":1}',
      '{"spec":123,"input":{}}',
      '{"spec":"leaky-bucket"}',
    ];
    for (const line of badLines) {
      const reply = JSON.parse(await oracle.sendRawLine(line)) as Record<string, unknown>;
      expect(reply.error).toBeDefined();
    }
  });

  it("agrees with Lean oracle across shared_wire_rejections.json", async () => {
    const fixturePath = path.resolve(
      import.meta.dirname,
      "fixtures/shared_wire_rejections.json",
    );
    const fixture = JSON.parse(fs.readFileSync(fixturePath, "utf8")) as {
      rejections: Array<{ spec: string; reason: string; raw: string }>;
      acceptances: Array<{ spec: string; reason: string; raw: string }>;
    };

    const evaluators = new Map<string, (raw: string) => unknown>([
      ["token-bucket", tokenBucket.evaluateWire],
      ...CORPUS_SPECS.map((s) => [s.SPEC_SLUG, s.evaluateWire] as const),
    ]);

    expect(fixture.rejections.length).toBeGreaterThanOrEqual(40);
    for (const c of fixture.rejections) {
      const evalFn = evaluators.get(c.spec);
      expect(evalFn, `missing TS evaluator for ${c.spec}`).toBeDefined();
      expect(() => evalFn!(c.raw), `[${c.spec}] TS accepted: ${c.reason}`).toThrow();
      const leanVal = await oracle.queryEnvelope(c.spec, c.raw);
      expect(leanVal.error, `[${c.spec}] Lean accepted: ${c.reason}`).toBeDefined();
    }

    expect(fixture.acceptances.length).toBeGreaterThanOrEqual(2);
    for (const c of fixture.acceptances) {
      const evalFn = evaluators.get(c.spec);
      expect(evalFn, `missing TS evaluator for ${c.spec}`).toBeDefined();
      const tsVal = normalizeJsonValue(evalFn!(c.raw));
      reportComparison(c.spec, c.raw, tsVal);
      const leanVal = await oracle.queryEnvelope(c.spec, c.raw);
      expect(leanVal.error, `[${c.spec}] Lean rejected: ${c.reason}`).toBeUndefined();
      expect(tsVal, `[${c.spec}] mismatch: ${c.reason}`).toStrictEqual(leanVal);
    }
  });

  for (const spec of CORPUS_SPECS) {
    describe(spec.SPEC_SLUG, () => {
      it("matches Lean oracle on boundary and invalid wire inputs", async () => {
        expect(spec.boundaryInputs.length).toBeGreaterThanOrEqual(4);
        for (const raw of spec.boundaryInputs) {
          const tsVal = normalizeJsonValue(spec.evaluateWire(raw));
          reportComparison(spec.SPEC_SLUG, raw, tsVal);
          const leanVal = await oracle.queryEnvelope(spec.SPEC_SLUG, raw);
          expect(leanVal.error).toBeUndefined();
          expect(tsVal).toStrictEqual(leanVal);
        }

        expect(spec.invalidInputs.length).toBeGreaterThanOrEqual(4);
        for (const raw of spec.invalidInputs) {
          expect(() => spec.evaluateWire(raw)).toThrow();
          const leanVal = await oracle.queryEnvelope(spec.SPEC_SLUG, raw);
          expect(leanVal.error).toBeDefined();
        }
      });

      it(
        "matches Lean oracle across 1000 fast-check generated cases",
        { timeout: 60_000 },
        async () => {
          await fc.assert(
            fc.asyncProperty(spec.inputJsonArb, async (raw) => {
              const tsVal = normalizeJsonValue(spec.evaluateWire(raw));
              reportComparison(spec.SPEC_SLUG, raw, tsVal);
              const leanVal = await oracle.queryEnvelope(spec.SPEC_SLUG, raw);
              expect(leanVal.error).toBeUndefined();
              expect(tsVal).toStrictEqual(leanVal);
            }),
            { numRuns: 1000 },
          );
        },
      );
    });
  }
});
