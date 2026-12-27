import fs from "node:fs";
import path from "node:path";

export function resolveOracleBin(): string {
  const fromEnv =
    process.env.BLUFFPROOF_ORACLE_BIN?.trim() ||
    process.env.LEAN_ORACLE_BIN?.trim();
  if (fromEnv) {
    return fromEnv;
  }

  const binDir = path.resolve(import.meta.dirname, "../formal/.lake/build/bin");
  const primary = path.join(binDir, "bluffproof-oracle");
  if (fs.existsSync(primary)) {
    return primary;
  }

  const legacy = path.join(binDir, "spec-oracle");
  if (fs.existsSync(legacy)) {
    return legacy;
  }

  return primary;
}

const reportFds = new Map<string, number>();

function getReportFd(report: string): number {
  let fd = reportFds.get(report);
  if (fd === undefined) {
    fd = fs.openSync(report, "a");
    reportFds.set(report, fd);
  }
  return fd;
}

/**
 * Records what the implementation returned for `rawInputJson`. `bluffproof verify` compares every
 * row with the oracle itself. Call this before asserting, so a mismatch is on record even when the
 * exit status of the test run is lost. Outside `verify` it does nothing.
 */
export function reportComparison(slug: string, rawInputJson: string, actual: unknown): void {
  const report = process.env.BLUFFPROOF_PARITY_REPORT;
  if (report) {
    const buf = Buffer.from(
      `{"spec":${JSON.stringify(slug)},"input":${rawInputJson},"actual":${JSON.stringify(actual)}}\n`,
      "utf8",
    );
    const fd = getReportFd(report);
    let offset = 0;
    while (offset < buf.length) {
      offset += fs.writeSync(fd, buf, offset, buf.length - offset);
    }
  }
}
