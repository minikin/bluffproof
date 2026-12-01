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
