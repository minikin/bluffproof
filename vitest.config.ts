import { defineConfig } from "vitest/config";

// Standalone packages under examples/ run against their own BLUFFPROOF_ORACLE_BIN.
export default defineConfig({
  test: {
    include: ["tests/**/*.test.ts"],
  },
});
