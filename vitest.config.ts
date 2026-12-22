import { defineConfig } from "vitest/config";

// Standalone packages under examples/ run against their own BLUFFPROOF_ORACLE_BIN.
export default defineConfig({
  test: {
    include: ["tests/**/*.test.ts"],
    // Longer than the 5 s limit on one oracle query, so a hang reports the query, not the test.
    testTimeout: 60_000,
  },
});
