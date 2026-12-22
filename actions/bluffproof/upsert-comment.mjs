import fs from "node:fs";

const DEFAULT_MARKER = "<!-- bluffproof-report -->";
const LEGACY_MARKER = "<!-- lean-spec-report -->";
const MAX_COMMENT_CHARS = 65_000;
// With the fences and a spec diff of at most 20,000 bytes, the comment stays under the limit.
const MAX_FENCED_CHARS = 30_000;
const TRUNCATION_NOTICE = "\n\n_(truncated to fit GitHub comment limit; see Job Summary for full report)_";

/** @param {string | undefined} login */
const normalizeLogin = (login) => login?.toLowerCase().replace(/\[bot\]$/, "");

/**
 * @param {string} marker
 * @returns {string}
 */
function normalizeCommentMarker(marker) {
  const trimmed = String(marker ?? "").trim();
  if (
    !trimmed ||
    /[\r\n]/.test(trimmed) ||
    !trimmed.startsWith("<!--") ||
    !trimmed.endsWith("-->")
  ) {
    throw new Error(
      "Invalid comment marker: expected a single-line non-empty HTML comment",
    );
  }
  const inner = trimmed.slice(4, -3);
  if (!inner.trim() || inner.includes("-->")) {
    throw new Error(
      "Invalid comment marker: expected a non-empty single HTML comment body",
    );
  }
  return trimmed;
}

/**
 * @param {string | undefined | null} mode
 * @returns {"on-failure" | "always" | "never"}
 */
export function normalizeCommentMode(mode) {
  if (mode === undefined || mode === null) {
    return "always";
  }
  const normalized = String(mode).trim().toLowerCase();
  if (!normalized) {
    return "always";
  }
  if (normalized === "always" || normalized === "true") {
    return "always";
  }
  if (normalized === "on-failure") {
    return "on-failure";
  }
  if (normalized === "never" || normalized === "false") {
    return "never";
  }
  throw new Error(
    `Invalid comment mode "${mode}": expected on-failure, always, never, true, or false`,
  );
}

/**
 * Puts a report that is not Markdown into a code block. It can hold any text a test printed, so
 * the fence is longer than any run of backticks in it, and a long report is cut inside the block.
 * @param {string} report
 * @param {string | undefined} format
 * @returns {string}
 */
export function fenceReport(report, format) {
  if (format !== "human" && format !== "json") {
    return report;
  }
  const kept = Array.from(report);
  const text =
    kept.length > MAX_FENCED_CHARS ? `${kept.slice(0, MAX_FENCED_CHARS).join("")}\n[cut]` : report;
  const longest = (text.match(/`+/g) ?? []).reduce((max, run) => Math.max(max, run.length), 2);
  const fence = "`".repeat(longest + 1);
  return `${fence}${format === "json" ? "json" : "text"}\n${text.trimEnd()}\n${fence}\n`;
}

/**
 * @param {{
 *   github: {
 *     paginate: { iterator: (fn: unknown, params: Record<string, unknown>) => AsyncIterable<{ data: Array<{ id: number; body?: string; user?: { type?: string; login?: string }; performed_via_github_app?: { slug?: string } | null }> }> };
 *     graphql?: (query: string) => Promise<{ viewer?: { login?: string } }>;
 *     rest: {
 *       users: { getAuthenticated: () => Promise<{ data: { login?: string } }> };
 *       issues: {
 *         listComments: unknown;
 *         createComment: (params: Record<string, unknown>) => Promise<{ data: { id: number } }>;
 *         updateComment: (params: Record<string, unknown>) => Promise<{ data: { id: number } }>;
 *       };
 *     };
 *   };
 *   context: {
 *     repo: { owner: string; repo: string };
 *     payload?: { pull_request?: { number?: number } };
 *     issue?: { number?: number };
 *   };
 *   defaultToken?: boolean;
 *   marker: string;
 *   mode?: string;
 *   status?: string;
 *   bodyPath?: string;
 *   body?: string;
 *   format?: string;
 *   specDiffPath?: string;
 *   weakening?: boolean;
 *   runUrl?: string;
 *   core?: { info?: (msg: string) => void; warning?: (msg: string) => void };
 * }} params
 * @returns {Promise<{ action: "created" | "updated" | "unchanged" | "skipped"; commentId?: number }>}
 */
export async function upsertBluffproofComment({
  github,
  context,
  defaultToken = false,
  marker,
  mode,
  status,
  bodyPath,
  body,
  format,
  specDiffPath,
  weakening = false,
  runUrl,
  core,
}) {
  const normalizedMode = normalizeCommentMode(mode);
  if (normalizedMode === "never") {
    core?.info?.("PR comments disabled (comment: never); skipping PR comment upsert.");
    return { action: "skipped" };
  }
  const normalizedMarker = normalizeCommentMarker(marker);
  const statusStr = status === undefined || status === null ? "" : String(status).trim();
  if (/^cancell?ed$/i.test(statusStr)) {
    core?.info?.("Verification was cancelled; skipping PR comment upsert.");
    return { action: "skipped" };
  }
  const passed = /^(passed|success)$/i.test(statusStr);
  const pullNumber =
    context?.payload?.pull_request?.number ?? context?.issue?.number;
  if (!pullNumber) {
    core?.info?.("No pull_request number in context; skipping PR comment upsert.");
    return { action: "skipped" };
  }

  let report =
    body ?? (bodyPath && fs.existsSync(bodyPath) ? fs.readFileSync(bodyPath, "utf8") : "");
  if (!report.trim()) {
    if (statusStr && !passed) {
      const cleanUrl = String(runUrl ?? "").trim();
      const runNotice = /^https?:\/\//.test(cleanUrl)
        ? ` Check the [CI run](${cleanUrl}) for logs.`
        : "";
      report = `### ❌ Bluffproof verification failed\n\nVerification failed before generating a report.${runNotice}\n`;
    } else {
      core?.warning?.("Bluffproof report is missing or empty. Skipping the PR comment.");
      return { action: "skipped" };
    }
  } else {
    report = fenceReport(report, format);
  }
  let commentBody = report.split(/\r?\n/, 1)[0].trim() === normalizedMarker
    ? report
    : `${normalizedMarker}\n${report}`;
  const specDiff =
    specDiffPath && fs.existsSync(specDiffPath) ? fs.readFileSync(specDiffPath, "utf8").trim() : "";
  if (specDiff) {
    // The marker stays on the first line, and truncation cuts the report below the spec diff.
    const rest = commentBody.replace(/^[^\n]*(\n|$)/, "");
    commentBody = `${normalizedMarker}\n${specDiff}\n\n${rest}`;
  }
  const codePoints = Array.from(commentBody);
  if (codePoints.length > MAX_COMMENT_CHARS) {
    const keep = Math.max(0, MAX_COMMENT_CHARS - Array.from(TRUNCATION_NOTICE).length);
    commentBody = codePoints.slice(0, keep).join("") + TRUNCATION_NOTICE;
  }
  const { owner, repo } = context.repo;

  try {
    let viewerLogin;
    if (!defaultToken) {
      try {
        viewerLogin = (await github.rest.users.getAuthenticated()).data.login;
      } catch (error) {
        // Installation tokens cannot use GET /user.
        if (![403, 404].includes(error.status ?? error.response?.status)) throw error;
      }
      if (!viewerLogin && github.graphql) {
        try {
          viewerLogin = (await github.graphql("query { viewer { login } }")).viewer?.login;
        } catch {
          // Treat unavailable GraphQL viewer lookups as unknown instead of failing verification.
        }
      }
    }
    /** @type {{ id: number; body?: string; user?: { type?: string; login?: string }; performed_via_github_app?: { slug?: string } | null } | null} */
    let existing = null;
    /** @type {{ id: number; body?: string; user?: { type?: string; login?: string }; performed_via_github_app?: { slug?: string } | null } | null} */
    let legacy = null;

    for await (const page of github.paginate.iterator(
      github.rest.issues.listComments,
      {
        owner,
        repo,
        issue_number: pullNumber,
        per_page: 100,
      },
    )) {
      for (const c of page.data) {
        const owned =
          (defaultToken &&
            c.user?.type === "Bot" &&
            (c.performed_via_github_app?.slug === "github-actions" ||
              normalizeLogin(c.user?.login) === "github-actions")) ||
          (Boolean(viewerLogin) &&
            normalizeLogin(c.user?.login) === normalizeLogin(viewerLogin));
        if (!owned || typeof c.body !== "string") {
          continue;
        }
        const firstLine = c.body.split(/\r?\n/, 1)[0].trim();
        if (firstLine === normalizedMarker) {
          existing = c;
          break;
        }
        if (
          !legacy &&
          normalizedMarker === DEFAULT_MARKER &&
          firstLine === LEGACY_MARKER
        ) {
          legacy = c;
        }
      }
      if (existing) {
        break;
      }
    }

    const target = existing ?? legacy;
    if (target) {
      if (target.body?.trimEnd() === commentBody.trimEnd()) {
        core?.info?.("PR comment is already up to date; skipping the update call.");
        return { action: "unchanged", commentId: target.id };
      }
      await github.rest.issues.updateComment({
        owner,
        repo,
        comment_id: target.id,
        body: commentBody,
      });
      return { action: "updated", commentId: target.id };
    }

    if (normalizedMode === "on-failure" && passed && !weakening) {
      core?.info?.(
        "Verification passed with no prior Bluffproof PR comment; skipping comment creation.",
      );
      return { action: "skipped" };
    }

    const created = await github.rest.issues.createComment({
      owner,
      repo,
      issue_number: pullNumber,
      body: commentBody,
    });
    return { action: "created", commentId: created.data.id };
  } catch (err) {
    const anyErr = /** @type {{ status?: number; response?: { status?: number } }} */ (err);
    const status = anyErr?.status ?? anyErr?.response?.status;
    if (status === 403 || status === 404 || status === 422) {
      // Fork PR tokens or oversized bodies should warn instead of failing the verification check.
      core?.warning?.(
        `Could not post PR comment (HTTP ${status}); check pull-requests: write permission or job summary.`,
      );
      return { action: "skipped" };
    }
    throw err;
  }
}

// Compatibility alias for pre-rename Action callers.
export { upsertBluffproofComment as upsertLeanSpecComment };
