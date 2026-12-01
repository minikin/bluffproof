import fs from "node:fs";

const DEFAULT_MARKER = "<!-- bluffproof-report -->";
const LEGACY_MARKER = "<!-- lean-spec-report -->";
const MAX_COMMENT_CHARS = 65_000;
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
 *   bodyPath?: string;
 *   body?: string;
 *   core?: { info?: (msg: string) => void; warning?: (msg: string) => void };
 * }} params
 * @returns {Promise<{ action: "created" | "updated" | "unchanged" | "skipped"; commentId?: number }>}
 */
export async function upsertBluffproofComment({
  github,
  context,
  defaultToken = false,
  marker,
  bodyPath,
  body,
  core,
}) {
  const normalizedMarker = normalizeCommentMarker(marker);
  const pullNumber =
    context?.payload?.pull_request?.number ?? context?.issue?.number;
  if (!pullNumber) {
    core?.info?.("No pull_request number in context; skipping PR comment upsert.");
    return { action: "skipped" };
  }

  const report =
    body ?? (bodyPath && fs.existsSync(bodyPath) ? fs.readFileSync(bodyPath, "utf8") : "");
  if (!report.trim()) {
    core?.warning?.("Bluffproof report is missing or empty. Skipping the PR comment.");
    return { action: "skipped" };
  }
  let commentBody = report.split(/\r?\n/, 1)[0].trim() === normalizedMarker
    ? report
    : `${normalizedMarker}\n${report}`;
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
