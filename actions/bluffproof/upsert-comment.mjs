import fs from "node:fs";

const DEFAULT_MARKER = "<!-- bluffproof-report -->";
const LEGACY_MARKER = "<!-- lean-spec-report -->";

/**
 * Validates that `marker` is a non-empty single-line HTML comment such as `<!-- bluffproof-report -->`.
 *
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
 * Creates or updates a sticky bot PR comment whose trimmed first line equals `marker`.
 * When `marker` is the default Bluffproof marker and none exists yet, an existing
 * legacy `<!-- lean-spec-report -->` bot comment is updated in place to avoid duplicates.
 * Returns `{ action: "created" | "updated" | "unchanged" | "skipped", commentId?: number }`.
 *
 * @param {{
 *   github: {
 *     paginate: { iterator: (fn: unknown, params: Record<string, unknown>) => AsyncIterable<{ data: Array<{ id: number; body?: string; user?: { type?: string } }> }> };
 *     rest: {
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

  const commentBody =
    body ?? (bodyPath && fs.existsSync(bodyPath) ? fs.readFileSync(bodyPath, "utf8") : "");
  if (!commentBody.trim()) {
    // The report is missing when the CLI build fails. Throwing here would mask that error.
    core?.warning?.("Bluffproof report is missing or empty. Skipping the PR comment.");
    return { action: "skipped" };
  }
  const { owner, repo } = context.repo;

  try {
    /** @type {{ id: number; body?: string; user?: { type?: string } } | null} */
    let existing = null;
    /** @type {{ id: number; body?: string; user?: { type?: string } } | null} */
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
        if (c.user?.type !== "Bot" || typeof c.body !== "string") {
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
    if (status === 403 || status === 404) {
      // Fork PRs receive read-only GITHUB_TOKEN; warn instead of failing the verification check.
      core?.warning?.(
        `Could not post PR comment (HTTP ${status}); check pull-requests: write permission or fork PR token scope.`,
      );
      return { action: "skipped" };
    }
    throw err;
  }
}

// Compatibility alias for pre-rename Action callers.
export { upsertBluffproofComment as upsertLeanSpecComment };
