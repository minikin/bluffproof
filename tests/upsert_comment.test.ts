import { describe, expect, it, vi } from "vitest";
import {
  upsertBluffproofComment,
  upsertLeanSpecComment,
} from "../actions/bluffproof/upsert-comment.mjs";

type MockComment = {
  id: number;
  body: string;
  performed_via_github_app?: { slug: string };
  user?: { type?: string; login?: string };
};

function makeGithub(pages: Array<{ data: MockComment[] }>) {
  return {
    paginate: {
      iterator: vi.fn(async function* () {
        for (const p of pages) {
          yield p;
        }
      }),
    },
    rest: {
      users: { getAuthenticated: vi.fn(async () => ({ data: { login: "github-actions[bot]" } })) },
      issues: {
        listComments: vi.fn(),
        createComment: vi.fn(async (_params: { body?: string }) => ({ data: { id: 99 } })),
        updateComment: vi.fn(async () => ({ data: { id: 42 } })),
      },
    },
  };
}

const baseContext = {
  repo: { owner: "minikin", repo: "bluffproof" },
  payload: { pull_request: { number: 7 } },
};

describe("upsertBluffproofComment", () => {
  it("creates a new sticky comment when none exists", async () => {
    const github = makeGithub([
      { data: [{ id: 1, user: { type: "User" }, body: "unrelated comment" }] },
    ]);
    const res = await upsertBluffproofComment({
      github,
      context: baseContext,
      marker: "<!-- bluffproof-report -->",
      body: "<!-- bluffproof-report -->\n### ✅ Passed",
      core: { info: vi.fn(), warning: vi.fn() },
    });

    expect(res).toStrictEqual({ action: "created", commentId: 99 });
    expect(github.rest.issues.createComment).toHaveBeenCalledTimes(1);
    expect(github.rest.issues.updateComment).not.toHaveBeenCalled();
  });

  it("updates an existing bot sticky comment across pages while ignoring user comments", async () => {
    const github = makeGithub([
      {
        data: [
          {
            id: 10,
            user: { type: "User" },
            body: "<!-- bluffproof-report -->\nhuman comment mimicking marker",
          },
          {
            id: 11,
            user: { type: "Bot", login: "github-actions[bot]" },
            body: "Some unrelated bot note mentioning <!-- bluffproof-report --> later",
          },
        ],
      },
      {
        data: [
          {
            id: 42,
            user: { type: "Bot", login: "github-actions[bot]" },
            body: "<!-- bluffproof-report -->\nold body",
          },
        ],
      },
    ]);
    const res = await upsertBluffproofComment({
      github,
      context: baseContext,
      marker: "<!-- bluffproof-report -->",
      body: "<!-- bluffproof-report -->\nnew body",
      core: { info: vi.fn(), warning: vi.fn() },
    });

    expect(res).toStrictEqual({ action: "updated", commentId: 42 });
    expect(github.rest.issues.updateComment).toHaveBeenCalledWith({
      owner: "minikin",
      repo: "bluffproof",
      comment_id: 42,
      body: "<!-- bluffproof-report -->\nnew body",
    });
    expect(github.rest.issues.createComment).not.toHaveBeenCalled();
  });

  it("updates only the authenticated PAT user's marker and marks alternate report formats", async () => {
    const marker = "<!-- ci -->";
    const github = makeGithub([{ data: [
      { id: 1, user: { type: "Bot", login: "other[bot]" }, body: marker },
      { id: 2, user: { type: "User", login: "alice" }, body: "<!-- ci-2 -->" },
      { id: 3, user: { type: "User", login: "Alice" }, body: marker },
    ] }]);
    github.rest.users.getAuthenticated.mockResolvedValue({ data: { login: "alice" } });
    const res = await upsertBluffproofComment({ github, context: baseContext, marker, body: "result" });
    expect(res).toStrictEqual({ action: "updated", commentId: 3 });
    expect(github.rest.issues.updateComment).toHaveBeenCalledWith(
      expect.objectContaining({ comment_id: 3, body: marker + "\nresult" }),
    );
  });

  it("uses the GraphQL viewer when an app token cannot read the REST user", async () => {
    const marker = "<!-- ci -->";
    const github = {
      ...makeGithub([{ data: [{ id: 7, user: { login: "ci[bot]" }, body: marker }] }]),
      graphql: vi.fn(async () => ({ viewer: { login: "ci[bot]" } })),
    };
    github.rest.users.getAuthenticated.mockRejectedValue({ status: 403 });
    const res = await upsertBluffproofComment({ github, context: baseContext, marker, body: "result" });
    expect(res).toStrictEqual({ action: "updated", commentId: 7 });
  });

  it.each([
    [true, "updated", 2],
    [false, "created", 99],
  ] as const)("handles an unavailable viewer with defaultToken=%s", async (defaultToken, action, commentId) => {
    const marker = "<!-- ci -->";
    const github = makeGithub([{ data: [
      { id: 1, user: { type: "Bot", login: "other[bot]" }, body: marker },
      { id: 2, user: { type: "Bot", login: "github-actions[bot]" }, performed_via_github_app: { slug: "github-actions" }, body: marker },
    ] }]);
    github.rest.users.getAuthenticated.mockRejectedValue({ status: 403 });
    const res = await upsertBluffproofComment({
      github, context: baseContext, defaultToken, marker, body: "new report",
    });
    expect(res).toStrictEqual({ action, commentId });
    if (action === "created") {
      expect(github.rest.issues.createComment).toHaveBeenCalledWith(
        expect.objectContaining({ body: marker + "\nnew report" }),
      );
    }
  });

  it("migrates a legacy lean-spec-report bot comment in place when no bluffproof comment exists yet", async () => {
    const github = makeGithub([
      {
        data: [
          {
            id: 21,
            user: { type: "Bot", login: "github-actions[bot]" },
            body: "<!-- lean-spec-report -->\nold legacy body",
          },
        ],
      },
    ]);
    const res = await upsertBluffproofComment({
      github,
      context: baseContext,
      marker: "<!-- bluffproof-report -->",
      body: "<!-- bluffproof-report -->\nnew bluffproof body",
      core: { info: vi.fn(), warning: vi.fn() },
    });

    expect(res).toStrictEqual({ action: "updated", commentId: 21 });
    expect(github.rest.issues.updateComment).toHaveBeenCalledWith({
      owner: "minikin",
      repo: "bluffproof",
      comment_id: 21,
      body: "<!-- bluffproof-report -->\nnew bluffproof body",
    });
    expect(github.rest.issues.createComment).not.toHaveBeenCalled();
  });

  it("prefers a newer bluffproof-report bot comment over an older legacy marker on an earlier page", async () => {
    const github = makeGithub([
      {
        data: [
          {
            id: 21,
            user: { type: "Bot", login: "github-actions[bot]" },
            body: "<!-- lean-spec-report -->\nold legacy body",
          },
        ],
      },
      {
        data: [
          {
            id: 42,
            user: { type: "Bot", login: "github-actions[bot]" },
            body: "<!-- bluffproof-report -->\ncurrent body",
          },
        ],
      },
    ]);
    const res = await upsertBluffproofComment({
      github,
      context: baseContext,
      marker: "<!-- bluffproof-report -->",
      body: "<!-- bluffproof-report -->\nnext body",
      core: { info: vi.fn(), warning: vi.fn() },
    });

    expect(res).toStrictEqual({ action: "updated", commentId: 42 });
  });

  it("warns and skips gracefully on HTTP 403 fork PR token permissions", async () => {
    const github = makeGithub([{ data: [] }]);
    github.rest.issues.createComment.mockRejectedValueOnce(
      Object.assign(new Error("Resource not accessible by integration"), { status: 403 }),
    );
    const warning = vi.fn();

    const res = await upsertBluffproofComment({
      github,
      context: baseContext,
      marker: "<!-- bluffproof-report -->",
      body: "<!-- bluffproof-report -->\nbody",
      core: { info: vi.fn(), warning },
    });

    expect(res).toStrictEqual({ action: "skipped" });
    expect(warning).toHaveBeenCalledTimes(1);
  });

  it("returns unchanged without calling updateComment when the existing body matches", async () => {
    const github = makeGithub([
      {
        data: [
          {
            id: 42,
            user: { type: "Bot", login: "github-actions[bot]" },
            body: "<!-- bluffproof-report -->\n### ✅ Passed\n",
          },
        ],
      },
    ]);
    const info = vi.fn();

    const res = await upsertBluffproofComment({
      github,
      context: baseContext,
      marker: "<!-- bluffproof-report -->",
      body: "<!-- bluffproof-report -->\n### ✅ Passed",
      core: { info, warning: vi.fn() },
    });

    expect(res).toStrictEqual({ action: "unchanged", commentId: 42 });
    expect(github.rest.issues.updateComment).not.toHaveBeenCalled();
    expect(github.rest.issues.createComment).not.toHaveBeenCalled();
    expect(info).toHaveBeenCalledTimes(1);
  });

  it("warns and skips when the comment body is empty", async () => {
    const github = makeGithub([{ data: [] }]);
    const warning = vi.fn();

    const res = await upsertBluffproofComment({
      github,
      context: baseContext,
      marker: "<!-- bluffproof-report -->",
      body: "   \n",
      core: { info: vi.fn(), warning },
    });

    expect(res).toStrictEqual({ action: "skipped" });
    expect(warning).toHaveBeenCalledTimes(1);
    expect(github.rest.issues.createComment).not.toHaveBeenCalled();
  });

  it("rejects empty, non-HTML, or multiline comment markers", async () => {
    const github = makeGithub([{ data: [] }]);
    for (const bad of ["", "<!-->", "<!--->", "<!--   -->", "not-html", "<!-- a -->\n<!-- b -->"]) {
      await expect(
        upsertBluffproofComment({
          github,
          context: baseContext,
          marker: bad,
          body: "<!-- bluffproof-report -->\nbody",
          core: { info: vi.fn(), warning: vi.fn() },
        }),
      ).rejects.toThrow("Invalid comment marker");
    }
  });

  it("ignores GraphQL viewer lookup failures without failing verification and matches stripped [bot] logins", async () => {
    const marker = "<!-- ci -->";
    const github = {
      ...makeGithub([
        { data: [{ id: 12, user: { type: "Bot", login: "github-actions[bot]" }, body: marker }] },
      ]),
      graphql: vi.fn(async () => {
        throw { errors: [{ message: "Resource not accessible by integration" }] };
      }),
    };
    github.rest.users.getAuthenticated.mockRejectedValue({ status: 403 });
    const res = await upsertBluffproofComment({
      github,
      context: baseContext,
      defaultToken: true,
      marker,
      body: "updated",
    });
    expect(res).toStrictEqual({ action: "updated", commentId: 12 });
    expect(github.graphql).not.toHaveBeenCalled();

    const customGithub = {
      ...makeGithub([
        { data: [{ id: 15, user: { type: "Bot", login: "github-actions[bot]" }, body: marker }] },
      ]),
      graphql: vi.fn(async () => ({ viewer: { login: "github-actions" } })),
    };
    customGithub.rest.users.getAuthenticated.mockRejectedValue({ status: 403 });
    const botMatch = await upsertBluffproofComment({
      github: customGithub,
      context: baseContext,
      defaultToken: false,
      marker,
      body: "updated",
    });
    expect(botMatch).toStrictEqual({ action: "updated", commentId: 15 });

    const fallbackGithub = {
      ...makeGithub([
        { data: [{ id: 16, user: { type: "User", login: "alice" }, body: marker }] },
      ]),
      graphql: vi.fn(async () => {
        throw { errors: [{ message: "forbidden" }] };
      }),
    };
    fallbackGithub.rest.users.getAuthenticated.mockRejectedValue({ status: 403 });
    const skippedMatch = await upsertBluffproofComment({
      github: fallbackGithub,
      context: baseContext,
      defaultToken: false,
      marker,
      body: "created",
    });
    expect(skippedMatch).toStrictEqual({ action: "created", commentId: 99 });
  });

  it("caps oversized comment bodies to 65,000 characters and warns cleanly on HTTP 422", async () => {
    const github = makeGithub([{ data: [] }]);
    const huge = "<!-- bluffproof-report -->\n" + "x".repeat(70_000);
    await upsertBluffproofComment({
      github,
      context: baseContext,
      marker: "<!-- bluffproof-report -->",
      body: huge,
    });
    const firstCall = github.rest.issues.createComment.mock.calls[0]?.[0];
    expect(firstCall?.body).toBeDefined();
    const postedBody = firstCall?.body ?? "";
    expect(Array.from(postedBody).length).toBeLessThanOrEqual(65_000);
    expect(postedBody).toContain("truncated to fit GitHub comment limit");

    const rejectGithub = makeGithub([{ data: [] }]);
    rejectGithub.rest.issues.createComment.mockRejectedValueOnce(
      Object.assign(new Error("Validation Failed"), { status: 422 }),
    );
    const warning = vi.fn();
    const skipped = await upsertBluffproofComment({
      github: rejectGithub,
      context: baseContext,
      marker: "<!-- bluffproof-report -->",
      body: "<!-- bluffproof-report -->\nok",
      core: { info: vi.fn(), warning },
    });
    expect(skipped).toStrictEqual({ action: "skipped" });
    expect(warning).toHaveBeenCalledTimes(1);
  });

  it("preserves upsertLeanSpecComment as a compatibility alias", () => {
    expect(upsertLeanSpecComment).toBe(upsertBluffproofComment);
  });
});
