import { describe, expect, it, vi } from "vitest";
import {
  upsertBluffproofComment,
  upsertLeanSpecComment,
} from "../actions/bluffproof/upsert-comment.mjs";

type MockComment = {
  id: number;
  body: string;
  user?: { type?: string };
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
      issues: {
        listComments: vi.fn(),
        createComment: vi.fn(async () => ({ data: { id: 99 } })),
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
            user: { type: "Bot" },
            body: "Some unrelated bot note mentioning <!-- bluffproof-report --> later",
          },
        ],
      },
      {
        data: [
          {
            id: 42,
            user: { type: "Bot" },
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

  it("migrates a legacy lean-spec-report bot comment in place when no bluffproof comment exists yet", async () => {
    const github = makeGithub([
      {
        data: [
          {
            id: 21,
            user: { type: "Bot" },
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
            user: { type: "Bot" },
            body: "<!-- lean-spec-report -->\nold legacy body",
          },
        ],
      },
      {
        data: [
          {
            id: 42,
            user: { type: "Bot" },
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
            user: { type: "Bot" },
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
    for (const bad of ["", "<!--   -->", "not-html", "<!-- a -->\n<!-- b -->"]) {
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

  it("preserves upsertLeanSpecComment as a compatibility alias", () => {
    expect(upsertLeanSpecComment).toBe(upsertBluffproofComment);
  });
});
