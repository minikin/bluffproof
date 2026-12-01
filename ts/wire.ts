export const MAX_SAFE_INT = 9_007_199_254_740_991;

const HEX4_RE = /^[0-9a-fA-F]{4}$/;

function validateStringLiteral(raw: string, start: number): number {
  let i = start + 1;
  while (i < raw.length) {
    const ch = raw[i];
    if (ch === '"') {
      return i + 1;
    }
    const code = raw.charCodeAt(i);
    if (code >= 0xd800 && code <= 0xdbff) {
      const next = i + 1 < raw.length ? raw.charCodeAt(i + 1) : 0;
      if (next < 0xdc00 || next > 0xdfff) {
        throw new RangeError("unpaired high UTF-16 surrogate in JSON string");
      }
      i += 2;
      continue;
    }
    if (code >= 0xdc00 && code <= 0xdfff) {
      throw new RangeError("unpaired low UTF-16 surrogate in JSON string");
    }
    if (ch === "\\") {
      if (i + 1 >= raw.length) {
        throw new RangeError("trailing '\\' in JSON string");
      }
      if (raw[i + 1] === "u") {
        const hex = raw.slice(i + 2, i + 6);
        if (!HEX4_RE.test(hex)) {
          throw new RangeError("invalid or truncated \\uXXXX escape in JSON string");
        }
        const cp = Number.parseInt(hex, 16);
        if (cp >= 0xdc00 && cp <= 0xdfff) {
          throw new RangeError("unpaired low UTF-16 surrogate escape in JSON string");
        }
        if (cp >= 0xd800 && cp <= 0xdbff) {
          const lowHex = raw.slice(i + 8, i + 12);
          if (raw.slice(i + 6, i + 8) !== "\\u" || !HEX4_RE.test(lowHex)) {
            throw new RangeError("unpaired high UTF-16 surrogate escape in JSON string");
          }
          const low = Number.parseInt(lowHex, 16);
          if (low < 0xdc00 || low > 0xdfff) {
            throw new RangeError("unpaired high UTF-16 surrogate escape in JSON string");
          }
          i += 12;
        } else {
          i += 6;
        }
      } else {
        i += 2;
      }
    } else {
      i += 1;
    }
  }
  throw new RangeError("unterminated JSON string literal");
}

function skipStringEnd(raw: string, start: number): number {
  let i = start + 1;
  while (i < raw.length) {
    if (raw[i] === "\\") {
      i += 2;
    } else if (raw[i] === '"') {
      return i + 1;
    } else {
      i += 1;
    }
  }
  throw new RangeError("unterminated JSON string literal");
}

function validateNoDuplicateObjectKeys(raw: string): void {
  type Container =
    | { kind: "obj"; keys: Set<string>; expectingKey: boolean }
    | { kind: "arr" };

  const stack: Container[] = [];
  let i = 0;
  while (i < raw.length) {
    const ch = raw[i];
    if (ch === '"') {
      const end = skipStringEnd(raw, i);
      const top = stack[stack.length - 1];
      if (top?.kind === "obj" && top.expectingKey) {
        const key = JSON.parse(raw.slice(i, end)) as string;
        if (top.keys.has(key)) {
          throw new RangeError(`duplicate object key '${key}'`);
        }
        top.keys.add(key);
        top.expectingKey = false;
      }
      i = end;
    } else if (ch === "{") {
      stack.push({ kind: "obj", keys: new Set(), expectingKey: true });
      i += 1;
    } else if (ch === "}") {
      stack.pop();
      i += 1;
    } else if (ch === "[") {
      stack.push({ kind: "arr" });
      i += 1;
    } else if (ch === "]") {
      stack.pop();
      i += 1;
    } else if (ch === ",") {
      const top = stack[stack.length - 1];
      if (top?.kind === "obj") {
        top.expectingKey = true;
      }
      i += 1;
    } else if (ch === ":") {
      const top = stack[stack.length - 1];
      if (top?.kind === "obj") {
        top.expectingKey = false;
      }
      i += 1;
    } else {
      i += 1;
    }
  }
}

export function validateStrictIntegerJsonTokens(
  raw: string,
  allowSigned: boolean,
): void {
  let i = 0;
  while (i < raw.length) {
    const ch = raw[i];
    if (ch === '"') {
      i = validateStringLiteral(raw, i);
    } else if (ch === "-") {
      if (!allowSigned) {
        throw new RangeError("negative or '-0' integer token is not allowed");
      }
      i += 1;
      if (i >= raw.length) {
        throw new RangeError("trailing '-' in number token");
      }
      if (raw[i] === "0") {
        throw new RangeError("'-0' or '-0...' integer token is not allowed");
      }
      if (raw[i] < "0" || raw[i] > "9") {
        throw new RangeError("invalid '-' outside string literal");
      }
      while (i < raw.length && raw[i] >= "0" && raw[i] <= "9") {
        i += 1;
      }
      if (
        i < raw.length &&
        (raw[i] === "." ||
          raw[i] === "e" ||
          raw[i] === "E" ||
          raw[i] === "+" ||
          raw[i] === "-")
      ) {
        throw new RangeError(
          `non-canonical integer number token containing '${raw[i]}'`,
        );
      }
    } else if (ch >= "0" && ch <= "9") {
      i += 1;
      while (i < raw.length && raw[i] >= "0" && raw[i] <= "9") {
        i += 1;
      }
      if (
        i < raw.length &&
        (raw[i] === "." ||
          raw[i] === "e" ||
          raw[i] === "E" ||
          raw[i] === "+" ||
          raw[i] === "-")
      ) {
        throw new RangeError(
          `non-canonical integer number token containing '${raw[i]}'`,
        );
      }
    } else {
      i += 1;
    }
  }
}

export function parseStrictUnsignedJson(raw: string): unknown {
  validateStrictIntegerJsonTokens(raw, false);
  const parsed = JSON.parse(raw) as unknown;
  validateNoDuplicateObjectKeys(raw);
  return parsed;
}

export function assertExactKeys(
  ctx: string,
  obj: unknown,
  expected: readonly string[],
): asserts obj is Record<string, unknown> {
  if (obj === null || typeof obj !== "object" || Array.isArray(obj)) {
    throw new RangeError(`${ctx} must be a JSON object`);
  }
  const record = obj as Record<string, unknown>;
  const expectedSet = new Set(expected);
  for (const key of Object.keys(record)) {
    if (!expectedSet.has(key)) {
      throw new RangeError(`${ctx}: unknown field '${key}'`);
    }
  }
  for (const reqKey of expected) {
    if (!Object.prototype.hasOwnProperty.call(record, reqKey)) {
      throw new RangeError(`${ctx}: missing required field '${reqKey}'`);
    }
  }
}

export function assertSafeUint(
  field: string,
  value: unknown,
): asserts value is number {
  if (
    typeof value !== "number" ||
    !Number.isSafeInteger(value) ||
    Object.is(value, -0) ||
    value < 0 ||
    value > MAX_SAFE_INT
  ) {
    throw new RangeError(
      `field '${field}' must be an integer in 0 .. ${MAX_SAFE_INT}, got ${String(value)}`,
    );
  }
}
