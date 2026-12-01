import {
  assertExactKeys,
  assertSafeUint,
  parseStrictUnsignedJson,
} from "../wire.js";

export const SPEC_SLUG = "ipv4-cidr";

export type CidrStatus =
  | "valid"
  | "invalidOctet"
  | "invalidPrefix"
  | "nonZeroHostBits";

export type AddrStatus = "valid" | "invalidOctet";

export interface Ipv4Addr {
  a: number;
  b: number;
  c: number;
  d: number;
}

export interface CidrBlock {
  addr: Ipv4Addr;
  prefix: number;
}

export interface SpecInput {
  primary: CidrBlock;
  other: CidrBlock;
  probeIp: Ipv4Addr;
}

export interface SpecOutput {
  primaryStatus: CidrStatus;
  otherStatus: CidrStatus;
  probeStatus: AddrStatus;
  network: Ipv4Addr;
  networkU32: number;
  broadcast: Ipv4Addr;
  broadcastU32: number;
  size: number;
  containsProbe: boolean;
  overlapsOther: boolean;
}

const TOP_KEYS = ["primary", "other", "probeIp"] as const;
const CIDR_KEYS = ["addr", "prefix"] as const;
const ADDR_KEYS = ["a", "b", "c", "d"] as const;

const ZERO_ADDR: Ipv4Addr = { a: 0, b: 0, c: 0, d: 0 };

function validateIpv4Input(ip: unknown, ctx: string): asserts ip is Ipv4Addr {
  assertExactKeys(ctx, ip, ADDR_KEYS);
  assertSafeUint(`${ctx}.a`, ip.a);
  assertSafeUint(`${ctx}.b`, ip.b);
  assertSafeUint(`${ctx}.c`, ip.c);
  assertSafeUint(`${ctx}.d`, ip.d);
}

function validateCidrInput(
  cidr: unknown,
  ctx: string,
): asserts cidr is CidrBlock {
  assertExactKeys(ctx, cidr, CIDR_KEYS);
  validateIpv4Input(cidr.addr, `${ctx}.addr`);
  assertSafeUint(`${ctx}.prefix`, cidr.prefix);
}

export function isValidAddr(ip: Ipv4Addr): boolean {
  return ip.a <= 255 && ip.b <= 255 && ip.c <= 255 && ip.d <= 255;
}

function validateAddrStatus(ip: Ipv4Addr): AddrStatus {
  return isValidAddr(ip) ? "valid" : "invalidOctet";
}

export function toU32Big(ip: Ipv4Addr): bigint {
  return (
    BigInt(ip.a) * 16_777_216n +
    BigInt(ip.b) * 65_536n +
    BigInt(ip.c) * 256n +
    BigInt(ip.d)
  );
}

export function fromU32Big(value: bigint): Ipv4Addr {
  return {
    a: Number((value / 16_777_216n) % 256n),
    b: Number((value / 65_536n) % 256n),
    c: Number((value / 256n) % 256n),
    d: Number(value % 256n),
  };
}

export function blockSizeBig(prefix: number): bigint {
  return 1n << BigInt(32 - prefix);
}

function validateCidrStatus(cidr: CidrBlock): CidrStatus {
  if (!isValidAddr(cidr.addr)) {
    return "invalidOctet";
  }
  if (cidr.prefix > 32) {
    return "invalidPrefix";
  }
  if (toU32Big(cidr.addr) % blockSizeBig(cidr.prefix) !== 0n) {
    return "nonZeroHostBits";
  }
  return "valid";
}

export function evaluate(input: SpecInput): SpecOutput {
  assertExactKeys("payload", input, TOP_KEYS);
  validateCidrInput(input.primary, "primary");
  validateCidrInput(input.other, "other");
  validateIpv4Input(input.probeIp, "probeIp");

  const primaryStatus = validateCidrStatus(input.primary);
  const otherStatus = validateCidrStatus(input.other);
  const probeStatus = validateAddrStatus(input.probeIp);

  if (primaryStatus !== "valid") {
    return {
      primaryStatus,
      otherStatus,
      probeStatus,
      network: { ...ZERO_ADDR },
      networkU32: 0,
      broadcast: { ...ZERO_ADDR },
      broadcastU32: 0,
      size: 0,
      containsProbe: false,
      overlapsOther: false,
    };
  }

  const netBig = toU32Big(input.primary.addr);
  const sizeBig = blockSizeBig(input.primary.prefix);
  const bcastBig = netBig + sizeBig - 1n;

  let containsProbe = false;
  if (probeStatus === "valid") {
    const probeBig = toU32Big(input.probeIp);
    containsProbe = netBig <= probeBig && probeBig <= bcastBig;
  }

  let overlapsOther = false;
  if (otherStatus === "valid") {
    const otherNetBig = toU32Big(input.other.addr);
    const otherBcastBig = otherNetBig + blockSizeBig(input.other.prefix) - 1n;
    overlapsOther = netBig <= otherBcastBig && otherNetBig <= bcastBig;
  }

  return {
    primaryStatus,
    otherStatus,
    probeStatus,
    network: fromU32Big(netBig),
    networkU32: Number(netBig),
    broadcast: fromU32Big(bcastBig),
    broadcastU32: Number(bcastBig),
    size: Number(sizeBig),
    containsProbe,
    overlapsOther,
  };
}

export function evaluateWire(rawInputJson: string): unknown {
  const parsed = parseStrictUnsignedJson(rawInputJson);
  return evaluate(parsed as SpecInput);
}
