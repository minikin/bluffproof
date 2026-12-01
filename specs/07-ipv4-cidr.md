# Spec 07: RFC 4632 IPv4 CIDR Arithmetic

**Status:** Draft.
**Target Languages:** Rust, TypeScript, and Python.
**Wire Contract:** NDJSON over UTF-8 with JSON safe integers (`0 .. 9007199254740991`).

## Context

Network routers and policy engines validate IPv4 CIDR blocks under RFC 4632 and evaluate membership and overlap checks. Every implementation in Rust, TypeScript, and Python must match one verified arithmetic model using 32-bit unsigned addresses derived from four octets.

## Wire Contract

All wire numbers are unsigned JSON integers in `0 .. 9007199254740991` (`2^53 - 1`), and all object keys use `camelCase`. Bitwise shifts in JavaScript truncate to signed 32-bit integers, so TypeScript implementations must use `BigInt` or exact division and multiplication when computing 32-bit addresses and `2^(32 - prefix)` sizes.

- `CidrStatus`: `"valid" | "invalidOctet" | "invalidPrefix" | "nonZeroHostBits"`
- `AddrStatus`: `"valid" | "invalidOctet"`
- `Ipv4Addr`: `{ "a": uint, "b": uint, "c": uint, "d": uint }`
- `CidrBlock`: `{ "addr": Ipv4Addr, "prefix": uint }`
- `SpecInput`: `{ "primary": CidrBlock, "other": CidrBlock, "probeIp": Ipv4Addr }`
- `SpecOutput`: `{ "primaryStatus": CidrStatus, "otherStatus": CidrStatus, "probeStatus": AddrStatus, "network": Ipv4Addr, "networkU32": uint, "broadcast": Ipv4Addr, "broadcastU32": uint, "size": uint, "containsProbe": bool, "overlapsOther": bool }`

## Rules

- **Rule 1 (Octet validation and 32-bit packing):** An `Ipv4Addr` is valid when `a`, `b`, `c`, and `d` are at most `255`. Its 32-bit value is `toU32(ip) = a * 16777216 + b * 65536 + c * 256 + d`, and `fromU32(n)` splits `n` back into octets.
- **Rule 2 (Prefix validation and block size):** A `CidrBlock` fails with `"invalidOctet"` if any octet exceeds `255`, or `"invalidPrefix"` if `prefix > 32`. When `prefix <= 32`, `blockSize = 2 ^ (32 - prefix)` ranges from `1` (`prefix = 32`) to `4294967296` (`prefix = 0`).
- **Rule 3 (Host-bits validation):** A `CidrBlock` with valid octets and `prefix <= 32` fails with `"nonZeroHostBits"` when `toU32(addr) % blockSize != 0`. Otherwise its status is `"valid"`.
- **Rule 4 (Network, broadcast, and fallback outputs):** When `primary` is `"valid"`, `networkU32 = toU32(primary.addr)` and `size = blockSize(primary.prefix)`. The inclusive upper address is `broadcastU32 = networkU32 + size - 1`, and `network` and `broadcast` unpack those 32-bit values via `fromU32`. When `primary` is invalid, `network` and `broadcast` default to `0.0.0.0`, while `networkU32`, `broadcastU32`, and `size` are `0`.
- **Rule 5 (Address membership):** `containsProbe` is `true` when `primary` is `"valid"`, `probeIp` is `"valid"`, and `networkU32 <= toU32(probeIp) <= broadcastU32`.
- **Rule 6 (Block overlap):** `overlapsOther` is `true` when both `primary` and `other` are `"valid"`, `networkU32 <= otherBroadcastU32`, and `otherNetworkU32 <= broadcastU32`.

## Acceptance Scenarios

### Scenario 1: Valid /24 containment and /25 overlap

- **Given** `primary = 192.168.1.0/24`, `other = 192.168.1.128/25`, and `probeIp = 192.168.1.42`.
- **When** evaluating `SpecInput`.
- **Then** both blocks and `probeIp` are `"valid"`, `network = 192.168.1.0`, `broadcast = 192.168.1.255`, `size = 256`, `containsProbe = true`, and `overlapsOther = true`.

### Scenario 2: Default route /0 and single-host /32

- **Given** `primary = 0.0.0.0/0`, `other = 10.20.30.40/32`, and `probeIp = 255.255.255.255`.
- **When** evaluating `SpecInput`.
- **Then** `networkU32 = 0`, `broadcastU32 = 4294967295`, `size = 4294967296`, `containsProbe = true`, and `overlapsOther = true`.

### Scenario 3: Non-zero host bits and out-of-range prefix

- **Given** `primary = 192.168.1.5/24`, `other = 10.0.0.0/33`, and `probeIp = 192.168.1.5`.
- **When** evaluating `SpecInput`.
- **Then** `primaryStatus = "nonZeroHostBits"`, `otherStatus = "invalidPrefix"`, `probeStatus = "valid"`, `size = 0`, `containsProbe = false`, and `overlapsOther = false`.
