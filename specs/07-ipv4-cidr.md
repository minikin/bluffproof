# Spec 07: RFC 4632 IPv4 CIDR Arithmetic

**Status:** Implemented
**Module:** `formal/Specs/Ipv4Cidr.lean`, `src/specs/ipv4_cidr.rs`, `ts/specs/ipv4Cidr.ts`, `py/bluffproof_specs/specs/ipv4_cidr.py`.

## Context

Packet filters and address allocators validate IPv4 CIDR blocks under RFC 4632 before testing address containment or prefix overlap. In JavaScript, bitwise shifts truncate to signed 32-bit values (`1 << 32 == 1`, `a << 24` turns negative when `a >= 128`), so 32-bit packing and `2^(32 - prefix)` sizes must stay exact across unsigned integers.

## Wire contract

Unsigned integers in `0 .. 9007199254740991`, `camelCase` keys. TypeScript must use `BigInt` or exact multiply/divide arithmetic for 32-bit addresses and `2^(32 - prefix)`.

- `CidrStatus`: `"valid" | "invalidOctet" | "invalidPrefix" | "nonZeroHostBits"`
- `AddrStatus`: `"valid" | "invalidOctet"`
- `Ipv4Addr`: `{ "a": uint, "b": uint, "c": uint, "d": uint }`
- `CidrBlock`: `{ "addr": Ipv4Addr, "prefix": uint }`
- `SpecInput`: `{ "primary": CidrBlock, "other": CidrBlock, "probeIp": Ipv4Addr }`
- `SpecOutput`: `{ "primaryStatus": CidrStatus, "otherStatus": CidrStatus, "probeStatus": AddrStatus, "network": Ipv4Addr, "networkU32": uint, "broadcast": Ipv4Addr, "broadcastU32": uint, "size": uint, "containsProbe": bool, "overlapsOther": bool }`

## Rules

- **Rule 1 (Octet check and 32-bit packing):** An `Ipv4Addr` is valid when `a`, `b`, `c`, and `d` are at most `255`. Its 32-bit value is `toU32(ip) = a * 16777216 + b * 65536 + c * 256 + d`, and `fromU32(n)` splits `n` back into octets.
- **Rule 2 (Prefix validation and size):** A `CidrBlock` fails with `"invalidOctet"` when any octet exceeds `255`, else `"invalidPrefix"` when `prefix > 32`. Valid blocks have `blockSize = 2 ^ (32 - prefix)`, from `1` (`/32`) to `4294967296` (`/0`).
- **Rule 3 (Host-bit check):** A block passing octets and `prefix <= 32` fails with `"nonZeroHostBits"` when `toU32(addr) % blockSize != 0`. Otherwise its status is `"valid"`.
- **Rule 4 (Network, broadcast, and fallback):** When `primary` is `"valid"`, `networkU32 = toU32(primary.addr)` and `size = blockSize(primary.prefix)`. The inclusive end is `broadcastU32 = networkU32 + size - 1`, and `network` and `broadcast` unpack those addresses with `fromU32`. When `primary` is invalid, `network` and `broadcast` default to `0.0.0.0`, while `networkU32`, `broadcastU32`, and `size` stay `0`.
- **Rule 5 (Containment):** `containsProbe` is `true` iff `primary` and `probeIp` are `"valid"` and `networkU32 <= toU32(probeIp) <= broadcastU32`.
- **Rule 6 (Overlap):** `overlapsOther` is `true` iff `primary` and `other` are `"valid"` and `primary`'s `[networkU32, broadcastU32]` range intersects `other`'s 32-bit `[network, broadcast]` range.

## Acceptance tests

### Scenario: Valid /24 containment and /25 overlap

```text
Given primary = 192.168.1.0/24, other = 192.168.1.128/25, probeIp = 192.168.1.42
When  evaluating SpecInput
Then  both blocks and probeIp are "valid"
And   network = 192.168.1.0, broadcast = 192.168.1.255, size = 256
And   containsProbe = true, overlapsOther = true
```

### Scenario: Default route /0 and host /32

```text
Given primary = 0.0.0.0/0, other = 10.20.30.40/32, probeIp = 255.255.255.255
When  evaluating SpecInput
Then  networkU32 = 0, broadcastU32 = 4294967295, size = 4294967296
And   containsProbe = true, overlapsOther = true
```

### Scenario: Host-bit rejection and invalid prefix

```text
Given primary = 192.168.1.5/24, other = 10.0.0.0/33, probeIp = 192.168.1.5
When  evaluating SpecInput
Then  primaryStatus = "nonZeroHostBits", otherStatus = "invalidPrefix", probeStatus = "valid"
And   size = 0, containsProbe = false, overlapsOther = false
```
