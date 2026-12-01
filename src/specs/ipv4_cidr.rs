//! RFC 4632 IPv4 CIDR validation and arithmetic matching `specs/07-ipv4-cidr.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

/// Canonical specification slug for the IPv4 CIDR spec.
pub const SPEC_SLUG: &str = "ipv4-cidr";

/// Validation outcome for a [`CidrBlock`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum CidrStatus {
    /// Octets are `<= 255`, `prefix <= 32`, and all host bits are zero.
    Valid,
    /// At least one octet exceeds `255`.
    InvalidOctet,
    /// Prefix length exceeds `32`.
    InvalidPrefix,
    /// Address has non-zero bits below the prefix boundary.
    NonZeroHostBits,
}

/// Validation outcome for an [`Ipv4Addr`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum AddrStatus {
    /// All four octets are in `0 ..= 255`.
    Valid,
    /// At least one octet exceeds `255`.
    InvalidOctet,
}

/// IPv4 address represented as four wire octets.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Ipv4Addr {
    /// Most significant octet.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub a: u64,
    /// Second octet.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub b: u64,
    /// Third octet.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub c: u64,
    /// Least significant octet.
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub d: u64,
}

/// IPv4 CIDR block pairing an address with a prefix length.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CidrBlock {
    /// Network address octets.
    pub addr: Ipv4Addr,
    /// Prefix length (`0 ..= 32` when valid).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub prefix: u64,
}

/// Top-level input accepted by [`evaluate`] and [`evaluate_wire`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    /// Primary CIDR block to validate and compute bounds for.
    pub primary: CidrBlock,
    /// Secondary CIDR block tested for overlap with `primary`.
    pub other: CidrBlock,
    /// Probe IPv4 address tested for membership in `primary`.
    pub probe_ip: Ipv4Addr,
}

/// Top-level output emitted by [`evaluate`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    /// Validation status of `primary`.
    pub primary_status: CidrStatus,
    /// Validation status of `other`.
    pub other_status: CidrStatus,
    /// Validation status of `probe_ip`.
    pub probe_status: AddrStatus,
    /// Network address octets (`0.0.0.0` when `primary` is invalid).
    pub network: Ipv4Addr,
    /// Packed 32-bit network address (`0` when `primary` is invalid).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub network_u32: u64,
    /// Broadcast address octets (`0.0.0.0` when `primary` is invalid).
    pub broadcast: Ipv4Addr,
    /// Packed 32-bit broadcast address (`0` when `primary` is invalid).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub broadcast_u32: u64,
    /// Number of addresses in `primary` (`0` when `primary` is invalid).
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub size: u64,
    /// Whether `primary` and `probe_ip` are valid and `probe_ip` lies in `primary`.
    pub contains_probe: bool,
    /// Whether `primary` and `other` are valid and their address ranges intersect.
    pub overlaps_other: bool,
}

const ZERO_ADDR: Ipv4Addr = Ipv4Addr {
    a: 0,
    b: 0,
    c: 0,
    d: 0,
};

fn check_safe_u64(field: &str, value: u64) -> Result<(), WireError> {
    if value > MAX_SAFE_INT {
        return Err(WireError::Range(format!(
            "field '{field}' value {value} exceeds MAX_SAFE_INT ({MAX_SAFE_INT})"
        )));
    }
    Ok(())
}

fn validate_addr_safe(ctx: &str, addr: Ipv4Addr) -> Result<(), WireError> {
    check_safe_u64(&format!("{ctx}.a"), addr.a)?;
    check_safe_u64(&format!("{ctx}.b"), addr.b)?;
    check_safe_u64(&format!("{ctx}.c"), addr.c)?;
    check_safe_u64(&format!("{ctx}.d"), addr.d)?;
    Ok(())
}

fn validate_input(input: &SpecInput) -> Result<(), WireError> {
    validate_addr_safe("primary.addr", input.primary.addr)?;
    check_safe_u64("primary.prefix", input.primary.prefix)?;
    validate_addr_safe("other.addr", input.other.addr)?;
    check_safe_u64("other.prefix", input.other.prefix)?;
    validate_addr_safe("probeIp", input.probe_ip)?;
    Ok(())
}

/// Returns `true` when all four octets of `ip` are in `0 ..= 255`.
#[must_use]
pub const fn is_valid_addr(ip: Ipv4Addr) -> bool {
    ip.a <= 255 && ip.b <= 255 && ip.c <= 255 && ip.d <= 255
}

/// Validates an [`Ipv4Addr`].
#[must_use]
pub const fn validate_addr(ip: Ipv4Addr) -> AddrStatus {
    if is_valid_addr(ip) {
        AddrStatus::Valid
    } else {
        AddrStatus::InvalidOctet
    }
}

/// Packs a validated [`Ipv4Addr`] into a 32-bit unsigned value stored in `u64`.
#[must_use]
pub const fn to_u32(ip: Ipv4Addr) -> u64 {
    ip.a * 16_777_216 + ip.b * 65_536 + ip.c * 256 + ip.d
}

/// Unpacks a 32-bit unsigned value into an [`Ipv4Addr`].
#[must_use]
pub const fn from_u32(value: u64) -> Ipv4Addr {
    Ipv4Addr {
        a: (value / 16_777_216) % 256,
        b: (value / 65_536) % 256,
        c: (value / 256) % 256,
        d: value % 256,
    }
}

/// Number of IPv4 addresses in a block of prefix length `prefix <= 32`.
#[must_use]
pub const fn block_size(prefix: u64) -> u64 {
    1_u64 << (32 - prefix)
}

/// Validates a [`CidrBlock`] against octet bounds, prefix `<= 32`, and zero host bits.
#[must_use]
pub const fn validate_cidr(cidr: CidrBlock) -> CidrStatus {
    if !is_valid_addr(cidr.addr) {
        CidrStatus::InvalidOctet
    } else if cidr.prefix > 32 {
        CidrStatus::InvalidPrefix
    } else if !to_u32(cidr.addr).is_multiple_of(block_size(cidr.prefix)) {
        CidrStatus::NonZeroHostBits
    } else {
        CidrStatus::Valid
    }
}

/// Evaluates IPv4 CIDR validation, bounds, containment, and overlap after checking `MAX_SAFE_INT`.
///
/// # Errors
///
/// Returns an error string when any integer field exceeds [`MAX_SAFE_INT`].
pub fn evaluate(input: &SpecInput) -> Result<SpecOutput, WireError> {
    validate_input(input)?;
    let primary_status = validate_cidr(input.primary);
    let other_status = validate_cidr(input.other);
    let probe_status = validate_addr(input.probe_ip);

    if primary_status != CidrStatus::Valid {
        return Ok(SpecOutput {
            primary_status,
            other_status,
            probe_status,
            network: ZERO_ADDR,
            network_u32: 0,
            broadcast: ZERO_ADDR,
            broadcast_u32: 0,
            size: 0,
            contains_probe: false,
            overlaps_other: false,
        });
    }

    let net_u32 = to_u32(input.primary.addr);
    let size = block_size(input.primary.prefix);
    let bcast_u32 = net_u32 + size - 1;
    let contains_probe = if probe_status == AddrStatus::Valid {
        let probe_u32 = to_u32(input.probe_ip);
        net_u32 <= probe_u32 && probe_u32 <= bcast_u32
    } else {
        false
    };
    let overlaps_other = if other_status == CidrStatus::Valid {
        let other_net_u32 = to_u32(input.other.addr);
        let other_bcast_u32 = other_net_u32 + block_size(input.other.prefix) - 1;
        net_u32 <= other_bcast_u32 && other_net_u32 <= bcast_u32
    } else {
        false
    };

    Ok(SpecOutput {
        primary_status,
        other_status,
        probe_status,
        network: from_u32(net_u32),
        network_u32: net_u32,
        broadcast: from_u32(bcast_u32),
        broadcast_u32: bcast_u32,
        size,
        contains_probe,
        overlaps_other,
    })
}

/// Strictly parses raw JSON and evaluates the IPv4 CIDR specification.
///
/// # Errors
///
/// Returns an error string if the raw JSON has non-canonical number tokens, unknown/missing keys,
/// or values above [`MAX_SAFE_INT`].
pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
