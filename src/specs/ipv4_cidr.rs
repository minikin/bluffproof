//! RFC 4632 IPv4 CIDR validation and arithmetic matching `specs/07-ipv4-cidr.md`.

use serde::{Deserialize, Serialize};

use crate::wire::{MAX_SAFE_INT, WireError, deserialize_safe_u64, from_json_strict};

pub const SPEC_SLUG: &str = "ipv4-cidr";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum CidrStatus {
    Valid,
    InvalidOctet,
    InvalidPrefix,
    NonZeroHostBits,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum AddrStatus {
    Valid,
    InvalidOctet,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Ipv4Addr {
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub a: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub b: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub c: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub d: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CidrBlock {
    pub addr: Ipv4Addr,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub prefix: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecInput {
    pub primary: CidrBlock,
    pub other: CidrBlock,
    pub probe_ip: Ipv4Addr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SpecOutput {
    pub primary_status: CidrStatus,
    pub other_status: CidrStatus,
    pub probe_status: AddrStatus,
    pub network: Ipv4Addr,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub network_u32: u64,
    pub broadcast: Ipv4Addr,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub broadcast_u32: u64,
    #[serde(deserialize_with = "deserialize_safe_u64")]
    pub size: u64,
    pub contains_probe: bool,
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

#[must_use]
pub const fn is_valid_addr(ip: Ipv4Addr) -> bool {
    ip.a <= 255 && ip.b <= 255 && ip.c <= 255 && ip.d <= 255
}

#[must_use]
pub const fn validate_addr(ip: Ipv4Addr) -> AddrStatus {
    if is_valid_addr(ip) {
        AddrStatus::Valid
    } else {
        AddrStatus::InvalidOctet
    }
}

#[must_use]
pub const fn to_u32(ip: Ipv4Addr) -> u64 {
    ip.a * 16_777_216 + ip.b * 65_536 + ip.c * 256 + ip.d
}

#[must_use]
pub const fn from_u32(value: u64) -> Ipv4Addr {
    Ipv4Addr {
        a: (value / 16_777_216) % 256,
        b: (value / 65_536) % 256,
        c: (value / 256) % 256,
        d: value % 256,
    }
}

#[must_use]
pub const fn block_size(prefix: u64) -> u64 {
    1_u64 << (32 - prefix)
}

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

pub fn evaluate_wire(raw_input_json: &str) -> Result<serde_json::Value, WireError> {
    let input: SpecInput = from_json_strict(raw_input_json)?;
    let output = evaluate(&input)?;
    serde_json::to_value(output).map_err(|err| WireError::Json(err.to_string()))
}
