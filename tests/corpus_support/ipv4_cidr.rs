use std::fmt::Write as _;

use bluffproof_specs::specs::ipv4_cidr::{CidrBlock, Ipv4Addr, is_valid_addr};

use super::EntropyRng;

/// Representative valid JSON payloads matching the Lean `decide` examples and boundaries.
#[must_use]
pub(crate) fn boundary_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":192,"b":168,"c":1,"d":128},"prefix":25},"probeIp":{"a":192,"b":168,"c":1,"d":42}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":0,"b":0,"c":0,"d":0},"prefix":0},"other":{"addr":{"a":10,"b":20,"c":30,"d":40},"prefix":32},"probeIp":{"a":255,"b":255,"c":255,"d":255}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":5},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":33},"probeIp":{"a":192,"b":168,"c":1,"d":5}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":172,"b":16,"c":0,"d":0},"prefix":16},"other":{"addr":{"a":172,"b":17,"c":0,"d":0},"prefix":16},"probeIp":{"a":172,"b":16,"c":255,"d":255}}"#,
        ),
    ]
}

/// Invalid JSON payloads that must be rejected by every wire parser.
#[must_use]
pub(crate) fn invalid_inputs() -> Vec<String> {
    vec![
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24,"extra":1},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":9007199254740992},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":-1,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24.5},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":1e1},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":-0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}"#,
        ),
    ]
}

fn pick_addr(rng: &mut EntropyRng) -> Ipv4Addr {
    let r = rng.next_u64();
    if r.is_multiple_of(20) {
        return Ipv4Addr {
            a: 256 + ((r >> 8) % 10),
            b: (r >> 16) % 256,
            c: (r >> 24) % 256,
            d: (r >> 32) % 256,
        };
    }
    Ipv4Addr {
        a: (r >> 8) % 256,
        b: (r >> 16) % 256,
        c: (r >> 24) % 256,
        d: (r >> 32) % 256,
    }
}

fn pick_cidr(rng: &mut EntropyRng) -> CidrBlock {
    let r = rng.next_u64();
    let prefix = match r % 12 {
        0 => 0,
        1 => 32,
        2 => 33 + ((r >> 8) % 4),
        _ => (r >> 8) % 33,
    };
    let mut addr = pick_addr(rng);
    if prefix <= 32 && is_valid_addr(addr) && !(r >> 4).is_multiple_of(6) {
        let host_bits = 32 - u32::try_from(prefix).unwrap_or(0);
        let mask = if host_bits >= 32 {
            0_u32
        } else {
            (!0_u32) << host_bits
        };
        let packed = u32::try_from(addr.a * 16_777_216 + addr.b * 65_536 + addr.c * 256 + addr.d)
            .unwrap_or(0)
            & mask;
        addr = Ipv4Addr {
            a: u64::from((packed >> 24) & 0xFF),
            b: u64::from((packed >> 16) & 0xFF),
            c: u64::from((packed >> 8) & 0xFF),
            d: u64::from(packed & 0xFF),
        };
    }
    CidrBlock { addr, prefix }
}

/// Deterministically maps arbitrary `u64` entropy words into a valid input JSON string.
#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_slice(entropy);
    let primary = pick_cidr(&mut rng);
    let other = pick_cidr(&mut rng);
    let probe = if rng.next_u64().is_multiple_of(4) && is_valid_addr(primary.addr) {
        primary.addr
    } else {
        pick_addr(&mut rng)
    };

    let mut out = String::with_capacity(256);
    let _ = write!(
        out,
        "{{\"primary\":{{\"addr\":{{\"a\":{},\"b\":{},\"c\":{},\"d\":{}}},\"prefix\":{}}},\"other\":{{\"addr\":{{\"a\":{},\"b\":{},\"c\":{},\"d\":{}}},\"prefix\":{}}},\"probeIp\":{{\"a\":{},\"b\":{},\"c\":{},\"d\":{}}}}}",
        primary.addr.a,
        primary.addr.b,
        primary.addr.c,
        primary.addr.d,
        primary.prefix,
        other.addr.a,
        other.addr.b,
        other.addr.c,
        other.addr.d,
        other.prefix,
        probe.a,
        probe.b,
        probe.c,
        probe.d,
    );
    out
}
