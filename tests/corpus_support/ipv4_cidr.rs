use std::fmt::Write as _;

use bluffproof_specs::specs::ipv4_cidr::{
    CidrBlock, CidrStatus, Ipv4Addr, block_size, from_u32, is_valid_addr, to_u32, validate_cidr,
};

use super::EntropyRng;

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
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":192,"b":168,"c":1,"d":0}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":192,"b":168,"c":1,"d":255}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":192,"b":168,"c":2,"d":0}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":24},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":192,"b":168,"c":0,"d":255}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":127},"prefix":32},"other":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":25},"probeIp":{"a":192,"b":168,"c":1,"d":127}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":25},"other":{"addr":{"a":192,"b":168,"c":1,"d":127},"prefix":32},"probeIp":{"a":192,"b":168,"c":1,"d":128}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":25},"other":{"addr":{"a":192,"b":168,"c":1,"d":128},"prefix":25},"probeIp":{"a":192,"b":168,"c":1,"d":127}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":192,"b":168,"c":1,"d":128},"prefix":25},"other":{"addr":{"a":192,"b":168,"c":1,"d":0},"prefix":25},"probeIp":{"a":192,"b":168,"c":1,"d":128}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":0,"b":0,"c":0,"d":0},"prefix":0},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":256,"b":0,"c":0,"d":0}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":0,"b":0,"c":0,"d":0},"prefix":0},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":256,"c":0,"d":0}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":0,"b":0,"c":0,"d":0},"prefix":0},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":256,"d":0}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"other":{"addr":{"a":10,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":256}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":257,"b":0,"c":0,"d":0},"prefix":8},"other":{"addr":{"a":10,"b":257,"c":0,"d":0},"prefix":16},"probeIp":{"a":10,"b":0,"c":257,"d":0}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":10,"b":256,"c":0,"d":0},"prefix":16},"other":{"addr":{"a":10,"b":0,"c":256,"d":0},"prefix":24},"probeIp":{"a":10,"b":0,"c":0,"d":260}}"#,
        ),
        String::from(
            r#"{"primary":{"addr":{"a":10,"b":0,"c":0,"d":257},"prefix":24},"other":{"addr":{"a":256,"b":0,"c":0,"d":0},"prefix":8},"probeIp":{"a":10,"b":0,"c":0,"d":1}}"#,
        ),
    ]
}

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
    let mut addr = Ipv4Addr {
        a: (r >> 8) % 256,
        b: (r >> 16) % 256,
        c: (r >> 24) % 256,
        d: (r >> 32) % 256,
    };
    if r.is_multiple_of(10) {
        let bad = if (r >> 40).is_multiple_of(2) {
            256
        } else {
            257 + ((r >> 41) % 10)
        };
        match (r / 10) % 4 {
            0 => addr.a = bad,
            1 => addr.b = bad,
            2 => addr.c = bad,
            _ => addr.d = bad,
        }
    }
    addr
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
        let packed = u32::try_from(to_u32(addr)).unwrap_or(0) & mask;
        addr = from_u32(u64::from(packed));
    }
    CidrBlock { addr, prefix }
}

#[must_use]
pub(crate) fn gen_input_json(entropy: &[u64]) -> String {
    let mut rng = EntropyRng::from_slice(entropy);
    let primary = pick_cidr(&mut rng);
    let primary_valid = validate_cidr(primary) == CidrStatus::Valid;

    let other = if primary_valid {
        let net = to_u32(primary.addr);
        let sz = block_size(primary.prefix);
        let bcast = net + sz - 1;
        match rng.next_u64() % 10 {
            0 => CidrBlock {
                addr: from_u32(net),
                prefix: 32,
            },
            1 => CidrBlock {
                addr: from_u32(bcast),
                prefix: 32,
            },
            2 if bcast < 4_294_967_295 => CidrBlock {
                addr: from_u32(bcast + 1),
                prefix: 32,
            },
            3 if net > 0 => CidrBlock {
                addr: from_u32(net - 1),
                prefix: 32,
            },
            _ => pick_cidr(&mut rng),
        }
    } else {
        pick_cidr(&mut rng)
    };

    let probe = if primary_valid {
        let net = to_u32(primary.addr);
        let sz = block_size(primary.prefix);
        let bcast = net + sz - 1;
        match rng.next_u64() % 8 {
            0 => primary.addr,
            1 => from_u32(bcast),
            2 if bcast < 4_294_967_295 => from_u32(bcast + 1),
            3 if net > 0 => from_u32(net - 1),
            4 if sz >= 257 => Ipv4Addr {
                a: primary.addr.a,
                b: primary.addr.b,
                c: primary.addr.c,
                d: 256,
            },
            _ => pick_addr(&mut rng),
        }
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
