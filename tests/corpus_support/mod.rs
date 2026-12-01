pub(crate) mod aimd_backoff;
pub(crate) mod circuit_breaker;
pub(crate) mod consistent_hash;
pub(crate) mod double_entry_ledger;
pub(crate) mod edf_scheduler;
pub(crate) mod g_counter;
pub(crate) mod gcra;
pub(crate) mod http_byte_range;
pub(crate) mod interval_merge;
pub(crate) mod ipv4_cidr;
pub(crate) mod json_merge_patch;
pub(crate) mod json_pointer;
pub(crate) mod lamport_clock;
pub(crate) mod leaky_bucket;
pub(crate) mod lease_lock;
pub(crate) mod leb128;
pub(crate) mod lfu_cache;
pub(crate) mod lru_cache;
pub(crate) mod luhn_checksum;
pub(crate) mod lww_register;
pub(crate) mod mv_register;
pub(crate) mod or_set;
pub(crate) mod pn_counter;
pub(crate) mod raft_vote;
pub(crate) mod rbac_policy;
pub(crate) mod ring_buffer;
pub(crate) mod semver;
pub(crate) mod sliding_window;
pub(crate) mod smooth_wrr;
pub(crate) mod snowflake_id;
pub(crate) mod totp_window;
pub(crate) mod two_phase_commit;
pub(crate) mod two_phase_set;
pub(crate) mod utf8_validator;
pub(crate) mod vector_clock;

use bluffproof_specs::MAX_SAFE_INT;

/// Deterministic `SplitMix64` PRNG seeded from arbitrary `proptest` entropy slices.
pub(crate) struct EntropyRng {
    state: u64,
}

impl EntropyRng {
    #[must_use]
    pub(crate) fn from_entropy(entropy: &[u64]) -> Self {
        let mut state = 0x9E37_79B9_7F4A_7C15_u64;
        for (idx, &word) in entropy.iter().enumerate() {
            let idx_u64 = u64::try_from(idx).unwrap_or(0);
            state = state
                .wrapping_add(word)
                .wrapping_add(idx_u64.wrapping_mul(0xBF58_476D_1CE4_E5B9));
            state = Self::mix(state);
        }
        Self { state }
    }

    #[must_use]
    pub(crate) fn from_slice(entropy: &[u64]) -> Self {
        Self::from_entropy(entropy)
    }

    const fn mix(mut x: u64) -> u64 {
        x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
        x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        x ^ (x >> 31)
    }

    pub(crate) fn next_u64(&mut self) -> u64 {
        self.state = Self::mix(self.state);
        self.state
    }

    pub(crate) fn next_bounded(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        let b_u64 = u64::try_from(bound).unwrap_or(1);
        usize::try_from(self.next_u64() % b_u64).unwrap_or(0)
    }

    pub(crate) fn next_bounded_u64(&mut self, max_inclusive: u64) -> u64 {
        if max_inclusive == u64::MAX {
            return self.next_u64();
        }
        self.next_u64() % (max_inclusive + 1)
    }

    pub(crate) fn next_safe_uint(&mut self) -> u64 {
        self.next_safe_uint_cap(200)
    }

    pub(crate) fn next_safe_uint_cap(&mut self, small_cap: u64) -> u64 {
        let cap = small_cap.max(1);
        match self.next_bounded(8) {
            0 => 0,
            1 => 1,
            2 => MAX_SAFE_INT,
            3 => MAX_SAFE_INT - 1,
            4..=6 => self.next_u64() % cap,
            _ => self.next_u64() % (MAX_SAFE_INT + 1),
        }
    }

    pub(crate) fn next_uint(&mut self) -> u64 {
        self.next_safe_uint_cap(1024)
    }
}

#[must_use]
pub(crate) fn next_word(entropy: &[u64], idx: usize, fallback: u64) -> u64 {
    if entropy.is_empty() {
        fallback
    } else {
        let base = entropy[idx % entropy.len()];
        let shift = u64::try_from(idx)
            .unwrap_or(0)
            .wrapping_mul(0x9E37_79B9_7F4A_7C15);
        base.wrapping_add(shift)
    }
}
