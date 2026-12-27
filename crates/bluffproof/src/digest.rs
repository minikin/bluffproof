//! SHA-1 and SHA-256, to recompute Git object names and to name proof inputs. Git decides which
//! of the two a repository uses, so SHA-1 is here for its object names only.

const SHA1_START: [u32; 5] = [
    0x6745_2301,
    0xefcd_ab89,
    0x98ba_dcfe,
    0x1032_5476,
    0xc3d2_e1f0,
];

const SHA256_START: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

const SHA256_ROUNDS: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Algorithm {
    Sha1,
    Sha256,
}

impl Algorithm {
    /// The algorithm of a repository whose object names have `hex_len` digits.
    pub(crate) fn of_hex_len(hex_len: usize) -> Option<Self> {
        match hex_len {
            40 => Some(Self::Sha1),
            64 => Some(Self::Sha256),
            _ => None,
        }
    }

    pub(crate) fn byte_len(self) -> usize {
        match self {
            Self::Sha1 => 20,
            Self::Sha256 => 32,
        }
    }
}

pub(crate) struct Digest {
    algorithm: Algorithm,
    state: [u32; 8],
    /// Bytes that do not fill a block yet.
    tail: [u8; 64],
    tail_len: usize,
    length: u64,
}

impl Digest {
    pub(crate) fn new(algorithm: Algorithm) -> Self {
        let state = match algorithm {
            Algorithm::Sha1 => [
                SHA1_START[0],
                SHA1_START[1],
                SHA1_START[2],
                SHA1_START[3],
                SHA1_START[4],
                0,
                0,
                0,
            ],
            Algorithm::Sha256 => SHA256_START,
        };
        Self {
            algorithm,
            state,
            tail: [0; 64],
            tail_len: 0,
            length: 0,
        }
    }

    pub(crate) fn update(&mut self, mut bytes: &[u8]) {
        self.length = self.length.wrapping_add(bytes.len() as u64);
        if self.tail_len > 0 {
            let take = bytes.len().min(64 - self.tail_len);
            let (head, rest) = bytes.split_at(take);
            self.tail[self.tail_len..self.tail_len + take].copy_from_slice(head);
            self.tail_len += take;
            bytes = rest;
            if self.tail_len < 64 {
                return;
            }
            self.tail_len = 0;
            compress(self.algorithm, &mut self.state, &self.tail);
        }
        let (blocks, rest) = bytes.as_chunks::<64>();
        for block in blocks {
            compress(self.algorithm, &mut self.state, block);
        }
        self.tail[..rest.len()].copy_from_slice(rest);
        self.tail_len = rest.len();
    }

    pub(crate) fn hex(mut self) -> String {
        let bits = self.length.wrapping_mul(8);
        let pad_len = 1 + (119 - self.tail_len) % 64;
        let mut end = [0_u8; 128];
        end[0] = 0x80;
        end[pad_len..pad_len + 8].copy_from_slice(&bits.to_be_bytes());
        self.update(&end[..pad_len + 8]);
        let byte_len = self.algorithm.byte_len();
        let mut out = String::with_capacity(byte_len * 2);
        for &word in &self.state[..byte_len / 4] {
            for byte in word.to_be_bytes() {
                push_hex_byte(&mut out, byte);
            }
        }
        out
    }
}

fn compress(algorithm: Algorithm, state: &mut [u32; 8], block: &[u8; 64]) {
    match algorithm {
        Algorithm::Sha1 => sha1_block(state, block),
        Algorithm::Sha256 => sha256_block(state, block),
    }
}

fn push_hex_byte(out: &mut String, byte: u8) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push(char::from(HEX[usize::from(byte >> 4)]));
    out.push(char::from(HEX[usize::from(byte & 0x0f)]));
}

pub(crate) fn hex(bytes: impl Iterator<Item = u8>) -> String {
    let (lower, _) = bytes.size_hint();
    let mut out = String::with_capacity(lower.saturating_mul(2));
    for byte in bytes {
        push_hex_byte(&mut out, byte);
    }
    out
}

fn words<const N: usize>(block: &[u8; 64]) -> [u32; N] {
    let mut words = [0; N];
    for (word, bytes) in words.iter_mut().zip(block.as_chunks::<4>().0) {
        *word = u32::from_be_bytes(*bytes);
    }
    words
}

#[expect(clippy::many_single_char_names, reason = "the names of FIPS 180-4")]
fn sha1_block(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = words::<80>(block);
    for t in 16..80 {
        w[t] = (w[t - 3] ^ w[t - 8] ^ w[t - 14] ^ w[t - 16]).rotate_left(1);
    }
    let [mut a, mut b, mut c, mut d, mut e, ..] = *state;
    for (t, word) in w.into_iter().enumerate() {
        let (f, k) = match t {
            0..20 => ((b & c) | (!b & d), 0x5a82_7999),
            20..40 => (b ^ c ^ d, 0x6ed9_eba1),
            40..60 => ((b & c) | (b & d) | (c & d), 0x8f1b_bcdc),
            _ => (b ^ c ^ d, 0xca62_c1d6),
        };
        let next = a
            .rotate_left(5)
            .wrapping_add(f)
            .wrapping_add(e)
            .wrapping_add(k)
            .wrapping_add(word);
        (e, d, c, b, a) = (d, c, b.rotate_left(30), a, next);
    }
    for (value, add) in state[..5].iter_mut().zip([a, b, c, d, e]) {
        *value = value.wrapping_add(add);
    }
}

#[inline]
#[expect(clippy::many_single_char_names, reason = "the names of FIPS 180-4")]
fn sha256_step([a, b, c, e, f, g]: [u32; 6], d: &mut u32, h: &mut u32, word: u32, round: u32) {
    let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
    let choice = (e & f) ^ (!e & g);
    let first = h
        .wrapping_add(s1)
        .wrapping_add(choice)
        .wrapping_add(round)
        .wrapping_add(word);
    let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
    let majority = (a & b) ^ (a & c) ^ (b & c);
    *d = d.wrapping_add(first);
    *h = first.wrapping_add(s0).wrapping_add(majority);
}

#[expect(clippy::many_single_char_names, reason = "the names of FIPS 180-4")]
fn sha256_block(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = words::<64>(block);
    for t in 16..64 {
        let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
        let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
        w[t] = w[t - 16]
            .wrapping_add(s0)
            .wrapping_add(w[t - 7])
            .wrapping_add(s1);
    }
    // The working variables a to h stay in scalar registers across all eight unrolled turns,
    // after which every name is back in its original place without moving registers.
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for (words, rounds) in w
        .as_chunks::<8>()
        .0
        .iter()
        .zip(SHA256_ROUNDS.as_chunks::<8>().0)
    {
        sha256_step([a, b, c, e, f, g], &mut d, &mut h, words[0], rounds[0]);
        sha256_step([h, a, b, d, e, f], &mut c, &mut g, words[1], rounds[1]);
        sha256_step([g, h, a, c, d, e], &mut b, &mut f, words[2], rounds[2]);
        sha256_step([f, g, h, b, c, d], &mut a, &mut e, words[3], rounds[3]);
        sha256_step([e, f, g, a, b, c], &mut h, &mut d, words[4], rounds[4]);
        sha256_step([d, e, f, h, a, b], &mut g, &mut c, words[5], rounds[5]);
        sha256_step([c, d, e, g, h, a], &mut f, &mut b, words[6], rounds[6]);
        sha256_step([b, c, d, f, g, h], &mut e, &mut a, words[7], rounds[7]);
    }
    for (value, add) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
        *value = value.wrapping_add(add);
    }
}

/// The name Git gives an object: the hash of its type, size and content.
pub(crate) fn object_id(algorithm: Algorithm, kind: &str, content: &[u8]) -> String {
    let mut digest = Digest::new(algorithm);
    digest.update(format!("{kind} {}\0", content.len()).as_bytes());
    digest.update(content);
    digest.hex()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hash(algorithm: Algorithm, chunks: &[&[u8]]) -> String {
        let mut digest = Digest::new(algorithm);
        for chunk in chunks {
            digest.update(chunk);
        }
        digest.hex()
    }

    #[test]
    fn published_test_vectors_match() {
        let long: &[u8] = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
        for (input, sha1, sha256) in [
            (
                &b""[..],
                "da39a3ee5e6b4b0d3255bfef95601890afd80709",
                "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            ),
            (
                b"abc",
                "a9993e364706816aba3e25717850c26c9cd0d89d",
                "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            ),
            (
                long,
                "84983e441c3bd26ebaae4aa1f95129e5e54670f1",
                "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
            ),
            (
                &vec![b'a'; 1_000_000],
                "34aa973cd4c4daa4f61eeb2bdbad27316534016f",
                "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0",
            ),
        ] {
            assert_eq!(hash(Algorithm::Sha1, &[input]), sha1);
            assert_eq!(hash(Algorithm::Sha256, &[input]), sha256);
        }
    }

    #[test]
    fn the_split_of_the_input_does_not_matter() {
        let data: Vec<u8> = (0..=255).cycle().take(300).collect();
        for algorithm in [Algorithm::Sha1, Algorithm::Sha256] {
            let whole = hash(algorithm, &[&data]);
            for at in 0..data.len() {
                assert_eq!(hash(algorithm, &[&data[..at], &data[at..]]), whole, "{at}");
            }
        }
    }

    #[test]
    fn padding_boundaries_and_arbitrary_chunk_patterns_match() {
        let data: Vec<u8> = (0..200_u32)
            .map(|i| u8::try_from((i * 73 + 19) & 0xff).expect("byte"))
            .collect();
        for algorithm in [Algorithm::Sha1, Algorithm::Sha256] {
            for len in 0..=140 {
                let slice = &data[..len];
                let expected = hash(algorithm, &[slice]);
                assert_eq!(expected.len(), algorithm.byte_len() * 2);
                for step in [1, 3, 7, 31, 63, 64, 65, 128] {
                    let mut digest = Digest::new(algorithm);
                    digest.update(&[]);
                    for chunk in slice.chunks(step) {
                        digest.update(chunk);
                        digest.update(&[]);
                    }
                    assert_eq!(digest.hex(), expected, "len={len}, step={step}");
                }
            }
        }
    }

    #[test]
    fn multi_megabyte_streaming_and_git_object_ids_match() {
        assert_eq!(Algorithm::of_hex_len(40), Some(Algorithm::Sha1));
        assert_eq!(Algorithm::of_hex_len(64), Some(Algorithm::Sha256));
        assert_eq!(Algorithm::of_hex_len(32), None);
        assert_eq!(hex([0x00, 0x5a, 0xff].into_iter()), "005aff");
        assert_eq!(
            object_id(Algorithm::Sha1, "blob", b""),
            "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
        );
        assert_eq!(
            object_id(Algorithm::Sha1, "blob", b"what is up, doc?"),
            "bd9dbf5aae1a3862dd1526723246b20206e5fc37"
        );

        let payload: Vec<u8> = (0..=250_u8).cycle().take(2_621_443).collect();
        let pattern = [1_usize, 13, 64, 65, 127, 128, 4093, 65_537];
        for algorithm in [Algorithm::Sha1, Algorithm::Sha256] {
            let single_shot = hash(algorithm, &[&payload]);
            let mut digest = Digest::new(algorithm);
            let mut offset = 0;
            let mut idx = 0;
            while offset < payload.len() {
                let take = pattern[idx % pattern.len()].min(payload.len() - offset);
                digest.update(&payload[offset..offset + take]);
                offset += take;
                idx += 1;
            }
            assert_eq!(digest.hex(), single_shot, "{algorithm:?}");
        }
    }
}
