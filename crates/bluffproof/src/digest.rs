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
    state: Vec<u32>,
    /// Bytes that do not fill a block yet.
    tail: Vec<u8>,
    length: u64,
}

impl Digest {
    pub(crate) fn new(algorithm: Algorithm) -> Self {
        Self {
            algorithm,
            state: match algorithm {
                Algorithm::Sha1 => SHA1_START.to_vec(),
                Algorithm::Sha256 => SHA256_START.to_vec(),
            },
            tail: Vec::with_capacity(64),
            length: 0,
        }
    }

    pub(crate) fn update(&mut self, mut bytes: &[u8]) {
        self.length += bytes.len() as u64;
        if !self.tail.is_empty() {
            let (head, rest) = bytes.split_at(bytes.len().min(64 - self.tail.len()));
            self.tail.extend_from_slice(head);
            bytes = rest;
            if self.tail.len() < 64 {
                return;
            }
            let block = std::mem::take(&mut self.tail);
            self.compress(&block);
        }
        let mut blocks = bytes.chunks_exact(64);
        for block in &mut blocks {
            self.compress(block);
        }
        self.tail.extend_from_slice(blocks.remainder());
    }

    pub(crate) fn hex(mut self) -> String {
        let bits = self.length.wrapping_mul(8);
        let mut end = vec![0x80];
        end.resize(1 + (119 - self.tail.len()) % 64, 0);
        end.extend_from_slice(&bits.to_be_bytes());
        self.update(&end);
        hex(self.state.iter().flat_map(|word| word.to_be_bytes()))
    }

    fn compress(&mut self, block: &[u8]) {
        match self.algorithm {
            Algorithm::Sha1 => sha1_block(&mut self.state, block),
            Algorithm::Sha256 => sha256_block(&mut self.state, block),
        }
    }
}

pub(crate) fn hex(bytes: impl Iterator<Item = u8>) -> String {
    let digit = |value: u8| char::from(b"0123456789abcdef"[usize::from(value)]);
    bytes
        .flat_map(|byte| [digit(byte >> 4), digit(byte & 15)])
        .collect()
}

fn words<const N: usize>(block: &[u8]) -> [u32; N] {
    let mut words = [0; N];
    for (word, bytes) in words.iter_mut().zip(block.chunks_exact(4)) {
        *word = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
    }
    words
}

#[expect(clippy::many_single_char_names, reason = "the names of FIPS 180-4")]
fn sha1_block(state: &mut [u32], block: &[u8]) {
    let mut w = words::<80>(block);
    for t in 16..80 {
        w[t] = (w[t - 3] ^ w[t - 8] ^ w[t - 14] ^ w[t - 16]).rotate_left(1);
    }
    let [mut a, mut b, mut c, mut d, mut e] = [state[0], state[1], state[2], state[3], state[4]];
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
    for (value, add) in state.iter_mut().zip([a, b, c, d, e]) {
        *value = value.wrapping_add(add);
    }
}

#[expect(clippy::many_single_char_names, reason = "the names of FIPS 180-4")]
fn sha256_block(state: &mut [u32], block: &[u8]) {
    let mut w = words::<64>(block);
    for t in 16..64 {
        let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
        let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
        w[t] = w[t - 16]
            .wrapping_add(s0)
            .wrapping_add(w[t - 7])
            .wrapping_add(s1);
    }
    // The working variables a to h. Each round renames them instead of moving them, and after eight
    // rounds every name is back in its place.
    let mut v = [0_u32; 8];
    v.copy_from_slice(state);
    for (words, rounds) in w.chunks_exact(8).zip(SHA256_ROUNDS.chunks_exact(8)) {
        for turn in 0..8 {
            let at = |name: usize| (name + 8 - turn) & 7;
            let (a, b, c, d) = (at(0), at(1), at(2), at(3));
            let (e, f, g, h) = (at(4), at(5), at(6), at(7));
            let s1 = v[e].rotate_right(6) ^ v[e].rotate_right(11) ^ v[e].rotate_right(25);
            let choice = (v[e] & v[f]) ^ (!v[e] & v[g]);
            let first = v[h]
                .wrapping_add(s1)
                .wrapping_add(choice)
                .wrapping_add(rounds[turn])
                .wrapping_add(words[turn]);
            let s0 = v[a].rotate_right(2) ^ v[a].rotate_right(13) ^ v[a].rotate_right(22);
            let majority = (v[a] & v[b]) ^ (v[a] & v[c]) ^ (v[b] & v[c]);
            v[d] = v[d].wrapping_add(first);
            v[h] = first.wrapping_add(s0).wrapping_add(majority);
        }
    }
    for (value, add) in state.iter_mut().zip(v) {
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
}
