//! KoalaBear Poseidon2 sponge/compression and bilateral cap-pruned Merkle verifier.
//!
//! Matches `docs/SPEC_AND_BANDWIDTH.md` Section 4.1 accounting identically:
//! - Digest width: 8 KoalaBear `Fp` elements (`32 B`).
//! - Width-16 permutation (`rate = 8` elements = `32 B`, 2-to-1 compression `64 B -> 32 B`).
//! - Width-24 permutation (`rate = 16` elements = `64 B`, Rate-16 leaf hashing).
//! - Piecewise bilateral cap-pruning (`d_cap = 0` unpruned vs. `d_cap > 0` cap-pruned)
//!   and multi-query deduplicated authentication-path verification.

use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;

use crate::fp::Fp;

/// Number of `Fp` elements per digest (`8 * 4 B = 32 B`).
pub const DIGEST_ELEMS: usize = 8;

/// Maximum supported Merkle tree depth (`2^30` leaves), preventing shift wraparound
/// on both 32-bit and 64-bit targets.
pub const MAX_MERKLE_DEPTH: u32 = 30;

/// Explicit canonical capacity-lane domain tag (`1`) separating leaf sponge absorption
/// (`hash_leaf_rate16` lane `19`, `hash_leaf_rate8` lane `11`) from internal 2-to-1
/// compression (`compress`).
pub const LEAF_DOMAIN_TAG: Fp = Fp::from_canonical_u32(1);

/// 32-byte KoalaBear digest (`8` field elements).
pub type Digest = [Fp; DIGEST_ELEMS];

/// Verification errors returned by [`BilateralMerkleCap`].
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum MerkleError {
    /// Leaf index is out of range for the tree depth.
    IndexOutOfRange,
    /// Proof authentication path length does not match `depth - d_cap`.
    InvalidPathLength,
    /// Cap node count does not match `2^{d_cap}` (or `0` when `d_cap == 0`), or `d_cap > depth`.
    InvalidCapLength,
    /// Recomputed cap root does not match the committed Merkle root.
    CapRootMismatch,
    /// Recomputed leaf/path node does not match the committed root or cap node.
    RootOrCapMismatch,
    /// Deduplicated multi-proof is missing a required sibling digest.
    MissingSiblingNode,
    /// Query list is empty or malformed.
    EmptyQueries,
    /// Tree depth is `0` or exceeds [`MAX_MERKLE_DEPTH`].
    InvalidTreeDepth,
    /// Challenged query list or deduplicated multi-proof contains duplicate or unsorted leaf indices.
    DuplicateOrUnsortedLeafIndex,
    /// Proof leaf indices do not match the verifier-challenged `expected_indices`.
    QueryIndexMismatch,
    /// Leaf payload is empty or differs in length across queries in the same batch/proof.
    InvalidLeafLength,
    /// Auxiliary sibling key `(level, sib_idx)` is out of range or duplicated.
    InvalidAuxiliarySibling,
    /// Deduplicated multi-proof contains unreferenced auxiliary sibling entries.
    UnusedAuxiliarySibling,
    /// A digest or leaf field element is not in canonical range `[0, KOALA_PRIME - 1]`.
    NonCanonicalFieldElement,
    /// Byte, hash, or permutation accounting overflowed `usize`.
    AccountingOverflow,
}

/// Returns `true` if every element of `d` is strictly `< KOALA_PRIME`.
#[inline]
fn is_canonical_digest(d: &Digest) -> bool {
    d.iter().all(|x| x.is_canonical())
}

/// Validates that every `Fp` element in `leaf` is strictly `< KOALA_PRIME`.
#[inline]
fn validate_canonical_leaf(leaf: &[Fp]) -> Result<(), MerkleError> {
    if leaf.iter().all(|x| x.is_canonical()) {
        Ok(())
    } else {
        Err(MerkleError::NonCanonicalFieldElement)
    }
}

/// Checked `usize` accumulator addition returning [`MerkleError::AccountingOverflow`] on wrap.
#[inline]
fn checked_merkle_add(acc: usize, delta: usize) -> Result<usize, MerkleError> {
    acc.checked_add(delta).ok_or(MerkleError::AccountingOverflow)
}

/// Checked byte length `4 * leaf_len` of a leaf payload of `Fp` elements (`4 B` each).
#[inline]
fn checked_merkle_leaf_bytes(leaf_len: usize) -> Result<usize, MerkleError> {
    4usize
        .checked_mul(leaf_len)
        .ok_or(MerkleError::AccountingOverflow)
}

/// Validates that `1 <= depth <= MAX_MERKLE_DEPTH` and `d_cap <= depth`.
#[inline]
fn validate_tree_params(depth: u32, d_cap: u32) -> Result<(), MerkleError> {
    if depth == 0 || depth > MAX_MERKLE_DEPTH {
        return Err(MerkleError::InvalidTreeDepth);
    }
    if d_cap > depth {
        return Err(MerkleError::InvalidCapLength);
    }
    Ok(())
}

/// Validates verifier-challenged query indices: non-empty, within `0..(1 << depth)`,
/// and pairwise distinct (returning the sorted unique index vector).
fn validate_expected_indices(
    depth: u32,
    expected_indices: &[usize],
) -> Result<Vec<usize>, MerkleError> {
    if expected_indices.is_empty() {
        return Err(MerkleError::EmptyQueries);
    }
    let num_leaves = 1usize << depth;
    for &idx in expected_indices {
        if idx >= num_leaves {
            return Err(MerkleError::IndexOutOfRange);
        }
    }
    let mut sorted = expected_indices.to_vec();
    sorted.sort_unstable();
    for pair in sorted.windows(2) {
        if pair[0] == pair[1] {
            return Err(MerkleError::DuplicateOrUnsortedLeafIndex);
        }
    }
    Ok(sorted)
}

/// Validates canonicality of `root` and `cap_nodes` and folds `cap_nodes` up to `root`.
///
/// Returns `(cap_ver_hashes, cap_tx_bytes)` on success.
fn verify_cap_nodes(
    root: &Digest,
    d_cap: u32,
    cap_nodes: &[Digest],
) -> Result<(usize, usize), MerkleError> {
    if !is_canonical_digest(root) {
        return Err(MerkleError::NonCanonicalFieldElement);
    }
    if d_cap == 0 {
        if !cap_nodes.is_empty() {
            return Err(MerkleError::InvalidCapLength);
        }
        return Ok((0, 0));
    }

    let expected_cap = 1usize << d_cap;
    if cap_nodes.len() != expected_cap {
        return Err(MerkleError::InvalidCapLength);
    }
    for node in cap_nodes {
        if !is_canonical_digest(node) {
            return Err(MerkleError::NonCanonicalFieldElement);
        }
    }

    let cap_bytes = 32usize
        .checked_mul(expected_cap)
        .ok_or(MerkleError::AccountingOverflow)?;
    let mut ver_hashes = 0usize;
    let mut layer = cap_nodes.to_vec();
    while layer.len() > 1 {
        let mut next = Vec::with_capacity(layer.len() / 2);
        for pair in layer.chunks_exact(2) {
            next.push(Poseidon2Koala::compress(&pair[0], &pair[1]));
            ver_hashes = checked_merkle_add(ver_hashes, 1)?;
        }
        layer = next;
    }
    if &layer[0] != root {
        return Err(MerkleError::CapRootMismatch);
    }
    Ok((ver_hashes, cap_bytes))
}

/// Validates and hashes strictly ascending, unique, non-empty, uniform-length canonical leaves.
///
/// Returns `(leaf_digest_map, leaf_perms, leaf_tx_bytes)`.
fn collect_dedup_leaves(
    depth: u32,
    leaves: &[(usize, Vec<Fp>)],
) -> Result<(BTreeMap<usize, Digest>, usize, usize), MerkleError> {
    let num_leaves = 1usize << depth;
    let expected_leaf_len = leaves[0].1.len();
    if expected_leaf_len == 0 {
        return Err(MerkleError::InvalidLeafLength);
    }

    let mut cur_map: BTreeMap<usize, Digest> = BTreeMap::new();
    let mut prev_idx: Option<usize> = None;
    let mut leaf_perms = 0usize;
    let mut leaf_bytes = 0usize;

    for (idx, payload) in leaves {
        if *idx >= num_leaves {
            return Err(MerkleError::IndexOutOfRange);
        }
        if prev_idx.is_some_and(|p| *idx <= p) {
            return Err(MerkleError::DuplicateOrUnsortedLeafIndex);
        }
        if payload.len() != expected_leaf_len {
            return Err(MerkleError::InvalidLeafLength);
        }
        validate_canonical_leaf(payload)?;

        let (d, l_perms) = Poseidon2Koala::hash_leaf_rate16(payload);
        leaf_perms = checked_merkle_add(leaf_perms, l_perms)?;
        let payload_bytes = checked_merkle_leaf_bytes(payload.len())?;
        leaf_bytes = checked_merkle_add(leaf_bytes, payload_bytes)?;

        if cur_map.insert(*idx, d).is_some() {
            return Err(MerkleError::DuplicateOrUnsortedLeafIndex);
        }
        prev_idx = Some(*idx);
    }

    Ok((cur_map, leaf_perms, leaf_bytes))
}

/// Validates and indexes unique, in-range, canonical auxiliary sibling digests.
///
/// Returns `(aux_map, aux_tx_bytes)`.
fn collect_aux_siblings(
    depth: u32,
    d_cap: u32,
    aux_siblings: &[((u32, usize), Digest)],
) -> Result<(BTreeMap<(u32, usize), Digest>, usize), MerkleError> {
    let mut aux_map: BTreeMap<(u32, usize), Digest> = BTreeMap::new();
    let mut aux_bytes = 0usize;

    for &((level, sib_idx), digest) in aux_siblings {
        if level <= d_cap || level > depth {
            return Err(MerkleError::InvalidAuxiliarySibling);
        }
        let level_width = 1usize << level;
        if sib_idx >= level_width {
            return Err(MerkleError::InvalidAuxiliarySibling);
        }
        if !is_canonical_digest(&digest) {
            return Err(MerkleError::NonCanonicalFieldElement);
        }
        if aux_map.insert((level, sib_idx), digest).is_some() {
            return Err(MerkleError::InvalidAuxiliarySibling);
        }
        aux_bytes = checked_merkle_add(aux_bytes, 32)?;
    }

    Ok((aux_map, aux_bytes))
}

/// KoalaBear Poseidon2-style permutation supporting width-16 (Rate-8) and width-24 (Rate-16).
///
/// Uses the KoalaBear bijection S-box $x \mapsto x^3$ ($\gcd(3, p - 1) = 1$),
/// 4 full external rounds + 20 partial internal rounds + 4 full external rounds,
/// circulant/MDS external diffusion, and diagonal-plus-sum internal diffusion.
///
/// **Benchmark constant & domain-separation contract**:
/// - Round constants (`round_const`) are generated deterministically via domain-separated
///   `SplitMix64` over `(width, round, lane)` and internal diffusion uses invertible diagonal
///   entries `d_i = i + 1` in $\mathbb{F}_p$ for reproducible `#![no_std]` throughput benchmarking.
/// - Leaf absorption and internal 2-to-1 compression are strictly domain-separated:
///   `hash_leaf_rate16` uses width-24 `permute24` (`LEAF_DOMAIN_TAG = 1` in capacity lane `19`,
///   64-bit length in lanes `16..=18`, no feed-forward), `hash_leaf_rate8` uses width-16
///   `permute16` (`LEAF_DOMAIN_TAG = 1` in capacity lane `11`, 64-bit length in lanes `8..=10`,
///   no feed-forward), whereas `compress` uses width-16 `permute16` over `(left || right)` with
///   `out[i] = state[i] + left[i]` feed-forward.
#[derive(Copy, Clone, Debug, Default)]
pub struct Poseidon2Koala;

impl Poseidon2Koala {
    /// Explicit capacity-lane leaf domain tag (`1`), re-exported as [`LEAF_DOMAIN_TAG`].
    pub const LEAF_DOMAIN_TAG: Fp = LEAF_DOMAIN_TAG;
    const EXTERNAL_HALF_ROUNDS: usize = 4;
    const INTERNAL_ROUNDS: usize = 20;

    /// Injective 3-lane 30-bit canonical encoding of a 64-bit leaf length into `Fp` capacity lanes.
    ///
    /// Because `2^30 - 1 = 1_073_741_823 < 2_130_706_433 = KOALA_PRIME`, every lane is strictly
    /// canonical and the 3-tuple is injective over the entire `u64` range.
    #[inline(always)]
    const fn encode_leaf_len_domain_tag(len: usize) -> [Fp; 3] {
        let len64 = len as u64;
        let lo = (len64 & 0x3FFF_FFFF) as u32;
        let mid = ((len64 >> 30) & 0x3FFF_FFFF) as u32;
        let hi = (len64 >> 60) as u32;
        [
            Fp::from_canonical_u32(lo),
            Fp::from_canonical_u32(mid),
            Fp::from_canonical_u32(hi),
        ]
    }

    /// Deterministic domain-separated round constant generator (pure integer LCG/splitmix over Fp).
    #[inline(always)]
    const fn round_const(width: usize, round: usize, lane: usize) -> Fp {
        let mut z = ((width as u64) << 40)
            ^ ((round as u64) << 16)
            ^ (lane as u64)
            ^ 0x9E37_79B9_7F4A_7C15;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^= z >> 31;
        Fp::reduce_u64(z)
    }

    /// 4x4 Poseidon2 lightweight MDS block: M_4 = [[5,7,1,3],[4,6,1,1],[1,3,5,7],[1,1,4,6]].
    #[inline(always)]
    fn mds4(x: &mut [Fp; 4]) {
        let t01 = x[0] + x[1];
        let t23 = x[2] + x[3];
        let t0123 = t01 + t23;
        let t01123 = t0123 + x[1];
        let t01233 = t0123 + x[3];
        x[3] = t01233 + x[0].double();
        x[1] = t01123 + x[2].double();
        x[0] = t01123 + t01;
        x[2] = t01233 + t23;
    }

    /// Applies the Poseidon2 external linear layer to a width-$t$ state ($t \in \{16, 24\}$).
    #[inline]
    fn external_linear<const W: usize>(state: &mut [Fp; W]) {
        // Apply 4x4 MDS on each 4-element block.
        let mut i = 0;
        while i < W {
            let mut blk = [state[i], state[i + 1], state[i + 2], state[i + 3]];
            Self::mds4(&mut blk);
            state[i] = blk[0];
            state[i + 1] = blk[1];
            state[i + 2] = blk[2];
            state[i + 3] = blk[3];
            i += 4;
        }
        // Cross-block sum mixing (Horwitz-style outer circulant).
        let mut sums = [Fp::ZERO; 4];
        let mut j = 0;
        while j < W {
            sums[0] += state[j];
            sums[1] += state[j + 1];
            sums[2] += state[j + 2];
            sums[3] += state[j + 3];
            j += 4;
        }
        let mut k = 0;
        while k < W {
            state[k] += sums[0];
            state[k + 1] += sums[1];
            state[k + 2] += sums[2];
            state[k + 3] += sums[3];
            k += 4;
        }
    }

    /// Applies the Poseidon2 internal linear layer `state[i] = diag[i] * state[i] + sum(state)`.
    #[inline]
    fn internal_linear<const W: usize>(state: &mut [Fp; W]) {
        let mut sum = Fp::ZERO;
        let mut i = 0;
        while i < W {
            sum += state[i];
            i += 1;
        }
        // Distinct non-zero diagonal entries d_i = i + 1 (invertible in F_p, well-mixed).
        let mut j = 0;
        while j < W {
            let diag = Fp::from_canonical_u32((j as u32) + 1);
            state[j] = state[j] * diag + sum;
            j += 1;
        }
    }

    /// Width-16 Poseidon2 permutation.
    pub fn permute16(state: &mut [Fp; 16]) {
        Self::external_linear(state);
        for r in 0..Self::EXTERNAL_HALF_ROUNDS {
            for i in 0..16 {
                state[i] = (state[i] + Self::round_const(16, r, i)).cube();
            }
            Self::external_linear(state);
        }
        for r in 0..Self::INTERNAL_ROUNDS {
            let rc = Self::round_const(16, Self::EXTERNAL_HALF_ROUNDS + r, 0);
            state[0] = (state[0] + rc).cube();
            Self::internal_linear(state);
        }
        for r in 0..Self::EXTERNAL_HALF_ROUNDS {
            let r_idx = Self::EXTERNAL_HALF_ROUNDS + Self::INTERNAL_ROUNDS + r;
            for i in 0..16 {
                state[i] = (state[i] + Self::round_const(16, r_idx, i)).cube();
            }
            Self::external_linear(state);
        }
    }

    /// Width-24 Poseidon2 permutation (Rate-16 = 64 B absorption + 8-element capacity).
    pub fn permute24(state: &mut [Fp; 24]) {
        Self::external_linear(state);
        for r in 0..Self::EXTERNAL_HALF_ROUNDS {
            for i in 0..24 {
                state[i] = (state[i] + Self::round_const(24, r, i)).cube();
            }
            Self::external_linear(state);
        }
        for r in 0..Self::INTERNAL_ROUNDS {
            let rc = Self::round_const(24, Self::EXTERNAL_HALF_ROUNDS + r, 0);
            state[0] = (state[0] + rc).cube();
            Self::internal_linear(state);
        }
        for r in 0..Self::EXTERNAL_HALF_ROUNDS {
            let r_idx = Self::EXTERNAL_HALF_ROUNDS + Self::INTERNAL_ROUNDS + r;
            for i in 0..24 {
                state[i] = (state[i] + Self::round_const(24, r_idx, i)).cube();
            }
            Self::external_linear(state);
        }
    }

    /// 2-to-1 Merkle compression (`64 B -> 32 B`) using one width-16 permutation.
    #[inline]
    pub fn compress(left: &Digest, right: &Digest) -> Digest {
        let mut state = [Fp::ZERO; 16];
        state[..8].copy_from_slice(left);
        state[8..16].copy_from_slice(right);
        Self::permute16(&mut state);
        let mut out = [Fp::ZERO; 8];
        for i in 0..8 {
            // Feed-forward prevents trivial inversion.
            out[i] = state[i] + left[i];
        }
        out
    }

    /// Hashes a leaf of `Fp` elements using Rate-16 (width-24, `64 B/perm`) sponge absorption.
    ///
    /// Encodes the full 64-bit leaf length injectively across capacity lanes `16..=18` and
    /// sets explicit [`LEAF_DOMAIN_TAG`] (`1`) in capacity lane `19`.
    /// Returns `(digest, perm_count)` where `perm_count = ceil(leaf.len() / 16).max(1)`.
    pub fn hash_leaf_rate16(leaf: &[Fp]) -> (Digest, usize) {
        let mut state = [Fp::ZERO; 24];
        let tag = Self::encode_leaf_len_domain_tag(leaf.len());
        state[16] = tag[0];
        state[17] = tag[1];
        state[18] = tag[2];
        state[19] = LEAF_DOMAIN_TAG;
        let mut perms = 0usize;
        if leaf.is_empty() {
            Self::permute24(&mut state);
            perms = 1;
        } else {
            for chunk in leaf.chunks(16) {
                for (i, &val) in chunk.iter().enumerate() {
                    state[i] += val;
                }
                Self::permute24(&mut state);
                perms += 1;
            }
        }
        let mut out = [Fp::ZERO; 8];
        out.copy_from_slice(&state[..8]);
        (out, perms)
    }

    /// Hashes a leaf of `Fp` elements using Rate-8 (width-16, `32 B/perm`) sponge absorption.
    ///
    /// Encodes the full 64-bit leaf length injectively across capacity lanes `8..=10` and
    /// sets explicit [`LEAF_DOMAIN_TAG`] (`1`) in capacity lane `11`.
    pub fn hash_leaf_rate8(leaf: &[Fp]) -> (Digest, usize) {
        let mut state = [Fp::ZERO; 16];
        let tag = Self::encode_leaf_len_domain_tag(leaf.len());
        state[8] = tag[0];
        state[9] = tag[1];
        state[10] = tag[2];
        state[11] = LEAF_DOMAIN_TAG;
        let mut perms = 0usize;
        if leaf.is_empty() {
            Self::permute16(&mut state);
            perms = 1;
        } else {
            for chunk in leaf.chunks(8) {
                for (i, &val) in chunk.iter().enumerate() {
                    state[i] += val;
                }
                Self::permute16(&mut state);
                perms += 1;
            }
        }
        let mut out = [Fp::ZERO; 8];
        out.copy_from_slice(&state[..8]);
        (out, perms)
    }
}

// ============================================================================
// Exact Bilateral Cap-Pruning & Deduplicated Accounting (Parity with Python)
// ============================================================================

/// Non-panicking checked uncoalesced Round-0 proof bytes matching `docs/SPEC_AND_BANDWIDTH.md` §4.1.
#[inline]
pub fn checked_merkle_bytes_r0(q: usize, h: u32, b_leaf: usize, d_cap: u32) -> Option<usize> {
    if h > MAX_MERKLE_DEPTH || d_cap > h {
        return None;
    }
    if d_cap == 0 {
        let path_bytes = 32usize.checked_mul(h as usize)?;
        let per_query = b_leaf.checked_add(path_bytes)?;
        q.checked_mul(per_query)
    } else {
        let path_bytes = 32usize.checked_mul((h - d_cap) as usize)?;
        let per_query = b_leaf.checked_add(path_bytes)?;
        let query_bytes = q.checked_mul(per_query)?;
        let cap_bytes = 32usize.checked_mul(1usize << d_cap)?;
        query_bytes.checked_add(cap_bytes)
    }
}

/// Exact uncoalesced Round-0 proof bytes matching `docs/SPEC_AND_BANDWIDTH.md` §4.1.
#[inline]
pub const fn merkle_bytes_r0(q: usize, h: u32, b_leaf: usize, d_cap: u32) -> usize {
    assert!(h <= MAX_MERKLE_DEPTH, "h must be <= MAX_MERKLE_DEPTH");
    assert!(d_cap <= h, "d_cap must be <= h");
    if d_cap == 0 {
        q * (b_leaf + 32 * (h as usize))
    } else {
        q * (b_leaf + 32 * ((h - d_cap) as usize)) + 32 * (1usize << d_cap)
    }
}

/// Non-panicking checked deduplicated worst-case multi-query Round-0 proof bytes.
pub fn checked_merkle_bytes_r0_dedup(
    q: usize,
    h: u32,
    b_leaf: usize,
    d_cap: u32,
) -> Option<usize> {
    if h > MAX_MERKLE_DEPTH || d_cap > h {
        return None;
    }
    let max_leaves = 1usize << h;
    let unique_leaves = if q < max_leaves { q } else { max_leaves };
    let cap_bytes = if d_cap == 0 {
        0usize
    } else {
        32usize.checked_mul(1usize << d_cap)?
    };
    let mut sibling_nodes = 0usize;
    let mut level = d_cap;
    while level < h {
        let level_width = 1usize << level;
        let add = if q < level_width { q } else { level_width };
        sibling_nodes = sibling_nodes.checked_add(add)?;
        level += 1;
    }
    let leaf_bytes = b_leaf.checked_mul(unique_leaves)?;
    let sib_bytes = 32usize.checked_mul(sibling_nodes)?;
    leaf_bytes.checked_add(cap_bytes)?.checked_add(sib_bytes)
}

/// Exact deduplicated worst-case multi-query Round-0 proof bytes:
///
/// `B_leaf * min(q, 2^H) + 32 * 2^{d_cap} * 1_{d_cap >= 1} + 32 * sum_{l = d_cap}^{H - 1} min(q, 2^l)`.
pub const fn merkle_bytes_r0_dedup(q: usize, h: u32, b_leaf: usize, d_cap: u32) -> usize {
    assert!(h <= MAX_MERKLE_DEPTH, "h must be <= MAX_MERKLE_DEPTH");
    assert!(d_cap <= h, "d_cap must be <= h");
    let max_leaves = 1usize << h;
    let unique_leaves = if q < max_leaves { q } else { max_leaves };
    let cap_bytes = if d_cap == 0 {
        0
    } else {
        32 * (1usize << d_cap)
    };
    let mut sibling_nodes = 0usize;
    let mut level = d_cap;
    while level < h {
        let level_width = 1usize << level;
        sibling_nodes += if q < level_width { q } else { level_width };
        level += 1;
    }
    b_leaf * unique_leaves + cap_bytes + 32 * sibling_nodes
}

/// Non-panicking checked deduplicated Round-0 bytes capped by `4 * n_tot`.
#[inline]
pub fn checked_merkle_bytes_r0_capped(
    q: usize,
    h: u32,
    b_leaf: usize,
    d_cap: u32,
    n_tot: usize,
) -> Option<usize> {
    let dedup = checked_merkle_bytes_r0_dedup(q, h, b_leaf, d_cap)?;
    let full_oracle = 4usize.checked_mul(n_tot)?;
    Some(if dedup < full_oracle {
        dedup
    } else {
        full_oracle
    })
}

/// Deduplicated Round-0 bytes capped by the full-oracle codeword size `4 * n_tot`.
#[inline]
pub const fn merkle_bytes_r0_capped(
    q: usize,
    h: u32,
    b_leaf: usize,
    d_cap: u32,
    n_tot: usize,
) -> usize {
    let dedup = merkle_bytes_r0_dedup(q, h, b_leaf, d_cap);
    let full_oracle = 4 * n_tot;
    if dedup < full_oracle {
        dedup
    } else {
        full_oracle
    }
}

/// Non-panicking checked uncoalesced verification compression hashes matching §4.1.
#[inline]
pub fn checked_merkle_ver_hashes(q: usize, h: u32, d_cap: u32) -> Option<usize> {
    if h > MAX_MERKLE_DEPTH || d_cap > h {
        return None;
    }
    if d_cap == 0 {
        q.checked_mul(h as usize)
    } else {
        let path_hashes = q.checked_mul((h - d_cap) as usize)?;
        let cap_hashes = (1usize << d_cap) - 1;
        path_hashes.checked_add(cap_hashes)
    }
}

/// Exact uncoalesced verification compression hashes matching §4.1.
#[inline]
pub const fn merkle_ver_hashes(q: usize, h: u32, d_cap: u32) -> usize {
    assert!(h <= MAX_MERKLE_DEPTH, "h must be <= MAX_MERKLE_DEPTH");
    assert!(d_cap <= h, "d_cap must be <= h");
    if d_cap == 0 {
        q * (h as usize)
    } else {
        q * ((h - d_cap) as usize) + (1usize << d_cap) - 1
    }
}

/// Non-panicking checked total Poseidon2 permutations (compressions + leaf absorption).
#[inline]
pub fn checked_merkle_perms(
    q: usize,
    h: u32,
    b_leaf: usize,
    d_cap: u32,
    rate_bytes: usize,
) -> Option<usize> {
    if rate_bytes == 0 {
        return None;
    }
    let ver_hashes = checked_merkle_ver_hashes(q, h, d_cap)?;
    let leaf_blocks = b_leaf.div_ceil(rate_bytes);
    let leaf_perms = q.checked_mul(leaf_blocks)?;
    ver_hashes.checked_add(leaf_perms)
}

/// Exact total Poseidon2 permutations (compressions + leaf absorption) at `rate_bytes` (`32` or `64`).
#[inline]
pub const fn merkle_perms(
    q: usize,
    h: u32,
    b_leaf: usize,
    d_cap: u32,
    rate_bytes: usize,
) -> usize {
    assert!(rate_bytes > 0, "rate_bytes must be > 0");
    let leaf_blocks = b_leaf.div_ceil(rate_bytes);
    merkle_ver_hashes(q, h, d_cap) + q * leaf_blocks
}

// ============================================================================
// Bilateral Cap-Pruned & Deduplicated Merkle Tree Implementation
// ============================================================================

/// Single-query authentication proof for a leaf in [`BilateralMerkleCap`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MerkleQueryProof {
    /// Leaf index in `0..2^depth`.
    pub index: usize,
    /// Raw leaf `Fp` payload.
    pub leaf: Vec<Fp>,
    /// Sibling digests from leaf level up to `d_cap` (`depth - d_cap` digests).
    pub siblings: Vec<Digest>,
}

/// Deduplicated multi-query authentication proof coalescing shared internal nodes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeduplicatedMultiProof {
    /// Sorted unique `(leaf_index, leaf_payload)` pairs.
    pub leaves: Vec<(usize, Vec<Fp>)>,
    /// Cap nodes at depth `d_cap` (`2^{d_cap}` digests when `d_cap > 0`, empty when `d_cap == 0`).
    pub cap_nodes: Vec<Digest>,
    /// Deduplicated sibling digests indexed by `(level_from_root, node_index)` for `d_cap < level <= depth`.
    pub aux_siblings: Vec<((u32, usize), Digest)>,
}

/// Complete binary Poseidon2 Merkle tree with configurable bilateral cap depth `d_cap`.
///
/// Heap layout: 1-indexed binary tree where `nodes[1]` is the root, and leaves occupy
/// `nodes[2^depth .. 2^{depth+1}]`.
#[derive(Clone, Debug)]
pub struct BilateralMerkleCap {
    /// Tree depth $H$ (`num_leaves = 2^H`).
    pub depth: u32,
    /// Cap depth $d_{\text{cap}} \in [0, H]$.
    pub d_cap: u32,
    /// Number of `Fp` elements per leaf (`b_leaf / 4`).
    pub leaf_elems: usize,
    /// Committed root digest `nodes[1]`.
    pub root: Digest,
    /// Full 1-indexed tree nodes (`len = 2^{H+1}`).
    nodes: Vec<Digest>,
}

impl BilateralMerkleCap {
    /// Builds a Poseidon2 Merkle tree over `leaves` (`leaves.len() == 2^depth`) with cap depth `d_cap`.
    pub fn build(leaves: &[Vec<Fp>], d_cap: u32) -> Self {
        let n = leaves.len();
        assert!(
            n.is_power_of_two() && n >= 2,
            "leaf count must be power of two >= 2"
        );
        let depth = n.trailing_zeros();
        assert!(
            depth >= 1 && depth <= MAX_MERKLE_DEPTH,
            "tree depth must be in 1..=MAX_MERKLE_DEPTH"
        );
        assert!(d_cap <= depth, "d_cap must be <= tree depth");
        let leaf_elems = leaves[0].len();
        assert!(leaf_elems > 0, "leaf payload must be non-empty");

        let mut nodes = vec![[Fp::ZERO; DIGEST_ELEMS]; 2 * n];
        for (i, leaf) in leaves.iter().enumerate() {
            assert_eq!(leaf.len(), leaf_elems, "all leaves must have equal length");
            let (digest, _) = Poseidon2Koala::hash_leaf_rate16(leaf);
            nodes[n + i] = digest;
        }
        for idx in (1..n).rev() {
            nodes[idx] = Poseidon2Koala::compress(&nodes[2 * idx], &nodes[2 * idx + 1]);
        }
        let root = nodes[1];
        Self {
            depth,
            d_cap,
            leaf_elems,
            root,
            nodes,
        }
    }

    /// Returns the cap nodes at depth `d_cap` (`empty` when `d_cap == 0`, `2^{d_cap}` digests when `d_cap > 0`).
    pub fn cap_nodes(&self) -> Vec<Digest> {
        if self.d_cap == 0 {
            Vec::new()
        } else {
            let start = 1usize << self.d_cap;
            let end = start << 1;
            self.nodes[start..end].to_vec()
        }
    }

    /// Opens a single leaf at `index` with path truncated at `self.d_cap`.
    pub fn open(&self, index: usize, leaves: &[Vec<Fp>]) -> MerkleQueryProof {
        let n = 1usize << self.depth;
        assert!(index < n);
        let steps = (self.depth - self.d_cap) as usize;
        let mut siblings = Vec::with_capacity(steps);
        let mut pos = n + index;
        for _ in 0..steps {
            siblings.push(self.nodes[pos ^ 1]);
            pos >>= 1;
        }
        MerkleQueryProof {
            index,
            leaf: leaves[index].clone(),
            siblings,
        }
    }

    /// Verifies a batch of uncoalesced single-query proofs against `root`, `cap_nodes`,
    /// and the mandatory verifier-challenged `expected_indices`.
    ///
    /// Enforces that `expected_indices` is non-empty, within `0..(1 << depth)`, pairwise
    /// distinct, and matched 1-to-1 by `proofs[k].index == expected_indices[k]`.
    /// Returns `(ver_hashes, rate16_perms, tx_bytes)` on success, matching §4.1 formulas identically.
    pub fn verify_batch(
        root: &Digest,
        depth: u32,
        d_cap: u32,
        cap_nodes: &[Digest],
        expected_indices: &[usize],
        proofs: &[MerkleQueryProof],
    ) -> Result<(usize, usize, usize), MerkleError> {
        validate_tree_params(depth, d_cap)?;
        if expected_indices.is_empty() || proofs.is_empty() {
            return Err(MerkleError::EmptyQueries);
        }
        let _ = validate_expected_indices(depth, expected_indices)?;

        let (mut ver_hashes, mut tx_bytes) = verify_cap_nodes(root, d_cap, cap_nodes)?;
        let expected_leaf_len = proofs[0].leaf.len();
        if expected_leaf_len == 0 {
            return Err(MerkleError::InvalidLeafLength);
        }

        let expected_path_len = (depth - d_cap) as usize;
        let num_leaves = 1usize << depth;
        if proofs.len() != expected_indices.len() {
            return Err(MerkleError::QueryIndexMismatch);
        }
        let mut leaf_perms = 0usize;

        for (proof, &exp_idx) in proofs.iter().zip(expected_indices.iter()) {
            if proof.index >= num_leaves {
                return Err(MerkleError::IndexOutOfRange);
            }
            if proof.index != exp_idx {
                return Err(MerkleError::QueryIndexMismatch);
            }
            if proof.leaf.len() != expected_leaf_len {
                return Err(MerkleError::InvalidLeafLength);
            }
            if proof.siblings.len() != expected_path_len {
                return Err(MerkleError::InvalidPathLength);
            }
            validate_canonical_leaf(&proof.leaf)?;
            for sib in &proof.siblings {
                if !is_canonical_digest(sib) {
                    return Err(MerkleError::NonCanonicalFieldElement);
                }
            }

            let (mut cur, l_perms) = Poseidon2Koala::hash_leaf_rate16(&proof.leaf);
            leaf_perms = checked_merkle_add(leaf_perms, l_perms)?;
            let leaf_bytes = checked_merkle_leaf_bytes(proof.leaf.len())?;
            let sib_bytes = 32usize
                .checked_mul(proof.siblings.len())
                .ok_or(MerkleError::AccountingOverflow)?;
            tx_bytes = checked_merkle_add(tx_bytes, leaf_bytes)?;
            tx_bytes = checked_merkle_add(tx_bytes, sib_bytes)?;

            let mut idx = proof.index;
            for sib in &proof.siblings {
                cur = if idx & 1 == 0 {
                    Poseidon2Koala::compress(&cur, sib)
                } else {
                    Poseidon2Koala::compress(sib, &cur)
                };
                ver_hashes = checked_merkle_add(ver_hashes, 1)?;
                idx >>= 1;
            }

            let target = if d_cap == 0 { root } else { &cap_nodes[idx] };
            if &cur != target {
                return Err(MerkleError::RootOrCapMismatch);
            }
        }

        let total_perms = checked_merkle_add(ver_hashes, leaf_perms)?;
        Ok((ver_hashes, total_perms, tx_bytes))
    }

    /// Generates a deduplicated multi-query proof coalescing all shared internal nodes.
    pub fn open_multi_dedup(&self, indices: &[usize], leaves: &[Vec<Fp>]) -> DeduplicatedMultiProof {
        let n = 1usize << self.depth;
        let mut unique_indices: Vec<usize> = indices.to_vec();
        unique_indices.sort_unstable();
        unique_indices.dedup();

        let opened_leaves: Vec<(usize, Vec<Fp>)> = unique_indices
            .iter()
            .map(|&idx| {
                assert!(idx < n);
                (idx, leaves[idx].clone())
            })
            .collect();

        // Track which nodes at the current level are computable by the verifier.
        let mut known_at_level: Vec<usize> = unique_indices;
        let mut aux_siblings: Vec<((u32, usize), Digest)> = Vec::new();

        for level in (self.d_cap + 1..=self.depth).rev() {
            let level_base = 1usize << level;
            let mut next_level: Vec<usize> = Vec::new();
            let mut i = 0;
            while i < known_at_level.len() {
                let idx = known_at_level[i];
                let sib = idx ^ 1;
                if i + 1 < known_at_level.len() && known_at_level[i + 1] == sib {
                    // Both children are known — zero auxiliary sibling transmitted!
                    next_level.push(idx >> 1);
                    i += 2;
                } else {
                    aux_siblings.push(((level, sib), self.nodes[level_base + sib]));
                    next_level.push(idx >> 1);
                    i += 1;
                }
            }
            known_at_level = next_level;
        }

        DeduplicatedMultiProof {
            leaves: opened_leaves,
            cap_nodes: self.cap_nodes(),
            aux_siblings,
        }
    }

    /// Verifies a deduplicated multi-query proof against `root` and the mandatory
    /// verifier-challenged `expected_indices`.
    ///
    /// Enforces that `expected_indices` is non-empty, within `0..(1 << depth)`, pairwise
    /// distinct, and matched 1-to-1 by the sorted unique indices in `proof.leaves`.
    /// Returns `(ver_hashes, rate16_perms, tx_bytes)` on success.
    pub fn verify_multi_dedup(
        root: &Digest,
        depth: u32,
        d_cap: u32,
        expected_indices: &[usize],
        proof: &DeduplicatedMultiProof,
    ) -> Result<(usize, usize, usize), MerkleError> {
        validate_tree_params(depth, d_cap)?;
        if expected_indices.is_empty() || proof.leaves.is_empty() {
            return Err(MerkleError::EmptyQueries);
        }
        let sorted_expected = validate_expected_indices(depth, expected_indices)?;

        let (mut ver_hashes, mut tx_bytes) = verify_cap_nodes(root, d_cap, &proof.cap_nodes)?;
        let (mut cur_map, leaf_perms, leaf_bytes) = collect_dedup_leaves(depth, &proof.leaves)?;
        if proof.leaves.len() != sorted_expected.len()
            || proof
                .leaves
                .iter()
                .zip(sorted_expected.iter())
                .any(|((idx, _), &exp)| *idx != exp)
        {
            return Err(MerkleError::QueryIndexMismatch);
        }
        tx_bytes = checked_merkle_add(tx_bytes, leaf_bytes)?;

        let (mut aux_map, aux_bytes) = collect_aux_siblings(depth, d_cap, &proof.aux_siblings)?;
        tx_bytes = checked_merkle_add(tx_bytes, aux_bytes)?;

        for level in (d_cap + 1..=depth).rev() {
            let mut next_map: BTreeMap<usize, Digest> = BTreeMap::new();
            let keys: Vec<usize> = cur_map.keys().copied().collect();
            for idx in keys {
                let parent = idx >> 1;
                if next_map.contains_key(&parent) {
                    continue;
                }
                let left_idx = parent << 1;
                let right_idx = left_idx | 1;
                let left = match cur_map.get(&left_idx).copied() {
                    Some(d) => d,
                    None => aux_map
                        .remove(&(level, left_idx))
                        .ok_or(MerkleError::MissingSiblingNode)?,
                };
                let right = match cur_map.get(&right_idx).copied() {
                    Some(d) => d,
                    None => aux_map
                        .remove(&(level, right_idx))
                        .ok_or(MerkleError::MissingSiblingNode)?,
                };
                next_map.insert(parent, Poseidon2Koala::compress(&left, &right));
                ver_hashes = checked_merkle_add(ver_hashes, 1)?;
            }
            cur_map = next_map;
        }

        if !aux_map.is_empty() {
            return Err(MerkleError::UnusedAuxiliarySibling);
        }

        for (idx, digest) in cur_map {
            let target = if d_cap == 0 {
                root
            } else {
                proof
                    .cap_nodes
                    .get(idx)
                    .ok_or(MerkleError::IndexOutOfRange)?
            };
            if &digest != target {
                return Err(MerkleError::RootOrCapMismatch);
            }
        }

        let total_perms = checked_merkle_add(ver_hashes, leaf_perms)?;
        Ok((ver_hashes, total_perms, tx_bytes))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp::KOALA_PRIME;

    fn sample_canonical_leaves() -> Vec<Vec<Fp>> {
        (0..16u32)
            .map(|i| {
                (0..8u32)
                    .map(|j| Fp::from_canonical_u32(i * 17 + j + 1))
                    .collect()
            })
            .collect()
    }

    #[test]
    fn non_canonical_field_element_rejected_across_root_leaf_and_siblings() {
        assert_eq!(Fp(KOALA_PRIME - 1).is_canonical(), true);
        assert_eq!(Fp(KOALA_PRIME).is_canonical(), false);
        assert_eq!(Fp(u32::MAX).is_canonical(), false);

        let leaves = sample_canonical_leaves();
        let tree = BilateralMerkleCap::build(&leaves, 1);
        let queries = [1usize, 6usize];
        let valid_cap = tree.cap_nodes();
        let valid_batch: Vec<MerkleQueryProof> =
            queries.iter().map(|&q| tree.open(q, &leaves)).collect();
        let valid_dedup = tree.open_multi_dedup(&queries, &leaves);

        assert_eq!(
            BilateralMerkleCap::verify_batch(
                &tree.root,
                tree.depth,
                tree.d_cap,
                &valid_cap,
                &queries,
                &valid_batch,
            ),
            Ok((7, 9, 320))
        );
        assert_eq!(
            BilateralMerkleCap::verify_multi_dedup(
                &tree.root,
                tree.depth,
                tree.d_cap,
                &queries,
                &valid_dedup,
            ),
            Ok((6, 8, 256))
        );

        // (a) 1-Hot non-canonical element (>= KOALA_PRIME) injected into the root digest.
        let mut bad_root = tree.root;
        bad_root[0] = Fp(KOALA_PRIME);
        assert_eq!(
            BilateralMerkleCap::verify_multi_dedup(
                &bad_root,
                tree.depth,
                tree.d_cap,
                &queries,
                &valid_dedup,
            ),
            Err(MerkleError::NonCanonicalFieldElement)
        );
        assert_eq!(
            BilateralMerkleCap::verify_batch(
                &bad_root,
                tree.depth,
                tree.d_cap,
                &valid_cap,
                &queries,
                &valid_batch,
            ),
            Err(MerkleError::NonCanonicalFieldElement)
        );

        // (b) 1-Hot non-canonical element (>= KOALA_PRIME) injected into a leaf payload.
        let mut bad_dedup_leaf = valid_dedup.clone();
        bad_dedup_leaf.leaves[0].1[3] = Fp(KOALA_PRIME);
        assert_eq!(
            BilateralMerkleCap::verify_multi_dedup(
                &tree.root,
                tree.depth,
                tree.d_cap,
                &queries,
                &bad_dedup_leaf,
            ),
            Err(MerkleError::NonCanonicalFieldElement)
        );

        let mut bad_batch_leaf = valid_batch.clone();
        bad_batch_leaf[0].leaf[3] = Fp(KOALA_PRIME);
        assert_eq!(
            BilateralMerkleCap::verify_batch(
                &tree.root,
                tree.depth,
                tree.d_cap,
                &valid_cap,
                &queries,
                &bad_batch_leaf,
            ),
            Err(MerkleError::NonCanonicalFieldElement)
        );

        // (c) 1-Hot non-canonical element (>= KOALA_PRIME) injected into an auxiliary sibling digest.
        let mut bad_dedup_sib = valid_dedup.clone();
        bad_dedup_sib.aux_siblings[0].1[7] = Fp(KOALA_PRIME);
        assert_eq!(
            BilateralMerkleCap::verify_multi_dedup(
                &tree.root,
                tree.depth,
                tree.d_cap,
                &queries,
                &bad_dedup_sib,
            ),
            Err(MerkleError::NonCanonicalFieldElement)
        );

        let mut bad_batch_sib = valid_batch.clone();
        bad_batch_sib[1].siblings[0][2] = Fp(KOALA_PRIME);
        assert_eq!(
            BilateralMerkleCap::verify_batch(
                &tree.root,
                tree.depth,
                tree.d_cap,
                &valid_cap,
                &queries,
                &bad_batch_sib,
            ),
            Err(MerkleError::NonCanonicalFieldElement)
        );

        // Cap-node canonicality boundary check at u32::MAX.
        let mut bad_dedup_cap = valid_dedup;
        bad_dedup_cap.cap_nodes[1][4] = Fp(u32::MAX);
        assert_eq!(
            BilateralMerkleCap::verify_multi_dedup(
                &tree.root,
                tree.depth,
                tree.d_cap,
                &queries,
                &bad_dedup_cap,
            ),
            Err(MerkleError::NonCanonicalFieldElement)
        );

        let mut bad_cap = valid_cap;
        bad_cap[1][4] = Fp(u32::MAX);
        assert_eq!(
            BilateralMerkleCap::verify_batch(
                &tree.root,
                tree.depth,
                tree.d_cap,
                &bad_cap,
                &queries,
                &valid_batch,
            ),
            Err(MerkleError::NonCanonicalFieldElement)
        );
    }

    #[test]
    fn checked_merkle_accounting_overflow_1hot_boundaries() {
        assert_eq!(checked_merkle_add(usize::MAX - 1, 1), Ok(usize::MAX));
        assert_eq!(checked_merkle_add(usize::MAX, 0), Ok(usize::MAX));
        assert_eq!(
            checked_merkle_add(usize::MAX, 1),
            Err(MerkleError::AccountingOverflow)
        );

        let max_safe_elems = usize::MAX / 4;
        assert_eq!(
            checked_merkle_leaf_bytes(max_safe_elems),
            Ok(max_safe_elems * 4)
        );
        assert_eq!(
            checked_merkle_leaf_bytes((usize::MAX / 4) + 1),
            Err(MerkleError::AccountingOverflow)
        );
    }
}
