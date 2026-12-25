//! Zero-dependency `#![no_std]` reference implementation and benchmark core for ArcheFold.
//!
//! Provides:
//! - [`Fp`]: Deterministic zero-float public-verifier KoalaBear base field ($p = 2^{31} - 2^{24} + 1$).
//! - [`Fp2`], [`Fp3`], [`Fp4`], [`Fp8`], [`Fp9`], [`Fp12`]: Lazy-`u64` single-reduction
//!   and Karatsuba extension towers over KoalaBear.
//! - [`StridedArcFolder`]: Strided radix-$2^\rho$ contiguous power-arc folder over
//!   $\mathbb{F}_{p^9}$ and $\mathbb{F}_{p^{12}}$.
//! - [`BilateralMerkleCap`]: KoalaBear Poseidon2 sponge/compression and bilateral
//!   cap-pruned & deduplicated multi-query Merkle verifier with mandatory
//!   verifier-challenged query-index binding and leaf/node domain separation.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod folding;
pub mod fp;
pub mod merkle;
pub mod towers;

pub use folding::{FoldError, StridedArcFolder};
pub use fp::{Fp, KOALA_PRIME, LAZY_U64_MAX_TERMS};
pub use merkle::{
    checked_merkle_bytes_r0, checked_merkle_bytes_r0_capped, checked_merkle_bytes_r0_dedup,
    checked_merkle_perms, checked_merkle_ver_hashes, merkle_bytes_r0, merkle_bytes_r0_capped,
    merkle_bytes_r0_dedup, merkle_perms, merkle_ver_hashes, BilateralMerkleCap,
    DeduplicatedMultiProof, Digest, MerkleError, MerkleQueryProof, Poseidon2Koala, DIGEST_ELEMS,
    LEAF_DOMAIN_TAG, MAX_MERKLE_DEPTH,
};
pub use towers::{Fp12, Fp2, Fp3, Fp4, Fp4Bin, Fp8, Fp9};
