//! KoalaBear prime field $\mathbb{F}_p$ ($p = 2^{31} - 2^{24} + 1 = 2{,}130{,}706{,}433$).
//!
//! Deterministic `#![no_std]`, `#![forbid(unsafe_code)]`, zero-float public-verifier
//! arithmetic verified against exact `u128` modular reduction. Ring operations (`+`, `-`, `*`,
//! `reduce_u64`, `pow`, `pow_p_minus_2`) use straight-line integer masks, whereas public-input
//! helpers (`Fp::inv`, `Fp::try_from_canonical_u32`, `Fp::primitive_root_of_unity`, and
//! extension-tower `pow_u32`) intentionally branch on public verifier inputs.

use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

/// KoalaBear prime $p = 2^{31} - 2^{24} + 1 = 2{,}130{,}706{,}433$.
pub const KOALA_PRIME: u32 = (1u32 << 31) - (1u32 << 24) + 1;

/// KoalaBear prime as `u64`.
pub const KOALA_PRIME_U64: u64 = KOALA_PRIME as u64;

/// Maximum number of unreduced `(p - 1)^2` products guaranteed to fit in `u64`.
///
/// Exact check:
/// - `4 * (p - 1)^2 = 18_159_639_597_464_682_496 < u64::MAX` (`98.44%` capacity)
/// - `5 * (p - 1)^2 > u64::MAX`
pub const LAZY_U64_MAX_TERMS: u64 = 4;

/// Barrett constant $\mu = \lfloor 2^{64} / p \rfloor$.
const BARRETT_MU: u64 = ((1u128 << 64) / (KOALA_PRIME as u128)) as u64;

/// Multiplicative generator of $\mathbb{F}_p^\times$ ($g = 3$).
pub const MULTIPLICATIVE_GENERATOR: Fp = Fp(3);

/// Canonical element of the KoalaBear prime field $\mathbb{F}_p$, stored in `[0, p - 1]`.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash)]
#[repr(transparent)]
pub struct Fp(pub(crate) u32);

impl Fp {
    /// Additive identity `0`.
    pub const ZERO: Self = Self(0);

    /// Multiplicative identity `1`.
    pub const ONE: Self = Self(1);

    /// Two (`2`).
    pub const TWO: Self = Self(2);

    /// Three (`3`).
    pub const THREE: Self = Self(3);

    /// Four (`4`).
    pub const FOUR: Self = Self(4);

    /// Constructs a canonical field element from a `u32` via modular reduction.
    #[inline(always)]
    pub const fn new(x: u32) -> Self {
        Self::reduce_u64(x as u64)
    }

    /// Constructs a field element from a value already guaranteed to be `< KOALA_PRIME`.
    ///
    /// Panics in both debug and release builds if `x >= KOALA_PRIME`.
    #[inline(always)]
    pub const fn from_canonical_u32(x: u32) -> Self {
        assert!(
            x < KOALA_PRIME,
            "Fp::from_canonical_u32 requires x < KOALA_PRIME"
        );
        Self(x)
    }

    /// Returns `true` if and only if the inner representation is strictly `< KOALA_PRIME`.
    #[inline(always)]
    pub const fn is_canonical(self) -> bool {
        self.0 < KOALA_PRIME
    }

    /// Constructs a canonical field element if `x < KOALA_PRIME`, returning `None` otherwise.
    #[inline(always)]
    pub const fn try_from_canonical_u32(x: u32) -> Option<Self> {
        if x < KOALA_PRIME {
            Some(Self(x))
        } else {
            None
        }
    }

    /// Returns the canonical representative in `[0, KOALA_PRIME - 1]`.
    #[inline(always)]
    pub const fn to_u32(self) -> u32 {
        self.0
    }

    /// Returns the canonical representative widened to `u64`.
    #[inline(always)]
    pub const fn to_u64(self) -> u64 {
        self.0 as u64
    }

    /// Serializes the canonical value as 4 little-endian bytes.
    #[inline(always)]
    pub const fn to_le_bytes(self) -> [u8; 4] {
        self.0.to_le_bytes()
    }

    /// Deserializes 4 little-endian bytes and reduces modulo `KOALA_PRIME`.
    ///
    /// This performs modular reduction and accepts any `u32`. Wire-protocol parsers
    /// that must reject non-canonical encodings (`u32 >= KOALA_PRIME`) should use
    /// [`Fp::from_canonical_le_bytes`] instead.
    #[inline(always)]
    pub const fn from_le_bytes(bytes: [u8; 4]) -> Self {
        Self::new(u32::from_le_bytes(bytes))
    }

    /// Deserializes 4 little-endian bytes strictly as a canonical field element (`< KOALA_PRIME`).
    ///
    /// Returns `None` if the decoded `u32` is `>= KOALA_PRIME`.
    #[inline(always)]
    pub const fn from_canonical_le_bytes(bytes: [u8; 4]) -> Option<Self> {
        Self::try_from_canonical_u32(u32::from_le_bytes(bytes))
    }

    /// Straight-line mask-selected Barrett reduction of any `x: u64` modulo `KOALA_PRIME`.
    ///
    /// For every $x \in [0, 2^{64} - 1]$, $q = \lfloor x \cdot \lfloor 2^{64}/p \rfloor / 2^{64} \rfloor$
    /// satisfies $0 \le x - q p < 2 p$, so one mask-selected conditional subtraction yields
    /// the exact canonical residue in `[0, p - 1]`.
    #[inline(always)]
    pub const fn reduce_u64(x: u64) -> Self {
        let q = (((x as u128) * (BARRETT_MU as u128)) >> 64) as u64;
        let r = x.wrapping_sub(q.wrapping_mul(KOALA_PRIME_U64));
        let diff = r.wrapping_sub(KOALA_PRIME_U64);
        // If r < p, diff underflows so bit 63 is 1 -> mask = u64::MAX -> select r.
        // Otherwise diff < p so bit 63 is 0 -> mask = 0 -> select diff.
        let mask = 0u64.wrapping_sub(diff >> 63);
        Self(((r & mask) | (diff & !mask)) as u32)
    }

    /// Exact `u128` reference multiplication used for KAT cross-verification.
    #[inline(always)]
    pub const fn mul_u128_ref(self, rhs: Self) -> Self {
        let prod = (self.0 as u128) * (rhs.0 as u128);
        Self((prod % (KOALA_PRIME as u128)) as u32)
    }

    /// Mask-selected addition modulo `KOALA_PRIME`.
    #[inline(always)]
    pub const fn add_const(self, rhs: Self) -> Self {
        let sum = self.0.wrapping_add(rhs.0);
        let diff = sum.wrapping_sub(KOALA_PRIME);
        let mask = 0u32.wrapping_sub(diff >> 31);
        Self((sum & mask) | (diff & !mask))
    }

    /// Mask-selected subtraction modulo `KOALA_PRIME`.
    #[inline(always)]
    pub const fn sub_const(self, rhs: Self) -> Self {
        let diff = self.0.wrapping_sub(rhs.0);
        let mask = 0u32.wrapping_sub(diff >> 31);
        Self(diff.wrapping_add(KOALA_PRIME & mask))
    }

    /// Mask-selected negation modulo `KOALA_PRIME`.
    #[inline(always)]
    pub const fn neg_const(self) -> Self {
        let is_nonzero = ((self.0 | self.0.wrapping_neg()) >> 31) as u32;
        let mask = 0u32.wrapping_sub(is_nonzero);
        Self(KOALA_PRIME.wrapping_sub(self.0) & mask)
    }

    /// Doubles the field element (`2 * self`).
    #[inline(always)]
    pub const fn double(self) -> Self {
        self.add_const(self)
    }

    /// Multiplies by 3 (`3 * self`).
    #[inline(always)]
    pub const fn mul3(self) -> Self {
        self.double().add_const(self)
    }

    /// Multiplies by 4 (`4 * self`).
    #[inline(always)]
    pub const fn mul4(self) -> Self {
        self.double().double()
    }

    /// Straight-line Barrett multiplication modulo `KOALA_PRIME`.
    #[inline(always)]
    pub const fn mul_const(self, rhs: Self) -> Self {
        Self::reduce_u64((self.0 as u64) * (rhs.0 as u64))
    }

    /// Squaring modulo `KOALA_PRIME`.
    #[inline(always)]
    pub const fn square(self) -> Self {
        self.mul_const(self)
    }

    /// Cube (`self^3`), used as the KoalaBear Poseidon2 S-box bijection ($\gcd(3, p - 1) = 1$).
    #[inline(always)]
    pub const fn cube(self) -> Self {
        self.square().mul_const(self)
    }

    /// Fixed-64-iteration mask-selected square-and-multiply exponentiation by a 64-bit exponent.
    #[inline]
    pub const fn pow(self, mut exp: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        let mut i = 0;
        while i < 64 {
            let bit = (exp & 1) as u32;
            let mask = 0u32.wrapping_sub(bit);
            let prod = acc.mul_const(base);
            acc = Self((prod.0 & mask) | (acc.0 & !mask));
            base = base.square();
            exp >>= 1;
            i += 1;
        }
        acc
    }

    /// Multiplicative inverse via Fermat's little theorem ($a^{p-2} \bmod p$).
    ///
    /// Branches on public input `self.0 == 0`, returning `None` if and only if `self == Fp::ZERO`.
    #[inline]
    pub const fn inv(self) -> Option<Self> {
        if self.0 == 0 {
            None
        } else {
            Some(self.pow_p_minus_2())
        }
    }

    /// Fast addition-chain computation of `self^(p - 2)` where `p - 2 = 0x7eff_ffff`.
    ///
    /// Uses 30 squarings and 9 straight-line multiplications.
    #[inline]
    pub const fn pow_p_minus_2(self) -> Self {
        // p - 2 = 2^31 - 2^24 - 1 = 0b111_1110_1111_1111_1111_1111_1111_1111 (31 bits)
        // Binary structure: 6 ones (bits 30..25), 1 zero (bit 24), 24 ones (bits 23..0).
        let x2 = self.square().mul_const(self); // 2^2 - 1 (2 ones)
        let x3 = x2.square().mul_const(self); // 2^3 - 1 (3 ones)
        let x6 = x3.pow_2k(3).mul_const(x3); // 2^6 - 1 (6 ones)
        let x12 = x6.pow_2k(6).mul_const(x6); // 2^12 - 1 (12 ones)
        let x24 = x12.pow_2k(12).mul_const(x12); // 2^24 - 1 (24 ones)
        // Shift x6 left by 25 bits (inserting the 0 at bit 24) and multiply by x24.
        x6.pow_2k(25).mul_const(x24)
    }

    /// Repeated squaring `self^(2^k)`.
    #[inline(always)]
    const fn pow_2k(mut self, mut k: u32) -> Self {
        while k > 0 {
            self = self.square();
            k -= 1;
        }
        self
    }

    /// Returns a primitive $2^{\text{log\_n}}$-th root of unity in $\mathbb{F}_p^\times$
    /// for $0 \le \text{log\_n} \le 24$.
    pub const fn primitive_root_of_unity(log_n: u32) -> Option<Self> {
        if log_n > 24 {
            return None;
        }
        // g = 3 is a primitive root mod p; g^((p-1)/2^24) = 3^127 has exact order 2^24.
        let exp = 127u64 << (24 - log_n);
        Some(MULTIPLICATIVE_GENERATOR.pow(exp))
    }
}

impl Add for Fp {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        self.add_const(rhs)
    }
}

impl AddAssign for Fp {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = self.add_const(rhs);
    }
}

impl Sub for Fp {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        self.sub_const(rhs)
    }
}

impl SubAssign for Fp {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = self.sub_const(rhs);
    }
}

impl Neg for Fp {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        self.neg_const()
    }
}

impl Mul for Fp {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_const(rhs)
    }
}

impl MulAssign for Fp {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_const(rhs);
    }
}
