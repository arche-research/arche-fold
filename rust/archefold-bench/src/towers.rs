//! Lazy-`u64` single-reduction & Karatsuba extension towers over KoalaBear $\mathbb{F}_p$:
//!
//! 1. **Binary Tower** (`Fp2`, `Fp4Bin`, `Fp8`):
//!    $\mathbb{F}_p[u]/(u^2 - 3)[v]/(v^2 - u)[w]/(w^2 - v)$ (`27` $\mathbb{F}_p$-muls).
//! 2. **Cubic Tower** (`Fp3`, `Fp9`):
//!    $\mathbb{F}_p[u]/(u^3 - u - 4)[v]/(v^3 - u v - 2)$ (`6 x 6 = 36` $\mathbb{F}_p$-muls),
//!    exploiting `3 * (p - 1)^2 < u64::MAX` (`73.83%` `u64` capacity).
//! 3. **Quartic-Cubic Tower** (`Fp4`, `Fp12`):
//!    $\mathbb{F}_p[u]/(u^4 - 3)[v]/(v^3 - v - 4)$ (`6 x 9 = 54` $\mathbb{F}_p$-muls),
//!    exploiting `4 * (p - 1)^2 < u64::MAX` (`98.44%` `u64` capacity).

use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use crate::fp::{Fp, KOALA_PRIME};

// ============================================================================
// 1. Quadratic Extension Fp2 = Fp[u] / (u^2 - 3)
// ============================================================================

/// Degree-2 extension $\mathbb{F}_{p^2} = \mathbb{F}_p[u]/(u^2 - 3)$.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash)]
pub struct Fp2 {
    /// Coefficients `[c0, c1]` representing `c0 + c1 * u`.
    pub c: [Fp; 2],
}

impl Fp2 {
    /// Additive identity.
    pub const ZERO: Self = Self { c: [Fp::ZERO; 2] };
    /// Multiplicative identity.
    pub const ONE: Self = Self {
        c: [Fp::ONE, Fp::ZERO],
    };
    /// Generator `u`.
    pub const U: Self = Self {
        c: [Fp::ZERO, Fp::ONE],
    };

    /// Constructs `c0 + c1 * u`.
    #[inline(always)]
    pub const fn new(c0: Fp, c1: Fp) -> Self {
        Self { c: [c0, c1] }
    }

    /// Multiplies by `u`: `(a0 + a1 u) * u = 3*a1 + a0*u`.
    #[inline(always)]
    pub const fn mul_u(self) -> Self {
        Self {
            c: [self.c[1].mul3(), self.c[0]],
        }
    }

    /// Karatsuba multiplication (`3` $\mathbb{F}_p$ multiplications, unreduced `u64` cross-term).
    #[inline(always)]
    pub const fn mul_const(self, rhs: Self) -> Self {
        let a0 = self.c[0].to_u64();
        let a1 = self.c[1].to_u64();
        let b0 = rhs.c[0].to_u64();
        let b1 = rhs.c[1].to_u64();

        let p0 = Fp::reduce_u64(a0 * b0);
        let p1 = Fp::reduce_u64(a1 * b1);
        // (a0 + a1) * (b0 + b1) <= 4 * (p - 1)^2 < u64::MAX (single reduction!).
        let p01 = Fp::reduce_u64((a0 + a1) * (b0 + b1));

        let c0 = p0.add_const(p1.mul3());
        let c1 = p01.sub_const(p0).sub_const(p1);
        Self { c: [c0, c1] }
    }

    /// Squaring (`2` $\mathbb{F}_p$ multiplications via complex/Karatsuba formula).
    #[inline(always)]
    pub const fn square(self) -> Self {
        let a0 = self.c[0];
        let a1 = self.c[1];
        let s0 = a0.square();
        let s1 = a1.square();
        let c0 = s0.add_const(s1.mul3());
        let c1 = a0.mul_const(a1).double();
        Self { c: [c0, c1] }
    }

    /// Frobenius endomorphism $(a_0 + a_1 u)^p = a_0 - a_1 u$ (since $3^{(p-1)/2} = -1$).
    #[inline(always)]
    pub const fn frobenius(self) -> Self {
        Self {
            c: [self.c[0], self.c[1].neg_const()],
        }
    }

    /// Relative norm $N_{\mathbb{F}_{p^2}/\mathbb{F}_p}(a) = a_0^2 - 3 a_1^2$.
    #[inline(always)]
    pub const fn norm(self) -> Fp {
        self.c[0].square().sub_const(self.c[1].square().mul3())
    }

    /// Exact multiplicative inverse in $\mathbb{F}_{p^2}$.
    #[inline]
    pub const fn inv(self) -> Option<Self> {
        let n = self.norm();
        match n.inv() {
            None => None,
            Some(n_inv) => Some(Self {
                c: [
                    self.c[0].mul_const(n_inv),
                    self.c[1].neg_const().mul_const(n_inv),
                ],
            }),
        }
    }

    /// Exponentiation by a 64-bit exponent.
    pub fn pow(self, mut exp: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc * base;
            }
            base = base.square();
            exp >>= 1;
        }
        acc
    }
}

impl Add for Fp2 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self {
            c: [self.c[0] + rhs.c[0], self.c[1] + rhs.c[1]],
        }
    }
}

impl AddAssign for Fp2 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for Fp2 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self {
            c: [self.c[0] - rhs.c[0], self.c[1] - rhs.c[1]],
        }
    }
}

impl SubAssign for Fp2 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl Neg for Fp2 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self {
            c: [-self.c[0], -self.c[1]],
        }
    }
}

impl Mul for Fp2 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_const(rhs)
    }
}

impl MulAssign for Fp2 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_const(rhs);
    }
}

// ============================================================================
// 2. Binary Tower Fp4Bin = Fp2[v]/(v^2 - u) and Fp8 = Fp4Bin[w]/(w^2 - v)
// ============================================================================

/// Intermediate degree-4 binary tower field $\mathbb{F}_{p^4}^{\text{bin}} = \mathbb{F}_{p^2}[v]/(v^2 - u)$.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash)]
pub struct Fp4Bin {
    /// Coefficients `[c0, c1]` representing `c0 + c1 * v`.
    pub c: [Fp2; 2],
}

impl Fp4Bin {
    /// Additive identity.
    pub const ZERO: Self = Self { c: [Fp2::ZERO; 2] };
    /// Multiplicative identity.
    pub const ONE: Self = Self {
        c: [Fp2::ONE, Fp2::ZERO],
    };
    /// Generator `v`.
    pub const V: Self = Self {
        c: [Fp2::ZERO, Fp2::ONE],
    };

    /// Constructs `c0 + c1 * v`.
    #[inline(always)]
    pub const fn new(c0: Fp2, c1: Fp2) -> Self {
        Self { c: [c0, c1] }
    }

    /// Multiplies by `v`: `(a0 + a1 v) * v = u*a1 + a0*v`.
    #[inline(always)]
    pub const fn mul_v(self) -> Self {
        Self {
            c: [self.c[1].mul_u(), self.c[0]],
        }
    }

    /// Karatsuba multiplication (`3` $\mathbb{F}_{p^2}$ muls = `9` $\mathbb{F}_p$ muls).
    #[inline(always)]
    pub fn mul_karatsuba(self, rhs: Self) -> Self {
        let p0 = self.c[0] * rhs.c[0];
        let p1 = self.c[1] * rhs.c[1];
        let p01 = (self.c[0] + self.c[1]) * (rhs.c[0] + rhs.c[1]);
        Self {
            c: [p0 + p1.mul_u(), p01 - p0 - p1],
        }
    }

    /// Squaring (`2` $\mathbb{F}_{p^2}$ squarings + `1` $\mathbb{F}_{p^2}$ mul).
    #[inline(always)]
    pub fn square(self) -> Self {
        let s0 = self.c[0].square();
        let s1 = self.c[1].square();
        let c0 = s0 + s1.mul_u();
        let c1 = self.c[0] * self.c[1];
        Self { c: [c0, c1 + c1] }
    }

    /// Relative norm $N_{\mathbb{F}_{p^4}/\mathbb{F}_{p^2}}(a) = a_0^2 - u a_1^2$.
    #[inline(always)]
    pub fn norm(self) -> Fp2 {
        self.c[0].square() - self.c[1].square().mul_u()
    }

    /// Exact multiplicative inverse.
    #[inline]
    pub fn inv(self) -> Option<Self> {
        let n_inv = self.norm().inv()?;
        Some(Self {
            c: [self.c[0] * n_inv, -(self.c[1] * n_inv)],
        })
    }

    /// Exponentiation by a 64-bit exponent.
    pub fn pow(self, mut exp: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc * base;
            }
            base = base.square();
            exp >>= 1;
        }
        acc
    }

    /// Frobenius endomorphism $a \mapsto a^p$.
    #[inline]
    pub fn frobenius(self) -> Self {
        self.pow(KOALA_PRIME as u64)
    }
}

impl Add for Fp4Bin {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self {
            c: [self.c[0] + rhs.c[0], self.c[1] + rhs.c[1]],
        }
    }
}

impl AddAssign for Fp4Bin {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for Fp4Bin {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self {
            c: [self.c[0] - rhs.c[0], self.c[1] - rhs.c[1]],
        }
    }
}

impl SubAssign for Fp4Bin {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl Neg for Fp4Bin {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self {
            c: [-self.c[0], -self.c[1]],
        }
    }
}

impl Mul for Fp4Bin {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_karatsuba(rhs)
    }
}

impl MulAssign for Fp4Bin {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_karatsuba(rhs);
    }
}

/// Degree-8 binary tower baseline $\mathbb{F}_{p^8} = \mathbb{F}_{p^2}[v]/(v^2 - u)[w]/(w^2 - v)$.
///
/// Karatsuba multiplication uses `3 x 3 x 3 = 27` $\mathbb{F}_p$ multiplications.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash)]
pub struct Fp8 {
    /// Coefficients `[c0, c1]` representing `c0 + c1 * w`.
    pub c: [Fp4Bin; 2],
}

impl Fp8 {
    /// Additive identity.
    pub const ZERO: Self = Self {
        c: [Fp4Bin::ZERO; 2],
    };
    /// Multiplicative identity.
    pub const ONE: Self = Self {
        c: [Fp4Bin::ONE, Fp4Bin::ZERO],
    };
    /// Generator `w`.
    pub const W: Self = Self {
        c: [Fp4Bin::ZERO, Fp4Bin::ONE],
    };

    /// Constructs `c0 + c1 * w`.
    #[inline(always)]
    pub const fn new(c0: Fp4Bin, c1: Fp4Bin) -> Self {
        Self { c: [c0, c1] }
    }

    /// Constructs an `Fp8` element from 8 base-field coefficients.
    #[inline(always)]
    pub const fn from_base_coeffs(x: [Fp; 8]) -> Self {
        Self {
            c: [
                Fp4Bin::new(Fp2::new(x[0], x[1]), Fp2::new(x[2], x[3])),
                Fp4Bin::new(Fp2::new(x[4], x[5]), Fp2::new(x[6], x[7])),
            ],
        }
    }

    /// Karatsuba multiplication (`3` $\mathbb{F}_{p^4}^{\text{bin}}$ muls = `27` $\mathbb{F}_p$ muls).
    #[inline(always)]
    pub fn mul_karatsuba(self, rhs: Self) -> Self {
        let p0 = self.c[0] * rhs.c[0];
        let p1 = self.c[1] * rhs.c[1];
        let p01 = (self.c[0] + self.c[1]) * (rhs.c[0] + rhs.c[1]);
        Self {
            c: [p0 + p1.mul_v(), p01 - p0 - p1],
        }
    }

    /// Squaring.
    #[inline(always)]
    pub fn square(self) -> Self {
        let s0 = self.c[0].square();
        let s1 = self.c[1].square();
        let c0 = s0 + s1.mul_v();
        let c1 = self.c[0] * self.c[1];
        Self { c: [c0, c1 + c1] }
    }

    /// Relative norm $N_{\mathbb{F}_{p^8}/\mathbb{F}_{p^4}}(a) = a_0^2 - v a_1^2$.
    #[inline(always)]
    pub fn norm(self) -> Fp4Bin {
        self.c[0].square() - self.c[1].square().mul_v()
    }

    /// Exact multiplicative inverse.
    #[inline]
    pub fn inv(self) -> Option<Self> {
        let n_inv = self.norm().inv()?;
        Some(Self {
            c: [self.c[0] * n_inv, -(self.c[1] * n_inv)],
        })
    }

    /// Exponentiation by a 64-bit exponent.
    pub fn pow(self, mut exp: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc * base;
            }
            base = base.square();
            exp >>= 1;
        }
        acc
    }

    /// Frobenius endomorphism $a \mapsto a^p$.
    #[inline]
    pub fn frobenius(self) -> Self {
        self.pow(KOALA_PRIME as u64)
    }
}

impl Add for Fp8 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self {
            c: [self.c[0] + rhs.c[0], self.c[1] + rhs.c[1]],
        }
    }
}

impl AddAssign for Fp8 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for Fp8 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self {
            c: [self.c[0] - rhs.c[0], self.c[1] - rhs.c[1]],
        }
    }
}

impl SubAssign for Fp8 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl Neg for Fp8 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self {
            c: [-self.c[0], -self.c[1]],
        }
    }
}

impl Mul for Fp8 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_karatsuba(rhs)
    }
}

impl MulAssign for Fp8 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_karatsuba(rhs);
    }
}

// ============================================================================
// 3. Cubic Tower Fp3 = Fp[u]/(u^3 - u - 4) and Fp9 = Fp3[v]/(v^3 - u*v - 2)
// ============================================================================

/// Degree-3 cubic extension $\mathbb{F}_{p^3} = \mathbb{F}_p[u]/(u^3 - u - 4)$.
///
/// Exploits `3 * (p - 1)^2 < u64::MAX` (`73.83%` `u64` capacity) for lazy-`u64`
/// single-reduction dot products and unreduced Karatsuba cross-terms (`6` $\mathbb{F}_p$ muls).
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash)]
pub struct Fp3 {
    /// Coefficients `[c0, c1, c2]` representing `c0 + c1*u + c2*u^2`.
    pub c: [Fp; 3],
}

impl Fp3 {
    /// Additive identity.
    pub const ZERO: Self = Self { c: [Fp::ZERO; 3] };
    /// Multiplicative identity.
    pub const ONE: Self = Self {
        c: [Fp::ONE, Fp::ZERO, Fp::ZERO],
    };
    /// Generator `u`.
    pub const U: Self = Self {
        c: [Fp::ZERO, Fp::ONE, Fp::ZERO],
    };

    /// Constructs `c0 + c1*u + c2*u^2`.
    #[inline(always)]
    pub const fn new(c0: Fp, c1: Fp, c2: Fp) -> Self {
        Self { c: [c0, c1, c2] }
    }

    /// Multiplies by a base-field scalar.
    #[inline(always)]
    pub const fn mul_fp(self, s: Fp) -> Self {
        Self {
            c: [
                self.c[0].mul_const(s),
                self.c[1].mul_const(s),
                self.c[2].mul_const(s),
            ],
        }
    }

    /// Doubles each coefficient.
    #[inline(always)]
    pub const fn double(self) -> Self {
        Self {
            c: [self.c[0].double(), self.c[1].double(), self.c[2].double()],
        }
    }

    /// Multiplies by `u` modulo `u^3 - u - 4`: `(c0 + c1 u + c2 u^2) * u = 4 c2 + (c0 + c2) u + c1 u^2`.
    #[inline(always)]
    pub const fn mul_u(self) -> Self {
        Self {
            c: [
                self.c[2].mul4(),
                self.c[0].add_const(self.c[2]),
                self.c[1],
            ],
        }
    }

    /// Karatsuba multiplication (`6` $\mathbb{F}_p$ multiplications) with unreduced `u64` cross-terms.
    #[inline(always)]
    pub const fn mul_karatsuba(self, rhs: Self) -> Self {
        let a0 = self.c[0].to_u64();
        let a1 = self.c[1].to_u64();
        let a2 = self.c[2].to_u64();
        let b0 = rhs.c[0].to_u64();
        let b1 = rhs.c[1].to_u64();
        let b2 = rhs.c[2].to_u64();

        let p0 = Fp::reduce_u64(a0 * b0);
        let p1 = Fp::reduce_u64(a1 * b1);
        let p2 = Fp::reduce_u64(a2 * b2);
        // Each (a_i + a_j) * (b_i + b_j) <= 4 * (p - 1)^2 < u64::MAX.
        let p01 = Fp::reduce_u64((a0 + a1) * (b0 + b1));
        let p02 = Fp::reduce_u64((a0 + a2) * (b0 + b2));
        let p12 = Fp::reduce_u64((a1 + a2) * (b1 + b2));

        let c1 = p01.sub_const(p0).sub_const(p1);
        let c2 = p02.sub_const(p0).sub_const(p2).add_const(p1);
        let c3 = p12.sub_const(p1).sub_const(p2);
        let c4 = p2;

        // Reduce via u^3 = u + 4, u^4 = u^2 + 4u.
        let r0 = p0.add_const(c3.mul4());
        let r1 = c1.add_const(c3).add_const(c4.mul4());
        let r2 = c2.add_const(c4);
        Self { c: [r0, r1, r2] }
    }

    /// Lazy-`u64` schoolbook multiplication exploiting `3 * (p - 1)^2 < u64::MAX`
    /// (`5` modular reductions total).
    #[inline(always)]
    pub const fn mul_lazy_u64(self, rhs: Self) -> Self {
        let a0 = self.c[0].to_u64();
        let a1 = self.c[1].to_u64();
        let a2 = self.c[2].to_u64();
        let b0 = rhs.c[0].to_u64();
        let b1 = rhs.c[1].to_u64();
        let b2 = rhs.c[2].to_u64();

        let c0 = Fp::reduce_u64(a0 * b0);
        let c1 = Fp::reduce_u64(a0 * b1 + a1 * b0);
        // 3-term sum <= 3 * (p - 1)^2 < u64::MAX (73.83% capacity).
        let c2 = Fp::reduce_u64(a0 * b2 + a1 * b1 + a2 * b0);
        let c3 = Fp::reduce_u64(a1 * b2 + a2 * b1);
        let c4 = Fp::reduce_u64(a2 * b2);

        let r0 = c0.add_const(c3.mul4());
        let r1 = c1.add_const(c3).add_const(c4.mul4());
        let r2 = c2.add_const(c4);
        Self { c: [r0, r1, r2] }
    }

    /// Squaring (`5` $\mathbb{F}_p$ multiplications via Chung-Hasan / symmetric formula).
    #[inline(always)]
    pub const fn square(self) -> Self {
        let a0 = self.c[0];
        let a1 = self.c[1];
        let a2 = self.c[2];

        let s0 = a0.square();
        let s1 = a1.square();
        let s2 = a2.square();
        let d01 = a0.mul_const(a1).double();
        let d02 = a0.mul_const(a2).double();
        let d12 = a1.mul_const(a2).double();

        let c2 = d02.add_const(s1);
        let r0 = s0.add_const(d12.mul4());
        let r1 = d01.add_const(d12).add_const(s2.mul4());
        let r2 = c2.add_const(s2);
        Self { c: [r0, r1, r2] }
    }

    /// Exact multiplicative inverse via $3 \times 3$ companion-matrix Cramer adjugate
    /// for $u^3 - u - 4 = 0$ ($\alpha = 1, \beta = 4$).
    #[inline]
    pub const fn inv(self) -> Option<Self> {
        let a0 = self.c[0];
        let a1 = self.c[1];
        let a2 = self.c[2];

        // Companion matrix M_a columns for a * {1, u, u^2}:
        // [ a0,      4*a2,    4*a1      ]
        // [ a1,      a0+a2,   a1+4*a2   ]
        // [ a2,      a1,      a0+a2     ]
        let m01 = a2.mul4();
        let m02 = a1.mul4();
        let m11 = a0.add_const(a2);
        let m12 = a1.add_const(m01);
        let m22 = m11;

        // Cofactors of row 0 give the first column of adj(M_a) (which equals det(M_a) * a^{-1}).
        let k0 = m11.mul_const(m22).sub_const(m12.mul_const(a1));
        let k1 = m12.mul_const(a2).sub_const(a1.mul_const(m22));
        let k2 = a1.square().sub_const(m11.mul_const(a2));

        let det = a0
            .mul_const(k0)
            .add_const(m01.mul_const(k1))
            .add_const(m02.mul_const(k2));

        match det.inv() {
            None => None,
            Some(det_inv) => Some(Self {
                c: [
                    k0.mul_const(det_inv),
                    k1.mul_const(det_inv),
                    k2.mul_const(det_inv),
                ],
            }),
        }
    }

    /// Relative norm $N_{\mathbb{F}_{p^3}/\mathbb{F}_p}(a) = \det(M_a)$.
    #[inline]
    pub const fn norm(self) -> Fp {
        let a0 = self.c[0];
        let a1 = self.c[1];
        let a2 = self.c[2];
        let m01 = a2.mul4();
        let m02 = a1.mul4();
        let m11 = a0.add_const(a2);
        let m12 = a1.add_const(m01);
        let k0 = m11.square().sub_const(m12.mul_const(a1));
        let k1 = m12.mul_const(a2).sub_const(a1.mul_const(m11));
        let k2 = a1.square().sub_const(m11.mul_const(a2));
        a0.mul_const(k0)
            .add_const(m01.mul_const(k1))
            .add_const(m02.mul_const(k2))
    }

    /// Exponentiation by a 64-bit exponent.
    pub fn pow(self, mut exp: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc * base;
            }
            base = base.square();
            exp >>= 1;
        }
        acc
    }

    /// Frobenius endomorphism $a \mapsto a^p$.
    #[inline]
    pub fn frobenius(self) -> Self {
        self.pow(KOALA_PRIME as u64)
    }
}

impl Add for Fp3 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self {
            c: [
                self.c[0] + rhs.c[0],
                self.c[1] + rhs.c[1],
                self.c[2] + rhs.c[2],
            ],
        }
    }
}

impl AddAssign for Fp3 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for Fp3 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self {
            c: [
                self.c[0] - rhs.c[0],
                self.c[1] - rhs.c[1],
                self.c[2] - rhs.c[2],
            ],
        }
    }
}

impl SubAssign for Fp3 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl Neg for Fp3 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self {
            c: [-self.c[0], -self.c[1], -self.c[2]],
        }
    }
}

impl Mul for Fp3 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_karatsuba(rhs)
    }
}

impl MulAssign for Fp3 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_karatsuba(rhs);
    }
}

/// Degree-9 3-3 cubic tower $\mathbb{F}_{p^9} = \mathbb{F}_{p^3}[v]/(v^3 - u v - 2)$.
///
/// Karatsuba multiplication uses `6 x 6 = 36` $\mathbb{F}_p$ multiplications (`-33.3%` vs. `Fp12`).
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash)]
pub struct Fp9 {
    /// Coefficients `[c0, c1, c2]` representing `c0 + c1*v + c2*v^2`.
    pub c: [Fp3; 3],
}

impl Fp9 {
    /// Additive identity.
    pub const ZERO: Self = Self { c: [Fp3::ZERO; 3] };
    /// Multiplicative identity.
    pub const ONE: Self = Self {
        c: [Fp3::ONE, Fp3::ZERO, Fp3::ZERO],
    };
    /// Generator `v`.
    pub const V: Self = Self {
        c: [Fp3::ZERO, Fp3::ONE, Fp3::ZERO],
    };

    /// Constructs `c0 + c1*v + c2*v^2`.
    #[inline(always)]
    pub const fn new(c0: Fp3, c1: Fp3, c2: Fp3) -> Self {
        Self { c: [c0, c1, c2] }
    }

    /// Lifts a base-field element into $\mathbb{F}_{p^9}$.
    #[inline(always)]
    pub const fn from_fp(x: Fp) -> Self {
        Self {
            c: [Fp3::new(x, Fp::ZERO, Fp::ZERO), Fp3::ZERO, Fp3::ZERO],
        }
    }

    /// Constructs an `Fp9` element from 9 base-field coefficients.
    #[inline(always)]
    pub const fn from_base_coeffs(x: [Fp; 9]) -> Self {
        Self {
            c: [
                Fp3::new(x[0], x[1], x[2]),
                Fp3::new(x[3], x[4], x[5]),
                Fp3::new(x[6], x[7], x[8]),
            ],
        }
    }

    /// Multiplies by a base-field scalar (`9` $\mathbb{F}_p$ muls).
    #[inline(always)]
    pub const fn mul_fp(self, s: Fp) -> Self {
        Self {
            c: [self.c[0].mul_fp(s), self.c[1].mul_fp(s), self.c[2].mul_fp(s)],
        }
    }

    /// Karatsuba multiplication (`6` $\mathbb{F}_{p^3}$ muls = `36` $\mathbb{F}_p$ muls).
    #[inline(always)]
    pub fn mul_karatsuba(self, rhs: Self) -> Self {
        let p0 = self.c[0] * rhs.c[0];
        let p1 = self.c[1] * rhs.c[1];
        let p2 = self.c[2] * rhs.c[2];

        let p01 = (self.c[0] + self.c[1]) * (rhs.c[0] + rhs.c[1]);
        let p02 = (self.c[0] + self.c[2]) * (rhs.c[0] + rhs.c[2]);
        let p12 = (self.c[1] + self.c[2]) * (rhs.c[1] + rhs.c[2]);

        let c1 = p01 - p0 - p1;
        let c2 = p02 - p0 - p2 + p1;
        let c3 = p12 - p1 - p2;
        let c4 = p2;

        // Reduce via v^3 = u*v + 2, v^4 = u*v^2 + 2*v.
        let r0 = p0 + c3.double();
        let r1 = c1 + c3.mul_u() + c4.double();
        let r2 = c2 + c4.mul_u();
        Self { c: [r0, r1, r2] }
    }

    /// Squaring over $\mathbb{F}_{p^3}$.
    #[inline(always)]
    pub fn square(self) -> Self {
        let s0 = self.c[0].square();
        let s1 = self.c[1].square();
        let s2 = self.c[2].square();
        let d01 = (self.c[0] * self.c[1]).double();
        let d02 = (self.c[0] * self.c[2]).double();
        let d12 = (self.c[1] * self.c[2]).double();

        let c2 = d02 + s1;
        let r0 = s0 + d12.double();
        let r1 = d01 + d12.mul_u() + s2.double();
        let r2 = c2 + s2.mul_u();
        Self { c: [r0, r1, r2] }
    }

    /// Relative norm $N_{\mathbb{F}_{p^9}/\mathbb{F}_{p^3}}(a) = \det(M_a)$.
    #[inline]
    pub fn norm(self) -> Fp3 {
        let a0 = self.c[0];
        let a1 = self.c[1];
        let a2 = self.c[2];
        // Companion matrix for v^3 - u*v - 2 = 0 (alpha = u, beta = 2):
        // [ a0,       2*a2,        2*a1        ]
        // [ a1,       a0 + u*a2,   u*a1 + 2*a2 ]
        // [ a2,       a1,          a0 + u*a2   ]
        let m01 = a2.double();
        let m02 = a1.double();
        let m11 = a0 + a2.mul_u();
        let m12 = a1.mul_u() + m01;
        let k0 = m11.square() - m12 * a1;
        let k1 = m12 * a2 - a1 * m11;
        let k2 = a1.square() - m11 * a2;
        a0 * k0 + m01 * k1 + m02 * k2
    }

    /// Exact multiplicative inverse via $3 \times 3$ companion-matrix Cramer adjugate over $\mathbb{F}_{p^3}$.
    #[inline]
    pub fn inv(self) -> Option<Self> {
        let a0 = self.c[0];
        let a1 = self.c[1];
        let a2 = self.c[2];

        let m01 = a2.double();
        let m02 = a1.double();
        let m11 = a0 + a2.mul_u();
        let m12 = a1.mul_u() + m01;

        let k0 = m11.square() - m12 * a1;
        let k1 = m12 * a2 - a1 * m11;
        let k2 = a1.square() - m11 * a2;

        let det = a0 * k0 + m01 * k1 + m02 * k2;
        let det_inv = det.inv()?;
        Some(Self {
            c: [k0 * det_inv, k1 * det_inv, k2 * det_inv],
        })
    }

    /// Exponentiation by a 64-bit exponent.
    pub fn pow(self, mut exp: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc * base;
            }
            base = base.square();
            exp >>= 1;
        }
        acc
    }

    /// Frobenius endomorphism $a \mapsto a^p$.
    #[inline]
    pub fn frobenius(self) -> Self {
        self.pow(KOALA_PRIME as u64)
    }
}

impl Add for Fp9 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self {
            c: [
                self.c[0] + rhs.c[0],
                self.c[1] + rhs.c[1],
                self.c[2] + rhs.c[2],
            ],
        }
    }
}

impl AddAssign for Fp9 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for Fp9 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self {
            c: [
                self.c[0] - rhs.c[0],
                self.c[1] - rhs.c[1],
                self.c[2] - rhs.c[2],
            ],
        }
    }
}

impl SubAssign for Fp9 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl Neg for Fp9 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self {
            c: [-self.c[0], -self.c[1], -self.c[2]],
        }
    }
}

impl Mul for Fp9 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_karatsuba(rhs)
    }
}

impl MulAssign for Fp9 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_karatsuba(rhs);
    }
}

// ============================================================================
// 4. Quartic-Cubic Tower Fp4 = Fp[u]/(u^4 - 3) and Fp12 = Fp4[v]/(v^3 - v - 4)
// ============================================================================

/// Degree-4 quartic extension $\mathbb{F}_{p^4} = \mathbb{F}_p[u]/(u^4 - 3)$.
///
/// Exploits `4 * (p - 1)^2 < u64::MAX` (`98.44%` `u64` capacity) for lazy-`u64`
/// single-reduction 4-term dot products (`mul_lazy_u64`) and 9-mul Karatsuba (`mul_karatsuba`).
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash)]
pub struct Fp4 {
    /// Coefficients `[c0, c1, c2, c3]` representing `c0 + c1*u + c2*u^2 + c3*u^3`.
    pub c: [Fp; 4],
}

impl Fp4 {
    /// Additive identity.
    pub const ZERO: Self = Self { c: [Fp::ZERO; 4] };
    /// Multiplicative identity.
    pub const ONE: Self = Self {
        c: [Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO],
    };
    /// Generator `u`.
    pub const U: Self = Self {
        c: [Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO],
    };

    /// Constructs `c0 + c1*u + c2*u^2 + c3*u^3`.
    #[inline(always)]
    pub const fn new(c0: Fp, c1: Fp, c2: Fp, c3: Fp) -> Self {
        Self {
            c: [c0, c1, c2, c3],
        }
    }

    /// Multiplies by a base-field scalar.
    #[inline(always)]
    pub const fn mul_fp(self, s: Fp) -> Self {
        Self {
            c: [
                self.c[0].mul_const(s),
                self.c[1].mul_const(s),
                self.c[2].mul_const(s),
                self.c[3].mul_const(s),
            ],
        }
    }

    /// Doubles each coefficient.
    #[inline(always)]
    pub const fn double(self) -> Self {
        Self {
            c: [
                self.c[0].double(),
                self.c[1].double(),
                self.c[2].double(),
                self.c[3].double(),
            ],
        }
    }

    /// Multiplies by `4`.
    #[inline(always)]
    pub const fn mul4(self) -> Self {
        self.double().double()
    }

    /// Karatsuba multiplication (`9` $\mathbb{F}_p$ multiplications) via degree-2 split
    /// $(a_0 + a_1 u) + u^2 (a_2 + a_3 u)$ with $u^4 = 3$.
    #[inline(always)]
    pub const fn mul_karatsuba(self, rhs: Self) -> Self {
        let a0 = self.c[0].to_u64();
        let a1 = self.c[1].to_u64();
        let a2 = self.c[2].to_u64();
        let a3 = self.c[3].to_u64();
        let b0 = rhs.c[0].to_u64();
        let b1 = rhs.c[1].to_u64();
        let b2 = rhs.c[2].to_u64();
        let b3 = rhs.c[3].to_u64();

        // Low product L = (a0 + a1 u)(b0 + b1 u) = l0 + l1 u + l2 u^2 (3 muls)
        let l0 = Fp::reduce_u64(a0 * b0);
        let l2 = Fp::reduce_u64(a1 * b1);
        let l1 = Fp::reduce_u64((a0 + a1) * (b0 + b1))
            .sub_const(l0)
            .sub_const(l2);

        // High product H = (a2 + a3 u)(b2 + b3 u) = h0 + h1 u + h2 u^2 (3 muls)
        let h0 = Fp::reduce_u64(a2 * b2);
        let h2 = Fp::reduce_u64(a3 * b3);
        let h1 = Fp::reduce_u64((a2 + a3) * (b2 + b3))
            .sub_const(h0)
            .sub_const(h2);

        // Sum product S = ((a0+a2) + (a1+a3) u)((b0+b2) + (b1+b3) u) (3 muls)
        let s0 = Fp::reduce_u64((a0 + a2) * (b0 + b2));
        let s2 = Fp::reduce_u64((a1 + a3) * (b1 + b3));
        // Reduce sums before final cross-term so (a0+a1+a2+a3) stays < 2p.
        let sa = self.c[0].add_const(self.c[2]).to_u64() + self.c[1].add_const(self.c[3]).to_u64();
        let sb = rhs.c[0].add_const(rhs.c[2]).to_u64() + rhs.c[1].add_const(rhs.c[3]).to_u64();
        let s1 = Fp::reduce_u64(sa * sb).sub_const(s0).sub_const(s2);

        // Mid = S - L - H
        let m0 = s0.sub_const(l0).sub_const(h0);
        let m1 = s1.sub_const(l1).sub_const(h1);
        let m2 = s2.sub_const(l2).sub_const(h2);

        // Combine L + u^2 Mid + u^4 H with u^4 = 3:
        // deg 0: l0 + 3*(m2 + h0)
        // deg 1: l1 + 3*h1
        // deg 2: l2 + m0 + 3*h2
        // deg 3: m1
        let r0 = l0.add_const(m2.add_const(h0).mul3());
        let r1 = l1.add_const(h1.mul3());
        let r2 = l2.add_const(m0).add_const(h2.mul3());
        let r3 = m1;
        Self {
            c: [r0, r1, r2, r3],
        }
    }

    /// Lazy-`u64` single-reduction schoolbook multiplication exploiting `4 * (p - 1)^2 < u64::MAX`
    /// (`98.44%` `u64` capacity on the 4-term `c3` accumulator).
    #[inline(always)]
    pub const fn mul_lazy_u64(self, rhs: Self) -> Self {
        let a0 = self.c[0].to_u64();
        let a1 = self.c[1].to_u64();
        let a2 = self.c[2].to_u64();
        let a3 = self.c[3].to_u64();
        let b0 = rhs.c[0].to_u64();
        let b1 = rhs.c[1].to_u64();
        let b2 = rhs.c[2].to_u64();
        let b3 = rhs.c[3].to_u64();

        let hi0 = Fp::reduce_u64(a1 * b3 + a2 * b2 + a3 * b1); // 3 terms < 2^64
        let hi1 = Fp::reduce_u64(a2 * b3 + a3 * b2); // 2 terms < 2^64
        let hi2 = Fp::reduce_u64(a3 * b3); // 1 term

        let r0 = Fp::reduce_u64(a0 * b0).add_const(hi0.mul3());
        let r1 = Fp::reduce_u64(a0 * b1 + a1 * b0).add_const(hi1.mul3());
        let r2 = Fp::reduce_u64(a0 * b2 + a1 * b1 + a2 * b0).add_const(hi2.mul3());
        // 4-term sum <= 4 * (p - 1)^2 < u64::MAX (98.44% capacity — single reduction!).
        let r3 = Fp::reduce_u64(a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0);
        Self {
            c: [r0, r1, r2, r3],
        }
    }

    /// Squaring in $\mathbb{F}_{p^4}$.
    #[inline(always)]
    pub const fn square(self) -> Self {
        let a0 = self.c[0];
        let a1 = self.c[1];
        let a2 = self.c[2];
        let a3 = self.c[3];

        let r0 = a0
            .square()
            .add_const(a2.square().add_const(a1.mul_const(a3).double()).mul3());
        let r1 = a0
            .mul_const(a1)
            .double()
            .add_const(a2.mul_const(a3).double().mul3());
        let r2 = a0
            .mul_const(a2)
            .double()
            .add_const(a1.square())
            .add_const(a3.square().mul3());
        let r3 = a0.mul_const(a3).add_const(a1.mul_const(a2)).double();
        Self {
            c: [r0, r1, r2, r3],
        }
    }

    /// Relative norm $N_{\mathbb{F}_{p^4}/\mathbb{F}_p}(a)$.
    #[inline]
    pub const fn norm(self) -> Fp {
        let a0 = self.c[0];
        let a1 = self.c[1];
        let a2 = self.c[2];
        let a3 = self.c[3];
        // a(u) * a(-u) = d0 + d2 * u^2 in F_p[u^2]/(u^4 - 3)
        let d0 = a0
            .square()
            .add_const(a2.square().sub_const(a1.mul_const(a3).double()).mul3());
        let d2 = a0
            .mul_const(a2)
            .double()
            .sub_const(a1.square())
            .sub_const(a3.square().mul3());
        d0.square().sub_const(d2.square().mul3())
    }

    /// Exact multiplicative inverse via $a(u) \cdot a(-u) \in \mathbb{F}_p[u^2]$ reduction.
    #[inline]
    pub const fn inv(self) -> Option<Self> {
        let a0 = self.c[0];
        let a1 = self.c[1];
        let a2 = self.c[2];
        let a3 = self.c[3];

        let d0 = a0
            .square()
            .add_const(a2.square().sub_const(a1.mul_const(a3).double()).mul3());
        let d2 = a0
            .mul_const(a2)
            .double()
            .sub_const(a1.square())
            .sub_const(a3.square().mul3());

        let n = d0.square().sub_const(d2.square().mul3());
        match n.inv() {
            None => None,
            Some(n_inv) => {
                // (d0 + d2 u^2)^{-1} = e0 + e2 u^2
                let e0 = d0.mul_const(n_inv);
                let e2 = d2.neg_const().mul_const(n_inv);
                // a^{-1} = a(-u) * (e0 + e2 u^2)
                let b0 = a0;
                let b1 = a1.neg_const();
                let b2 = a2;
                let b3 = a3.neg_const();
                Some(Self {
                    c: [
                        b0.mul_const(e0).add_const(b2.mul_const(e2).mul3()),
                        b1.mul_const(e0).add_const(b3.mul_const(e2).mul3()),
                        b2.mul_const(e0).add_const(b0.mul_const(e2)),
                        b3.mul_const(e0).add_const(b1.mul_const(e2)),
                    ],
                })
            }
        }
    }

    /// Exponentiation by a 64-bit exponent.
    pub fn pow(self, mut exp: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc * base;
            }
            base = base.square();
            exp >>= 1;
        }
        acc
    }

    /// Frobenius endomorphism $a \mapsto a^p$.
    #[inline]
    pub fn frobenius(self) -> Self {
        self.pow(KOALA_PRIME as u64)
    }
}

impl Add for Fp4 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self {
            c: [
                self.c[0] + rhs.c[0],
                self.c[1] + rhs.c[1],
                self.c[2] + rhs.c[2],
                self.c[3] + rhs.c[3],
            ],
        }
    }
}

impl AddAssign for Fp4 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for Fp4 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self {
            c: [
                self.c[0] - rhs.c[0],
                self.c[1] - rhs.c[1],
                self.c[2] - rhs.c[2],
                self.c[3] - rhs.c[3],
            ],
        }
    }
}

impl SubAssign for Fp4 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl Neg for Fp4 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self {
            c: [-self.c[0], -self.c[1], -self.c[2], -self.c[3]],
        }
    }
}

impl Mul for Fp4 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_karatsuba(rhs)
    }
}

impl MulAssign for Fp4 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_karatsuba(rhs);
    }
}

/// Degree-12 quartic-cubic flagship tower $\mathbb{F}_{p^{12}} = \mathbb{F}_{p^4}[v]/(v^3 - v - 4)$.
///
/// Karatsuba multiplication uses `6 x 9 = 54` $\mathbb{F}_p$ multiplications.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash)]
pub struct Fp12 {
    /// Coefficients `[c0, c1, c2]` representing `c0 + c1*v + c2*v^2`.
    pub c: [Fp4; 3],
}

impl Fp12 {
    /// Additive identity.
    pub const ZERO: Self = Self { c: [Fp4::ZERO; 3] };
    /// Multiplicative identity.
    pub const ONE: Self = Self {
        c: [Fp4::ONE, Fp4::ZERO, Fp4::ZERO],
    };
    /// Generator `v`.
    pub const V: Self = Self {
        c: [Fp4::ZERO, Fp4::ONE, Fp4::ZERO],
    };

    /// Constructs `c0 + c1*v + c2*v^2`.
    #[inline(always)]
    pub const fn new(c0: Fp4, c1: Fp4, c2: Fp4) -> Self {
        Self { c: [c0, c1, c2] }
    }

    /// Lifts a base-field element into $\mathbb{F}_{p^{12}}$.
    #[inline(always)]
    pub const fn from_fp(x: Fp) -> Self {
        Self {
            c: [
                Fp4::new(x, Fp::ZERO, Fp::ZERO, Fp::ZERO),
                Fp4::ZERO,
                Fp4::ZERO,
            ],
        }
    }

    /// Constructs an `Fp12` element from 12 base-field coefficients.
    #[inline(always)]
    pub const fn from_base_coeffs(x: [Fp; 12]) -> Self {
        Self {
            c: [
                Fp4::new(x[0], x[1], x[2], x[3]),
                Fp4::new(x[4], x[5], x[6], x[7]),
                Fp4::new(x[8], x[9], x[10], x[11]),
            ],
        }
    }

    /// Multiplies by a base-field scalar (`12` $\mathbb{F}_p$ muls).
    #[inline(always)]
    pub const fn mul_fp(self, s: Fp) -> Self {
        Self {
            c: [self.c[0].mul_fp(s), self.c[1].mul_fp(s), self.c[2].mul_fp(s)],
        }
    }

    /// Karatsuba multiplication (`6` $\mathbb{F}_{p^4}$ muls = `54` $\mathbb{F}_p$ muls).
    #[inline(always)]
    pub fn mul_karatsuba(self, rhs: Self) -> Self {
        let p0 = self.c[0] * rhs.c[0];
        let p1 = self.c[1] * rhs.c[1];
        let p2 = self.c[2] * rhs.c[2];

        let p01 = (self.c[0] + self.c[1]) * (rhs.c[0] + rhs.c[1]);
        let p02 = (self.c[0] + self.c[2]) * (rhs.c[0] + rhs.c[2]);
        let p12 = (self.c[1] + self.c[2]) * (rhs.c[1] + rhs.c[2]);

        let c1 = p01 - p0 - p1;
        let c2 = p02 - p0 - p2 + p1;
        let c3 = p12 - p1 - p2;
        let c4 = p2;

        // Reduce via v^3 = v + 4, v^4 = v^2 + 4*v.
        let r0 = p0 + c3.mul4();
        let r1 = c1 + c3 + c4.mul4();
        let r2 = c2 + c4;
        Self { c: [r0, r1, r2] }
    }

    /// Squaring over $\mathbb{F}_{p^4}$.
    #[inline(always)]
    pub fn square(self) -> Self {
        let s0 = self.c[0].square();
        let s1 = self.c[1].square();
        let s2 = self.c[2].square();
        let d01 = (self.c[0] * self.c[1]).double();
        let d02 = (self.c[0] * self.c[2]).double();
        let d12 = (self.c[1] * self.c[2]).double();

        let c2 = d02 + s1;
        let r0 = s0 + d12.mul4();
        let r1 = d01 + d12 + s2.mul4();
        let r2 = c2 + s2;
        Self { c: [r0, r1, r2] }
    }

    /// Relative norm $N_{\mathbb{F}_{p^{12}}/\mathbb{F}_{p^4}}(a) = \det(M_a)$.
    #[inline]
    pub fn norm(self) -> Fp4 {
        let a0 = self.c[0];
        let a1 = self.c[1];
        let a2 = self.c[2];
        // Companion matrix for v^3 - v - 4 = 0 (alpha = 1, beta = 4):
        let m01 = a2.mul4();
        let m02 = a1.mul4();
        let m11 = a0 + a2;
        let m12 = a1 + m01;
        let k0 = m11.square() - m12 * a1;
        let k1 = m12 * a2 - a1 * m11;
        let k2 = a1.square() - m11 * a2;
        a0 * k0 + m01 * k1 + m02 * k2
    }

    /// Exact multiplicative inverse via $3 \times 3$ companion-matrix Cramer adjugate over $\mathbb{F}_{p^4}$.
    #[inline]
    pub fn inv(self) -> Option<Self> {
        let a0 = self.c[0];
        let a1 = self.c[1];
        let a2 = self.c[2];

        let m01 = a2.mul4();
        let m02 = a1.mul4();
        let m11 = a0 + a2;
        let m12 = a1 + m01;

        let k0 = m11.square() - m12 * a1;
        let k1 = m12 * a2 - a1 * m11;
        let k2 = a1.square() - m11 * a2;

        let det = a0 * k0 + m01 * k1 + m02 * k2;
        let det_inv = det.inv()?;
        Some(Self {
            c: [k0 * det_inv, k1 * det_inv, k2 * det_inv],
        })
    }

    /// Exponentiation by a 64-bit exponent.
    pub fn pow(self, mut exp: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc * base;
            }
            base = base.square();
            exp >>= 1;
        }
        acc
    }

    /// Frobenius endomorphism $a \mapsto a^p$.
    #[inline]
    pub fn frobenius(self) -> Self {
        self.pow(KOALA_PRIME as u64)
    }
}

impl Add for Fp12 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self {
            c: [
                self.c[0] + rhs.c[0],
                self.c[1] + rhs.c[1],
                self.c[2] + rhs.c[2],
            ],
        }
    }
}

impl AddAssign for Fp12 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for Fp12 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self {
            c: [
                self.c[0] - rhs.c[0],
                self.c[1] - rhs.c[1],
                self.c[2] - rhs.c[2],
            ],
        }
    }
}

impl SubAssign for Fp12 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl Neg for Fp12 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self {
            c: [-self.c[0], -self.c[1], -self.c[2]],
        }
    }
}

impl Mul for Fp12 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_karatsuba(rhs)
    }
}

impl MulAssign for Fp12 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_karatsuba(rhs);
    }
}
