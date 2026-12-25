//! Strided radix-$2^\rho$ contiguous power-arc folding over $\mathbb{F}_{p^9}$ and $\mathbb{F}_{p^{12}}$.
//!
//! For domain $D = \{\omega^0, \omega^1, \dots, \omega^{N-1}\}$ ($\operatorname{ord}(\omega) = N = 2^\kappa$)
//! and folding radix $r_0 = 2^\rho$, each strided coset
//! $L_j = (\omega^{m_1 j + r + a \cdot (N / r_0)})_{a=0}^{r_0 - 1}$ folds
//! $f(X) = \sum_{c=0}^{r_0 - 1} X^c f_c(X^{r_0})$ directly onto the contiguous power arc
//! $A_j^{(1)} = (\omega_1^{m_1 j + r})_{r=0}^{m_1 - 1}$ of $\omega_1 = \omega^{r_0}$.

use alloc::vec;
use alloc::vec::Vec;

use crate::fp::Fp;
use crate::towers::{Fp12, Fp9};

/// Validation errors returned by non-panicking [`StridedArcFolder`] methods.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum FoldError {
    /// Input evaluation slice length does not match `self.domain_len`.
    InvalidInputLength { expected: usize, actual: usize },
    /// Output evaluation slice length does not match `self.domain_len / 2`.
    InvalidOutputLength { expected: usize, actual: usize },
    /// Folding log-radix `rho` is outside `1..=self.log_n`.
    InvalidRho { rho: u32, max_rho: u32 },
}

/// Strided radix-$2^\rho$ contiguous power-arc folder on a power-of-two multiplicative subgroup.
#[derive(Clone, Debug)]
pub struct StridedArcFolder {
    /// $\log_2(N_{\text{tot}})$ of the domain size ($1 \le \kappa \le 24$).
    pub log_n: u32,
    /// Domain size $N_{\text{tot}} = 2^{\text{log\_n}}$.
    pub domain_len: usize,
    /// Primitive $N_{\text{tot}}$-th root of unity $\omega \in \mathbb{F}_p^\times$.
    pub omega: Fp,
    /// Inverse $\omega^{-1} \in \mathbb{F}_p^\times$.
    pub omega_inv: Fp,
    /// Inverse of $2$ in $\mathbb{F}_p$.
    inv_two: Fp,
}

impl StridedArcFolder {
    /// Creates a folder for domain size $N_{\text{tot}} = 2^{\text{log\_n}}$ ($1 \le \text{log\_n} \le 24$).
    pub fn new(log_n: u32) -> Option<Self> {
        if log_n == 0 || log_n > 24 {
            return None;
        }
        let omega = Fp::primitive_root_of_unity(log_n)?;
        let omega_inv = omega.inv()?;
        let inv_two = Fp::TWO.inv()?;
        Some(Self {
            log_n,
            domain_len: 1usize << log_n,
            omega,
            omega_inv,
            inv_two,
        })
    }

    #[inline]
    fn validate_radix2_slices(&self, input_len: usize, output_len: usize) -> Result<usize, FoldError> {
        if input_len != self.domain_len {
            return Err(FoldError::InvalidInputLength {
                expected: self.domain_len,
                actual: input_len,
            });
        }
        let half = self.domain_len / 2;
        if output_len != half {
            return Err(FoldError::InvalidOutputLength {
                expected: half,
                actual: output_len,
            });
        }
        Ok(half)
    }

    #[inline]
    fn validate_radix_pow2(&self, input_len: usize, rho: u32) -> Result<(), FoldError> {
        if input_len != self.domain_len {
            return Err(FoldError::InvalidInputLength {
                expected: self.domain_len,
                actual: input_len,
            });
        }
        if rho == 0 || rho > self.log_n {
            return Err(FoldError::InvalidRho {
                rho,
                max_rho: self.log_n,
            });
        }
        Ok(())
    }

    /// Non-panicking antipodal radix-2 contiguous-arc fold on an `Fp9` evaluation table.
    ///
    /// Maps evaluations of $f(X) = f_0(X^2) + X f_1(X^2)$ on $\{\omega^i\}_{i=0}^{N-1}$
    /// to evaluations of $f_{\text{fold}}(Y) = f_0(Y) + \alpha f_1(Y)$ on $\{(\omega^2)^i\}_{i=0}^{N/2 - 1}$,
    /// preserving contiguous power-arc layout.
    pub fn try_fold_radix2_fp9(
        &self,
        evals: &[Fp9],
        alpha: Fp9,
        out: &mut [Fp9],
    ) -> Result<(), FoldError> {
        let half = self.validate_radix2_slices(evals.len(), out.len())?;

        let inv_two = self.inv_two;
        let alpha_half = alpha.mul_fp(inv_two);
        let mut x_inv = Fp::ONE;

        for i in 0..half {
            let y_pos = evals[i];
            let y_neg = evals[i + half];
            // f_0(x^2) = (f(x) + f(-x)) / 2
            let f0 = (y_pos + y_neg).mul_fp(inv_two);
            // alpha * f_1(x^2) = (alpha / 2) * (f(x) - f(-x)) * x^{-1}
            let f1_scaled = (y_pos - y_neg).mul_fp(x_inv) * alpha_half;
            out[i] = f0 + f1_scaled;
            x_inv *= self.omega_inv;
        }
        Ok(())
    }

    /// Executes one antipodal radix-2 contiguous-arc fold on an `Fp9` evaluation table.
    ///
    /// Panics if `evals.len() != self.domain_len` or `out.len() != self.domain_len / 2`.
    pub fn fold_radix2_fp9(&self, evals: &[Fp9], alpha: Fp9, out: &mut [Fp9]) {
        self.try_fold_radix2_fp9(evals, alpha, out)
            .expect("invalid fold_radix2_fp9 arguments");
    }

    /// Non-panicking antipodal radix-2 contiguous-arc fold on an `Fp12` evaluation table.
    pub fn try_fold_radix2_fp12(
        &self,
        evals: &[Fp12],
        alpha: Fp12,
        out: &mut [Fp12],
    ) -> Result<(), FoldError> {
        let half = self.validate_radix2_slices(evals.len(), out.len())?;

        let inv_two = self.inv_two;
        let alpha_half = alpha.mul_fp(inv_two);
        let mut x_inv = Fp::ONE;

        for i in 0..half {
            let y_pos = evals[i];
            let y_neg = evals[i + half];
            let f0 = (y_pos + y_neg).mul_fp(inv_two);
            let f1_scaled = (y_pos - y_neg).mul_fp(x_inv) * alpha_half;
            out[i] = f0 + f1_scaled;
            x_inv *= self.omega_inv;
        }
        Ok(())
    }

    /// Executes one antipodal radix-2 contiguous-arc fold on an `Fp12` evaluation table.
    ///
    /// Panics if `evals.len() != self.domain_len` or `out.len() != self.domain_len / 2`.
    pub fn fold_radix2_fp12(&self, evals: &[Fp12], alpha: Fp12, out: &mut [Fp12]) {
        self.try_fold_radix2_fp12(evals, alpha, out)
            .expect("invalid fold_radix2_fp12 arguments");
    }

    /// Non-panicking Round-0 base-field antipodal radix-2 fold lifting `Fp` evaluations into `Fp9`.
    pub fn try_fold_base_radix2_fp9(
        &self,
        evals: &[Fp],
        alpha: Fp9,
        out: &mut [Fp9],
    ) -> Result<(), FoldError> {
        let half = self.validate_radix2_slices(evals.len(), out.len())?;

        let inv_two = self.inv_two;
        let alpha_half = alpha.mul_fp(inv_two);
        let mut x_inv = Fp::ONE;

        for i in 0..half {
            let y_pos = evals[i];
            let y_neg = evals[i + half];
            let f0 = (y_pos + y_neg) * inv_two;
            let diff_scaled = (y_pos - y_neg) * x_inv;
            out[i] = Fp9::from_fp(f0) + alpha_half.mul_fp(diff_scaled);
            x_inv *= self.omega_inv;
        }
        Ok(())
    }

    /// Round-0 base-field antipodal radix-2 fold lifting `Fp` evaluations directly into `Fp9`.
    ///
    /// Panics if `evals.len() != self.domain_len` or `out.len() != self.domain_len / 2`.
    pub fn fold_base_radix2_fp9(&self, evals: &[Fp], alpha: Fp9, out: &mut [Fp9]) {
        self.try_fold_base_radix2_fp9(evals, alpha, out)
            .expect("invalid fold_base_radix2_fp9 arguments");
    }

    /// Non-panicking Round-0 base-field antipodal radix-2 fold lifting `Fp` evaluations into `Fp12`.
    pub fn try_fold_base_radix2_fp12(
        &self,
        evals: &[Fp],
        alpha: Fp12,
        out: &mut [Fp12],
    ) -> Result<(), FoldError> {
        let half = self.validate_radix2_slices(evals.len(), out.len())?;

        let inv_two = self.inv_two;
        let alpha_half = alpha.mul_fp(inv_two);
        let mut x_inv = Fp::ONE;

        for i in 0..half {
            let y_pos = evals[i];
            let y_neg = evals[i + half];
            let f0 = (y_pos + y_neg) * inv_two;
            let diff_scaled = (y_pos - y_neg) * x_inv;
            out[i] = Fp12::from_fp(f0) + alpha_half.mul_fp(diff_scaled);
            x_inv *= self.omega_inv;
        }
        Ok(())
    }

    /// Round-0 base-field antipodal radix-2 fold lifting `Fp` evaluations directly into `Fp12`.
    ///
    /// Panics if `evals.len() != self.domain_len` or `out.len() != self.domain_len / 2`.
    pub fn fold_base_radix2_fp12(&self, evals: &[Fp], alpha: Fp12, out: &mut [Fp12]) {
        self.try_fold_base_radix2_fp12(evals, alpha, out)
            .expect("invalid fold_base_radix2_fp12 arguments");
    }

    /// Non-panicking strided radix-$2^\rho$ contiguous-arc fold on `Fp9` evaluations.
    ///
    /// Validates `evals.len() == self.domain_len` and `1 <= rho <= self.log_n` before
    /// allocating or cloning `evals`.
    pub fn try_fold_radix_pow2_fp9(
        &self,
        evals: &[Fp9],
        rho: u32,
        alpha: Fp9,
    ) -> Result<Vec<Fp9>, FoldError> {
        self.validate_radix_pow2(evals.len(), rho)?;

        let mut cur = evals.to_vec();
        let mut cur_log_n = self.log_n;
        let mut cur_alpha = alpha;

        for _ in 0..rho {
            let stage = StridedArcFolder::new(cur_log_n).expect("valid stage log_n");
            let mut next = vec![Fp9::ZERO; cur.len() / 2];
            stage.try_fold_radix2_fp9(&cur, cur_alpha, &mut next)?;
            cur = next;
            cur_log_n -= 1;
            cur_alpha = cur_alpha.square();
        }
        Ok(cur)
    }

    /// Executes a strided radix-$2^\rho$ contiguous-arc fold on `Fp9` evaluations by
    /// iterating $\rho$ antipodal radix-2 stages with challenge powers
    /// $(\alpha, \alpha^2, \dots, \alpha^{2^{\rho-1}})$, computing
    /// $f_{\text{fold}}(Y) = \sum_{c=0}^{2^\rho - 1} \alpha^c f_c(Y)$ on $\{(\omega^{2^\rho})^i\}$.
    pub fn fold_radix_pow2_fp9(&self, evals: &[Fp9], rho: u32, alpha: Fp9) -> Vec<Fp9> {
        self.try_fold_radix_pow2_fp9(evals, rho, alpha)
            .expect("invalid fold_radix_pow2_fp9 arguments")
    }

    /// Non-panicking strided radix-$2^\rho$ contiguous-arc fold on `Fp12` evaluations.
    ///
    /// Validates `evals.len() == self.domain_len` and `1 <= rho <= self.log_n` before
    /// allocating or cloning `evals`.
    pub fn try_fold_radix_pow2_fp12(
        &self,
        evals: &[Fp12],
        rho: u32,
        alpha: Fp12,
    ) -> Result<Vec<Fp12>, FoldError> {
        self.validate_radix_pow2(evals.len(), rho)?;

        let mut cur = evals.to_vec();
        let mut cur_log_n = self.log_n;
        let mut cur_alpha = alpha;

        for _ in 0..rho {
            let stage = StridedArcFolder::new(cur_log_n).expect("valid stage log_n");
            let mut next = vec![Fp12::ZERO; cur.len() / 2];
            stage.try_fold_radix2_fp12(&cur, cur_alpha, &mut next)?;
            cur = next;
            cur_log_n -= 1;
            cur_alpha = cur_alpha.square();
        }
        Ok(cur)
    }

    /// Executes a strided radix-$2^\rho$ contiguous-arc fold on `Fp12` evaluations.
    pub fn fold_radix_pow2_fp12(&self, evals: &[Fp12], rho: u32, alpha: Fp12) -> Vec<Fp12> {
        self.try_fold_radix_pow2_fp12(evals, rho, alpha)
            .expect("invalid fold_radix_pow2_fp12 arguments")
    }
}
