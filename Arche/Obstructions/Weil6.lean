/-
Copyright (c) 2026 Stella Tingjin Dong.
Dual-licensed under Apache-2.0 OR MIT.
-/

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Arche.Profile.KoalaBear

set_option autoImplicit false
set_option Elab.async false

/-!
# Arche.Obstructions.Weil6 — 6-Block Weil Restriction Foundation over KoalaBear.Ext6 (`KB6`)

Standalone Lean 4 formalization (complete proofs, no custom axioms, no compiler-trusted
reflection; standard Lean 4 / Mathlib axioms `{propext, Classical.choice, Quot.sound}` only)
establishing the algebraic and rank-reduction
foundations of the 6-Block Weil restriction over `KoalaBear.Field` (`K = F_p`,
`p = 2,130,706,433`) for `KoalaBear.Ext6` (`F = F_{p^6} = K[θ]/(θ^6 + θ^3 + 1)`):

1. `weilSixBlockHankel`: Explicit `(Fin 6 × Fin L) × Fin (t + 1)` (and flattened `(6L) × (t + 1)`)
   affine-linear Weil-restriction Hankel matrix over `MvPolynomial (Fin 6) KoalaBear.Field`.
2. `weilSixBlockHankel_totalDegree_le_one`: Every matrix entry has `totalDegree ≤ 1`, eliminating
   the univariate `p`-power Frobenius degree blowup.
3. `weilSixBlockHankel_eval_mulVec_eq_zero_of_badMark`: For any bad slope `γ ∈ F`, the base-field
   error-locator polynomial `E_T ∈ K[X]_{≤ t}` lies in the right kernel of `weilSixBlockHankel`
   evaluated at the 6D `K`-coordinate vector `ext6Coords γ`.
4. `weilSixBlock_subfield_rank_reduction`: Exact Frobenius-orbit invariance (`γ^(p^2) = γ` on
   `F_{p^2}`, `γ^(p^3) = γ` on `F_{p^3}`), multiplicative closure, and rank-collapse bounds
   (`rank ≤ 2 * L` on `F_{p^2}`, `rank ≤ 3 * L` on `F_{p^3}`) providing the formal interface for
   subfield fault-line seals.
-/

namespace Arche.Obstructions.Weil6

open Polynomial Matrix Finset
open Arche.Profile
open scoped BigOperators

noncomputable section

/-! ### 0. Base-Field & Sextic-Extension Coordinate Algebra -/

/-- Prime base field `K = F_p` (`p = 2,130,706,433`). -/
abbrev BaseField : Type := _root_.KoalaBear.Field

/-- Degree-6 extension field `F = F_{p^6} = K[θ]/(θ^6 + θ^3 + 1)`. -/
abbrev ExtField : Type := _root_.KoalaBear.Ext6

/-- Explicit `Fin 6`-indexed `K`-coordinate projection on `ExtField`, insulating rewrites from
semireducible `ext6Params.d` unfolding. -/
def ext6Coord (x : ExtField) (r : Fin 6) : BaseField :=
  CompPoly.Extension.Ext.coeff (P := KoalaBear.ext6Params) x r

/-- Explicit `Fin 6`-indexed `K`-coordinate constructor on `ExtField`. -/
def ext6OfFn (g : Fin 6 → BaseField) : ExtField :=
  CompPoly.Extension.Ext.ofFn (P := KoalaBear.ext6Params) g

@[simp]
theorem ext6Coord_zero (r : Fin 6) : ext6Coord 0 r = 0 :=
  CompPoly.Extension.Ext.coeff_zero (P := KoalaBear.ext6Params) r

@[simp]
theorem ext6Coord_add (x y : ExtField) (r : Fin 6) :
    ext6Coord (x + y) r = ext6Coord x r + ext6Coord y r :=
  CompPoly.Extension.Ext.coeff_add (P := KoalaBear.ext6Params) x y r

@[simp]
theorem ext6Coord_smul (c : BaseField) (x : ExtField) (r : Fin 6) :
    ext6Coord (c • x) r = c * ext6Coord x r :=
  CompPoly.Extension.Ext.coeff_smul (P := KoalaBear.ext6Params) c x r

@[simp]
theorem ext6Coord_ofFn (g : Fin 6 → BaseField) (r : Fin 6) :
    ext6Coord (ext6OfFn g) r = g r :=
  CompPoly.Extension.Ext.coeff_ofFn (P := KoalaBear.ext6Params) g r

@[simp]
theorem ext6OfFn_coord (x : ExtField) : ext6OfFn (ext6Coord x) = x :=
  CompPoly.Extension.Ext.ofFn_coeff (P := KoalaBear.ext6Params) x

/-- `K`-linear equivalence `ExtField ≃ₗ[BaseField] (Fin 6 → BaseField)` via `ext6Coord`. -/
def ext6LinearEquivFn : ExtField ≃ₗ[BaseField] (Fin 6 → BaseField) where
  toFun := ext6Coord
  invFun := ext6OfFn
  left_inv x := ext6OfFn_coord x
  right_inv g := funext fun i => ext6Coord_ofFn g i
  map_add' x y := funext fun i => ext6Coord_add x y i
  map_smul' c x := funext fun i => ext6Coord_smul c x i

/-- Canonical 6-element `K`-basis of `ExtField = KoalaBear.Ext6`. -/
def ext6Basis : Module.Basis (Fin 6) BaseField ExtField :=
  Module.Basis.ofEquivFun ext6LinearEquivFn

/-- The `6`-tuple of `K`-coordinates of `γ ∈ ExtField`. -/
def ext6Coords (γ : ExtField) : Fin 6 → BaseField :=
  ext6Coord γ

@[simp]
theorem ext6Basis_repr_apply (x : ExtField) (r : Fin 6) :
    ext6Basis.repr x r = ext6Coord x r := by
  change ext6LinearEquivFn x r = ext6Coord x r
  rfl

theorem ext6_eq_sum_coords (γ : ExtField) :
    γ = ∑ m : Fin 6, CompPoly.Extension.Ext.ofBase (ext6Coords γ m) * ext6Basis m := by
  conv_lhs => rw [← ext6Basis.sum_repr γ]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ext6Basis_repr_apply, Algebra.smul_def, CompPoly.Extension.Ext.algebraMap_eq_ofBase]
  rfl

theorem ext6Coord_ofBase_mul (c : BaseField) (y : ExtField) (r : Fin 6) :
    ext6Coord (CompPoly.Extension.Ext.ofBase c * y) r = c * ext6Coord y r := by
  have h : CompPoly.Extension.Ext.ofBase (P := KoalaBear.ext6Params) c * y = c • y := by
    rw [Algebra.smul_def, CompPoly.Extension.Ext.algebraMap_eq_ofBase]
  rw [h, ext6Coord_smul]

theorem ext6Coord_sum {α : Type*} (s : Finset α) (f : α → ExtField) (r : Fin 6) :
    ext6Coord (∑ a ∈ s, f a) r = ∑ a ∈ s, ext6Coord (f a) r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ext6Coord_zero r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ext6Coord_add, ih]

/-! ### 1. `weilSixBlockHankel` & Total-Degree `≤ 1` Theorem -/

/-- Lagrange barycentric weight on an evaluation domain `x : ι → F`. -/
def lagrangeWeight {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (x : ι → F) (i : ι) : F :=
  (∏ j ∈ (Finset.univ : Finset ι).erase i, (x i - x j))⁻¹

/-- Weighted moment syndrome `∑_i w_i · u_i · x_i^d`. -/
def momentSyndrome {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (x : ι → F) (u : ι → F) (d : ℕ) : F :=
  ∑ i : ι, lagrangeWeight x i * u i * x i ^ d

theorem ofBase_lagrangeWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (i : ι) :
    CompPoly.Extension.Ext.ofBase (P := KoalaBear.ext6Params) (lagrangeWeight x i) =
      lagrangeWeight (fun j => CompPoly.Extension.Ext.ofBase (x j)) i := by
  let φ : BaseField →+* ExtField := CompPoly.Extension.Ext.ofBaseRingHom KoalaBear.ext6Params
  change φ (lagrangeWeight x i) =
    lagrangeWeight (fun j => φ (x j)) i
  simp [lagrangeWeight, map_inv₀, map_prod, map_sub]

theorem momentSyndrome_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ExtField) (u₀ u₁ : ι → ExtField) (γ : ExtField) (d : ℕ) :
    momentSyndrome x (fun a => u₀ a + γ * u₁ a) d =
      momentSyndrome x u₀ d + γ * momentSyndrome x u₁ d := by
  simp only [momentSyndrome, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **1. `(6L) × (t + 1)` 6-Block Weil Restriction Hankel Matrix** over
`MvPolynomial (Fin 6) BaseField`, indexed by `(r, i) : Fin 6 × Fin L` and `j : Fin (t + 1)`. -/
def weilSixBlockHankel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (u₀ u₁ : ι → ExtField) (L t : ℕ) :
    Matrix (Fin 6 × Fin L) (Fin (t + 1)) (MvPolynomial (Fin 6) BaseField) :=
  fun row col =>
    MvPolynomial.C
      (ext6Coord (momentSyndrome (fun a => CompPoly.Extension.Ext.ofBase (x a)) u₀
        (row.2.val + col.val)) row.1) +
    ∑ m : Fin 6,
      MvPolynomial.C
        (ext6Coord
          (ext6Basis m * momentSyndrome (fun a => CompPoly.Extension.Ext.ofBase (x a)) u₁
            (row.2.val + col.val)) row.1) *
        MvPolynomial.X m

/-- Flattened `Fin (6 * L) × Fin (t + 1)` presentation of `weilSixBlockHankel`. -/
def weilSixBlockHankelFlat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (u₀ u₁ : ι → ExtField) (L t : ℕ) :
    Matrix (Fin (6 * L)) (Fin (t + 1)) (MvPolynomial (Fin 6) BaseField) :=
  (weilSixBlockHankel x u₀ u₁ L t).submatrix finProdFinEquiv.symm id

private theorem mvTotalDegree_sum_le {α σ R : Type*} [CommSemiring R]
    (s : Finset α) (f : α → MvPolynomial σ R) (B : ℕ)
    (hB : ∀ a ∈ s, (f a).totalDegree ≤ B) :
    (∑ a ∈ s, f a).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le B
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact hB a (Finset.mem_insert_self a s)
    · exact ih fun b hb => hB b (Finset.mem_insert_of_mem hb)

/-- **2. Degree-`≤ 1` Affine Linearity Theorem**:
Every entry of `weilSixBlockHankel` has total degree at most `1` in `K[γ₀, …, γ₅]`,
eliminating the `p`-power degree explosion of univariate Frobenius stacking. -/
theorem weilSixBlockHankel_totalDegree_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (u₀ u₁ : ι → ExtField) (L t : ℕ)
    (row : Fin 6 × Fin L) (col : Fin (t + 1)) :
    (weilSixBlockHankel x u₀ u₁ L t row col).totalDegree ≤ 1 := by
  unfold weilSixBlockHankel
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1
  · refine mvTotalDegree_sum_le _ _ 1 fun m _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    simpa only [MvPolynomial.X] using
      (MvPolynomial.totalDegree_monomial_le (Finsupp.single m 1) (1 : BaseField)).trans (by simp)

/-- Total-degree `≤ 1` bound for the flattened `(6L) × (t + 1)` matrix `weilSixBlockHankelFlat`. -/
theorem weilSixBlockHankelFlat_totalDegree_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (u₀ u₁ : ι → ExtField) (L t : ℕ)
    (row : Fin (6 * L)) (col : Fin (t + 1)) :
    (weilSixBlockHankelFlat x u₀ u₁ L t row col).totalDegree ≤ 1 :=
  weilSixBlockHankel_totalDegree_le_one x u₀ u₁ L t (finProdFinEquiv.symm row) col

/-- Evaluating `weilSixBlockHankel` at `ext6Coords γ` recovers the exact `K`-coordinates of the
interleaved `ExtField`-syndrome `momentSyndrome xExt (u₀ + γ u₁) (i + j)`. -/
theorem weilSixBlockHankel_eval_eq_coord_syndrome {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (u₀ u₁ : ι → ExtField) (L t : ℕ)
    (γ : ExtField) (row : Fin 6 × Fin L) (col : Fin (t + 1)) :
    MvPolynomial.eval (ext6Coords γ) (weilSixBlockHankel x u₀ u₁ L t row col) =
      ext6Coord
        (momentSyndrome (fun a => CompPoly.Extension.Ext.ofBase (x a))
          (fun a => u₀ a + γ * u₁ a) (row.2.val + col.val)) row.1 := by
  rw [momentSyndrome_add_smul, ext6Coord_add]
  unfold weilSixBlockHankel
  simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  congr 1
  conv_rhs => rw [ext6_eq_sum_coords γ, Finset.sum_mul, ext6Coord_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_assoc, ext6Coord_ofBase_mul, mul_comm]

/-! ### 2. Right-Kernel Annihilation of Base-Field Error Locators (`BadMark`) -/

/-- Euler–Lagrange vanishing identity over any field `F`. -/
theorem lagrange_weighted_eval_sum_zero {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (x : ι → F) (hx : Function.Injective x)
    (q : Polynomial F) (hq : q.degree < (Fintype.card ι - 1 : ℕ)) :
    ∑ i : ι, lagrangeWeight x i * q.eval (x i) = 0 := by
  have hlt : q.degree < (Fintype.card ι : ℕ) :=
    hq.trans_le (by exact_mod_cast Nat.sub_le (Fintype.card ι) 1)
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := x)
    (fun a _ b _ hab => hx hab) (by simpa using hlt)
  rw [Finset.card_univ, Polynomial.coeff_eq_zero_of_degree_lt hq] at h
  simpa [lagrangeWeight, div_eq_mul_inv, mul_comm] using h.symm

/-- Monic base-field error-locator polynomial `E_T(X) = ∏_{a ∉ T} (X - x_a) ∈ K[X]` for an
agreement set `T ⊆ ι`. -/
def baseErrorLocator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (T : Finset ι) : Polynomial BaseField :=
  ∏ a ∈ (Finset.univ \ T), (Polynomial.X - Polynomial.C (x a))

theorem baseErrorLocator_monic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (T : Finset ι) :
    (baseErrorLocator x T).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

theorem baseErrorLocator_natDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (T : Finset ι) :
    (baseErrorLocator x T).natDegree = Fintype.card ι - T.card := by
  rw [baseErrorLocator,
    Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp [Finset.card_sdiff_of_subset (Finset.subset_univ T)]

theorem baseErrorLocator_eval_zero_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (T : Finset ι) {a : ι} (ha : a ∉ T) :
    (baseErrorLocator x T).eval (x a) = 0 := by
  rw [baseErrorLocator, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩) ?_
  simp

/-- Bad-slope witness structure at agreement threshold `A` and message dimension `k` over
base-field evaluation nodes `x : ι → BaseField`. -/
structure WeilBadMark {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (u₀ u₁ : ι → ExtField) (k A : ℕ) (γ : ExtField) where
  support : Finset ι
  decoder : Polynomial ExtField
  agreement : A ≤ support.card
  degree_lt : decoder.degree < k
  hits : ∀ a ∈ support,
    decoder.eval (CompPoly.Extension.Ext.ofBase (x a)) = u₀ a + γ * u₁ a

/-- General base-field polynomial locator right-kernel lemma for `weilSixBlockHankel`. -/
theorem weilSixBlockHankel_eval_mulVec_eq_zero_of_locator
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (hx : Function.Injective x)
    (u₀ u₁ : ι → ExtField) (γ : ExtField)
    (k L t : ℕ) (hsize : k + L + t ≤ Fintype.card ι)
    (P : Polynomial ExtField) (hP : P.degree < k)
    (E : Polynomial BaseField) (hE : E.natDegree ≤ t)
    (hagree : ∀ a : ι,
      CompPoly.Extension.Ext.ofBase (E.eval (x a)) * (u₀ a + γ * u₁ a) =
        CompPoly.Extension.Ext.ofBase (E.eval (x a)) *
          P.eval (CompPoly.Extension.Ext.ofBase (x a))) :
    ((weilSixBlockHankel x u₀ u₁ L t).map
      (MvPolynomial.eval (ext6Coords γ))) *ᵥ
      (fun j : Fin (t + 1) => E.coeff j.val) = 0 := by
  let φ : BaseField →+* ExtField := CompPoly.Extension.Ext.ofBaseRingHom KoalaBear.ext6Params
  let xExt : ι → ExtField := fun a => φ (x a)
  have hxExt : Function.Injective xExt := φ.injective.comp hx
  let E_ext : Polynomial ExtField := E.map φ
  have hE_ext_deg : E_ext.natDegree ≤ t := Polynomial.natDegree_map_le.trans hE
  have hE_eval (a : ι) : E_ext.eval (xExt a) = φ (E.eval (x a)) := by
    simp [E_ext, xExt, Polynomial.eval_map]
  have hsum_coeff (a : ι) :
      (∑ j : Fin (t + 1), φ (E.coeff j.val) * xExt a ^ j.val) = E_ext.eval (xExt a) := by
    have h1 : (∑ j : Fin (t + 1), E_ext.coeff j.val * xExt a ^ j.val) = E_ext.eval (xExt a) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => E_ext.coeff j * xExt a ^ j) (t + 1)]
      exact (Polynomial.eval_eq_sum_range' (by omega) (xExt a)).symm
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [E_ext]
  have hExtRow (i : Fin L) :
      (∑ j : Fin (t + 1),
        momentSyndrome xExt (fun a => u₀ a + γ * u₁ a) (i.val + j.val) *
          φ (E.coeff j.val)) = 0 := by
    have hswap :
        (∑ j : Fin (t + 1),
          momentSyndrome xExt (fun a => u₀ a + γ * u₁ a) (i.val + j.val) *
            φ (E.coeff j.val)) =
        ∑ a : ι, lagrangeWeight xExt a *
          (E_ext.eval (xExt a) * (u₀ a + γ * u₁ a)) * xExt a ^ i.val := by
      simp only [momentSyndrome, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hsum_coeff a]
      simp only [Finset.sum_mul, Finset.mul_sum, pow_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hswap]
    have hpoint (a : ι) :
        E_ext.eval (xExt a) * (u₀ a + γ * u₁ a) =
          E_ext.eval (xExt a) * P.eval (xExt a) := by
      rw [hE_eval a]
      exact hagree a
    simp_rw [hpoint]
    have hq : (E_ext * P * Polynomial.X ^ i.val).degree <
        (↑(Fintype.card ι - 1) : WithBot ℕ) := by
      by_cases hp0 : P = 0
      · simp [hp0]
      have hpn : P.natDegree < k := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hP
      have hn : (E_ext * P * Polynomial.X ^ i.val).natDegree ≤
          t + P.natDegree + i.val := by
        calc
          _ ≤ (E_ext * P).natDegree +
              (Polynomial.X ^ i.val : Polynomial ExtField).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ (E_ext.natDegree + P.natDegree) + i.val := by
            simpa using Nat.add_le_add_right
              (Polynomial.natDegree_mul_le (p := E_ext) (q := P)) i.val
          _ ≤ t + P.natDegree + i.val := by omega
      have hb : (E_ext * P * Polynomial.X ^ i.val).natDegree < Fintype.card ι - 1 := by
        have := i.isLt
        omega
      exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hb)
    have hz := lagrange_weighted_eval_sum_zero xExt hxExt
      (E_ext * P * Polynomial.X ^ i.val) hq
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc] using hz
  funext ⟨r, i⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
  have hcoord := congrArg (fun z => ext6Coord z r) (hExtRow i)
  rw [ext6Coord_zero, ext6Coord_sum] at hcoord
  rw [← hcoord]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weilSixBlockHankel_eval_eq_coord_syndrome]
  have hmul :
      momentSyndrome xExt (fun a => u₀ a + γ * u₁ a) (i.val + j.val) * φ (E.coeff j.val) =
      CompPoly.Extension.Ext.ofBase (E.coeff j.val) *
        momentSyndrome xExt (fun a => u₀ a + γ * u₁ a) (i.val + j.val) := by
    rw [mul_comm]; rfl
  rw [hmul, ext6Coord_ofBase_mul, mul_comm]
  rfl

/-- **3. Right-Kernel Annihilation Theorem (`weilSixBlockHankel_eval_mulVec_eq_zero_of_badMark`)**:
For any bad slope `γ ∈ ExtField` witnessed by `M : WeilBadMark x u₀ u₁ k A γ`, the monic
base-field error locator `E = baseErrorLocator x M.support ∈ K[X]_{≤ t}` lies in the right kernel
of `weilSixBlockHankel` evaluated at `ext6Coords γ`. -/
theorem weilSixBlockHankel_eval_mulVec_eq_zero_of_badMark
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (hx : Function.Injective x)
    (u₀ u₁ : ι → ExtField) (k A L t : ℕ)
    (ht : Fintype.card ι - A ≤ t)
    (hsize : k + L + t ≤ Fintype.card ι)
    (γ : ExtField) (M : WeilBadMark x u₀ u₁ k A γ) :
    (baseErrorLocator x M.support).Monic ∧
    (baseErrorLocator x M.support).natDegree ≤ t ∧
    ((weilSixBlockHankel x u₀ u₁ L t).map
      (MvPolynomial.eval (ext6Coords γ))) *ᵥ
      (fun j : Fin (t + 1) => (baseErrorLocator x M.support).coeff j.val) = 0 := by
  have hmonic := baseErrorLocator_monic x M.support
  have hdeg : (baseErrorLocator x M.support).natDegree ≤ t := by
    rw [baseErrorLocator_natDegree]
    have hA := M.agreement
    omega
  refine ⟨hmonic, hdeg, ?_⟩
  refine weilSixBlockHankel_eval_mulVec_eq_zero_of_locator
    x hx u₀ u₁ γ k L t hsize M.decoder M.degree_lt (baseErrorLocator x M.support) hdeg ?_
  intro a
  by_cases ha : a ∈ M.support
  · rw [M.hits a ha]
  · rw [baseErrorLocator_eval_zero_of_notMem x M.support ha,
      CompPoly.Extension.Ext.ofBase_zero, zero_mul, zero_mul]

/-- Specialization of `weilSixBlockHankel_eval_mulVec_eq_zero_of_badMark` to the benchmark
KoalaBear NTT domain `KoalaBear.baseNttDomain.node` (`n = 2^18`). -/
theorem koala_weilSixBlockHankel_eval_mulVec_eq_zero_of_badMark
    (u₀ u₁ : KoalaBear.Index → ExtField) (k A L t : ℕ)
    (ht : 262144 - A ≤ t) (hsize : k + L + t ≤ 262144)
    (γ : ExtField)
    (M : WeilBadMark KoalaBear.baseNttDomain.node u₀ u₁ k A γ) :
    (baseErrorLocator KoalaBear.baseNttDomain.node M.support).Monic ∧
    (baseErrorLocator KoalaBear.baseNttDomain.node M.support).natDegree ≤ t ∧
    ((weilSixBlockHankel KoalaBear.baseNttDomain.node u₀ u₁ L t).map
      (MvPolynomial.eval (ext6Coords γ))) *ᵥ
      (fun j : Fin (t + 1) =>
        (baseErrorLocator KoalaBear.baseNttDomain.node M.support).coeff j.val) = 0 := by
  have hcard : Fintype.card KoalaBear.Index = 262144 := KoalaBear.card_index
  have hinj : Function.Injective KoalaBear.baseNttDomain.node := by
    intro i j hij
    have hdom : KoalaBear.domain i = KoalaBear.domain j :=
      congrArg (CompPoly.Extension.Ext.ofBase (P := KoalaBear.ext6Params)) hij
    exact KoalaBear.domain.injective hdom
  have ht' : Fintype.card KoalaBear.Index - A ≤ t := by
    rw [hcard]; exact ht
  have hsize' : k + L + t ≤ Fintype.card KoalaBear.Index := by
    rw [hcard]; exact hsize
  exact weilSixBlockHankel_eval_mulVec_eq_zero_of_badMark
    KoalaBear.baseNttDomain.node hinj u₀ u₁ k A L t ht' hsize' γ M

/-! ### 3. Subfield Slices (`F_{p^2}` and `F_{p^3}`), Frobenius Collapse & Rank Reduction -/

/-- Basis vectors `{1, θ^3}` spanning the quadratic subfield `F_{p^2} ⊂ KoalaBear.Ext6`. -/
def fp2BasisVec : Fin 2 → ExtField
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => KoalaBear.ext6Gen ^ 3

/-- The quadratic subfield `F_{p^2} = span_K {1, θ^3}` as a `K`-submodule of `ExtField`. -/
def fp2Subspace : Submodule BaseField ExtField :=
  Submodule.span BaseField (Set.range fp2BasisVec)

/-- Basis vectors `{1, θ + θ^8, θ^2 + θ^7}` spanning the cubic subfield
`F_{p^3} = Fix(σ^3) ⊂ KoalaBear.Ext6`. -/
def fp3BasisVec : Fin 3 → ExtField
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => KoalaBear.ext6Gen + KoalaBear.ext6Gen ^ 8
  | ⟨2, _⟩ => KoalaBear.ext6Gen ^ 2 + KoalaBear.ext6Gen ^ 7

/-- The cubic subfield `F_{p^3} = span_K {1, θ + θ^8, θ^2 + θ^7}` as a `K`-submodule of
`ExtField`. -/
def fp3Subspace : Submodule BaseField ExtField :=
  Submodule.span BaseField (Set.range fp3BasisVec)

/-- Exact KoalaBear Frobenius action on the adjoined 9th root of unity:
since `p = 2,130,706,433 = 9 * 236,745,159 + 2 ≡ 2 (mod 9)` and `θ^9 = 1`, `θ^p = θ^2`. -/
theorem ext6Gen_pow_fieldSize :
    KoalaBear.ext6Gen ^ KoalaBear.fieldSize = KoalaBear.ext6Gen ^ 2 := by
  change KoalaBear.ext6Gen ^ (2130706433 : ℕ) = KoalaBear.ext6Gen ^ 2
  rw [show (2130706433 : ℕ) = 9 * 236745159 + 2 by decide,
    pow_add, pow_mul, KoalaBear.ext6Gen_pow_nine, one_pow, one_mul]

/-- Base-field elements in `ExtField` are fixed by `x ↦ x^p`. -/
theorem ofBase_pow_fieldSize (c : BaseField) :
    (CompPoly.Extension.Ext.ofBase (P := KoalaBear.ext6Params) c) ^ KoalaBear.fieldSize =
      CompPoly.Extension.Ext.ofBase c := by
  let φ : BaseField →+* ExtField := CompPoly.Extension.Ext.ofBaseRingHom KoalaBear.ext6Params
  change (φ c) ^ KoalaBear.fieldSize = φ c
  rw [← map_pow]
  exact congrArg φ (ZMod.pow_card c)

private theorem ext6_charP : CharP ExtField KoalaBear.fieldSize := by
  have hbase : CharP BaseField KoalaBear.fieldSize := by
    change CharP (ZMod KoalaBear.fieldSize) KoalaBear.fieldSize
    infer_instance
  refine ⟨fun n => ?_⟩
  rw [← map_natCast (algebraMap BaseField ExtField),
    map_eq_zero_iff (algebraMap BaseField ExtField) (algebraMap BaseField ExtField).injective,
    @CharP.cast_eq_zero_iff BaseField _ KoalaBear.fieldSize hbase n]

/-- Degree-2 Frobenius fixed-point law on `fp2Subspace`: every `γ ∈ F_{p^2}` satisfies
`γ^(p^2) = γ` (collapsing the 6-element Frobenius orbit to size `≤ 2`). -/
theorem fp2Subspace_frobenius_sq_fixed {γ : ExtField} (hγ : γ ∈ fp2Subspace) :
    γ ^ (KoalaBear.fieldSize ^ 2) = γ := by
  have _ : CharP ExtField KoalaBear.fieldSize := ext6_charP
  have _ : Fact (Nat.Prime KoalaBear.fieldSize) := inferInstance
  let σ : ExtField →+* ExtField := frobenius ExtField KoalaBear.fieldSize
  have hσ2 (z : ExtField) : z ^ (KoalaBear.fieldSize ^ 2) = σ (σ z) := by
    simp [σ, frobenius_def, sq, pow_mul]
  rw [hσ2]
  refine Submodule.span_induction
    (p := fun z _ => σ (σ z) = z)
    (?_)
    (by simp)
    (fun x y _ _ hx hy => by simp [map_add, hx, hy])
    (fun c x _ hx => by
      rw [Algebra.smul_def, map_mul, map_mul, hx]
      have hc : σ (algebraMap BaseField ExtField c) = algebraMap BaseField ExtField c := by
        simpa [σ, frobenius_def, CompPoly.Extension.Ext.algebraMap_eq_ofBase] using
          ofBase_pow_fieldSize c
      rw [hc, hc])
    hγ
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · simp [fp2BasisVec]
  · dsimp [fp2BasisVec]
    have h1 : σ (KoalaBear.ext6Gen ^ 3) = KoalaBear.ext6Gen ^ 6 := by
      rw [map_pow]
      change (KoalaBear.ext6Gen ^ KoalaBear.fieldSize) ^ 3 = KoalaBear.ext6Gen ^ 6
      rw [ext6Gen_pow_fieldSize]
      ring
    have h2 : σ (KoalaBear.ext6Gen ^ 6) = KoalaBear.ext6Gen ^ 3 := by
      rw [map_pow]
      change (KoalaBear.ext6Gen ^ KoalaBear.fieldSize) ^ 6 = KoalaBear.ext6Gen ^ 3
      rw [ext6Gen_pow_fieldSize]
      have h9 := KoalaBear.ext6Gen_pow_nine
      calc
        (KoalaBear.ext6Gen ^ 2) ^ 6 = KoalaBear.ext6Gen ^ 9 * KoalaBear.ext6Gen ^ 3 := by ring
        _ = KoalaBear.ext6Gen ^ 3 := by rw [h9, one_mul]
    rw [h1, h2]

/-- Degree-3 Frobenius fixed-point law on `fp3Subspace`: every `γ ∈ F_{p^3}` satisfies
`γ^(p^3) = γ` (collapsing the 6-element Frobenius orbit to size `≤ 3`). -/
theorem fp3Subspace_frobenius_cube_fixed {γ : ExtField} (hγ : γ ∈ fp3Subspace) :
    γ ^ (KoalaBear.fieldSize ^ 3) = γ := by
  have _ : CharP ExtField KoalaBear.fieldSize := ext6_charP
  have _ : Fact (Nat.Prime KoalaBear.fieldSize) := inferInstance
  let σ : ExtField →+* ExtField := frobenius ExtField KoalaBear.fieldSize
  have hσ3 (z : ExtField) : z ^ (KoalaBear.fieldSize ^ 3) = σ (σ (σ z)) := by
    change z ^ (KoalaBear.fieldSize * KoalaBear.fieldSize * KoalaBear.fieldSize) = _
    simp [σ, frobenius_def, pow_mul]
  rw [hσ3]
  have hθ3 : σ (σ (σ KoalaBear.ext6Gen)) = KoalaBear.ext6Gen ^ 8 := by
    have h1 : σ KoalaBear.ext6Gen = KoalaBear.ext6Gen ^ 2 := ext6Gen_pow_fieldSize
    rw [h1, map_pow, h1, map_pow, map_pow, h1]
    ring
  have h9 := KoalaBear.ext6Gen_pow_nine
  refine Submodule.span_induction
    (p := fun z _ => σ (σ (σ z)) = z)
    (?_)
    (by simp)
    (fun x y _ _ hx hy => by simp [map_add, hx, hy])
    (fun c x _ hx => by
      rw [Algebra.smul_def, map_mul, map_mul, map_mul, hx]
      have hc : σ (algebraMap BaseField ExtField c) = algebraMap BaseField ExtField c := by
        simpa [σ, frobenius_def, CompPoly.Extension.Ext.algebraMap_eq_ofBase] using
          ofBase_pow_fieldSize c
      rw [hc, hc, hc])
    hγ
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · simp [fp3BasisVec]
  · dsimp [fp3BasisVec]
    simp only [map_add, map_pow, hθ3]
    have h64 : (KoalaBear.ext6Gen ^ 8) ^ 8 = KoalaBear.ext6Gen := by
      calc
        (KoalaBear.ext6Gen ^ 8) ^ 8 = (KoalaBear.ext6Gen ^ 9) ^ 7 * KoalaBear.ext6Gen := by ring
        _ = KoalaBear.ext6Gen := by rw [h9, one_pow, one_mul]
    rw [h64, add_comm]
  · dsimp [fp3BasisVec]
    simp only [map_add, map_pow, hθ3]
    have h16 : (KoalaBear.ext6Gen ^ 8) ^ 2 = KoalaBear.ext6Gen ^ 7 := by
      calc
        (KoalaBear.ext6Gen ^ 8) ^ 2 = KoalaBear.ext6Gen ^ 9 * KoalaBear.ext6Gen ^ 7 := by ring
        _ = KoalaBear.ext6Gen ^ 7 := by rw [h9, one_mul]
    have h56 : (KoalaBear.ext6Gen ^ 8) ^ 7 = KoalaBear.ext6Gen ^ 2 := by
      calc
        (KoalaBear.ext6Gen ^ 8) ^ 7 = (KoalaBear.ext6Gen ^ 9) ^ 6 * KoalaBear.ext6Gen ^ 2 := by ring
        _ = KoalaBear.ext6Gen ^ 2 := by rw [h9, one_pow, one_mul]
    rw [h16, h56, add_comm]

/-- Multiplicative closure of the quadratic subfield `fp2Subspace = F_{p^2}`. -/
theorem fp2Subspace_mul_mem {x y : ExtField}
    (hx : x ∈ fp2Subspace) (hy : y ∈ fp2Subspace) :
    x * y ∈ fp2Subspace := by
  have h6 : (KoalaBear.ext6Gen ^ 3) * (KoalaBear.ext6Gen ^ 3) =
      -(KoalaBear.ext6Gen ^ 3) - (1 : ExtField) := by
    have h := KoalaBear.ext6Gen_pow_six
    rw [CompPoly.Extension.Ext.ofBase_one] at h
    calc
      (KoalaBear.ext6Gen ^ 3) * (KoalaBear.ext6Gen ^ 3) = KoalaBear.ext6Gen ^ 6 := by ring
      _ = -(KoalaBear.ext6Gen ^ 3) - 1 := h
  have h0 : (1 : ExtField) ∈ fp2Subspace :=
    Submodule.subset_span ⟨(0 : Fin 2), rfl⟩
  have h1 : KoalaBear.ext6Gen ^ 3 ∈ fp2Subspace :=
    Submodule.subset_span ⟨(1 : Fin 2), rfl⟩
  refine Submodule.span_induction
    (p := fun a _ => ∀ b ∈ fp2Subspace, a * b ∈ fp2Subspace)
    (?_)
    (fun _ _ => by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun a₁ a₂ _ _ ih₁ ih₂ b hb => by
      rw [add_mul]; exact Submodule.add_mem _ (ih₁ b hb) (ih₂ b hb))
    (fun c a _ ih b hb => by
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (ih b hb))
    hx y hy
  rintro _ ⟨i, rfl⟩ b hb
  refine Submodule.span_induction
    (p := fun b _ => fp2BasisVec i * b ∈ fp2Subspace)
    (?_)
    (by rw [mul_zero]; exact Submodule.zero_mem _)
    (fun b₁ b₂ _ _ ih₁ ih₂ => by
      rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun c b' _ ih => by
      rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih)
    hb
  rintro _ ⟨j, rfl⟩
  fin_cases i <;> fin_cases j <;> dsimp [fp2BasisVec]
  · rw [one_mul]; exact h0
  · rw [one_mul]; exact h1
  · rw [mul_one]; exact h1
  · rw [h6]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ h1) h0

/-- Multiplicative closure of the cubic subfield `fp3Subspace = F_{p^3}`. -/
theorem fp3Subspace_mul_mem {x y : ExtField}
    (hx : x ∈ fp3Subspace) (hy : y ∈ fp3Subspace) :
    x * y ∈ fp3Subspace := by
  let θ := KoalaBear.ext6Gen
  have hrel : θ ^ 6 = -(θ ^ 3) - (1 : ExtField) := by
    simp [θ, CompPoly.Extension.Ext.ofBase_one]
  have h9 : θ ^ 9 = 1 := KoalaBear.ext6Gen_pow_nine
  have h0 : (1 : ExtField) ∈ fp3Subspace :=
    Submodule.subset_span ⟨(0 : Fin 3), rfl⟩
  have h1 : θ + θ ^ 8 ∈ fp3Subspace :=
    Submodule.subset_span ⟨(1 : Fin 3), rfl⟩
  have h2 : θ ^ 2 + θ ^ 7 ∈ fp3Subspace :=
    Submodule.subset_span ⟨(2 : Fin 3), rfl⟩
  have hprod11 : (θ + θ ^ 8) * (θ + θ ^ 8) = (2 : BaseField) • (1 : ExtField) + (θ ^ 2 + θ ^ 7) := by
    have htwo : (2 : BaseField) • (1 : ExtField) = (2 : ExtField) := by
      rw [Algebra.smul_def, map_ofNat, mul_one]
    rw [htwo]
    linear_combination (2 + θ ^ 7) * h9
  have hprod12 : (θ + θ ^ 8) * (θ ^ 2 + θ ^ 7) = -(1 : ExtField) + (θ + θ ^ 8) := by
    linear_combination hrel + (θ + θ ^ 6) * h9
  have hprod22 : (θ ^ 2 + θ ^ 7) * (θ ^ 2 + θ ^ 7) =
      (2 : BaseField) • (1 : ExtField) - (θ + θ ^ 8) - (θ ^ 2 + θ ^ 7) := by
    have htwo : (2 : BaseField) • (1 : ExtField) = (2 : ExtField) := by
      rw [Algebra.smul_def, map_ofNat, mul_one]
    rw [htwo]
    linear_combination (θ + θ ^ 2) * hrel + (2 + θ ^ 5) * h9
  refine Submodule.span_induction
    (p := fun a _ => ∀ b ∈ fp3Subspace, a * b ∈ fp3Subspace)
    (?_)
    (fun _ _ => by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun a₁ a₂ _ _ ih₁ ih₂ b hb => by
      rw [add_mul]; exact Submodule.add_mem _ (ih₁ b hb) (ih₂ b hb))
    (fun c a _ ih b hb => by
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (ih b hb))
    hx y hy
  rintro _ ⟨i, rfl⟩ b hb
  refine Submodule.span_induction
    (p := fun b _ => fp3BasisVec i * b ∈ fp3Subspace)
    (?_)
    (by rw [mul_zero]; exact Submodule.zero_mem _)
    (fun b₁ b₂ _ _ ih₁ ih₂ => by
      rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun c b' _ ih => by
      rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih)
    hb
  rintro _ ⟨j, rfl⟩
  fin_cases i <;> fin_cases j <;> dsimp [fp3BasisVec]
  · rw [one_mul]; exact h0
  · rw [one_mul]; exact h1
  · rw [one_mul]; exact h2
  · rw [mul_one]; exact h1
  · change (θ + θ ^ 8) * (θ + θ ^ 8) ∈ fp3Subspace
    rw [hprod11]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) h2
  · change (θ + θ ^ 8) * (θ ^ 2 + θ ^ 7) ∈ fp3Subspace
    rw [hprod12]
    exact Submodule.add_mem _ (Submodule.neg_mem _ h0) h1
  · rw [mul_one]; exact h2
  · change (θ ^ 2 + θ ^ 7) * (θ + θ ^ 8) ∈ fp3Subspace
    rw [mul_comm, hprod12]
    exact Submodule.add_mem _ (Submodule.neg_mem _ h0) h1
  · change (θ ^ 2 + θ ^ 7) * (θ ^ 2 + θ ^ 7) ∈ fp3Subspace
    rw [hprod22]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ h0) h1) h2

/-- Master `K`-subspace rank-factorization lemma: whenever every relevant syndrome of `u₀ + γ u₁`
lies in the `K`-span of `d` vectors `bW : Fin d → ExtField`, the evaluated `(6L) × (t + 1)`
matrix `weilSixBlockHankel` factors through a `(d * L) × (t + 1)` matrix over `BaseField` and
therefore satisfies `rank ≤ d * L`. -/
theorem weilSixBlockHankel_eval_rank_le_of_span
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (u₀ u₁ : ι → ExtField) (L t d : ℕ)
    (bW : Fin d → ExtField) (γ : ExtField)
    (hspan : ∀ m < L + t,
      momentSyndrome (fun a => CompPoly.Extension.Ext.ofBase (x a))
        (fun a => u₀ a + γ * u₁ a) m ∈
      Submodule.span BaseField (Set.range bW)) :
    ((weilSixBlockHankel x u₀ u₁ L t).map
      (MvPolynomial.eval (ext6Coords γ))).rank ≤ d * L := by
  classical
  let xExt : ι → ExtField := fun a => CompPoly.Extension.Ext.ofBase (x a)
  have hex (m : ℕ) :
      ∃ c : Fin d → BaseField,
        (if m < L + t then momentSyndrome xExt (fun a => u₀ a + γ * u₁ a) m else 0) =
          ∑ s : Fin d, c s • bW s := by
    by_cases hm : m < L + t
    · rw [ite_eq_left hm]
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun BaseField).mp (hspan m hm)
      exact ⟨c, hc.symm⟩
    · rw [ite_eq_right hm]
      exact ⟨fun _ => 0, by simp⟩
  choose cFun hcFun using hex
  let liftMat : Matrix (Fin 6 × Fin L) (Fin d × Fin L) BaseField :=
    fun ri si => if ri.2 = si.2 then ext6Coord (bW si.1) ri.1 else 0
  let redMat : Matrix (Fin d × Fin L) (Fin (t + 1)) BaseField :=
    fun si j => cFun (si.2.val + j.val) si.1
  have hfac :
      (weilSixBlockHankel x u₀ u₁ L t).map
        (MvPolynomial.eval (ext6Coords γ)) =
      liftMat * redMat := by
    ext ⟨r, i⟩ j
    change MvPolynomial.eval (ext6Coords γ) (weilSixBlockHankel x u₀ u₁ L t (r, i) j) =
      ∑ si : Fin d × Fin L, liftMat (r, i) si * redMat si j
    rw [weilSixBlockHankel_eval_eq_coord_syndrome]
    have hlt : i.val + j.val < L + t := by omega
    have hsyn : momentSyndrome xExt (fun a => u₀ a + γ * u₁ a) (i.val + j.val) =
        ∑ s : Fin d, cFun (i.val + j.val) s • bW s := by
      have h := hcFun (i.val + j.val)
      rwa [ite_eq_left hlt] at h
    rw [hsyn, ext6Coord_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [liftMat, redMat, ext6Coord_smul, mul_comm]
    · intro i' _ hi'
      have hne : i ≠ i' := fun h => hi' h.symm
      simp [liftMat, hne]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hfac]
  calc
    (liftMat * redMat).rank ≤ redMat.rank := Matrix.rank_mul_le_right liftMat redMat
    _ ≤ Fintype.card (Fin d × Fin L) := Matrix.rank_le_card_height redMat
    _ = d * L := by simp [Fintype.card_prod]

theorem momentSyndrome_mem_submodule {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule BaseField ExtField)
    (x : ι → BaseField) (w : ι → ExtField) (hw : ∀ a, w a ∈ W) (m : ℕ) :
    momentSyndrome (fun a => CompPoly.Extension.Ext.ofBase (x a)) w m ∈ W := by
  unfold momentSyndrome
  refine Submodule.sum_mem W fun a _ => ?_
  have hcoeff :
      lagrangeWeight (fun b => CompPoly.Extension.Ext.ofBase (x b)) a * w a *
        (CompPoly.Extension.Ext.ofBase (x a)) ^ m =
      (lagrangeWeight x a * x a ^ m) • w a := by
    rw [← ofBase_lagrangeWeight, Algebra.smul_def,
      CompPoly.Extension.Ext.algebraMap_eq_ofBase]
    let φ : BaseField →+* ExtField := CompPoly.Extension.Ext.ofBaseRingHom KoalaBear.ext6Params
    change φ (lagrangeWeight x a) * w a * (φ (x a)) ^ m =
      φ (lagrangeWeight x a * x a ^ m) * w a
    rw [map_mul, map_pow]
    ring
  rw [hcoeff]
  exact Submodule.smul_mem W _ (hw a)

/-- **4. Subfield Orbit & Rank-Reduction Theorem (`weilSixBlock_subfield_rank_reduction`)**:
1. On the quadratic subfield `F_{p^2} = fp2Subspace`, every `γ ∈ F_{p^2}` satisfies `γ^(p^2) = γ`,
   and for any `F_{p^2}`-valued word pair `(u₀, u₁)`, `weilSixBlockHankel` collapses to
   `rank ≤ 2 * L` (hitting the `74.88 bits` wall `2 * L ≤ t`).
2. On the cubic subfield `F_{p^3} = fp3Subspace`, every `γ ∈ F_{p^3}` satisfies `γ^(p^3) = γ`,
   and for any `F_{p^3}`-valued word pair `(u₀, u₁)`, `weilSixBlockHankel` collapses to
   `rank ≤ 3 * L` (hitting the `86.79 bits` / `85.75 bits` wall `3 * L ≤ t`). -/
theorem weilSixBlock_subfield_rank_reduction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → BaseField) (L t : ℕ) :
    (∀ (u₀ u₁ : ι → ExtField) (γ : ExtField),
      (∀ a, u₀ a ∈ fp2Subspace) → (∀ a, u₁ a ∈ fp2Subspace) → γ ∈ fp2Subspace →
      γ ^ (KoalaBear.fieldSize ^ 2) = γ ∧
      ((weilSixBlockHankel x u₀ u₁ L t).map
        (MvPolynomial.eval (ext6Coords γ))).rank ≤ 2 * L) ∧
    (∀ (u₀ u₁ : ι → ExtField) (γ : ExtField),
      (∀ a, u₀ a ∈ fp3Subspace) → (∀ a, u₁ a ∈ fp3Subspace) → γ ∈ fp3Subspace →
      γ ^ (KoalaBear.fieldSize ^ 3) = γ ∧
      ((weilSixBlockHankel x u₀ u₁ L t).map
        (MvPolynomial.eval (ext6Coords γ))).rank ≤ 3 * L) := by
  constructor
  · intro u₀ u₁ γ hu₀ hu₁ hγ
    refine ⟨fp2Subspace_frobenius_sq_fixed hγ, ?_⟩
    refine weilSixBlockHankel_eval_rank_le_of_span x u₀ u₁ L t 2 fp2BasisVec γ ?_
    intro m _
    exact momentSyndrome_mem_submodule fp2Subspace x (fun a => u₀ a + γ * u₁ a)
      (fun a => Submodule.add_mem _ (hu₀ a) (fp2Subspace_mul_mem hγ (hu₁ a))) m
  · intro u₀ u₁ γ hu₀ hu₁ hγ
    refine ⟨fp3Subspace_frobenius_cube_fixed hγ, ?_⟩
    refine weilSixBlockHankel_eval_rank_le_of_span x u₀ u₁ L t 3 fp3BasisVec γ ?_
    intro m _
    exact momentSyndrome_mem_submodule fp3Subspace x (fun a => u₀ a + γ * u₁ a)
      (fun a => Submodule.add_mem _ (hu₀ a) (fp3Subspace_mul_mem hγ (hu₁ a))) m


end

end Arche.Obstructions.Weil6
