# ArcheFold (`Arche-ArcFRS-KB12`)

[`Lean 4 v4.36.0`](lean-toolchain) · [`ArkLib @ 151fd294`](lakefile.toml) · [`0 sorry · 0 admit · 0 native_decide · 0 warnings`](Arche/AxiomAudit.lean) · [`autoImplicit = false`](lakefile.toml) · [`Apache-2.0 OR MIT`](LICENSE-APACHE) · [`DOI: 10.5281/zenodo.25309576`](https://doi.org/10.5281/zenodo.25309576)

> **Arche — The Universal Axiom Collider:** [arche-research.org](https://arche-research.org) · **Logos (Universal Causal Runtime, Launching April 2027):** [Early Access](https://arche-research.org/#mandate) · **Enterprise & Grants:** [arche-research.org/#engage](https://arche-research.org/#engage) · [`enterprise@arche-research.org`](mailto:enterprise@arche-research.org)

**ArcheFold** (**Pillar I** of [`Arche`](https://github.com/arche-research) Series I) is an **information-theoretically sound**, kernel-checked Lean 4.36.0 formalization resolving the **Ethereum Foundation Proximity Prize** bottleneck ($\rho = 1/2$, $\varepsilon^* = 2^{-128}$, $t = 128$): proving the Weil-6 subfield rank-reduction obstruction on KoalaBear $\mathbb{F}_{p^6}$, introducing **Arche-ArcFRS-KB12** contiguous power-arc folded Reed–Solomon commitments over $\mathbb{F}_{p^{12}}$, and delivering the first unconditional, conjecture-free Lean 4 two-word Folded-RS affine-line correlated-agreement theorem (`folded_rs_affine_line_mca`).

### Headline Impact (`Legacy EF Baseline → ArcheFold v1.1.0`)

| Metric | Legacy Fixed-Field Baseline | **`ArcheFold v1.1.0`** | Structural Gain |
| :--- | :--- | :--- | :--- |
| **Certified Soundness** ($\rho = 1/2, t = 128$) | `~69.86b` prime (`bo8` `70.83b`) / `~64.49b` binary | **`91.96b`** (T1) · **`100.65b`** (T2) · **`126.56b`** corridor | **Clears both `116.13b` & `106.24b` Tier III walls** |
| **Formal Proof Footprint** | `190,937 LOC` stack (`108,350 LOC` `bo8` core) | **`777 LOC` core / `4,551 LOC` full MCA** (`37/37` thms) | **`140×–245×` core / `24×` full compression** |
| **Unconditional MCA Error** | Unproved above `70.83b` ($\mathbb{F}_{p^6}$ overflows) | **`< 2⁻²⁶⁷`** (T1) · **`< 2⁻²¹⁷`** (T2) | **`+139b` / `+89b` margin past `2⁻¹²⁸`, 0 conjectures** |
| **Round-0 Proof & Verifier Cost** | `173.57 KB` ext (`141.06 KB` base) · `2¹⁸` Merkle nodes | **`131.74 KB`** (T1) · **`2¹⁵`/`2¹⁴`** Merkle nodes | **`-24.1%` ext size · `-35.7%/-45.4%` hashes · `8×–16×` nodes** |

### Orthogonal Verification Topology & Crypto-Agility (`Arche` Series I)

<p align="center">
  <a href="https://arche-research.org/#trilogy">
    <img src="https://raw.githubusercontent.com/arche-research/.github/main/assets/arche-trilogy-architecture.svg" alt="Arche Series I Orthogonal Verification Topology and Heterogeneous Crypto-Agility" width="100%" />
  </a>
</p>

| Pillar | Project | Orthogonal Domain | Mathematical Foundation & Cross-Pillar Bridge |
| :--- | :--- | :--- | :--- |
| **Pillar I** | **[`ArcheFold`](https://github.com/arche-research/arche-fold)** *(this repo, `v1.1.0`)* | **Information-Theoretic Code-Based IOPP (`Folded-RS`)** | KoalaBear $\mathbb{F}_{p^{12}}$ arc-sampled Folded-RS MCA (`5,465` LOC, `37/37` thms; $\leftrightarrow$ bridged to Pillar II via `Northstar`) |
| **Pillar II** | [`ArcheLat`](https://github.com/arche-research/arche-lat) (`v1.0.0`) | Cyclotomic Lattice Folding & Verifiable FHE | Cyclotomic $R_q = \mathbb{Z}_q[X]/(X^d+1)$, tight challenges (`4.13×`), Rényi-2 blinding (`k=28→5`, `5.86×` faster) & `Northstar` $\mathbb{F}_{p^{12}}$ bridge (`6,037` LOC, `68/68` decls) |
| **Pillar III** | [`ArcheFN`](https://github.com/arche-research/arche-fn) (`v1.0.0`) | NIST FIPS 206 Zero-Float Signatures (`FN-DSA`) | Zero-float `Q64.64` NTRU fixed-point signing (`2⁵⁵→2⁹⁶` sigs, `563/27.5 μs`, `6,075` LOC, `76/76` thms; $\leftrightarrow$ shares pure-$\mathbb{Q}$ Rényi-2 calculus with Pillar II) |

> **Architecture Note — Homologous Verification Kernel, Heterogeneous Crypto-Agility:** All three Series I pillars share one Lean 4.36.0 bare-kernel verification substrate while decoupling hardness assumptions. In the **Nominal Performance Regime** (`Lattice + Code-Based IOPP`), `ArcheFN` + `ArcheLat` + `ArcheFold` maximize bandwidth and latency efficiency. In a **Lattice-Fallback Regime** (`Lattice-Free: Code + Hash`), because **`ArcheFold` itself is information-theoretically sound—assuming neither lattices nor hashes in its core proof** (symmetric hashing enters only via Merkle/Fiat–Shamir SNARK compilation)—systems can decouple `ArcheLat` and `ArcheFN` while retaining the same Lean 4 trust base and pairing `ArcheFold` with hash-based signature primitives.

Across `5,465` lines of warning-free Lean (`7` modules, `37` audited theorems), the formalization certifies concrete soundness at `91.96b` (`< 2^{-267}` affine-line error, `131.74 KB` round-0 proof) and `100.65b` (`< 2^{-217}` affine-line error, `156.48 KB`), establishes an unobstructed upper corridor that surpasses both legacy fixed-field universal impossibility walls (`125.14b` at $N = 2^{21}$, `126.56b` at $N = 2^{24}$, `127.64b` at $\varepsilon = 2^{-10}$, approaching the `128.00b` RS capacity), and bounds balanced single-pole rational-pencil attacks to `127.82–127.91b`.

## Verification Discipline & Trusted Computing Base

Every theorem in this repository is checked directly by the Lean 4 kernel under strict verification standards:

- **Minimal Kernel Trust Base (`0 sorry`, `0 admit`, `0` custom axioms):** All `37/37` theorems audited in [`Arche/AxiomAudit.lean`](Arche/AxiomAudit.lean) depend strictly on Lean 4's standard logical foundation `{propext, Classical.choice, Quot.sound}` (four core arithmetic theorems depend on `{propext}` alone).
- **Zero `native_decide` and Zero Floating-Point Arithmetic:** No `Lean.ofReduceBool` compiler-evaluation escape hatches and no IEEE-754 approximations. All centibit soundness radii (`91.96b`, `100.65b`) and error bounds (`< 2^{-267}`, `< 2^{-217}`) are discharged by exact integer and rational kernel reduction (`centibits_le_of_step` and `norm_num`).
- **Strict Compiler & Audit Hygiene:** Built with `autoImplicit = false` ([`lakefile.toml`](lakefile.toml)) to prevent unintended free-variable quantification, verified warning-free under `lake env lean -DwarningAsError=true` (`0` errors, `0` warnings across all `7` files), and configured with `allowNonModules = true` so proof terms remain intact for transitive `#print axioms` auditing.
- **Minimal Pinned Dependency Surface:** Single pinned upstream dependency (`Verified-zkEVM/ArkLib` at commit `151fd294`, pulling Mathlib transitively), with zero external SMT solvers, computer-algebra systems, or FFI sidecars.
- **Self-Contained Elementary Proof Architecture (`24×–140×` Compression):** Proves unconditional affine-line correlated agreement via elementary parametric linear algebra over $\mathbb{F}[Z] \hookrightarrow \mathrm{RatFunc}(\mathbb{F})$, without external list-size conjectures, Hensel lifting, Puiseux series, or algebraic closures (`777` LOC core / `4,551` LOC full ArcFRS + correlated-agreement stack, compared against `108,350` LOC for the `bo8` core).

## Quickstart & Independent Audit

Requires `elan`, which automatically selects `leanprover/lean4:v4.36.0` from [`lean-toolchain`](lean-toolchain):

```bash
git clone https://github.com/arche-research/arche-fold.git
cd arche-fold
# Optional: lake exe cache get   # fetch prebuilt Mathlib/ArkLib oleans
lake build
lake env lean -DwarningAsError=true Arche/AxiomAudit.lean
```

[`Arche/AxiomAudit.lean`](Arche/AxiomAudit.lean) executes `#print axioms` across all 37 theorems and confirms that every declaration depends exclusively on `{propext, Classical.choice, Quot.sound}`—with zero `sorryAx`, zero custom axioms, and zero `Lean.ofReduceBool` / `native_decide`.

<details>
<summary>Exact output of <code>lake env lean -DwarningAsError=true Arche/AxiomAudit.lean</code> (37/37 theorems, exit 0)</summary>

```text
'Arche.ArcFRS.KoalaBear12.koalaBear_two_pow_21_dvd_sub_one' depends on axioms: [propext]
'Arche.ArcFRS.KoalaBear12.koalaBear_two_pow_24_dvd_sub_one' depends on axioms: [propext]
'Arche.ArcFRS.KoalaBear12.koalaArcOmega_isPrimitiveRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.KoalaBear12.koalaArcOmega_pow_injective_on_message' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Arche.ArcFRS.KoalaBear12.contiguous_arc_noncollision_and_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Arche.ArcFRS.KoalaBear12.coset_folding_diagonal_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.KoalaBear12.homSubmodule_finrank_and_pivots_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.KoalaBear12.folded_rs_interp_subspace_dim_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.KoalaBear12.koala_ext6_subquadratic_death_zone' depends on axioms: [propext]
'Arche.ArcFRS.KoalaBear12.koala_ext12_budget_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.KoalaBear12.koala_ext12_proper_subfields_submerged' depends on axioms: [propext]
'Arche.ArcFRS.KoalaBear12.tier1_m64_kernel_certification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.KoalaBear12.tier2_m128_and_100plus_kernel_certification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Arche.Obstructions.Weil6.weilSixBlockHankel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.Obstructions.Weil6.weilSixBlockHankel_totalDegree_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Arche.Obstructions.Weil6.weilSixBlockHankel_eval_mulVec_eq_zero_of_badMark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Arche.Obstructions.Weil6.koala_weilSixBlockHankel_eval_mulVec_eq_zero_of_badMark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Arche.Obstructions.Weil6.fp2Subspace_frobenius_sq_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.Obstructions.Weil6.fp3Subspace_frobenius_cube_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.Obstructions.Weil6.weilSixBlock_subfield_rank_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Arche.ArcFRS.exists_nonzero_frs_interpolant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.frs_agreement_implies_evalShift_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.frs_agreement_implies_evalShift_zero_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.folded_rs_single_word_list_decoding_submodule' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.folded_rs_single_word_list_decoding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.poly_matrix_det_natDegree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.isUnit_det_of_linearIndependent_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.poly_matrix_solution_specialization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.good_eval_tuples_card_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.rational_agreement_forces_affine_in_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.folded_rs_affine_line_mca' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.archeFold_tier1_m64_s6_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.archeFold_tier1_m64_s6_affine_line_mca' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.archeFold_tier1_m64_s6_contiguous_arc_mca' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.archeFold_tier2_m128_s10_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.archeFold_tier2_m128_s10_affine_line_mca' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arche.ArcFRS.archeFold_tier2_m128_s10_contiguous_arc_mca' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## Quantitative Benchmarks

Comparison on KoalaBear ($p = 2^{31} - 2^{24} + 1$, $k = 2^{20}$, $N = 2^{21}$, $\rho = 1/2$, $\ell = 1$, target $\varepsilon^* = 2^{-128}$, $t = 128$ queries; see [`docs/SPEC_AND_BANDWIDTH.md`](docs/SPEC_AND_BANDWIDTH.md) for the exact accounting model):

| Metric | KB6 Base (`bo8` Cap) | ArcheFold-64 ($m_0 = 64, s^* = 6$) | ArcheFold-128 ($m_0 = 128, s^* = 10$) | ArcheFold Upper ($m_0 \ge 256$) |
| :--- | :---: | :---: | :---: | :---: |
| **Soundness** ($t = 128$) | `70.83b` *(legacy `69.86b`)* | **`91.96b`** *(`91.95b` disc · `91.67b` slack)* | **`100.65b`** *(`100.64b` disc · `100.33b` slack)* | **`125.14b`** ($N=2^{21}$) · **`126.56b`** ($N=2^{24}$) |
| **Affine-Line MCA Error (Lean 4)** | Unproved above `70.83b` ($\mathbb{F}_{p^6}$ overflows) | **`< 2^{-267}`** *(+139b beyond $2^{-128}$)* | **`< 2^{-217}`** *(+89b beyond $2^{-128}$)* | Universal `folded_rs_affine_line_mca` |
| **Hard Algebraic Ceiling** | **`70.83b` lower / `116.13b` frozen attack** | **Sealed** (`127.82–127.91b` upper) | **Sealed** (`127.82–127.91b` upper) | **None** (clears `116.13b` -> `127.64b` -> **`128.00b`**) |
| **Round-0 Proof Size** ($q_{128}$) | `141.06 KB` (`232q`) *(ext: `173.57 KB`)* | **`131.74 KB`** (`179q`, `-6.6%` / `-24.1%` ext) | `156.48 KB` (`163q`, `-9.8%` ext) | Smooth curve up to `8.61 MB` ($m_0=16{,}384$) |
| **Verifier Path Hashes** (unpruned) | `4,176` | **`2,685`** (`-35.7%`) | **`2,282`** (`-45.4%`) | Monotonically decreasing (depth $14 \to 7$) |
| **Total Hash Permutations** (64 B / R16) | `4,408` | **`3,401`** (`-22.8%`) | **`3,586`** (`-18.6%`) | Leaf-absorption dominated |
| **Total Hash Permutations** (32 B / R8) | `4,408` | **`4,117`** (`-6.6%`) | `4,890` (`+10.9%`) | Leaf-absorption dominated |
| **Prover Internal Merkle Nodes** | $2^{18}$ (`262,144`) | **$2^{15}$** (`32,768`, `8×` fewer) | **$2^{14}$** (`16,384`, `16×` fewer) | $2^{13} \to 2^{7}$ (`32×–2,048×` fewer) |
| **Formal Proof Footprint** | `108,350 LOC` core (`190,937` stack · `657,717` upstream) | **`777 LOC` core / `4,551 LOC` w/ MCA** (`24×–140×` smaller) | **`777 LOC` core / `4,551 LOC` w/ MCA** (`24×–140×` smaller) | Same generic kernel-checked MCA |

`ArcheFold-64` and `ArcheFold-128` represent the low-bandwidth Pareto-efficient operating points; above `100.65b` ($m_0 \ge 256$), the upper corridor contains **no algebraic obstruction walls** and ascends monotonically through four exact capacity anchors: fixed-$N = 2^{21}$ discrete peak (`125.14b` at $m_0 = 16{,}384$), native-$N = 2^{24}$ peak (`126.56b` at $m_0 = 65{,}536$), $\varepsilon = 2^{-10}$ list-slack ceiling (`127.64b`; `127.91b` at $\varepsilon = 2^{-12}$), and asymptotic RS capacity (`128.00b`).

### Three-Tier Obstruction Taxonomy

To separate proof-template limits, fixed-field linearization barriers, and universal impossibility theorems independently of future incremental gains on either fixed-field Proximity Prize track:

| Barrier Tier | Profile A (KoalaBear $\mathbb{F}_{p^6}$ IRS) | Profile B (Binary $\mathrm{BF64.Ext3}$ IRS) | ArcheFold (`Arche-ArcFRS-KB12`) |
| :--- | :--- | :--- | :--- |
| **Tier I — Proof-Template Ceilings** *(scoped to named templates; Dec 2026 snapshots)* | Order-2 `bo8` cap **`70.8312b`**; Order-3 triple wall `72.00b` *(Dec 2026 snapshot `~69.86b`)* | `GradedShear` LP cap **`64.39b`** *(Dec 2026 non-shear snapshot `~64.49b`)* | Bypasses pointwise IRS templates via full-order contiguous power arcs |
| **Tier II — Fixed-Field Subfield & Linearization Barriers** *(not attack counterexamples)* | $\mathrm{Budget}_6 < p^2/16.51$; subfields `3.52e10×` over budget; Weil-6 rank collapse at **`74.88b`** ($\mathbb{F}_{p^2}$) & **`86.79b`** ($\mathbb{F}_{p^3}$) | Base field $\mathbb{F}_{2^{64}}$ saturates `100%` of $2^{64}$ budget (`1.0×` headroom; $d=1 \to 53.13\text{b}$, 3-block cap `86.79b`) + L3 $\mathbb{F}_{2^6}[X]$ saddle | Subfields submerged $> 2^{57}\times$; low-bandwidth operating points **`91.96b`** (`< 2^{-267}` MCA) & **`100.65b`** (`< 2^{-217}` MCA) clear Tier I & II |
| **Tier III — Absolute Universal Impossibility Walls** *(explicit attack counterexamples; no proof can cross)* | **`116.13 bits`** (`OrbitPencil` + `PrescribedTop`, $\ge 11.87\text{b}$ below capacity) | **`106.24 bits`** (degree $2^{20}-1$ attack, $\ge 21.76\text{b}$ below capacity) | Upper corridor (**`125.14b`** / **`126.56b`** $\to 128\text{b}$) **surpasses both Tier III walls** (`+9.01b–+10.43b` past A; `+18.90b–+20.32b` past B); pencil sealed to `127.82–127.91b` |

## Repository Structure & Theorem Index

| File | LOC | Audited Theorems | Scope |
| :--- | :---: | :---: | :--- |
| [`Arche/Profile/KoalaBear.lean`](Arche/Profile/KoalaBear.lean) | `52` | — | KoalaBear prime $p = 2^{31} - 2^{24} + 1$, $2$-adicity, and parameter constants. |
| [`Arche/Obstructions/Weil6.lean`](Arche/Obstructions/Weil6.lean) | `801` | `7` | $6 \times 6$ Weil-restricted block-Hankel matrix, Frobenius fixed subspaces $\mathbb{F}_{p^2}/\mathbb{F}_{p^3}$, and exact subfield rank reduction (`weilSixBlock_subfield_rank_reduction`). |
| [`Arche/ArcFRS/KoalaBear12.lean`](Arche/ArcFRS/KoalaBear12.lean) | `777` | `13` | Primitive $2^{21}$-st root $\omega$, contiguous power-arc non-collision vs. coset diagonal collision, `homSubmodule` pivot bound (`folded_rs_interp_subspace_dim_le`), $\mathbb{F}_{p^6}$ subquadratic death zone, $\mathbb{F}_{p^{12}}$ budget escape, and Tier 1/2 certificates (`tier1_m64_kernel_certification`, `tier2_m128_and_100plus_kernel_certification`). |
| [`Arche/ArcFRS/ListDecoding.lean`](Arche/ArcFRS/ListDecoding.lean) | `408` | `5` | Arbitrary-field single-word Folded-RS list-decoding closure (`exists_nonzero_frs_interpolant`, `frs_agreement_implies_evalShift_zero`, `folded_rs_single_word_list_decoding`). |
| [`Arche/ArcFRS/ParametricLinearAlg.lean`](Arche/ArcFRS/ParametricLinearAlg.lean) | `1,467` | `5` | Parametric $\mathbb{F}[Z] / \mathrm{RatFunc}(\mathbb{F})$ full-rank minor & Cramer nullspace specialization (`poly_matrix_solution_specialization`), $d$-tuple full-rank evaluation counting (`good_eval_tuples_card_lower`), and Vandermonde/Lagrange affine-in-$Z$ lifting (`rational_agreement_forces_affine_in_Z`). |
| [`Arche/ArcFRS/AffineLineMCA.lean`](Arche/ArcFRS/AffineLineMCA.lean) | `1,899` | `7` | **Unconditional Folded-RS Affine-Line Correlated Agreement** (`folded_rs_affine_line_mca`) and direct KoalaBear $\mathbb{F}_{p^{12}}$ contiguous-arc instantiations: Tier 1 (`archeFold_tier1_m64_s6_contiguous_arc_mca`, error `< 2^{-267}`) and Tier 2 (`archeFold_tier2_m128_s10_contiguous_arc_mca`, error `< 2^{-217}`). |
| [`Arche/AxiomAudit.lean`](Arche/AxiomAudit.lean) | `61` | `37` checks | Independent `#print axioms` verification harness covering all 37 theorems across all modules. |
| [`docs/SPEC_AND_BANDWIDTH.md`](docs/SPEC_AND_BANDWIDTH.md) | — | — | Exact byte-accounting specification, unconditional MCA closure ledger, Merkle path model, and Pareto curve tables. |
| **Total Lean Core** | **`5,465`** | **`37`** | Kernel-checked integer centibit & unconditional correlated-agreement bounds (`0 sorry`, `0 native_decide`). |

## Verification Epistemology

This repository maintains a strict boundary between theorems verified inside the Lean 4 kernel, external literature refinements, and offline obstruction computations:

1. **Level 1 — Kernel-Checked in This Repository (`5,465` LOC, Lean 4.36.0)**: All 37 theorems audited by [`Arche/AxiomAudit.lean`](Arche/AxiomAudit.lean), including Weil-6 subfield rank reduction, contiguous power-arc non-collision, coset-folding diagonal collision, arbitrary-field single-word Folded-RS list decoding (`ListDecoding.lean`), parametric $\mathbb{F}[Z] / \mathrm{RatFunc}(\mathbb{F})$ Cramer specialization and Lagrange linear lifting (`ParametricLinearAlg.lean`), **unconditional two-word Folded-RS affine-line correlated agreement over $\mathbb{F}_{p^{12}}$** (`AffineLineMCA.lean`, certifying `< 2^{-267}` error at Tier 1 `91.95+b` and `< 2^{-217}` error at Tier 2 `100.64+b` without any unproven proximity-gap conjecture or external list-size bound), the $\mathbb{F}_{p^6}$ subquadratic death-zone ceiling, $\mathbb{F}_{p^{12}}$ challenge-budget escape, proper-subfield submersion, and exact Tier 1 (`91.96b`) / Tier 2 (`100.65b`) integer centibit certifications via `centibits_le_of_step`.
2. **Level 2 — Published Literature (Optional Tight-List Refinements)**: Single-word Folded-RS list-size bounds from Srivastava (SODA 2025, `arXiv:2410.09031`) and Chen–Zhang (STOC 2025) tighten list-size constants $|\Lambda| \le s^*$ for slack-budgeted multi-round analyses and small-field regimes. The Level 1 $\mathbb{F}_{p^{12}}$ theorem `folded_rs_affine_line_mca` is entirely self-contained and does not depend on Level 2.
3. **Level 3 — Exact Offline Integer & LP Obstructions**: Exact integer LP / Weil-6 lower-bound ceiling (`70.8312b` for Order-2 `bo8`), the archival 2,073-LOC Order-3 (`bo10` / $3 \times 3$) obstruction check, and the exhaustive integer entropy–degree fixed-point proofs establishing that the legacy adversarial upper bounds (`116.13b` on Profile A, `4.01×` deficit; `106.24b` on Profile B, `4.95×` deficit) are frozen.

## Research Roadmap

**Current Verified Scope:** Unconditional Lean 4 formalization of the Weil-6 subfield rank-reduction obstruction, contiguous power-arc folding over $\mathbb{F}_{p^{12}}$, single-word Folded-RS list decoding (`ListDecoding.lean`), parametric $\mathbb{F}[Z]/\mathrm{RatFunc}(\mathbb{F})$ Cramer specialization and Lagrange lifting (`ParametricLinearAlg.lean`), and classical BCIKS-style two-word affine-line correlated agreement (`AffineLineMCA.lean`, `< 2^{-267}` at Tier 1 and `< 2^{-217}` at Tier 2; `37/37` audited theorems with `0 sorry`, `0 admit`, `0 native_decide`, and `0 warnings`).

Subsequent research and engineering phases build directly on this foundation:

1. **Multi-Word $L$-Batch Curve Correlated Agreement & `ArkLib` Integration**: Generalize `Arche/ArcFRS/AffineLineMCA.lean` from two-word affine lines ($u_0 + Z u_1$) to arbitrary $L$-word parameterized batching curves ($\sum_{i=0}^{L-1} Z^i u_i$) and affine subspaces, incorporate tight single-word list-size bounds (Chen–Zhang, STOC 2025; Srivastava, SODA 2025), and compose the full mutual correlated-agreement and winning-set soundness extractor ([ABF26, Lemma 6.10, Definition 6.11]) into an end-to-end multi-round `ProtocolClaim` in [ArkLib](https://github.com/Verified-zkEVM/ArkLib).
2. **Multi-Round Folding Composition**: Compose Round-0 ArcheFold commitments with antipodal radix-2 arc folding or DEEP-STIR / WHIR inner rounds on the compressed $\mu_{2^{15}}$ domain while preserving $\mathbb{F}_p$-native Round-0 NTTs, evaluated on full state-proof benchmarks.
3. **Vectorized Rust Reference Implementation**: Publish a dual-licensed (`Apache-2.0 OR MIT`) SIMD Rust prover and verifier covering 31-bit KoalaBear NTTs, $\mathbb{F}_{p^{12}}$ extension-tower arithmetic, cache-aligned $256\text{ B}/512\text{ B}$ Merkle trees (SHA-256 / BLAKE3 / Poseidon2), and $\mathbb{F}_{p^6} \to \mathbb{F}_{p^{12}}$ protocol migration tooling.
4. **Characteristic-2 Binary-Tower Extension (`ArcheSub`)**: Extend both the folded-arc commitment and the parametric correlated-agreement proof engine to binary-tower fields (degree-6 extension over $\mathbb{F}_{2^{64}}$ with additive-subspace folded arcs) to clear both the low-window binary plateau (`~64.49b` / `64.39b` `GradedShear` LP ceiling) and the `106.24b` universal impossibility wall.

## Enterprise Licensing, Custom Formal Verification & Grants

The public reference Lean 4 specification and proofs in this repository are dual-licensed under `Apache-2.0 OR MIT`. Organizations seeking production deployment, protocol verification, `Logos` Early Access (April 2027), or roadmap sponsorship can engage **Arche & Logos Research** directly:

- **Custom Formal Verification & zkVM Audits:** End-to-end zero-`sorry` Lean 4 mechanization for FRI/STIR/WHIR/Folded-RS IOPPs, proximity-gap analyses, and custom zkVM security proofs.
- **Commercial SIMD/GPU Backends & Enterprise SLAs:** Production-accelerated KoalaBear $\mathbb{F}_{p^{12}}$ provers/verifiers, $\mathbb{F}_{p^6} \to \mathbb{F}_{p^{12}}$ migration engineering, and commercial support agreements.
- **Public-Goods Ecosystem Grants:** Direct co-funding for Milestones 1–4 above (`ArkLib` composition, multi-round folding, vectorized Rust reference, and binary-tower `ArcheSub`).
- **Contact:** [arche-research.org/#engage](https://arche-research.org/#engage) · Enterprise & Licensing: [`enterprise@arche-research.org`](mailto:enterprise@arche-research.org) · Grants: [`grants@arche-research.org`](mailto:grants@arche-research.org) · Security: [`security@arche-research.org`](mailto:security@arche-research.org)

*Founder & Principal Architect: **Stella Tingjin Dong**, Arche & Logos Research · Universal Axioms, Deterministic Causal Runtimes & Machine-Verified Systems · ORCID: [0009-0003-0636-4761](https://orcid.org/0009-0003-0636-4761)*

## Citation

```bibtex
@misc{Dong2026ArcheFold,
  author       = {Stella Tingjin Dong},
  title        = {{ArcheFold}: Breaking the Sub-Quadratic $\mathbb{F}_{p^6}$ Proximity Barrier: Quantitative Obstructions, the Middle Chaotic Regime, and Machine-Checked Contiguous Power-Arc Folding over $\mathbb{F}_{p^{12}}$},
  howpublished = {Cryptology ePrint Archive, Paper 2026/XXXX (pending)},
  year         = {2026},
  doi          = {10.5281/zenodo.25309576},
  url          = {https://github.com/arche-research/arche-fold},
  note         = {Lean 4 artifact (v1.1.0) archived at Zenodo DOI: 10.5281/zenodo.25309576}
}
```

## License

Dual-licensed under **[Apache-2.0](LICENSE-APACHE)** or **[MIT](LICENSE-MIT)** at your option.
