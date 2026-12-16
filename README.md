# ArcheFold (Arche-ArcFRS-KB12)

[`Lean 4 v4.36.0`](lean-toolchain) · [`ArkLib rev 151fd294`](lakefile.toml) · [`Axioms: Standard Only (0 sorry / 0 native_decide)`](Arche/AxiomAudit.lean) · [`Apache-2.0 OR MIT`](LICENSE-APACHE) · [`IACR ePrint 2026/XXXX (pending)`](#citation) · `Zenodo DOI: pending`

**ArcheFold** is a Lean 4 formalization of the Weil-6 obstruction barrier on KoalaBear $\mathbb{F}_{p^6}$ and the **Arche-ArcFRS-KB12** contiguous power-arc folded Reed–Solomon commitment over $\mathbb{F}_{p^{12}}$. In `1,668` total lines of kernel-checked Lean (`777` LOC for the entire ArcheFold core), it certifies `91.96b`–`100.65b` single-round proximity soundness at rate $\rho = 1/2$ with `0 sorry`, `0 admit`, `0 custom axioms`, and `0 native_decide`.

## Quickstart & Axiom Audit

Requires `elan` (automatically selects `leanprover/lean4:v4.36.0` from [`lean-toolchain`](lean-toolchain)):

```bash
git clone https://github.com/arche-research/arche-fold.git
cd arche-fold
# Optional: lake exe cache get   # fetch prebuilt Mathlib/ArkLib oleans
lake build
lake env lean Arche/AxiomAudit.lean
```

`Arche/AxiomAudit.lean` runs `#print axioms` across all 20 flagship theorems and confirms that every theorem depends exclusively on the standard Lean 4 / Mathlib foundation `{propext, Classical.choice, Quot.sound}`—with zero `sorryAx`, zero custom axioms, and zero `Lean.ofReduceBool` / `native_decide`.

<details>
<summary>Exact output of <code>lake env lean Arche/AxiomAudit.lean</code> (20/20 theorems, exit 0)</summary>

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
```

</details>

## Headline Benchmarks

Comparison on KoalaBear ($p = 2^{31} - 2^{24} + 1$, $k = 2^{20}$, $N = 2^{21}$, $\rho = 1/2$, $\ell = 1$, target $\varepsilon^* = 2^{-128}$, $t = 128$ queries; see [`docs/SPEC_AND_BANDWIDTH.md`](docs/SPEC_AND_BANDWIDTH.md) for the exact accounting model):

| Metric | KB6 Base (`bo8` Cap) | ArcheFold-64 ($m_0 = 64, s^* = 6$) | ArcheFold-128 ($m_0 = 128, s^* = 10$) |
| :--- | :---: | :---: | :---: |
| **Certified Soundness** ($t = 128$) | `70.83b` *(legacy `69.86b`)* | **`91.96b`** *(`91.67b` slack)* | **`100.65b`** *(`100.33b` slack)* |
| **Round-0 Proof Size** ($q_{128}$) | `141.06 KB` (`232q`) *(ext: `173.57 KB`)* | **`131.74 KB`** (`179q`, `-6.6%` / `-24.1%` ext) | `156.48 KB` (`163q`, `-9.8%` ext) |
| **Verifier Path Hashes** (unpruned, $q_{128}$) | `4,176` | **`2,685`** (`-35.7%`) | **`2,282`** (`-45.4%`) |
| **Total Hash Permutations** (64 B / Rate-16) | `4,408` | **`3,401`** (`-22.8%`) | **`3,586`** (`-18.6%`) |
| **Total Hash Permutations** (32 B / Rate-8) | `4,408` | **`4,117`** (`-6.6%`) | `4,890` (`+10.9%`) |
| **Prover Internal Merkle Nodes** (Round 0) | $2^{18}$ (`262,144`) | **$2^{15}$** (`32,768`, `8×` fewer) | **$2^{14}$** (`16,384`, `16×` fewer) |
| **Formal Proof Footprint** | `108,350 LOC` core (`190,937` stack) | **`777 LOC`** (`140×–245×` smaller) | **`777 LOC`** (`140×–245×` smaller) |

Above `100.65b` ($m_0 \ge 256$), the upper regime contains **no algebraic obstruction walls**: soundness climbs monotonically along a smooth bandwidth–soundness corridor to the fixed-$N = 2^{21}$ discrete peak (`125.14b` at $m_0 = 16{,}384$), the native-$N = 2^{24}$ peak (`126.56b` at $m_0 = 65{,}536$), the $\varepsilon = 2^{-10}$ list-slack ceiling (`127.64b`; `127.91b` at $\varepsilon = 2^{-12}$), and the asymptotic RS capacity (`128.00b`).

## Repository Structure & Theorem Index

| File | LOC | Audited Theorems | Scope |
| :--- | :---: | :---: | :--- |
| [`Arche/Profile/KoalaBear.lean`](Arche/Profile/KoalaBear.lean) | `52` | — | KoalaBear prime $p = 2^{31} - 2^{24} + 1$, $2$-adicity, and parameter constants. |
| [`Arche/Obstructions/Weil6.lean`](Arche/Obstructions/Weil6.lean) | `801` | `7` | $6 \times 6$ Weil-restricted block-Hankel matrix, Frobenius fixed subspaces $\mathbb{F}_{p^2}/\mathbb{F}_{p^3}$, and exact subfield rank reduction (`weilSixBlock_subfield_rank_reduction`). |
| [`Arche/ArcFRS/KoalaBear12.lean`](Arche/ArcFRS/KoalaBear12.lean) | `777` | `13` | Primitive $2^{21}$-st root $\omega$, contiguous power-arc non-collision vs. coset diagonal collision, `homSubmodule` pivot bound (`folded_rs_interp_subspace_dim_le`), $\mathbb{F}_{p^6}$ subquadratic death zone, $\mathbb{F}_{p^{12}}$ budget escape, and Tier 1/2 certificates (`tier1_m64_kernel_certification`, `tier2_m128_and_100plus_kernel_certification`). |
| [`Arche/AxiomAudit.lean`](Arche/AxiomAudit.lean) | `38` | `20` checks | Independent `#print axioms` verification harness for all 20 flagship theorems. |
| [`docs/SPEC_AND_BANDWIDTH.md`](docs/SPEC_AND_BANDWIDTH.md) | — | — | Exact byte-accounting spec, Merkle path model, and Pareto curve tables. |
| **Total Lean Core** | **`1,668`** | **`20`** | Kernel-checked integer centibit bounds via `centibits_le_of_step` (zero `native_decide`). |

## Verification Epistemology

We separate what is kernel-checked inside this repository from external mathematical theorems and offline obstruction computations:

1. **Level 1 — Kernel-Checked in This Repository (`1,668` LOC, Lean 4)**: All 20 theorems audited by [`Arche/AxiomAudit.lean`](Arche/AxiomAudit.lean), including Weil-6 subfield rank reduction, contiguous power-arc non-collision, coset-folding diagonal collision, the `homSubmodule` interpolation dimension/pivot bound, the $\mathbb{F}_{p^6}$ subquadratic death-zone ceiling, $\mathbb{F}_{p^{12}}$ challenge-budget escape, proper-subfield submersion, and exact Tier 1 (`91.96b`) / Tier 2 (`100.65b`) integer centibit certifications via `centibits_le_of_step`.
2. **Level 2 — Published Literature & Manuscript Reduction**: Single-word FRS list-size bounds from Srivastava (SODA 2025, `arXiv:2410.09031`) and Chen–Zhang (STOC 2025), combined with the parametric Guruswami–Wang / Cramer-determinant Mutual Correlated Agreement (MCA) reduction over $\mathbb{F}_{p^{12}}$ (manuscript §4.4).
3. **Level 3 — Exact Offline Integer/LP Obstructions**: The exact integer LP / Weil-6 obstruction ceiling (`70.8312b` for Order-2 `bo8`) and the archival 2,073-LOC Order-3 (`bo10` / $3 \times 3$) obstruction check maintained outside this minimal RFC-001 core.

## Open Roadmap

1. **Milestone 1 — End-to-End ArkLib Mechanization**: Formalize the Srivastava (SODA 2025) / Chen–Zhang (STOC 2025) folded-RS list-size bounds and the §4.4 parametric CA/MCA reduction inside [ArkLib](https://github.com/Verified-zkEVM/ArkLib) so Level 2 becomes kernel-checked.
2. **Milestone 2 — Multi-Round Folding Bridge**: Couple Round-0 ArcheFold commitments with antipodal folding or DEEP-STIR / WHIR inner rounds on the compressed $\mu_{2^{15}}$ domain while preserving $\mathbb{F}_p$-native Round-0 NTTs.
3. **Milestone 3 — Binary Extension & Rust Implementation**: Port the power-arc commitment to binary-tower fields (e.g., degree-6 extension $2^{384}$ for `leanVM`) and publish a vectorized Rust reference prover/verifier with end-to-end benchmarks.

## Citation

```bibtex
@misc{Dong2026ArcheFold,
  author       = {Stella Tingjin Dong},
  title        = {{ArcheFold}: Escaping the Weil-6 Obstruction via Contiguous Power-Arc Folded Reed--Solomon Commitments over KoalaBear $\mathbb{F}_{p^{12}}$},
  howpublished = {Cryptology ePrint Archive, Paper 2026/XXXX (pending)},
  year         = {2026},
  url          = {https://github.com/arche-research/arche-fold}
}
```

## License

Dual-licensed under **[Apache-2.0](LICENSE-APACHE)** OR **[MIT](LICENSE-MIT)** at your option. Released as a patent-free public good for the Ethereum and formal-verification research communities.
