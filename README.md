# ArcheFold (`Arche-ArcFRS-KB12`)

**Family:** `ARCHE` (*ἀρχή*)  
**Academic Brand:** `ArcheFold` (`ArcheFold-64` / `ArcheFold-128`)  
**Machine-Readable Spec Code:** `Arche-ArcFRS-KB12` (`Arche-ArcFRS-KB12-m64` / `Arche-ArcFRS-KB12-m128`)  
**Author:** Stella Tingjin Dong (`Independent Researcher`)  
**License:** Dual-licensed under `Apache-2.0 OR MIT` (patent-free public good)  
**Toolchain:** Lean 4 (`leanprover/lean4:v4.36.0`), depending strictly on public upstream [`Verified-zkEVM/ArkLib`](https://github.com/Verified-zkEVM/ArkLib) (`151fd2944b7b7948d73e6d06cc738db5a5660aa0`)

## Overview & Academic Scope

`ArcheFold` (`Arche-ArcFRS-KB12`) is a machine-checked Lean 4 formalization and engineering Pareto specification that combines three concrete components for Round-0 proximity testing over the KoalaBear prime field ($p = 2^{31} - 2^{24} + 1 = 2,130,706,433$):

1. **Guruswami–Rudra / Guruswami–Wang Contiguous Power-Arc Folded Reed–Solomon Codes** over a full-order $2^{21}$ root of unity $\omega \in \mathbb{F}_p^\times$ ($k = 2^{20}, N = 2^{21}, \rho = 1/2$), avoiding multiplicative-coset periodic collisions;
2. **Degree-12 Extension Challenge Field $\mathbb{F}_{p^{12}}$ (`KB12`)**, expanding the single-round $2^{-128}$ error budget to $\lfloor p^{12}/2^{128} \rfloor > 2^{243} > 2^{26} p^7$ and submerging all proper subfields strictly below $2^{-57}$ of the budget (escaping the sub-quadratic death zone of the sextic `KB6` baseline);
3. **Explicit Round-0 Scope & Multi-Round Bridge Boundary**: Formalizes the Round-0 contiguous-arc proximity core and documents the exact algebraic trade-off for multi-round deployment (antipodal arc-preserving radix-2 folding on $\{A_j, -A_j\}$ vs. multi-round quotient/re-evaluation bridging), avoiding unsound single-arc $m_0$-to-$1$ degree-reduction claims.

## Formalized Modules

- **`Arche/Profile/KoalaBear.lean`** (`Arche.Profile.KoalaBear`): Public base field $\mathbb{F}_p$, sextic extension $\mathbb{F}_{p^6}$ (`KB6`), and size-$2^{18}$ multiplicative NTT domain built directly on `CompPoly`.
- **`Arche/ArcFRS/KoalaBear12.lean`** (`Arche.ArcFRS.KoalaBear12`):
  - Full-order $2^{21}$ contiguous power-arc non-collision and constant intra-arc ratio $\omega$ (`koalaArcOmega_pow_injective_on_message`, `contiguous_arc_noncollision_and_ratio`), contrasted with multiplicative-coset periodic diagonal collapse (`coset_folding_diagonal_collision`);
  - Constructive linear-algebraic FRS interpolation solution-space bound (`homSubmodule_finrank_and_pivots_le`, `folded_rs_interp_subspace_dim_le`) via minimal trailing degree and upper-triangular coefficient recurrence;
  - `KB6` sub-quadratic death-zone contrast vs. `KB12` budget escape and proper-subfield submersion (`koala_ext6_subquadratic_death_zone`, `koala_ext12_budget_escape`, `koala_ext12_proper_subfields_submerged`);
  - Pure-kernel dual-tier 128-query soundness certification (`tier1_m64_kernel_certification`, `tier2_m128_and_100plus_kernel_certification`).
- **`Arche/Obstructions/Weil6.lean`** (`Arche.Obstructions.Weil6`):
  - $(6L) \times (t+1)$ affine-linear 6-block Weil-restriction Hankel matrix (`weilSixBlockHankel`) with entrywise total degree $\le 1$ (`weilSixBlockHankel_totalDegree_le_one`);
  - Right-kernel annihilation of base-field error locators on the $2^{18}$ KoalaBear NTT domain (`koala_weilSixBlockHankel_eval_mulVec_eq_zero_of_badMark`);
  - Exact Frobenius fixed-point collapse ($\gamma^{p^2} = \gamma$ on $\mathbb{F}_{p^2}$, $\gamma^{p^3} = \gamma$ on $\mathbb{F}_{p^3}$), multiplicative closure, and subfield rank reduction (`weilSixBlock_subfield_rank_reduction`: $\operatorname{rank} \le 2L$ on $\mathbb{F}_{p^2}$, $\operatorname{rank} \le 3L$ on $\mathbb{F}_{p^3}$).
- **`Arche/AxiomAudit.lean`**: Unified `#print axioms` audit covering all flagship theorems across `Arche.ArcFRS.KoalaBear12` and `Arche.Obstructions.Weil6`.

## Honest Round-0 Bandwidth Pareto Ledger ($N = 2^{21}, k = 2^{20}, \rho = 1/2$)

To ensure an apples-to-apples comparison, we report **two** `KB6` ($\mathbb{F}_{p^6}$) 8-way interleaved baselines ($N_{\text{col}} = 2^{18}$, $576\text{ B}$ Merkle path per query):
- **Extension-field oracle baseline (72.5b Toy)**: $8 \times 24\text{ B} = 192\text{ B}$ leaf ($768\text{ B/query}$), $q_{128} = 226 \implies \mathbf{173.57\text{ KB}}$ ($169.50\text{ KiB}$).
- **Base-field oracle baseline (same `4 B/symbol` leaf pricing as `ArcheFold`)**: $8 \times 4\text{ B} = 32\text{ B}$ leaf ($608\text{ B/query}$), giving **$142.88\text{ KB}$** at `69.86b` ($q_{128} = 235$), **$141.06\text{ KB}$** at the `bo8` ceiling `70.83b` ($q_{128} = 232$), and **$137.41\text{ KB}$** at hypothetical `72.50b` ($q_{128} = 226$).

Full specification and boundary caveats are documented in [`docs/SPEC_AND_BANDWIDTH.md`](docs/SPEC_AND_BANDWIDTH.md).

| Profile / $m_0$ | $s^*$ | Exact $\delta_{\text{FRS}}$ | $B_{128}$ (raw / $\varepsilon=2^{-10}$) | $q_{128}$ (raw / $\varepsilon$) | Leaf (`4*m_0`) | Merkle Path | Proof KB (KiB) | Net vs. `KB6` Ext (`173.57 KB`) / Base `bo8` (`141.06 KB`) |
| :--- | ---: | :--- | :--- | :---: | ---: | ---: | :--- | :--- |
| $m_0 = 16$ | 3 | `9/28` | 71.61b / 71.34b | 229 / 230 | 64 B | 544 B ($d=17$) | 139.23 KB (135.97 KiB) | -34.34 KB / -1.82 KB |
| $m_0 = 32$ | 4 | `52/145` | 82.02b / 81.74b | 200 / 201 | 128 B | 512 B ($d=16$) | 128.00 KB (125.00 KiB) | -45.57 KB / -13.06 KB |
| **`ArcheFold-64`** (`-m64`) | **6** | **`162/413`** | **91.96b / 91.67b** | **179 / 179** | **256 B** | **480 B ($d=15$)** | **131.74 KB (128.66 KiB)** | **-41.82 KB / -9.31 KB (-6.6%)** |
| **`ArcheFold-128`** (`-m128`) | **10** | **`50/119`** | **100.65b / 100.33b** | **163 / 164** | **512 B** | **448 B ($d=14$)** | **156.48 KB (152.81 KiB)** | **-17.09 KB / +15.42 KB (+10.9%)** |
| $m_0 = 256$ *(crossover)* | 14 | `322/729` | 107.63b / 107.31b | 153 / 153 | 1024 B | 416 B ($d=13$) | 220.32 KB (215.16 KiB) | +46.75 KB / +79.26 KB |
| $m_0 = 512$ *(bloat)* | 21 | `413/902` | 113.06b / 112.73b | 145 / 146 | 2048 B | 384 B ($d=12$) | 352.64 KB (344.38 KiB) | +179.07 KB / +211.58 KB |

**Key Boundary Caveats:**
- **Apples-to-Apples Base-Field Verdict**: Even under strict base-field (`4 B/symbol`) leaf pricing for `KB6`, `ArcheFold-64` (`131.74 KB`) beats all three `KB6` baselines (`-9.31 KB` vs. `70.83b` `bo8` ceiling; `-5.66 KB` vs. hypothetical `72.50b`) while jumping $+21.1\text{ bits}$ to `91.96b`. `ArcheFold-128` (`156.48 KB`) trades $+15.42\text{ KB}$ (`+10.9%`) over the base-field `bo8` ceiling to break `100.65b` (`+29.8 bits`).
- **Leaf-Bloat Crossover ($m_0 \ge 256$)**: Increasing $m_0$ from $128 \to 256$ adds $+512\text{ B/query}$ of leaf payload while saving only $32\text{ B}$ of Merkle path and $10$ queries, inflating proof size to `220.32 KB`.
- **Multi-Round Algebraic Boundary**: Because contiguous arcs are not multiplicative cosets of $\mu_{m_0}$, opening a single arc $A_j$ does not locally compute a degree-$< 2^{20}/m_0$ folded polynomial. Multi-round extensions require either antipodal arc-preserving radix-2 folding on $\{A_j, -A_j\}$ (preserving contiguous-arc structure across rounds) or an explicit multi-round arc-to-subgroup bridge (left as an open design frontier beyond this Round-0 formalization).

## Reproducibility & Axiom Verification

```bash
# 1. Build all Lean 4 modules cleanly
lake build

# 2. Verify transitive axioms of all flagship theorems
lake env lean Arche/AxiomAudit.lean
```

All formalized theorems compile completely with no gaps, no custom axioms, and no compiler-trusted reflection — depending strictly on the standard Lean 4 / Mathlib axioms `{propext, Classical.choice, Quot.sound}`.

## Public-Good License

This work is released as a patent-free public good, dual-licensed under either:

- **Apache License, Version 2.0** ([`LICENSE-APACHE`](LICENSE-APACHE))
- **MIT License** ([`LICENSE-MIT`](LICENSE-MIT))

at your option.
