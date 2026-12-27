# ArcheFold: Machine-Verified Folded Reed–Solomon Proximity Gaps

**Sub-Quadratic F<sub>p<sup>6</sup></sub> Subfield Obstructions, Unconditional Contiguous Power-Arc Correlated Agreement over F<sub>p<sup>12</sup></sub>, and Adaptive Multi-Round Soundness**

[`Arche-ArcFRS-KB12 (v1.3.0)`](docs/SPEC_AND_BANDWIDTH.md) · [`Lean 4 v4.36.0`](lean-toolchain) · [`ArkLib @ 151fd294`](lakefile.toml) · [`136/136 Audited Theorems (21 Zero-Axiom)`](Arche/AxiomAudit.lean) · [`0 sorry · 0 admit · 0 native_decide · 0 warnings`](Arche/AxiomAudit.lean) · [`autoImplicit = false`](lakefile.toml) · [`Apache-2.0 OR MIT`](LICENSE-APACHE) · [`DOI: 10.5281/zenodo.25282850`](https://doi.org/10.5281/zenodo.25282850)

> **Arche Research:** [arche-research.org](https://arche-research.org) · **Enterprise Licensing, Custom Formal Verification & PQ Migration:** [arche-research.org/#engage](https://arche-research.org/#engage) · [`enterprise@arche-research.org`](mailto:enterprise@arche-research.org) · **Grants:** [`grants@arche-research.org`](mailto:grants@arche-research.org)

**ArcheFold** (**`Series I · 01`** of [`Arche`](https://github.com/arche-research)) is a machine-verified Lean 4.36.0 formalization (**`136/136` audited `theorem`s** — including **`21` pure-`Init` zero-axiom `[]` theorems** and **`22` `[propext]`-only theorems** — `280` public / **`462` total theorems**, **`14,418` LOC** [`~0.75 MB`] across `14` `.lean` files over `ArkLib`, paired with a **`5,284`-LOC** zero-dependency `#![no_std]` `#![forbid(unsafe_code)]` Rust reference and benchmark crate [`19/19` fail-closed tests: `2` `merkle.rs` 1-hot unit + `17` integration suites] and three exact-integer Python verifiers [`2,255` LOC]) characterizing fixed-field subfield and proof-template obstructions (Weil-6 Hankel rank collapse, Order-2 `bo8` `70.8312b` & Order-3 `72.00b` limits, binary `BF64.Ext3` saturation, exact `708,012 / 708,013` unsheared Guruswami–Sudan integer multiplicity dichotomy, pure-`Init` `0`-axiom Farkas LP feasibility of `GradedShear` at `64.39b` paired with universal `0`-axiom homogenized SoS refutation at `64.40b`, general-`s` multiplicative-coset shift-operator isomorphism `dim ker L_{s,ζ} = (s-1)(k/m₀)`, and binomial rational-pencil fiber bounds), proving uncut global decoupled `(m₀, s)` elementary single-Cramer phase ceilings across all `m₀ = 2^e | 2^{21}` (`1 ≤ e ≤ 20`), all `1 ≤ s ≤ 2^e`, and all `t ≥ t_min` (`F_{p^6} ≤ 93.85b < F_{p^7} ≤ 111.45b < F_{p^8} ≤ 116.13b < F_{p^9} ≤ 118.17b < F_{p^{12}} ≤ 122.32b`), proving unconditional **single-challenge `ℓ`-word curve Mutual Correlated Agreement** (`∑_{m<ℓ} Z^m u_m`, `ℓ ≥ 2`) via bordered `k × k` single-Cramer elimination (`< 2⁻³⁰⁹` at `m₀ = 16`, `< 2⁻³⁰⁶` at `m₀ = 32`, **`< 2⁻²⁹⁹`** at `91.96b` / `< 2⁻²⁸³` for single-challenge `ℓ = 65,536`, **`< 2⁻²⁸⁴`** at `100.64b`, **`< 2⁻²⁶⁴`** at `107.62b`, **`< 2⁻²³²`** at `113.02b`, **`< 2⁻¹⁷⁸`** at **`117.14b`**, and decoupled wide-leaf **`< 2⁻¹⁵¹`** at **`120.92b`** & **`< 2⁻¹³⁸`** at **`122.32b`**), and closing **real-adversary adaptive `r`-round Route (ii) constant-width (`m_i ≡ m₀`) strided-arc IOP soundness** (with inter-round consistency checks `E_i`, internal strided distance transfer, zero-oracle attack rejection, concrete early-stopping chains `r ∈ {8, 9}` for `AF-64` and `r ∈ {4, 5}` for `Decoupled 32768` at inner `s = 16`, and end-to-end `AffineLineMCA` + `AdaptiveStridedIOP` capstone binding over concrete Mathlib `AdjoinRoot` towers `KoalaFp12` / `KoalaFp9`) alongside **three-regime exact-rational Doob/Ville Fiat–Shamir grinding bounds at `Q_FS = 2⁶⁴`** (`koala_kb12_multi_round_fiat_shamir_budget`, `concrete_koalaFp12_multi_round_fiat_shamir_instantiation`) directly inside the `0 Real` Lean 4.36.0 kernel. It is **information-theoretically sound**, resolving the **Ethereum Foundation Proximity Prize** bottleneck (`ρ = 1/2`, `ε* = 2⁻¹²⁸`, `t = 128`) and **surpassing both upstream Ethereum Foundation Proximity Prize fixed-field upper-bound benchmarks (`106.24b` `[ArkLib, ABF26, DKTZ26]` and `116.13b` `[ArkLib, ABF26]`) directly inside the Lean 4.36.0 kernel**.

### Headline Impact (`Legacy EF Baseline → ArcheFold v1.3.0`)

| Metric | Legacy Fixed-Field Baseline | **`ArcheFold` (`v1.3.0`)** | Structural Gain |
| :--- | :--- | :--- | :--- |
| **Certified Soundness** (`ρ = 1/2, t = 128`) | `71.01b` Dec 25 5-coord (`bo8` stalled `70.64b` `< 70.8312b`) / `64.64b` Dec 25 binary (`GradedShear` `64.39b` cap, `64.40b` UNSAT) | **`82.01b`** (`32`) · **`91.96b`** (`64`) · **`100.64b`** (`128`) · **`107.62b`** (`256`) · **`117.14b`** (`1024`) · **`122.32b`** (decoupled) | **Kernel-verified `ℓ`-word MCA + real-adversary `r`-round IOP clears BOTH upstream `106.24b` & `116.13b` fixed-field walls (`[ArkLib, ABF26, DKTZ26]`)** |
| **Formal Proof Footprint** | `412,482 LOC` (`727` mod., `26.07 MB` at `71.01b`; `635,575 LOC` Ord-2 peak at `70.64b`; `108,350 LOC` `bo8` core) | **`1,910 LOC` core / `6,270 LOC` ArcFRS+MCA** (`14,418` full repo [`~0.75 MB`] · `136/136` audited thms [`21` zero-axiom `[]`] · `462` total thms) | **`28.6×` repo (`34.7×` bytes; `44.1×` vs Ord-2 peak) / `57×` core algebraic co-design transition (fixed F<sub>p<sup>6</sup></sub> vs. contiguous-arc F<sub>p<sup>12</sup></sub>, not a fixed-field F<sub>p<sup>6</sup></sub> drop-in) · `0` paper-only claims · `21` pure-`Init` `0`-axiom certs** |
| **Unconditional `ℓ`-Word MCA & Multi-Round IOP** | No unconditional `ℓ`-word MCA or adaptive multi-round IOP above `71.01b` on F<sub>p<sup>6</sup></sub> (`Weil-6` `74.88b`/`86.79b`, arc cap `≤ 93.85b`, upstream wall `116.13b`) | **`< 2⁻²⁹⁹`** (`64`, `ℓ=65536`: `< 2⁻²⁸³`) · **`< 2⁻²⁸⁴`** (`128`) · **`< 2⁻¹³⁸`** (`32768`); `r=8/9` `AF-64` `< 2⁻²⁹⁸` + 3-regime `Q_FS = 2⁶⁴` Ville | **`+10b` to `+171b` MCA margin; `q = 179` (Int) / `240` (`20b` PoW) / `245` (`16b` PoW) / `268` (`0`-PoW) `< 2⁻¹²⁷` @ `Q_FS = 2⁶⁴`** |
| **Round-0 & Multi-Round Bandwidth** | Unpruned: `173.57 KB` ext / `141.06 KB` base (`4,408` R16p) · Cap `d*=8`: `123.90 KB` ext / **`89.86 KB`** base (**`2,807`** R16p) | **R0 Dedup:** `84.99 KB` (`AF-32`), **`94.11 KB` wc / `86.05 KB` emp** (`AF-64`, `4.06 ms`, `2,091` p) · **E2E (Int-128 / `20b`-PoW):** **`926.26 / 1,164.08 KB`** (`Fp9`) & **`981.69 / 1,229.88 KB`** (`Fp12`) Rte (i); **Const-`m₀` Rte (ii) (`0` ext. list bounds):** `3,266.27 / 4,181.77 KB` (`Fp9`) & `4,263.14 / 5,459.72 KB` (`Fp12`) | **R0 `AF-64` dedup `-32.2%` M3 Max verify time, `-34.7%` bytes & `-38.5%` perms vs unpruned (`-20.8%` wc R16p vs `bo8`)** |

### Orthogonal Verification Topology & Crypto-Agility (`Arche` Series I)

<p align="center">
  <a href="https://arche-research.org/#trilogy">
    <img src="https://raw.githubusercontent.com/arche-research/.github/main/assets/arche-trilogy-architecture.svg" alt="Arche Series I Orthogonal Verification Topology and Heterogeneous Crypto-Agility" width="100%" />
  </a>
</p>

| ID | Project | Orthogonal Domain | Mathematical Foundation & Cross-Artifact Bridge |
| :--- | :--- | :--- | :--- |
| **`I-01`** | **[`ArcheFold`](https://github.com/arche-research/arche-fold)** *(this repo, `v1.3.0`)* | **Information-Theoretic Code-Based IOPP (`Folded-RS`)** | KoalaBear F<sub>p<sup>12</sup></sub> / F<sub>p<sup>9</sup></sub> contiguous-arc `ℓ`-word curve MCA, real-adversary `r`-round IOP + 3-regime Ville grinding, uncut global ceilings & pure-`Init` `0`-axiom kernel (`14,418` Lean LOC, `136/136` audited thms [`21` zero-axiom] / `462` total, `5,284` Rust LOC [`19/19` tests], `2,255` Python LOC, MCA up to `122.32b`; ↔ bridged to `I-02` via `Northstar`) |
| **`I-02`** | [`ArcheLat`](https://github.com/arche-research/arche-lat) (`v1.2.0`) | Cyclotomic Lattice Folding & Verifiable FHE | Cyclotomic R<sub>q</sub> = ℤ<sub>q</sub>[X]/(X<sup>d</sup>+1), tight spectral challenges (`4.13×`), discrete-PMF Rényi-2 blinding & `Northstar` F<sub>p<sup>12</sup></sub> bridge (`21,275` Lean LOC [`15` files, `165/165` audited (`28` `[]`)], `9,287` Rust LOC, `1,756` Python LOC; DOI: `10.5281/zenodo.25626189`) |
| **`I-03`** | [`ArcheFN`](https://github.com/arche-research/arche-fn) (`v1.2.0`) | Draft NIST FIPS 206 Zero-Float Signatures (`FN-DSA`) | Zero-float `Q64.64` NTRU fixed-point signing & `#![no_std]` CT engine (`22,505` Lean LOC [`15` files, `344/344` audited (`63` `[]`)], `12,525` Rust LOC, `3,402` Python LOC; DOI: `10.5281/zenodo.25626219`) |

> **Architecture Note — Homologous Verification Kernel, Heterogeneous Crypto-Agility:** Across the sealed **`58,198` Lean 4.36.0 LOC (`44` `.lean` files), `645` audited theorems (`645/645` audited / `1,842` total theorems & lemmas), `112` bare-kernel `[]` theorems, `27,096` `#![no_std]` Rust LOC, and `7,413` zero-float Python LOC** of Series I, all three artifacts share one Lean 4.36.0 bare-kernel verification substrate while decoupling hardness assumptions. In the **Nominal Performance Regime** (`Lattice + Code-Based IOPP`), `ArcheFN` + `ArcheLat` + `ArcheFold` maximize bandwidth and latency efficiency. In a **Minimal-Assumption Regime** (`Lattice-Free: Code + Hash`), because **`ArcheFold` itself is information-theoretically sound—assuming neither lattices nor hashes in its core proof** (symmetric hashing enters only via Merkle/Fiat–Shamir SNARK compilation)—systems can decouple `ArcheLat` and `ArcheFN` while retaining the same Lean 4 trust base and pairing `ArcheFold` with stateless hash-based signatures (NIST FIPS 205 / SLH-DSA).

## Verification Discipline & Trusted Computing Base

Every theorem in this repository is checked directly by the Lean 4 kernel under strict verification standards:

- **Minimal Kernel Trust Base (`0 sorry`, `0 admit`, `0` custom axioms, 100% `theorem` audit):** All `136/136` declarations audited in [`Arche/AxiomAudit.lean`](Arche/AxiomAudit.lean) are genuine `theorem`s (`280` public / `462` total theorems across `14` `.lean` files) stratified cleanly across our three-layer Formalized Soundness Basis:
  - **`21` pure-`Init` zero-axiom (`[]`) theorems** (`does not depend on any axioms`, `0` imports): `6` lazy `u64`/`u128` width-lifting & wraparound certificates (`Arche/Profile/TowerWidthBounds.lean`) + `15` quotient-lifted Bézout/Rabin tower irreducibility, Farkas dual infeasibility, and deduplicated Merkle full-oracle cap certificates (`Arche/Cert/ZeroAxiomKernel.lean`);
  - **`22` `[propext]`-only theorems** (`0` `Classical.choice`, `0` `Quot.sound`): all `7/7` uncut global decoupled `(m₀, s)` phase-ceiling and universal `t ≥ t_min` monotonicity theorems (`Arche/Obstructions/DecoupledPhaseDiagram.lean`), `10` MCA slot-error numerator bounds (`Arche/ArcFRS/AffineLineMCA.lean`), and `5` arithmetic & phase-budget theorems (`Arche/ArcFRS/KoalaBear12.lean`);
  - **`93` classical theorems** strictly within `{propext, Classical.choice, Quot.sound}` (`Arche/ArcFRS/*`, `Arche/Obstructions/{Weil6,FixedFieldBounds}`, and `Arche/Protocol/MultiRoundSoundness.lean`).
- **Zero `native_decide` and Zero Floating-Point / Real Arithmetic:** No `Lean.ofReduceBool` compiler-evaluation escape hatches and `0` `Float`/`Real`/`ENNReal`/`MeasureTheory` imports. All centibit soundness radii (`71.61b` to `122.32b`), uncut global decoupled phase ceilings, exact `708,012 / 708,013` unsheared Guruswami–Sudan integer multiplicity dichotomy bounds, Farkas LP primal/dual cone certificates (`GradedShear` `64.39b`), bordered single-Cramer MCA error bounds (`< 2⁻³⁰⁹` to `< 2⁻¹³⁸`), real-adversary `r`-round IOP soundness bounds, and multi-stage Doob/Ville optional-stopping bounds are discharged by exact integer and rational kernel reduction.
- **Strict Compiler & Zero-Drift Ledger Hygiene:** Built with `autoImplicit = false` ([`lakefile.toml`](lakefile.toml)), verified warning-free under `lake build Arche.AxiomAudit && lake env lean -DwarningAsError=true Arche/AxiomAudit.lean` (`0` errors, `0` warnings across all `14` `.lean` files; `Arche.lean` excludes `Arche.AxiomAudit` for clean library imports), configured with `allowNonModules = true` so proof terms remain intact for transitive `#print axioms` auditing, and paired with [`scripts/verify_pareto_ledger.py`](scripts/verify_pareto_ledger.py) (`1,291` LOC), [`scripts/verify_decoupled_frontier_unsat.py`](scripts/verify_decoupled_frontier_unsat.py) (`288` LOC), and [`scripts/audit_theorem_hypotheses.py`](scripts/audit_theorem_hypotheses.py) (`676` LOC, including `4/4` deterministic in-memory `inject_sabotage_positive_control` sabotage families).
- **Minimal Pinned Dependency Surface & Honest Scope Boundaries:** Single pinned upstream dependency (`Verified-zkEVM/ArkLib` at commit `151fd294`, pulling Mathlib4 `fc4f59e577` transitively), with zero external SMT solvers, computer-algebra systems, or FFI sidecars; plus two standalone zero-import (`Imports: []`, `Axioms: []`) Lean 4 `Init` certificate kernels. Upstream Hasse-derivative jet reductions are proved analytically in the companion manuscript, pure-`Init` Rabin certificates are bridged directly to Mathlib `AdjoinRoot` `[Field]` & `Fintype.card` instances in `KoalaBear12.lean` (`+9` theorems), benchmark `Poseidon2Koala` in `rust/archefold-bench` uses deterministic SplitMix64 round constants (`d_i = i + 1`), and mechanized Lean↔Rust AST/MIR equivalence is explicitly scoped to **Milestone M3 (Aeneas)** (no constant-time side-channel claims are made for public-coin IOPP verification).
- **Bordered Single-Cramer Proof Architecture (`28.6×` Repo [`34.7×` Bytes; `44.1×` vs. Order-2 Peak] / `57×` Core Algebraic Co-Design Transition):** Proves unconditional single-challenge `ℓ`-word curve correlated agreement via bordered `k × k` single-Cramer elimination over `F[Z] ↪ RatFunc(F)` (eliminating the factor `s` from the discrepancy degree `k D_Q + (ℓ − 1)`), without external list-size conjectures, Hensel lifting, or Puiseux series (`1,910` LOC core / `6,270` LOC ArcFRS+MCA / `14,418` LOC [`~0.75 MB`, `750,994 B` net] full repo vs. `412,482` LOC [`727` modules, `26.07 MB`] Dec 25 `71.01b` 5-coord frontier and `635,575` LOC [`894` files, `34.64 MB`] Dec 24 `70.64b` Order-2 peak, reflecting an algebraic co-design transition across fixed F<sub>p<sup>6</sup></sub> vs. contiguous-arc F<sub>p<sup>12</sup></sub> constraints rather than an apples-to-apples fixed-field F<sub>p<sup>6</sup></sub> drop-in).

## Quickstart & Independent Audit

Requires `elan`, which automatically selects `leanprover/lean4:v4.36.0` from [`lean-toolchain`](lean-toolchain):

```bash
git clone https://github.com/arche-research/arche-fold.git
cd arche-fold
# Optional: lake exe cache get   # fetch prebuilt Mathlib/ArkLib oleans
lake build && lake build Arche.AxiomAudit
lake env lean -DwarningAsError=true Arche/AxiomAudit.lean

# Zero-dependency exact integer/rational verifiers & hypothesis audit (2,255 LOC)
python3 -B scripts/verify_pareto_ledger.py
python3 -B scripts/verify_decoupled_frontier_unsat.py
python3 -B scripts/audit_theorem_hypotheses.py

# Zero-dependency #![no_std] Rust reference & release hardware benchmarks (5,284 LOC, 19/19 tests: 2 Merkle unit + 17 integration suites)
(cd rust/archefold-bench && RUSTFLAGS="-D warnings" cargo test --offline --release -- --nocapture --test-threads=1)
```

[`Arche/AxiomAudit.lean`](Arche/AxiomAudit.lean) executes `#print axioms` across all `136` audited theorems (`21` pure zero-axiom `[]`, `22` `[propext]`-only, `93` `{propext, Classical.choice, Quot.sound}` — zero `sorryAx`, zero custom axioms, zero `Lean.ofReduceBool` / `native_decide`).

<details>
<summary>Axiom stratification summary of <code>lake env lean -DwarningAsError=true Arche/AxiomAudit.lean</code> (136/136 theorems, exit 0)</summary>

```text
Total audited theorems in Arche/AxiomAudit.lean: 136 (unique: 136, 0 non-theorems, 0 warnings)
  - 21 theorems: does not depend on any axioms  (pure Lean 4.36.0 Init, 0 imports: TowerWidthBounds 6, ZeroAxiomKernel 15)
  - 22 theorems: depends on axioms: [propext]   (DecoupledPhaseDiagram 7/7, AffineLineMCA 10, KoalaBear12 5)
  - 93 theorems: depends on axioms: [propext, Classical.choice, Quot.sound]
                 (AffineLineMCA 19, KoalaBear12 23, MultiRoundSoundness 21, ParametricLinearAlg 7, FixedFieldBounds 7, Weil6 7, ListDecoding 5, ShiftOperatorGeneralS 4)
  -  0 theorems: sorryAx / Lean.ofReduceBool / Lean.trustCompiler / custom axioms
```

</details>

## Quantitative Benchmarks (Bilateral Round-0 & Multi-Round End-to-End Ledgers)

Comparison on KoalaBear (`p = 2³¹ − 2²⁴ + 1`, `k = 2²⁰`, `N_tot = 2²¹`, `ρ = 1/2`, flagship tower F<sub>p<sup>12</sup></sub> ≅ F<sub>p</sub>[u]/(u<sup>4</sup>−3)[v]/(v<sup>3</sup>−v−4) [`54` Karatsuba F<sub>p</sub>-muls] and companion 36-byte F<sub>p<sup>9</sup></sub> ≅ F<sub>p</sub>[u]/(u<sup>3</sup>−u−4)[v]/(v<sup>3</sup>−uv−2) [`6 × 6 = 36` F<sub>p</sub>-muls, `-33.3%`, `1.41×` faster on Apple M3 Max], target `ε* = 2⁻¹²⁸`, `t = 128` queries; see [`docs/SPEC_AND_BANDWIDTH.md`](docs/SPEC_AND_BANDWIDTH.md) for the exact piecewise bilateral cap-pruning and deduplicated multi-proof accounting model):

| Metric | KB6 Base (`bo8` Cap) | ArcheFold-32 (`m₀ = 32, s* = 4`) | ArcheFold-64 (`m₀ = 64, s* = 6`) | ArcheFold-128 (`m₀ = 128, s* = 10`) | Wide-Arc & Decoupled (`256 / 1024 / 32768`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Soundness** (`t = 128`) | `70.83b` *(`bo8` stalled `70.64b`; Dec 25 5-coord `71.01b`)* | **`82.01b`** (`200q`, `H=16`) | **`91.96b`** (`179q`, `H=15`) | **`100.64b`** (`163q`, `H=14`) | **`107.62b`** (`256`) · **`117.14b`** (`1024`) · **`122.32b`** (`32768`) |
| **`ℓ`-Word Curve MCA (Lean 4)** | Fixed F<sub>p<sup>6</sup></sub> (`bo8` cap `70.8312b`; 5-coord `71.01b`; no `ℓ`-word MCA / `r`-round IOP `> 71.01b`, arc cap `≤ 93.85b`) | **`< 2⁻³⁰⁶` slot** (`+178b`) | **`< 2⁻²⁹⁹` slot** *(`< 2⁻²⁶⁹` blk; `ℓ=65536`: `< 2⁻²⁸³`)* | **`< 2⁻²⁸⁴` slot** *(`< 2⁻²²¹` blk; `ℓ=256`: `< 2⁻²⁷⁶`)* | **`< 2⁻²⁶⁴`** (`256`) · **`< 2⁻¹⁷⁸`** (`1024`) · **`< 2⁻¹³⁸`** (`32768`) |
| **Unpruned Round-0 Size** (`d_cap = 0`) | `141.06 KB` *(ext: `173.57 KB`)* | **`128.00 KB`** (`-9.3%` / `-26.3%` ext) | **`131.74 KB`** (`-6.6%` / `-24.1%` ext) | `156.48 KB` (`-9.8%` ext) | `220.32 KB` (`256`) · `622.72 KB` (`1024`) |
| **Cap / Dedup Round-0 Size** (`d_cap = 7 / 8 / dedup-6`) | `93.18 /` **`89.86 KB`** *(ext: `127.04 / 123.90 KB`)* | **`87.30 / 84.99 KB`** *(`-2.85% at d=7` / `-5.4% at d*=8` vs `89.86 KB`)* | **`95.74 / 94.11 KB` wc** *(**`86.05 KB` M3 Max emp**, `-34.7%`)* | `124.06 / 122.94 KB` | `189.34 KB` (`256`) · `595.07 KB` (`1024`) · **`8,388.61 KB`** (`32768` cap) |
| **Unpruned Rate-16 Perms** (`64 B`) | `4,408` (`4,176` path) | **`3,600`** (`-18.3%`) | **`3,401`** (`-22.8%`; `2,685` path `-35.7%`) | **`3,586`** (`-18.6%`; `2,282` path `-45.4%`) | `4,437` (`256`) · `10,500` (`1024`) |
| **Cap / Dedup Rate-16 Perms** (`d_cap = 7 / 8`) | `2,911 /` **`2,807`** (`d*=8`) | **`2,327 / 2,255`** (`-17.1% / -19.7%` vs `2,807`) | **`2,275 / 2,224` wc** *(**`2,091` emp**, `-38.5%`)* | **`2,572 / 2,537`** (`-8.4% / -9.6%` vs `2,807`) | `3,493 / 3,468` (`256`) · `9,647 / 9,635` (`1024`) |
| **Prover Internal Merkle Nodes** | `2¹⁸` (`262,144`) | **`2¹⁶`** (`4×` fewer) | **`2¹⁵`** (`8×` fewer) | **`2¹⁴`** (`16×` fewer) | **`2¹³`** (`32×` fewer) · **`2¹¹`** (`128×` fewer) |
| **Formal Proof Footprint** | `108,350 LOC` `bo8` core (`412,482` Dec 25 `71.01b`; `635,575` Ord-2 `70.64b`) | **`1,910 LOC` core / `14,418 LOC` repo** (`29×` / `44×` repo, `57×` core) | **`1,910 LOC` core / `14,418 LOC` repo** | **`1,910 LOC` core / `14,418 LOC` repo** | Same kernel-checked `folded_rs_curve_slot_mca_of_pred` + `r`-round IOP |

### End-to-End Multi-Round Proof Bandwidth Across `Q_FS = 2⁶⁴` Fiat–Shamir Regimes

| Protocol Architecture & Profile (`N_tot = 2²¹, k₀ = 2²⁰, d_cap = 6` wc dedup) | Rounds (`k_r`) | Tower | Int-128 / `20b`-PoW / `16b`-PoW (`q`) | Zero-PoW (`Q_FS = 2⁶⁴`, `q_192`) | Soundness & Assumption Basis |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **Round-0 Only: `AF-64`** (`H₀ = 15`) | R0 (`2²⁰`) | F<sub>p<sup>9</sup></sub> / F<sub>p<sup>12</sup></sub> | **`94.11 KB`** (`86.05 KB` emp) · `122.45 / 125.00 KB` | `136.45 KB` (`q_192 = 268`) | `q = (179, 240, 245, 268)`; unpaired `H₀ = 15` single-round commitment |
| **Route (i): Hybrid DEEP-OOD + Coset FRI** | `r = 9` (`2,048`) | **F<sub>p<sup>9</sup></sub> (`36 B`)** | **`926.26 / 1,164.08 / 1,184.56 KB`** | **`1,272.72 KB`** (`1,272,716 B`) | Unconditional R0 + external `L ≤ 2⁴⁰` `[KRSW23, Sri25, CZ25]`; Johnson inner FRI |
| **Route (i): Hybrid DEEP-OOD + Coset FRI** | `r = 9` (`2,048`) | F<sub>p<sup>12</sup></sub> (`48 B`) | **`981.69 / 1,229.88 / 1,251.23 KB`** | **`1,343.50 KB`** (`1,343,504 B`) | OOD collision `< 2⁻²⁷²`; Johnson inner FRI |
| **Route (ii) Const-`m₀`: `AF-64`** (`H₀ = 14` pair) | `r = 9` (`2,048`) | **F<sub>p<sup>9</sup></sub> / F<sub>p<sup>12</sup></sub>** | **`3,266.27 / 4,263.14 KB`** (Int) · **`4,181.77 / 5,459.72 KB`** (`20b` PoW) · `4,256.81 / 5,557.80 KB` (`16b` PoW) | **`4,572.03 / 5,969.79 KB`** | **100% Lean-mechanized `AdaptiveStridedIOP` (`0` external list conjectures)**; pre-paired `H₀ = 14` |
| **Route (ii) Const-`m₀`: `Fp9-4096`** | `r = 7` (`8,192`) | F<sub>p<sup>9</sup></sub> (`36 B`) | `42,025.02 / 43,597.90 / 43,728.97 KB` | `44,286.02 KB` | `118.17b` (`q = 139 / 187 / 191 / 208`), `0` external list conjectures |
| **Route (ii) Const-`m₀`: `Decoupled 32768`** | `r = 5` (`32,768`) | F<sub>p<sup>12</sup></sub> (`48 B`) | `57,148.48 / 57,148.49 / 57,148.49 KB` | `57,148.48 KB` | `122.32b` (`r ≥ 6` `UNSAT`); full-oracle ceiling (`+8 B` PoW nonce = `+0.01 KB` in PoW cols) |

> **Structural Width Lower Bound at Constant Rate `ρ = 1/2`:** Under the Folded-RS Guruswami–Wang radius bound `δ ≤ (s_i/(s_i+1))(1 − (m_i/(m_i − s_i + 1))ρ)`, inner leaf widths `m_i = 4` (`δ ≤ 0.25`, `53.12b`) and `m_i = 16` (`δ ≤ 9/28`, `71.61b`) cannot support `91.96b` (`δ* = 0.3922`) or `122.32b` (`δ* = 31/64`) at fixed rate `ρ = 1/2`; compressing Route (ii)'s inner leaf payload therefore requires either explicit rate reduction across inner rounds or Route (i)'s external list-decoding / OOD assumptions. Route (ii) `AF-64` uses pre-paired coset depth `H₀ = 14` (`512 B` antipodal arc pairs) to verify Round-0 → Round-1 strided folding, whereas Round-0 Only and Route (i) open unpaired `H₀ = 15` (`256 B`) arcs.

### KoalaBear Challenge-Field Phase Diagram (F<sub>p<sup>6</sup></sub> … F<sub>p<sup>12</sup></sub>)

| Challenge Field (Width) | Irreducible Tower & Inner Mul Cost | `2⁻¹²⁸` Budget `⌊\|F\|/2¹²⁸⌋` | Proper-Subfield Ratio | Uncut Global Elementary Ceiling & Kernel-Certified MCA |
| :--- | :--- | :---: | :---: | :--- |
| **F<sub>p<sup>6</sup></sub>** (`24 B`) | Sextic tower (`18` F<sub>p</sub>-muls) | `~2⁵⁷·⁹³` (`< p²/16.51`) | **`3.52e10×` over** (F<sub>p<sup>3</sup></sub> ∪ F<sub>p<sup>2</sup></sub>) | **`≤ 93.85b`** (`(16384, 4)`, `q_128=175`, `< 2⁻¹²⁸`); unfolded Weil-6 rank collapse (`74.88b` / `86.79b`) |
| **F<sub>p<sup>7</sup></sub>** (`28 B`) | `F_p[X]/(X⁷ − X − 7)` (`22–28` F<sub>p</sub>-muls) | `~2⁸⁸·⁹²` | **`< 2⁻⁵⁷·⁹³×`** (only F<sub>p</sub>) | **`≤ 111.45b`** (`(32768, 10)` `< 2⁻¹³⁰` & `(8192, 10)` `< 2⁻¹²⁸`, `q_128=148`); AF-64 `< 2⁻¹⁴⁴` |
| **F<sub>p<sup>8</sup></sub>** (`32 B`) | `F_p[u]/(u²−3)[v]/(v²−u)[w]/(w²−v)` (`27` muls, `41.16 ns`) | `~2¹¹⁹·⁹¹` (`< p⁴/16.51`) | **`16.51×` over** (unfolded F<sub>p<sup>4</sup></sub>) | **`≤ 116.13b`** `p⁸` cardinality-budget cap at `(4096, 15)` (`q_128=142`, `< 2⁻¹²⁹`; **below `116.13b` wall**) |
| **F<sub>p<sup>9</sup></sub>** (`36 B`) | `F_p[u]/(u³−u−4)[v]/(v³−uv−2)` (**`36` muls, `-33.3%`, `56.10 ns`**) | `~2¹⁵⁰·⁹⁰` (`> 2⁸⁸ p²`) | **`< 2⁻⁵⁷·⁹³×`** (F<sub>p<sup>3</sup></sub> ∪ F<sub>p</sub>) | **`≤ 118.17b`** at `(8192, 18)` (`< 2⁻¹⁴¹`) & `(4096, 19)` (`< 2⁻¹³⁵`), `q_128=139`; AF-64 `< 2⁻²⁰⁶` |
| **F<sub>p<sup>10</sup></sub> / F<sub>p<sup>11</sup></sub>** | Quintic-quadratic / prime-11 (`40 / 44 B`) | `~2¹⁸¹·⁸⁹ / ~2²¹²·⁸⁸` | `16.51×` (F<sub>p<sup>5</sup></sub>) / `< 2⁻⁵⁷·⁹³×` | **`≤ 119.54b`** at `(16384, 21)` (`< 2⁻¹⁵³`) / **`≤ 120.92b`** at `(8192, 27)` (`< 2⁻¹⁴⁴`) |
| **F<sub>p<sup>12</sup></sub>** (`48 B`) | `F_p[u]/(u⁴−3)[v]/(v³−v−4)` (`54` Karatsuba muls, `78.93 ns`) | `~2²⁴³·⁸⁶` (`> 2²⁶ p⁷`) | **`3.64e-18×`** (`< 2⁻⁵⁷·⁹³`) | **`≤ 122.32b`** elem. single-Cramer cap at `(32768, 32)` (`< 2⁻¹³⁸`, `q_128=134`); AF-64 `< 2⁻²⁹⁹`; `m₀ ≥ 65536 ≤ 116.80b` |

### Measured Hardware Benchmarks (`#![no_std]` Rust Reference Crate)

Single-threaded release timings measured on Apple M3 Max (`arm64`, `rustc 1.100.0`, `cargo test --offline --release -- --nocapture --test-threads=1`) from [`rust/archefold-bench/`](rust/archefold-bench/) (`5,284` `.rs` LOC [`3,390` `src/` + `1,894` `tests/`], `19/19` fail-closed tests [`2` `merkle.rs` 1-hot unit + `17` `parity_and_bench.rs` integration suites], `#![no_std]`, `#![forbid(unsafe_code)]`, `0` external crates, `0` floating-point ops; full methodology and Poseidon2 Merkle cap-pruned/deduplicated timings across all 5 full-scale `N_tot = 2²¹` profiles in [`docs/SPEC_AND_BANDWIDTH.md`](docs/SPEC_AND_BANDWIDTH.md#5-measured-no_std-rust-hardware-benchmarks-rustarchefold-bench)):

| Extension Tower | `F_p`-Muls | `mul` (`ns/op`) | `sq` (`ns/op`) | `inv` (`ns/op`) | Full `N_tot = 2²¹` (`8 MB`) `AF-64` Fold (R0 / `r=8` / `r=9`) & `N=2¹⁴` Micro-Pass |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **F<sub>p<sup>8</sup></sub>** (`u²−3, v²−u, w²−v`) | `27` | `41.16` | `45.18` | `365.83` | — *(`p⁸` cardinality budget caps Folded-RS MCA at `≤ 116.13b`)* |
| **F<sub>p<sup>9</sup></sub>** (`u³−u−4, v³−uv−2`) | **`36` (`-33.3%`)** | **`56.10`** | **`64.16`** | **`409.37`** | **`r=8: 88.90 ms (IQR 2.53) · r=9: 89.58 ms (IQR 2.35)`** (`2¹⁴`: `75.25–78.60 μs/pass`) |
| **F<sub>p<sup>12</sup></sub>** (`u⁴−3, v³−v−4`) | `54` | `78.93` | `70.85` | `500.41` | `r=8: 120.04 ms (IQR 2.47) · r=9: 117.61 ms (IQR 1.38)` (`2¹⁴`: `83.75–85.40 μs/pass`) |
| **Ratio F<sub>p<sup>12</sup></sub> / F<sub>p<sup>9</sup></sub>** | `1.50×` | **`1.41×`** | **`1.10×`** | **`1.22×`** | **`1.35×` (`r=8` full `2²¹`, warmed 15-run medians)** · Full `H=15` `AF-64` dedup verify: **`4.06 ms` (`4,060 μs`), `86.05 KB` (`-34.7%`), `2,091` p (`-38.5%`)** |

### Three-Tier Obstruction Taxonomy

| Barrier Tier | Profile A (KoalaBear F<sub>p<sup>6</sup></sub> IRS) | Profile B (Binary `BF64.Ext3` IRS) | ArcheFold (`Arche-ArcFRS-KB12`) |
| :--- | :--- | :--- | :--- |
| **Tier I — Proof-Template Ceilings** *(100% Lean 4 kernel-verified)* | Order-2 `bo8` cap **`70.8312b`** (`small7000` `0` surplus at Dec 21 `70.59b`, terminal Order-2 stall at Dec 24 `70.64b` / `635,575` LOC); naive Order-3 triple wall **`72.00b`** (resultant degree `3.614e9 > p`, corroborated by Dec 25 5-coord Frobenius split `71.01b` / `412,482` LOC capping label degree at `3.172e6 < p`) | Unsheared GS `< 64.00b` (`m₀ ≤ 708,012` vs `708,013` tight dichotomy); `GradedShear` Farkas LP cap **`64.39b`** *(Dec 25 joint contact-degree split **`64.64b`**, `781` modules / `22.73 MB`)* | Bypasses pointwise IRS templates via full-order contiguous power arcs |
| **Tier II — Fixed-Field Subfield & Linearization Barriers** *(Lean 4 kernel-verified)* | `Budget₆ < p² / 16.51`; subfields `3.52e10×` over budget; Weil-6 rank collapse at **`74.88b`** (F<sub>p<sup>2</sup></sub>) & **`86.79b`** (F<sub>p<sup>3</sup></sub>) | Base field F<sub>2<sup>64</sup></sub> saturates `100%` (`1.0×`) of `2⁶⁴` budget (`d = 1 → 53.12b`, `d = 3 → 86.79b`) | Subfields submerged `> 2⁵⁷×`; **`91.96b`** (`< 2⁻²⁹⁹` MCA) & **`100.64b`** (`< 2⁻²⁸⁴` MCA) clear Tier I & II |
| **Tier III — Upstream Fixed-Field Upper-Bound Walls** *(EF Proximity Prize benchmarks `[ArkLib, ABF26, DKTZ26]`)* | **`116.13 bits`** (upstream Profile A `OrbitPencil` benchmark `[ArkLib, ABF26]`; we prove the exact `4.01×` rational-pencil fiber deficit at `115.46b` and match the F<sub>p<sup>8</sup></sub> `p⁸`-budget cap) | **`106.24 bits`** (upstream Profile B degree-`(2²⁰ − 1)` binary counterexample `[ArkLib, ABF26, DKTZ26]`, `≥ 21.76b` below capacity) | Kernel-verified MCA reaches **`107.62b`** (`< 2⁻²⁶⁴`), **`117.14b`** (`< 2⁻¹⁷⁸`), **`118.17b`** (F<sub>p<sup>9</sup></sub>), & elementary single-Cramer cap **`122.32b`** (`< 2⁻¹³⁸`); Zone III `1`-word FRS reaches `125.14b → 127.64b` |

## Repository Structure & Theorem Index (`14` `.lean` Files, `14,418` LOC, `136` Audited / `462` Total Theorems)

| File | LOC | Audited Theorems | Scope |
| :--- | :---: | :---: | :--- |
| [`Arche.lean`](Arche.lean) | `19` | — (`0` tot) | Root library umbrella importing all `12` library proof modules (excludes `AxiomAudit` for clean downstream imports). |
| [`Arche/Profile/KoalaBear.lean`](Arche/Profile/KoalaBear.lean) | `52` | — (`1` tot) | KoalaBear prime `p = 2³¹ − 2²⁴ + 1`, 2-adicity, and budget definitions. |
| [`Arche/Profile/TowerWidthBounds.lean`](Arche/Profile/TowerWidthBounds.lean) | `347` | `6` (`[]` `0`-axiom, `20` tot) | Pure Lean 4 `Init` (`0` imports, `0` axioms) lazy `u64`/`u128` width-lifting bounds (`Fp3` `73.83%`, `Fp4` `98.44%`, `5`/`6`-lane wraparound witnesses, `Fp12` `u128` safety). |
| [`Arche/Cert/ZeroAxiomKernel.lean`](Arche/Cert/ZeroAxiomKernel.lean) | `2,080` | `15` (`[]` `0`-axiom) | Pure Lean 4 `Init` (`0` imports, `0` axioms) executable certificate kernel: quotient-lifted Bézout/Rabin tower irreducibility (`Fp4`, `Fp3`, `Fp12/Fp4`, `Fp9/Fp3`), exact-integer Farkas dual certificates (`bo8`, `small7000`, `GradedShear` `64.39b` violation-LP primal feasibility & `64.40b` universal homogenized SoS refutation), and deduplicated `8.39 MB` Merkle full-oracle cap bounds. |
| [`Arche/Obstructions/Weil6.lean`](Arche/Obstructions/Weil6.lean) | `747` | `7` (`34` tot) | Flattened degree-`≤ 1` Weil-6 Hankel matrix, bad-mark annihilation, Frobenius subspaces F<sub>p<sup>2</sup></sub> / F<sub>p<sup>3</sup></sub>, and rank reduction (`weilSixBlock_subfield_rank_reduction`). |
| [`Arche/Obstructions/FixedFieldBounds.lean`](Arche/Obstructions/FixedFieldBounds.lean) | `371` | `7` | Order-2 `bo8` `70.8312b` ceiling & `small7000` exhaustion, Order-3 `72.00b` triple deficits, `BF64.Ext3` `1.0×` saturation, exact `708,012 / 708,013` unsheared GS dichotomy, `GradedShear` `64.39b` feasibility / `64.40b` rational envelope ceiling, and binomial rational-pencil fiber bounds. |
| [`Arche/Obstructions/DecoupledPhaseDiagram.lean`](Arche/Obstructions/DecoupledPhaseDiagram.lean) | `1,355` | `7` (`[propext]`, `38` tot) | Uncut global decoupled `(m₀, s)` elementary single-Cramer phase-ceiling theorems across all `m₀ = 2^e \| 2^{21}` (`1 ≤ e ≤ 20`), all `1 ≤ s ≤ 2^e`, and all `t ≥ t_min` (`slotMCAFeasible128_mono_t`: `F_{p^6} ≤ 93.85b < F_{p^7} ≤ 111.45b < F_{p^8} ≤ 116.13b < F_{p^9} ≤ 118.17b < F_{p^{12}} ≤ 122.32b`, `e ≥ 16 ≤ 116.80b`). |
| [`Arche/ArcFRS/KoalaBear12.lean`](Arche/ArcFRS/KoalaBear12.lean) | `1,910` | `28` (`5` `[propext]` + `23` cl.) | Mathlib `AdjoinRoot` tower irreducibility & `Fintype.card` (`KoalaFp4`/`KoalaFp3`/`KoalaFp12`/`KoalaFp9`), primitive `2²¹`-st root `ω`, contiguous-arc non-collision vs. coset diagonal collision, `homSubmodule` pivot bound, F<sub>p<sup>6</sup></sub>…F<sub>p<sup>12</sup></sub> phase diagram, `m₀ ∈ {16 … 32,768}` centibit certificates, domain-guarded `frsRadius`, and strided radix-`2^ρ` / antipodal radix-`2` preservation. |
| [`Arche/ArcFRS/ShiftOperatorGeneralS.lean`](Arche/ArcFRS/ShiftOperatorGeneralS.lean) | `371` | `4` (`15` tot) | General-`s` multiplicative-coset shift-operator isomorphism `cosetShiftKerEquiv`, proving `dim_F ker L_{s,ζ} = (s - 1)(k / m₀)` and `\|ker L_{s,ζ}\| = \|F\|^{(s-1)(k/m₀)}`. |
| [`Arche/ArcFRS/ListDecoding.lean`](Arche/ArcFRS/ListDecoding.lean) | `408` | `5` (`13` tot) | Arbitrary-field single-word Folded-RS list-decoding closure (`exists_nonzero_frs_interpolant`, `frs_agreement_implies_evalShift_zero`, `folded_rs_single_word_list_decoding`). |
| [`Arche/ArcFRS/ParametricLinearAlg.lean`](Arche/ArcFRS/ParametricLinearAlg.lean) | `1,440` | `7` (`16` tot) | Parametric `F[Z] / RatFunc(F)` Cramer minor dichotomy (`poly_matrix_solution_specialization`), slot-to-block `d`-tuple evaluation counting, and `ℓ`-word Vandermonde polynomial lifting. |
| [`Arche/ArcFRS/AffineLineMCA.lean`](Arche/ArcFRS/AffineLineMCA.lean) | `2,141` | `29` (`10` `[propext]` + `19` cl., `58` tot) | **Bordered Single-Cramer Single-Challenge `ℓ`-Word & Predicate Curve MCA** (`folded_rs_curve_slot_mca`, `folded_rs_curve_slot_mca_of_pred`, `folded_rs_curve_mca`), canonical `AffineLineMCA` certificates (`folded_rs_affine_line_mca_cert`, `folded_rs_affine_line_slot_mca_cert`), and concrete instantiations across `m₀ ∈ {16 … 32,768}`, single-challenge `ℓ ∈ {256, 65536}`, and F<sub>p<sup>9</sup></sub> / F<sub>p<sup>7</sup></sub>. |
| [`Arche/Protocol/MultiRoundSoundness.lean`](Arche/Protocol/MultiRoundSoundness.lean) | `2,978` | `21` (`0 Real`, `67` tot) | Real-adversary adaptive `r`-round Route (ii) strided contiguous-arc IOP soundness (`AdaptiveStridedIOP`, `roundFoldErrorSet` `E_i`, `strided_reindex_preserves_far`, `omitted_inter_round_check_zero_oracle_attack_prob_one`), per-round `strided_round_affine_line_mca` bridge, concrete early-stopping chains `r ∈ {8, 9}` (`AF-64`, `< 2⁻²⁹⁸`) & `r ∈ {4, 5}` (`Decoupled 32768`, inner `s = 16`, `< 2⁻²⁵²`/round, `< 2⁻²⁴⁹` sum, `r ≥ 6` UNSAT), arbitrary finite-branching `RationalProcessTree` Doob/Ville grinding at `Q_FS = 2⁶⁴`, `merkle_commitment_collision_binding_256_vs_512`, and concrete Mathlib `AdjoinRoot` capstones (`concrete_koalaFp12_multi_round_fiat_shamir_instantiation`, `koala_fp9_af64_multi_round_fiat_shamir_budget`). |
| [`Arche/AxiomAudit.lean`](Arche/AxiomAudit.lean) | `199` | `136` checks | Standalone `#print axioms` verification harness auditing all `136` flagship theorems (`21` zero-axiom `[]`, `22` `[propext]`, `93` classical). |
| [`rust/archefold-bench/`](rust/archefold-bench/) | `5,284` `.rs` (`3,390` src + `1,894` tests; `5,297` w/ `Cargo.toml`) | `19/19` tests (`2` unit + `17` int.) | Zero-dependency `#![no_std]` `#![forbid(unsafe_code)]` Rust reference crate (`Fp`, `Fp2`, `Fp3`, `Fp4`, `Fp4Bin`, `Fp8`, `Fp9`, `Fp12`, `StridedArcFolder`, `BilateralMerkleCap`, `DeduplicatedMultiProof`) with mandatory `expected_indices` binding, `LEAF_DOMAIN_TAG = 1` 64-B domain separation, `checked_merkle_add` / `checked_merkle_leaf_bytes` overflow-checked accounting, `15/15` 1-hot `MerkleError` reachability (`NonCanonicalFieldElement` at `Fp(KOALA_PRIME)` / `Fp(u32::MAX)`, `AccountingOverflow` at `usize::MAX`), and full-scale `N_tot = 2²¹` Apple M3 Max release benchmarks. |
| [`docs/SPEC_AND_BANDWIDTH.md`](docs/SPEC_AND_BANDWIDTH.md) | — | — | Exact piecewise bilateral unpruned, cap-pruned, deduplicated Round-0, and multi-round Route (i)/(ii) byte/hash accounting specification, F<sub>p<sup>6</sup></sub>…F<sub>p<sup>12</sup></sub> uncut phase diagram, and measured Rust benchmarks. |
| [`scripts/verify_pareto_ledger.py`](scripts/verify_pareto_ledger.py) | `1,291` | `16/16` MCA · `40/40` Q · `24/24` E2E | Deterministic zero-dependency exact integer/rational verifier checking all Rabin towers, `708,012 / 708,013` dichotomy, `11/11` Eq. (1) centibit floors, `16/16` strict FRS/MCA bounds, `40/40` (`10×4`) query-count source lock against `tests/parity_and_bench.rs`, Section 3.4 phase ceilings, Section 4.2 table cells, and `24/24` multi-round early-stopping & constant-`m₀` Route (ii) / Route (i) E2E proof-byte checks across all 4 regimes. |
| [`scripts/verify_decoupled_frontier_unsat.py`](scripts/verify_decoupled_frontier_unsat.py) | `288` | `7/7` UNSAT | Exhaustive exact-integer UNSAT verifier certifying uncut global decoupled elementary MCA phase ceilings across `d ∈ {6..12}` (`s ≥ 257` ruled out analytically; `∀ t ≥ t_min`) with `4/4` 1-hot guard sabotage checks. |
| [`scripts/audit_theorem_hypotheses.py`](scripts/audit_theorem_hypotheses.py) | `676` | `136/136` + `4/4` pos-ctrl | Static/dynamic Lean hypothesis auditor checking all `136/136` audited theorems (`14` files, `167` balanced preconditions across `64` parameterized theorems, `0` forbidden tokens), `4/4` deterministic in-memory `inject_sabotage_positive_control` sabotage families, and `8/8` executable 1-deletion boundary counterexamples. |
| **Total Lean Core** | **`14,418`** | **`136` (`462` total)** | **100% kernel-checked coverage (`21` pure-`Init` `0`-axiom + `22` `[propext]` + `93` classical; `0 sorry`, `0 native_decide`, `0 Real`).** |

## Verification Epistemology

This repository maintains a strict boundary between theorems verified inside the Lean 4.36.0 kernel, empirical `#![no_std]` Rust / Python anchors, and out-of-scope extensions:

1. **Level 1 — 100% Kernel-Checked in This Repository (`14,418` LOC across `14` files, `136/136` Audited Theorems [`21` Pure-`Init` Zero-Axiom `[]`, `22` `[propext]`, `93` Classical], `462` Total Theorems):** Every numbered Theorem, Lemma, Proposition, and Corollary in the companion manuscript is verified inside Lean 4.36.0 (`Arche/AxiomAudit.lean`), including Weil-6 subfield rank collapse, `bo8` (`70.8312b`) and Order-3 (`72.00b`) limits, `BF64.Ext3` saturation, the exact `708,012 / 708,013` unsheared GS integer multiplicity dichotomy, `GradedShear` `64.39b` Farkas violation-LP primal feasibility paired with `64.40b` `0`-axiom homogenized SoS refutation, general-`s` multiplicative-coset shift-operator isomorphism, uncut global decoupled `(m₀, s)` elementary single-Cramer phase ceilings (`F_{p^6}…F_{p^{12}}` across all `t ≥ t_min`), pure-`Init` `0`-axiom lazy `u64`/`u128` width-lifting & Bézout/Rabin/Farkas/`8.39 MB` Merkle cap certificates, unconditional single-challenge `ℓ`-word & predicate curve MCA (`< 2⁻³⁰⁹` through `122.32b` / `< 2⁻¹³⁸` on F<sub>p<sup>12</sup></sub>; `118.17b` / `< 2⁻¹⁴¹` on F<sub>p<sup>9</sup></sub>), and real-adversary adaptive `r`-round Route (ii) strided-arc IOP soundness (`r ∈ {8, 9}` `AF-64` and `r ∈ {4, 5}` `Decoupled 32768` at inner `s = 16`, `r ≥ 6` UNSAT) with arbitrary-branching `Q_FS = 2⁶⁴` rational Doob/Ville Fiat–Shamir grinding bounds and concrete Mathlib `AdjoinRoot` `KoalaFp12`/`KoalaFp9` capstone binding (`concrete_koalaFp12_multi_round_fiat_shamir_instantiation`, `koala_fp9_af64_multi_round_fiat_shamir_budget`).
2. **Level 2 — Published Literature & Implementation Translation Boundaries (Milestones M1–M4):** Extending multi-word MCA above our `122.32b` (`s = 32`) elementary single-Cramer frontier into Zone III (`[125.14b, 127.64b]`, `s ≥ 33`) or disambiguating Route (i) DEEP-OOD lists (`L ≤ 2⁴⁰`) composes external `O(1/ε)` Folded-RS list-size bounds (Kopparty et al., SICOMP 2023; Srivastava, SODA 2025; Chen–Zhang, STOC 2025), while mechanized functional translation between `rust/archefold-bench` and Lean 4 is targeted in Milestone M3 via Aeneas (Ho–Protzenko, ICFP 2022).

## Research Roadmap (`M1–M4`)

1. **M1 — Zone III (`125.14b → 127.64b`) Tight-List MCA & Monadic `ProtocolClaim` Bridge:** Compose `O(1/ε)` Folded-RS list bounds (Chen–Zhang, STOC 2025; Srivastava, SODA 2025) above `122.32b` (`s = 32`) and wire `MultiRoundSoundness.lean` to `ArkLib`'s monadic `ProtocolClaim` interface.
2. **M2 — SIMD / AVX-512 & NEON Vectorization of `rust/archefold-bench`:** Accelerate the `#![no_std]` KoalaBear F<sub>p<sup>9</sup></sub> (`36` muls) & F<sub>p<sup>12</sup></sub> (`54` muls) towers and production-constant Poseidon2 deduplicated Merkle trees across AVX-512 / ARM NEON backends.
3. **M3 — Mechanized Rust-to-Lean Functional Verification via Aeneas:** Translate `rust/archefold-bench` MIR into Lean 4 via Aeneas to close the dashed empirical-correspondence boundary with machine-checked semantic equivalence.
4. **M4 — Characteristic-2 Binary-Tower Extension:** Port parametric bordered single-Cramer `ℓ`-word `AffineLineMCA` to degree-6 binary towers (`F_{2^384}`) for Profile B.

## Enterprise Licensing, Custom Formal Verification & Grants

The public reference Lean 4 specification, `#![no_std]` Rust reference crate, and Python verifiers in this repository are dual-licensed under `Apache-2.0 OR MIT`. Organizations seeking production deployment, protocol verification, or roadmap sponsorship can engage **Arche Research** directly:

- **Custom Formal Verification & zkVM Audits:** End-to-end zero-`sorry` Lean 4 mechanization for FRI/STIR/WHIR/Folded-RS IOPPs, proximity-gap analyses, and custom zkVM security proofs.
- **Commercial SIMD/GPU Backends & Enterprise SLAs:** Production-accelerated KoalaBear F<sub>p<sup>12</sup></sub> / F<sub>p<sup>9</sup></sub> provers/verifiers, F<sub>p<sup>6</sup></sub> → F<sub>p<sup>9</sup></sub>/F<sub>p<sup>12</sup></sub> migration engineering, and commercial support agreements.
- **Public-Goods Ecosystem Grants:** Direct co-funding for Milestones M1–M4 above.
- **Contact:** [arche-research.org/#engage](https://arche-research.org/#engage) · Enterprise & Licensing: [`enterprise@arche-research.org`](mailto:enterprise@arche-research.org) · Grants: [`grants@arche-research.org`](mailto:grants@arche-research.org) · Security: [`security@arche-research.org`](mailto:security@arche-research.org)

*Founder & Chief Scientist: **Stella Tingjin Dong**, Arche Research · ORCID: [0009-0003-0636-4761](https://orcid.org/0009-0003-0636-4761)*

## Citation

```bibtex
@misc{Dong2026ArcheFold,
  author       = {Stella Tingjin Dong},
  title        = {{ArcheFold}: Machine-Verified Folded {R}eed--{S}olomon Proximity Gaps: Sub-Quadratic $\mathbb{F}_{p^6}$ Subfield Obstructions, Unconditional Contiguous Power-Arc Correlated Agreement over $\mathbb{F}_{p^{12}}$, and Adaptive Multi-Round Soundness},
  howpublished = {Zenodo Archival Preprint},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25626151},
  url          = {https://github.com/arche-research/arche-fold},
  note         = {Lean 4.36.0 & \#![no\_std] Rust artifact (v1.3.0, 2026-12-26) Software Concept DOI: 10.5281/zenodo.25282850; Reserved Preprint DOI: 10.5281/zenodo.25626151; ORCID: 0009-0003-0636-4761}
}
```

## License

Copyright (c) 2026 Stella Tingjin Dong.

Dual-licensed under **[Apache-2.0](LICENSE-APACHE)** or **[MIT](LICENSE-MIT)** at your option.
