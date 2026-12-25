# ArcheFold: Machine-Verified Folded Reed–Solomon Proximity Gaps

**Sub-Quadratic F<sub>p<sup>6</sup></sub> Subfield Obstructions, Unconditional Contiguous Power-Arc Correlated Agreement over F<sub>p<sup>12</sup></sub>, and Adaptive Multi-Round Soundness**

[`Arche-ArcFRS-KB12 (v1.2.0)`](docs/SPEC_AND_BANDWIDTH.md) · [`Lean 4 v4.36.0`](lean-toolchain) · [`ArkLib @ 151fd294`](lakefile.toml) · [`123/123 Audited Theorems (20 Zero-Axiom)`](Arche/AxiomAudit.lean) · [`0 sorry · 0 admit · 0 native_decide · 0 warnings`](Arche/AxiomAudit.lean) · [`autoImplicit = false`](lakefile.toml) · [`Apache-2.0 OR MIT`](LICENSE-APACHE) · [`DOI: 10.5281/zenodo.25309576`](https://doi.org/10.5281/zenodo.25309576)

> **Arche Research:** [arche-research.org](https://arche-research.org) · **Enterprise Licensing, Custom Formal Verification & PQ Migration:** [arche-research.org/#engage](https://arche-research.org/#engage) · [`enterprise@arche-research.org`](mailto:enterprise@arche-research.org) · **Grants:** [`grants@arche-research.org`](mailto:grants@arche-research.org)

**ArcheFold** (**`Series I · 01`** of [`Arche`](https://github.com/arche-research)) is a machine-verified Lean 4.36.0 formalization (**`123/123` audited `theorem`s** — including **`20` pure-`Init` zero-axiom `[]` theorems** and **`22` `[propext]`-only theorems** — `267` public / **`376` total theorems**, **`12,585` LOC** across `14` `.lean` files over `ArkLib`, paired with a **`4,962`-LOC** zero-dependency `#![no_std]` `#![forbid(unsafe_code)]` Rust reference and benchmark crate [`18/18` fail-closed tests: `2` `merkle.rs` 1-hot unit + `16` integration suites] and three exact-integer Python verifiers [`2,036` LOC]) characterizing fixed-field subfield and proof-template obstructions (Weil-6 Hankel rank collapse, Order-2 `bo8` `70.8312b` & Order-3 `72.00b` limits, binary `BF64.Ext3` saturation, exact `708,012 / 708,013` unsheared Guruswami–Sudan integer multiplicity dichotomy, exact-integer Farkas LP duality capping `GradedShear` at `64.39b`, general-`s` multiplicative-coset shift-operator isomorphism `dim ker L_{s,ζ} = (s-1)(k/m₀)`, and binomial rational-pencil fiber bounds), proving uncut global decoupled `(m₀, s)` elementary single-Cramer phase ceilings across all `m₀ = 2^e | 2^{21}` (`1 ≤ e ≤ 20`), all `1 ≤ s ≤ 2^e`, and all `t ≥ t_min` (`F_{p^6} ≤ 93.85b < F_{p^7} ≤ 111.45b < F_{p^8} ≤ 116.13b < F_{p^9} ≤ 118.17b < F_{p^{12}} ≤ 122.32b`), proving unconditional **single-challenge `ℓ`-word curve Mutual Correlated Agreement** (`∑_{m<ℓ} Z^m u_m`, `ℓ ≥ 2`) via bordered `k × k` single-Cramer elimination (`< 2⁻³⁰⁹` at `m₀ = 16`, `< 2⁻³⁰⁶` at `m₀ = 32`, **`< 2⁻²⁹⁹`** at `91.96b` / `< 2⁻²⁸³` for single-challenge `ℓ = 65,536`, **`< 2⁻²⁸⁴`** at `100.64b`, **`< 2⁻²⁶⁴`** at `107.62b`, **`< 2⁻²³²`** at `113.02b`, **`< 2⁻¹⁷⁸`** at **`117.14b`**, and decoupled wide-leaf **`< 2⁻¹⁵¹`** at **`120.92b`** & **`< 2⁻¹³⁸`** at **`122.32b`**), and closing **real-adversary adaptive `r`-round Route (ii) strided-arc IOP soundness** (with inter-round consistency checks `E_i`, internal strided distance transfer, zero-oracle attack rejection, concrete early-stopping chains `r ∈ {8, 9}` for `AF-64` and `r ∈ {4, 5}` for `Decoupled 32768`, and end-to-end `AffineLineMCA` + `AdaptiveStridedIOP` capstone binding via `strided_round_affine_line_mca`) alongside **three-regime exact-rational Doob/Ville Fiat–Shamir grinding bounds at `Q_FS = 2⁶⁴`** (`koala_kb12_multi_round_fiat_shamir_budget`) directly inside the `0 Real` Lean 4.36.0 kernel. It is **information-theoretically sound**, resolving the **Ethereum Foundation Proximity Prize** bottleneck (`ρ = 1/2`, `ε* = 2⁻¹²⁸`, `t = 128`) and **surpassing both legacy fixed-profile Tier III universal impossibility ceilings (`106.24b` and `116.13b`) directly inside the Lean 4.36.0 kernel**.

### Headline Impact (`Legacy EF Baseline → ArcheFold v1.2.0`)

| Metric | Legacy Fixed-Field Baseline | **`ArcheFold` (`v1.2.0`)** | Structural Gain |
| :--- | :--- | :--- | :--- |
| **Certified Soundness** (`ρ = 1/2, t = 128`) | `71.01b` Dec 25 5-coord (`bo8` stalled `70.64b` `< 70.8312b`) / `64.64b` Dec 25 binary (`GradedShear` `64.39b`) | **`82.01b`** (`32`) · **`91.96b`** (`64`) · **`100.64b`** (`128`) · **`107.62b`** (`256`) · **`117.14b`** (`1024`) · **`122.32b`** (decoupled) | **Kernel-verified `ℓ`-word MCA + real-adversary `r`-round IOP clears BOTH `106.24b` & `116.13b` Tier III walls** |
| **Formal Proof Footprint** | `412,482 LOC` (`727` mod., `26.07 MB` at `71.01b`; `635,575 LOC` Ord-2 peak at `70.64b`; `108,350 LOC` `bo8` core) | **`941 LOC` core / `5,301 LOC` ArcFRS+MCA** (`12,585` full repo · `123/123` audited thms [`20` zero-axiom `[]`] · `376` total thms) | **`33×` repo (`46×` bytes; `51×` vs Ord-2 peak) / `115×` core compression · `0` paper-only claims · `20` pure-`Init` `0`-axiom certs** |
| **Unconditional `ℓ`-Word MCA & Multi-Round IOP** | No unconditional `ℓ`-word MCA or adaptive multi-round IOP above `71.01b` on F<sub>p<sup>6</sup></sub> (`Weil-6` `74.88b`/`86.79b`, arc cap `≤ 93.85b`, wall `116.13b`) | **`< 2⁻²⁹⁹`** (`64`, `ℓ=65536`: `< 2⁻²⁸³`) · **`< 2⁻²⁸⁴`** (`128`) · **`< 2⁻¹³⁸`** (`32768`); `r=8/9` `AF-64` `< 2⁻²⁹⁸` + 3-regime `Q_FS = 2⁶⁴` Ville | **`+10b` to `+171b` MCA margin; `q_128 = 179` (`+64b` PoW) or `q_192 = 268` (`0`-PoW) `< 2⁻¹²⁷` @ `Q_FS = 2⁶⁴`** |
| **Round-0 & Multi-Round Bandwidth** | Unpruned: `173.57 KB` ext / `141.06 KB` base (`4,408` R16p) · Cap `d*=8`: `123.90 KB` ext / **`89.86 KB`** base (**`2,807`** R16p) | **R0 Dedup:** `84.99 KB` (`AF-32`), **`94.11 KB` wc / `86.05 KB` emp** (`AF-64`, `3.99 ms`, `2,091` p) · **E2E (`64b` PoW):** **`926.26 / 981.69 KB`** Rte (i); **`3,190.47 / 4,162.76 KB`** Rte (ii, `r=8`) | **R0 `AF-64` dedup `-32.2%` M3 Max verify time, `-34.7%` bytes & `-38.5%` perms vs unpruned (`-20.8%` wc R16p vs `bo8`)** |

### Orthogonal Verification Topology & Crypto-Agility (`Arche` Series I)

<p align="center">
  <a href="https://arche-research.org/#trilogy">
    <img src="https://raw.githubusercontent.com/arche-research/.github/main/assets/arche-trilogy-architecture.svg" alt="Arche Series I Orthogonal Verification Topology and Heterogeneous Crypto-Agility" width="100%" />
  </a>
</p>

| ID | Project | Orthogonal Domain | Mathematical Foundation & Cross-Artifact Bridge |
| :--- | :--- | :--- | :--- |
| **`I-01`** | **[`ArcheFold`](https://github.com/arche-research/arche-fold)** *(this repo, `v1.2.0`)* | **Information-Theoretic Code-Based IOPP (`Folded-RS`)** | KoalaBear F<sub>p<sup>12</sup></sub> / F<sub>p<sup>9</sup></sub> contiguous-arc `ℓ`-word curve MCA, real-adversary `r`-round IOP + 3-regime Ville grinding, uncut global ceilings & pure-`Init` `0`-axiom kernel (`12,585` Lean LOC, `123/123` audited thms [`20` zero-axiom] / `376` total, `4,962` Rust LOC [`18/18` tests], `2,036` Python LOC, MCA up to `122.32b`; ↔ bridged to `I-02` via `Northstar`) |
| **`I-02`** | [`ArcheLat`](https://github.com/arche-research/arche-lat) (`v1.1.0`) | Cyclotomic Lattice Folding & Verifiable FHE | Cyclotomic R<sub>q</sub> = ℤ<sub>q</sub>[X]/(X<sup>d</sup>+1), tight spectral challenges (`4.13×`), discrete-PMF Rényi-2 blinding & `Northstar` F<sub>p<sup>12</sup></sub> bridge (`19,265` Lean LOC [`15` files, `155/155` audited (`21` `[]`) / `608` total, `5,151` bare-kernel], `8,966` Rust LOC [`5,577` `src/` + `3,389` `tests/`], `1,270` Python LOC [`2` scripts]; DOI: `10.5281/zenodo.25324727`) |
| **`I-03`** | [`ArcheFN`](https://github.com/arche-research/arche-fn) (`v1.1.0`) | Draft NIST FIPS 206 Zero-Float Signatures (`FN-DSA`) | Zero-float `Q64.64` NTRU fixed-point signing & `#![no_std]` CT engine (`22,080` Lean LOC [`15` files, `339/339` audited (`63` `[]`) / `729` total], `11,893` Rust LOC [`51/51` tests, `32/32` seam probes, `168` symbols], `1,936` Python LOC [`4` scripts]; DOI: `10.5281/zenodo.25324737`) |

> **Architecture Note — Homologous Verification Kernel, Heterogeneous Crypto-Agility:** Across the sealed **`53,930` Lean 4.36.0 LOC (`44` `.lean` files), `617` audited theorems (`617/617` audited / `1,713` total theorems & lemmas), `104` bare-kernel `[]` theorems, `25,821` `#![no_std]` Rust LOC, and `5,242` zero-float Python LOC (`9` scripts)** of Series I (`ArcheFold` `12,585 / 123 / 20`, `ArcheLat` `19,265 / 155 / 21`, `ArcheFN` `22,080 / 339 / 63`), all three artifacts share one Lean 4.36.0 bare-kernel verification substrate while decoupling hardness assumptions. In the **Nominal Performance Regime** (`Lattice + Code-Based IOPP`), `ArcheFN` + `ArcheLat` + `ArcheFold` maximize bandwidth and latency efficiency. In a **Minimal-Assumption Regime** (`Lattice-Free: Code + Hash`), because **`ArcheFold` itself is information-theoretically sound—assuming neither lattices nor hashes in its core proof** (symmetric hashing enters only via Merkle/Fiat–Shamir SNARK compilation)—systems can decouple `ArcheLat` and `ArcheFN` while retaining the same Lean 4 trust base and pairing `ArcheFold` with stateless hash-based signatures (NIST FIPS 205 / SLH-DSA).

## Verification Discipline & Trusted Computing Base

Every theorem in this repository is checked directly by the Lean 4 kernel under strict verification standards:

- **Minimal Kernel Trust Base (`0 sorry`, `0 admit`, `0` custom axioms, 100% `theorem` audit):** All `123/123` declarations audited in [`Arche/AxiomAudit.lean`](Arche/AxiomAudit.lean) are genuine `theorem`s (`267` public / `376` total theorems across `14` `.lean` files) stratified cleanly across our three-layer Formalized Soundness Basis:
  - **`20` pure-`Init` zero-axiom (`[]`) theorems** (`does not depend on any axioms`, `0` imports): `6` lazy `u64`/`u128` width-lifting & wraparound certificates (`Arche/Profile/TowerWidthBounds.lean`) + `14` quotient-lifted Bézout/Rabin tower irreducibility, Farkas dual infeasibility, and deduplicated Merkle full-oracle cap certificates (`Arche/Cert/ZeroAxiomKernel.lean`);
  - **`22` `[propext]`-only theorems** (`0` `Classical.choice`, `0` `Quot.sound`): all `7/7` uncut global decoupled `(m₀, s)` phase-ceiling and universal `t ≥ t_min` monotonicity theorems (`Arche/Obstructions/DecoupledPhaseDiagram.lean`), `10` MCA slot-error numerator bounds (`Arche/ArcFRS/AffineLineMCA.lean`), and `5` arithmetic & phase-budget theorems (`Arche/ArcFRS/KoalaBear12.lean`);
  - **`81` classical theorems** strictly within `{propext, Classical.choice, Quot.sound}` (`Arche/ArcFRS/*`, `Arche/Obstructions/{Weil6,FixedFieldBounds}`, and `Arche/Protocol/MultiRoundSoundness.lean`).
- **Zero `native_decide` and Zero Floating-Point / Real Arithmetic:** No `Lean.ofReduceBool` compiler-evaluation escape hatches and `0` `Float`/`Real`/`ENNReal`/`MeasureTheory` imports. All centibit soundness radii (`71.61b` to `122.32b`), uncut global decoupled phase ceilings, exact `708,012 / 708,013` unsheared Guruswami–Sudan integer multiplicity dichotomy bounds, Farkas LP primal/dual cone certificates (`GradedShear` `64.39b`), bordered single-Cramer MCA error bounds (`< 2⁻³⁰⁹` to `< 2⁻¹³⁸`), real-adversary `r`-round IOP soundness bounds, and multi-stage Doob/Ville optional-stopping bounds are discharged by exact integer and rational kernel reduction.
- **Strict Compiler & Zero-Drift Ledger Hygiene:** Built with `autoImplicit = false` ([`lakefile.toml`](lakefile.toml)), verified warning-free under `lake build Arche.AxiomAudit && lake env lean -DwarningAsError=true Arche/AxiomAudit.lean` (`0` errors, `0` warnings across all `14` `.lean` files; `Arche.lean` excludes `Arche.AxiomAudit` for clean library imports), configured with `allowNonModules = true` so proof terms remain intact for transitive `#print axioms` auditing, and paired with [`scripts/verify_pareto_ledger.py`](scripts/verify_pareto_ledger.py) (`1,140` LOC), [`scripts/verify_decoupled_frontier_unsat.py`](scripts/verify_decoupled_frontier_unsat.py) (`288` LOC), and [`scripts/audit_theorem_hypotheses.py`](scripts/audit_theorem_hypotheses.py) (`608` LOC, including `4/4` deterministic in-memory `inject_sabotage_positive_control` sabotage families).
- **Minimal Pinned Dependency Surface & Honest Scope Boundaries:** Single pinned upstream dependency (`Verified-zkEVM/ArkLib` at commit `151fd294`, pulling Mathlib4 `fc4f59e577` transitively), with zero external SMT solvers, computer-algebra systems, or FFI sidecars; plus two standalone zero-import (`Imports: []`, `Axioms: []`) Lean 4 `Init` certificate kernels. Upstream Hasse-derivative jet reductions are proved analytically in the companion manuscript, pure-`Init` Rabin certificates operate as standalone zero-axiom checks rather than constructing Mathlib `[Field]` instances, benchmark `Poseidon2Koala` in `rust/archefold-bench` uses deterministic SplitMix64 round constants (`d_i = i + 1`), and mechanized Lean↔Rust AST/MIR equivalence is explicitly scoped to **Milestone M3 (Aeneas)** (no constant-time side-channel claims are made for public-coin IOPP verification).
- **Bordered Single-Cramer Proof Architecture (`33×` Repo [`46×` Bytes; `51×` vs. Order-2 Peak] / `115×` Core Compression):** Proves unconditional single-challenge `ℓ`-word curve correlated agreement via bordered `k × k` single-Cramer elimination over `F[Z] ↪ RatFunc(F)` (eliminating the factor `s` from the discrepancy degree `k D_Q + (ℓ − 1)`), without external list-size conjectures, Hensel lifting, or Puiseux series (`941` LOC core / `5,301` LOC ArcFRS+MCA / `12,585` LOC [`~0.56 MB`] full repo vs. `412,482` LOC [`727` modules, `26.07 MB`] Dec 25 `71.01b` 5-coord frontier and `635,575` LOC [`894` files, `34.64 MB`] Dec 24 `70.64b` Order-2 peak).

## Quickstart & Independent Audit

Requires `elan`, which automatically selects `leanprover/lean4:v4.36.0` from [`lean-toolchain`](lean-toolchain):

```bash
git clone https://github.com/arche-research/arche-fold.git
cd arche-fold
# Optional: lake exe cache get   # fetch prebuilt Mathlib/ArkLib oleans
lake build && lake build Arche.AxiomAudit
lake env lean -DwarningAsError=true Arche/AxiomAudit.lean

# Zero-dependency exact integer/rational verifiers & hypothesis audit (2,036 LOC)
python3 -B scripts/verify_pareto_ledger.py
python3 -B scripts/verify_decoupled_frontier_unsat.py
python3 -B scripts/audit_theorem_hypotheses.py

# Zero-dependency #![no_std] Rust reference & release hardware benchmarks (4,962 LOC, 18/18 tests: 2 Merkle unit + 16 integration suites)
(cd rust/archefold-bench && RUSTFLAGS="-D warnings" cargo test --offline --release -- --nocapture --test-threads=1)
```

[`Arche/AxiomAudit.lean`](Arche/AxiomAudit.lean) executes `#print axioms` across all `123` audited theorems (`20` pure zero-axiom `[]`, `22` `[propext]`-only, `81` `{propext, Classical.choice, Quot.sound}` — zero `sorryAx`, zero custom axioms, zero `Lean.ofReduceBool` / `native_decide`).

<details>
<summary>Axiom stratification summary of <code>lake env lean -DwarningAsError=true Arche/AxiomAudit.lean</code> (123/123 theorems, exit 0)</summary>

```text
Total audited theorems in Arche/AxiomAudit.lean: 123 (unique: 123, 0 non-theorems, 0 warnings)
  - 20 theorems: does not depend on any axioms  (pure Lean 4.36.0 Init, 0 imports: TowerWidthBounds 6, ZeroAxiomKernel 14)
  - 22 theorems: depends on axioms: [propext]   (DecoupledPhaseDiagram 7/7, AffineLineMCA 10, KoalaBear12 5)
  - 81 theorems: depends on axioms: [propext, Classical.choice, Quot.sound]
                 (AffineLineMCA 19, MultiRoundSoundness 18, KoalaBear12 14, ParametricLinearAlg 7, FixedFieldBounds 7, Weil6 7, ListDecoding 5, ShiftOperatorGeneralS 4)
  -  0 theorems: sorryAx / Lean.ofReduceBool / Lean.trustCompiler / custom axioms
```

</details>

## Quantitative Benchmarks (Bilateral Round-0 & Multi-Round End-to-End Ledgers)

Comparison on KoalaBear (`p = 2³¹ − 2²⁴ + 1`, `k = 2²⁰`, `N_tot = 2²¹`, `ρ = 1/2`, flagship tower F<sub>p<sup>12</sup></sub> ≅ F<sub>p</sub>[u]/(u<sup>4</sup>−3)[v]/(v<sup>3</sup>−v−4) [`54` Karatsuba F<sub>p</sub>-muls] and companion 36-byte F<sub>p<sup>9</sup></sub> ≅ F<sub>p</sub>[u]/(u<sup>3</sup>−u−4)[v]/(v<sup>3</sup>−uv−2) [`6 × 6 = 36` F<sub>p</sub>-muls, `-33.3%`, `1.39×` faster on Apple M3 Max], target `ε* = 2⁻¹²⁸`, `t = 128` queries; see [`docs/SPEC_AND_BANDWIDTH.md`](docs/SPEC_AND_BANDWIDTH.md) for the exact piecewise bilateral cap-pruning and deduplicated multi-proof accounting model):

| Metric | KB6 Base (`bo8` Cap) | ArcheFold-32 (`m₀ = 32, s* = 4`) | ArcheFold-64 (`m₀ = 64, s* = 6`) | ArcheFold-128 (`m₀ = 128, s* = 10`) | Wide-Arc & Decoupled (`256 / 1024 / 32768`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Soundness** (`t = 128`) | `70.83b` *(`bo8` stalled `70.64b`; Dec 25 5-coord `71.01b`)* | **`82.01b`** (`200q`, `H=16`) | **`91.96b`** (`179q`, `H=15`) | **`100.64b`** (`163q`, `H=14`) | **`107.62b`** (`256`) · **`117.14b`** (`1024`) · **`122.32b`** (`32768`) |
| **`ℓ`-Word Curve MCA (Lean 4)** | Fixed F<sub>p<sup>6</sup></sub> (`bo8` cap `70.8312b`; 5-coord `71.01b`; no `ℓ`-word MCA / `r`-round IOP `> 71.01b`, arc cap `≤ 93.85b`) | **`< 2⁻³⁰⁶` slot** (`+178b`) | **`< 2⁻²⁹⁹` slot** *(`< 2⁻²⁶⁹` blk; `ℓ=65536`: `< 2⁻²⁸³`)* | **`< 2⁻²⁸⁴` slot** *(`< 2⁻²²¹` blk; `ℓ=256`: `< 2⁻²⁷⁶`)* | **`< 2⁻²⁶⁴`** (`256`) · **`< 2⁻¹⁷⁸`** (`1024`) · **`< 2⁻¹³⁸`** (`32768`) |
| **Unpruned Round-0 Size** (`d_cap = 0`) | `141.06 KB` *(ext: `173.57 KB`)* | **`128.00 KB`** (`-9.3%` / `-26.3%` ext) | **`131.74 KB`** (`-6.6%` / `-24.1%` ext) | `156.48 KB` (`-9.8%` ext) | `220.32 KB` (`256`) · `622.72 KB` (`1024`) |
| **Cap / Dedup Round-0 Size** (`d_cap = 7 / 8 / dedup-6`) | `93.18 /` **`89.86 KB`** *(ext: `127.04 / 123.90 KB`)* | **`87.30 / 84.99 KB`** *(`-2.85% at d=7` / `-5.4% at d*=8` vs `89.86 KB`)* | **`95.74 / 94.11 KB` wc** *(**`86.05 KB` M3 Max emp**, `-34.7%`)* | `124.06 / 122.94 KB` | `189.34 KB` (`256`) · `595.07 KB` (`1024`) · **`8,388.61 KB`** (`32768` cap) |
| **Unpruned Rate-16 Perms** (`64 B`) | `4,408` (`4,176` path) | **`3,600`** (`-18.3%`) | **`3,401`** (`-22.8%`; `2,685` path `-35.7%`) | **`3,586`** (`-18.6%`; `2,282` path `-45.4%`) | `4,437` (`256`) · `10,500` (`1024`) |
| **Cap / Dedup Rate-16 Perms** (`d_cap = 7 / 8`) | `2,911 /` **`2,807`** (`d*=8`) | **`2,327 / 2,255`** (`-17.1% / -19.7%` vs `2,807`) | **`2,275 / 2,224` wc** *(**`2,091` emp**, `-38.5%`)* | **`2,572 / 2,537`** (`-8.4% / -9.6%` vs `2,807`) | `3,493 / 3,468` (`256`) · `9,647 / 9,635` (`1024`) |
| **Prover Internal Merkle Nodes** | `2¹⁸` (`262,144`) | **`2¹⁶`** (`4×` fewer) | **`2¹⁵`** (`8×` fewer) | **`2¹⁴`** (`16×` fewer) | **`2¹³`** (`32×` fewer) · **`2¹¹`** (`128×` fewer) |
| **Formal Proof Footprint** | `108,350 LOC` `bo8` core (`412,482` Dec 25 `71.01b`; `635,575` Ord-2 `70.64b`) | **`941 LOC` core / `12,585 LOC` repo** (`33×` / `51×` repo, `115×` core) | **`941 LOC` core / `12,585 LOC` repo** | **`941 LOC` core / `12,585 LOC` repo** | Same kernel-checked `folded_rs_curve_slot_mca_of_pred` + `r`-round IOP |

### End-to-End Multi-Round Proof Bandwidth Across `Q_FS = 2⁶⁴` Fiat–Shamir Regimes

| Protocol Architecture & Profile (`N_tot = 2²¹, k₀ = 2²⁰, d_cap = 6` wc dedup) | Rounds (`k_r`) | Tower | Interactive / `64b` PoW (`q_128`) | Zero-PoW (`Q_FS = 2⁶⁴`, `q_192`) | Soundness & Assumption Basis |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **Round-0 Only: `AF-64`** (`H₀ = 15`) | R0 (`2²⁰`) | F<sub>p<sup>9</sup></sub> / F<sub>p<sup>12</sup></sub> | **`94.11 KB`** (`86.05 KB` emp) | `136.45 KB` (`q_192 = 268`) | `q_128 = 179`; single-round benchmark |
| **Route (i): Hybrid DEEP-OOD + Coset FRI** | `r = 9` (`2,048`) | **F<sub>p<sup>9</sup></sub> (`36 B`)** | **`926.26 KB`** (`926,260 B`) | **`1,272.72 KB`** (`1,272,716 B`) | Borrows `L ≤ 2⁴⁰` `[KRSW23, Sri25, CZ25]`; `q = (179, 257)` / `(268, 385)` Johnson |
| **Route (i): Hybrid DEEP-OOD + Coset FRI** | `r = 9` (`2,048`) | F<sub>p<sup>12</sup></sub> (`48 B`) | **`981.69 KB`** (`981,688 B`) | **`1,343.50 KB`** (`1,343,504 B`) | OOD collision `< 2⁻²⁷²`; Johnson inner |
| **Route (ii): Pure Strided-Arc (`AF-64`, `H₀ = 14` pre-paired)** | `r = 8` (`4,096`) | **F<sub>p<sup>9</sup></sub> (`36 B`)** | **`3,190.47 KB`** (`3,190,472 B`) | **`4,496.22 KB`** (`4,496,224 B`) | **`0` external list bounds** (`af64_early_stop_round_chain`, `q = 179 / 268`) |
| **Route (ii): Pure Strided-Arc (`AF-64`, `H₀ = 14` pre-paired)** | `r = 8` (`4,096`) | F<sub>p<sup>12</sup></sub> (`48 B`) | **`4,162.76 KB`** (`4,205.32 KB` @ `H₀=15` `2q`) | **`5,869.41 KB`** (`5,869,408 B`) | **`0` external list bounds**; `∑ ε_MCA < 2⁻²⁹⁸`, `2⁶⁴` fold grind `< 2⁻²³¹` |
| **Route (ii): Pure Strided-Arc (`AF-64`, `H₀ = 14` pre-paired)** | `r = 9` (`2,048`) | F<sub>p<sup>9</sup></sub> / F<sub>p<sup>12</sup></sub> | `3,266.28 / 4,263.14 KB` | `4,572.03 / 5,969.79 KB` | Deeper fold (`N₉ = 64, t₉ = 39`); `H₀ = 15` `2q`: `4,305.70 KB` |

### KoalaBear Challenge-Field Phase Diagram (F<sub>p<sup>6</sup></sub> … F<sub>p<sup>12</sup></sub>)

| Challenge Field (Width) | Irreducible Tower & Inner Mul Cost | `2⁻¹²⁸` Budget `⌊\|F\|/2¹²⁸⌋` | Proper-Subfield Ratio | Uncut Global Elementary Ceiling & Kernel-Certified MCA |
| :--- | :--- | :---: | :---: | :--- |
| **F<sub>p<sup>6</sup></sub>** (`24 B`) | Sextic tower (`18` F<sub>p</sub>-muls) | `~2⁵⁷·⁹³` (`< p²/16.51`) | **`3.52e10×` over** (F<sub>p<sup>3</sup></sub> ∪ F<sub>p<sup>2</sup></sub>) | **`≤ 93.85b`** (`(16384, 4)`, `q_128=175`, `< 2⁻¹²⁸`); unfolded Weil-6 rank collapse (`74.88b` / `86.79b`) |
| **F<sub>p<sup>7</sup></sub>** (`28 B`) | `F_p[X]/(X⁷ − X − 7)` (`22–28` F<sub>p</sub>-muls) | `~2⁸⁸·⁹²` | **`< 2⁻⁵⁷·⁹³×`** (only F<sub>p</sub>) | **`≤ 111.45b`** (`(32768, 10)` `< 2⁻¹³⁰` & `(8192, 10)` `< 2⁻¹²⁸`, `q_128=148`); AF-64 `< 2⁻¹⁴⁴` |
| **F<sub>p<sup>8</sup></sub>** (`32 B`) | `F_p[u]/(u²−3)[v]/(v²−u)[w]/(w²−v)` (`27` muls, `40.84 ns`) | `~2¹¹⁹·⁹¹` (`< p⁴/16.51`) | **`16.51×` over** (unfolded F<sub>p<sup>4</sup></sub>) | **`≤ 116.13b`** `p⁸` cardinality-budget cap at `(4096, 15)` (`q_128=142`, `< 2⁻¹²⁹`; **below `116.13b` wall**) |
| **F<sub>p<sup>9</sup></sub>** (`36 B`) | `F_p[u]/(u³−u−4)[v]/(v³−uv−2)` (**`36` muls, `-33.3%`, `56.70 ns`**) | `~2¹⁵⁰·⁹⁰` (`> 2⁸⁸ p²`) | **`< 2⁻⁵⁷·⁹³×`** (F<sub>p<sup>3</sup></sub> ∪ F<sub>p</sub>) | **`≤ 118.17b`** at `(8192, 18)` (`< 2⁻¹⁴¹`) & `(4096, 19)` (`< 2⁻¹³⁵`), `q_128=139`; AF-64 `< 2⁻²⁰⁶` |
| **F<sub>p<sup>10</sup></sub> / F<sub>p<sup>11</sup></sub>** | Quintic-quadratic / prime-11 (`40 / 44 B`) | `~2¹⁸¹·⁸⁹ / ~2²¹²·⁸⁸` | `16.51×` (F<sub>p<sup>5</sup></sub>) / `< 2⁻⁵⁷·⁹³×` | **`≤ 119.54b`** at `(16384, 21)` (`< 2⁻¹⁵³`) / **`≤ 120.92b`** at `(8192, 27)` (`< 2⁻¹⁴⁴`) |
| **F<sub>p<sup>12</sup></sub>** (`48 B`) | `F_p[u]/(u⁴−3)[v]/(v³−v−4)` (`54` Karatsuba muls, `78.88 ns`) | `~2²⁴³·⁸⁶` (`> 2²⁶ p⁷`) | **`3.64e-18×`** (`< 2⁻⁵⁷·⁹³`) | **`≤ 122.32b`** elem. single-Cramer cap at `(32768, 32)` (`< 2⁻¹³⁸`, `q_128=134`); AF-64 `< 2⁻²⁹⁹`; `m₀ ≥ 65536 ≤ 116.80b` |

### Measured Hardware Benchmarks (`#![no_std]` Rust Reference Crate)

Single-threaded release timings measured on Apple M3 Max (`arm64`, `rustc 1.100.0`, `cargo test --offline --release -- --nocapture --test-threads=1`) from [`rust/archefold-bench/`](rust/archefold-bench/) (`4,962` `.rs` LOC [`3,390` `src/` + `1,572` `tests/`], `18/18` fail-closed tests [`2` `merkle.rs` 1-hot unit + `16` `parity_and_bench.rs` integration suites], `#![no_std]`, `#![forbid(unsafe_code)]`, `0` external crates, `0` floating-point ops; full methodology and Poseidon2 Merkle cap-pruned/deduplicated timings across all 5 full-scale `N_tot = 2²¹` profiles in [`docs/SPEC_AND_BANDWIDTH.md`](docs/SPEC_AND_BANDWIDTH.md#5-measured-no_std-rust-hardware-benchmarks-rustarchefold-bench)):

| Extension Tower | `F_p`-Muls | `mul` (`ns/op`) | `sq` (`ns/op`) | `inv` (`ns/op`) | Full `N_tot = 2²¹` (`8 MB`) `AF-64` Fold (R0 / `r=8` / `r=9`) & `N=2¹⁴` Micro-Pass |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **F<sub>p<sup>8</sup></sub>** (`u²−3, v²−u, w²−v`) | `27` | `40.84` | `43.93` | `319.03` | — *(`p⁸` cardinality budget caps Folded-RS MCA at `≤ 116.13b`)* |
| **F<sub>p<sup>9</sup></sub>** (`u³−u−4, v³−uv−2`) | **`36` (`-33.3%`)** | **`56.70`** | **`64.29`** | **`342.32`** | **`R0: 10.13 ms · r=8: 84.74 ms · r=9: 85.03 ms`** (`2¹⁴`: `75.25–78.60 μs/pass`) |
| **F<sub>p<sup>12</sup></sub>** (`u⁴−3, v³−v−4`) | `54` | `78.88` | `69.52` | `419.17` | `R0: 11.28 ms · r=8: 114.00 ms · r=9: 114.40 ms` (`2¹⁴`: `83.75–85.40 μs/pass`) |
| **Ratio F<sub>p<sup>12</sup></sub> / F<sub>p<sup>9</sup></sub>** | `1.50×` | **`1.39×`** | **`1.08×`** | **`1.22×`** | **`1.11×` (R0) · `1.35×` (`r=8/9` full `2²¹`)** · Full `H=15` `AF-64` dedup verify: **`3.99 ms` (`3,988 μs`), `86.05 KB` (`-34.7%`), `2,091` p (`-38.5%`)** |

### Three-Tier Obstruction Taxonomy

| Barrier Tier | Profile A (KoalaBear F<sub>p<sup>6</sup></sub> IRS) | Profile B (Binary `BF64.Ext3` IRS) | ArcheFold (`Arche-ArcFRS-KB12`) |
| :--- | :--- | :--- | :--- |
| **Tier I — Proof-Template Ceilings** *(100% Lean 4 kernel-verified)* | Order-2 `bo8` cap **`70.8312b`** (`small7000` `0` surplus at Dec 21 `70.59b`, terminal Order-2 stall at Dec 24 `70.64b` / `635,575` LOC); naive Order-3 triple wall **`72.00b`** (resultant degree `3.614e9 > p`, corroborated by Dec 25 5-coord Frobenius split `71.01b` / `412,482` LOC capping label degree at `3.172e6 < p`) | Unsheared GS `< 64.00b` (`m₀ ≤ 708,012` vs `708,013` tight dichotomy); `GradedShear` Farkas LP cap **`64.39b`** *(Dec 25 joint contact-degree split **`64.64b`**, `781` modules / `22.73 MB`)* | Bypasses pointwise IRS templates via full-order contiguous power arcs |
| **Tier II — Fixed-Field Subfield & Linearization Barriers** *(Lean 4 kernel-verified)* | `Budget₆ < p² / 16.51`; subfields `3.52e10×` over budget; Weil-6 rank collapse at **`74.88b`** (F<sub>p<sup>2</sup></sub>) & **`86.79b`** (F<sub>p<sup>3</sup></sub>) | Base field F<sub>2<sup>64</sup></sub> saturates `100%` (`1.0×`) of `2⁶⁴` budget (`d = 1 → 53.13b`, `d = 3 → 86.79b`) | Subfields submerged `> 2⁵⁷×`; **`91.96b`** (`< 2⁻²⁹⁹` MCA) & **`100.64b`** (`< 2⁻²⁸⁴` MCA) clear Tier I & II |
| **Tier III — Universal Impossibility Walls** *(explicit attack counterexamples)* | **`116.13 bits`** (`OrbitPencil`, `4.01×` fiber deficit at `115.46b`; matches F<sub>p<sup>8</sup></sub> `p⁸`-budget cap) | **`106.24 bits`** (degree `2²⁰ − 1` attack, `≥ 21.76b` below capacity) | Kernel-verified MCA reaches **`107.62b`** (`< 2⁻²⁶⁴`), **`117.14b`** (`< 2⁻¹⁷⁸`), **`118.17b`** (F<sub>p<sup>9</sup></sub>), & elementary single-Cramer cap **`122.32b`** (`< 2⁻¹³⁸`); Zone III `1`-word FRS reaches `125.14b → 127.64b` |

## Repository Structure & Theorem Index (`14` `.lean` Files, `12,585` LOC, `123` Audited / `376` Total Theorems)

| File | LOC | Audited Theorems | Scope |
| :--- | :---: | :---: | :--- |
| [`Arche.lean`](Arche.lean) | `19` | — (`0` tot) | Root library umbrella importing all `12` library proof modules (excludes `AxiomAudit` for clean downstream imports). |
| [`Arche/Profile/KoalaBear.lean`](Arche/Profile/KoalaBear.lean) | `52` | — (`1` tot) | KoalaBear prime `p = 2³¹ − 2²⁴ + 1`, 2-adicity, and budget definitions. |
| [`Arche/Profile/TowerWidthBounds.lean`](Arche/Profile/TowerWidthBounds.lean) | `347` | `6` (`[]` `0`-axiom, `20` tot) | Pure Lean 4 `Init` (`0` imports, `0` axioms) lazy `u64`/`u128` width-lifting bounds (`Fp3` `73.83%`, `Fp4` `98.44%`, `5`/`6`-lane wraparound witnesses, `Fp12` `u128` safety). |
| [`Arche/Cert/ZeroAxiomKernel.lean`](Arche/Cert/ZeroAxiomKernel.lean) | `1,604` | `14` (`[]` `0`-axiom, `80` tot) | Pure Lean 4 `Init` (`0` imports, `0` axioms) executable certificate kernel: quotient-lifted Bézout/Rabin tower irreducibility (`Fp4`, `Fp3`, `Fp12/Fp4`, `Fp9/Fp3`), exact-integer Farkas dual infeasibility (`bo8`, `small7000`, `GradedShear 6439`), and deduplicated `8.39 MB` Merkle full-oracle cap bounds. |
| [`Arche/Obstructions/Weil6.lean`](Arche/Obstructions/Weil6.lean) | `747` | `7` (`34` tot) | Flattened degree-`≤ 1` Weil-6 Hankel matrix, bad-mark annihilation, Frobenius subspaces F<sub>p<sup>2</sup></sub> / F<sub>p<sup>3</sup></sub>, and rank reduction (`weilSixBlock_subfield_rank_reduction`). |
| [`Arche/Obstructions/FixedFieldBounds.lean`](Arche/Obstructions/FixedFieldBounds.lean) | `367` | `7` (`10` tot) | Order-2 `bo8` `70.8312b` ceiling & `small7000` exhaustion, Order-3 `72.00b` triple deficits, `BF64.Ext3` `1.0×` saturation, exact `708,012 / 708,013` unsheared GS dichotomy, Farkas LP `GradedShear` `64.39b` ceiling, and binomial rational-pencil fiber bounds. |
| [`Arche/Obstructions/DecoupledPhaseDiagram.lean`](Arche/Obstructions/DecoupledPhaseDiagram.lean) | `1,355` | `7` (`[propext]`, `38` tot) | Uncut global decoupled `(m₀, s)` elementary single-Cramer phase-ceiling theorems across all `m₀ = 2^e \| 2^{21}` (`1 ≤ e ≤ 20`), all `1 ≤ s ≤ 2^e`, and all `t ≥ t_min` (`slotMCAFeasible128_mono_t`: `F_{p^6} ≤ 93.85b < F_{p^7} ≤ 111.45b < F_{p^8} ≤ 116.13b < F_{p^9} ≤ 118.17b < F_{p^{12}} ≤ 122.32b`, `e ≥ 16 ≤ 116.80b`). |
| [`Arche/ArcFRS/KoalaBear12.lean`](Arche/ArcFRS/KoalaBear12.lean) | `941` | `19` (`5` `[propext]` + `14` cl., `33` tot) | Primitive `2²¹`-st root `ω`, contiguous-arc non-collision vs. coset diagonal collision, `homSubmodule` pivot bound, F<sub>p<sup>6</sup></sub>…F<sub>p<sup>12</sup></sub> phase diagram, `m₀ ∈ {16 … 32,768}` centibit certificates, domain-guarded `frsRadius`, and strided radix-`2^ρ` / antipodal radix-`2` preservation. |
| [`Arche/ArcFRS/ShiftOperatorGeneralS.lean`](Arche/ArcFRS/ShiftOperatorGeneralS.lean) | `371` | `4` (`15` tot) | General-`s` multiplicative-coset shift-operator isomorphism `cosetShiftKerEquiv`, proving `dim_F ker L_{s,ζ} = (s - 1)(k / m₀)` and `\|ker L_{s,ζ}\| = \|F\|^{(s-1)(k/m₀)}`. |
| [`Arche/ArcFRS/ListDecoding.lean`](Arche/ArcFRS/ListDecoding.lean) | `408` | `5` (`13` tot) | Arbitrary-field single-word Folded-RS list-decoding closure (`exists_nonzero_frs_interpolant`, `frs_agreement_implies_evalShift_zero`, `folded_rs_single_word_list_decoding`). |
| [`Arche/ArcFRS/ParametricLinearAlg.lean`](Arche/ArcFRS/ParametricLinearAlg.lean) | `1,440` | `7` (`16` tot) | Parametric `F[Z] / RatFunc(F)` Cramer minor dichotomy (`poly_matrix_solution_specialization`), slot-to-block `d`-tuple evaluation counting, and `ℓ`-word Vandermonde polynomial lifting. |
| [`Arche/ArcFRS/AffineLineMCA.lean`](Arche/ArcFRS/AffineLineMCA.lean) | `2,141` | `29` (`10` `[propext]` + `19` cl., `58` tot) | **Bordered Single-Cramer Single-Challenge `ℓ`-Word & Predicate Curve MCA** (`folded_rs_curve_slot_mca`, `folded_rs_curve_slot_mca_of_pred`, `folded_rs_curve_mca`), canonical `AffineLineMCA` certificates (`folded_rs_affine_line_mca_cert`, `folded_rs_affine_line_slot_mca_cert`), and concrete instantiations across `m₀ ∈ {16 … 32,768}`, single-challenge `ℓ ∈ {256, 65536}`, and F<sub>p<sup>9</sup></sub> / F<sub>p<sup>7</sup></sub>. |
| [`Arche/Protocol/MultiRoundSoundness.lean`](Arche/Protocol/MultiRoundSoundness.lean) | `2,611` | `18` (`0 Real`, `58` tot) | Real-adversary adaptive `r`-round Route (ii) strided contiguous-arc IOP soundness (`AdaptiveStridedIOP`, `roundFoldErrorSet` `E_i`, `strided_reindex_preserves_far`, `omitted_inter_round_check_zero_oracle_attack_prob_one`), per-round `strided_round_affine_line_mca` bridge, concrete early-stopping chains `r ∈ {8, 9}` (`AF-64`) & `r ∈ {4, 5}` (`Decoupled 32768`, `r ≥ 6` UNSAT), and 3-regime `Q_FS = 2⁶⁴` rational Doob/Ville grinding + conjunct `(4)` end-to-end `AffineLineMCA`/`AdaptiveStridedIOP` capstone (`koala_kb12_multi_round_fiat_shamir_budget`). |
| [`Arche/AxiomAudit.lean`](Arche/AxiomAudit.lean) | `182` | `123` checks | Standalone `#print axioms` verification harness auditing all `123` flagship theorems (`20` zero-axiom `[]`, `22` `[propext]`, `81` classical). |
| [`rust/archefold-bench/`](rust/archefold-bench/) | `4,962` `.rs` (`3,390` src + `1,572` tests; `4,975` w/ `Cargo.toml`) | `18/18` tests (`2` unit + `16` int.) | Zero-dependency `#![no_std]` `#![forbid(unsafe_code)]` Rust reference crate (`Fp`, `Fp2`, `Fp3`, `Fp4`, `Fp4Bin`, `Fp8`, `Fp9`, `Fp12`, `StridedArcFolder`, `BilateralMerkleCap`, `DeduplicatedMultiProof`) with mandatory `expected_indices` binding, `LEAF_DOMAIN_TAG = 1` 64-B domain separation, `checked_merkle_add` / `checked_merkle_leaf_bytes` overflow-checked accounting, `15/15` 1-hot `MerkleError` reachability (`NonCanonicalFieldElement` at `Fp(KOALA_PRIME)` / `Fp(u32::MAX)`, `AccountingOverflow` at `usize::MAX`), and full-scale `N_tot = 2²¹` Apple M3 Max release benchmarks. |
| [`docs/SPEC_AND_BANDWIDTH.md`](docs/SPEC_AND_BANDWIDTH.md) | — | — | Exact piecewise bilateral unpruned, cap-pruned, deduplicated Round-0, and multi-round Route (i)/(ii) byte/hash accounting specification, F<sub>p<sup>6</sup></sub>…F<sub>p<sup>12</sup></sub> uncut phase diagram, and measured Rust benchmarks. |
| [`scripts/verify_pareto_ledger.py`](scripts/verify_pareto_ledger.py) | `1,140` | `16/16` MCA · `24/24` E2E | Deterministic zero-dependency exact integer/rational verifier checking all Rabin towers, `708,012 / 708,013` dichotomy, `16/16` strict FRS/MCA bounds, Section 3.4 phase ceilings, Section 4.2 table cells, and `24/24` multi-round early-stopping & Route (i)/(ii) E2E proof-byte checks. |
| [`scripts/verify_decoupled_frontier_unsat.py`](scripts/verify_decoupled_frontier_unsat.py) | `288` | `7/7` UNSAT | Exhaustive exact-integer UNSAT verifier certifying uncut global decoupled elementary MCA phase ceilings across `d ∈ {6..12}` (`s ≥ 257` ruled out analytically; `∀ t ≥ t_min`) with `4/4` 1-hot guard sabotage checks. |
| [`scripts/audit_theorem_hypotheses.py`](scripts/audit_theorem_hypotheses.py) | `608` | `123/123` + `4/4` pos-ctrl | Static/dynamic Lean hypothesis auditor checking all `123/123` audited theorems (`14` files, `167` balanced preconditions across `64` parameterized theorems, `0` forbidden tokens), `4/4` deterministic in-memory `inject_sabotage_positive_control` sabotage families, and `8/8` executable 1-deletion boundary counterexamples. |
| **Total Lean Core** | **`12,585`** | **`123` (`376` total)** | **100% kernel-checked coverage (`20` pure-`Init` `0`-axiom + `22` `[propext]` + `81` classical; `0 sorry`, `0 native_decide`, `0 Real`).** |

## Verification Epistemology

This repository maintains a strict boundary between theorems verified inside the Lean 4.36.0 kernel, empirical `#![no_std]` Rust / Python anchors, and out-of-scope extensions:

1. **Level 1 — 100% Kernel-Checked in This Repository (`12,585` LOC across `14` files, `123/123` Audited Theorems [`20` Pure-`Init` Zero-Axiom `[]`, `22` `[propext]`, `81` Classical], `376` Total Theorems):** Every numbered Theorem, Lemma, Proposition, and Corollary in the companion manuscript is verified inside Lean 4.36.0 (`Arche/AxiomAudit.lean`), including Weil-6 subfield rank collapse, `bo8` (`70.8312b`) and Order-3 (`72.00b`) limits, `BF64.Ext3` saturation, the exact `708,012 / 708,013` unsheared GS integer multiplicity dichotomy, `GradedShear` (`64.39b`) Farkas LP duality, general-`s` multiplicative-coset shift-operator isomorphism, uncut global decoupled `(m₀, s)` elementary single-Cramer phase ceilings (`F_{p^6}…F_{p^{12}}` across all `t ≥ t_min`), pure-`Init` `0`-axiom lazy `u64`/`u128` width-lifting & Bézout/Rabin/Farkas/`8.39 MB` Merkle cap certificates, unconditional single-challenge `ℓ`-word & predicate curve MCA (`< 2⁻³⁰⁹` through `122.32b` / `< 2⁻¹³⁸` on F<sub>p<sup>12</sup></sub>; `118.17b` / `< 2⁻¹⁴¹` on F<sub>p<sup>9</sup></sub>), and real-adversary adaptive `r`-round Route (ii) strided-arc IOP soundness (`r ∈ {8, 9}` `AF-64` and `r ∈ {4, 5}` `Decoupled 32768`, `r ≥ 6` UNSAT) with three-regime `Q_FS = 2⁶⁴` rational Doob/Ville Fiat–Shamir grinding bounds and end-to-end `AffineLineMCA` + `AdaptiveStridedIOP` capstone binding (`koala_kb12_multi_round_fiat_shamir_budget`).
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
  doi          = {10.5281/zenodo.25309576},
  url          = {https://github.com/arche-research/arche-fold},
  note         = {Lean 4.36.0 & \#![no\_std] Rust artifact (v1.2.0) archived at Zenodo DOI: 10.5281/zenodo.25309576; ORCID: 0009-0003-0636-4761}
}
```

## License

Copyright (c) 2026 Stella Tingjin Dong.

Dual-licensed under **[Apache-2.0](LICENSE-APACHE)** or **[MIT](LICENSE-MIT)** at your option.
