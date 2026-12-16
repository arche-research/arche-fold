# ArcheFold (`Arche-ArcFRS-KB12`): Contiguous-Arc Folded Reed–Solomon over $\mathbb{F}_{p^{12}}$ — Formal Soundness & Honest Leaf-Bandwidth Pareto Ledger

## 1. Architectural Motivation & Mathematical Guardrails

In the KoalaBear interleaved Reed–Solomon benchmark over the sextic extension $\mathbb{F}_{p^6}$ ($p = 2,130,706,433 = 2^{31} - 2^{24} + 1$, domain $D = \mu_{2^{18}} \subset \mathbb{F}_p^\times$, rate $\rho = 1/2$, $128$ queries), the upstream Proximity Prize Profile A track is simultaneously boxed in from above by the community's formal `116.13b` adversarial upper-bound attack benchmark (`OrbitPencil` + `PrescribedTop`, $\delta^* = 122{,}369 / 262{,}144$) and from below by a hard structural proof ceiling at `70.8312 bits` for Order-2 `bo8` (`countBudget` $= \lfloor p^6 / 2^{128} \rfloor \approx 2^{57.9321} < p^2 / 16.51$):
1. **Sub-quadratic budget death zone in $\mathbb{F}_{p^6}$**: Any $2$-dimensional $\mathbb{F}_p$-rational bad locus (including the quadratic subfield $\mathbb{F}_{p^2}$ of size $p^2 \approx 4.54 \times 10^{18} = 16.51 \times \text{countBudget}_6$) or any order-$d \ge 3$ jet surface immediately exceeds $2^{-128} p^6$.
2. **1D base-field worst-case list collapse**: Pointwise interleaving $(C^{\bowtie 8})^{\bowtie 2}$ over $D \subset \mathbb{F}_p$ offers zero list-size reduction against worst-case base-field words $w \in \mathbb{F}_p^D$, reducing list bounds beyond $\delta > 1/3$ ($> 74.88\text{ bits}$) to an open problem for prime-field RS codes.

**ArcheFold (`Arche-ArcFRS-KB12`)** resolves both bottlenecks without relying on any unproven coding-theoretic conjectures by combining two orthogonal structural shifts:
1. **Contiguous Power-Arc Folding on a Full-Order $2^{21}$ Root of Unity**: Replace pointwise interleaving on $\mu_{2^{18}}$ with a single degree-$< k$ ($k = 2^{20}$) polynomial evaluated on $D = \{\omega^0, \omega^1, \dots, \omega^{2^{21}-1}\} \subset \mathbb{F}_p^\times$ where $\operatorname{ord}(\omega) = 2^{21} > k$ (enabled by $2^{24} \mid (p - 1)$), grouped into $N_{\text{col}} = 2^{21} / m_0$ **contiguous power arcs**
   $$A_j = \left(\omega^{m_0 j},\, \omega^{m_0 j + 1},\, \dots,\, \omega^{m_0 j + m_0 - 1}\right), \qquad 0 \le j < N_{\text{col}}.$$
2. **Degree-12 Extension Challenge Field $F = \mathbb{F}_{p^{12}}$**: Lift random folding/batching challenges from $\mathbb{F}_{p^6}$ to $\mathbb{F}_{p^{12}}$ ($|F| = p^{12} \approx 2^{371.8642}$), expanding the single-round $2^{-128}$ error budget to $\lfloor p^{12} / 2^{128} \rfloor \approx 2^{243.8642} \approx p^{7.8695}$.

## 2. Why Contiguous Power Arcs Succeed Where Multiplicative Coset Folding Collapses

Let $f(X) = \sum_{i=0}^{k-1} f_i X^i \in F[X]_{<k}$ and let $Q(X, Y_0, \dots, Y_{s-1}) = A_0(X) + \sum_{u=0}^{s-1} B_u(X) Y_u$ be a nonzero affine-linear Guruswami–Wang interpolation polynomial ($1 \le s \le m_0$) satisfying
$$R_f(X) := A_0(X) + \sum_{u=0}^{s-1} B_u(X)\, f(\omega^u X) = 0 \in F[X].$$
Let $v = \min\{\operatorname{ord}_{X=0}(B_u) : B_u \ne 0\}$ be the minimal trailing degree among the homogeneous blocks, and define the nonzero characteristic leading polynomial
$$P(Z) := \sum_{u=0}^{s-1} [X^v] B_u(X)\, Z^u \in F[Z], \qquad 0 \le \deg P \le s - 1.$$
Extracting $[X^{v+i}] R_f(X) = 0$ for each $0 \le i < k$ yields the exact upper-triangular coefficient recurrence:
$$P(\omega^i)\, f_i = -[X^{v+i}] A_0(X) - \sum_{j=0}^{i-1} \left(\sum_{u=0}^{s-1} [X^{v+i-j}] B_u(X)\, \omega^{u j}\right) f_j.$$

- **Contiguous-Arc Non-Degeneracy ($\operatorname{ord}(\omega) = 2^{21} > k = 2^{20}$)**: Because the map $i \mapsto \omega^i$ is **strictly injective** on $\{0, 1, \dots, k - 1\}$, the nonzero polynomial $P(Z)$ of degree $\le s - 1$ can vanish at **at most $s - 1$ indices** $i \in \{0, \dots, k - 1\}$. Every other coefficient $f_i$ is uniquely pinned as an affine-linear function of $(f_0, \dots, f_{i-1})$, confining all candidate codewords to an affine subspace $\mathcal{H} \subseteq F[X]_{<k}$ of dimension **$\dim_F \mathcal{H} \le s - 1$** (machine-verified in `Arche/ArcFRS/KoalaBear12.lean` as `folded_rs_interp_subspace_dim_le`). Moreover, shifting $x \mapsto \omega x$ breaks single-pole multiplicative-coset pencil attacks ($u(x) = c / (x^r - \alpha)$) because poles traverse a full $2^{21}$-cycle instead of trapping intra-column windows in a closed subgroup orbit.
- **Multiplicative-Coset Periodic Collision ($\zeta^{m_0} = 1$, $m_0 \ll k$)**: If columns are instead formed as multiplicative cosets $x_j \cdot \{1, \zeta, \dots, \zeta^{m_0 - 1}\}$ with $\zeta^{m_0} = 1$, then $i \mapsto \zeta^i$ is periodic modulo $m_0$. Even for $s = 2$ and $Q(X, Y_0, Y_1) = Y_1 - Y_0$ ($P(Z) = Z - 1$), $P(\zeta^i) = \zeta^i - 1 = 0$ vanishes on **all $k / m_0 = 2^{20} / m_0$ multiples of $m_0$** ($16,384$ indices at $m_0 = 64$), causing the solution space dimension to blow up from $\le 1$ to $\ge 2^{20} / m_0$ (formalized as `coset_folding_diagonal_collision` in `Arche/ArcFRS/KoalaBear12.lean`).

## 3. $\mathbb{F}_{p^{12}}$ Budget Escape, Exact FRS Radius Audit & Explicit List-Size Bounds

### 3.1 `KB6` (`Ext6`) vs. `KB12` (`Ext12`) Single-Round $2^{-128}$ Budget Comparison

| Metric | `KB6` (`Ext6`) ($\mathbb{F}_{p^6}$, Sextic Baseline) | `KB12` (`Ext12`) ($\mathbb{F}_{p^{12}}$, ArcheFold (`Arche-ArcFRS-KB12`)) | Structural Consequence |
| :--- | :--- | :--- | :--- |
| Field size $|F|$ | $p^6 \approx 2^{185.9321}$ ($24\text{ B}$) | $p^{12} \approx 2^{371.8642}$ ($48\text{ B}$) | Quadratic extension over $\mathbb{F}_{p^6}$ |
| $2^{-128}$ count budget $\lfloor |F| / 2^{128} \rfloor$ | $2.750 \times 10^{17} \approx 2^{57.9321}$ | $2.573 \times 10^{73} \approx 2^{243.8642}$ | Expands budget by $2^{185.93}$ ($\approx p^{7.87}$) |
| Budget in powers of $p$ | $p^{1.8695} < p^2 / 16.51$ | $p^{7.8695} > 2^{26} \cdot p^7$ | Escapes sub-quadratic $p^2$ death zone |
| Union of all proper subfields | $p^3 + p^2 - p \approx 2^{92.97}$ ($3.52 \times 10^{10} \times$ budget) | $\sum_{d \in \{1,2,3,4,6\}} p^d \approx 2^{185.93}$ | Proper subfields $< 2^{-57.93}$ of budget |

### 3.2 Exact Decoding Radius & Correction of Heuristic-$s$ Suboptimality

For rate $\rho = k / N = 1/2$ ($N = 2^{21}, k = 2^{20}, N_{\text{col}} = 2^{21}/m_0$) and window parameter $1 \le s \le m_0$ ($w = m_0 - s + 1$ equations per column, $E = N_{\text{col}} w$ total equations), inhomogeneous affine-linear interpolation $Q(X, Y_0, \dots, Y_{s-1}) = A_0(X) + \sum_{u=0}^{s-1} B_u(X) Y_u$ ($\deg A_0 \le D + k - 1$, $\deg B_u \le D$) has $(s + 1) D + k + s > E$ unknowns (with $D + k - 1 < E$ whenever $2s - 2 < m_0$, guaranteeing $(B_0, \dots, B_{s-1}) \ne 0$). This yields:
- **Asymptotic Guruswami–Wang radius**:
  $$\delta_{\text{FRS}}(m_0, s) = \frac{s}{s + 1}\left(1 - \frac{m_0}{2(m_0 - s + 1)}\right).$$
- **Exact finite-length ($N = 2^{21}, k = 2^{20}$) discrete radius**:
  $$D = \left\lfloor \frac{E - k - s}{s + 1} \right\rfloor + 1, \qquad A_{\min} = \left\lfloor \frac{D + k - 1}{m_0 - s + 1} \right\rfloor + 1, \qquad \delta_{\text{disc}}(m_0, s) = 1 - \frac{A_{\min}}{N_{\text{col}}}.$$

**Audit Correction on Heuristic $s \approx \sqrt{m_0}$ vs. True Optimum $s^*$**:
- At **$m_0 = 64$**: Plugging heuristic $s = 9$ into $\delta_{\text{FRS}}(64, 9) = \frac{9}{10}(1 - \frac{64}{112}) = \frac{27}{70} \approx 0.385714$ gives $-128 \log_2(43/70) = \mathbf{89.9863\text{ bits}}$ ($< 90\text{ bits}$), because $s = 9$ overshoots the finite-$m_0$ optimum. Optimizing $s$ at $m_0 = 64$ gives **$s^* = 6$**, where $\delta_{\text{FRS}}(64, 6) = \frac{6}{7}(1 - \frac{64}{118}) = \frac{162}{413} \approx 0.392252$, achieving **`91.9622 bits`** (`91.9593 bits` discrete at $N = 2^{21}$). Even after reserving list-decoding slack $\varepsilon = 2^{-10} \approx 0.000977$ (or up to $\varepsilon \le 0.001193$), $m_0 = 64, s^* = 6$ certifies **`91.67 bits > 91.60 bits`**.
- At **$m_0 = 128$**: At $s = 12$, $\delta_{\text{FRS}}(128, 12) = \frac{12}{13}(1 - \frac{128}{234}) = \frac{212}{507} \approx 0.418146$ gives **`100.0027 bits`** asymptotically and **`99.9852 bits`** at finite length $N = 2^{21}$ ($A_{\min} = 9,534 / 16,384$). Optimizing $s$ at the **same** $m_0 = 128$ gives **$s^* = 10$**, where $\delta_{\text{FRS}}(128, 10) = \frac{10}{11}(1 - \frac{128}{238}) = \frac{50}{119} \approx 0.420168$ achieves **`100.6455 bits`** (`100.6449 bits` finite-length discrete; **`100.33 bits > 100.00 bits`** after reserving $\varepsilon = 2^{-10}$ list-decoding slack, with slack headroom up to $\varepsilon \le 0.002030$). Across all integers $(m_0, s)$, the exact minimal folding width achieving $\ge 100.00\text{ bits}$ under $\delta_{\text{FRS}}$ is **`(m_0 = 121, s = 9)`** ($\delta = 189/452$, `100.0013 bits`), while $m_0 \le 120$ peaks at `99.9110 bits` (`m_0 = 120, s = 9`).

### 3.3 Machine-Verified Unconditional Affine-Line MCA over $\mathbb{F}_{p^{12}}$ (Kernel-Checked in `v1.1.0`)

Rather than relying on unproven proximity-gap conjectures or even requiring external list-size intersection bounds ($|\Lambda| \le s^*$), `v1.1.0` directly closes **unconditional two-word affine-line Mutual Correlated Agreement (MCA)** in pure Lean 4.36.0 (`Arche/ArcFRS/ListDecoding.lean`, `Arche/ArcFRS/ParametricLinearAlg.lean`, `Arche/ArcFRS/AffineLineMCA.lean`, `3,774` LOC, `0 sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only):
1. **Universal Arbitrary-Field Theorem (`folded_rs_affine_line_mca`)**: Given any finite field $F$, $1 \le s \le m_0$, injective evaluation points, injective $i \mapsto \omega^i$ on $\mathrm{Fin}\,k$, and interpolation parameters $(D_0, D_1, t)$ with $(k - 1)/m_0 < t$, lifting the affine-line interpolation system $u_0 + Z u_1$ into $F[Z] \hookrightarrow \mathrm{RatFunc}(F)$, applying Cramer specialization (`poly_matrix_solution_specialization`), $d$-tuple full-rank evaluation counting (`good_eval_tuples_card_lower`), local coordinate elimination, and $k$-node Lagrange affine lifting (`rational_agreement_forces_affine_in_Z`) proves that whenever the good-challenge count exceeds
   $$\mathrm{Err}(N, m_0, s, k, t) = \frac{(k + 1) N (m_0 - s + 1) \cdot \mathrm{gap}^{s - 1} + N (s k N (m_0 - s + 1) + 1) (N m_0)^{s - 1}}{\mathrm{gap}^{s - 1}}, \qquad \mathrm{gap} = t - \lfloor (k - 1)/m_0 \rfloor,$$
   there exist global degree-$< k$ polynomials $f_0, f_1$ and a shared block set $S$ with $|S| \ge t$ agreeing simultaneously with $u_0$ and $u_1$ across all $m_0$ slots of every block in $S$.
2. **Exact KoalaBear $\mathbb{F}_{p^{12}}$ Contiguous-Arc Instantiations (Pure-Integer Kernel Certificates)**:
   - **Tier 1 (`ArcheFold-64`, $N = 2^{15}, m_0 = 64, s = 6, k = 2^{20}, t = 19{,}915 \implies \ge 91.95\text{b}$)**: `archeFold_tier1_m64_s6_contiguous_arc_mca` certifies unconditional affine-line MCA error **$< 2^{-267} \ll 2^{-128}$** (`+139 bits` of safety margin).
   - **Tier 2 (`ArcheFold-128`, $N = 2^{14}, m_0 = 128, s = 10, k = 2^{20}, t = 9{,}500 \implies \ge 100.64\text{b}$)**: `archeFold_tier2_m128_s10_contiguous_arc_mca` certifies unconditional affine-line MCA error **$< 2^{-217} \ll 2^{-128}$** (`+89 bits` of safety margin).
3. **Optional External List-Size Refinements (Chen–Zhang STOC'25 / Srivastava SODA'25)**: Explicit single-word list-size bounds ($|\Lambda| \le s^*$ via Chen–Zhang relaxed generalized Singleton bounds, or $(k_{\text{par}} - 1)^2 + 1$ via Srivastava folded Wronskians) remain complementary for slack-budgeted multi-round and small-field analyses, and are scheduled alongside multi-word $L$-batch curve MCA and full `ArkLib` `ProtocolClaim` wiring in Milestone 1 of the updated public roadmap.

## 4. Honest Full-Spectrum Leaf-Bandwidth Pareto Ledger

### 4.1 Baseline Anchors (`KB6` Extension-Field vs. Same-Unit Base-Field Pricing at 128-bit Target)
- Domain size $N_{\text{col}} = 2^{18}$ (Merkle depth $18 \implies 18 \times 32\text{ B} = 576\text{ B}$ SHA-256/Blake3 path).
- **Extension-Field Oracle Baseline (`72.5b` Toy)**: $8$ interleaved $\mathbb{F}_{p^6}$ symbols $\times 24\text{ B} = 192\text{ B}$ leaf $\implies 768\text{ B/query}$; at $72.5\text{ bits}$ per $128$ queries, $q_{128} = \lceil 128 / (72.5 / 128) \rceil = \mathbf{226\text{ queries}}$:
  $$\text{ProofSize}_{\text{KB6-Ext, 72.5b}} = 226 \times (192 + 576)\text{ B} = \mathbf{173,568\text{ B}} = \mathbf{173.57\text{ KB}}\ (169.50\text{ KiB}).$$
- **Same-Unit Base-Field Oracle Baselines (`4 B/symbol`, matching `ArcheFold` Round-0 leaves)**: $8$ interleaved $\mathbb{F}_p$ symbols $\times 4\text{ B} = 32\text{ B}$ leaf $\implies 608\text{ B/query}$:
  - At `69.86b` ($q_{128} = 235$): $235 \times 608\text{ B} = \mathbf{142,880\text{ B}} = \mathbf{142.88\text{ KB}}$ ($139.53\text{ KiB}$);
  - At the `bo8` ceiling `70.8312b` ($q_{128} = 232$): $232 \times 608\text{ B} = \mathbf{141,056\text{ B}} = \mathbf{141.06\text{ KB}}$ ($137.75\text{ KiB}$);
  - At hypothetical `72.50b` ($q_{128} = 226$): $226 \times 608\text{ B} = \mathbf{137,408\text{ B}} = \mathbf{137.41\text{ KB}}$ ($134.19\text{ KiB}$).

### 4.2 Honest Round-0 Contiguous-Arc FRS Bandwidth Table ($N = 2^{21}, k = 2^{20}, \rho = 1/2$)

Each opened column $j \in [0, 2^{21}/m_0)$ transmits **all $m_0$ base-field evaluations** (`4 * m_0` bytes, 32-bit KoalaBear words) plus a $32$-byte-per-level Merkle authentication path of depth $\log_2(2^{21} / m_0) = 21 - \log_2 m_0$ (unpruned worst-case independent path bound; decimal $\text{KB} = 10^3\text{ B}$, binary $\text{KiB} = 1024\text{ B}$ shown alongside):

| $m_0$ | $s^*$ | Exact $\delta_{\text{FRS}}$ | $B_{\text{FRS}}$ (128q, raw / $\varepsilon=2^{-10}$) | $q_{128}$ (raw / $\varepsilon$) | Leaf `4*m_0` | Merkle Path | Total Proof KB (KiB) | Net vs `KB6-Ext` (`173.57 KB`) / `KB6-Base bo8` (`141.06 KB`) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **16** | $3$ | $9/28 \approx 0.3214$ | $71.61\text{b} / 71.34\text{b}$ | $229 / 230$ | $64\text{ B}$ | $544\text{ B}$ ($d=17$) | $139.23\text{ KB}$ ($135.97\text{ KiB}$) | $-34.34\text{ KB} \; / \; -1.82\text{ KB}$ |
| **32** | $4$ | $52/145 \approx 0.3586$ | $82.02\text{b} / 81.74\text{b}$ | $200 / 201$ | $128\text{ B}$ | $512\text{ B}$ ($d=16$) | $128.00\text{ KB}$ ($125.00\text{ KiB}$) | $-45.57\text{ KB} \; / \; -13.06\text{ KB}$ |
| **64** | **$6$** | **$162/413 \approx 0.3923$** | **$91.96\text{b} / 91.67\text{b}$** | **$179 / 179$** | **$256\text{ B}$** | **$480\text{ B}$ ($d=15$)** | **$131.74\text{ KB}$ ($128.66\text{ KiB}$)** | **$-41.82\text{ KB} \; / \; -9.31\text{ KB}$ (`-6.6%`)** |
| **128** | **$10$** | **$50/119 \approx 0.4202$** | **$100.65\text{b} / 100.33\text{b}$** | **$163 / 164$** | **$512\text{ B}$** | **$448\text{ B}$ ($d=14$)** | **$156.48\text{ KB}$ ($152.81\text{ KiB}$)** | **$-17.09\text{ KB} \; / \; +15.42\text{ KB}$ (`+10.9%`)** |
| **256** | $14$ | $322/729 \approx 0.4417$ | $107.63\text{b} / 107.31\text{b}$ | $153 / 153$ | $1024\text{ B}$ | $416\text{ B}$ ($d=13$) | $220.32\text{ KB}$ ($215.16\text{ KiB}$) | $+46.75\text{ KB} \; / \; +79.26\text{ KB}$ (bloats!) |
| **512** | $21$ | $413/902 \approx 0.4579$ | $113.06\text{b} / 112.73\text{b}$ | $145 / 146$ | $2048\text{ B}$ | $384\text{ B}$ ($d=12$) | $352.64\text{ KB}$ ($344.38\text{ KiB}$) | $+179.07\text{ KB} \; / \; +211.58\text{ KB}$ (explodes!) |

*(Note: At $m_0 = 64, s^* = 6$, exact rational arithmetic confirms $(1 - (\delta_{\text{FRS}} - 2^{-10}))^{179} \cdot 2^{128} \le 1$, so $q_{128}$ remains $179$ (`131.74 KB`) even after reserving $\varepsilon = 2^{-10}$ slack. At $m_0 = 128, s^* = 10$, the post-slack query count is $q_{128} = 164$, giving $164 \times 960\text{ B} = \mathbf{157.44\text{ KB}}$.)*

### 4.3 Pareto Verdict & Engineering Boundary Conditions

1. **Dual Sweet Spots & Apples-to-Apples Base-Field Verdict**:
   - **$m_0 = 64$ (`ArcheFold-64`, `91.67–91.96 bits`, `131.74 KB`)**: Optimal high-security / low-bandwidth operating point. Cuts proof size by **`41.82 KB` ($24.1\%$)** vs. the `KB6` extension-field baseline **and still saves `9.31 KB` ($6.6\%$)** vs. the same-unit base-field `bo8` ceiling (`141.06 KB`, `70.83b`) while jumping $+21.1\text{ bits}$ in 128-shot proximity soundness.
   - **$m_0 = 128$ (`ArcheFold-128`, `100.33–100.65 bits`, `156.48–157.44 KB`)**: Optimal $100+\text{ bit}$ 128-shot operating point, saving **`16.13–17.09 KB`** vs. the `KB6` extension-field baseline, or paying only **`+15.42 KB` ($+10.9\%$)** over the base-field `bo8` ceiling to gain $+29.8\text{ bits}$ and cross the $100\text{-bit}$ threshold.
   - **$m_0 \ge 256$ Crossover Failure**: Doubling $m_0$ from $128 \to 256$ saves only $32\text{ B}$ of Merkle path and $10$ queries, while adding $+512\text{ B}$ of leaf payload per query, inflating proof size to **`220.32 KB`**.
2. **Base-Field Round-0 Oracle vs. Extension-Field Oracles**:
   The `4 * m_0` byte leaf cost holds strictly when the committed Round-0 codeword is a **base-field** ($\mathbb{F}_p$) witness polynomial batch-tested via $\mathbb{F}_{p^{12}}$ linear combinations/quotients (the standard IOPP/PCS setting where trace columns live in $\mathbb{F}_p$). If a standalone commitment directly stores $\mathbb{F}_{p^{12}}$ elements in its Round-0 leaves ($48\text{ B}$ per symbol), leaf payload becomes $48 m_0\text{ B}$, shifting the minimum-size folding factor down to small arity.
3. **Multi-Round Folding Compatibility & Algebraic Boundary (No Unsound Local $m_0$-to-$1$ Degree Collapse)**:
   Because contiguous arcs $A_j = \{\omega^{m_0 j + r} : 0 \le r < m_0\}$ are **not** multiplicative cosets of $\mu_{m_0}$, opening a single arc $A_j$ does **not** locally evaluate a degree-$< 2^{20}/m_0$ folded polynomial (standard $X^{m_0}$-coset folding touches $m_0$ points spread across $m_0$ distinct arcs, and because $\omega^{m_0} \ne 1$, no local invertible family $M_j \in \mathrm{GL}_{m_0}(F)$ maps $F[X]_{<2^{20}}$ locally onto $(\mathrm{RS}[\mu_{2^{21}/m_0}, 2^{20}/m_0])^{m_0}$). Algebraically sound multi-round deployment therefore follows one of two routes:
   - **(a) Antipodal Arc-Preserving Radix-2 Folding**: Since $D = \langle \omega \rangle = \mu_{2^{21}}$ and $-1 = \omega^{2^{20}}$, pairing antipodal arcs $A_j$ and $A_{j + N_{\text{col}}/2} = -A_j$ performs $m_0$ simultaneous radix-2 folds whose next-round nodes $((\omega^{m_0 j + r})^2)_{r=0}^{m_0 - 1} = (\omega_1^{m_0 j + r})_{r=0}^{m_0 - 1}$ **strictly preserve contiguous power-arc geometry** on $\omega_1 = \omega^2$ ($\operatorname{ord}(\omega_1) = 2^{20} > k_1 = 2^{19}$), keeping Guruswami–Wang list decoding active in inner rounds (at the cost of opening $\{A_j, -A_j\}$ per query, or pre-pairing antipodal $m_0 = 32$ leaves).
   - **(b) Round-0 Multi-Column Batching + Open Multi-Round Bridge**: Use `ArcheFold` as a Round-0 high-security proximity batching layer for wide base-field trace matrices, treating optimal query/bandwidth bridging between contiguous-arc commitments and multiplicative-subgroup inner FRI/STIR rounds as an explicit open design and formalization frontier beyond this Round-0 specification.
