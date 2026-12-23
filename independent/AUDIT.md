- **Problem**: `PC-090645` (*Threshold of the Sweep Decoder for the 3D toric code: from 3.5e-16 to 1e-4*)
- **Candidate Package**: `./output/PC90645-verification.zip`
- **Problem Specification**: `./problem.json`
- **Independent Verification Script**: `./independent_audit_check.py`
- **Audit Date**: 2026-12-23

---

## Executive Summary

The candidate package proves that the synchronous trailing-vertex Sweep Decoder of Kubica and Preskill (`arXiv:1809.10145`) on the three-dimensional toric code over any periodic body-centered cubic (bcc) Delaunay triangulation $\mathcal{L} = V_{\mathrm{bcc}}/\Gamma$ of the $3$-torus with linear size $L \to \infty$ and $|\Delta_0(\mathcal{L})| = \mathrm{poly}(L)$ achieves an error-correction threshold

$$p_{\mathrm{th}} \;\ge\; \frac{3}{12500} \;=\; 2.4 \times 10^{-4} \;>\; 10^{-4},$$

using the explicit $S_3$-symmetric **Apex-Fan Sweep Rule** and linear time budget $T_{\max} = t_{m^*} < \frac{9}{40} L = O(L)$. Every mathematical step, combinatorial count, exact rational inequality, Lean 4.35.0 formal proof, bibliography entry, prior-art boundary, and PDF/archive hygiene check passed adversarial verification with zero defects.

---

## 1. Exact Specification Match vs `problem.json` and Kubica–Preskill (`arXiv:1809.10145`)

We compared `PC90645.tex`, `check.py`, and `PC90645.lean` word-for-word against `./problem.json` and the primary LaTeX source (`Toom_prl6.tex`) of Kubica and Preskill (`arXiv:1809.10145`):

1. **BCC Delaunay Lattice and Sweep Direction**:
   - `problem.json` specifies vertex set $V_{\mathrm{bcc}} = (2\mathbb{Z})^3 \cup (2\mathbb{Z}+1)^3$ as a triangulation of the $3$-torus of linear size $L$ with sweep direction $\vec{t} = (1,1,1)$ (`arXiv:1809.10145`, Appendix A and Appendix D.3, where $|\mathrm{St}_2(v)| = 36$, $c_D = 2$, $c_P = 3$, and $L$ is the shortest non-contractible graph-path length with $|\Delta_0(\mathcal{L})| = \mathrm{poly}(L)$).
   - Lemma 2.1 of `PC90645.tex` proves that $\Phi(x,y,z) = (x+y-z, x-y+z, -x+y+z)$ is a group isomorphism $\mathbb{Z}^3 \xrightarrow{\sim} V_{\mathrm{bcc}}$ satisfying $\vec{t}\cdot\Phi(x,y,z) = x+y+z$ and mapping the $6$ Kuhn $3$-simplices per unit cube onto congruent tetragonal disphenoids (edge lengths $\sqrt{3}, \sqrt{3}, \sqrt{3}, \sqrt{3}, 2, 2$) with circumradius $\sqrt{5}/2$ and strictly empty open circumspheres in $V_{\mathrm{bcc}}$ (`(2a-2)^2 + (2b-1)^2 + (2c)^2 >= 5`). Every vertex satisfies $|\mathrm{St}_1(v)| = 14$, $|\mathrm{St}_2(v)| = 36$, $|\mathrm{St}_3(v)| = 24$, and every face shares a vertex with $92$ other faces.
   - Theorem 1.1 covers **arbitrary** periodic quotients $\mathcal{L} = V_{\mathrm{bcc}}/\Gamma$ with $L = \min_{0 \neq \gamma \in \Gamma} d_{\mathcal{L}}(0,\gamma) \to \infty$ and $|\Delta_0(\mathcal{L})| = \mathrm{poly}(L)$, using $\|v\|_\infty \le d_{\mathbb{Z}^3}(0,v) \le 2\|v\|_\infty$ to obtain $R_{\mathrm{inj}} = \min_{0 \neq \gamma \in \Gamma} \|\gamma\|_\infty \in [L/2, L]$ without divisibility assumptions on $L$.
2. **Code, Noise, and Monotonicity on $p \in [0, p_0]$**:
   - Qubits reside on triangular faces $\Delta_2(\mathcal{L})$ with independent Pauli $Z$ errors at rate $p$ and noiseless $1$-cycle syndrome $\sigma^{(0)} = \partial_2 \epsilon \in C_1(\mathcal{L};\mathbb{F}_2)$.
   - Every probability bound in Proposition 3.2 (`eq:q3_bound`), Proposition 4.2 (`eq:rg_rec`), and Section 5.2–5.3 (`p_{-1a}`, `p_{-1b}`, `M[m,n]`) is a polynomial or positive rational series in $p$ with strictly non-negative coefficients. Therefore, the contraction certificate at $p_0 = 3/12500$ holds monotonically for **every** $p \in [0, 3/12500]$, matching `problem.json`'s supremum definition of $p_{\mathrm{th}}$.
3. **Synchronous Trailing-Vertex Sweep Rule and $T_{\max} = O(L)$**:
   - `problem.json` requires a member of the strictly trailing-vertex Sweep Rule family (`arXiv:1809.10145`, Algorithm and Appendix B, distinct from the Greedy Sweep Rule) and an explicit $T_{\max} = O(L)$.
   - In `PC90645.tex` (Definition 2.2) and `check.py` (`sweep_step`), a vertex $u$ fires **if and only if** $u \in V(\sigma^{(t)})$ has zero active incoming backward edges (`u not in bwd`), which forces $|S(u)| \in \{2, 4, 6\}$ because $\partial_1 \sigma^{(t)} = 0$.
   - For all $63$ non-empty even subsets $S \subseteq \{0,1\}^3 \setminus \{0\}$ with $m = \sup S$, $\varphi(u) = \{\tau_{u,d,m} : d \in S \setminus \{m\}\}$ satisfies $\varphi(u) \subseteq \mathrm{St}_2(u) \cap \uparrow(u)$, $(\partial_2 \varphi(u))|_u = \sigma|_u$, and $\Diamond(\varphi(u)) = \Diamond(\partial_2 \varphi(u)) = \Diamond(\sigma|_u)$, fulfilling both Appendix A(ii) and Appendix B(i)–(ii) of `arXiv:1809.10145`.
   - The step limit is explicitly stated as $T_{\max} = t_{m^*} < \frac{9}{40} L = O(L)$ where $m^* = \max\{n \ge 1 : 4 L_n < \frac{3}{10} R_{\mathrm{inj}}\}$.

---

## 2. Line-by-Line Mathematical and Combinatorial Audit

### 2.1 Attack Point A: Trailing-Vertex Survival and the Four-Polar Past-Cone Lemma (`Lemma 2.4`)

We checked every transition case for $w \in V_{t+1} = \Delta_0(\sigma^{(t+1)})$:

- **Clause (i)** ($\exists u_0 \in V_t$ with $w - u_0 \in F = \{0,1\}^3 \setminus \{0\}$):
  - If $w \notin V_t$: some trailing $u_0 \in V_t$ flipped a triangle containing $w \neq u_0$, so $w - u_0 \in F$.
  - If $w \in V_t$ and $w$ is **not** trailing at time $t$: by definition of trailing, $\sigma^{(t)}$ contains a backward edge $(u_0, w)$ with $w - u_0 \in F$. Since $(u_0, w) \in \sigma^{(t)}$, its endpoint $u_0$ lies in $\Delta_0(\sigma^{(t)}) = V_t$.
  - If $w \in V_t$ and $w$ **is** trailing at time $t$: $w$ fires $\varphi(w)$, and Proposition 2.3(ii) guarantees $(\partial_2 \varphi(w))|_w = \sigma^{(t)}|_w$, cancelling every edge of $\sigma^{(t)}$ incident to $w$ mod $2$. For $w$ to remain in $V_{t+1}$, some other trailing vertex $u_0 \in V_t \setminus \{w\}$ must flip a triangle touching $w$, giving $w - u_0 \in F$.
- **Clause (ii)** (for each $k \in \{1,2,3\}$, $\exists u_k \in V_t$ with $w - u_k \in \{0,1\}^3$ and $(u_k)_k = w_k$):
  - Note that $u_0, u_1, u_2, u_3$ are not required to be distinct, and $0 \in \{0,1\}^3$ is permitted in Clause (ii).
  - If $w \in V_t$ (including non-trailing survivors): setting $u_k = w \in V_t$ satisfies $w - u_k = (0,0,0) \in \{0,1\}^3$ and $(u_k)_k = w_k$.
  - If $w \notin V_t$: $w \in \Delta_0(\varphi(u)) \subseteq \{u\} \cup \{u+d : d \in S(u)\} \cup \{u+m\}$ for a trailing vertex $u \in V_t$. Because every $d \in S(u)$ corresponds to an active edge $(u, u+d) \in \sigma^{(t)}$, both $u \in V_t$ and $u+d \in V_t$ for all $d \in S(u)$. Thus the **only** possible new vertex outside $V_t$ is the apex $w = u + m$ ($m = \sup S(u)$). If $m_k = 0$, $u_k = u \in V_t$ works; if $m_k = 1$, some $e \in S(u)$ has $e_k = 1$, and $u_k = u + e \in V_t$ satisfies $w - u_k = m - e \in \{0,1\}^3$ (because $e \le m$ coordinate-wise) and $(u_k)_k = w_k$.
- Induction over $\Delta t$ steps (`polar_past_cone_iter` in `PC90645.lean`) yields `eq:polar_cor` without gaps.

### 2.2 Attack Point B: Stage 1 Exact Counts, Loopy Bitmask Tree DP, and the $\ge 7$-Face / Spectator Tail (`Section 3`)

1. **Exact Backward Dependence Cone (`Lemma 2.5`)**:
   - Verified that $\mathbf{1}[v \in V_t]$ depends only on $\sigma^{(0)} \cap \mathcal{E}_t(v)$ and hence on faces anchored in $v + [-t-1,0]^3$. Iterating the exact 1-step edge dependence map three times from $E_0(0)$ gives $|V(E_{t_2})| = 46$, $|V(E_{t_1})| = 101$, $|F_{t_1}| = 204$ (anchors in $[-2,0]^3$), and $F_{t_3} = \mathrm{Faces}([-3,0]^3)$ ($N = 1{,}224$ faces).
2. **Upward-Closed Witness Partition and $\ge 7$-Face / Spectator Completeness (`Proposition 3.2`)**:
   - In $G_B$, adjacency is defined by sharing a vertex in **all of $\mathbb{Z}^3$** (including vertices in $[-4,1]^3 \setminus [-3,0]^3$). Distinct connected components $K_1, \dots, K_r$ of $\epsilon_B = \epsilon \cap \mathrm{Faces}(B)$ in $G_B$ are therefore completely vertex-disjoint in $\mathbb{Z}^3$ at $t=0$.
   - Consequently, $\sigma^{(1)}(\bigsqcup_{i \in I} K_i) = \bigoplus_{i \in I} \sigma^{(1)}(K_i)$ holds identically for every sub-collection $I \subseteq \{1,\dots,r\}$. Any singleton component $\{f\}$ has $\sigma^{(1)}(\{f\}) = 0$ and never alters $\sigma^{(3)}$.
   - When $0 \in V_3(\epsilon_B)$, selecting an inclusion-minimal subset of components $\epsilon' = C_1 \sqcup \dots \sqcup C_m \subseteq \epsilon_B$ with $0 \in V_3(\epsilon')$ forces $|C_i| = s_i \ge 2$ for all $i$.
   - Every branch of the case split ($m=1$ with $s_1 \in \{4,5,6\}$ or $s_1 \ge 7$; $m \ge 2$ with colliding pair $(s_a, s_b) \in \{(\ge 4, \ge 2), (3,3), (3,2), (2,2)\}$, where $(2,2)$ forces a third component $C_c$ of size $\ge 2$ because all $2{,}352$ vertex-disjoint $(2,2)$ collisions satisfy $V_3(C_a \sqcup C_b) = \emptyset$) produces a subset $W \subseteq \epsilon' \subseteq \epsilon_B$ of $4, 5, 6,$ or $7$ **distinct** faces.
   - Because each witness event $\{W \subseteq \epsilon_B\}$ is **monotone increasing (upward-closed)** with exact probability $p^{|W|}$, the finite polynomial sum in `eq:q3_bound` rigorously bounds $\mathbb{P}_p[0 \in V_3(\epsilon_B)]$ across **all** subset sizes $|\epsilon_B| \in \{4, \dots, 1224\}$, including arbitrary spectator faces and arbitrary disconnected multi-cluster configurations (such as $(2)+(2)+(2)+(1)$, $(4)+(3)$, or large connected clusters pruned to a $7$-vertex subtree via leaf deletion).
3. **Audit of Subtractions in `compute_tree_bounds` on Loopy Graphs**:
   - We verified `get_K_excl(u, v)` algebraically (sequential single-element exclusion from subsets of $N(u)$ of sizes $1, 2, 3$ is exact for bitwise-OR histograms) and audited every subtraction in `T5_path`, `T6_cat`, `T6_spider`, `T6_path`, and `M6_conn`. Every subtraction removes only diagonal same-neighbor terms ($r = w$ in $N(v)$), leaving a manifestly non-negative sum over distinct neighbors of the center vertex/edge that counts every true embedded spanning tree at least once while cycle-induced leaf collisions contribute $\ge 0$.
   - Double-counting connected $(C_6, C_7)$ pairs with $C_6 \subset C_7$ yields $2 |\{\text{connected } 7\text{-clusters}\}| \le (6 D_{\max} - 10) |\{\text{connected } 6\text{-clusters}\}|$ because every $7$-tree has $\ge 2$ leaves and every connected $6$-subgraph has $\ge 5$ internal edges; with $D_{\max} = 92$, $(6\cdot 92 - 10)/2 = 271$ is exact.

### 2.3 Attack Point C: Stage 2 Block RG and Stage 3 Homology Peeling + Vitali Contraction (`Sections 4–5`)

1. **Stage 2 Causal Disjointness and Block Rounding**:
   - At $t_0 = 3$, anchor boxes $v + [-4,0]^3$ are disjoint whenever $\|v - v'\|_\infty \ge 5$ ($r=4, g=13 = 3r+1$).
   - At scale $n \ge 1$ ($L_n = 6 \cdot 5^{n-1}$, $t_1 = 16$, $t_{n+1} = t_n + 12 L_n - 2 \le 3 L_n - 1$), $D_n(Y) \subseteq L_n Y + [-3 L_n, L_n - 1]^3$ is disjoint whenever $\|Y_1 - Y_2\|_\infty \ge 4$ ($r=3, g=12$). Choosing $\Delta t = 12 L_n - 2$ ensures both $Z_j - Y_{i,j} \le 12$ and $\sum_j (Z_j - Y_{0,j}) \ge 10 = 3r+1$.
   - All witness anchor boxes lie in a cube of width $17 < R_{\mathrm{inj}}$ (single-vertex step) or $20 L_n - 1 < 4 L_{n+1} < R_{\mathrm{inj}}$ (block step), guaranteeing injectivity into $\mathcal{L}$ and exact mutual independence.
2. **Stage 3 Spacetime Homology Peeling (`Lemma 5.1`) and Topological Path Reduction (`Lemma 5.2`)**:
   - Removing size-$1$ components leaves $\epsilon + \rho(\epsilon)$ unchanged as a $2$-chain. Removing size-$2$ components $\mathcal{K}_2$ of $\epsilon_1$ satisfying $V_1(C) \cap V_1(C') = \emptyset$ for all $C' \neq C$ ensures $\{V_1(\epsilon_2)\} \cup \{V_1(C) : C \in \mathcal{K}_2\}$ are pairwise disjoint on $\mathcal{L}$, so steps $t=0$ and $t=1$ split additively mod $2$ and $V_2(C) = \emptyset$ gives $\sigma^{(t)}(\epsilon_1) = \sigma^{(t)}(\epsilon_2)$ for all $t \ge 2$. Each peeled $2$-cycle $C + \rho(C)$ has support in $\Diamond(C)$ of $\ell_\infty$-width $\le 2 < R_{\mathrm{inj}}$, lifts to a finite $2$-cycle in $\mathbb{Z}^3$, and bounds a $3$-chain by $H_2(\mathbb{R}^3;\mathbb{F}_2) = 0$.
   - In Lemma 5.2, a non-bounding $2$-cycle $Z \notin \mathrm{im}\,\partial_3$ has a vertex-connected component $Z_i \notin \mathrm{im}\,\partial_3$ whose $1$-skeleton contains a shortest closed walk of nonzero holonomy $\gamma \in \Gamma \setminus \{0\}$ (necessarily a simple cycle by additivity of holonomy). Midpoint splitting and truncating at the first step reaching $\ell_\infty$-norm $R_0 = \lfloor R_{\mathrm{inj}}/10 \rfloor$ yields $\tilde{\gamma} \subset [-R_0, R_0]^3$ with $\|\tilde{v}_q\|_\infty = R_0$ (since each Kuhn edge changes coordinates by $\in \{-1,0,1\}$).
3. **Stage 3 Bad-Box Cover, Universal Injectivity, Vitali Greedy Packing, and Infinite-Operator Contraction**:
   - Verified every dependence and footprint interval: $D_{-1a} = [-2,2], F_{-1a} = [0,4], p_{-1a} = 103{,}872 p^3$; $D_{-1b} = [-3,1], F_{-1b} = [-2,4], p_{-1b} = 1029 \cdot 204 \cdot 92 p^4$ (all $4$ faces belong to $C \sqcup C'$ with $C \cap C' = \emptyset$ inside width $4 < R_{\mathrm{inj}}$, hence $4$ distinct qubits); $D_0 = [-4,0], F_0 = [0,13]$; $D_n = [-3 L_n, L_n-1], F_n = [0, 13 L_n - 1]$.
   - Every $(s, X) \in \mathcal{C}$ (where $F_s(X) \cap [-R_0, R_0]^3 \neq \emptyset$) has $D_s(X) \subseteq [-R_0 - 16 L_{m^*-1} + 1, R_0 + L_{m^*-1} - 1]^3$, whose universal $\ell_\infty$-width is $2 R_0 + 17 L_{m^*-1} - 2 < (0.2 + 0.255) R_{\mathrm{inj}} = 0.455 R_{\mathrm{inj}} < \frac{1}{2} R_{\mathrm{inj}} < R_{\mathrm{inj}}$. Hence $\pi : \mathbb{Z}^3 \to \mathcal{L}$ is globally injective on $\bigcup_{(s,X) \in \mathcal{C}} D_s(X)$, making all Vitali-selected boxes in $\mathcal{I}$ mutually independent.
   - Verified the inflated widths $W_{-1a} = 12, W_{-1b} = 14, W_0 = 24, W_n = 21 L_n - 3$, the boundary-shell degree $\deg_{\mathrm{shell}}(m,n) = N_{\mathrm{out}}(m,n)^3 - N_{\mathrm{in}}(m,n)^3$ (including endpoint non-containment $\widetilde{F}_{s_k}(Y_k) \not\subseteq \widetilde{F}_{s_{k-1}}(Y_{k-1})$), the analytic bounds `eq:deg_up` ($\le 26^3$) and `eq:deg_down`, and the uniform contraction $(M w)_m \le \frac{1}{2} w_m$ for all $m \in \{-1a, -1b, 0, 1, \dots, \infty\}$.

---

## 3. Clean-Room Archive Reproduction and `remote_build` Lean 4.35.0 Replay

1. **Archive Checksums and Exact Python Reproduction**:
   - Unpacked `PC90645-verification.zip` into an isolated clean-room directory.
   - `shasum -a 256 -c SHA256SUMS`: all `7/7` files (`PC90645.lean`, `PC90645.pdf`, `PC90645.tex`, `README.md`, `check.py`, `checks.txt`, `lean_verification.log`) reported `OK`.
   - Ran `/usr/bin/python3 -B -W error check.py | diff -u checks.txt -`: `0`-byte diff, exit code `0`.
2. **Independent `remote_build` Lean 4.35.0 + `leanchecker` Replay**:
   - Copied only `PC90645.lean` to `./lean_env` on `remote_build`.
   - Compiled from scratch using `./lean_env -o PC90645.olean PC90645.lean` (`Lean version 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc`): `0` errors, `0` warnings, `0` `sorry`.
   - Replayed kernel environment via `leanchecker --verbose PC90645`: `replaying PC90645` succeeded cleanly.
   - Executed an independent `AuditCheckAxioms.lean` printing `#print axioms` on all `28` theorems: every theorem depends only on subsets of `[propext, Classical.choice, Quot.sound]` (`even_subset_count` uses `0` axioms; `apex_fan_sweep_valid` uses `[propext]`).
   - Verified scope division transparently documented in Section 6 of `PC90645.tex`: Lean proves the BCC bijection and Delaunay empty-circumsphere theorem, 63-subset Apex-Fan legality, 1-step and $\Delta t$-step Four-Polar Past-Cone theorems, block rounding, the Universal Four-Witness Dichotomy, $t_n \le 3 L_n - 1$, doubly-exponential and geometric RG decay, analytic shell-degree bounds, minimal-path operator contraction, and all rational threshold/Vitali contraction inequalities at $p_0 = 3/12500$, taking the finite 3D lattice enumeration integers verified from scratch by `check.py` as defined rational constants.
   - Immediately removed `./lean_env` and verified `test ! -d` (`REMOTE_CLEANUP_CONFIRMED`).

---

## 4. Independent Adversarial Simulator and Enumeration Cross-Check (`independent_audit_check.py`)

We wrote `./independent_audit_check.py` from scratch (importing **zero** candidate code) and ran it with `/usr/bin/python3 -B -W error` (runtime `22 s`, exit code `0`):

- **Test 1 (Direct BCC Geometry & KP Axioms)**: Solved exact rational circumcenters for all $6$ BCC disphenoids at the origin ($R^2 = 5/4$, zero interior BCC points, exact $4$ vertices on sphere), verified $(|\mathrm{St}_1|, |\mathrm{St}_2|, |\mathrm{St}_3|) = (14, 36, 24)$ and face degree $92$, and checked all Kubica–Preskill Appendix A(ii) and B(i)–(ii) conditions across all $128$ forward subsets ($63$ non-empty even subsets).
- **Test 2 (10,500+ Four-Polar Past-Cone Simulations & Exact $\mathbb{F}_2$ Torus Homology Peeling)**: Verified both 1-step and $\Delta t$-step Four-Polar Past-Cone inequalities across `10,000` random multi-face configurations and `500` high-density adversarial clusters (`21,715` evolution steps, `0` violations). Constructed the exact $\mathbb{F}_2$ row-echelon basis of $\mathrm{im}\,\partial_3$ on the periodic $3$-torus $(\mathbb{Z}/5\mathbb{Z})^3$ ($\mathrm{rank}(\partial_3) = 6 \cdot 5^3 - 1 = 749$) and verified Lemma 5.1 across `1,200` terminating configurations (`833` with peeled $2$-clusters and `300` planted non-contractible logical-error configurations), confirming $V_t(\epsilon_2) = V_t(\epsilon)$ for all $t \ge 2$ and $(\epsilon \oplus \rho(\epsilon)) \oplus (\epsilon_2 \oplus \rho(\epsilon_2)) \in \mathrm{im}\,\partial_3$ in `1,200/1,200` cases.
- **Test 3 (Independent Stage 1 Enumeration & 5,000 Adversarial Spectator Trials)**: Independently reproduced $|V(E_{t_2})| = 46$, $|V(E_{t_1})| = 101$, $|F_{t_1}| = 204$, $|F_{t_3}| = 1{,}224$, canonical $2$-clusters (`552`, `1,029 = 1,017 + 12`), vertex-disjoint $(2,2)$ collisions (`2,352 -> 1,014 -> 0`), canonical $3$-clusters (`34,624`, `114,837 + 1,301`, `29,886`), vertex-disjoint $(3,2)$ collisions (`427,026`), $M_2 = 41{,}157$, and $M_{4,\mathrm{polar}} = 24{,}098{,}808$; verified upper-bound soundness on `20` random loopy graphs; and verified on `5,000` adversarial multi-cluster + spectator trials (`572` `{0 in V_3}` triggers) that every `{0 in V_3}` configuration decomposes into a valid Proposition 3.2 witness.
- **Test 4 (Non-Bitpacked RG Counts & 53-Scale + Infinite-Tail Monotonicity)**: Recomputed $C_{2,\mathrm{sv}} = 105{,}735$ and $C_{2,\mathrm{blk}} = 2{,}054{,}010$ using plain Python tuples (no bit-packing) and verified $(M w)_m / w_m \le 0.43870132 \le 1/2$ explicitly across `53` scales (`-1a, -1b, 0, 1, ..., 50`) plus the infinite tail across $p \in \{0, 10^{-6}, 5\times 10^{-5}, 10^{-4}, 2\times 10^{-4}, 2.4\times 10^{-4}\}$.

---

## 5. 2018–2026 Prior-Art and Verbatim Citation Audit

Using `literature-search-arxiv`, `literature-search-openalex` (inspecting works citing `W2894247456` / `10.1103/PhysRevLett.123.020501` through December 2026), and web search, we confirmed that no prior work between 2018 and December 2026 established a rigorous threshold lower bound $\ge 10^{-4}$ (or exceeding the $1.3 \times 10^{-11}$ ceiling of the Kubica–Preskill chunk formula) for the Sweep Decoder on the 3D bcc toric code:

- Prior and related works checked via `literature-search-arxiv` and `literature-search-openalex`:
  - A. Kubica and J. Preskill, *Phys. Rev. Lett.* **123**, 020501 (2019) — https://arxiv.org/abs/1809.10145 / https://doi.org/10.1103/PhysRevLett.123.020501 (proved $3.46 \times 10^{-16}$).
  - M. Vasmer, D. E. Browne, and A. Kubica, *Sci. Rep.* **11**, 2027 (2021) — https://arxiv.org/abs/2004.07247 / https://doi.org/10.1038/s41598-021-81138-2 (rhombic dodecahedral lattice with boundaries via chunk decomposition + noisy simulations).
  - A. B. Aloshious and P. K. Sarvepalli, *IEEE Trans. Inf. Theory* **67**, 931–945 (2021) — https://arxiv.org/abs/1911.06056 / https://doi.org/10.1109/TIT.2020.3037042 (global peeling/matching decoder, not CA Sweep Decoder).
  - A. Dua, T. Jochym-O'Connor, and G. Zhu, *Quantum* **7**, 1122 (2023) — https://arxiv.org/abs/2201.03568 / https://doi.org/10.22331/q-2023-09-26-1122 (fractal surface codes).
  - T. R. Scruby and K. Nemoto, *Quantum* **7**, 1093 (2023) — https://arxiv.org/abs/2212.06985 / https://doi.org/10.22331/q-2023-08-29-1093 (probabilistic `p-flip` + belief propagation simulations on cubic lattice).
  - A. Ray, R. Laflamme, and A. Kubica (2023) — https://arxiv.org/abs/2304.03240 (numerical critical temperature of probabilistic sweep CA).
  - L. Paletta et al. (2026) — https://arxiv.org/abs/2603.02328 (2D toric code signal-exchange numerical study).
  - D. Ponarovsky (2026) — https://arxiv.org/abs/2610.38847 (cubical $(d,d')$-toric codes with $d', d-d' \ge 2$, i.e. $d \ge 4$, not 3D bcc toric code and no $\ge 10^{-4}$ bound).

All `7/7` bibliography items in `PC90645.tex` (`KubicaPreskill2019`, `VasmerBrowneKubica2021`, `Toom1980`, `VanDenBergKesten1985`, `GacsReif1988`, `Harrington2004`, `BravyiHaah2013`) were verified verbatim for authors, title, journal/book venue, volume, page/article numbers, year, and arXiv ID.

---

## 6. PDF Compilation and Package Hygiene Audit

- Recompiled `PC90645.tex` with `3` passes of `pdflatex -interaction=nonstopmode -halt-on-error`: clean `15`-page output (`612 x 792 pts`), `0` LaTeX/package warnings, `0` overfull or underfull boxes, and `0` undefined references or `??` markers in `pdftotext`.

---

## Final Defect Counts and Referee Decision

- **`P0` (Fatal mathematical gaps, false claims, quantifier mismatches, or prior-art collisions)**: `0`
- **`P1` (Repairable proof clarifications, missing edge-case lemmas, citation typos, or packaging/typesetting defects)**: `0`
- **Verdict**: **`APPROVED`**