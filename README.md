# PC-090645: Threshold of the Sweep Decoder for the 3D Toric Code ($p_{\mathrm{th}} \ge 2.4 \times 10^{-4}$)

## Problem Addressed
Prove a rigorous lower bound $p_{\mathrm{th}} \ge 10^{-4}$ for the Sweep Decoder of Kubica and Preskill (Phys. Rev. Lett. **123**, 020501 (2019), arXiv:1809.10145) on the 3D toric code with qubits on triangular faces of the body-centered cubic (bcc) lattice $V_{\mathrm{bcc}} = (2\mathbb{Z})^3 \cup (2\mathbb{Z}+1)^3$ (triangulation of the 3-torus of linear size $L$, sweep direction $\vec{t} = (1,1,1)$, independent phase-flip noise of rate $p$, perfect syndrome extraction, and $T_{\max} = O(L)$).

## Main Result
Using the **Apex-Fan Sweep Rule**—an explicit, deterministic, $S_3$-symmetric member of the Kubica–Preskill Sweep Rule family (Appendix B)—and time budget $T_{\max} = t_{m^*} < \frac{9}{40} L = O(L)$, we prove:
$$p_{\mathrm{th}} \;\ge\; \frac{3}{12500} \;=\; 2.4 \times 10^{-4}.$$
This surpasses the $10^{-4}$ target by a factor of $2.4$ and improves upon the previously proved bound $3.46 \times 10^{-16}$ by nearly twelve orders of magnitude.

## Proof Architecture
1. **BCC-to-Kuhn Delaunay Isomorphism & Apex-Fan Sweep Rule (`PC90645.tex` §2):** The linear map $\Phi(x,y,z) = (x+y-z, x-y+z, -x+y+z)$ maps $\mathbb{Z}^3$ bijectively onto $V_{\mathrm{bcc}}$ and identifies the Kuhn triangulation with the unique Delaunay triangulation of $V_{\mathrm{bcc}}$, with $\vec{t}\cdot\Phi(x,y,z) = x+y+z$. At any trailing vertex $u$ with even forward edge set $S \subseteq \{0,1\}^3 \setminus \{0\}$ and $m = \sup S$, flipping $\varphi(u) = \{\tau_{u,d,m} : d \in S \setminus \{m\}\}$ strictly satisfies Kubica–Preskill Appendix A(ii) and B(i)–(ii) and creates at most the single apex vertex $u+m$.
2. **Exact Four-Polar Past-Cone Domination & Stage 1 (`PC90645.tex` §2–§3):** Every active vertex at time $t+1$ has four past-cone ancestors in $V_t$ with zero positive coordinate expansion. Combining exact $k \le 3$ cluster dynamics, the exact $t=1$ Collision-Vertex Theorem (all $2{,}352$ vertex-disjoint $(2,2)$ collisions vanish by $t=3$; $427{,}026$ vertex-disjoint $(3,2)$ collisions at $0$), and exact $16$-state bitmask DP on 4-polar-filtered spanning trees of the exact $1{,}224$-face dependence box $B = [-3,0]^3$ proves $q_3(p_0) = \mathbb{P}_{p_0}[0 \in V_3] \le 8.54697 \times 10^{-8}$.
3. **Hybrid Polar Renormalization Group & Termination (`PC90645.tex` §4):** One single-vertex polar step ($t_0 = 3 \to t_1 = 16$, $C_{2,\mathrm{sv}} = 105{,}735$) followed by a $5$-scale block polar recursion ($r=3, b=5, g=12$, $L_n = 6 \cdot 5^{n-1}$, $t_{n+1} = t_n + 12 L_n - 2 \le 3 L_{n+1} - 1$, $C_{2,\mathrm{blk}} = 2{,}054{,}010$) yields doubly-exponential decay ($\eta_6 < 10^{-14}$) and stretched-exponential suppression of non-termination by $T_{\max} = O(L)$.
4. **Spacetime Homology Peeling, Vitali Packing & Zero Logical Error (`PC90645.tex` §5):** Peeling isolated $1$-face and spacetime-isolated $2$-face components preserves homology modulo $\mathrm{im}\,\partial_3$. On any torus quotient $\mathcal{L} = \mathbb{Z}^3 / \Gamma$ (no divisibility assumption on $L$), Vitali Greedy Packing extracts mutually independent bad boxes with exact boundary-shell degree $N_{\mathrm{out}}^3 - N_{\mathrm{in}}^3$ and exact power $p_s^1$ (no square-root or BK loss). An explicit rational positive weight vector certifies $(M w)_m \le \frac{1}{2} w_m$ for every row $m \in \{-1a, -1b, 0, 1, \dots, \infty\}$.

## Contents
- `PC90645.tex` / `PC90645.pdf`: Complete self-contained mathematical proof.
- `check.py`: Pure Python 3 standard-library deterministic verifier (exact integer & `fractions.Fraction` arithmetic, $\approx 6.3\,\mathrm{s}$).
- `checks.txt`: Deterministic stdout captured from `python3 -B check.py`.
- `PC90645.lean`: Lean 4.35.0 + Mathlib formalization of all core geometric, combinatorial, RG, and infinite-operator contraction theorems (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `lean_verification.log`: Full Lean 4.35.0 compilation, `leanchecker --verbose`, and `#print axioms` output.
- `SHA256SUMS`: SHA-256 checksums for all deliverable files.

## One-Command Offline Reproduction
```bash
shasum -a 256 -c SHA256SUMS
python3 -B check.py | diff -u checks.txt -
```
To recompile the PDF (requires `pdflatex` with `amsmath`, `amssymb`, `amsthm`, `booktabs`, `enumitem`, `hyperref`):
```bash
pdflatex -interaction=nonstopmode -halt-on-error PC90645.tex
pdflatex -interaction=nonstopmode -halt-on-error PC90645.tex
```
To re-verify the Lean 4.35.0 formalization in any Lean 4.35.0 + Mathlib environment:
```bash
lean -o PC90645.olean PC90645.lean && leanchecker --verbose PC90645
```
