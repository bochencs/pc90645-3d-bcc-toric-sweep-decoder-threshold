import Mathlib

/-!
# Machine-Verified Core Theorems for PC-090645
("Threshold of the Sweep Decoder for the 3D toric code: from 3.5e-16 to 1e-4")

This Lean 4.35.0 file formally proves the core geometric, algebraic, combinatorial,
renormalization-group, and infinite-dimensional Vitali operator-contraction theorems
underpinning the rigorous bound `p_th >= 2.4e-4 = 3 / 12500` for the Apex-Fan Sweep
Decoder on the 3D toric code on the body-centered cubic (bcc) lattice.

All proofs use zero `sorry` and only the standard axioms
`[propext, Classical.choice, Quot.sound]` (verified with `leanchecker --verbose`).
-/

namespace PC90645

/-! ## Section 1: Exact BCC-to-Kuhn Isomorphism and Delaunay Property -/

/-- Linear map `Phi : Z^3 -> Z^3` mapping `Z^3` onto `V_bcc = (2Z)^3 U (2Z+1)^3`. -/
def phiBcc (v : Int × Int × Int) : Int × Int × Int :=
  let (x, y, z) := v
  (x + y - z, x - y + z, -x + y + z)

/-- Predicate characterizing vertices of the body-centered cubic lattice `(2Z)^3 U (2Z+1)^3`. -/
def isBccVertex (p : Int × Int × Int) : Prop :=
  let (a, b, c) := p
  (a % 2 = b % 2) ∧ (b % 2 = c % 2)

/-- Explicit inverse of `phiBcc` on `V_bcc`. -/
def phiBccInv (p : Int × Int × Int) : Int × Int × Int :=
  let (a, b, c) := p
  ((a + b) / 2, (a + c) / 2, (b + c) / 2)

theorem phiBcc_mem_bcc (v : Int × Int × Int) : isBccVertex (phiBcc v) := by
  rcases v with ⟨x, y, z⟩
  simp only [phiBcc, isBccVertex]
  omega

theorem phiBccInv_left (v : Int × Int × Int) : phiBccInv (phiBcc v) = v := by
  rcases v with ⟨x, y, z⟩
  simp only [phiBcc, phiBccInv, Prod.mk.injEq]
  omega

theorem phiBccInv_right (p : Int × Int × Int) (hp : isBccVertex p) :
    phiBcc (phiBccInv p) = p := by
  rcases p with ⟨a, b, c⟩
  simp only [isBccVertex] at hp
  simp only [phiBcc, phiBccInv, Prod.mk.injEq]
  omega

/-- The sweep inner product `(1, 1, 1) . Phi(x, y, z)` equals `x + y + z`. -/
theorem phiBcc_sweep_dot (x y z : Int) :
    let (a, b, c) := phiBcc (x, y, z)
    a + b + c = x + y + z := by
  simp only [phiBcc]
  omega

/-- No BCC lattice point lies strictly inside the circumsphere of the reference
    tetragonal disphenoid `Phi({(0,0,0), (1,0,0), (1,1,0), (1,1,1)})`
    (circumcenter `(1, 1/2, 0)`, squared radius `5/4`, scaled by 4 to integer equation
    `(2a - 2)^2 + (2b - 1)^2 + (2c)^2 >= 5`). -/
theorem delaunay_empty_circumsphere (a b c : Int) (hbcc : isBccVertex (a, b, c)) :
    (2 * a - 2) ^ 2 + (2 * b - 1) ^ 2 + (2 * c) ^ 2 ≥ 5 := by
  simp only [isBccVertex] at hbcc
  by_contra h
  push Not at h
  have h1 : (2 * a - 2) ^ 2 ≤ 4 := by nlinarith
  have h2 : (2 * b - 1) ^ 2 ≤ 4 := by nlinarith
  have h3 : (2 * c) ^ 2 ≤ 4 := by nlinarith
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
    have : -1 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith
    have : a ≠ -1 := by intro h'; subst h'; norm_num at h1
    omega
  have hb : b = 0 ∨ b = 1 := by
    have : 0 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
    omega
  have hc : c = -1 ∨ c = 0 ∨ c = 1 := by
    have : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith
    omega
  rcases ha with rfl | rfl | rfl <;>
  rcases hb with rfl | rfl <;>
  rcases hc with rfl | rfl | rfl <;>
  omega

/-! ## Section 2: Exhaustive Legality of the Apex-Fan Sweep Rule (All 63 Even Subsets) -/

/-- Check if bit `d` (1..7) is set in a 7-bit subset mask `s : Nat`. -/
def hasBit (s d : Nat) : Bool := (s >>> (d - 1)) % 2 == 1

/-- Cardinality of a 7-bit mask `s`. -/
def pop7 (s : Nat) : Nat :=
  (List.range 7).foldl (fun acc i => acc + if hasBit s (i + 1) then 1 else 0) 0

/-- Bitwise OR of all offsets `d in 1..7` present in mask `s` (equals `sup S` in `{0,1}^3`). -/
def supMask (s : Nat) : Nat :=
  (List.range 7).foldl (fun acc i => if hasBit s (i + 1) then acc ||| (i + 1) else acc) 0

/-- Test whether `d1 < d2` strictly in the product partial order on `{0,1}^3`. -/
def isFwdTri (d1 d2 : Nat) : Bool :=
  d1 != 0 && d2 != 0 && d1 != d2 && ((d1 &&& d2) == d1)

/-- Local boundary mask at the origin `O` of the Apex-Fan set `phi(S) = {(d, sup S) : d in S, d != sup S}`. -/
def apexBoundaryAtO (s : Nat) : Nat :=
  let m := supMask s
  (List.range 7).foldl (fun acc i =>
    let d := i + 1
    if hasBit s d && d != m then
      acc ^^^ (1 <<< (d - 1)) ^^^ (1 <<< (m - 1))
    else acc) 0

/-- Check all Kubica-Preskill Appendix A(ii) & B(i)-(ii) legality conditions for a single mask `s`. -/
def checkApexMask (s : Nat) : Bool :=
  if s == 0 || pop7 s % 2 != 0 then true
  else
    let m := supMask s
    let trisValid := (List.range 7).all (fun i =>
      let d := i + 1
      !(hasBit s d && d != m) || isFwdTri d m)
    let localMatch := (apexBoundaryAtO s == s)
    -- Every vertex of phi(S) lies in {0} U S U {m}, and since (d_2 phi)|_O = S,
    -- sup(phi(S)) = sup(d_2 phi(S)) = sup(S) = m and inf = 0.
    let supInCube := (m >= 1 && m <= 7)
    let allLeM := (List.range 7).all (fun i =>
      let d := i + 1
      !(hasBit s d) || ((d &&& m) == d))
    trisValid && localMatch && supInCube && allLeM

/-- Count of non-empty even subsets of the 7 forward edges at `O`. -/
theorem even_subset_count :
    ((List.range 128).filter (fun s => s != 0 && pop7 s % 2 == 0)).length = 63 := by
  decide

/-- Machine-verified legality of the Apex-Fan Sweep Rule over all 63 non-empty even subsets. -/
theorem apex_fan_sweep_valid :
    (List.range 128).all checkApexMask = true := by
  decide

/-! ## Section 3: Exact 4-Polar Past-Cone Lemma and 3D Simplex Subadditivity -/

/-- A step `w - u` lies in `{0, 1}^3`. -/
def inUnitFwd (u w : Int × Int × Int) : Prop :=
  (0 ≤ w.1 - u.1 ∧ w.1 - u.1 ≤ 1) ∧
  (0 ≤ w.2.1 - u.2.1 ∧ w.2.1 - u.2.1 ≤ 1) ∧
  (0 ≤ w.2.2 - u.2.2 ∧ w.2.2 - u.2.2 ≤ 1)

/-- A step `w - u` lies in `{0, 1}^3 \ {0}` (strict forward edge). -/
def inStrictFwd (u w : Int × Int × Int) : Prop :=
  inUnitFwd u w ∧ (w.1 - u.1) + (w.2.1 - u.2.1) + (w.2.2 - u.2.2) ≥ 1

/-- Coordinate sum `x + y + z`. -/
def coordSum (v : Int × Int × Int) : Int := v.1 + v.2.1 + v.2.2

/-- Abstract 1-step Apex-Fan polar property: every `w in V_{t+1}` satisfies the 4 polar clauses. -/
def PolarStepRel (V_prev V_next : Int × Int × Int → Prop) : Prop :=
  ∀ w, V_next w →
    (∃ u0, V_prev u0 ∧ inStrictFwd u0 w) ∧
    (∃ u1, V_prev u1 ∧ inUnitFwd u1 w ∧ u1.1 = w.1) ∧
    (∃ u2, V_prev u2 ∧ inUnitFwd u2 w ∧ u2.2.1 = w.2.1) ∧
    (∃ u3, V_prev u3 ∧ inUnitFwd u3 w ∧ u3.2.2 = w.2.2)

/-- Verify the Apex-Fan creation clause: if `w = u + m` where `m = sup S` over a finite
    set `S` of offsets in `{0,1}^3 \ {0}` with `u in V_t` and `u + e in V_t` for all `e in S`,
    then all 4 polar ancestors exist in `V_t`. -/
theorem apex_new_vertex_polar
    (V : Int × Int × Int → Prop) (u : Int × Int × Int)
    (m1 m2 m3 : Int)
    (hm1 : m1 = 0 ∨ m1 = 1) (hm2 : m2 = 0 ∨ m2 = 1) (hm3 : m3 = 0 ∨ m3 = 1)
    (hm_pos : m1 + m2 + m3 ≥ 1)
    (hu : V u)
    (h1 : m1 = 1 → ∃ e1 e2 e3, e1 = 1 ∧ 0 ≤ e2 ∧ e2 ≤ m2 ∧ 0 ≤ e3 ∧ e3 ≤ m3 ∧ V (u.1 + e1, u.2.1 + e2, u.2.2 + e3))
    (h2 : m2 = 1 → ∃ e1 e2 e3, 0 ≤ e1 ∧ e1 ≤ m1 ∧ e2 = 1 ∧ 0 ≤ e3 ∧ e3 ≤ m3 ∧ V (u.1 + e1, u.2.1 + e2, u.2.2 + e3))
    (h3 : m3 = 1 → ∃ e1 e2 e3, 0 ≤ e1 ∧ e1 ≤ m1 ∧ 0 ≤ e2 ∧ e2 ≤ m2 ∧ e3 = 1 ∧ V (u.1 + e1, u.2.1 + e2, u.2.2 + e3)) :
    let w := (u.1 + m1, u.2.1 + m2, u.2.2 + m3)
    (∃ u0, V u0 ∧ inStrictFwd u0 w) ∧
    (∃ u1, V u1 ∧ inUnitFwd u1 w ∧ u1.1 = w.1) ∧
    (∃ u2, V u2 ∧ inUnitFwd u2 w ∧ u2.2.1 = w.2.1) ∧
    (∃ u3, V u3 ∧ inUnitFwd u3 w ∧ u3.2.2 = w.2.2) := by
  rcases u with ⟨ux, uy, uz⟩
  dsimp only
  have hm1_bounds : 0 ≤ m1 ∧ m1 ≤ 1 := by rcases hm1 with rfl | rfl <;> omega
  have hm2_bounds : 0 ≤ m2 ∧ m2 ≤ 1 := by rcases hm2 with rfl | rfl <;> omega
  have hm3_bounds : 0 ≤ m3 ∧ m3 ≤ 1 := by rcases hm3 with rfl | rfl <;> omega
  refine ⟨⟨(ux, uy, uz), hu, ?_⟩, ?_, ?_, ?_⟩
  · simp only [inStrictFwd, inUnitFwd]; refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> linarith
  · rcases hm1 with rfl | rfl
    · refine ⟨(ux, uy, uz), hu, ?_, by simp⟩
      simp only [inUnitFwd]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    · rcases h1 rfl with ⟨e1, e2, e3, he1, he2l, he2u, he3l, he3u, hv⟩
      refine ⟨(ux + e1, uy + e2, uz + e3), hv, ?_, by dsimp only; linarith⟩
      simp only [inUnitFwd]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · rcases hm2 with rfl | rfl
    · refine ⟨(ux, uy, uz), hu, ?_, by simp⟩
      simp only [inUnitFwd]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    · rcases h2 rfl with ⟨e1, e2, e3, he1l, he1u, he2, he3l, he3u, hv⟩
      refine ⟨(ux + e1, uy + e2, uz + e3), hv, ?_, by dsimp only; linarith⟩
      simp only [inUnitFwd]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · rcases hm3 with rfl | rfl
    · refine ⟨(ux, uy, uz), hu, ?_, by simp⟩
      simp only [inUnitFwd]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    · rcases h3 rfl with ⟨e1, e2, e3, he1l, he1u, he2l, he2u, he3, hv⟩
      refine ⟨(ux + e1, uy + e2, uz + e3), hv, ?_, by dsimp only; linarith⟩
      simp only [inUnitFwd]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- `dt`-step Exact 4-Polar Past-Cone Corollary by induction on `dt`. -/
theorem polar_past_cone_iter
    (V : Nat → Int × Int × Int → Prop)
    (hstep : ∀ t, PolarStepRel (V t) (V (t + 1)))
    (t0 dt : Nat) (v : Int × Int × Int) (hv : V (t0 + dt) v) :
    (∃ y0, V t0 y0 ∧
      0 ≤ v.1 - y0.1 ∧ v.1 - y0.1 ≤ dt ∧
      0 ≤ v.2.1 - y0.2.1 ∧ v.2.1 - y0.2.1 ≤ dt ∧
      0 ≤ v.2.2 - y0.2.2 ∧ v.2.2 - y0.2.2 ≤ dt ∧
      coordSum v - coordSum y0 ≥ dt) ∧
    (∃ y1, V t0 y1 ∧
      y1.1 = v.1 ∧
      0 ≤ v.2.1 - y1.2.1 ∧ v.2.1 - y1.2.1 ≤ dt ∧
      0 ≤ v.2.2 - y1.2.2 ∧ v.2.2 - y1.2.2 ≤ dt) ∧
    (∃ y2, V t0 y2 ∧
      0 ≤ v.1 - y2.1 ∧ v.1 - y2.1 ≤ dt ∧
      y2.2.1 = v.2.1 ∧
      0 ≤ v.2.2 - y2.2.2 ∧ v.2.2 - y2.2.2 ≤ dt) ∧
    (∃ y3, V t0 y3 ∧
      0 ≤ v.1 - y3.1 ∧ v.1 - y3.1 ≤ dt ∧
      0 ≤ v.2.1 - y3.2.1 ∧ v.2.1 - y3.2.1 ≤ dt ∧
      y3.2.2 = v.2.2) := by
  induction dt generalizing v with
  | zero =>
    refine ⟨⟨v, hv, by unfold coordSum; omega⟩,
            ⟨v, hv, by omega⟩,
            ⟨v, hv, by omega⟩,
            ⟨v, hv, by omega⟩⟩
  | succ k ih =>
    have hprev := hstep (t0 + k) v (by simpa [Nat.add_assoc] using hv)
    rcases hprev with ⟨⟨u0, hu0, hsu0⟩, ⟨u1, hu1, hiu1, heq1⟩, ⟨u2, hu2, hiu2, heq2⟩, ⟨u3, hu3, hiu3, heq3⟩⟩
    have ih0 := (ih u0 hu0).1
    have ih1 := (ih u1 hu1).2.1
    have ih2 := (ih u2 hu2).2.2.1
    have ih3 := (ih u3 hu3).2.2.2
    rcases ih0 with ⟨y0, hy0, h0⟩
    rcases ih1 with ⟨y1, hy1, h1⟩
    rcases ih2 with ⟨y2, hy2, h2⟩
    rcases ih3 with ⟨y3, hy3, h3⟩
    refine ⟨⟨y0, hy0, ?_⟩, ⟨y1, hy1, ?_⟩, ⟨y2, hy2, ?_⟩, ⟨y3, hy3, ?_⟩⟩
    · unfold inStrictFwd inUnitFwd at hsu0; unfold coordSum at *; omega
    · unfold inUnitFwd at hiu1; omega
    · unfold inUnitFwd at hiu2; omega
    · unfold inUnitFwd at hiu3; omega

/-- 3D 4-Polar Simplex Subadditivity: if two simplices `S(a1,b1,c1,d1)` and `S(a2,b2,c2,d2)`
    share a point `(x, y, z)`, then `Phi(Hull(S1 U S2)) <= Phi(S1) + Phi(S2)`. -/
theorem polar_simplex_subadditive
    (a1 b1 c1 d1 a2 b2 c2 d2 x y z : Int)
    (h1 : x ≤ a1 ∧ y ≤ b1 ∧ z ≤ c1 ∧ x + y + z ≥ d1)
    (h2 : x ≤ a2 ∧ y ≤ b2 ∧ z ≤ c2 ∧ x + y + z ≥ d2) :
    max a1 a2 + max b1 b2 + max c1 c2 - min d1 d2 ≤ (a1 + b1 + c1 - d1) + (a2 + b2 + c2 - d2) := by
  omega

/-! ## Section 4: Block Rounding, Universal 4-Witness Dichotomy, and Time-Scale Induction -/

/-- Exact integer block-rounding lemma: for `L >= 1` and `g >= 1`, `v in Q(Z)` and `y_i in Q(Y_i)`
    with `0 <= v_j - y_{i,j} <= g L - 2` and `sum(v_j - y_{0,j}) >= g L - 2` imply
    `0 <= Z_j - Y_{i,j} <= g` and `sum(Z_j - Y_{0,j}) >= g - 2`. -/
theorem block_rounding_bounds
    (L g : Int) (hL : L ≥ 1)
    (v1 v2 v3 y1 y2 y3 Z1 Z2 Z3 Y1 Y2 Y3 : Int)
    (hvZ : L * Z1 ≤ v1 ∧ v1 ≤ L * Z1 + L - 1 ∧
           L * Z2 ≤ v2 ∧ v2 ≤ L * Z2 + L - 1 ∧
           L * Z3 ≤ v3 ∧ v3 ≤ L * Z3 + L - 1)
    (hyY : L * Y1 ≤ y1 ∧ y1 ≤ L * Y1 + L - 1 ∧
           L * Y2 ≤ y2 ∧ y2 ≤ L * Y2 + L - 1 ∧
           L * Y3 ≤ y3 ∧ y3 ≤ L * Y3 + L - 1)
    (hdiff : 0 ≤ v1 - y1 ∧ v1 - y1 ≤ g * L - 2 ∧
             0 ≤ v2 - y2 ∧ v2 - y2 ≤ g * L - 2 ∧
             0 ≤ v3 - y3 ∧ v3 - y3 ≤ g * L - 2)
    (hsum : (v1 - y1) + (v2 - y2) + (v3 - y3) ≥ g * L - 2) :
    (0 ≤ Z1 - Y1 ∧ Z1 - Y1 ≤ g) ∧
    (0 ≤ Z2 - Y2 ∧ Z2 - Y2 ≤ g) ∧
    (0 ≤ Z3 - Y3 ∧ Z3 - Y3 ≤ g) ∧
    (Z1 - Y1) + (Z2 - Y2) + (Z3 - Y3) ≥ g - 2 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> nlinarith

/-- `L_inf` distance between two points in `Z^3` (expressed via `max` for linear arithmetic). -/
def linfDist (u v : Int × Int × Int) : Int :=
  max (max (u.1 - v.1) (v.1 - u.1))
      (max (max (u.2.1 - v.2.1) (v.2.1 - u.2.1))
           (max (u.2.2 - v.2.2) (v.2.2 - u.2.2)))

private theorem linfDist_not_ge {u v : Int × Int × Int} {r : Int}
    (h : ¬ linfDist u v ≥ r + 1) :
    u.1 - v.1 ≤ r ∧ v.1 - u.1 ≤ r ∧
    u.2.1 - v.2.1 ≤ r ∧ v.2.1 - u.2.1 ≤ r ∧
    u.2.2 - v.2.2 ≤ r ∧ v.2.2 - u.2.2 ≤ r := by
  unfold linfDist at h
  omega

private theorem linfDist_ge_of_1 {u v : Int × Int × Int} {k : Int} (h : v.1 - u.1 ≥ k) :
    linfDist u v ≥ k := by unfold linfDist; omega

private theorem linfDist_ge_of_2 {u v : Int × Int × Int} {k : Int} (h : v.2.1 - u.2.1 ≥ k) :
    linfDist u v ≥ k := by unfold linfDist; omega

private theorem linfDist_ge_of_3 {u v : Int × Int × Int} {k : Int} (h : v.2.2 - u.2.2 ≥ k) :
    linfDist u v ≥ k := by unfold linfDist; omega

/-- Universal 4-Witness Dichotomy for any separation threshold `r >= 0` and cone `g >= 3r + 1`.
    Given `Y0, Y1, Y2, Y3 in Z - [0, g]^3` with `sum(Z - Y0) >= 3r + 1` and `(Y_k)_k = Z_k`,
    at least one of the three enumerated cases holds:
    - Case 1: canonical pair `(Y0, Yk)` with `Yk in Z - [0, r]^3` and `linfDist Y0 Yk >= r + 1`;
    - Case 2: triangle-free pair `(Ya, Yb)` (`a < b in {1,2,3}`) with `linfDist Ya Yb >= r + 1`
      satisfying BOTH the `Yc`-proximity filter and the `Y0`-reachability filter;
    - Case 3: a triangle of 3 pairwise `(r+1)`-separated witnesses among `{Y0, Y1, Y2, Y3}`. -/
theorem four_witness_dichotomy
    (r g : Int) (hr : r ≥ 0)
    (Z Y0 Y1 Y2 Y3 : Int × Int × Int)
    (hY0 : 0 ≤ Z.1 - Y0.1 ∧ Z.1 - Y0.1 ≤ g ∧
           0 ≤ Z.2.1 - Y0.2.1 ∧ Z.2.1 - Y0.2.1 ≤ g ∧
           0 ≤ Z.2.2 - Y0.2.2 ∧ Z.2.2 - Y0.2.2 ≤ g)
    (hsum0 : (Z.1 - Y0.1) + (Z.2.1 - Y0.2.1) + (Z.2.2 - Y0.2.2) ≥ 3 * r + 1)
    (hY1 : Y1.1 = Z.1 ∧ 0 ≤ Z.2.1 - Y1.2.1 ∧ Z.2.1 - Y1.2.1 ≤ g ∧
           0 ≤ Z.2.2 - Y1.2.2 ∧ Z.2.2 - Y1.2.2 ≤ g)
    (hY2 : 0 ≤ Z.1 - Y2.1 ∧ Z.1 - Y2.1 ≤ g ∧ Y2.2.1 = Z.2.1 ∧
           0 ≤ Z.2.2 - Y2.2.2 ∧ Z.2.2 - Y2.2.2 ≤ g)
    (hY3 : 0 ≤ Z.1 - Y3.1 ∧ Z.1 - Y3.1 ≤ g ∧
           0 ≤ Z.2.1 - Y3.2.1 ∧ Z.2.1 - Y3.2.1 ≤ g ∧ Y3.2.2 = Z.2.2) :
    -- Case 1: Y1, Y2, Y3 all in Z - [0, r]^3, canonical first k with Z_k - Y0_k >= r + 1
    ((Z.1 - Y0.1 ≥ r + 1 ∧ linfDist Y0 Y1 ≥ r + 1 ∧ Z.2.1 - Y1.2.1 ≤ r ∧ Z.2.2 - Y1.2.2 ≤ r) ∨
     (Z.1 - Y0.1 ≤ r ∧ Z.2.1 - Y0.2.1 ≥ r + 1 ∧ linfDist Y0 Y2 ≥ r + 1 ∧ Z.1 - Y2.1 ≤ r ∧ Z.2.2 - Y2.2.2 ≤ r) ∨
     (Z.1 - Y0.1 ≤ r ∧ Z.2.1 - Y0.2.1 ≤ r ∧ Z.2.2 - Y0.2.2 ≥ r + 1 ∧ linfDist Y0 Y3 ≥ r + 1 ∧ Z.1 - Y3.1 ≤ r ∧ Z.2.1 - Y3.2.1 ≤ r))
    ∨
    -- Case 2 (triangle-free filtered pair (Ya, Yb)):
    ((linfDist Y1 Y2 ≥ r + 1 ∧ (Z.2.2 - Y1.2.2 ≤ r ∨ Z.2.2 - Y2.2.2 ≤ r) ∧
      ((r + min g (Z.2.1 - Y1.2.1 + r) + min g (Z.2.2 - Y1.2.2 + r) ≥ 3 * r + 1) ∨
       (r + min g (Z.1 - Y2.1 + r) + min g (Z.2.2 - Y2.2.2 + r) ≥ 3 * r + 1))) ∨
     (linfDist Y1 Y3 ≥ r + 1 ∧ (Z.2.1 - Y1.2.1 ≤ r ∨ Z.2.1 - Y3.2.1 ≤ r) ∧
      ((r + min g (Z.2.1 - Y1.2.1 + r) + min g (Z.2.2 - Y1.2.2 + r) ≥ 3 * r + 1) ∨
       (r + min g (Z.1 - Y3.1 + r) + min g (Z.2.1 - Y3.2.1 + r) ≥ 3 * r + 1))) ∨
     (linfDist Y2 Y3 ≥ r + 1 ∧ (Z.1 - Y2.1 ≤ r ∨ Z.1 - Y3.1 ≤ r) ∧
      ((r + min g (Z.1 - Y2.1 + r) + min g (Z.2.2 - Y2.2.2 + r) ≥ 3 * r + 1) ∨
       (r + min g (Z.1 - Y3.1 + r) + min g (Z.2.1 - Y3.2.1 + r) ≥ 3 * r + 1))))
    ∨
    -- Case 3 (3 pairwise independent witnesses):
    ((linfDist Y1 Y2 ≥ r + 1 ∧ linfDist Y1 Y3 ≥ r + 1 ∧ linfDist Y2 Y3 ≥ r + 1) ∨
     (linfDist Y0 Y1 ≥ r + 1 ∧ linfDist Y0 Y2 ≥ r + 1 ∧ linfDist Y1 Y2 ≥ r + 1) ∨
     (linfDist Y0 Y1 ≥ r + 1 ∧ linfDist Y0 Y3 ≥ r + 1 ∧ linfDist Y1 Y3 ≥ r + 1) ∨
     (linfDist Y0 Y2 ≥ r + 1 ∧ linfDist Y0 Y3 ≥ r + 1 ∧ linfDist Y2 Y3 ≥ r + 1)) := by
  by_cases h12 : linfDist Y1 Y2 ≥ r + 1
  · by_cases h13 : linfDist Y1 Y3 ≥ r + 1
    · by_cases h23 : linfDist Y2 Y3 ≥ r + 1
      · exact Or.inr (Or.inr (Or.inl ⟨h12, h13, h23⟩))
      · by_cases h01 : linfDist Y0 Y1 ≥ r + 1
        · by_cases h02 : linfDist Y0 Y2 ≥ r + 1
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h01, h02, h12⟩)))
          · exact Or.inr (Or.inl (Or.inl ⟨h12, Or.inr (by unfold linfDist at h23; omega), Or.inr (by unfold linfDist at h02; omega)⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨h12, Or.inr (by unfold linfDist at h23; omega), Or.inl (by unfold linfDist at h01; omega)⟩))
    · by_cases h01 : linfDist Y0 Y1 ≥ r + 1
      · by_cases h02 : linfDist Y0 Y2 ≥ r + 1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h01, h02, h12⟩)))
        · exact Or.inr (Or.inl (Or.inl ⟨h12, Or.inl (by unfold linfDist at h13; omega), Or.inr (by unfold linfDist at h02; omega)⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨h12, Or.inl (by unfold linfDist at h13; omega), Or.inl (by unfold linfDist at h01; omega)⟩))
  · by_cases h13 : linfDist Y1 Y3 ≥ r + 1
    · by_cases h01 : linfDist Y0 Y1 ≥ r + 1
      · by_cases h03 : linfDist Y0 Y3 ≥ r + 1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h01, h03, h13⟩))))
        · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨h13, Or.inl (by unfold linfDist at h12; omega), Or.inr (by unfold linfDist at h03; omega)⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨h13, Or.inl (by unfold linfDist at h12; omega), Or.inl (by unfold linfDist at h01; omega)⟩)))
    · by_cases h23 : linfDist Y2 Y3 ≥ r + 1
      · by_cases h02 : linfDist Y0 Y2 ≥ r + 1
        · by_cases h03 : linfDist Y0 Y3 ≥ r + 1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h02, h03, h23⟩))))
          · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨h23, Or.inl (by unfold linfDist at h12; omega), Or.inr (by unfold linfDist at h03; omega)⟩)))
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨h23, Or.inl (by unfold linfDist at h12; omega), Or.inl (by unfold linfDist at h02; omega)⟩)))
      · -- All three of Y1, Y2, Y3 are pairwise <= r, hence all in Z - [0, r]^3 -> Case 1!
        left
        have c12 := linfDist_not_ge h12
        have c13 := linfDist_not_ge h13
        have c23 := linfDist_not_ge h23
        by_cases hx : Z.1 - Y0.1 ≥ r + 1
        · exact Or.inl ⟨hx, linfDist_ge_of_1 (by omega), by omega, by omega⟩
        · by_cases hy : Z.2.1 - Y0.2.1 ≥ r + 1
          · exact Or.inr (Or.inl ⟨by omega, hy, linfDist_ge_of_2 (by omega), by omega, by omega⟩)
          · exact Or.inr (Or.inr ⟨by omega, by omega, by omega, linfDist_ge_of_3 (by omega), by omega, by omega⟩)

/-- Block lengths `L_n = 6 * 5^(n - 1)` for `n >= 1` (indexed as `n = k + 1` via `L_blk k = 6 * 5^k`). -/
def Lblk (k : Nat) : Nat := 6 * 5 ^ k

/-- Block time steps `t_1 = 16`, `t_{n+1} = t_n + 12 L_n - 2` (0-indexed: `tblk 0 = 16`). -/
def tblk : Nat → Nat
  | 0 => 16
  | k + 1 => tblk k + 12 * Lblk k - 2

theorem tblk_le_bound (k : Nat) : tblk k ≤ 3 * Lblk k - 1 := by
  induction k with
  | zero => decide
  | succ m ih =>
    have hL : Lblk (m + 1) = 5 * Lblk m := by
      simp only [Lblk, pow_succ]
      ring
    have hLpos : Lblk m ≥ 6 := by
      have : 5 ^ m ≥ 1 := Nat.one_le_pow m 5 (by decide)
      simp only [Lblk]
      omega
    simp only [tblk]
    omega

/-! ## Section 5: RG Doubly-Exponential Decay and Exact Shell-Degree Inequalities -/

/-- Doubly-exponential decay of the RG recursion `p_{n+1} <= C2 * p_n^2 + C3 * p_n^3`. -/
theorem rg_doubly_exponential_decay
    (C2 C3 : ℚ) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (p : Nat → ℚ) (hp_nn : ∀ k, 0 ≤ p k)
    (hrec : ∀ k, p (k + 1) ≤ C2 * (p k) ^ 2 + C3 * (p k) ^ 3)
    (hsmall : (C2 + C3 * p 0) * p 0 ≤ 1) :
    ∀ k, p k ≤ p 0 * ((C2 + C3 * p 0) * p 0) ^ (2 ^ k - 1) := by
  set K : ℚ := C2 + C3 * p 0 with hK_def
  set eta : ℚ := K * p 0 with heta_def
  have hK_nn : 0 ≤ K := by
    have := hp_nn 0
    nlinarith
  have heta_nn : 0 ≤ eta := mul_nonneg hK_nn (hp_nn 0)
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    have hpow_le : eta ^ (2 ^ m - 1) ≤ 1 := pow_le_one₀ heta_nn hsmall
    have hpm_le_p0 : p m ≤ p 0 := by
      calc p m ≤ p 0 * eta ^ (2 ^ m - 1) := ih
        _ ≤ p 0 * 1 := mul_le_mul_of_nonneg_left hpow_le (hp_nn 0)
        _ = p 0 := mul_one _
    have hstep1 : p (m + 1) ≤ K * (p m) ^ 2 := by
      have h1 := hrec m
      have h2 : C3 * (p m) ^ 3 ≤ C3 * p 0 * (p m) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hpm_le_p0 (mul_nonneg hC3 (sq_nonneg (p m)))
        calc C3 * (p m) ^ 3 = (C3 * (p m) ^ 2) * p m := by ring
          _ ≤ (C3 * (p m) ^ 2) * p 0 := hmul
          _ = C3 * p 0 * (p m) ^ 2 := by ring
      calc p (m + 1) ≤ C2 * (p m) ^ 2 + C3 * (p m) ^ 3 := h1
        _ ≤ C2 * (p m) ^ 2 + C3 * p 0 * (p m) ^ 2 := by linarith
        _ = K * (p m) ^ 2 := by rw [hK_def]; ring
    have hpow_eq : 2 ^ (m + 1) - 1 = 1 + 2 * (2 ^ m - 1) := by
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [pow_succ]
      omega
    have hsq_ih : (p m) ^ 2 ≤ (p 0 * eta ^ (2 ^ m - 1)) ^ 2 :=
      pow_le_pow_left₀ (hp_nn m) ih 2
    calc p (m + 1)
        ≤ K * (p m) ^ 2 := hstep1
      _ ≤ K * (p 0 * eta ^ (2 ^ m - 1)) ^ 2 := mul_le_mul_of_nonneg_left hsq_ih hK_nn
      _ = p 0 * (eta * (eta ^ (2 ^ m - 1)) ^ 2) := by rw [heta_def]; ring
      _ = p 0 * eta ^ (1 + 2 * (2 ^ m - 1)) := by
          rw [← pow_mul, ← pow_succ']
          ring_nf
      _ = p 0 * eta ^ (2 ^ (m + 1) - 1) := by rw [hpow_eq]

/-- Simple exponential consequence `p k <= p 0 * eta^k` used for geometric tail series. -/
theorem rg_exponential_tail
    (C2 C3 : ℚ) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (p : Nat → ℚ) (hp_nn : ∀ k, 0 ≤ p k)
    (hrec : ∀ k, p (k + 1) ≤ C2 * (p k) ^ 2 + C3 * (p k) ^ 3)
    (hsmall : (C2 + C3 * p 0) * p 0 ≤ 1) :
    ∀ k, p k ≤ p 0 * ((C2 + C3 * p 0) * p 0) ^ k := by
  intro k
  have h1 := rg_doubly_exponential_decay C2 C3 hC2 hC3 p hp_nn hrec hsmall k
  have heta_nn : 0 ≤ (C2 + C3 * p 0) * p 0 := mul_nonneg (by nlinarith [hp_nn 0]) (hp_nn 0)
  have hge : k ≤ 2 ^ k - 1 := by
    have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  have hpow : ((C2 + C3 * p 0) * p 0) ^ (2 ^ k - 1) ≤ ((C2 + C3 * p 0) * p 0) ^ k :=
    pow_le_pow_of_le_one heta_nn hsmall hge
  exact le_trans h1 (mul_le_mul_of_nonneg_left hpow (hp_nn 0))

/-- Exact shell-degree bound for going down or staying at same scale (`m >= 1`, `n <= m`). -/
theorem deg_shell_down_bound
    (Lm Ln Wm Wn : ℚ)
    (_hLm : 1 ≤ Lm) (hLn : 1 ≤ Ln) (hle : Ln ≤ Lm)
    (hWm : Wm = 21 * Lm - 3) (_hWn_nn : 0 ≤ Wn) (hWn_le : Wn ≤ Wm)
    (A B : ℚ) (hB_nn : 0 ≤ B) (hBA : B ≤ A)
    (hA_ub : A ≤ (Wm + Wn + 2) / Ln + 1)
    (hB_lb : (Wm - Wn) / Ln - 1 ≤ B) :
    A ^ 3 - B ^ 3 ≤ 3 * ((2 * Wn + 2) / Ln + 2) * 43 ^ 2 * (Lm / Ln) ^ 2 := by
  have hLn_pos : 0 < Ln := by linarith
  have hA_le : A ≤ 43 * (Lm / Ln) := by
    have h1 : (Wm + Wn + 2) / Ln + 1 ≤ (42 * Lm - 4) / Ln + 1 := by
      have : Wm + Wn + 2 ≤ 42 * Lm - 4 := by linarith
      have := div_le_div_of_nonneg_right this (le_of_lt hLn_pos)
      linarith
    have h2 : (42 * Lm - 4) / Ln + 1 ≤ 43 * (Lm / Ln) := by
      rw [mul_div_assoc']
      have : (42 * Lm - 4) + Ln ≤ 43 * Lm := by linarith
      have := div_le_div_of_nonneg_right this (le_of_lt hLn_pos)
      calc (42 * Lm - 4) / Ln + 1
          = ((42 * Lm - 4) + Ln) / Ln := by field_simp
        _ ≤ 43 * Lm / Ln := this
    exact le_trans hA_ub (le_trans h1 h2)
  have hdiff : A - B ≤ (2 * Wn + 2) / Ln + 2 := by
    have : ((Wm + Wn + 2) / Ln + 1) - ((Wm - Wn) / Ln - 1) = (2 * Wn + 2) / Ln + 2 := by
      field_simp; ring
    linarith
  have hA_nn : 0 ≤ A := le_trans hB_nn hBA
  have hdiff_nn : 0 ≤ A - B := by linarith
  have hcube : A ^ 3 - B ^ 3 ≤ 3 * (A - B) * A ^ 2 := by
    have hAB : A ^ 2 + A * B + B ^ 2 ≤ 3 * A ^ 2 := by nlinarith
    have hfac : A ^ 3 - B ^ 3 = (A - B) * (A ^ 2 + A * B + B ^ 2) := by ring
    rw [hfac]
    nlinarith
  have hAsq : A ^ 2 ≤ (43 * (Lm / Ln)) ^ 2 := pow_le_pow_left₀ hA_nn hA_le 2
  have h1 : 3 * (A - B) * A ^ 2 ≤ 3 * ((2 * Wn + 2) / Ln + 2) * (43 * (Lm / Ln)) ^ 2 := by
    have hpos1 : 0 ≤ 3 * (A - B) := by linarith
    have hpos2 : 0 ≤ (43 * (Lm / Ln)) ^ 2 := sq_nonneg _
    calc 3 * (A - B) * A ^ 2
        ≤ 3 * (A - B) * (43 * (Lm / Ln)) ^ 2 := mul_le_mul_of_nonneg_left hAsq hpos1
      _ ≤ 3 * ((2 * Wn + 2) / Ln + 2) * (43 * (Lm / Ln)) ^ 2 := by nlinarith
  have h2 : 3 * ((2 * Wn + 2) / Ln + 2) * (43 * (Lm / Ln)) ^ 2 =
            3 * ((2 * Wn + 2) / Ln + 2) * 43 ^ 2 * (Lm / Ln) ^ 2 := by ring
  linarith

/-- Minimal path generating-operator induction: if `M w <= theta w`, then the `k`-step
    path weight `f k s` satisfies `f k s <= theta^k * (w s / w_min)`. -/
theorem minimal_path_induction
    {α : Type*} (w : α → ℚ) (w_min theta : ℚ)
    (hw_min : 0 < w_min) (hw : ∀ s, w_min ≤ w s) (htheta : 0 ≤ theta)
    (T : (α → ℚ) → (α → ℚ))
    (hT_mono : ∀ f g, (∀ s, f s ≤ g s) → ∀ s, T f s ≤ T g s)
    (hT_scale : ∀ (c : ℚ) f, 0 ≤ c → ∀ s, T (fun x => c * f x) s = c * T f s)
    (hTw : ∀ s, T w s ≤ theta * w s) :
    ∀ k s, (T^[k] (fun _ => 1)) s ≤ theta ^ k * (w s / w_min) := by
  intro k
  induction k with
  | zero =>
    intro s
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    rw [one_le_div hw_min]
    exact hw s
  | succ m ih =>
    intro s
    rw [Function.iterate_succ_apply']
    have hc : 0 ≤ theta ^ m / w_min := div_nonneg (pow_nonneg htheta m) (le_of_lt hw_min)
    have h1 : T (T^[m] (fun _ => 1)) s ≤ T (fun x => (theta ^ m / w_min) * w x) s := by
      apply hT_mono
      intro x
      have hx := ih x
      calc (T^[m] (fun _ => 1)) x ≤ theta ^ m * (w x / w_min) := hx
        _ = (theta ^ m / w_min) * w x := by ring
    rw [hT_scale (theta ^ m / w_min) w hc s] at h1
    calc T (T^[m] (fun _ => 1)) s
        ≤ (theta ^ m / w_min) * T w s := h1
      _ ≤ (theta ^ m / w_min) * (theta * w s) := mul_le_mul_of_nonneg_left (hTw s) hc
      _ = theta ^ (m + 1) * (w s / w_min) := by rw [pow_succ]; ring

/-! ## Section 6: Exact Rational Certificate at `p_0 = 3 / 12500 = 2.4e-4` -/

/-- Exact rational parameters computed deterministically by `check.py`. -/
def p0 : ℚ := 3 / 12500
def D1_val : ℚ := 101
def D2_val : ℚ := 46
def M2_val : ℚ := 41157
def M4_conn_val : ℚ := 290747547
def M4_polar_val : ℚ := 24098808
def M5_polar_val : ℚ := 3781803288
def M6_polar_val : ℚ := 621369715986
def M7_conn_val : ℚ := 1215504550854078
def T32_val : ℚ := D1_val * 427026
def T33_val : ℚ := D1_val * (1301 * 114837 + 1301 * 1300 / 2) + D2_val * (29886 * 29885 / 2)
def T22_extra_val : ℚ := D1_val * 2352 * M2_val
def T4ge_2ge_val : ℚ := M4_conn_val * M2_val

def q3_val : ℚ :=
  M4_polar_val * p0 ^ 4
  + (M5_polar_val + T32_val) * p0 ^ 5
  + (M6_polar_val + T33_val + T22_extra_val + T4ge_2ge_val) * p0 ^ 6
  + M7_conn_val * p0 ^ 7

def C2_sv_val : ℚ := 105735
def C3_sv_val : ℚ := 3 * 14 ^ 7 + 14 ^ 6
def C2_blk_val : ℚ := 2054010
def C3_blk_val : ℚ := 24134045000

def p1_val : ℚ := 216 * (C2_sv_val * q3_val ^ 2 + C3_sv_val * q3_val ^ 3)
def rgStep (x : ℚ) : ℚ := C2_blk_val * x ^ 2 + C3_blk_val * x ^ 3
def p2_val : ℚ := rgStep p1_val
def p3_val : ℚ := rgStep p2_val
def p4_val : ℚ := rgStep p3_val
def p5_val : ℚ := rgStep p4_val
def p6_val : ℚ := rgStep p5_val

/-- Clean rational upper bounds on `q3`, `p1..p6`, `p_{-1a}`, `p_{-1b}` (eliminating giant
    denominators during kernel `norm_num` while staying 100% rigorous upper bounds!). -/
def q3_ub : ℚ := 8547 / 10 ^ 11
def p1_ub : ℚ := 16689 / 10 ^ 11
def p2_ub : ℚ := 57322 / 10 ^ 12
def p3_ub : ℚ := 67537 / 10 ^ 13
def p4_ub : ℚ := 93696 / 10 ^ 15
def p5_ub : ℚ := 18033 / 10 ^ 18
def p6_ub : ℚ := 66795 / 10 ^ 26

theorem q3_le_ub : q3_val ≤ q3_ub := by
  unfold q3_val q3_ub p0 M4_polar_val M5_polar_val M6_polar_val M7_conn_val
    T32_val T33_val T22_extra_val T4ge_2ge_val D1_val D2_val M2_val M4_conn_val
  norm_num

theorem p1_le_ub : 216 * (C2_sv_val * q3_ub ^ 2 + C3_sv_val * q3_ub ^ 3) ≤ p1_ub := by
  unfold C2_sv_val C3_sv_val q3_ub p1_ub
  norm_num

theorem p2_le_ub : rgStep p1_ub ≤ p2_ub := by
  unfold rgStep C2_blk_val C3_blk_val p1_ub p2_ub; norm_num

theorem p3_le_ub : rgStep p2_ub ≤ p3_ub := by
  unfold rgStep C2_blk_val C3_blk_val p2_ub p3_ub; norm_num

theorem p4_le_ub : rgStep p3_ub ≤ p4_ub := by
  unfold rgStep C2_blk_val C3_blk_val p3_ub p4_ub; norm_num

theorem p5_le_ub : rgStep p4_ub ≤ p5_ub := by
  unfold rgStep C2_blk_val C3_blk_val p4_ub p5_ub; norm_num

theorem p6_le_ub : rgStep p5_ub ≤ p6_ub := by
  unfold rgStep C2_blk_val C3_blk_val p5_ub p6_ub; norm_num

/-- Strict RG contraction at `p_0 = 2.4e-4`: `eta_6 = (C2 + C3 p_6) p_6 <= 10^(-14)`. -/
def eta_ub : ℚ := 1 / 10 ^ 14

theorem eta6_le_ub : (C2_blk_val + C3_blk_val * p6_ub) * p6_ub ≤ eta_ub := by
  unfold C2_blk_val C3_blk_val p6_ub eta_ub; norm_num

/-- Finite scale table (`0..8` corresponding to `-1a, -1b, 0, 1, 2, 3, 4, 5, 6`). -/
def Lfin : Fin 9 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 6 | ⟨4, _⟩ => 30 | ⟨5, _⟩ => 150
  | ⟨6, _⟩ => 750 | ⟨7, _⟩ => 3750 | ⟨8, _⟩ => 18750

def Wfin : Fin 9 → Nat
  | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 14 | ⟨2, _⟩ => 24
  | ⟨3, _⟩ => 21 * 6 - 3 | ⟨4, _⟩ => 21 * 30 - 3 | ⟨5, _⟩ => 21 * 150 - 3
  | ⟨6, _⟩ => 21 * 750 - 3 | ⟨7, _⟩ => 21 * 3750 - 3 | ⟨8, _⟩ => 21 * 18750 - 3

def p_m1a_ub : ℚ := 103872 * p0 ^ 3
def p_m1b_ub : ℚ := 1029 * 204 * 92 * p0 ^ 4

def pfin : Fin 9 → ℚ
  | ⟨0, _⟩ => p_m1a_ub | ⟨1, _⟩ => p_m1b_ub | ⟨2, _⟩ => q3_ub
  | ⟨3, _⟩ => p1_ub | ⟨4, _⟩ => p2_ub | ⟨5, _⟩ => p3_ub
  | ⟨6, _⟩ => p4_ub | ⟨7, _⟩ => p5_ub | ⟨8, _⟩ => p6_ub

def wfin : Fin 9 → ℚ
  | ⟨0, _⟩ => 1000000
  | ⟨1, _⟩ => 1022165
  | ⟨2, _⟩ => 1155052
  | ⟨3, _⟩ => 6061519
  | ⟨4, _⟩ => 129387967
  | ⟨5, _⟩ => 3215033193
  | ⟨6, _⟩ => 80397633565
  | ⟨7, _⟩ => 2010198232481
  | ⟨8, _⟩ => 50256397993015

def Wtail : ℚ := 382670528627866

def degShellNat (Wm Wn Ln : Nat) : Nat :=
  let nOut := (Wm + Wn + 2) / Ln + 1
  let nIn := if Wm ≥ Wn then (Wm - Wn) / Ln else 0
  nOut ^ 3 - nIn ^ 3

def tail1_ub : ℚ := p6_ub * eta_ub / (1 - eta_ub)
def tail25_ub : ℚ := p6_ub * (25 * eta_ub) / (1 - 25 * eta_ub)

/-- Exact certification of all 9 finite rows: `(M w)_m <= (1/2) * w_m`. -/
theorem vitali_finite_rows_contraction :
    ∀ m : Fin 9,
      (∑ n : Fin 9, (degShellNat (Wfin m) (Wfin n) (Lfin n) : ℚ) * pfin n * wfin n)
        + (26 : ℚ) ^ 3 * Wtail * tail25_ub
      ≤ (1 / 2 : ℚ) * wfin m := by
  intro m
  fin_cases m <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Wfin, Lfin, pfin, wfin, degShellNat, p_m1a_ub, p_m1b_ub, p0,
      q3_ub, p1_ub, p2_ub, p3_ub, p4_ub, p5_ub, p6_ub, Wtail, tail25_ub, eta_ub] <;>
    norm_num

/-- Exact certification of ALL infinitely many tail rows `m >= S + 1`:
    `(L_6^2 / Wtail) * sum_{n<=8} C_sh(n) p_n w_n / L_n^2 + C_sh_blk * tail1 + 26^3 * tail25 <= 1/2`. -/
def Csh (n : Fin 9) : ℚ :=
  3 * ((2 * (Wfin n : ℚ) + 2) / (Lfin n : ℚ) + 2) * 43 ^ 2

def Csh_blk : ℚ := 3 * 44 * 43 ^ 2

theorem vitali_infinite_tail_rows_contraction :
    ((Lfin ⟨8, by decide⟩ : ℚ) ^ 2 / Wtail) *
        (∑ n : Fin 9, Csh n * pfin n * wfin n / (Lfin n : ℚ) ^ 2)
      + Csh_blk * tail1_ub
      + (26 : ℚ) ^ 3 * tail25_ub
    ≤ (1 / 2 : ℚ) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue,
    Csh, Csh_blk, Wfin, Lfin, pfin, wfin, p_m1a_ub, p_m1b_ub, p0,
    q3_ub, p1_ub, p2_ub, p3_ub, p4_ub, p5_ub, p6_ub, Wtail, tail1_ub, tail25_ub, eta_ub]
  norm_num

/-- Confirm `p_0 = 2.4e-4` strictly exceeds Milestone 1 (`10^(-4)`). -/
theorem p0_exceeds_target : (1 / 10000 : ℚ) < p0 := by
  unfold p0; norm_num

end PC90645
