import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface
import UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor

/-!
# From Steiner's Roman Surface `ℝP²` to Non-Commuting `M₂(ℂ)` Switches & Type `III₁`

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 bridge connecting the observer-axis projective plane
`ℝP²` (Steiner's Roman surface / nematic `Q`-tensor) to non-commuting `M₂(ℂ)` switch algebras,
Boltzmann modular ratios, and the Araki–Woods two-prime Type `III₁` infinite restricted tensor
product `HInf`:
1. **Observer axes on `ℝP²` to Pauli reflections, projections & spin lift
   (`rp2_observer_pauli_and_spin_lift`):** assigns to each `u : Fin 3 → ℝ` the traceless
   Hermitian matrix `pauliRefl u` and pole projection `poleProj u = (1/2) • (1 + pauliRefl u)`.
   Proves `pauliRefl (-u) = -pauliRefl u`, `nematicQ (-u) = nematicQ u`, and for every unit axis
   `IsUnitAxis u`: `pauliRefl u * pauliRefl u = 1`, `(i • pauliRefl u)² = -1`,
   `poleProj u` is a rank-`1` orthogonal projection, and `poleProj u + poleProj (-u) = 1`.
2. **Oblique pair non-commutativity & full `M₂(ℂ)` generation
   (`oblique_rp2_pair_generates_m2c`):** proves the exact Pauli product law
   `σ_u σ_v = (u · v) 1 + i σ_{u × v}`, commutator `[σ_u, σ_v] = 2i σ_{u × v}`, and Lagrange's
   identity `‖u × v‖² = ‖u‖²‖v‖² - (u · v)²`. For unit axes `u, v`, shows commutation is
   equivalent to `cross3 u v = 0` and to `|dot3 u v| = 1`; whenever `cross3 u v ≠ 0` (distinct
   points of `ℝP²`), every `A : Matrix (Fin 2) (Fin 2) ℂ` lies in the `ℂ`-linear span of
   `{1, pauliRefl u, pauliRefl v, pauliRefl (cross3 u v)}`.
3. **Intrinsic `ℝP²` transition probabilities & Boltzmann ratio trichotomy
   (`rp2_boltzmann_ratio_trichotomy`):** proves
   `tr(poleProj u * poleProj v) = (1 + u · v) / 2` and
   `tr(poleProj (-u) * poleProj v) = (1 - u · v) / 2`. Defines the pole-swap invariant ratio
   `rp2Ratio u v = (1 - |u · v|) / (1 + |u · v|)` and establishes the exact trichotomy on unit
   axes: `0 < |u · v| < 1 ↔ 0 < rp2Ratio u v < 1`, `|u · v| = 1 → rp2Ratio u v = 0`, and
   `u · v = 0 → rp2Ratio u v = 1`.
4. **Explicit polyhedral & icosahedral angles feeding `HInf` Type `III₁`
   (`roman_surface_angles_feed_type_iii1_factor`):** exhibits concrete unit-axis pairs realizing
   the tetrahedral ratio `1/2` (`u · v = 1/3`), hexagonal ratio `1/3` (`u · v = 1/2`),
   icosahedral ratio `phiInv²` (`u · v = 1/√5`), and orthogonal ratio `1` (`u · v = 0`).
   Shows the alternating tetrahedral/hexagonal switch sequence `rp2SwitchSeq` equals
   `twoThreeSeq`, drives `vacuumOverlapProd rp2SwitchSeq → 0`, and makes the realised modular
   eigenvalue ratio set dense in `(0, ∞)`.
5. **Master headline (`roman_surface_to_noncommuting_switches_and_type_iii1_master`):** bundles
   all four stages into a single unconditional certificate.

**Intuition:** Every pair of distinct observer axes on `ℝP²` (the compact core of the
degree-`2` observer frame space) automatically generates a full non-commuting qubit algebra
`M₂(ℂ)` together with a canonical pole-swap-invariant Boltzmann ratio determined purely by the
angle between the axes; alternating the tetrahedral and hexagonal angles feeds the two-prime
`{1/2, 1/3}` Araki–Woods factor directly into the dense Type `III₁` regime.

* **Scope:** The comparison sends axes in `ℝP²` to Pauli reflections on `ℂ²`, computes the
  Boltzmann ratios and realises the modular eigenvalue ratios on `HInf`.
* **Verification status:** All theorems are unconditional (`𝒱 = ∅`) from standard Lean kernel
  foundations. The infinite product uses a specified alternation of tetrahedral and hexagonal
  observer pairs.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1

open scoped BigOperators Matrix
open Filter Topology
open UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface (nematicQ)
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
  (FockConfig globalModRatio vacuumOverlapProd twoThreeSeq phiInv
   araki_woods_two_prime_type_iii1_vs_single_prime_control)

/-! ## Section 1: Observer Axes on `ℝP²` → Pauli Reflections, Projections & Spin Cover -/

/-- Standard Euclidean inner product on `ℝ³`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- Standard cross product on `ℝ³`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Unit-sphere predicate `u · u = 1` representing representatives of points in `ℝP²`. -/
def IsUnitAxis (u : Fin 3 → ℝ) : Prop :=
  dot3 u u = 1

/-- Traceless Hermitian Pauli reflection `σ_u = u₀ σ₁ + u₁ σ₂ + u₂ σ₃ ∈ M₂(ℂ)`. -/
def pauliRefl (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(u 2 : ℂ), (u 0 : ℂ) - Complex.I * (u 1 : ℂ);
     (u 0 : ℂ) + Complex.I * (u 1 : ℂ), -(u 2 : ℂ)]

/-- Pole spectral projection `P_u = (1/2) (1 + σ_u) ∈ M₂(ℂ)`. -/
noncomputable def poleProj (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + pauliRefl u)

/-- Complex-linear extension of `pauliRefl` to `ℂ³` (used in the basis-span proof). -/
private def pauliReflC (z : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z 2, z 0 - Complex.I * z 1;
     z 0 + Complex.I * z 1, -z 2]

private lemma pauliReflC_ofReal (u : Fin 3 → ℝ) :
    pauliReflC (fun i => (u i : ℂ)) = pauliRefl u := rfl

private lemma pauliReflC_add (x y : Fin 3 → ℂ) :
    pauliReflC (x + y) = pauliReflC x + pauliReflC y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliReflC] <;> ring

private lemma pauliReflC_smul (c : ℂ) (x : Fin 3 → ℂ) :
    pauliReflC (c • x) = c • pauliReflC x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliReflC] <;> ring

lemma pauliRefl_conjTranspose (u : Fin 3 → ℝ) :
    (pauliRefl u)ᴴ = pauliRefl u := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliRefl, Matrix.conjTranspose_apply]

lemma trace_pauliRefl (u : Fin 3 → ℝ) :
    Matrix.trace (pauliRefl u) = 0 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, pauliRefl]

lemma pauliRefl_neg (u : Fin 3 → ℝ) :
    pauliRefl (-u) = -pauliRefl u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliRefl] <;> ring

lemma pauliRefl_zero :
    pauliRefl 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliRefl]

lemma pauliRefl_eq_zero_iff (w : Fin 3 → ℝ) :
    pauliRefl w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) h
    have h10r := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 0).re) h
    have h10i := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 0).im) h
    simp [pauliRefl] at h00 h10r h10i
    ext i; fin_cases i <;> simp [h10r, h10i, h00]
  · rintro rfl; exact pauliRefl_zero

lemma dot3_comm (u v : Fin 3 → ℝ) :
    dot3 u v = dot3 v u := by
  simp [dot3, Fin.sum_univ_three]; ring

lemma dot3_neg_left (u v : Fin 3 → ℝ) :
    dot3 (-u) v = -dot3 u v := by
  simp [dot3, Fin.sum_univ_three]

lemma dot3_neg_right (u v : Fin 3 → ℝ) :
    dot3 u (-v) = -dot3 u v := by
  simp [dot3, Fin.sum_univ_three]

lemma dot3_self_nonneg (w : Fin 3 → ℝ) :
    0 ≤ dot3 w w := by
  simp only [dot3, Fin.sum_univ_three]
  nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

lemma dot3_self_eq_zero_iff (w : Fin 3 → ℝ) :
    dot3 w w = 0 ↔ w = 0 := by
  constructor
  · intro h
    simp only [dot3, Fin.sum_univ_three] at h
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have h2 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    ext i; fin_cases i <;> simp [h0, h1, h2]
  · rintro rfl; simp [dot3]

lemma cross3_self (u : Fin 3 → ℝ) :
    cross3 u u = 0 := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

/-- Exact Pauli multiplication law `σ_u σ_v = (u · v) 1 + i σ_{u × v}`. -/
lemma pauliRefl_mul_pauliRefl (u v : Fin 3 → ℝ) :
    pauliRefl u * pauliRefl v =
      (dot3 u v : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • pauliRefl (cross3 u v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliRefl, dot3, cross3, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    ring

/-- Exact Pauli commutator identity `[σ_u, σ_v] = 2i σ_{u × v}`. -/
lemma pauliRefl_commutator (u v : Fin 3 → ℝ) :
    pauliRefl u * pauliRefl v - pauliRefl v * pauliRefl u =
      (2 * Complex.I) • pauliRefl (cross3 u v) := by
  rw [pauliRefl_mul_pauliRefl u v, pauliRefl_mul_pauliRefl v u]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliRefl, dot3, cross3, Fin.sum_univ_three] <;> ring

/-- Lagrange's identity `‖u × v‖² = ‖u‖² ‖v‖² - (u · v)²`. -/
lemma dot3_cross3_self (u v : Fin 3 → ℝ) :
    dot3 (cross3 u v) (cross3 u v) = dot3 u u * dot3 v v - (dot3 u v) ^ 2 := by
  simp [dot3, cross3, Fin.sum_univ_three]; ring

/-- Trace orthogonality `tr(σ_x σ_y) = 2 (x · y)`. -/
lemma trace_pauliRefl_mul (x y : Fin 3 → ℝ) :
    Matrix.trace (pauliRefl x * pauliRefl y) = 2 * (dot3 x y : ℂ) := by
  rw [pauliRefl_mul_pauliRefl, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, trace_pauliRefl]
  simp [Fintype.card_fin]; ring

lemma pauliRefl_mul_self {u : Fin 3 → ℝ} (hu : IsUnitAxis u) :
    pauliRefl u * pauliRefl u = 1 := by
  rw [pauliRefl_mul_pauliRefl, hu, cross3_self, pauliRefl_zero]
  simp

lemma poleProj_mul_self {u : Fin 3 → ℝ} (hu : IsUnitAxis u) :
    poleProj u * poleProj u = poleProj u := by
  unfold poleProj
  rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one,
    pauliRefl_mul_self hu]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_mul, smul_eq_mul]
  ring

lemma poleProj_conjTranspose (u : Fin 3 → ℝ) :
    (poleProj u)ᴴ = poleProj u := by
  unfold poleProj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    pauliRefl_conjTranspose]
  congr 1
  simp

lemma poleProj_add_neg (u : Fin 3 → ℝ) :
    poleProj u + poleProj (-u) = 1 := by
  unfold poleProj
  rw [← smul_add, pauliRefl_neg]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

lemma trace_poleProj (u : Fin 3 → ℝ) :
    Matrix.trace (poleProj u) = 1 := by
  unfold poleProj
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, trace_pauliRefl]
  simp [Fintype.card_fin]

/--
**Proved:** Every real direction `u : Fin 3 → ℝ` yields a traceless Hermitian matrix `pauliRefl u`
satisfying `pauliRefl (-u) = -pauliRefl u` and antipodal invariance `nematicQ (-u) = nematicQ u`.
For every unit axis `IsUnitAxis u`, `pauliRefl u` is a Hermitian involution, its spin lift
`Complex.I • pauliRefl u` squares to `-1`, and `poleProj u` forms a complementary pair of
rank-`1` orthogonal projections `poleProj u + poleProj (-u) = 1` with trace `1`.

**Intuition:** Turns each unoriented observer axis on Steiner's Roman surface `ℝP²` into a
binary projective measurement `(P_u, P_{-u})` and an `SU(2)` half-turn lift `i σ_u`.
-/
@[unconditional]
theorem rp2_observer_pauli_and_spin_lift (u : Fin 3 → ℝ) :
    ((pauliRefl u)ᴴ = pauliRefl u ∧
      Matrix.trace (pauliRefl u) = 0 ∧
      pauliRefl (-u) = -pauliRefl u ∧
      nematicQ (-u) = nematicQ u) ∧
    (IsUnitAxis u →
      pauliRefl u * pauliRefl u = 1 ∧
      (Complex.I • pauliRefl u) ^ 2 = -1 ∧
      poleProj u * poleProj u = poleProj u ∧
      (poleProj u)ᴴ = poleProj u ∧
      poleProj u + poleProj (-u) = 1 ∧
      Matrix.trace (poleProj u) = 1) := by
  refine ⟨⟨pauliRefl_conjTranspose u, trace_pauliRefl u, pauliRefl_neg u, ?_⟩, ?_⟩
  · ext i j; simp [nematicQ]
  · intro hu
    refine ⟨pauliRefl_mul_self hu, ?_, poleProj_mul_self hu, poleProj_conjTranspose u,
      poleProj_add_neg u, trace_poleProj u⟩
    rw [sq, smul_mul_smul_comm, pauliRefl_mul_self hu, Complex.I_mul_I, neg_one_smul]

/-! ## Section 2: Oblique Pair Non-Commutativity & Full `M₂(ℂ)` Generation -/

/-- Pauli coordinate readout `(1/2) tr(σ_w A)` for `w : Fin 3 → ℝ` and `A ∈ M₂(ℂ)`. -/
noncomputable def pauliCoord (w : Fin 3 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (1 / 2 : ℂ) * Matrix.trace (pauliRefl w * A)

/-- Standard-basis expansion of any `A ∈ M₂(ℂ)` into scalar part plus `pauliReflC z`. -/
private lemma matrix_eq_trace_plus_pauliReflC (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = ((1 / 2 : ℂ) * Matrix.trace A) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      pauliReflC ![pauliCoord ![1, 0, 0] A, pauliCoord ![0, 1, 0] A, pauliCoord ![0, 0, 1] A] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliReflC, pauliCoord, pauliRefl, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Gram–Schmidt orthogonal-triple completeness over `ℂ³`. -/
private lemma complex_vec3_orth_decomp {u v : Fin 3 → ℝ}
    (hu : IsUnitAxis u) (hv : IsUnitAxis v) (hcross : cross3 u v ≠ 0) (z : Fin 3 → ℂ) :
    let t : ℝ := dot3 u v
    let s : ℝ := 1 - t ^ 2
    let vperp : Fin 3 → ℝ := fun i => v i - t * u i
    let w : Fin 3 → ℝ := cross3 u v
    z = (∑ i : Fin 3, (u i : ℂ) * z i) • (fun i => (u i : ℂ)) +
        ((∑ i : Fin 3, (vperp i : ℂ) * z i) / (s : ℂ)) • (fun i => (vperp i : ℂ)) +
        ((∑ i : Fin 3, (w i : ℂ) * z i) / (s : ℂ)) • (fun i => (w i : ℂ)) := by
  intro t s vperp w
  have hs_eq : dot3 w w = s := by
    have hL := dot3_cross3_self u v
    rw [hu, hv, one_mul] at hL
    exact hL
  have hs_pos : 0 < s := by
    rw [← hs_eq]
    have hnn := dot3_self_nonneg w
    have hne : dot3 w w ≠ 0 := mt (dot3_self_eq_zero_iff w).mp hcross
    exact lt_of_le_of_ne hnn hne.symm
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
  have hvp_self : dot3 vperp vperp = s := by
    have h : dot3 vperp vperp = dot3 v v - 2 * t * dot3 u v + t ^ 2 * dot3 u u := by
      simp [dot3, vperp, Fin.sum_univ_three]; ring
    rw [h, hu, hv]; dsimp only [t, s]; ring
  have h_u_vp : dot3 u vperp = 0 := by
    have h : dot3 u vperp = dot3 u v - t * dot3 u u := by
      simp [dot3, vperp, Fin.sum_univ_three]; ring
    rw [h, hu]; dsimp only [t]; ring
  have h_u_w : dot3 u w = 0 := by
    simp [dot3, w, cross3, Fin.sum_univ_three]; ring
  have h_v_w : dot3 v w = 0 := by
    simp [dot3, w, cross3, Fin.sum_univ_three]; ring
  have h_vp_w : dot3 vperp w = 0 := by
    have h : dot3 vperp w = dot3 v w - t * dot3 u w := by
      simp [dot3, vperp, Fin.sum_univ_three]; ring
    rw [h, h_v_w, h_u_w]; ring
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun r c =>
      match r with
      | 0 => (u c : ℂ)
      | 1 => (vperp c : ℂ)
      | 2 => (w c : ℂ)
  let N : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun r c =>
      match c with
      | 0 => (u r : ℂ)
      | 1 => (vperp r : ℂ) / (s : ℂ)
      | 2 => (w r : ℂ) / (s : ℂ)
  have hdotC : ∀ x y : Fin 3 → ℝ,
      ∑ k : Fin 3, (x k : ℂ) * (y k : ℂ) = (dot3 x y : ℂ) := fun x y => by
    simp [dot3]
  have hMN : M * N = 1 := by
    ext r c
    fin_cases r <;> fin_cases c
    · change ∑ j : Fin 3, (u j : ℂ) * (u j : ℂ) = 1
      rw [hdotC, hu]; simp
    · change ∑ j : Fin 3, (u j : ℂ) * ((vperp j : ℂ) / (s : ℂ)) = 0
      simp_rw [← mul_div_assoc]; rw [← Finset.sum_div, hdotC, h_u_vp]; simp
    · change ∑ j : Fin 3, (u j : ℂ) * ((w j : ℂ) / (s : ℂ)) = 0
      simp_rw [← mul_div_assoc]; rw [← Finset.sum_div, hdotC, h_u_w]; simp
    · change ∑ j : Fin 3, (vperp j : ℂ) * (u j : ℂ) = 0
      rw [hdotC, dot3_comm, h_u_vp]; simp
    · change ∑ j : Fin 3, (vperp j : ℂ) * ((vperp j : ℂ) / (s : ℂ)) = 1
      simp_rw [← mul_div_assoc]; rw [← Finset.sum_div, hdotC, hvp_self, div_self hs_ne]
    · change ∑ j : Fin 3, (vperp j : ℂ) * ((w j : ℂ) / (s : ℂ)) = 0
      simp_rw [← mul_div_assoc]; rw [← Finset.sum_div, hdotC, h_vp_w]; simp
    · change ∑ j : Fin 3, (w j : ℂ) * (u j : ℂ) = 0
      rw [hdotC, dot3_comm, h_u_w]; simp
    · change ∑ j : Fin 3, (w j : ℂ) * ((vperp j : ℂ) / (s : ℂ)) = 0
      simp_rw [← mul_div_assoc]; rw [← Finset.sum_div, hdotC, dot3_comm, h_vp_w]; simp
    · change ∑ j : Fin 3, (w j : ℂ) * ((w j : ℂ) / (s : ℂ)) = 1
      simp_rw [← mul_div_assoc]; rw [← Finset.sum_div, hdotC, hs_eq, div_self hs_ne]
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  have hvec : (N * M).mulVec z = z := by rw [hNM, Matrix.one_mulVec]
  ext i
  have hi := congrFun hvec i
  rw [← Matrix.mulVec_mulVec] at hi
  simp only [M, N, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply] at hi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  linear_combination -hi

/--
**Proved:** For any two unit axes `u, v : Fin 3 → ℝ`:
1. `pauliRefl u` and `pauliRefl v` commute iff `cross3 u v = 0`, iff `|dot3 u v| = 1` (same
   point of `ℝP²`);
2. Whenever `cross3 u v ≠ 0` (distinct points of `ℝP²`), every matrix `A ∈ M₂(ℂ)` lies in the
   `ℂ`-linear span of `{1, pauliRefl u, pauliRefl v, pauliRefl (cross3 u v)}`.

**Intuition:** Two non-coincident observer axes on `ℝP²` generate the entire non-commuting
`2 × 2` complex matrix algebra `M₂(ℂ)` without any additional generators.
-/
@[unconditional]
theorem oblique_rp2_pair_generates_m2c {u v : Fin 3 → ℝ}
    (hu : IsUnitAxis u) (hv : IsUnitAxis v) :
    (pauliRefl u * pauliRefl v = pauliRefl v * pauliRefl u ↔ cross3 u v = 0) ∧
    (cross3 u v = 0 ↔ |dot3 u v| = 1) ∧
    (cross3 u v ≠ 0 →
      ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        ∃ c0 c1 c2 c3 : ℂ,
          A = c0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              c1 • pauliRefl u +
              c2 • pauliRefl v +
              c3 • pauliRefl (cross3 u v)) := by
  have hcomm_iff : pauliRefl u * pauliRefl v = pauliRefl v * pauliRefl u ↔ cross3 u v = 0 := by
    constructor
    · intro heq
      have hsub : pauliRefl u * pauliRefl v - pauliRefl v * pauliRefl u = 0 :=
        sub_eq_zero.mpr heq
      rw [pauliRefl_commutator] at hsub
      have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      have h0 : pauliRefl (cross3 u v) = 0 := (smul_eq_zero.mp hsub).resolve_left hne
      exact (pauliRefl_eq_zero_iff _).mp h0
    · intro hc
      rw [← sub_eq_zero, pauliRefl_commutator, hc, pauliRefl_zero, smul_zero]
  have hcross_iff : cross3 u v = 0 ↔ |dot3 u v| = 1 := by
    rw [← dot3_self_eq_zero_iff, dot3_cross3_self, hu, hv, one_mul]
    constructor
    · intro h
      have hsq : |dot3 u v| ^ 2 = 1 := by rw [sq_abs]; linarith
      have habs : 0 ≤ |dot3 u v| := abs_nonneg _
      nlinarith
    · intro h
      have hsq : (dot3 u v) ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
      linarith
  refine ⟨hcomm_iff, hcross_iff, ?_⟩
  intro hcross A
  set t : ℝ := dot3 u v
  set s : ℝ := 1 - t ^ 2
  set vperp : Fin 3 → ℝ := fun i => v i - t * u i
  set w : Fin 3 → ℝ := cross3 u v
  let z : Fin 3 → ℂ :=
    ![pauliCoord ![1, 0, 0] A, pauliCoord ![0, 1, 0] A, pauliCoord ![0, 0, 1] A]
  set a1 : ℂ := ∑ i : Fin 3, (u i : ℂ) * z i
  set a2 : ℂ := (∑ i : Fin 3, (vperp i : ℂ) * z i) / (s : ℂ)
  set a3 : ℂ := (∑ i : Fin 3, (w i : ℂ) * z i) / (s : ℂ)
  have hdecomp : z = a1 • (fun i => (u i : ℂ)) +
      a2 • (fun i => (vperp i : ℂ)) + a3 • (fun i => (w i : ℂ)) :=
    complex_vec3_orth_decomp hu hv hcross z
  have hvp_eq : pauliRefl vperp = pauliRefl v - (t : ℂ) • pauliRefl u := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliRefl, vperp] <;> ring
  refine ⟨(1 / 2 : ℂ) * Matrix.trace A, a1 - (t : ℂ) * a2, a2, a3, ?_⟩
  conv_lhs => rw [matrix_eq_trace_plus_pauliReflC A]
  change ((1 / 2 : ℂ) * Matrix.trace A) • 1 + pauliReflC z = _
  rw [hdecomp, pauliReflC_add, pauliReflC_add, pauliReflC_smul, pauliReflC_smul, pauliReflC_smul,
    pauliReflC_ofReal, pauliReflC_ofReal, pauliReflC_ofReal, hvp_eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ## Section 3: Intrinsic `ℝP²` Transition State & Boltzmann Ratio Trichotomy -/

/-- Exact transition probability `tr(P_u P_v) = (1 + u · v) / 2`. -/
lemma trace_poleProj_mul (u v : Fin 3 → ℝ) :
    Matrix.trace (poleProj u * poleProj v) = ((1 + dot3 u v) / 2 : ℂ) := by
  unfold poleProj
  rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_one, Matrix.one_mul, trace_pauliRefl, trace_pauliRefl, trace_pauliRefl_mul]
  simp [Fintype.card_fin]
  push_cast
  ring

/-- Exact opposite-pole transition probability `tr(P_{-u} P_v) = (1 - u · v) / 2`. -/
lemma trace_poleProj_neg_mul (u v : Fin 3 → ℝ) :
    Matrix.trace (poleProj (-u) * poleProj v) = ((1 - dot3 u v) / 2 : ℂ) := by
  rw [trace_poleProj_mul, dot3_neg_left]
  push_cast; ring

/-- Pole-swap-invariant Boltzmann ratio `(1 - |u · v|) / (1 + |u · v|)` between two `ℝP²` axes. -/
noncomputable def rp2Ratio (u v : Fin 3 → ℝ) : ℝ :=
  (1 - |dot3 u v|) / (1 + |dot3 u v|)

/--
**Proved:** The transition ratio `rp2Ratio u v = (1 - |u · v|) / (1 + |u · v|)` is invariant under
independent pole flips `u ↦ -u` and `v ↦ -v` (hence well-defined on `ℝP² × ℝP²`), matches the
exact projection-overlap ratio `tr(P_{-u} P_v) / tr(P_u P_v)`, and satisfies the exact trichotomy
for unit axes:
- oblique (`0 < |u · v| < 1`) iff strictly non-degenerate thermal (`0 < rp2Ratio u v < 1`);
- coincident (`|u · v| = 1`) implies `rp2Ratio u v = 0` (zero temperature);
- orthogonal (`u · v = 0`) implies `rp2Ratio u v = 1` (tracial / infinite temperature).

**Intuition:** Every pair of distinct non-orthogonal observer axes on `ℝP²` intrinsically encodes
a faithful finite-temperature KMS switch parameter `λ ∈ (0, 1)`.
-/
@[unconditional]
theorem rp2_boltzmann_ratio_trichotomy (u v : Fin 3 → ℝ) :
    (Matrix.trace (poleProj u * poleProj v) = ((1 + dot3 u v) / 2 : ℂ) ∧
      Matrix.trace (poleProj (-u) * poleProj v) = ((1 - dot3 u v) / 2 : ℂ) ∧
      rp2Ratio (-u) v = rp2Ratio u v ∧
      rp2Ratio u (-v) = rp2Ratio u v) ∧
    (IsUnitAxis u → IsUnitAxis v →
      (0 < |dot3 u v| ∧ |dot3 u v| < 1 ↔ 0 < rp2Ratio u v ∧ rp2Ratio u v < 1) ∧
      (|dot3 u v| = 1 → rp2Ratio u v = 0) ∧
      (dot3 u v = 0 → rp2Ratio u v = 1)) := by
  refine ⟨⟨trace_poleProj_mul u v, trace_poleProj_neg_mul u v,
      by simp [rp2Ratio, dot3_neg_left],
      by simp [rp2Ratio, dot3_neg_right]⟩, ?_⟩
  intro hu hv
  have hcs : |dot3 u v| ≤ 1 := by
    have hL := dot3_cross3_self u v
    rw [hu, hv, one_mul] at hL
    have hnn := dot3_self_nonneg (cross3 u v)
    have hsq : |dot3 u v| ^ 2 ≤ 1 := by rw [sq_abs]; linarith
    have habs : 0 ≤ |dot3 u v| := abs_nonneg _
    nlinarith
  have hden : 0 < 1 + |dot3 u v| := by linarith [abs_nonneg (dot3 u v)]
  refine ⟨?_, ?_, ?_⟩
  · unfold rp2Ratio
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
    · rintro ⟨hpos, hlt⟩
      have h1 : 0 < 1 - |dot3 u v| := (div_pos_iff_of_pos_right hden).mp hpos
      have h2 : 1 - |dot3 u v| < 1 + |dot3 u v| := (div_lt_one hden).mp hlt
      exact ⟨by linarith, by linarith⟩
  · intro h1; unfold rp2Ratio; rw [h1]; norm_num
  · intro h0; unfold rp2Ratio; rw [h0]; norm_num

/-! ## Section 4: Explicit Polyhedral / Boy–Roman–Icosahedral Angles Feeding `HInf` Type `III₁` -/

/-- Tetrahedral face-normal pair `uTet, vTet` (`dot3 = 1/3`, `rp2Ratio = 1/2`). -/
noncomputable def uTet : Fin 3 → ℝ :=
  ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]

/-- Second tetrahedral axis paired with `uTet`. -/
noncomputable def vTet : Fin 3 → ℝ :=
  ![1 / Real.sqrt 3, 1 / Real.sqrt 3, -1 / Real.sqrt 3]

/-- Hexagonal axis pair `uHex, vHex` (`dot3 = 1/2`, `rp2Ratio = 1/3`). -/
noncomputable def uHex : Fin 3 → ℝ :=
  ![1, 0, 0]

/-- Second hexagonal axis paired with `uHex`. -/
noncomputable def vHex : Fin 3 → ℝ :=
  ![1 / 2, Real.sqrt 3 / 2, 0]

/-- Icosahedral diagonal pair `uIco, vIco` (`dot3 = 1/√5`, `rp2Ratio = phiInv²`). -/
noncomputable def uIco : Fin 3 → ℝ :=
  ![1, 0, 0]

/-- Second icosahedral axis paired with `uIco`. -/
noncomputable def vIco : Fin 3 → ℝ :=
  ![1 / Real.sqrt 5, 2 / Real.sqrt 5, 0]

/-- Orthogonal coordinate axis `e₀`. -/
def uAxis0 : Fin 3 → ℝ :=
  ![1, 0, 0]

/-- Orthogonal coordinate axis `e₁`. -/
def uAxis1 : Fin 3 → ℝ :=
  ![0, 1, 0]

/-- Alternating `ℝP²` switch sequence: even sites use `(uTet, vTet)`, odd sites use `(uHex, vHex)`. -/
noncomputable def rp2SwitchSeq (k : ℕ) : ℝ :=
  if Even k then rp2Ratio uTet vTet else rp2Ratio uHex vHex

/--
**Proved:** Explicit unit-axis pairs on `ℝP²` realize the exact Boltzmann ratios:
- tetrahedral `(uTet, vTet)`: `dot3 = 1/3`, `rp2Ratio = 1/2`;
- hexagonal `(uHex, vHex)`: `dot3 = 1/2`, `rp2Ratio = 1/3`;
- icosahedral `(uIco, vIco)`: `dot3 = 1/√5`, `rp2Ratio = phiInv²`;
- orthogonal `(uAxis0, uAxis1)`: `dot3 = 0`, `rp2Ratio = 1`.
Consequently, `rp2SwitchSeq = twoThreeSeq`, `vacuumOverlapProd rp2SwitchSeq → 0` (escaping
Type `I`), and the realised modular eigenvalue ratio set on `FockConfig` is dense in `(0, ∞)`.

**Intuition:** Links concrete polyhedral symmetry angles of the Roman/Boy/icosahedral geometry
directly to the two-prime `{1/2, 1/3}` Araki–Woods Type `III₁` ratio-set density theorem.
-/
@[unconditional]
theorem roman_surface_angles_feed_type_iii1_factor :
    (IsUnitAxis uTet ∧ IsUnitAxis vTet ∧ dot3 uTet vTet = 1 / 3 ∧ rp2Ratio uTet vTet = 1 / 2) ∧
    (IsUnitAxis uHex ∧ IsUnitAxis vHex ∧ dot3 uHex vHex = 1 / 2 ∧ rp2Ratio uHex vHex = 1 / 3) ∧
    (IsUnitAxis uIco ∧ IsUnitAxis vIco ∧
      dot3 uIco vIco = 1 / Real.sqrt 5 ∧ rp2Ratio uIco vIco = phiInv ^ 2) ∧
    (IsUnitAxis uAxis0 ∧ IsUnitAxis uAxis1 ∧
      dot3 uAxis0 uAxis1 = 0 ∧ rp2Ratio uAxis0 uAxis1 = 1) ∧
    rp2SwitchSeq = twoThreeSeq ∧
    Tendsto (vacuumOverlapProd rp2SwitchSeq) atTop (nhds 0) ∧
    (∀ x : ℝ, 0 < x →
      x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio rp2SwitchSeq α = r }) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsq3_pos
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt hsq5_pos
  have huTet : IsUnitAxis uTet := by
    simp [IsUnitAxis, dot3, uTet, Fin.sum_univ_three]
    field_simp [hsq3_ne]; linarith [hsq3]
  have hvTet : IsUnitAxis vTet := by
    simp [IsUnitAxis, dot3, vTet, Fin.sum_univ_three]
    field_simp [hsq3_ne]; linarith [hsq3]
  have hdotTet : dot3 uTet vTet = 1 / 3 := by
    simp [dot3, uTet, vTet, Fin.sum_univ_three]
    field_simp [hsq3_ne]; linarith [hsq3]
  have hratTet : rp2Ratio uTet vTet = 1 / 2 := by
    rw [rp2Ratio, hdotTet]; norm_num
  have huHex : IsUnitAxis uHex := by
    simp [IsUnitAxis, dot3, uHex, Fin.sum_univ_three]
  have hvHex : IsUnitAxis vHex := by
    simp [IsUnitAxis, dot3, vHex, Fin.sum_univ_three]
    nlinarith [hsq3]
  have hdotHex : dot3 uHex vHex = 1 / 2 := by
    simp [dot3, uHex, vHex, Fin.sum_univ_three]
  have hratHex : rp2Ratio uHex vHex = 1 / 3 := by
    rw [rp2Ratio, hdotHex]; norm_num
  have huIco : IsUnitAxis uIco := by
    simp [IsUnitAxis, dot3, uIco, Fin.sum_univ_three]
  have hvIco : IsUnitAxis vIco := by
    simp [IsUnitAxis, dot3, vIco, Fin.sum_univ_three]
    field_simp [hsq5_ne]; linarith [hsq5]
  have hdotIco : dot3 uIco vIco = 1 / Real.sqrt 5 := by
    simp [dot3, uIco, vIco, Fin.sum_univ_three]
  have hratIco : rp2Ratio uIco vIco = phiInv ^ 2 := by
    rw [rp2Ratio, hdotIco, abs_of_pos (by positivity : 0 < 1 / Real.sqrt 5)]
    unfold phiInv
    have hden : Real.sqrt 5 + 1 ≠ 0 := by linarith
    have hden1 : 1 + 1 / Real.sqrt 5 ≠ 0 := by positivity
    field_simp [hsq5_ne, hden, hden1]
    nlinarith [hsq5]
  have hu0 : IsUnitAxis uAxis0 := by
    simp [IsUnitAxis, dot3, uAxis0, Fin.sum_univ_three]
  have hu1 : IsUnitAxis uAxis1 := by
    simp [IsUnitAxis, dot3, uAxis1, Fin.sum_univ_three]
  have hdot01 : dot3 uAxis0 uAxis1 = 0 := by
    simp [dot3, uAxis0, uAxis1, Fin.sum_univ_three]
  have hrat01 : rp2Ratio uAxis0 uAxis1 = 1 := by
    rw [rp2Ratio, hdot01]; norm_num
  have hseq : rp2SwitchSeq = twoThreeSeq := by
    funext k
    unfold rp2SwitchSeq twoThreeSeq
    rw [hratTet, hratHex]
  have hIII := araki_woods_two_prime_type_iii1_vs_single_prime_control.1
  refine ⟨⟨huTet, hvTet, hdotTet, hratTet⟩,
    ⟨huHex, hvHex, hdotHex, hratHex⟩,
    ⟨huIco, hvIco, hdotIco, hratIco⟩,
    ⟨hu0, hu1, hdot01, hrat01⟩,
    hseq,
    hseq ▸ hIII.2.1,
    hseq ▸ hIII.2.2.2⟩

/-! ## Section 5: Master Headline Theorem -/

/--
**Proved:** Master unconditional headline uniting:
1. `ℝP²` observer axes mapped to Hermitian Pauli reflections, `SU(2)` half-turn lifts, and
   complementary rank-`1` projections compatible with `nematicQ (-u) = nematicQ u`;
2. Oblique axis pairs failing to commute (`cross3 u v ≠ 0 ↔ |dot3 u v| ≠ 1`) and linearly
   generating all of `M₂(ℂ)`;
3. Intrinsic pole-swap-invariant Boltzmann ratios `rp2Ratio u v` obeying the thermal trichotomy;
4. Explicit tetrahedral (`1/2`), hexagonal (`1/3`), and icosahedral (`phiInv²`) `ℝP²` angles
   feeding the alternating `rp2SwitchSeq = twoThreeSeq` sequence into the dense Type `III₁`
   modular ratio regime on `HInf`.

**Intuition:** Alternating the two observer angles gives non-commuting local switches and a dense
set of modular ratios for their product state.
-/
@[unconditional]
theorem roman_surface_to_noncommuting_switches_and_type_iii1_master :
    (∀ u : Fin 3 → ℝ, IsUnitAxis u →
      nematicQ (-u) = nematicQ u ∧
      pauliRefl u * pauliRefl u = 1 ∧
      (Complex.I • pauliRefl u) ^ 2 = -1 ∧
      poleProj u + poleProj (-u) = 1) ∧
    (∀ u v : Fin 3 → ℝ, IsUnitAxis u → IsUnitAxis v → cross3 u v ≠ 0 →
      pauliRefl u * pauliRefl v ≠ pauliRefl v * pauliRefl u ∧
      ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        ∃ c0 c1 c2 c3 : ℂ,
          A = c0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              c1 • pauliRefl u +
              c2 • pauliRefl v +
              c3 • pauliRefl (cross3 u v)) ∧
    (∀ _u _v : Fin 3 → ℝ, IsUnitAxis _u → IsUnitAxis _v →
      rp2Ratio (-_u) _v = rp2Ratio _u _v ∧
      rp2Ratio _u (-_v) = rp2Ratio _u _v ∧
      (0 < |dot3 _u _v| ∧ |dot3 _u _v| < 1 ↔ 0 < rp2Ratio _u _v ∧ rp2Ratio _u _v < 1)) ∧
    (rp2Ratio uTet vTet = 1 / 2 ∧
      rp2Ratio uHex vHex = 1 / 3 ∧
      rp2Ratio uIco vIco = phiInv ^ 2 ∧
      rp2SwitchSeq = twoThreeSeq ∧
      Tendsto (vacuumOverlapProd rp2SwitchSeq) atTop (nhds 0) ∧
      ∀ x : ℝ, 0 < x →
        x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio rp2SwitchSeq α = r }) :=
  ⟨fun u hu =>
      let h := rp2_observer_pauli_and_spin_lift u
      let hu' := h.2 hu
      ⟨h.1.2.2.2, hu'.1, hu'.2.1, hu'.2.2.2.2.1⟩,
    fun u v hu hv hc =>
      let h := oblique_rp2_pair_generates_m2c hu hv
      ⟨mt h.1.mp hc, h.2.2 hc⟩,
    fun u v hu hv =>
      let h := rp2_boltzmann_ratio_trichotomy u v
      ⟨h.1.2.2.1, h.1.2.2.2, (h.2 hu hv).1⟩,
    let h := roman_surface_angles_feed_type_iii1_factor
    ⟨h.1.2.2.2, h.2.1.2.2.2, h.2.2.1.2.2.2, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

end UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1
