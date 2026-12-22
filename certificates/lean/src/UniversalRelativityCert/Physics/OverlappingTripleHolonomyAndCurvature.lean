import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Physics.RadialGaugeH3And2PNTest

set_option autoImplicit false

/-!
# Overlapping Triple Holonomy, Non-Ultralocal Curvature & 2PN/4PN Separation

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalisation of the exact Wigner–Gauss–Bonnet
holonomy closed form, the non-ultralocal commutator–Wilson-defect equivalence with exact Frobenius
factor `128`, and the exact 2PN / 4PN order separation between the signed Wigner angle (`O(u²)`)
and the Wilson defect (`O(u⁴)`):
1. **Exact Wigner–Gauss–Bonnet Holonomy Closed Form:**
   Defines `denomSq r1 r2 c := 1 - 2 * r1 * r2 * c + r1 ^ 2 * r2 ^ 2`,
   `wignerTr r1 r2 c := 2 * (1 - r1 * r2 * c) / Real.sqrt (denomSq r1 r2 c)`,
   `wilsonDefect r1 r2 c := 2 - wignerTr r1 r2 c`, and
   `thetaWig r1 r2 c s := 2 * Real.arctan (r1 * r2 * s / (1 - r1 * r2 * c))`.
   For `|r1| < 1`, `|r2| < 1`, and `c ^ 2 + s ^ 2 = 1`, proves the exact sum-of-squares identity
   `denomSq r1 r2 c = (1 - r1 * r2 * c) ^ 2 + (r1 * r2 * s) ^ 2 > 0`, strict positivity
   `0 < 1 - r1 * r2 * c`, unit `SU(2)` quaternion norm
   `wignerTr r1 r2 c ^ 2 + (2 * r1 * r2 * s / Real.sqrt (denomSq r1 r2 c)) ^ 2 = 4`, and exact
   half-angle identities `Real.tan (thetaWig r1 r2 c s / 2) = r1 * r2 * s / (1 - r1 * r2 * c)` and
   `2 * Real.cos (thetaWig r1 r2 c s / 2) = wignerTr r1 r2 c`.
   Directly on the explicit Hermitian `SL(2, ℂ)` matrices `H1` and `H2`, verifies the normalised
   traceless overlap `((H1 - (7 / 6) • 1) * (H2 - (7 / 6) • 1)).trace / (2 * (13 / 36)) = 7 / 13`,
   the exact half-angle tangent `√30 / 81`, and `wignerTr (1 / √13) (1 / √13) (7 / 13) = 162 / √6591`
   (`= 54 * √39 / 169`).
2. **Non-Ultralocal Curvature Equivalence & Factor-`128` Commutator Norm:**
   Defines `frobNormSq2`, `pauliDot`, and `hyperbMat`. For real unit vectors `n1, n2 : Fin 3 → ℝ`
   with `n1 · n2 = c`, `c ^ 2 + s ^ 2 = 1`, and `|r1| < 1`, `|r2| < 1`, proves the exact Frobenius
   norm-squared identity
   `frobNormSq2 (H1 * H2 - H2 * H1) = 128 * r1 ^ 2 * r2 ^ 2 * s ^ 2 / ((1 - r1 ^ 2) ^ 2 * (1 - r2 ^ 2) ^ 2)`,
   the exact vanishing equivalence
   `(frobNormSq2 (H1 * H2 - H2 * H1) = 0 ↔ r1 * r2 * s = 0) ∧ (wilsonDefect r1 r2 c = 0 ↔ r1 * r2 * s = 0)`,
   the exact evaluation `frobNormSq2 = 20 / 27` on `H1` and `H2`, and the collinear negative control
   (`s = 0`, `r1 = 1 / 2`, `r2 = 1 / 3`) where both holonomy observables vanish while the
   ultralocal entropy deficit sum remains strictly positive.
3. **Exact 2PN / 4PN Order Separation:**
   At `r1 = r2 = u / 2` with `c ^ 2 + s ^ 2 = 1`, proves exact rational and real algebraic
   identities showing that `tan (θ_Wig / 2)` begins at `(s / 4) * u ^ 2 + (c * s / 16) * u ^ 4`
   (matching the signed Wigner angle `(s / 2) * u ^ 2 + (c * s / 8) * u ^ 4` at `O(u²)`, linear
   in `s`), whereas `wilsonDefect (u / 2) (u / 2) c` has exact `u ^ 0` and `u ^ 2` coefficients
   `0` and begins at `(s ^ 2 / 16) * u ^ 4 + (c * s ^ 2 / 32) * u ^ 6` with an exact rationalised
   `O(u⁸)` remainder. Records the exact `u ^ 2 / 16 ≤ entropyDeficit (u / 2)` comparison.

**Intuition:** Two non-collinear Poincaré displacements produce an exact `SU(2)` Wigner rotation
whose angle `θ_Wig` is linear in `sin α` and enters at 2PN (`O(u²)`), whereas the gauge-invariant
Wilson defect `2 - tr` squares the angle to 4PN (`O(u⁴)`); the exact factor `128` ties the
commutator Frobenius norm directly to the holonomy defect, while the ultralocal entropy deficit
misses collinearity entirely.
-/

namespace UniversalRelativityCert.Physics.OverlappingTripleHolonomyAndCurvature

open scoped Matrix

/-!
## Section 1: Exact Wigner–Gauss–Bonnet Holonomy Closed Form
-/

/--
Squared denominator of the `SU(2)` Wigner holonomy trace.
-/
def denomSq (r1 r2 c : ℝ) : ℝ := 1 - 2 * r1 * r2 * c + r1 ^ 2 * r2 ^ 2

/--
Real `SU(2)` Wigner holonomy trace `tr(U) = 2 cos(θ_Wig / 2)`.
-/
noncomputable def wignerTr (r1 r2 c : ℝ) : ℝ :=
  2 * (1 - r1 * r2 * c) / Real.sqrt (denomSq r1 r2 c)

/--
Gauge-invariant Wilson holonomy defect `2 - tr(U)`.
-/
noncomputable def wilsonDefect (r1 r2 c : ℝ) : ℝ := 2 - wignerTr r1 r2 c

/--
Signed Wigner–Gauss–Bonnet holonomy angle `θ_Wig`.
-/
noncomputable def thetaWig (r1 r2 c s : ℝ) : ℝ :=
  2 * Real.arctan (r1 * r2 * s / (1 - r1 * r2 * c))

/--
Primitive Eisenstein cube root of unity `ω = -1/2 + i √3 / 2`.
-/
noncomputable abbrev omegaC : ℂ := UniversalRelativityCert.Physics.RadialGaugeH3And2PNTest.omegaC

/--
Explicit Hermitian `SL(2, ℂ)` matrix `H1` for the hyperbolic tetrahedron.
-/
noncomputable abbrev H1 : Matrix (Fin 2) (Fin 2) ℂ :=
  UniversalRelativityCert.Physics.RadialGaugeH3And2PNTest.H1

/--
Explicit Hermitian `SL(2, ℂ)` matrix `H2` for the hyperbolic tetrahedron.
-/
noncomputable def H2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 / 3 : ℂ), -(1 / 3 : ℂ); -(1 / 3 : ℂ), 5 / 3]

private lemma abs_mul_lt_one {r1 r2 : ℝ} (h1 : |r1| < 1) (h2 : |r2| < 1) :
    |r1 * r2| < 1 := by
  rw [abs_mul]
  calc |r1| * |r2| < 1 * 1 := by nlinarith [abs_nonneg r1, abs_nonneg r2]
    _ = 1 := one_mul 1

private lemma abs_le_one_of_sq_add_sq_eq_one {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    |c| ≤ 1 := by
  have hc2 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  nlinarith [abs_nonneg c, sq_abs c]

private lemma one_sub_triple_pos {r1 r2 c s : ℝ}
    (h1 : |r1| < 1) (h2 : |r2| < 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    0 < 1 - r1 * r2 * c := by
  have hr : |r1 * r2| < 1 := abs_mul_lt_one h1 h2
  have hc : |c| ≤ 1 := abs_le_one_of_sq_add_sq_eq_one hcs
  have hprod : |r1 * r2 * c| < 1 := by
    rw [abs_mul]
    calc |r1 * r2| * |c| ≤ |r1 * r2| * 1 := by nlinarith [abs_nonneg (r1 * r2)]
      _ = |r1 * r2| := mul_one _
      _ < 1 := hr
  linarith [(abs_lt.mp hprod).2]

private lemma denomSq_eq_sum_sq {r1 r2 c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    denomSq r1 r2 c = (1 - r1 * r2 * c) ^ 2 + (r1 * r2 * s) ^ 2 := by
  unfold denomSq
  linear_combination -(r1 ^ 2 * r2 ^ 2) * hcs

private lemma wilsonDefect_rationalized {r1 r2 c s : ℝ}
    (h1 : |r1| < 1) (h2 : |r2| < 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    wilsonDefect r1 r2 c =
      2 * r1 ^ 2 * r2 ^ 2 * s ^ 2 /
        (Real.sqrt (denomSq r1 r2 c) * (Real.sqrt (denomSq r1 r2 c) + (1 - r1 * r2 * c))) := by
  have hsum : denomSq r1 r2 c = (1 - r1 * r2 * c) ^ 2 + (r1 * r2 * s) ^ 2 :=
    denomSq_eq_sum_sq hcs
  have hpos_a : 0 < 1 - r1 * r2 * c := one_sub_triple_pos h1 h2 hcs
  have hpos_d : 0 < denomSq r1 r2 c := by rw [hsum]; positivity
  have hpos_sd : 0 < Real.sqrt (denomSq r1 r2 c) := Real.sqrt_pos.mpr hpos_d
  have hsd_sq : Real.sqrt (denomSq r1 r2 c) ^ 2 = denomSq r1 r2 c := Real.sq_sqrt (le_of_lt hpos_d)
  have hden2 : 0 < Real.sqrt (denomSq r1 r2 c) + (1 - r1 * r2 * c) := by linarith
  unfold wilsonDefect wignerTr
  field_simp [ne_of_gt hpos_sd, ne_of_gt hden2]
  nlinarith [hsd_sq, hsum]

/--
**Proved:** For `|r1| < 1`, `|r2| < 1`, and `c ^ 2 + s ^ 2 = 1`, proves the exact sum-of-squares
factorisation `denomSq r1 r2 c = (1 - r1 * r2 * c) ^ 2 + (r1 * r2 * s) ^ 2`, strict positivity of
`denomSq r1 r2 c` and `1 - r1 * r2 * c`, and the unit `SU(2)` quaternion norm identity
`wignerTr r1 r2 c ^ 2 + (2 * r1 * r2 * s / Real.sqrt (denomSq r1 r2 c)) ^ 2 = 4`.

**Intuition:** Guarantees that the Wigner holonomy trace and sine component lie smoothly on the
unit `SU(2)` sphere with no branch singularity anywhere on the open Poincaré ball.
-/
@[unconditional]
theorem wigner_denom_and_unitarity {r1 r2 c s : ℝ}
    (h1 : |r1| < 1) (h2 : |r2| < 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    denomSq r1 r2 c = (1 - r1 * r2 * c) ^ 2 + (r1 * r2 * s) ^ 2 ∧
    0 < denomSq r1 r2 c ∧
    0 < 1 - r1 * r2 * c ∧
    wignerTr r1 r2 c ^ 2 + (2 * r1 * r2 * s / Real.sqrt (denomSq r1 r2 c)) ^ 2 = 4 := by
  have hsum : denomSq r1 r2 c = (1 - r1 * r2 * c) ^ 2 + (r1 * r2 * s) ^ 2 :=
    denomSq_eq_sum_sq hcs
  have hpos_a : 0 < 1 - r1 * r2 * c := one_sub_triple_pos h1 h2 hcs
  have hpos_d : 0 < denomSq r1 r2 c := by rw [hsum]; positivity
  have hpos_sd : 0 < Real.sqrt (denomSq r1 r2 c) := Real.sqrt_pos.mpr hpos_d
  have hsd_sq : Real.sqrt (denomSq r1 r2 c) ^ 2 = denomSq r1 r2 c :=
    Real.sq_sqrt (le_of_lt hpos_d)
  refine ⟨hsum, hpos_d, hpos_a, ?_⟩
  unfold wignerTr
  field_simp [ne_of_gt hpos_sd]
  nlinarith [hsd_sq, hsum]

/--
**Proved:** For `|r1| < 1`, `|r2| < 1`, and `c ^ 2 + s ^ 2 = 1`, proves the exact half-angle
identities `Real.tan (thetaWig r1 r2 c s / 2) = r1 * r2 * s / (1 - r1 * r2 * c)` and
`2 * Real.cos (thetaWig r1 r2 c s / 2) = wignerTr r1 r2 c`.

**Intuition:** Identifies `thetaWig` as the exact signed `SU(2)` rotation angle whose cosine
reproduces the Wigner holonomy trace `wignerTr`.
-/
@[unconditional]
theorem wigner_angle_exact {r1 r2 c s : ℝ}
    (h1 : |r1| < 1) (h2 : |r2| < 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    Real.tan (thetaWig r1 r2 c s / 2) = r1 * r2 * s / (1 - r1 * r2 * c) ∧
    2 * Real.cos (thetaWig r1 r2 c s / 2) = wignerTr r1 r2 c := by
  have hsum : denomSq r1 r2 c = (1 - r1 * r2 * c) ^ 2 + (r1 * r2 * s) ^ 2 :=
    denomSq_eq_sum_sq hcs
  have hpos_a : 0 < 1 - r1 * r2 * c := one_sub_triple_pos h1 h2 hcs
  have hpos_d : 0 < denomSq r1 r2 c := by rw [hsum]; positivity
  have hpos_sd : 0 < Real.sqrt (denomSq r1 r2 c) := Real.sqrt_pos.mpr hpos_d
  have hhalf : thetaWig r1 r2 c s / 2 = Real.arctan (r1 * r2 * s / (1 - r1 * r2 * c)) := by
    unfold thetaWig; ring
  refine ⟨?_, ?_⟩
  · rw [hhalf, Real.tan_arctan]
  · rw [hhalf, Real.cos_arctan]
    unfold wignerTr
    have hsqrt_eq :
        Real.sqrt (1 + (r1 * r2 * s / (1 - r1 * r2 * c)) ^ 2) =
          Real.sqrt (denomSq r1 r2 c) / (1 - r1 * r2 * c) := by
      have harg :
          1 + (r1 * r2 * s / (1 - r1 * r2 * c)) ^ 2 =
            denomSq r1 r2 c / (1 - r1 * r2 * c) ^ 2 := by
        rw [hsum]
        field_simp [ne_of_gt hpos_a]
      rw [harg, Real.sqrt_div (le_of_lt hpos_d), Real.sqrt_sq (le_of_lt hpos_a)]
    rw [hsqrt_eq]
    field_simp [ne_of_gt hpos_a, ne_of_gt hpos_sd]

private lemma omegaC_sq : omegaC ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [pow_two, omegaC, RadialGaugeH3And2PNTest.omegaC]; linarith
  · simp [pow_two, omegaC, RadialGaugeH3And2PNTest.omegaC]; ring

private lemma omegaC_add_sq : omegaC + omegaC ^ 2 = -1 := by
  rw [omegaC_sq]
  apply Complex.ext <;> simp [omegaC, RadialGaugeH3And2PNTest.omegaC]
  ring

private lemma omegaC_cube : omegaC ^ 3 = 1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq := omegaC_sq
  apply Complex.ext
  · rw [pow_succ, hsq]; simp [omegaC, RadialGaugeH3And2PNTest.omegaC]; linarith
  · rw [pow_succ, hsq]; simp [omegaC, RadialGaugeH3And2PNTest.omegaC]; ring

/--
**Proved:** Directly on the explicit Hermitian `SL(2, ℂ)` matrices `H1` and `H2`, verifies the
exact normalised traceless overlap
`((H1 - (7 / 6 : ℂ) • 1) * (H2 - (7 / 6 : ℂ) • 1)).trace / (2 * (13 / 36 : ℂ)) = 7 / 13`,
together with the exact evaluations at `r = 1 / √13`, `c = 7 / 13`, `s = 2 * √30 / 13`:
`c ^ 2 + s ^ 2 = 1`, `r * r * s / (1 - r * r * c) = √30 / 81`,
`wignerTr r r c = 162 / √6591`, and `wignerTr r r c = 54 * √39 / 169`.

**Intuition:** Pins the explicit overlapping hyperbolic pair to the exact closed-form Wigner trace
`162 / √6591 = 54 √39 / 169` and half-angle tangent `√30 / 81` with zero rounding error.
-/
@[unconditional]
theorem ap2_exact_wigner_match :
    ((H1 - (7 / 6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (H2 - (7 / 6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace /
      (2 * (13 / 36 : ℂ)) = (7 / 13 : ℂ) ∧
    (let r : ℝ := 1 / Real.sqrt 13
     let c : ℝ := 7 / 13
     let s : ℝ := 2 * Real.sqrt 30 / 13
     c ^ 2 + s ^ 2 = 1 ∧
     r * r * s / (1 - r * r * c) = Real.sqrt 30 / 81 ∧
     wignerTr r r c = 162 / Real.sqrt 6591 ∧
     wignerTr r r c = 54 * Real.sqrt 39 / 169) := by
  refine ⟨?_, ?_⟩
  · have hsum_w := omegaC_add_sq
    rw [Matrix.trace_fin_two]
    simp only [H1, RadialGaugeH3And2PNTest.H1, H2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one,
      mul_zero, sub_zero]
    linear_combination (2 / 13 : ℂ) * hsum_w
  · dsimp only
    have hs13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have hs30 : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
    have hs39 : Real.sqrt 39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
    have hs6591 : Real.sqrt 6591 ^ 2 = 6591 := Real.sq_sqrt (by norm_num)
    have h13_pos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
    have h39_pos : 0 < Real.sqrt 39 := Real.sqrt_pos.mpr (by norm_num)
    have h6591_pos : 0 < Real.sqrt 6591 := Real.sqrt_pos.mpr (by norm_num)
    have hrr : (1 / Real.sqrt 13) * (1 / Real.sqrt 13) = 1 / 13 := by
      field_simp [ne_of_gt h13_pos]
      linarith [hs13]
    have hd : denomSq (1 / Real.sqrt 13) (1 / Real.sqrt 13) (7 / 13) = 12 / 13 := by
      unfold denomSq
      have hsq : (1 / Real.sqrt 13) ^ 2 = 1 / 13 := by
        rw [pow_two]; exact hrr
      have hmul : 2 * (1 / Real.sqrt 13) * (1 / Real.sqrt 13) * (7 / 13) = 2 * (1 / 13) * (7 / 13) := by
        calc 2 * (1 / Real.sqrt 13) * (1 / Real.sqrt 13) * (7 / 13)
            = 2 * ((1 / Real.sqrt 13) * (1 / Real.sqrt 13)) * (7 / 13) := by ring
          _ = 2 * (1 / 13) * (7 / 13) := by rw [hrr]
      rw [hmul, hsq]
      norm_num
    have hsqrt_d :
        Real.sqrt (denomSq (1 / Real.sqrt 13) (1 / Real.sqrt 13) (7 / 13)) =
          2 * Real.sqrt 39 / 13 := by
      rw [hd]
      have hnn : 0 ≤ 2 * Real.sqrt 39 / 13 := by positivity
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) hnn).mpr (by nlinarith [hs39])
    have hw_54 :
        wignerTr (1 / Real.sqrt 13) (1 / Real.sqrt 13) (7 / 13) = 54 * Real.sqrt 39 / 169 := by
      unfold wignerTr
      rw [hrr, hsqrt_d]
      field_simp [ne_of_gt h39_pos]
      nlinarith [hs39]
    have hw_162 :
        wignerTr (1 / Real.sqrt 13) (1 / Real.sqrt 13) (7 / 13) = 162 / Real.sqrt 6591 := by
      rw [hw_54]
      have hrel : Real.sqrt 6591 = 13 * Real.sqrt 39 := by
        have hnn : 0 ≤ 13 * Real.sqrt 39 := by positivity
        exact (Real.sqrt_eq_iff_eq_sq (by norm_num) hnn).mpr (by nlinarith [hs39])
      rw [hrel]
      field_simp [ne_of_gt h39_pos]
      nlinarith [hs39]
    refine ⟨by nlinarith [hs30], ?_, hw_162, hw_54⟩
    rw [hrr]
    ring

/-!
## Section 2: Non-Ultralocal Curvature Equivalence & Factor-`128` Commutator Norm
-/

/--
Squared Frobenius norm of a `2 × 2` complex matrix.
-/
def frobNormSq2 (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (M i j)

/--
Pauli inner product `n · σ = n₀ σ₁ + n₁ σ₂ + n₂ σ₃`.
-/
def pauliDot (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(n 2 : ℂ), ⟨n 0, -n 1⟩; ⟨n 0, n 1⟩, -(n 2 : ℂ)]

/--
Hyperbolic Poincaré-ball lift `H(r, n) = ((1 + r²) / (1 - r²)) I + (2r / (1 - r²)) (n · σ)`.
-/
noncomputable def hyperbMat (r : ℝ) (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 + r ^ 2) / (1 - r ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (((2 * r) / (1 - r ^ 2) : ℝ) : ℂ) • pauliDot n

/--
Ultralocal Poincaré entropy deficit `Δh(r) = 1 - (1 + √(1 - r²)) / 2`.
-/
noncomputable def entropyDeficit (r : ℝ) : ℝ := 1 - (1 + Real.sqrt (1 - r ^ 2)) / 2

private lemma frobNormSq2_pauliDot_comm (n1 n2 : Fin 3 → ℝ) :
    frobNormSq2 (pauliDot n1 * pauliDot n2 - pauliDot n2 * pauliDot n1) =
      8 * ((n1 1 * n2 2 - n1 2 * n2 1) ^ 2 +
           (n1 2 * n2 0 - n1 0 * n2 2) ^ 2 +
           (n1 0 * n2 1 - n1 1 * n2 0) ^ 2) := by
  unfold frobNormSq2
  simp only [Fin.sum_univ_two, Fin.isValue, Complex.normSq_apply, Matrix.sub_apply,
    Matrix.mul_apply, pauliDot, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private lemma frobNormSq2_smul (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    frobNormSq2 ((a : ℂ) • M) = a ^ 2 * frobNormSq2 M := by
  unfold frobNormSq2
  simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal]
  ring

private lemma hyperbMat_comm (r1 r2 : ℝ) (n1 n2 : Fin 3 → ℝ) :
    hyperbMat r1 n1 * hyperbMat r2 n2 - hyperbMat r2 n2 * hyperbMat r1 n1 =
      (((4 * r1 * r2) / ((1 - r1 ^ 2) * (1 - r2 ^ 2)) : ℝ) : ℂ) •
        (pauliDot n1 * pauliDot n2 - pauliDot n2 * pauliDot n1) := by
  unfold hyperbMat
  set a1 : ℂ := (((1 + r1 ^ 2) / (1 - r1 ^ 2) : ℝ) : ℂ)
  set a2 : ℂ := (((1 + r2 ^ 2) / (1 - r2 ^ 2) : ℝ) : ℂ)
  set b1 : ℂ := (((2 * r1) / (1 - r1 ^ 2) : ℝ) : ℂ)
  set b2 : ℂ := (((2 * r2) / (1 - r2 ^ 2) : ℝ) : ℂ)
  have hb : b1 * b2 = (((4 * r1 * r2) / ((1 - r1 ^ 2) * (1 - r2 ^ 2)) : ℝ) : ℂ) := by
    simp only [b1, b2, ← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm]
    congr 1
    ring
  rw [← hb]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/--
**Proved:** For real unit vectors `n1, n2 : Fin 3 → ℝ` with `‖n1‖² = ‖n2‖² = 1`, `n1 · n2 = c`,
`c ^ 2 + s ^ 2 = 1`, and `|r1| < 1`, `|r2| < 1`, proves the exact Frobenius norm-squared identity
`frobNormSq2 (hyperbMat r1 n1 * hyperbMat r2 n2 - hyperbMat r2 n2 * hyperbMat r1 n1) =`
`128 * r1 ^ 2 * r2 ^ 2 * s ^ 2 / ((1 - r1 ^ 2) ^ 2 * (1 - r2 ^ 2) ^ 2)`.

**Intuition:** Establishes the exact factor `128` (`8` from `[n₁·σ, n₂·σ]` times `16` from the two
Poincaré radial factors `2 r_k / (1 - r_k²)`).
-/
@[unconditional]
theorem pauli_commutator_frob_norm {r1 r2 c s : ℝ} {n1 n2 : Fin 3 → ℝ}
    (hn1 : n1 0 ^ 2 + n1 1 ^ 2 + n1 2 ^ 2 = 1)
    (hn2 : n2 0 ^ 2 + n2 1 ^ 2 + n2 2 ^ 2 = 1)
    (hdot : n1 0 * n2 0 + n1 1 * n2 1 + n1 2 * n2 2 = c)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    frobNormSq2 (hyperbMat r1 n1 * hyperbMat r2 n2 - hyperbMat r2 n2 * hyperbMat r1 n1) =
      128 * r1 ^ 2 * r2 ^ 2 * s ^ 2 / ((1 - r1 ^ 2) ^ 2 * (1 - r2 ^ 2) ^ 2) := by
  rw [hyperbMat_comm, frobNormSq2_smul, frobNormSq2_pauliDot_comm]
  have hlag :
      (n1 1 * n2 2 - n1 2 * n2 1) ^ 2 +
      (n1 2 * n2 0 - n1 0 * n2 2) ^ 2 +
      (n1 0 * n2 1 - n1 1 * n2 0) ^ 2 = s ^ 2 := by
    have hcs_id :
        (n1 1 * n2 2 - n1 2 * n2 1) ^ 2 +
        (n1 2 * n2 0 - n1 0 * n2 2) ^ 2 +
        (n1 0 * n2 1 - n1 1 * n2 0) ^ 2 +
        (n1 0 * n2 0 + n1 1 * n2 1 + n1 2 * n2 2) ^ 2 =
        (n1 0 ^ 2 + n1 1 ^ 2 + n1 2 ^ 2) * (n2 0 ^ 2 + n2 1 ^ 2 + n2 2 ^ 2) := by ring
    rw [hn1, hn2, hdot] at hcs_id
    linarith [hcs, hcs_id]
  rw [hlag]
  calc (4 * r1 * r2 / ((1 - r1 ^ 2) * (1 - r2 ^ 2))) ^ 2 * (8 * s ^ 2)
      = (4 * r1 * r2) ^ 2 / ((1 - r1 ^ 2) * (1 - r2 ^ 2)) ^ 2 * (8 * s ^ 2) := by rw [div_pow]
    _ = 128 * r1 ^ 2 * r2 ^ 2 * s ^ 2 / ((1 - r1 ^ 2) ^ 2 * (1 - r2 ^ 2) ^ 2) := by
      rw [show ((1 - r1 ^ 2) * (1 - r2 ^ 2)) ^ 2 = (1 - r1 ^ 2) ^ 2 * (1 - r2 ^ 2) ^ 2 by ring]
      ring

/--
**Proved:** For real unit vectors `n1, n2 : Fin 3 → ℝ` with `‖n1‖² = ‖n2‖² = 1`, `n1 · n2 = c`,
`c ^ 2 + s ^ 2 = 1`, and `|r1| < 1`, `|r2| < 1`, proves the exact non-ultralocal curvature
equivalence:
`(frobNormSq2 (hyperbMat r1 n1 * hyperbMat r2 n2 - hyperbMat r2 n2 * hyperbMat r1 n1) = 0 ↔ r1 * r2 * s = 0)`
and `(wilsonDefect r1 r2 c = 0 ↔ r1 * r2 * s = 0)`.

**Intuition:** Both the matrix commutator and the gauge-invariant Wilson defect detect non-zero
overlapping curvature on precisely the same locus `r₁ r₂ sin α ≠ 0`.
-/
@[unconditional]
theorem g13_curvature_equivalence {r1 r2 c s : ℝ} {n1 n2 : Fin 3 → ℝ}
    (h1 : |r1| < 1) (h2 : |r2| < 1)
    (hn1 : n1 0 ^ 2 + n1 1 ^ 2 + n1 2 ^ 2 = 1)
    (hn2 : n2 0 ^ 2 + n2 1 ^ 2 + n2 2 ^ 2 = 1)
    (hdot : n1 0 * n2 0 + n1 1 * n2 1 + n1 2 * n2 2 = c)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    (frobNormSq2 (hyperbMat r1 n1 * hyperbMat r2 n2 - hyperbMat r2 n2 * hyperbMat r1 n1) = 0 ↔
      r1 * r2 * s = 0) ∧
    (wilsonDefect r1 r2 c = 0 ↔ r1 * r2 * s = 0) := by
  have hd1 : 0 < 1 - r1 ^ 2 := by nlinarith [abs_lt.mp h1]
  have hd2 : 0 < 1 - r2 ^ 2 := by nlinarith [abs_lt.mp h2]
  have hden_f : (1 - r1 ^ 2) ^ 2 * (1 - r2 ^ 2) ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [pauli_commutator_frob_norm hn1 hn2 hdot hcs, div_eq_zero_iff]
    constructor
    · rintro (hnum | hdz)
      · have hsq : (r1 * r2 * s) ^ 2 = 0 := by linarith
        exact eq_zero_of_pow_eq_zero hsq
      · exact absurd hdz hden_f
    · intro hz
      left
      have hsq : (r1 * r2 * s) ^ 2 = 0 := by rw [hz]; norm_num
      linarith
  · rw [wilsonDefect_rationalized h1 h2 hcs, div_eq_zero_iff]
    have hsum : denomSq r1 r2 c = (1 - r1 * r2 * c) ^ 2 + (r1 * r2 * s) ^ 2 :=
      denomSq_eq_sum_sq hcs
    have hpos_a : 0 < 1 - r1 * r2 * c := one_sub_triple_pos h1 h2 hcs
    have hpos_d : 0 < denomSq r1 r2 c := by rw [hsum]; positivity
    have hpos_sd : 0 < Real.sqrt (denomSq r1 r2 c) := Real.sqrt_pos.mpr hpos_d
    have hden_w :
        Real.sqrt (denomSq r1 r2 c) * (Real.sqrt (denomSq r1 r2 c) + (1 - r1 * r2 * c)) ≠ 0 := by
      positivity
    constructor
    · rintro (hnum | hdz)
      · have hsq : (r1 * r2 * s) ^ 2 = 0 := by linarith
        exact eq_zero_of_pow_eq_zero hsq
      · exact absurd hdz hden_w
    · intro hz
      left
      have hsq : (r1 * r2 * s) ^ 2 = 0 := by rw [hz]; norm_num
      linarith

/--
**Proved:** Evaluates the exact commutator Frobenius norm-squared for the explicit pair `H1`, `H2`
(both directly as `frobNormSq2 (H1 * H2 - H2 * H1) = 20 / 27` and via the closed-form formula at
`r1 = r2 = 1 / √13`, `c = 7 / 13`, `s = 2 * √30 / 13`).

**Intuition:** Confirms on the explicit `ℍ³` tetrahedron matrices that the factor-`128` formula
reproduces the exact non-zero curvature invariant `20 / 27`.
-/
@[unconditional]
theorem ap2_comm_frob_20_27 :
    frobNormSq2 (H1 * H2 - H2 * H1) = 20 / 27 ∧
    128 * (1 / Real.sqrt 13) ^ 2 * (1 / Real.sqrt 13) ^ 2 * (2 * Real.sqrt 30 / 13) ^ 2 /
      ((1 - (1 / Real.sqrt 13) ^ 2) ^ 2 * (1 - (1 / Real.sqrt 13) ^ 2) ^ 2) = 20 / 27 := by
  have hs13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs30 : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h13_pos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have hform :
      128 * (1 / Real.sqrt 13) ^ 2 * (1 / Real.sqrt 13) ^ 2 * (2 * Real.sqrt 30 / 13) ^ 2 /
        ((1 - (1 / Real.sqrt 13) ^ 2) ^ 2 * (1 - (1 / Real.sqrt 13) ^ 2) ^ 2) = 20 / 27 := by
    have hsq13 : (1 / Real.sqrt 13) ^ 2 = 1 / 13 := by
      field_simp [ne_of_gt h13_pos]; linarith [hs13]
    have hsq30 : (2 * Real.sqrt 30 / 13) ^ 2 = 120 / 169 := by
      nlinarith [hs30]
    rw [hsq13, hsq30]
    norm_num
  refine ⟨?_, hform⟩
  have hcomm :
      H1 * H2 - H2 * H1 =
        !![(omegaC ^ 2 - omegaC) / 9, (1 - omegaC ^ 2) / 3;
           (omegaC - 1) / 3, (omegaC - omegaC ^ 2) / 9] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H1, RadialGaugeH3And2PNTest.H1, H2] <;>
      ring
  rw [hcomm]
  unfold frobNormSq2
  rw [omegaC_sq]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.normSq_apply, omegaC, RadialGaugeH3And2PNTest.omegaC,
    Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im]
  nlinarith [hs3]

/--
**Proved:** Collinear negative control (`s = 0`, `c = 1`, `n1 = n2 = ![0, 0, 1]`,
`r1 = 1 / 2`, `r2 = 1 / 3`): proves `wilsonDefect (1 / 2) (1 / 3) 1 = 0` and
`frobNormSq2 (hyperbMat (1 / 2) n * hyperbMat (1 / 3) n - hyperbMat (1 / 3) n * hyperbMat (1 / 2) n) = 0`,
while the ultralocal entropy deficit sum satisfies
`0 < (1 - (1 + √(1 - (1 / 2) ^ 2)) / 2) + (1 - (1 + √(1 - (1 / 3) ^ 2)) / 2)`.

**Intuition:** Shows that an ultralocal entropy deficit cannot distinguish collinear commuting
displacements from curved non-commuting ones, whereas both holonomy observables vanish identically.
-/
@[unconditional]
theorem ultralocal_blindness_control :
    let n : Fin 3 → ℝ := ![0, 0, 1]
    wilsonDefect (1 / 2) (1 / 3) 1 = 0 ∧
    frobNormSq2 (hyperbMat (1 / 2) n * hyperbMat (1 / 3) n -
                 hyperbMat (1 / 3) n * hyperbMat (1 / 2) n) = 0 ∧
    0 < (1 - (1 + Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) / 2) +
        (1 - (1 + Real.sqrt (1 - (1 / 3 : ℝ) ^ 2)) / 2) := by
  dsimp only
  have hn : (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1 := by norm_num
  have hdot : (0 : ℝ) * 0 + 0 * 0 + 1 * 1 = 1 := by norm_num
  have hcs : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have h1 : |(1 / 2 : ℝ)| < 1 := by norm_num
  have h2 : |(1 / 3 : ℝ)| < 1 := by norm_num
  have hgeq := g13_curvature_equivalence (n1 := ![0, 0, 1]) (n2 := ![0, 0, 1]) h1 h2 hn hn hdot hcs
  refine ⟨hgeq.2.mpr (by norm_num), hgeq.1.mpr (by norm_num), ?_⟩
  have hs1 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) < 1 := by
    calc Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1 := Real.sqrt_one
  have hs2 : Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) < 1 := by
    calc Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1 := Real.sqrt_one
  linarith

/-!
## Section 3: Exact 2PN / 4PN Order Separation
-/

/--
**Proved:** For `c ^ 2 + s ^ 2 = 1` and `|u| < 2` (with `r1 = r2 = u / 2`), proves the exact
algebraic 2PN / 4PN order separation:
1. Exact `tan (θ_Wig / 2)` remainder past `O(u⁴)`:
   `Real.tan (thetaWig (u / 2) (u / 2) c s / 2) - ((s / 4) * u ^ 2 + (c * s / 16) * u ^ 4) = (c ^ 2 * s / 64) * u ^ 6 / (1 - c * u ^ 2 / 4)`.
2. Exact rational polynomial coefficient matching for `θ_Wig(u) = 2(t - t³/3 + ...)`:
   `2 * ((s / 4) * u ^ 2 + (c * s / 16) * u ^ 4 + (c ^ 2 * s / 64) * u ^ 6) - (2 / 3) * ((s / 4) * u ^ 2) ^ 3 = (s / 2) * u ^ 2 + (c * s / 8) * u ^ 4 + (c ^ 2 * s / 32 - s ^ 3 / 96) * u ^ 6`
   (showing exact `O(u²)` 2PN leading term linear in `s`).
3. Exact `wilsonDefect` rationalised `O(u⁴)` factorisation and zero `u²` coefficient:
   `wilsonDefect (u / 2) (u / 2) c = (s ^ 2 / 16) * u ^ 4 * (2 / (√D * (√D + (1 - c * u ^ 2 / 4))))`,
   with the exact `O(u⁸)` numerator factorisation showing `wilsonDefect (u / 2) (u / 2) c` equals
   `(s ^ 2 / 16) * u ^ 4 + (c * s ^ 2 / 32) * u ^ 6` plus an exact multiple of `s ^ 2 * u ^ 8`.
4. Exact leading-order comparison with the ultralocal entropy deficit: for `0 ≤ u ≤ 2`,
   `u ^ 2 / 16 ≤ entropyDeficit (u / 2)` (while `wilsonDefect` vanishes identically at `O(u²)`).

**Intuition:** Separates the signed Wigner holonomy angle (`O(u²)`, 2PN, linear in `sin α`) from
the quadratic Wilson defect (`O(u⁴)`, 4PN, zero `u²` term) and the ultralocal entropy deficit
(`≥ u²/16`).
-/
@[unconditional]
theorem series_2pn_4pn_separation {c s u : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hu : |u| < 2) :
    (Real.tan (thetaWig (u / 2) (u / 2) c s / 2) -
        ((s / 4) * u ^ 2 + (c * s / 16) * u ^ 4) =
      (c ^ 2 * s / 64) * u ^ 6 / (1 - c * u ^ 2 / 4)) ∧
    (2 * ((s / 4) * u ^ 2 + (c * s / 16) * u ^ 4 + (c ^ 2 * s / 64) * u ^ 6) -
        (2 / 3) * ((s / 4) * u ^ 2) ^ 3 =
      (s / 2) * u ^ 2 + (c * s / 8) * u ^ 4 + (c ^ 2 * s / 32 - s ^ 3 / 96) * u ^ 6) ∧
    (let t : ℝ := u ^ 2 / 4
     let D : ℝ := denomSq (u / 2) (u / 2) c
     let a : ℝ := 1 - c * t
     let b : ℝ := Real.sqrt D
     let A : ℝ := 2 - (1 + 2 * c * t) * D
     let B : ℝ := (1 + 2 * c * t) * a
     wilsonDefect (u / 2) (u / 2) c = (s ^ 2 / 16) * u ^ 4 * (2 / (b * (b + a))) ∧
     A ^ 2 - B ^ 2 * D =
       -t ^ 2 * (-8 * c ^ 5 * t ^ 3 + 4 * c ^ 4 * t ^ 4 - 4 * c ^ 4 * t ^ 2 +
         12 * c ^ 3 * t ^ 3 + 2 * c ^ 3 * t - 4 * c ^ 2 * t ^ 4 + 5 * c ^ 2 * t ^ 2 -
         15 * c ^ 2 - 4 * c * t ^ 3 + 6 * c * t - t ^ 2 + 3) ∧
     (wilsonDefect (u / 2) (u / 2) c - ((s ^ 2 / 16) * u ^ 4 + (c * s ^ 2 / 32) * u ^ 6)) *
       (b * (b + a) * (A + B * b)) =
       (s ^ 2 / 256) * u ^ 8 *
         (8 * c ^ 5 * t ^ 3 - 4 * c ^ 4 * t ^ 4 + 4 * c ^ 4 * t ^ 2 -
          12 * c ^ 3 * t ^ 3 - 2 * c ^ 3 * t + 4 * c ^ 2 * t ^ 4 - 5 * c ^ 2 * t ^ 2 +
          15 * c ^ 2 + 4 * c * t ^ 3 - 6 * c * t + t ^ 2 - 3)) ∧
    u ^ 2 / 16 ≤ entropyDeficit (u / 2) := by
  have hr : |u / 2| < 1 := by
    rw [abs_div]; norm_num; linarith
  have hpos_a : 0 < 1 - (u / 2) * (u / 2) * c := one_sub_triple_pos hr hr hcs
  have hpos_a' : 0 < 1 - c * u ^ 2 / 4 := by linarith
  have htan := (wigner_angle_exact hr hr hcs).1
  have hwd := wilsonDefect_rationalized hr hr hcs
  have hsum : denomSq (u / 2) (u / 2) c = (1 - (u / 2) * (u / 2) * c) ^ 2 + ((u / 2) * (u / 2) * s) ^ 2 :=
    denomSq_eq_sum_sq hcs
  have hpos_d : 0 < denomSq (u / 2) (u / 2) c := by rw [hsum]; positivity
  have hpos_sd : 0 < Real.sqrt (denomSq (u / 2) (u / 2) c) := Real.sqrt_pos.mpr hpos_d
  have hsd_sq : Real.sqrt (denomSq (u / 2) (u / 2) c) ^ 2 = denomSq (u / 2) (u / 2) c :=
    Real.sq_sqrt (le_of_lt hpos_d)
  have hden_w :
      0 < Real.sqrt (denomSq (u / 2) (u / 2) c) *
          (Real.sqrt (denomSq (u / 2) (u / 2) c) + (1 - (u / 2) * (u / 2) * c)) := by
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htan]
    have hrew : (u / 2) * (u / 2) * s / (1 - (u / 2) * (u / 2) * c) =
        (s / 4) * u ^ 2 / (1 - c * u ^ 2 / 4) := by ring
    rw [hrew]
    have hne : 1 - c * u ^ 2 / 4 ≠ 0 := ne_of_gt hpos_a'
    apply (eq_div_iff hne).mpr
    rw [sub_mul, div_mul_cancel₀ _ hne]
    ring
  · ring
  · dsimp only
    set t : ℝ := u ^ 2 / 4
    set D : ℝ := denomSq (u / 2) (u / 2) c
    set a : ℝ := 1 - c * t
    set b : ℝ := Real.sqrt D
    set A : ℝ := 2 - (1 + 2 * c * t) * D
    set B : ℝ := (1 + 2 * c * t) * a
    have ha_eq : 1 - (u / 2) * (u / 2) * c = a := by simp only [a, t]; ring
    have hD_eq : D = 1 - 2 * c * t + t ^ 2 := by simp only [D, denomSq, t]; ring
    have hb_sq : b ^ 2 = D := hsd_sq
    have hwd_eq : wilsonDefect (u / 2) (u / 2) c = (s ^ 2 / 16) * u ^ 4 * (2 / (b * (b + a))) := by
      rw [hwd, ha_eq]
      ring
    have hdiff_sq :
        A ^ 2 - B ^ 2 * D =
          -t ^ 2 * (-8 * c ^ 5 * t ^ 3 + 4 * c ^ 4 * t ^ 4 - 4 * c ^ 4 * t ^ 2 +
            12 * c ^ 3 * t ^ 3 + 2 * c ^ 3 * t - 4 * c ^ 2 * t ^ 4 + 5 * c ^ 2 * t ^ 2 -
            15 * c ^ 2 - 4 * c * t ^ 3 + 6 * c * t - t ^ 2 + 3) := by
      simp only [A, B, a]
      rw [hD_eq]
      ring
    have hba_pos : 0 < b * (b + a) := by
      have : a = 1 - (u / 2) * (u / 2) * c := ha_eq.symm
      rw [this]; exact hden_w
    refine ⟨hwd_eq, hdiff_sq, ?_⟩
    have hlin :
        (wilsonDefect (u / 2) (u / 2) c - ((s ^ 2 / 16) * u ^ 4 + (c * s ^ 2 / 32) * u ^ 6)) *
          (b * (b + a)) = (s ^ 2 / 16) * u ^ 4 * (A - B * b) := by
      rw [hwd_eq]
      have hba_ne : b * (b + a) ≠ 0 := ne_of_gt hba_pos
      have hcancel : (s ^ 2 / 16) * u ^ 4 * (2 / (b * (b + a))) * (b * (b + a)) =
          (s ^ 2 / 16) * u ^ 4 * 2 := by
        rw [mul_assoc, div_mul_cancel₀ _ hba_ne]
      have hsub :
          ((s ^ 2 / 16) * u ^ 4 * (2 / (b * (b + a))) -
            ((s ^ 2 / 16) * u ^ 4 + (c * s ^ 2 / 32) * u ^ 6)) * (b * (b + a)) =
          (s ^ 2 / 16) * u ^ 4 * (2 - (1 + 2 * c * t) * (b * (b + a))) := by
        rw [sub_mul, hcancel]
        simp only [t]
        ring
      rw [hsub]
      congr 1
      simp only [A, B]
      rw [show b * (b + a) = b ^ 2 + a * b by ring, hb_sq]
      ring
    calc (wilsonDefect (u / 2) (u / 2) c - ((s ^ 2 / 16) * u ^ 4 + (c * s ^ 2 / 32) * u ^ 6)) *
            (b * (b + a) * (A + B * b))
        = ((wilsonDefect (u / 2) (u / 2) c - ((s ^ 2 / 16) * u ^ 4 + (c * s ^ 2 / 32) * u ^ 6)) *
            (b * (b + a))) * (A + B * b) := by ring
      _ = (s ^ 2 / 16) * u ^ 4 * (A - B * b) * (A + B * b) := by rw [hlin]
      _ = (s ^ 2 / 16) * u ^ 4 * (A ^ 2 - B ^ 2 * b ^ 2) := by ring
      _ = (s ^ 2 / 16) * u ^ 4 * (A ^ 2 - B ^ 2 * D) := by rw [hb_sq]
      _ = (s ^ 2 / 256) * u ^ 8 *
            (8 * c ^ 5 * t ^ 3 - 4 * c ^ 4 * t ^ 4 + 4 * c ^ 4 * t ^ 2 -
             12 * c ^ 3 * t ^ 3 - 2 * c ^ 3 * t + 4 * c ^ 2 * t ^ 4 - 5 * c ^ 2 * t ^ 2 +
             15 * c ^ 2 + 4 * c * t ^ 3 - 6 * c * t + t ^ 2 - 3) := by
            rw [hdiff_sq]
            simp only [t]
            ring
  · have hr2 : (u / 2) ^ 2 ≤ 1 := by
      have habs := abs_lt.mp hr
      nlinarith
    have hs_nn : 0 ≤ Real.sqrt (1 - (u / 2) ^ 2) := Real.sqrt_nonneg _
    have hs_le1 : Real.sqrt (1 - (u / 2) ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - (u / 2) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := Real.sqrt_one
    have hs_sq : Real.sqrt (1 - (u / 2) ^ 2) ^ 2 = 1 - (u / 2) ^ 2 := Real.sq_sqrt (by linarith)
    have hden_pos : 0 < 1 + Real.sqrt (1 - (u / 2) ^ 2) := by linarith
    have hrat : entropyDeficit (u / 2) = u ^ 2 / (8 * (1 + Real.sqrt (1 - (u / 2) ^ 2))) := by
      unfold entropyDeficit
      apply (eq_div_iff (by linarith)).mpr
      nlinarith [hs_sq]
    rw [hrat]
    exact div_le_div_of_nonneg_left (sq_nonneg u) (by linarith) (by linarith)

/-!
## Section 4: Headline Theorem
-/

/--
**Proved:** Headline bundle combining (1) the Wigner–Gauss–Bonnet denominator identity, unit `SU(2)`
quaternion norm, and exact half-angle formulas; (2) the exact evaluation on `H1`, `H2`
(`cos α = 7 / 13`, `tan(θ_Wig / 2) = √30 / 81`, `wignerTr = 162 / √6591 = 54 √39 / 169`,
`frobNormSq2 = 20 / 27`); (3) the factor-`128` Pauli commutator norm, non-ultralocal curvature
equivalence, and collinear negative control; and (4) the exact 2PN (`O(u²)`) vs. 4PN (`O(u⁴)`)
order separation between `thetaWig` and `wilsonDefect`.

**Intuition:** Packages the complete unconditional Lean 4 verification of overlapping triple
holonomy, non-ultralocal curvature equivalence, and 2PN/4PN separation with zero extra choices
(`𝒱 = ∅`).
-/
@[unconditional]
theorem overlapping_triple_holonomy_and_curvature_headline :
    (∀ r1 r2 c s : ℝ, |r1| < 1 → |r2| < 1 → c ^ 2 + s ^ 2 = 1 →
      wignerTr r1 r2 c ^ 2 + (2 * r1 * r2 * s / Real.sqrt (denomSq r1 r2 c)) ^ 2 = 4 ∧
      Real.tan (thetaWig r1 r2 c s / 2) = r1 * r2 * s / (1 - r1 * r2 * c) ∧
      2 * Real.cos (thetaWig r1 r2 c s / 2) = wignerTr r1 r2 c) ∧
    (((H1 - (7 / 6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (H2 - (7 / 6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace /
      (2 * (13 / 36 : ℂ)) = (7 / 13 : ℂ) ∧
     wignerTr (1 / Real.sqrt 13) (1 / Real.sqrt 13) (7 / 13) = 162 / Real.sqrt 6591 ∧
     wignerTr (1 / Real.sqrt 13) (1 / Real.sqrt 13) (7 / 13) = 54 * Real.sqrt 39 / 169 ∧
     frobNormSq2 (H1 * H2 - H2 * H1) = 20 / 27) ∧
    (∀ r1 r2 c s : ℝ, ∀ n1 n2 : Fin 3 → ℝ,
      |r1| < 1 → |r2| < 1 →
      n1 0 ^ 2 + n1 1 ^ 2 + n1 2 ^ 2 = 1 →
      n2 0 ^ 2 + n2 1 ^ 2 + n2 2 ^ 2 = 1 →
      n1 0 * n2 0 + n1 1 * n2 1 + n1 2 * n2 2 = c →
      c ^ 2 + s ^ 2 = 1 →
      frobNormSq2 (hyperbMat r1 n1 * hyperbMat r2 n2 - hyperbMat r2 n2 * hyperbMat r1 n1) =
        128 * r1 ^ 2 * r2 ^ 2 * s ^ 2 / ((1 - r1 ^ 2) ^ 2 * (1 - r2 ^ 2) ^ 2) ∧
      (frobNormSq2 (hyperbMat r1 n1 * hyperbMat r2 n2 - hyperbMat r2 n2 * hyperbMat r1 n1) = 0 ↔
        r1 * r2 * s = 0) ∧
      (wilsonDefect r1 r2 c = 0 ↔ r1 * r2 * s = 0)) ∧
    (wilsonDefect (1 / 2) (1 / 3) 1 = 0 ∧
     0 < (1 - (1 + Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) / 2) +
         (1 - (1 + Real.sqrt (1 - (1 / 3 : ℝ) ^ 2)) / 2)) ∧
    (∀ c s u : ℝ, c ^ 2 + s ^ 2 = 1 → |u| < 2 →
      Real.tan (thetaWig (u / 2) (u / 2) c s / 2) -
          ((s / 4) * u ^ 2 + (c * s / 16) * u ^ 4) =
        (c ^ 2 * s / 64) * u ^ 6 / (1 - c * u ^ 2 / 4) ∧
      u ^ 2 / 16 ≤ entropyDeficit (u / 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r1 r2 c s h1 h2 hcs
    exact ⟨(wigner_denom_and_unitarity h1 h2 hcs).2.2.2,
      (wigner_angle_exact h1 h2 hcs).1,
      (wigner_angle_exact h1 h2 hcs).2⟩
  · exact ⟨ap2_exact_wigner_match.1, ap2_exact_wigner_match.2.2.2.1,
      ap2_exact_wigner_match.2.2.2.2, ap2_comm_frob_20_27.1⟩
  · intro r1 r2 c s n1 n2 h1 h2 hn1 hn2 hdot hcs
    exact ⟨pauli_commutator_frob_norm hn1 hn2 hdot hcs,
      (g13_curvature_equivalence h1 h2 hn1 hn2 hdot hcs).1,
      (g13_curvature_equivalence h1 h2 hn1 hn2 hdot hcs).2⟩
  · exact ⟨ultralocal_blindness_control.1, ultralocal_blindness_control.2.2⟩
  · intro c s u hcs hu
    exact ⟨(series_2pn_4pn_separation hcs hu).1, (series_2pn_4pn_separation hcs hu).2.2.2⟩

end UniversalRelativityCert.Physics.OverlappingTripleHolonomyAndCurvature
