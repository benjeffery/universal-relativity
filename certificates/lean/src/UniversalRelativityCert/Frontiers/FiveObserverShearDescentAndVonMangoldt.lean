import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
import UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface
import UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1
import UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
import UniversalRelativityCert.Frontiers.ArakiWoodsFactorialityAndPenroseTypeIII1
import UniversalRelativityCert.Frontiers.SobolevPrimeWeightingAndWeilSquare
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Five-Observer Bipyramid, Role-Exchange Shear, Dense `4^ℤ 3^ℤ` Type `III₁`, and von Mangoldt Descent

**Proved:** Unconditional (`𝒱 = ∅`, `smooth: no`) Lean 4.36.0 certificate formalizing five
connected geometric, algebraic, and arithmetic theorems:
1. **Five-Observer Bipyramid Forced by `S₃` (`five_observer_bipyramid_forced_by_s3`):**
   `R3Mat = diag(ω, 1)` cycles `{[1:1], [ω:1], [ω²:1]}` projectively and `poleSwapJ` fixes
   `[1:1]` while swapping `[ω:1] ↔ [ω²:1]`. The unique size-2 `R3Mat`-fixed locus is
   `{[0:1], [1:0]}` (swapped by `poleSwapJ`), giving `5 = 3 + 2` observer directions, while the
   union of the two size-3 `S₃`-orbits `{1, ω, ω²}` and `{-1, -ω, -ω²}` equals `Set.range hexUnit`
   (`-ω = lamM`, `-ω² = lamP`).
2. **GPS Bipyramid Decomposition & Nonlinear Hyperbolic Busemann Defect in `B³`
   (`bipyramid_gps_decomposition_and_hyperbolic_busemann_defect`):**
   Defines the five unit axes `bipU : Fin 5 → (Fin 3 → ℝ)` (`3` equatorial + `2` antipodal poles
   sharing one `ℝP²` nematic tensor `nematicQ (bipU 4) = nematicQ (bipU 3)`) and the primitive
   weight-`(2, 2, 2, -3, -3)` discrepancy `bipDelta r = (r 0 + r 1 + r 2)/3 - (r 3 + r 4)/2`.
   Proves exact linearised GPS recovery (`t` and `x`), exact vanishing `bipDelta r = 0`, shift
   invariance, Roman-surface coincidence loss when `r 3 = r 4`, and for the nonlinear hyperbolic
   Busemann clock in `B³` exact conformal-factor cancellation plus strictly negative polar defect
   and strictly positive equatorial defect.
3. **Unique Role-Exchange Shear, Passive Transport, & Golden Distortion
   (`role_exchange_shear_passive_vs_relative_and_golden_distortion`):**
   Any invertible `g : Matrix (Fin 2) (Fin 2) ℂ` mapping `[0:1] ↦ [1:1]`, `[1:1] ↦ [0:1]`,
   `[1:0] ↦ [1:0]` projectively is a nonzero scalar multiple of `shearT = !![-1, 1; 0, 1]`.
   Proves passive congruence invariance of Hermitian pairings under every invertible `g`, and
   proves `shearTᴴ * shearT = !![1, -1; -1, 2]` (`det = 1`, `trace = 3`, non-scalar) has
   eigenvalues `phi ^ 2` and `phiInv ^ 2`.
4. **Sixfold Sheared Switch Table, Dense `4^ℤ 3^ℤ` Type `III₁`, Degree-5 Seesaw, Lobachevsky,
   Bargmann Phase & 5-of-6 Icosahedral Basis (`sixfold_sheared_type_iii1_and_pentagon_seesaw`):**
   Evaluates the sheared observer axis `shearedAxis z` across `hexUnit` (`rp2Ratio` values
   `{0, 1, 1/3, 1/4, 1/3, 1}`), proves the alternating `{1/4, 1/3}` sequence `fourThreeSeq`
   escapes Type `I` and realises a dense `4^ℤ 3^ℤ` modular ratio set in `(0, ∞)`, proves the
   degree-5 pentagon seesaw (`5` and `φ²`) matching both unsheared and sheared `rp2Ratio`, and
   certifies Lobachevsky parallelism, 3-observer Bargmann imaginary part `√6 / 12 ≠ 0`, and the
   linearly independent 5-of-6 icosahedral nematic basis.
5. **Exact Arbitrary-Degree Chord Descent & von Mangoldt `Λ(n)`
   (`cyclotomic_chord_descent_and_von_mangoldt`):**
   Proves `∏_{k < m} (a - r exp(2π i k / m)) = a^m - z` whenever `r^m = z` (`m ≥ 1`), the
   additive logarithmic descent for `a = 1, z ≠ 1`, and identifies the primitive log-chord
   dispersion `primLogDisp n` with `log ‖(cyclotomic n ℂ).eval 1‖`, yielding `log p` on prime
   powers `p^k` (matching `weilPrimeWeight p k α` after dividing by `p^(k α)`) and `0` on
   non-prime-powers `n > 1`, with explicit witnesses `n = 2, 3, 4, 5, 6, 8, 9, 10, 30`.

**Intuition:** Shows how `S₃` forces a `5`-observer bipyramid whose linear GPS clock cancels
identically while its nonlinear `B³` Busemann clock detects interior curvature; how the unique
role-exchange shear `T(z) = 1 - z` introduces golden distortion and feeds a dense `4^ℤ 3^ℤ`
Type `III₁` switch sequence; and how exact cyclotomic chord descent across arbitrary degree
produces the von Mangoldt function `Λ(n)` directly from unit-circle distances.

* **Scope:** Covers finite algebraic observer configurations (`Fin 2`, `Fin 3`, `Fin 5`,
  `Fin 6`), `2 × 2` and `3 × 3` matrices over `ℝ` and `ℂ`, unit-ball Busemann clocks, modular
  ratio sets on `FockConfig`, and finite cyclotomic products over `ℂ`.
* **Verification status:** All theorems are `@[unconditional]` (`𝒱 = ∅`) using only the standard
  Lean kernel foundations. The modular example uses `fourThreeSeq` and a specified observer
  triangle.
-/

namespace UniversalRelativityCert.Frontiers.FiveObserverShearDescentAndVonMangoldt

open scoped BigOperators Matrix ComplexConjugate
open Filter Topology Polynomial
open UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
  (omegaC omegaC_identities lamP lamM lamP_lamM_algebra hexUnit)
open UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface
  (poleSwapJ nematicQ)
open UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1
  (dot3 cross3 IsUnitAxis pauliRefl poleProj rp2Ratio trace_poleProj_mul trace_poleProj_neg_mul)
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
  (FockConfig globalModRatio vacuumOverlapProd siteRatio phi phiInv
   mkEvenConfig mkOddConfig araki_woods_type_i_vs_non_type_i_dichotomy)
open UniversalRelativityCert.Frontiers.ArakiWoodsFactorialityAndPenroseTypeIII1
  (phi_sq irrational_sqrt_five)
open UniversalRelativityCert.Frontiers.SobolevPrimeWeightingAndWeilSquare
  (weilPrimeWeight)
open UniversalRelativityCert.Arithmetic.TypeIII1RatioSetHSMIFloorAnd2DPeierls
  (two_pow_ne_three_pow log_two_div_log_three_irrational)

/-! ## Section 1: Five-Observer Bipyramid Uniquely Forced by `S₃` -/

/-- Projective equivalence on homogeneous pairs `Fin 2 → ℂ`: equal up to a nonzero scalar. -/
def projEq (u v : Fin 2 → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ u = c • v

/-- Order-3 diagonal rotation matrix `diag(ω, 1)` implementing `z ↦ ω z` on `ℂP¹`. -/
noncomputable def R3Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![omegaC, 0; 0, 1]

private lemma omegaC_sq' : omegaC ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ :=
  omegaC_identities.1
private lemma omegaC_cube' : omegaC ^ 3 = 1 := omegaC_identities.2.1
private lemma omegaC_sum' : 1 + omegaC + omegaC ^ 2 = 0 := omegaC_identities.2.2.1
private lemma omegaC_ne_zero' : omegaC ≠ 0 := fun h => by
  have := omegaC_cube'; simp [h] at this
private lemma omegaC_sq_ne_zero' : omegaC ^ 2 ≠ 0 := pow_ne_zero 2 omegaC_ne_zero'
private lemma omegaC_ne_one' : omegaC ≠ 1 := omegaC_identities.2.2.2.2.2.2.1

/--
**Proved:** Under the `S₃` generators `R3Mat = diag(ω, 1)` and `poleSwapJ = !![0, 1; 1, 0]`:
1. `R3Mat` cycles `{![1, 1], ![ω, 1], ![ω², 1]}` projectively, and `poleSwapJ` fixes `![1, 1]`
   while swapping `![ω, 1] ↔ ![ω², 1]`;
2. The unique fixed points of `R3Mat` on `ℂP¹` are `![0, 1]` and `![1, 0]` (forming the unique
   size-2 `S₃`-orbit swapped by `poleSwapJ`);
3. The union of the two size-3 `S₃`-orbits `{1, ω, ω²}` and `{-1, -ω, -ω²}` equals
   `Set.range hexUnit`, with `-ω = lamM`, `-ω² = lamP`, and `hexUnit 3 = -1`.

**Intuition:** The `S₃` symmetry of a distinct triple on `ℂP¹` forces the five-observer
bipyramid (`3` equatorial + `2` polar points), while pairing it with its negative produces the
regular Eisenstein hexagon.
-/
@[unconditional]
theorem five_observer_bipyramid_forced_by_s3 :
    (projEq (R3Mat.mulVec ![1, 1]) ![omegaC, 1] ∧
      projEq (R3Mat.mulVec ![omegaC, 1]) ![omegaC ^ 2, 1] ∧
      projEq (R3Mat.mulVec ![omegaC ^ 2, 1]) ![1, 1]) ∧
    (projEq (poleSwapJ.mulVec ![1, 1]) ![1, 1] ∧
      projEq (poleSwapJ.mulVec ![omegaC, 1]) ![omegaC ^ 2, 1] ∧
      projEq (poleSwapJ.mulVec ![omegaC ^ 2, 1]) ![omegaC, 1]) ∧
    (∀ v : Fin 2 → ℂ, v ≠ 0 →
      (projEq (R3Mat.mulVec v) v ↔ projEq v ![0, 1] ∨ projEq v ![1, 0])) ∧
    (projEq (poleSwapJ.mulVec ![0, 1]) ![1, 0] ∧
      projEq (poleSwapJ.mulVec ![1, 0]) ![0, 1]) ∧
    ({(1 : ℂ), omegaC, omegaC ^ 2} ∪ {-1, -omegaC, -omegaC ^ 2} = Set.range hexUnit ∧
      -omegaC = lamM ∧ -omegaC ^ 2 = lamP ∧ hexUnit 3 = -1) := by
  have h3 := omegaC_cube'
  have hP := lamP_lamM_algebra.1
  have hM := lamP_lamM_algebra.2.1
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, hM.symm, hP.symm, rfl⟩⟩
  · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp [R3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp [R3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_two]⟩
  · exact ⟨1, one_ne_zero, by
      ext i; fin_cases i <;> simp [R3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination h3⟩
  · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp [poleSwapJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  · exact ⟨omegaC, omegaC_ne_zero', by
      ext i; fin_cases i <;> simp [poleSwapJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -h3⟩
  · exact ⟨omegaC ^ 2, omegaC_sq_ne_zero', by
      ext i; fin_cases i <;> simp [poleSwapJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -h3⟩
  · intro v hv
    constructor
    · rintro ⟨c, hc, hEq⟩
      have h0 : omegaC * v 0 = c * v 0 := by
        simpa [R3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hEq 0
      have h1 : v 1 = c * v 1 := by
        simpa [R3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hEq 1
      by_cases hv0 : v 0 = 0
      · left
        have hv1 : v 1 ≠ 0 := fun hz => hv (by ext i; fin_cases i <;> simp [hv0, hz])
        exact ⟨v 1, hv1, by ext i; fin_cases i <;> simp [hv0]⟩
      · by_cases hv1 : v 1 = 0
        · right
          exact ⟨v 0, hv0, by ext i; fin_cases i <;> simp [hv1]⟩
        · exfalso
          have hc_eq1 : c = omegaC := mul_right_cancel₀ hv0 (by linear_combination -h0)
          have hc_eq2 : c = 1 := mul_right_cancel₀ hv1 (by linear_combination -h1)
          exact omegaC_ne_one' (hc_eq1.symm.trans hc_eq2)
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact ⟨1, one_ne_zero, by
          ext i; fin_cases i <;> simp [R3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
      · exact ⟨omegaC, omegaC_ne_zero', by
          ext i; fin_cases i <;> simp [R3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp [poleSwapJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp [poleSwapJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  · ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))

/-! ## Section 2: GPS Bipyramid Decomposition (`5 = 1 + 3 + 1`) & Hyperbolic Busemann Defect -/

/-- Five unit axes of the triangular bipyramid in `ℝ³`: three equatorial + two antipodal poles. -/
noncomputable def bipU : Fin 5 → (Fin 3 → ℝ)
  | 0 => ![1, 0, 0]
  | 1 => ![-(1 / 2 : ℝ), Real.sqrt 3 / 2, 0]
  | 2 => ![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2), 0]
  | 3 => ![0, 0, 1]
  | 4 => ![0, 0, -1]

/-- Unique primitive bipyramid clock discrepancy `(r₀ + r₁ + r₂) / 3 - (r₃ + r₄) / 2`. -/
noncomputable def bipDelta (r : Fin 5 → ℝ) : ℝ :=
  (r 0 + r 1 + r 2) / 3 - (r 3 + r 4) / 2

/-- Nonlinear hyperbolic Busemann clock in the Poincaré unit ball `B³`. -/
noncomputable def busemann (u x : Fin 3 → ℝ) : ℝ :=
  Real.log ((1 - dot3 x x) / dot3 (x - u) (x - u))

private lemma dot3_sub_pos_of_unit_lt_one {u x : Fin 3 → ℝ}
    (hu : IsUnitAxis u) (hx : dot3 x x < 1) : 0 < dot3 (x - u) (x - u) := by
  have hnn : 0 ≤ dot3 (x - u) (x - u) := by
    simp only [dot3, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 - u 0), sq_nonneg (x 1 - u 1), sq_nonneg (x 2 - u 2)]
  have hne : dot3 (x - u) (x - u) ≠ 0 := by
    intro h0
    simp only [dot3, Fin.sum_univ_three, Pi.sub_apply] at h0
    have e0 : x 0 = u 0 := by nlinarith [sq_nonneg (x 0 - u 0), sq_nonneg (x 1 - u 1), sq_nonneg (x 2 - u 2)]
    have e1 : x 1 = u 1 := by nlinarith [sq_nonneg (x 0 - u 0), sq_nonneg (x 1 - u 1), sq_nonneg (x 2 - u 2)]
    have e2 : x 2 = u 2 := by nlinarith [sq_nonneg (x 0 - u 0), sq_nonneg (x 1 - u 1), sq_nonneg (x 2 - u 2)]
    have hxeq : x = u := by ext i; fin_cases i <;> simp [e0, e1, e2]
    rw [hxeq, hu] at hx; linarith
  exact lt_of_le_of_ne hnn hne.symm

/--
**Proved:** Complete GPS decomposition and nonlinear hyperbolic Busemann defect for the
five-observer triangular bipyramid `bipU`:
1. All five `bipU i` are unit axes, `bipU 4 = -bipU 3`, and `nematicQ (bipU 4) = nematicQ (bipU 3)`;
2. For linearised arrivals `r i = t + dot3 (bipU i) x`: exact equatorial and polar time recovery
   (`= t`), exact spatial recovery `(x 0, x 1, x 2)`, exact vanishing `bipDelta r = 0`
   (equivalently `2 * (r 0 + r 1 + r 2) = 3 * (r 3 + r 4)` with `2 + 2 + 2 = 3 + 3 = Nat.lcm 2 3`),
   and shift invariance `bipDelta (fun i => r i + t + dot3 (bipU i) x) = bipDelta r`;
3. Roman-surface coincidence control: `r 3 = r 4 → (r 3 - r 4) / 2 = 0`;
4. Nonlinear hyperbolic Busemann clock in `B³`: exact conformal-factor cancellation in
   `6 * bipDelta`, strictly negative defect on the polar axis `![0, 0, z]` (`0 < |z| < 1`),
   and strictly positive defect on the equatorial axis `![r, 0, 0]` (`0 < r < 1`).

**Intuition:** Flat linear clocks cannot tell the five bipyramid observers apart (`bipDelta = 0`),
while the nonlinear Poincaré-ball Busemann clock cancels the conformal factor identically and
separates polar from equatorial interior displacements by sign.
-/
@[unconditional]
theorem bipyramid_gps_decomposition_and_hyperbolic_busemann_defect :
    (∀ i : Fin 5, IsUnitAxis (bipU i)) ∧
    bipU 4 = -(bipU 3) ∧
    nematicQ (bipU 4) = nematicQ (bipU 3) ∧
    (∀ (t : ℝ) (x : Fin 3 → ℝ),
      let r : Fin 5 → ℝ := fun i => t + dot3 (bipU i) x
      (r 0 + r 1 + r 2) / 3 = t ∧
      (r 3 + r 4) / 2 = t ∧
      (2 * r 0 - r 1 - r 2) / 3 = x 0 ∧
      (r 1 - r 2) / Real.sqrt 3 = x 1 ∧
      (r 3 - r 4) / 2 = x 2 ∧
      bipDelta r = 0 ∧
      2 * (r 0 + r 1 + r 2) = 3 * (r 3 + r 4)) ∧
    (2 + 2 + 2 = 6 ∧ 3 + 3 = 6 ∧ Nat.lcm 2 3 = 6) ∧
    (∀ (r : Fin 5 → ℝ) (t : ℝ) (x : Fin 3 → ℝ),
      bipDelta (fun i => r i + t + dot3 (bipU i) x) = bipDelta r) ∧
    (∀ r : Fin 5 → ℝ, r 3 = r 4 → (r 3 - r 4) / 2 = 0) ∧
    (∀ x : Fin 3 → ℝ, dot3 x x < 1 →
      6 * bipDelta (fun i => busemann (bipU i) x) =
        3 * Real.log (dot3 (x - bipU 3) (x - bipU 3) * dot3 (x - bipU 4) (x - bipU 4)) -
        2 * Real.log (dot3 (x - bipU 0) (x - bipU 0) * dot3 (x - bipU 1) (x - bipU 1) *
          dot3 (x - bipU 2) (x - bipU 2))) ∧
    (∀ z : ℝ, |z| < 1 →
      busemann (bipU 3) ![0, 0, z] + busemann (bipU 4) ![0, 0, z] = 0 ∧
      (busemann (bipU 3) ![0, 0, z] - busemann (bipU 4) ![0, 0, z]) / 2 =
        Real.log ((1 + z) / (1 - z)) ∧
      bipDelta (fun i => busemann (bipU i) ![0, 0, z]) =
        Real.log ((1 - z ^ 2) / (1 + z ^ 2)) ∧
      (0 < |z| → bipDelta (fun i => busemann (bipU i) ![0, 0, z]) < 0)) ∧
    (∀ r : ℝ, 0 < r → r < 1 →
      dot3 (![r, 0, 0] - bipU 0) (![r, 0, 0] - bipU 0) *
        dot3 (![r, 0, 0] - bipU 1) (![r, 0, 0] - bipU 1) *
        dot3 (![r, 0, 0] - bipU 2) (![r, 0, 0] - bipU 2) = (r ^ 3 - 1) ^ 2 ∧
      6 * bipDelta (fun i => busemann (bipU i) ![r, 0, 0]) =
        2 * Real.log ((1 + r ^ 2) ^ 3 / (1 - r ^ 3) ^ 2) ∧
      0 < bipDelta (fun i => busemann (bipU i) ![r, 0, 0])) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsq3_pos
  have hunit : ∀ i : Fin 5, IsUnitAxis (bipU i) := by
    intro i; fin_cases i <;> simp [IsUnitAxis, dot3, bipU, Fin.sum_univ_three] <;> nlinarith [hsq3]
  have hanti : bipU 4 = -(bipU 3) := by ext i; fin_cases i <;> simp [bipU]
  have hnem : nematicQ (bipU 4) = nematicQ (bipU 3) := by
    rw [hanti]; ext i j; simp [nematicQ]
  have hconf : ∀ x : Fin 3 → ℝ, dot3 x x < 1 →
      6 * bipDelta (fun i => busemann (bipU i) x) =
        3 * Real.log (dot3 (x - bipU 3) (x - bipU 3) * dot3 (x - bipU 4) (x - bipU 4)) -
        2 * Real.log (dot3 (x - bipU 0) (x - bipU 0) * dot3 (x - bipU 1) (x - bipU 1) *
          dot3 (x - bipU 2) (x - bipU 2)) := by
    intro x hx
    have hA : 0 < 1 - dot3 x x := by linarith
    have hd : ∀ i : Fin 5, 0 < dot3 (x - bipU i) (x - bipU i) :=
      fun i => dot3_sub_pos_of_unit_lt_one (hunit i) hx
    have hlog : ∀ i : Fin 5, busemann (bipU i) x =
        Real.log (1 - dot3 x x) - Real.log (dot3 (x - bipU i) (x - bipU i)) :=
      fun i => Real.log_div hA.ne' (hd i).ne'
    unfold bipDelta
    simp only [hlog]
    rw [Real.log_mul (hd 3).ne' (hd 4).ne',
        Real.log_mul (mul_pos (hd 0) (hd 1)).ne' (hd 2).ne',
        Real.log_mul (hd 0).ne' (hd 1).ne']
    ring
  refine ⟨hunit, hanti, hnem, ?_, by decide, ?_, fun r h => by rw [h]; ring, hconf, ?_, ?_⟩
  · intro t x
    dsimp only
    have heq_dot : dot3 (bipU 0) x = x 0 ∧
        dot3 (bipU 1) x = -(x 0) / 2 + Real.sqrt 3 / 2 * x 1 ∧
        dot3 (bipU 2) x = -(x 0) / 2 - Real.sqrt 3 / 2 * x 1 ∧
        dot3 (bipU 3) x = x 2 ∧
        dot3 (bipU 4) x = -(x 2) := by
      refine ⟨by simp [dot3, bipU, Fin.sum_univ_three],
        by simp [dot3, bipU, Fin.sum_univ_three]; ring,
        by simp [dot3, bipU, Fin.sum_univ_three]; ring,
        by simp [dot3, bipU, Fin.sum_univ_three],
        by simp [dot3, bipU, Fin.sum_univ_three]⟩
    rcases heq_dot with ⟨d0, d1, d2, d3, d4⟩
    rw [d0, d1, d2, d3, d4]
    refine ⟨by ring, by ring, by ring, by field_simp [hsq3_ne]; ring, by ring,
      by unfold bipDelta; dsimp only; rw [d0, d1, d2, d3, d4]; ring, by ring⟩
  · intro r t x
    unfold bipDelta; dsimp only
    have d0 : dot3 (bipU 0) x = x 0 := by simp [dot3, bipU, Fin.sum_univ_three]
    have d1 : dot3 (bipU 1) x = -(x 0) / 2 + Real.sqrt 3 / 2 * x 1 := by
      simp [dot3, bipU, Fin.sum_univ_three]; ring
    have d2 : dot3 (bipU 2) x = -(x 0) / 2 - Real.sqrt 3 / 2 * x 1 := by
      simp [dot3, bipU, Fin.sum_univ_three]; ring
    have d3 : dot3 (bipU 3) x = x 2 := by simp [dot3, bipU, Fin.sum_univ_three]
    have d4 : dot3 (bipU 4) x = -(x 2) := by simp [dot3, bipU, Fin.sum_univ_three]
    rw [d0, d1, d2, d3, d4]; ring
  · intro z hz
    have hz2 : z ^ 2 < 1 := by nlinarith [sq_abs z, abs_lt.mp hz]
    have h1mz : 0 < 1 - z := by linarith [(abs_lt.mp hz).2]
    have h1pz : 0 < 1 + z := by linarith [(abs_lt.mp hz).1]
    have h1mz2 : 0 < 1 - z ^ 2 := by linarith
    have h1pz2 : 0 < 1 + z ^ 2 := by positivity
    have hd_dot : dot3 ![0, 0, z] ![0, 0, z] = z ^ 2 := by
      simp [dot3, Fin.sum_univ_three, pow_two]
    have hd0 : dot3 (![0, 0, z] - bipU 0) (![0, 0, z] - bipU 0) = 1 + z ^ 2 := by
      simp [dot3, bipU, Fin.sum_univ_three]; ring
    have hd1 : dot3 (![0, 0, z] - bipU 1) (![0, 0, z] - bipU 1) = 1 + z ^ 2 := by
      simp [dot3, bipU, Fin.sum_univ_three]; nlinarith [hsq3]
    have hd2 : dot3 (![0, 0, z] - bipU 2) (![0, 0, z] - bipU 2) = 1 + z ^ 2 := by
      simp [dot3, bipU, Fin.sum_univ_three]; nlinarith [hsq3]
    have hd3 : dot3 (![0, 0, z] - bipU 3) (![0, 0, z] - bipU 3) = (1 - z) ^ 2 := by
      simp [dot3, bipU, Fin.sum_univ_three]; ring
    have hd4 : dot3 (![0, 0, z] - bipU 4) (![0, 0, z] - bipU 4) = (1 + z) ^ 2 := by
      simp [dot3, bipU, Fin.sum_univ_three]; ring
    have hb3 : busemann (bipU 3) ![0, 0, z] = Real.log ((1 + z) / (1 - z)) := by
      unfold busemann; rw [hd_dot, hd3]; congr 1; field_simp [h1mz.ne']; ring
    have hb4 : busemann (bipU 4) ![0, 0, z] = -Real.log ((1 + z) / (1 - z)) := by
      unfold busemann; rw [hd_dot, hd4, ← Real.log_inv]; congr 1; field_simp [h1pz.ne']; ring
    have hbe : ∀ i, i = (0 : Fin 5) ∨ i = 1 ∨ i = 2 →
        busemann (bipU i) ![0, 0, z] = Real.log ((1 - z ^ 2) / (1 + z ^ 2)) := by
      rintro i (rfl | rfl | rfl) <;> unfold busemann <;> rw [hd_dot]
      · rw [hd0]
      · rw [hd1]
      · rw [hd2]
    have hdel : bipDelta (fun i => busemann (bipU i) ![0, 0, z]) =
        Real.log ((1 - z ^ 2) / (1 + z ^ 2)) := by
      unfold bipDelta; dsimp only
      rw [hbe 0 (Or.inl rfl), hbe 1 (Or.inr (Or.inl rfl)), hbe 2 (Or.inr (Or.inr rfl)), hb3, hb4]
      ring
    refine ⟨by rw [hb3, hb4]; ring, by rw [hb3, hb4]; ring, hdel, fun hpos => ?_⟩
    rw [hdel]
    have hz2_pos : 0 < z ^ 2 := by nlinarith [sq_abs z]
    exact Real.log_neg (div_pos h1mz2 h1pz2) ((div_lt_one h1pz2).mpr (by linarith))
  · intro r hr0 hr1
    have hr_dot : dot3 ![r, 0, 0] ![r, 0, 0] < 1 := by
      simp [dot3, Fin.sum_univ_three]; nlinarith
    have hd0 : dot3 (![r, 0, 0] - bipU 0) (![r, 0, 0] - bipU 0) = (r - 1) ^ 2 := by
      simp [dot3, bipU, Fin.sum_univ_three]; ring
    have hd1 : dot3 (![r, 0, 0] - bipU 1) (![r, 0, 0] - bipU 1) = r ^ 2 + r + 1 := by
      simp [dot3, bipU, Fin.sum_univ_three]; nlinarith [hsq3]
    have hd2 : dot3 (![r, 0, 0] - bipU 2) (![r, 0, 0] - bipU 2) = r ^ 2 + r + 1 := by
      simp [dot3, bipU, Fin.sum_univ_three]; nlinarith [hsq3]
    have hd3 : dot3 (![r, 0, 0] - bipU 3) (![r, 0, 0] - bipU 3) = 1 + r ^ 2 := by
      simp [dot3, bipU, Fin.sum_univ_three]; ring
    have hd4 : dot3 (![r, 0, 0] - bipU 4) (![r, 0, 0] - bipU 4) = 1 + r ^ 2 := by
      simp [dot3, bipU, Fin.sum_univ_three]; ring
    have hprod : dot3 (![r, 0, 0] - bipU 0) (![r, 0, 0] - bipU 0) *
        dot3 (![r, 0, 0] - bipU 1) (![r, 0, 0] - bipU 1) *
        dot3 (![r, 0, 0] - bipU 2) (![r, 0, 0] - bipU 2) = (r ^ 3 - 1) ^ 2 := by
      rw [hd0, hd1, hd2]; ring
    have h1pr2 : 0 < 1 + r ^ 2 := by positivity
    have h1mr3 : 0 < 1 - r ^ 3 := by nlinarith [sq_nonneg r]
    have h6 : 6 * bipDelta (fun i => busemann (bipU i) ![r, 0, 0]) =
        2 * Real.log ((1 + r ^ 2) ^ 3 / (1 - r ^ 3) ^ 2) := by
      rw [hconf ![r, 0, 0] hr_dot, hprod, hd3, hd4]
      rw [show (r ^ 3 - 1) ^ 2 = (1 - r ^ 3) ^ 2 by ring,
          show (1 + r ^ 2) * (1 + r ^ 2) = (1 + r ^ 2) ^ 2 by ring,
          Real.log_div (pow_pos h1pr2 3).ne' (pow_pos h1mr3 2).ne',
          Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    have hgt : 1 < (1 + r ^ 2) ^ 3 / (1 - r ^ 3) ^ 2 := by
      rw [one_lt_div (pow_pos h1mr3 2)]
      nlinarith [pow_pos hr0 2, pow_pos hr0 3, pow_pos hr0 4]
    refine ⟨hprod, h6, ?_⟩
    have hlog_pos : 0 < Real.log ((1 + r ^ 2) ^ 3 / (1 - r ^ 3) ^ 2) := Real.log_pos hgt
    linarith [h6]

/-! ## Section 3: Unique Role-Exchange Shear `T(z) = 1 - z`, Passive vs. Relative & Golden Distortion -/

/-- Role-exchange shear matrix `!![-1, 1; 0, 1]` implementing `z ↦ 1 - z` on `ℂP¹`. -/
def shearT : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-1 : ℂ), 1; 0, 1]

/--
**Proved:** Uniqueness of the role-exchange shear, passive transport invariance, and relative
golden distortion:
1. Any invertible `g : Matrix (Fin 2) (Fin 2) ℂ` mapping `![0, 1] ↦ ![1, 1]`,
   `![1, 1] ↦ ![0, 1]`, and `![1, 0] ↦ ![1, 0]` projectively equals `c • shearT` for some
   `c ≠ 0`;
2. Passive transport invariance: for every invertible `g`, `H : Matrix (Fin 2) (Fin 2) ℂ`, and
   `u v : Fin 2 → ℂ`,
   `star (g.mulVec u) ⬝ᵥ (((g⁻¹)ᴴ * H * g⁻¹).mulVec (g.mulVec v)) = star u ⬝ᵥ (H.mulVec v)`;
3. Relative metric distortion: `shearTᴴ * shearT = !![1, -1; -1, 2]` has `det = 1`, `trace = 3`,
   is not a scalar multiple of `1`, and both `phi ^ 2` and `phiInv ^ 2` satisfy
   `λ ^ 2 - 3 * λ + 1 = 0`.

**Intuition:** Exchanging the role of anchor `1` and origin `0` while fixing `∞` forces the
unique shear `z ↦ 1 - z`; passive relabelling leaves every pairing unchanged, whereas the
relative metric acquires the exact golden stretch factor `φ²`.
-/
@[unconditional]
theorem role_exchange_shear_passive_vs_relative_and_golden_distortion :
    (∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det ≠ 0 →
      projEq (g.mulVec ![0, 1]) ![1, 1] →
      projEq (g.mulVec ![1, 1]) ![0, 1] →
      projEq (g.mulVec ![1, 0]) ![1, 0] →
      ∃ c : ℂ, c ≠ 0 ∧ g = c • shearT) ∧
    (∀ (g H : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ), g.det ≠ 0 →
      star (g.mulVec u) ⬝ᵥ (((g⁻¹)ᴴ * H * g⁻¹).mulVec (g.mulVec v)) =
        star u ⬝ᵥ (H.mulVec v)) ∧
    (shearTᴴ * shearT = !![(1 : ℂ), -1; -1, 2] ∧
      (shearTᴴ * shearT).det = 1 ∧
      (shearTᴴ * shearT).trace = 3 ∧
      (¬ ∃ c : ℂ, shearTᴴ * shearT = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (phi ^ 2) ^ 2 - 3 * (phi ^ 2) + 1 = 0 ∧
      (phiInv ^ 2) ^ 2 - 3 * (phiInv ^ 2) + 1 = 0) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hdet h01 h11 h10
    rcases h01 with ⟨c1, hc1, h01⟩
    rcases h11 with ⟨c2, _, h11⟩
    rcases h10 with ⟨c3, _, h10⟩
    have hg01 : g 0 1 = c1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h01 0
    have hg11 : g 1 1 = c1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h01 1
    have hg10 : g 1 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h10 1
    have hgsum : g 0 0 + g 0 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h11 0
    have hg00 : g 0 0 = -c1 := by linear_combination hgsum - hg01
    refine ⟨c1, hc1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [shearT, hg00, hg01, hg10, hg11]
  · intro g H u v hdet
    have hinv : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hdet)
    have hinvH : gᴴ * (g⁻¹)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hinv, Matrix.conjTranspose_one]
    have hleft : (star (g.mulVec u)) ᵥ* (g⁻¹)ᴴ = star u := by
      calc (star (g.mulVec u)) ᵥ* (g⁻¹)ᴴ
          = ((star u) ᵥ* gᴴ) ᵥ* (g⁻¹)ᴴ := by rw [Matrix.star_mulVec]
        _ = (star u) ᵥ* (gᴴ * (g⁻¹)ᴴ) := by rw [Matrix.vecMul_vecMul]
        _ = star u := by rw [hinvH, Matrix.vecMul_one]
    calc star (g.mulVec u) ⬝ᵥ (((g⁻¹)ᴴ * H * g⁻¹).mulVec (g.mulVec v))
        = star (g.mulVec u) ⬝ᵥ ((g⁻¹)ᴴ.mulVec ((H * g⁻¹).mulVec (g.mulVec v))) := by
            rw [Matrix.mul_assoc (g⁻¹)ᴴ H g⁻¹, ← Matrix.mulVec_mulVec]
      _ = ((star (g.mulVec u)) ᵥ* (g⁻¹)ᴴ) ⬝ᵥ ((H * g⁻¹).mulVec (g.mulVec v)) := by
            rw [Matrix.dotProduct_mulVec]
      _ = star u ⬝ᵥ (H.mulVec ((g⁻¹ * g).mulVec v)) := by
            rw [hleft, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = star u ⬝ᵥ (H.mulVec v) := by rw [hinv, Matrix.one_mulVec]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [shearT, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    norm_num
  · simp [shearT, Matrix.det_fin_two]
  · simp [shearT, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.trace, Matrix.diag]
    norm_num
  · rintro ⟨c, hc⟩
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hc
    simp [shearT, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h01
  · unfold phi; nlinarith [hsq5]
  · unfold phiInv; nlinarith [hsq5]

/-! ## Section 4: Sixfold Sheared Switch Table, Dense `4^ℤ 3^ℤ` Type `III₁` & Pentagon Seesaw -/

/-- Sheared observer axis on `S² ⊂ ℝ³` associated to `z ∈ ℂ` via `d = ‖1 - z‖²`. -/
noncomputable def shearedAxis (z : ℂ) : Fin 3 → ℝ :=
  let d : ℝ := ‖1 - z‖ ^ 2
  ![2 * Real.sqrt d / (1 + d), 0, (1 - d) / (1 + d)]

/-- Alternating `4^ℤ 3^ℤ` switch sequence: even sites `1/4`, odd sites `1/3`. -/
noncomputable def fourThreeSeq (k : ℕ) : ℝ :=
  if Even k then 1 / 4 else 1 / 3

/-- Unsheared degree-5 pentagon Boltzmann ratio `5 - 2√5`. -/
noncomputable def pentA : ℝ := 5 - 2 * Real.sqrt 5

/-- Unsheared degree-5 pentagon Boltzmann ratio `1 - 2√5 / 5`. -/
noncomputable def pentB : ℝ := 1 - 2 * Real.sqrt 5 / 5

/-- Sheared degree-5 pentagon Boltzmann ratio `(5 + √5) / 10`. -/
noncomputable def pentC : ℝ := (5 + Real.sqrt 5) / 10

/-- Sheared degree-5 pentagon Boltzmann ratio `(5 - √5) / 10`. -/
noncomputable def pentD : ℝ := (5 - Real.sqrt 5) / 10

/-- Lobachevsky parallelism axis with parameter `s : ℝ`. -/
noncomputable def lobachevskyAxis (s : ℝ) : Fin 3 → ℝ :=
  let c : ℝ := (Real.exp s - 1) / (Real.exp s + 1)
  ![Real.sqrt (1 - c ^ 2), 0, c]

/-- Standard `3 × 3` real determinant for the 3-observer Bargmann invariant. -/
def det3 (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

/-- First prime-triangle observer axis `![0, 0, 1]`. -/
def triU1 : Fin 3 → ℝ := ![0, 0, 1]

/-- Second prime-triangle observer axis `![2√2/3, 0, 1/3]`. -/
noncomputable def triU2 : Fin 3 → ℝ := ![2 * Real.sqrt 2 / 3, 0, 1 / 3]

/-- Third prime-triangle observer axis `![0, √3/2, 1/2]`. -/
noncomputable def triU3 : Fin 3 → ℝ := ![0, Real.sqrt 3 / 2, 1 / 2]

/-- Six antipodal-free icosahedral observer axes scaled to unit length. -/
noncomputable def icoAxis : Fin 6 → (Fin 3 → ℝ)
  | 0 => fun i => (![0, 1, phi] : Fin 3 → ℝ) i / Real.sqrt (1 + phi ^ 2)
  | 1 => fun i => (![0, 1, -phi] : Fin 3 → ℝ) i / Real.sqrt (1 + phi ^ 2)
  | 2 => fun i => (![1, phi, 0] : Fin 3 → ℝ) i / Real.sqrt (1 + phi ^ 2)
  | 3 => fun i => (![1, -phi, 0] : Fin 3 → ℝ) i / Real.sqrt (1 + phi ^ 2)
  | 4 => fun i => (![phi, 0, 1] : Fin 3 → ℝ) i / Real.sqrt (1 + phi ^ 2)
  | 5 => fun i => (![phi, 0, -1] : Fin 3 → ℝ) i / Real.sqrt (1 + phi ^ 2)

private lemma shearedAxis_unit (z : ℂ) : IsUnitAxis (shearedAxis z) := by
  set d : ℝ := ‖1 - z‖ ^ 2
  have hd_nn : 0 ≤ d := sq_nonneg _
  have hden : 1 + d ≠ 0 := by linarith
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_nn
  simp only [IsUnitAxis, dot3, shearedAxis, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hden]
  nlinarith [hsq]

private lemma rp2Ratio_shearedAxis_eq_min {z : ℂ} (hz : z ≠ 1) :
    rp2Ratio ![0, 0, 1] (shearedAxis z) = min (‖1 - z‖ ^ 2) (‖1 - z‖ ^ 2)⁻¹ := by
  set d : ℝ := ‖1 - z‖ ^ 2
  have hd_pos : 0 < d := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm))
  have hden : 0 < 1 + d := by linarith
  have hdot : dot3 ![0, 0, 1] (shearedAxis z) = (1 - d) / (1 + d) := by
    simp [dot3, shearedAxis, Fin.sum_univ_three, d]
  rw [rp2Ratio, hdot]
  by_cases h1 : d ≤ 1
  · have hnn : 0 ≤ (1 - d) / (1 + d) := div_nonneg (by linarith) hden.le
    rw [abs_of_nonneg hnn, min_eq_left (by
      calc d ≤ 1 := h1
        _ ≤ d⁻¹ := by rw [one_le_inv₀ hd_pos]; exact h1)]
    field_simp [hden.ne']; ring
  · have hd1 : 1 < d := lt_of_not_ge h1
    have hneg : (1 - d) / (1 + d) < 0 := div_neg_of_neg_of_pos (by linarith) hden
    rw [abs_of_neg hneg, min_eq_right (by
      calc d⁻¹ ≤ 1 := by rw [inv_le_one₀ hd_pos]; exact hd1.le
        _ ≤ d := hd1.le)]
    have hnum : 1 - -((1 - d) / (1 + d)) = 2 / (1 + d) := by field_simp [hden.ne']; ring
    have hden' : 1 + -((1 - d) / (1 + d)) = 2 * d / (1 + d) := by field_simp [hden.ne']; ring
    rw [hnum, hden', div_div_div_cancel_right₀ hden.ne', inv_eq_one_div]
    field_simp [hd_pos.ne']

private lemma norm_sq_hex_sub (z : ℂ) :
    ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; ring

private lemma exp_int_mul_log_aux {u : ℝ} (hu : 0 < u) (a : ℤ) :
    Real.exp ((a : ℝ) * Real.log u) = u ^ a := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hu, mul_comm]

private def twoGenSubgroup (x y : ℝ) : AddSubgroup ℝ where
  carrier := { z : ℝ | ∃ a b : ℤ, z = (a : ℝ) * x + (b : ℝ) * y }
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
  neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by push_cast; ring⟩

private lemma four_three_subgroup_dense_in_pos :
    ∀ x : ℝ, 0 < x → x ∈ closure { y : ℝ | ∃ a b : ℤ, y = (4 : ℝ) ^ a * (3 : ℝ) ^ b } := by
  have hlog_irr : Irrational (Real.log 4 / Real.log 3) := by
    rintro ⟨q, hq⟩
    apply log_two_div_log_three_irrational
    refine ⟨q / 2, ?_⟩
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4] at hq
    rw [show (2 : ℝ) * Real.log 2 / Real.log 3 = 2 * (Real.log 2 / Real.log 3) by ring] at hq
    push_cast at hq ⊢; linarith
  let G : AddSubgroup ℝ := twoGenSubgroup (Real.log 4) (Real.log 3)
  have hdense : Dense (G : Set ℝ) := by
    rcases AddSubgroup.dense_or_isCyclic G with hd | hcyc
    · exact hd
    · exfalso
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      obtain ⟨m, hm⟩ := hg ⟨Real.log 4, ⟨1, 0, by simp⟩⟩
      obtain ⟨n, hn⟩ := hg ⟨Real.log 3, ⟨0, 1, by simp⟩⟩
      have hm_eq : (m : ℝ) * (g : ℝ) = Real.log 4 := by
        simpa [zsmul_eq_mul] using congrArg Subtype.val hm
      have hn_eq : (n : ℝ) * (g : ℝ) = Real.log 3 := by
        simpa [zsmul_eq_mul] using congrArg Subtype.val hn
      have hlog3 : Real.log 3 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
      have hgne : (g : ℝ) ≠ 0 := fun h0 => hlog3 (by rw [h0, mul_zero] at hn_eq; exact hn_eq.symm)
      have hnne : (n : ℝ) ≠ 0 := fun h0 => hlog3 (by rw [h0, zero_mul] at hn_eq; exact hn_eq.symm)
      have hrat : Real.log 4 / Real.log 3 = ((m : ℚ) / (n : ℚ) : ℝ) := by
        rw [← hm_eq, ← hn_eq]; push_cast; field_simp [hgne, hnne]
      exact hlog_irr ⟨(m : ℚ) / (n : ℚ), by simpa [Rat.cast_div, Rat.cast_intCast] using hrat.symm⟩
  intro x hx
  have hsub : Real.exp '' (G : Set ℝ) ⊆ { y : ℝ | ∃ a b : ℤ, y = (4 : ℝ) ^ a * (3 : ℝ) ^ b } := by
    rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
    exact ⟨a, b, by
      rw [Real.exp_add, exp_int_mul_log_aux (by norm_num), exp_int_mul_log_aux (by norm_num)]⟩
  have hcl : Real.exp (Real.log x) ∈ closure (Real.exp '' (G : Set ℝ)) :=
    image_closure_subset_closure_image Real.continuous_exp ⟨Real.log x, hdense (Real.log x), rfl⟩
  rw [Real.exp_log hx] at hcl
  exact closure_mono hsub hcl

private lemma finsupp_sum_apply_ft {ι : Type*} (s : Finset ι) (f : ι → FockConfig) (k : ℕ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma mkEvenConfig_apply_ft (c : Fin 4) (m k : ℕ) :
    mkEvenConfig c m k = if Even k ∧ k / 2 < m then c else 0 := by
  unfold mkEvenConfig; rw [finsupp_sum_apply_ft]; split_ifs with h
  · rcases h with ⟨⟨r, hr⟩, hlt⟩
    rw [Finset.sum_eq_single r]
    · simp [show k = 2 * r by omega, Finsupp.single_eq_same]
    · intro i _ hi; exact Finsupp.single_eq_of_ne (by omega)
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  · exact Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_range] at hi
      exact Finsupp.single_eq_of_ne fun heq => h ⟨⟨i, by omega⟩, by omega⟩

private lemma mkOddConfig_apply_ft (c : Fin 4) (n k : ℕ) :
    mkOddConfig c n k = if Odd k ∧ k / 2 < n then c else 0 := by
  unfold mkOddConfig; rw [finsupp_sum_apply_ft]; split_ifs with h
  · rcases h with ⟨⟨r, hr⟩, hlt⟩
    rw [Finset.sum_eq_single r]
    · simp [hr, Finsupp.single_eq_same]
    · intro i _ hi; exact Finsupp.single_eq_of_ne (by omega)
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  · exact Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_range] at hi
      exact Finsupp.single_eq_of_ne fun heq => h ⟨⟨i, by omega⟩, by omega⟩

private lemma globalModRatio_fourThree_mkPair (ca cb : Fin 4) (m n : ℕ) :
    globalModRatio fourThreeSeq (mkEvenConfig ca m + mkOddConfig cb n) =
      (siteRatio (1 / 4) ca) ^ m * (siteRatio (1 / 3) cb) ^ n := by
  let α : FockConfig := mkEvenConfig ca m + mkOddConfig cb n
  let Se : Finset ℕ := (Finset.range m).image (fun i => 2 * i)
  let So : Finset ℕ := (Finset.range n).image (fun j => 2 * j + 1)
  have hdisj : Disjoint Se So := by
    rw [Finset.disjoint_left]; intro k hke hko
    simp only [Se, So, Finset.mem_image, Finset.mem_range] at hke hko
    rcases hke with ⟨i, _, rfl⟩; rcases hko with ⟨j, _, heq⟩; omega
  have hsub : α.support ⊆ Se ∪ So := by
    intro k hk; rw [Finsupp.mem_support_iff] at hk
    have hadd : α k = mkEvenConfig ca m k + mkOddConfig cb n k := rfl
    rw [hadd, mkEvenConfig_apply_ft, mkOddConfig_apply_ft] at hk
    by_cases he : Even k
    · have ho : ¬ Odd k := Nat.not_odd_iff_even.mpr he
      simp only [he, ho, true_and, false_and, ↓reduceIte, add_zero] at hk
      have hlt : k / 2 < m := by by_contra hn; simp [hn] at hk
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr hlt, by
        rcases he with ⟨r, hr⟩; omega⟩)
    · have ho : Odd k := Nat.not_even_iff_odd.mp he
      simp only [he, ho, true_and, false_and, ↓reduceIte, zero_add] at hk
      have hlt : k / 2 < n := by by_contra hn; simp [hn] at hk
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr hlt, by
        rcases ho with ⟨r, hr⟩; omega⟩)
  have hsup : globalModRatio fourThreeSeq α = ∏ k ∈ Se ∪ So, siteRatio (fourThreeSeq k) (α k) := by
    unfold globalModRatio
    exact Finset.prod_subset hsub fun k _ hk => by
      rw [Finsupp.notMem_support_iff.mp hk]; rfl
  rw [hsup, Finset.prod_union hdisj]
  congr 1
  · rw [Finset.prod_image (fun i _ j _ h => by omega)]
    calc ∏ i ∈ Finset.range m, siteRatio (fourThreeSeq (2 * i)) (α (2 * i))
        = ∏ _i ∈ Finset.range m, siteRatio (1 / 4) ca :=
          Finset.prod_congr rfl fun i hi => by
            have hlt : i < m := Finset.mem_range.mp hi
            have he : Even (2 * i) := ⟨i, by omega⟩
            have ho : ¬ Odd (2 * i) := Nat.not_odd_iff_even.mpr he
            have hv : α (2 * i) = ca := by
              change mkEvenConfig ca m (2 * i) + mkOddConfig cb n (2 * i) = ca
              rw [mkEvenConfig_apply_ft, mkOddConfig_apply_ft]; simp [he, ho, hlt]
            simp [fourThreeSeq, he, hv]
      _ = (siteRatio (1 / 4) ca) ^ m := by simp
  · rw [Finset.prod_image (fun i _ j _ h => by omega)]
    calc ∏ j ∈ Finset.range n, siteRatio (fourThreeSeq (2 * j + 1)) (α (2 * j + 1))
        = ∏ _j ∈ Finset.range n, siteRatio (1 / 3) cb :=
          Finset.prod_congr rfl fun j hj => by
            have hlt : j < n := Finset.mem_range.mp hj
            have ho : Odd (2 * j + 1) := ⟨j, by omega⟩
            have he : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.mpr ho
            have hv : α (2 * j + 1) = cb := by
              change mkEvenConfig ca m (2 * j + 1) + mkOddConfig cb n (2 * j + 1) = cb
              rw [mkEvenConfig_apply_ft, mkOddConfig_apply_ft]
              simp [he, ho, show (2 * j + 1) / 2 = j by omega, hlt]
            simp [fourThreeSeq, he, hv]
      _ = (siteRatio (1 / 3) cb) ^ n := by simp

private lemma trace_nematicQ_mul (u v : Fin 3 → ℝ) (hu : IsUnitAxis u) (hv : IsUnitAxis v) :
    Matrix.trace (nematicQ u * nematicQ v) = (dot3 u v) ^ 2 - 1 / 3 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, nematicQ, Matrix.of_apply,
    Fin.sum_univ_three, ↓reduceIte, Fin.isValue,
    (by decide : ¬((0 : Fin 3) = 1)), (by decide : ¬((0 : Fin 3) = 2)),
    (by decide : ¬((1 : Fin 3) = 0)), (by decide : ¬((1 : Fin 3) = 2)),
    (by decide : ¬((2 : Fin 3) = 0)), (by decide : ¬((2 : Fin 3) = 1))]
  simp only [IsUnitAxis, dot3, Fin.sum_univ_three] at hu hv
  simp only [dot3, Fin.sum_univ_three]
  nlinarith [hu, hv]

private lemma icoAxis_unit (k : Fin 6) : IsUnitAxis (icoAxis k) := by
  have hs_sq : Real.sqrt (1 + phi ^ 2) ^ 2 = 1 + phi ^ 2 := Real.sq_sqrt (by positivity)
  have hs_ne : Real.sqrt (1 + phi ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  fin_cases k <;>
    simp [IsUnitAxis, dot3, icoAxis, Fin.sum_univ_three] <;>
    field_simp [hs_ne] <;> nlinarith [hs_sq]

private lemma icoAxis_abs_dot (i j : Fin 6) (hij : i ≠ j) :
    |dot3 (icoAxis i) (icoAxis j)| = phi / (1 + phi ^ 2) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_pos : 0 < phi := by unfold phi; linarith [Real.sqrt_nonneg 5]
  have hs_pos : 0 < Real.sqrt (1 + phi ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : Real.sqrt (1 + phi ^ 2) ^ 2 = 1 + phi ^ 2 := Real.sq_sqrt (by positivity)
  have hdenom : 0 < 1 + phi ^ 2 := by positivity
  have hval : dot3 (icoAxis i) (icoAxis j) = phi / (1 + phi ^ 2) ∨
      dot3 (icoAxis i) (icoAxis j) = -(phi / (1 + phi ^ 2)) := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (left; simp only [dot3, icoAxis, Fin.sum_univ_three, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.cons_val]; field_simp [hs_pos.ne']; nlinarith [hs_sq, phi_sq])
      | (right; simp only [dot3, icoAxis, Fin.sum_univ_three, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.cons_val]; field_simp [hs_pos.ne']; nlinarith [hs_sq, phi_sq])
  rcases hval with h | h <;> rw [h]
  · exact abs_of_pos (div_pos hphi_pos hdenom)
  · rw [abs_neg]; exact abs_of_pos (div_pos hphi_pos hdenom)

private lemma icoAxis_ratio (i j : Fin 6) (hij : i ≠ j) :
    rp2Ratio (icoAxis i) (icoAxis j) = phiInv ^ 2 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hphi_pos : 0 < phi := by unfold phi; linarith
  rw [rp2Ratio, icoAxis_abs_dot i j hij]
  have h1p : 1 + phi ^ 2 = Real.sqrt 5 * phi := by unfold phi; nlinarith [hsq5]
  rw [h1p, show phi / (Real.sqrt 5 * phi) = 1 / Real.sqrt 5 by
    field_simp [hphi_pos.ne', hsq5_pos.ne']]
  unfold phiInv
  field_simp [hsq5_pos.ne', show Real.sqrt 5 + 1 ≠ 0 by linarith,
    show 1 + 1 / Real.sqrt 5 ≠ 0 by positivity]
  nlinarith [hsq5]

private lemma icoAxis_nematicQ_sum_zero : ∑ k : Fin 6, nematicQ (icoAxis k) = 0 := by
  have hs_sq : Real.sqrt (1 + phi ^ 2) ^ 2 = 1 + phi ^ 2 := Real.sq_sqrt (by positivity)
  have hs_ne : Real.sqrt (1 + phi ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  ext i j
  simp only [Matrix.sum_apply, Fin.sum_univ_six, nematicQ, Matrix.of_apply, icoAxis,
    Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.isValue] <;>
    field_simp [hs_ne] <;> nlinarith [hs_sq]

private lemma icoAxis_first_five_indep (c : Fin 5 → ℝ)
    (hc : (∑ k : Fin 5, c k • nematicQ (icoAxis k.castSucc)) = 0) :
    ∀ k : Fin 5, c k = 0 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hphi_pos : 0 < phi := by unfold phi; linarith
  have hdot_sq : ∀ i j : Fin 5, (dot3 (icoAxis i.castSucc) (icoAxis j.castSucc)) ^ 2 =
      if i = j then 1 else 1 / 5 := by
    intro i j
    by_cases h : i = j
    · subst h; simp [show dot3 (icoAxis i.castSucc) (icoAxis i.castSucc) = 1 from icoAxis_unit _]
    · have hne : i.castSucc ≠ j.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
      rw [ite_eq_right h, ← sq_abs, icoAxis_abs_dot _ _ hne]
      have h1p : 1 + phi ^ 2 = Real.sqrt 5 * phi := by unfold phi; nlinarith [hsq5]
      rw [h1p, show phi / (Real.sqrt 5 * phi) = 1 / Real.sqrt 5 by
        field_simp [hphi_pos.ne', hsq5_pos.ne']]
      field_simp [hsq5_pos.ne']; linarith [hsq5]
  have hrow : ∀ j : Fin 5, (4 / 5 : ℝ) * c j - (2 / 15 : ℝ) * ∑ k : Fin 5, c k = 0 := by
    intro j
    have htr : Matrix.trace ((∑ k : Fin 5, c k • nematicQ (icoAxis k.castSucc)) *
        nematicQ (icoAxis j.castSucc)) = 0 := by rw [hc]; simp
    rw [Finset.sum_mul, Matrix.trace_sum] at htr
    have hrew : ∑ k : Fin 5,
        c k * ((dot3 (icoAxis k.castSucc) (icoAxis j.castSucc)) ^ 2 - 1 / 3) = 0 := by
      convert htr using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        trace_nematicQ_mul _ _ (icoAxis_unit _) (icoAxis_unit _)]
    have hsimp : ∀ k : Fin 5,
        c k * ((dot3 (icoAxis k.castSucc) (icoAxis j.castSucc)) ^ 2 - 1 / 3) =
          (if k = j then (4 / 5 : ℝ) * c k else 0) - (2 / 15 : ℝ) * c k := fun k => by
      rw [hdot_sq k j]; split_ifs <;> ring
    simp_rw [hsimp] at hrew
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, ← Finset.mul_sum] at hrew
    simpa using hrew
  have hsum_zero : ∑ k : Fin 5, c k = 0 := by
    have hs := Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => hrow j)
    rw [Finset.sum_const_zero, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin] at hs
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hs
    linarith
  intro k
  have hk := hrow k; rw [hsum_zero] at hk; linarith

private lemma trace_poleProj_triple_im (u v w : Fin 3 → ℝ) :
    (Matrix.trace (poleProj u * poleProj v * poleProj w)).im = det3 u v w / 4 := by
  simp [poleProj, pauliRefl, det3, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

private lemma pentagon_seesaw_aux :
    pentA / pentB = 5 ∧ pentA * pentB = phiInv ^ 6 ∧
    pentC / pentD = phi ^ 2 ∧ pentC * pentD = 1 / 5 ∧
    (let c1 := (Real.sqrt 5 - 1) / 4; let c2 := -(Real.sqrt 5 + 1) / 4
     let d1 := (5 - Real.sqrt 5) / 2; let d2 := (5 + Real.sqrt 5) / 2
     rp2Ratio ![0, 0, 1] ![Real.sqrt (1 - c1 ^ 2), 0, c1] = pentA ∧
     rp2Ratio ![0, 0, 1] ![Real.sqrt (1 - c2 ^ 2), 0, c2] = pentB ∧
     min d1 d1⁻¹ = pentC ∧ min d2 d2⁻¹ = pentD) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_lo : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq5_hi : Real.sqrt 5 < (3 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2s5_lt5 : 2 * Real.sqrt 5 < 5 := by nlinarith [hsq5, hsq5_pos]
  have hphiInv6 : phiInv ^ 6 = 9 - 4 * Real.sqrt 5 := by
    have h2 : phiInv ^ 2 = (3 - Real.sqrt 5) / 2 := by unfold phiInv; nlinarith [hsq5]
    have h3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
      calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
        _ = 5 * Real.sqrt 5 := by rw [hsq5]
    calc phiInv ^ 6 = (phiInv ^ 2) ^ 3 := by ring
      _ = ((3 - Real.sqrt 5) / 2) ^ 3 := by rw [h2]
      _ = 9 - 4 * Real.sqrt 5 := by ring_nf; rw [h3, hsq5]; ring
  refine ⟨by unfold pentA pentB; field_simp [show 5 - 2 * Real.sqrt 5 ≠ 0 by linarith],
    by rw [hphiInv6]; unfold pentA pentB; nlinarith [hsq5],
    by unfold pentC pentD phi; field_simp [show 5 - Real.sqrt 5 ≠ 0 by linarith]; nlinarith [hsq5],
    by unfold pentC pentD; nlinarith [hsq5], ?_⟩
  dsimp only
  have hc1_nn : 0 ≤ (Real.sqrt 5 - 1) / 4 := by linarith
  have hc2_neg : -(Real.sqrt 5 + 1) / 4 < 0 := by linarith
  have hd1_gt1 : 1 < (5 - Real.sqrt 5) / 2 := by linarith
  have hd2_gt1 : 1 < (5 + Real.sqrt 5) / 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rp2Ratio, dot3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, one_mul, zero_add]
    rw [abs_of_nonneg hc1_nn]; unfold pentA
    rw [show (1 - (Real.sqrt 5 - 1) / 4) / (1 + (Real.sqrt 5 - 1) / 4) =
        (5 - Real.sqrt 5) / (3 + Real.sqrt 5) by
          rw [div_eq_div_iff (show 1 + (Real.sqrt 5 - 1) / 4 ≠ 0 by linarith)
            (show 3 + Real.sqrt 5 ≠ 0 by linarith)]; ring]
    rw [div_eq_iff (show 3 + Real.sqrt 5 ≠ 0 by linarith)]
    nlinarith [hsq5]
  · simp only [rp2Ratio, dot3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, one_mul, zero_add]
    rw [abs_of_neg hc2_neg]; unfold pentB
    field_simp [show 5 + Real.sqrt 5 ≠ 0 by linarith]; nlinarith [hsq5]
  · rw [min_eq_right (by
      calc ((5 - Real.sqrt 5) / 2)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by linarith)]; exact hd1_gt1.le
        _ ≤ (5 - Real.sqrt 5) / 2 := hd1_gt1.le)]
    unfold pentC; field_simp [show 5 - Real.sqrt 5 ≠ 0 by linarith]; nlinarith [hsq5]
  · rw [min_eq_right (by
      calc ((5 + Real.sqrt 5) / 2)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by linarith)]; exact hd2_gt1.le
        _ ≤ (5 + Real.sqrt 5) / 2 := hd2_gt1.le)]
    unfold pentD; field_simp [show 5 + Real.sqrt 5 ≠ 0 by linarith]; nlinarith [hsq5]

private lemma lobachevsky_aux :
    (∀ p : ℝ, 1 < p →
      IsUnitAxis (lobachevskyAxis (Real.log p)) ∧
      dot3 ![0, 0, 1] (lobachevskyAxis (Real.log p)) = (p - 1) / (p + 1) ∧
      rp2Ratio ![0, 0, 1] (lobachevskyAxis (Real.log p)) = 1 / p) ∧
    rp2Ratio ![0, 0, 1] (lobachevskyAxis (2 * Real.log phi)) = phiInv ^ 2 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_lo : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hphi_gt1 : 1 < phi := by unfold phi; linarith
  have hphiInv_eq : phiInv = phi⁻¹ := by
    unfold phiInv phi; field_simp [show Real.sqrt 5 + 1 ≠ 0 by linarith]; nlinarith [hsq5]
  have hlob : ∀ p : ℝ, 1 < p →
      IsUnitAxis (lobachevskyAxis (Real.log p)) ∧
      dot3 ![0, 0, 1] (lobachevskyAxis (Real.log p)) = (p - 1) / (p + 1) ∧
      rp2Ratio ![0, 0, 1] (lobachevskyAxis (Real.log p)) = 1 / p := by
    intro p hp
    have hp_pos : 0 < p := by linarith
    have hexp : Real.exp (Real.log p) = p := Real.exp_log hp_pos
    have hnn : 0 ≤ 1 - ((p - 1) / (p + 1)) ^ 2 := by
      have : 1 - ((p - 1) / (p + 1)) ^ 2 = 4 * p / (p + 1) ^ 2 := by
        field_simp [show p + 1 ≠ 0 by linarith]; ring
      rw [this]; positivity
    have hu : IsUnitAxis (lobachevskyAxis (Real.log p)) := by
      simp only [IsUnitAxis, dot3, lobachevskyAxis, hexp, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [Real.sq_sqrt hnn]
    have hd : dot3 ![0, 0, 1] (lobachevskyAxis (Real.log p)) = (p - 1) / (p + 1) := by
      simp [dot3, lobachevskyAxis, hexp, Fin.sum_univ_three]
    have hr : rp2Ratio ![0, 0, 1] (lobachevskyAxis (Real.log p)) = 1 / p := by
      rw [rp2Ratio, hd, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
      field_simp [show p + 1 ≠ 0 by linarith, hp_pos.ne']; ring
    exact ⟨hu, hd, hr⟩
  refine ⟨hlob, ?_⟩
  rw [show 2 * Real.log phi = Real.log (phi ^ 2) by rw [Real.log_pow]; norm_num,
      (hlob (phi ^ 2) (by rw [phi_sq]; linarith [hphi_gt1])).2.2, hphiInv_eq, inv_pow, one_div]

private lemma bargmann_prime_tri_aux :
    (∀ u v : Fin 3 → ℝ, (Matrix.trace (poleProj u * poleProj v)).im = 0) ∧
    (∀ u v w : Fin 3 → ℝ,
      (Matrix.trace (poleProj u * poleProj v * poleProj w)).im = det3 u v w / 4) ∧
    IsUnitAxis triU1 ∧ IsUnitAxis triU2 ∧ IsUnitAxis triU3 ∧
    rp2Ratio triU1 triU2 = 1 / 2 ∧ rp2Ratio triU1 triU3 = 1 / 3 ∧
    rp2Ratio triU2 triU3 = 5 / 7 ∧
    (Matrix.trace (poleProj triU1 * poleProj triU2 * poleProj triU3)).im =
      Real.sqrt 6 / 12 ∧
    (Matrix.trace (poleProj triU1 * poleProj triU2 * poleProj triU3)).im ≠ 0 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have him : (Matrix.trace (poleProj triU1 * poleProj triU2 * poleProj triU3)).im =
      Real.sqrt 6 / 12 := by
    rw [trace_poleProj_triple_im]
    simp only [det3, triU1, triU2, triU3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [hmul]
  refine ⟨fun u v => by rw [trace_poleProj_mul]; norm_cast,
    trace_poleProj_triple_im,
    by simp [IsUnitAxis, dot3, triU1, Fin.sum_univ_three],
    by simp only [IsUnitAxis, dot3, triU2, Fin.sum_univ_three, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val]
       rw [show (2 * Real.sqrt 2 / 3) * (2 * Real.sqrt 2 / 3) = 4 * Real.sqrt 2 ^ 2 / 9 by ring,
         hsq2]; norm_num,
    by simp only [IsUnitAxis, dot3, triU3, Fin.sum_univ_three, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val]
       rw [show (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = Real.sqrt 3 ^ 2 / 4 by ring,
         hsq3]; norm_num,
    by simp [rp2Ratio, dot3, triU1, triU2, Fin.sum_univ_three]; norm_num,
    by simp [rp2Ratio, dot3, triU1, triU3, Fin.sum_univ_three]; norm_num,
    by simp [rp2Ratio, dot3, triU2, triU3, Fin.sum_univ_three]; norm_num,
    him, by rw [him]; positivity⟩

private lemma hex_table_aux :
    rp2Ratio ![0, 0, 1] (shearedAxis 1) = 0 ∧
    (∀ k : Fin 6,
      ‖1 - hexUnit k‖ ^ 2 = (![0, 1, 3, 4, 3, 1] : Fin 6 → ℝ) k ∧
      rp2Ratio ![0, 0, 1] (shearedAxis (hexUnit k)) =
        (![0, 1, 1 / 3, 1 / 4, 1 / 3, 1] : Fin 6 → ℝ) k) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hshear1 : rp2Ratio ![0, 0, 1] (shearedAxis 1) = 0 := by
    simp [rp2Ratio, dot3, shearedAxis, Fin.sum_univ_three]
  have hhex_d : ∀ k : Fin 6, ‖1 - hexUnit k‖ ^ 2 = (![0, 1, 3, 4, 3, 1] : Fin 6 → ℝ) k := by
    intro k; fin_cases k
    · simp [hexUnit]
    · rw [norm_sq_hex_sub]; simp [hexUnit, omegaC_sq']; nlinarith [hsq3]
    · rw [norm_sq_hex_sub]; simp [hexUnit, omegaC]; nlinarith [hsq3]
    · rw [norm_sq_hex_sub]; simp [hexUnit]; norm_num
    · rw [norm_sq_hex_sub]; simp [hexUnit, omegaC_sq']; nlinarith [hsq3]
    · rw [norm_sq_hex_sub]; simp [hexUnit, omegaC]; nlinarith [hsq3]
  refine ⟨hshear1, fun k => ⟨hhex_d k, ?_⟩⟩
  have hstep : ∀ j : Fin 6, (![0, 1, 3, 4, 3, 1] : Fin 6 → ℝ) j ≠ 0 →
      rp2Ratio ![0, 0, 1] (shearedAxis (hexUnit j)) =
        min ((![0, 1, 3, 4, 3, 1] : Fin 6 → ℝ) j) ((![0, 1, 3, 4, 3, 1] : Fin 6 → ℝ) j)⁻¹ := by
    intro j hj
    have hne1 : hexUnit j ≠ 1 := by
      intro h; have := hhex_d j; rw [h] at this; simp at this; exact hj this.symm
    rw [rp2Ratio_shearedAxis_eq_min hne1, hhex_d j]
  match k with
  | 0 => simpa [hexUnit] using hshear1
  | 1 => rw [hstep 1 (by norm_num)]; norm_num
  | 2 => rw [hstep 2 (by norm_num)]; norm_num
  | 3 => rw [hstep 3 (by norm_num)]; norm_num
  | 4 => rw [hstep 4 (by norm_num)]; norm_num
  | 5 => rw [hstep 5 (by norm_num)]; norm_num

private lemma four_three_type_iii1_aux :
    (∀ k : ℕ, 0 < fourThreeSeq k ∧ fourThreeSeq k < 1) ∧
    Tendsto (vacuumOverlapProd fourThreeSeq) atTop (nhds 0) ∧
    (∀ a b : ℤ, ∃ α : FockConfig,
      globalModRatio fourThreeSeq α = (4 : ℝ) ^ a * (3 : ℝ) ^ b) ∧
    (∀ x : ℝ, 0 < x →
      x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio fourThreeSeq α = r }) := by
  have h43_bounds : ∀ k : ℕ, 0 < fourThreeSeq k ∧ fourThreeSeq k < 1 := fun k => by
    unfold fourThreeSeq; split_ifs <;> norm_num
  have h43_div : Tendsto (vacuumOverlapProd fourThreeSeq) atTop (nhds 0) := by
    refine (araki_woods_type_i_vs_non_type_i_dichotomy.2.1 fourThreeSeq
      (fun k => le_of_lt (h43_bounds k).1)).2 ?_
    rw [Filter.tendsto_atTop_atTop]; intro B
    obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * B) 0)
    refine ⟨N, fun n hn => ?_⟩
    have hge : (n : ℝ) * (1 / 4 : ℝ) ≤ ∑ k ∈ Finset.range n, fourThreeSeq k := by
      calc (n : ℝ) * (1 / 4 : ℝ) = ∑ _k ∈ Finset.range n, (1 / 4 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range n, fourThreeSeq k :=
          Finset.sum_le_sum fun k _ => by unfold fourThreeSeq; split_ifs <;> norm_num
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hB : 4 * B ≤ (N : ℝ) := le_trans (le_max_left _ _) (le_of_lt hN)
    linarith
  have h43_realise : ∀ a b : ℤ, ∃ α : FockConfig,
      globalModRatio fourThreeSeq α = (4 : ℝ) ^ a * (3 : ℝ) ^ b := by
    intro a b
    let ca : Fin 4 := if 0 ≤ a then 2 else 3
    let cb : Fin 4 := if 0 ≤ b then 2 else 3
    refine ⟨mkEvenConfig ca a.natAbs + mkOddConfig cb b.natAbs, ?_⟩
    rw [globalModRatio_fourThree_mkPair]
    congr 1
    · by_cases ha : 0 ≤ a
      · simp only [ca, ha, ↓reduceIte, siteRatio]
        rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, ← zpow_natCast, Int.natAbs_of_nonneg ha]
      · simp only [ca, ha, ↓reduceIte, siteRatio]
        rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 1; omega
    · by_cases hb : 0 ≤ b
      · simp only [cb, hb, ↓reduceIte, siteRatio]
        rw [show (1 / 3 : ℝ)⁻¹ = 3 by norm_num, ← zpow_natCast, Int.natAbs_of_nonneg hb]
      · simp only [cb, hb, ↓reduceIte, siteRatio]
        rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 1; omega
  have h43_dense : ∀ x : ℝ, 0 < x →
      x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio fourThreeSeq α = r } := by
    intro x hx
    exact closure_mono (by rintro y ⟨a, b, rfl⟩; exact h43_realise a b)
      (four_three_subgroup_dense_in_pos x hx)
  exact ⟨h43_bounds, h43_div, h43_realise, h43_dense⟩

/--
**Proved:** Combined certificate for the sixfold sheared switch table, dense `4^ℤ 3^ℤ` Type
`III₁` factor, degree-5 pentagon seesaw, Lobachevsky parallelism, 3-observer Bargmann phase, and
5-of-6 icosahedral nematic basis:
1. `shearedAxis z` is a unit axis with `rp2Ratio ![0,0,1] (shearedAxis z) = min d d⁻¹` (`z ≠ 1`)
   and `= 0` at `z = 1`;
2. Exact 6-row table on `hexUnit`: squared chords `{0, 1, 3, 4, 3, 1}` and `rp2Ratio` values
   `{0, 1, 1/3, 1/4, 1/3, 1}`;
3. `fourThreeSeq` satisfies `0 < fourThreeSeq k < 1`, `vacuumOverlapProd fourThreeSeq → 0`,
   realises every `4^a * 3^b` (`a, b : ℤ`) as `globalModRatio fourThreeSeq α`, and has dense
   modular ratio set in `(0, ∞)`;
4. Degree-5 pentagon seesaw: `pentA / pentB = 5`, `pentA * pentB = phiInv ^ 6`,
   `pentC / pentD = phi ^ 2`, `pentC * pentD = 1 / 5`, matching both unsheared `rp2Ratio` at
   `cos(2π/5), cos(4π/5)` and sheared `min d d⁻¹` at `d₁ = (5 - √5)/2, d₂ = (5 + √5)/2`;
5. Lobachevsky parallelism: `∀ p > 1`, `rp2Ratio ![0,0,1] (lobachevskyAxis (log p)) = 1 / p`,
   and at `s = 2 log φ`, `rp2Ratio = phiInv ^ 2`;
6. 2-observer realness `(tr(P_u P_v)).im = 0` versus 3-observer Bargmann imaginary part
   `det3 u v w / 4`, with explicit prime triangle ratios `(1/2, 1/3, 5/7)` and imaginary part
   `√6 / 12 ≠ 0`;
7. Six icosahedral unit axes with all 15 distinct pairs giving `rp2Ratio = phiInv ^ 2`, zero
   sum `∑ k, nematicQ (icoAxis k) = 0`, and linear independence of the first five nematic tensors.

**Intuition:** Shows how the sheared Eisenstein hexagon drives a dense `4^ℤ 3^ℤ` Type `III₁`
spectrum, how the pentagon exhibits a dual `(5, φ²)` seesaw, how Lobachevsky parallelism matches
modular ratios directly, how three-observer loops carry geometric phase, and how five of six
icosahedral axes form a complete traceless symmetric `Q`-tensor basis.
-/
@[unconditional]
theorem sixfold_sheared_type_iii1_and_pentagon_seesaw :
    (∀ z : ℂ, IsUnitAxis (shearedAxis z)) ∧
    (∀ z : ℂ, z ≠ 1 → rp2Ratio ![0, 0, 1] (shearedAxis z) = min (‖1 - z‖ ^ 2) (‖1 - z‖ ^ 2)⁻¹) ∧
    rp2Ratio ![0, 0, 1] (shearedAxis 1) = 0 ∧
    (∀ k : Fin 6,
      ‖1 - hexUnit k‖ ^ 2 = (![0, 1, 3, 4, 3, 1] : Fin 6 → ℝ) k ∧
      rp2Ratio ![0, 0, 1] (shearedAxis (hexUnit k)) =
        (![0, 1, 1 / 3, 1 / 4, 1 / 3, 1] : Fin 6 → ℝ) k) ∧
    ((∀ k : ℕ, 0 < fourThreeSeq k ∧ fourThreeSeq k < 1) ∧
      Tendsto (vacuumOverlapProd fourThreeSeq) atTop (nhds 0) ∧
      (∀ a b : ℤ, ∃ α : FockConfig,
        globalModRatio fourThreeSeq α = (4 : ℝ) ^ a * (3 : ℝ) ^ b) ∧
      (∀ x : ℝ, 0 < x →
        x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio fourThreeSeq α = r })) ∧
    (pentA / pentB = 5 ∧ pentA * pentB = phiInv ^ 6 ∧
      pentC / pentD = phi ^ 2 ∧ pentC * pentD = 1 / 5 ∧
      (let c1 := (Real.sqrt 5 - 1) / 4; let c2 := -(Real.sqrt 5 + 1) / 4
       let d1 := (5 - Real.sqrt 5) / 2; let d2 := (5 + Real.sqrt 5) / 2
       rp2Ratio ![0, 0, 1] ![Real.sqrt (1 - c1 ^ 2), 0, c1] = pentA ∧
       rp2Ratio ![0, 0, 1] ![Real.sqrt (1 - c2 ^ 2), 0, c2] = pentB ∧
       min d1 d1⁻¹ = pentC ∧ min d2 d2⁻¹ = pentD)) ∧
    ((∀ p : ℝ, 1 < p →
        IsUnitAxis (lobachevskyAxis (Real.log p)) ∧
        dot3 ![0, 0, 1] (lobachevskyAxis (Real.log p)) = (p - 1) / (p + 1) ∧
        rp2Ratio ![0, 0, 1] (lobachevskyAxis (Real.log p)) = 1 / p) ∧
      rp2Ratio ![0, 0, 1] (lobachevskyAxis (2 * Real.log phi)) = phiInv ^ 2) ∧
    ((∀ u v : Fin 3 → ℝ, (Matrix.trace (poleProj u * poleProj v)).im = 0) ∧
      (∀ u v w : Fin 3 → ℝ,
        (Matrix.trace (poleProj u * poleProj v * poleProj w)).im = det3 u v w / 4) ∧
      IsUnitAxis triU1 ∧ IsUnitAxis triU2 ∧ IsUnitAxis triU3 ∧
      rp2Ratio triU1 triU2 = 1 / 2 ∧ rp2Ratio triU1 triU3 = 1 / 3 ∧
      rp2Ratio triU2 triU3 = 5 / 7 ∧
      (Matrix.trace (poleProj triU1 * poleProj triU2 * poleProj triU3)).im =
        Real.sqrt 6 / 12 ∧
      (Matrix.trace (poleProj triU1 * poleProj triU2 * poleProj triU3)).im ≠ 0) ∧
    ((∀ k : Fin 6, IsUnitAxis (icoAxis k)) ∧
      (∀ i j : Fin 6, i ≠ j → rp2Ratio (icoAxis i) (icoAxis j) = phiInv ^ 2) ∧
      (∑ k : Fin 6, nematicQ (icoAxis k) = 0) ∧
      (∀ c : Fin 5 → ℝ,
        (∑ k : Fin 5, c k • nematicQ (icoAxis k.castSucc)) = 0 → ∀ k : Fin 5, c k = 0)) :=
  ⟨shearedAxis_unit, fun _ hz => rp2Ratio_shearedAxis_eq_min hz, hex_table_aux.1,
    hex_table_aux.2, four_three_type_iii1_aux, pentagon_seesaw_aux, lobachevsky_aux,
    bargmann_prime_tri_aux,
    ⟨icoAxis_unit, icoAxis_ratio, icoAxis_nematicQ_sum_zero, icoAxis_first_five_indep⟩⟩

/-! ## Section 5: Exact Arbitrary-Degree Chord Descent & Emergence of von Mangoldt `Λ(n)` -/

/-- Primitive residue indices `0 ≤ k < n` coprime to `n`. -/
def primFinset (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun k => Nat.Coprime k n)

/-- Primitive logarithmic chord dispersion `∑_{(k, n) = 1} log ‖1 - exp(2π i k / n)‖`. -/
noncomputable def primLogDisp (n : ℕ) : ℝ :=
  ∑ k ∈ primFinset n, Real.log ‖1 - Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / n)‖

private lemma exp_pow_eq_one_range {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, (Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / m)) ^ m = 1 := by
  intro k
  rw [← Complex.exp_nat_mul]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (m : ℂ) * (2 * Real.pi * (k : ℂ) * Complex.I / m) =
      (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hm_ne]]
  exact Complex.exp_nat_mul_two_pi_mul_I k

private lemma prod_X_sub_roots_of_unity {m : ℕ} (hm : 1 ≤ m) :
    ∏ k ∈ Finset.range m, (X - C (Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / m))) =
      X ^ m - (1 : ℂ[X]) := by
  have hm0 : m ≠ 0 := by omega
  let f : ℕ → ℂ := fun k => Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / m)
  have hprim : IsPrimitiveRoot (f 1) m := by
    simpa [f] using Complex.isPrimitiveRoot_exp m hm0
  have hinj : Set.InjOn f (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hpow : ∀ k : ℕ, f k = (f 1) ^ k := fun k => by
      dsimp only [f]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hpow i, hpow j] at hij
    exact hprim.pow_inj hi hj hij
  have hcard : ((Finset.range m).image f).card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : ((Finset.range m).image f).val ≤ (X ^ m - (1 : ℂ[X])).roots := by
    rw [Multiset.le_iff_subset ((Finset.range m).image f).nodup]
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hz) with ⟨k, _, rfl⟩
    have hnz : (X ^ m - C (1 : ℂ) : ℂ[X]) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero (R := ℂ) (by omega : 0 < m) (1 : ℂ)
    rw [show (1 : ℂ[X]) = C (1 : ℂ) by simp, Polynomial.mem_roots hnz,
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
    exact sub_eq_zero.mpr (exp_pow_eq_one_range hm k)
  have hdeg_eq : (X ^ m - (1 : ℂ[X])).natDegree = m := by
    simpa using Polynomial.natDegree_X_pow_sub_C (R := ℂ) (n := m) (1 : ℂ)
  have hroots_card_eq : (X ^ m - (1 : ℂ[X])).roots.card = (X ^ m - (1 : ℂ[X])).natDegree := by
    have hle : (X ^ m - (1 : ℂ[X])).roots.card ≤ m := by
      calc (X ^ m - (1 : ℂ[X])).roots.card ≤ (X ^ m - (1 : ℂ[X])).natDegree :=
            Polynomial.card_roots' _
        _ = m := hdeg_eq
    have hge : m ≤ (X ^ m - (1 : ℂ[X])).roots.card := by
      have := Multiset.card_le_card hsub
      rw [Finset.card_def] at hcard; omega
    omega
  have hroots : ((Finset.range m).image f).val = (X ^ m - (1 : ℂ[X])).roots :=
    Multiset.eq_of_le_of_card_le hsub (by rw [Finset.card_def] at hcard; omega)
  have hmonic : (X ^ m - (1 : ℂ[X])).Monic := Polynomial.monic_X_pow_sub_C 1 hm0
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hroots_card_eq
  rw [← hroots] at hprod
  rw [← hprod]
  change ∏ k ∈ Finset.range m, (X - C (f k)) =
    ∏ x ∈ (Finset.range m).image f, (X - C x)
  rw [Finset.prod_image hinj]

private lemma prim_image_eq_primitiveRoots {n : ℕ} (hn : 1 ≤ n) :
    (primFinset n).image (fun k : ℕ => Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / n)) =
      primitiveRoots n ℂ := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * (1 : ℂ) * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp n hn0
  have hpow : ∀ k : ℕ, Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / n) = ζ ^ k := fun k => by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; ring_nf
  ext z
  simp only [Finset.mem_image, mem_primitiveRoots (by omega : 0 < n)]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hcop : Nat.Coprime k n := (Finset.mem_filter.mp hk).2
    rw [hpow k]
    exact hprim.pow_of_coprime k hcop
  · intro hz
    obtain ⟨k, hk, hkz⟩ := hprim.eq_pow_of_pow_eq_one hz.pow_eq_one
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩, ?_⟩
    · rw [← hkz] at hz
      exact (hprim.pow_iff_coprime (by omega : 0 < n) k).mp hz
    · rw [hpow k, hkz]

private lemma prod_prim_one_sub_eq_cyclotomic_eval_one {n : ℕ} (hn : 1 ≤ n) :
    ∏ k ∈ primFinset n, (1 - Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / n)) =
      (Polynomial.cyclotomic n ℂ).eval 1 := by
  let f : ℕ → ℂ := fun k => Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / n)
  have hprim : IsPrimitiveRoot (f 1) n := by
    simpa [f] using Complex.isPrimitiveRoot_exp n (by omega : n ≠ 0)
  have hinj : Set.InjOn f (primFinset n : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, primFinset, Finset.mem_filter, Finset.mem_range] at hi hj
    have hpow : ∀ k : ℕ, f k = (f 1) ^ k := fun k => by
      dsimp only [f]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hpow i, hpow j] at hij
    exact hprim.pow_inj hi.1 hj.1 hij
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim,
      Polynomial.eval_prod]
  simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← prim_image_eq_primitiveRoots hn, Finset.prod_image hinj]

/--
**Proved:** Exact arbitrary-degree chord descent and emergence of the von Mangoldt function `Λ(n)`:
1. For all `a z r : ℂ` and `m ≥ 1` with `r ^ m = z`,
   `∏ k ∈ Finset.range m, (a - r * exp(2π i k / m)) = a ^ m - z`;
2. Additive logarithmic descent: for `z ≠ 1`, `r ^ m = z`, `m ≥ 1`,
   `∑ k ∈ Finset.range m, log ‖1 - r * exp(2π i k / m)‖ = log ‖1 - z‖`;
3. For every `n ≥ 1`, `∏ k ∈ primFinset n, (1 - exp(2π i k / n)) = (cyclotomic n ℂ).eval 1`;
4. For every prime power `p ^ k` (`p.Prime`, `1 ≤ k`): `primLogDisp (p ^ k) = Real.log p` and
   `primLogDisp (p ^ k) / (p : ℝ) ^ ((k : ℝ) * α) = weilPrimeWeight p k α`;
5. For every non-prime-power `n > 1`: `primLogDisp n = 0`;
6. Explicit witnesses for `n = 2, 3, 4, 5, 6, 8, 9, 10, 30` and
   `primLogDisp 2 + primLogDisp 3 + primLogDisp 6 = Real.log 6`.

**Intuition:** Taking primitive cyclotomic products of unit-circle chord lengths collapses
multiplicatively to `(cyclotomic n ℂ).eval 1`, whose logarithm is literally the von Mangoldt
arithmetic weight `Λ(n)`—giving `log p` at prime powers and `0` everywhere else.
-/
@[unconditional]
theorem cyclotomic_chord_descent_and_von_mangoldt :
    (∀ (a z r : ℂ) (m : ℕ), 1 ≤ m → r ^ m = z →
      ∏ k ∈ Finset.range m, (a - r * Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / m)) =
        a ^ m - z) ∧
    (∀ (z r : ℂ) (m : ℕ), 1 ≤ m → r ^ m = z → z ≠ 1 →
      ∑ k ∈ Finset.range m,
        Real.log ‖1 - r * Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / m)‖ =
        Real.log ‖1 - z‖) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∏ k ∈ primFinset n, (1 - Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / n)) =
        (Polynomial.cyclotomic n ℂ).eval 1) ∧
    (∀ (p k : ℕ), p.Prime → 1 ≤ k →
      primLogDisp (p ^ k) = Real.log (p : ℝ) ∧
      ∀ α : ℝ, primLogDisp (p ^ k) / ((p : ℝ) ^ ((k : ℝ) * α)) = weilPrimeWeight p k α) ∧
    (∀ n : ℕ, 1 < n → ¬ IsPrimePow n → primLogDisp n = 0) ∧
    (primLogDisp 2 = Real.log 2 ∧ primLogDisp 3 = Real.log 3 ∧ primLogDisp 4 = Real.log 2 ∧
      primLogDisp 5 = Real.log 5 ∧ primLogDisp 6 = 0 ∧ primLogDisp 8 = Real.log 2 ∧
      primLogDisp 9 = Real.log 3 ∧ primLogDisp 10 = 0 ∧ primLogDisp 30 = 0 ∧
      primLogDisp 2 + primLogDisp 3 + primLogDisp 6 = Real.log 6) := by
  have hprod : ∀ (a z r : ℂ) (m : ℕ), 1 ≤ m → r ^ m = z →
      ∏ k ∈ Finset.range m, (a - r * Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / m)) =
        a ^ m - z := by
    intro a z r m hm hr
    by_cases hr0 : r = 0
    · subst hr0
      have hz0 : z = 0 := by rw [← hr, zero_pow (by omega : m ≠ 0)]
      subst hz0
      simp
    · have hbase := congrArg (Polynomial.eval (a / r)) (prod_X_sub_roots_of_unity hm)
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at hbase
      have hmul : ∏ k ∈ Finset.range m,
          (a - r * Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / m)) =
          r ^ m * ∏ k ∈ Finset.range m,
            (a / r - Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / m)) := by
        have hrm : r ^ m = ∏ _x ∈ Finset.range m, r := by simp
        rw [hrm, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ => by field_simp [hr0]
      have hz0 : z ≠ 0 := by rw [← hr]; exact pow_ne_zero m hr0
      rw [hmul, hbase, div_pow, hr]; field_simp [hz0]
  have hlog_desc : ∀ (z r : ℂ) (m : ℕ), 1 ≤ m → r ^ m = z → z ≠ 1 →
      ∑ k ∈ Finset.range m,
        Real.log ‖1 - r * Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / m)‖ =
        Real.log ‖1 - z‖ := by
    intro z r m hm hr hz
    have hp := hprod 1 z r m hm hr
    simp only [one_pow] at hp
    have hnorm := congrArg norm hp
    rw [norm_prod] at hnorm
    have hne : ∀ k ∈ Finset.range m,
        ‖1 - r * Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / m)‖ ≠ 0 := by
      intro k hk hzero
      have hz1 : 1 - z = 0 := by
        rw [← hp, Finset.prod_eq_zero hk (norm_eq_zero.mp hzero)]
      exact hz (sub_eq_zero.mp hz1).symm
    rw [← Real.log_prod hne, hnorm]
  have hprim_log : ∀ n : ℕ, 1 < n →
      primLogDisp n = Real.log ‖(Polynomial.cyclotomic n ℂ).eval 1‖ := by
    intro n hn
    have hcyc := prod_prim_one_sub_eq_cyclotomic_eval_one (by omega : 1 ≤ n)
    have hne_eval : (Polynomial.cyclotomic n ℂ).eval 1 ≠ 0 →
        ∀ k ∈ primFinset n,
          ‖1 - Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / n)‖ ≠ 0 := by
      intro hev k hk hz0
      apply hev
      rw [← hcyc, Finset.prod_eq_zero hk (norm_eq_zero.mp hz0)]
    have h0 : (Polynomial.cyclotomic n ℂ).eval 1 ≠ 0 := by
      by_cases hpp : IsPrimePow n
      · rcases hpp with ⟨p, k, hp, hk, rfl⟩
        have : Fact p.Prime := ⟨hp.nat_prime⟩
        have he := Polynomial.eval_one_cyclotomic_prime_pow (R := ℂ) (p := p) (k - 1)
        rw [show (k - 1) + 1 = k by omega] at he
        rw [he]
        exact Nat.cast_ne_zero.mpr hp.nat_prime.ne_zero
      · have he := Polynomial.eval_one_cyclotomic_not_prime_pow (R := ℂ) (n := n)
          (fun {p} hp k heq => by
            by_cases hk0 : k = 0
            · subst hk0; simp at heq; omega
            · exact hpp ⟨p, k, hp.prime, by omega, heq⟩)
        rw [he]; exact one_ne_zero
    unfold primLogDisp
    rw [← Real.log_prod (hne_eval h0), ← norm_prod, hcyc]
  have hpp_log : ∀ (p k : ℕ), p.Prime → 1 ≤ k →
      primLogDisp (p ^ k) = Real.log (p : ℝ) ∧
      ∀ α : ℝ, primLogDisp (p ^ k) / ((p : ℝ) ^ ((k : ℝ) * α)) = weilPrimeWeight p k α := by
    intro p k hp hk
    have : Fact p.Prime := ⟨hp⟩
    have hgt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    have hlog : primLogDisp (p ^ k) = Real.log (p : ℝ) := by
      rw [hprim_log (p ^ k) hgt1]
      have he := Polynomial.eval_one_cyclotomic_prime_pow (R := ℂ) (p := p) (k - 1)
      rw [show (k - 1) + 1 = k by omega] at he
      rw [he]; simp
    exact ⟨hlog, fun α => by rw [hlog]; rfl⟩
  have hnpp_log : ∀ n : ℕ, 1 < n → ¬ IsPrimePow n → primLogDisp n = 0 := by
    intro n hn hnpp
    rw [hprim_log n hn, Polynomial.eval_one_cyclotomic_not_prime_pow (R := ℂ) (n := n)
      (fun {p} hp k heq => by
        by_cases hk0 : k = 0
        · subst hk0; simp at heq; omega
        · exact hnpp ⟨p, k, hp.prime, by omega, heq⟩)]
    simp
  have h2 : primLogDisp 2 = Real.log 2 := by simpa using (hpp_log 2 1 (by decide) le_rfl).1
  have h3 : primLogDisp 3 = Real.log 3 := by simpa using (hpp_log 3 1 (by decide) le_rfl).1
  have h4 : primLogDisp 4 = Real.log 2 := by
    simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using (hpp_log 2 2 (by decide) (by omega)).1
  have h5 : primLogDisp 5 = Real.log 5 := by simpa using (hpp_log 5 1 (by decide) le_rfl).1
  have h6 : primLogDisp 6 = 0 := hnpp_log 6 (by norm_num) (by decide)
  have h8 : primLogDisp 8 = Real.log 2 := by
    simpa [show (2 : ℕ) ^ 3 = 8 by norm_num] using (hpp_log 2 3 (by decide) (by omega)).1
  have h9 : primLogDisp 9 = Real.log 3 := by
    simpa [show (3 : ℕ) ^ 2 = 9 by norm_num] using (hpp_log 3 2 (by decide) (by omega)).1
  have h10 : primLogDisp 10 = 0 := hnpp_log 10 (by norm_num) (by decide)
  have h30 : primLogDisp 30 = 0 := hnpp_log 30 (by norm_num) (by decide)
  have hsum6 : primLogDisp 2 + primLogDisp 3 + primLogDisp 6 = Real.log 6 := by
    rw [h2, h3, h6, add_zero, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  exact ⟨hprod, hlog_desc, fun n hn => prod_prim_one_sub_eq_cyclotomic_eval_one hn,
    hpp_log, hnpp_log, ⟨h2, h3, h4, h5, h6, h8, h9, h10, h30, hsum6⟩⟩

/-! ## Section 6: Master Headline Theorem -/

/--
**Proved:** Unconditional (`𝒱 = ∅`, `smooth: no`) master headline bundling:
1. Five-observer bipyramid uniqueness forced by `S₃` and union equal to `Set.range hexUnit`;
2. GPS bipyramid decomposition (`5 = 1 + 3 + 1`), shift invariance, Roman-surface coincidence
   control, and nonlinear `B³` hyperbolic Busemann conformal cancellation with opposite polar and
   equatorial defect signs;
3. Unique role-exchange shear `T(z) = 1 - z`, passive transport invariance, and golden metric
   distortion (`φ²`, `φ⁻²`);
4. Sixfold sheared switch table `{0, 1, 1/3, 1/4, 1/3, 1}`, dense `4^ℤ 3^ℤ` Type `III₁` factor,
   degree-5 pentagon seesaw (`5`, `φ²`), Lobachevsky parallelism, 3-observer Bargmann phase
   `√6 / 12 ≠ 0`, and 5-of-6 icosahedral nematic basis;
5. Exact arbitrary-degree cyclotomic chord descent recovering the von Mangoldt function `Λ(n)`
   and matching `weilPrimeWeight p k α` at prime powers.

**Intuition:** Connects the `S₃`-forced five-observer bipyramid, its role-exchange shear,
dense `4^ℤ 3^ℤ` modular Type `III₁` dynamics, and cyclotomic von Mangoldt prime weights in a
single unconditional Lean 4 certificate.
-/
@[unconditional]
theorem five_observer_shear_descent_and_von_mangoldt_master :
    ((∀ v : Fin 2 → ℂ, v ≠ 0 →
        (projEq (R3Mat.mulVec v) v ↔ projEq v ![0, 1] ∨ projEq v ![1, 0])) ∧
      {(1 : ℂ), omegaC, omegaC ^ 2} ∪ {-1, -omegaC, -omegaC ^ 2} = Set.range hexUnit) ∧
    ((∀ (t : ℝ) (x : Fin 3 → ℝ), bipDelta (fun i => t + dot3 (bipU i) x) = 0) ∧
      (∀ z : ℝ, 0 < |z| → |z| < 1 → bipDelta (fun i => busemann (bipU i) ![0, 0, z]) < 0) ∧
      (∀ r : ℝ, 0 < r → r < 1 → 0 < bipDelta (fun i => busemann (bipU i) ![r, 0, 0]))) ∧
    ((∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det ≠ 0 →
        projEq (g.mulVec ![0, 1]) ![1, 1] →
        projEq (g.mulVec ![1, 1]) ![0, 1] →
        projEq (g.mulVec ![1, 0]) ![1, 0] →
        ∃ c : ℂ, c ≠ 0 ∧ g = c • shearT) ∧
      (shearTᴴ * shearT).trace = 3 ∧
      (phi ^ 2) ^ 2 - 3 * (phi ^ 2) + 1 = 0) ∧
    ((∀ k : Fin 6, rp2Ratio ![0, 0, 1] (shearedAxis (hexUnit k)) =
        (![0, 1, 1 / 3, 1 / 4, 1 / 3, 1] : Fin 6 → ℝ) k) ∧
      Tendsto (vacuumOverlapProd fourThreeSeq) atTop (nhds 0) ∧
      (∀ x : ℝ, 0 < x →
        x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio fourThreeSeq α = r }) ∧
      (pentA / pentB = 5 ∧ pentC / pentD = phi ^ 2) ∧
      (Matrix.trace (poleProj triU1 * poleProj triU2 * poleProj triU3)).im ≠ 0 ∧
      (∀ c : Fin 5 → ℝ,
        (∑ k : Fin 5, c k • nematicQ (icoAxis k.castSucc)) = 0 → ∀ k : Fin 5, c k = 0)) ∧
    ((∀ (p k : ℕ), p.Prime → 1 ≤ k →
        primLogDisp (p ^ k) = Real.log (p : ℝ) ∧
        ∀ α : ℝ, primLogDisp (p ^ k) / ((p : ℝ) ^ ((k : ℝ) * α)) = weilPrimeWeight p k α) ∧
      (∀ n : ℕ, 1 < n → ¬ IsPrimePow n → primLogDisp n = 0) ∧
      primLogDisp 2 + primLogDisp 3 + primLogDisp 6 = Real.log 6) := by
  have h1 := five_observer_bipyramid_forced_by_s3
  have h2 := bipyramid_gps_decomposition_and_hyperbolic_busemann_defect
  have h3 := role_exchange_shear_passive_vs_relative_and_golden_distortion
  have h4 := sixfold_sheared_type_iii1_and_pentagon_seesaw
  have h5 := cyclotomic_chord_descent_and_von_mangoldt
  obtain ⟨_, _, _, hpp_log, hnpp_log, _, _, _, _, _, _, _, _, _, hsum6⟩ := h5
  exact ⟨⟨h1.2.2.1, h1.2.2.2.2.1⟩,
    ⟨fun t x => (h2.2.2.2.1 t x).2.2.2.2.2.1,
     fun z hpos hlt => (h2.2.2.2.2.2.2.2.2.1 z hlt).2.2.2 hpos,
     fun r hr0 hr1 => (h2.2.2.2.2.2.2.2.2.2 r hr0 hr1).2.2⟩,
    ⟨h3.1, h3.2.2.2.2.1, h3.2.2.2.2.2.2.1⟩,
    ⟨fun k => (h4.2.2.2.1 k).2,
     h4.2.2.2.2.1.2.1,
     h4.2.2.2.2.1.2.2.2,
     ⟨h4.2.2.2.2.2.1.1, h4.2.2.2.2.2.1.2.2.1⟩,
     h4.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2,
     h4.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hpp_log, hnpp_log, hsum6⟩⟩

end UniversalRelativityCert.Frontiers.FiveObserverShearDescentAndVonMangoldt
