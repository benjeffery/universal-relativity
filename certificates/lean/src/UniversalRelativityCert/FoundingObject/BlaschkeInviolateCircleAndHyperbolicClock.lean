import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# Blaschke Inviolate Circle, Scale-Dependent Expansion, Jensen Entropy & Hyperbolic Clock Law

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization combining degree-2 and symmetric
degree-3 finite Blaschke product geometry, Poisson dilation bounds, Vieta preimage conservation,
exact Jensen entropy closed forms, a Cantor-tearing boundary-sink negative control, and the
directional hyperbolic clock law with degree-2 (`k = 1`) uniqueness:
1. **Degree-2 Blaschke Map `blaschke2 a z = z (z - a) / (1 - ā z)` (`|a|² < 1`):**
   Proves non-vanishing denominator on the closed unit disk, the exact Schwarz–Pick factor
   identity `1 - |m(a, z)|² = (1 - |a|²)(1 - |z|²) / |1 - ā z|²`, circle invariance
   (including unit-phase rotations `u * blaschke2 a z`), strict interior contraction
   `|blaschke2 a z|² < |z|²` on the punctured disk `0 < |z|² < 1`, fixed origin
   `blaschke2 a 0 = 0` with `blaschke2Deriv a 0 = -a`, the exact Poisson dilation identity
   `z * blaschke2Deriv a z / blaschke2 a z = 1 + (1 - |a|²) / |z - a|²` on `S¹` with uniform
   lower bound `2 / (1 + √|a|²) > 1`, the exact Vieta preimage equivalence
   `blaschke2 a w = z ↔ w² - (a - ā z) w - z = 0`, automatic unimodularity of roots, and the
   exact transfer-operator conservation identity
   `((w₁ * blaschke2Deriv a w₁) / z)⁻¹ + ((w₂ * blaschke2Deriv a w₂) / z)⁻¹ = 1`.
2. **Symmetric Degree-3 Blaschke Map `blaschke3 r z = z (z - r)(z + r) / ((1 - r z)(1 + r z))`:**
   For real `0 ≤ r < 1`, proves non-vanishing denominators on `S¹`, circle invariance, the exact
   Poisson dilation identity
   `z * blaschke3Deriv r z / blaschke3 r z = 1 + (1 - r²)/|z - r|² + (1 - r²)/|z + r|²`,
   and the uniform expansion lower bound `1 + 2(1 - r²)/(1 + r²) > 1`.
3. **Exact Jensen Entropy Closed Forms & Strict Deficit:**
   For `0 < r < 1`, identifies the exact degree-2 critical points
   `c₁ = (1 - √(1 - r²)) / r`, `c₂ = (1 + √(1 - r²)) / r` solving `-r c² + 2 c - r = 0` and
   `blaschke2Deriv r c = 0`, proving `c₁ c₂ = 1`, `0 < c₁ < 1 < c₂`, `r c₂ = 1 + √(1 - r²)`,
   and `0 < jensenH2 r < log 2 = jensenH2 0`. Identifies the outer degree-3 root
   `u₂ = (3 - r⁴ + √((1 - r⁴)(9 - r⁴))) / (2 r²) > 1` solving `r² u² - (3 - r⁴) u + r² = 0`
   (and `blaschke3Deriv r √u₂ = 0`), proving `0 < jensenH3 r < log 3 = jensenH3 0`.
4. **Cantor-Tearing Boundary-Sink Negative Control:**
   Proves `cantorSink z = ((2 z + 1) / (z + 2))²` maps `S¹ → S¹`, moves the origin
   (`cantorSink 0 = 1/4 ≠ 0`), fixes `1` as an attracting sink with
   `cantorSinkDeriv 1 = 2/3 < 1`, and maps `-1 ↦ 1` with `cantorSinkDeriv (-1) = -6`.
5. **Directional Hyperbolic Clock Law & Degree-2 Uniqueness:**
   Defines `rOfRho ρ = (exp ρ - 1) / (exp ρ + 1)` (`= tanh(ρ / 2)`) and the degree-`k + 1`
   Poisson speed `bSpeedK k q s = 1 + k (1 - q²) / (1 - 2 q s + q²)`. Proves that for every
   `ρ : ℝ`, `r = rOfRho ρ` lies in `(-1, 1)` and satisfies `(1 - r) / (1 + r) = exp (-ρ)`,
   `bSpeedK 1 r (-1) / bSpeedK 1 r 1 = exp (-ρ)`, and
   `-log (bSpeedK 1 r (-1) / bSpeedK 1 r 1) = ρ`. Proves the exact discrepancy formula for
   `k ≥ 2` and `0 < q < 1`, giving strict inequality `< (1 - q) / (1 + q)`, the rigidity
   equivalence `bSpeedK k q (-1) / bSpeedK k q 1 = (1 - q) / (1 + q) ↔ k = 1`, and exact
   rational checks at `q = 1 / 2` (`k = 1 → 1 / 3`, `k = 2 → 5 / 21`, `k = 3 → 1 / 5`,
   `k = 4 → 7 / 39`, `k = 5 → 1 / 6`, distinct from `2 / 11`).

**Intuition:** Fixing an interior zero `0` with `|a| < 1` forces every finite Blaschke map to
preserve `S¹` as an inviolate, uniformly expanding covering map whose preimage weights sum to
`1`, while off-centre displacement produces a strictly positive entropy deficit below `log d`;
among all Poisson degrees, only `k = 1` (the degree-2 Blaschke map) reproduces the exact
hyperbolic clock ratio `exp (-ρ)` between antipodal directions, and dropping the origin
constraint allows an attracting boundary sink on `S¹`.

* **Scope:** Covers algebraic rational identities, `Complex.normSq` inequalities, real
  square roots, `Real.exp`, and `Real.log` monotonicity for degree-2 and symmetric degree-3
  Blaschke maps and the antipodal directional speed family `bSpeedK`. Complex differentiation
  is represented by explicit rational derivative formulas.
* **Verification status:** Every theorem is unconditional (`𝒱 = ∅`) from standard Lean
  kernel foundations. Physical interpretations of circle expansion, preimage weights, Jensen
  entropy deficit, and hyperbolic rapidity `ρ` remain prospective and require derivation from
  the founding datum.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.FoundingObject.BlaschkeInviolateCircleAndHyperbolicClock

-- ## Section 1: Degree-2 Blaschke Map, Schwarz–Pick Contraction, Poisson Dilation & Vieta Law

/-- Degree-2 finite Blaschke product with zeros at `0` and `a`: `z (z - a) / (1 - ā z)`.
-/
noncomputable def blaschke2 (a z : ℂ) : ℂ :=
  z * ((z - a) / (1 - star a * z))

/-- Exact algebraic derivative of `blaschke2 a z` with respect to `z`.
-/
noncomputable def blaschke2Deriv (a z : ℂ) : ℂ :=
  ((2 * z - a) * (1 - star a * z) + star a * z * (z - a)) / (1 - star a * z) ^ 2

private lemma normSq_one_sub_mul_ne_zero {a z : ℂ}
    (ha : Complex.normSq a < 1) (hz : Complex.normSq z ≤ 1) :
    1 - star a * z ≠ 0 := by
  intro h
  have hmul : star a * z = 1 := (sub_eq_zero.mp h).symm
  have hns := congrArg Complex.normSq hmul
  rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, Complex.normSq_one] at hns
  have hna : 0 ≤ Complex.normSq a := Complex.normSq_nonneg a
  have hnz : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  nlinarith

private lemma mobius_schwarz_pick_gap {a z : ℂ}
    (ha : Complex.normSq a < 1) (hz : Complex.normSq z ≤ 1) :
    1 - Complex.normSq ((z - a) / (1 - star a * z)) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) / Complex.normSq (1 - star a * z) := by
  have hden : 1 - star a * z ≠ 0 := normSq_one_sub_mul_ne_zero ha hz
  have hden_ns : Complex.normSq (1 - star a * z) ≠ 0 :=
    ne_of_gt (Complex.normSq_pos.mpr hden)
  rw [Complex.normSq_div, one_sub_div hden_ns]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma blaschke2_denom_ne_zero_of_circle {a z : ℂ}
    (ha : Complex.normSq a < 1) (hz : Complex.normSq z = 1) :
    1 - star a * z ≠ 0 :=
  normSq_one_sub_mul_ne_zero ha (le_of_eq hz)

private lemma sub_ne_zero_of_circle {a z : ℂ}
    (ha : Complex.normSq a < 1) (hz : Complex.normSq z = 1) :
    z - a ≠ 0 := by
  intro h
  have : z = a := sub_eq_zero.mp h
  rw [this] at hz
  linarith

private lemma normSq_sub_le_sq_one_add {a z : ℂ} (hz : Complex.normSq z = 1) :
    Complex.normSq (z - a) ≤ (1 + Real.sqrt (Complex.normSq a)) ^ 2 := by
  set r := Real.sqrt (Complex.normSq a) with hr_def
  have hna : 0 ≤ Complex.normSq a := Complex.normSq_nonneg a
  have hr_sq : r ^ 2 = Complex.normSq a := Real.sq_sqrt hna
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hprod_ns : Complex.normSq (z * star a) = r ^ 2 := by
    rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, hz, one_mul, hr_sq]
  have hre_sq : (z * star a).re ^ 2 ≤ r ^ 2 := by
    rw [← hprod_ns, Complex.normSq_apply]
    nlinarith [sq_nonneg (z * star a).im]
  have hre_ge : -r ≤ (z * star a).re := by
    nlinarith
  have hexpand : Complex.normSq (z - a) = 1 + Complex.normSq a - 2 * (z * star a).re := by
    have h1 : Complex.normSq (z - a) =
        Complex.normSq z + Complex.normSq a - 2 * (z * star a).re := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [h1, hz]
  rw [hexpand, ← hr_sq]
  nlinarith

private lemma complex_mul_star_self_of_normSq_one {z : ℂ} (hz : Complex.normSq z = 1) :
    z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, hz]
  simp

/--
**Proved:** For any `a` in the open unit disk (`|a|² < 1`) and `z` on the unit circle (`|z|² = 1`),
the denominator `1 - ā z` is nonzero, `|blaschke2 a z|² = 1`, and multiplication by any unit-modulus
phase `u` (`|u|² = 1`) preserves `|u * blaschke2 a z|² = 1`.

**Intuition:** Every degree-2 Blaschke map with an interior zero preserves the unit circle `S¹`
inviolately, up to any rigid rotation `e^{iα}`.
-/
@[unconditional]
theorem blaschke2_circle_invariant {a z u : ℂ}
    (ha : Complex.normSq a < 1) (hz : Complex.normSq z = 1) (hu : Complex.normSq u = 1) :
    1 - star a * z ≠ 0 ∧
    Complex.normSq (blaschke2 a z) = 1 ∧
    Complex.normSq (u * blaschke2 a z) = 1 := by
  have hden := blaschke2_denom_ne_zero_of_circle ha hz
  have hgap := mobius_schwarz_pick_gap ha (le_of_eq hz)
  rw [hz, sub_self, mul_zero, zero_div] at hgap
  have hm : Complex.normSq ((z - a) / (1 - star a * z)) = 1 := by linarith
  have hb : Complex.normSq (blaschke2 a z) = 1 := by
    rw [blaschke2, Complex.normSq_mul, hz, hm, one_mul]
  exact ⟨hden, hb, by rw [Complex.normSq_mul, hu, hb, one_mul]⟩

/--
**Proved:** For `|a|² < 1`, `blaschke2 a 0 = 0`, `blaschke2Deriv a 0 = -a` (so
`√|blaschke2Deriv a 0|² = √|a|²`), and for every `z` in the punctured open unit disk
(`0 < |z|² < 1`), `1 - |m(a, z)|² = (1 - |a|²)(1 - |z|²) / |1 - ā z|² > 0` and
`|blaschke2 a z|² < |z|²`.

**Intuition:** The origin is a strictly attracting fixed point with multiplier `-a`, pulling
every interior point strictly closer to `0` by the Schwarz–Pick contraction factor.
-/
@[unconditional]
theorem blaschke2_interior_contraction {a z : ℂ}
    (ha : Complex.normSq a < 1) (hz0 : 0 < Complex.normSq z) (hz1 : Complex.normSq z < 1) :
    blaschke2 a 0 = 0 ∧
    blaschke2Deriv a 0 = -a ∧
    Real.sqrt (Complex.normSq (blaschke2Deriv a 0)) = Real.sqrt (Complex.normSq a) ∧
    1 - Complex.normSq ((z - a) / (1 - star a * z)) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) / Complex.normSq (1 - star a * z) ∧
    0 < 1 - Complex.normSq ((z - a) / (1 - star a * z)) ∧
    Complex.normSq (blaschke2 a z) < Complex.normSq z := by
  have hb0 : blaschke2 a 0 = 0 := by simp [blaschke2]
  have hd0 : blaschke2Deriv a 0 = -a := by simp [blaschke2Deriv]
  have hnorm_d0 :
      Real.sqrt (Complex.normSq (blaschke2Deriv a 0)) = Real.sqrt (Complex.normSq a) := by
    rw [hd0, Complex.normSq_neg]
  have hden := normSq_one_sub_mul_ne_zero ha (le_of_lt hz1)
  have hgap := mobius_schwarz_pick_gap ha (le_of_lt hz1)
  have hgap_pos : 0 < 1 - Complex.normSq ((z - a) / (1 - star a * z)) := by
    rw [hgap]
    exact div_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hz1)) (Complex.normSq_pos.mpr hden)
  have hlt : Complex.normSq (blaschke2 a z) < Complex.normSq z := by
    rw [blaschke2, Complex.normSq_mul]
    nlinarith
  exact ⟨hb0, hd0, hnorm_d0, hgap, hgap_pos, hlt⟩

/--
**Proved:** For `|a|² < 1` and `|z|² = 1` with `r = √|a|²`, the logarithmic derivative satisfies
the exact Poisson kernel identity
`z * blaschke2Deriv a z / blaschke2 a z = 1 + (1 - |a|²) / |z - a|²`, and the real dilation
factor satisfies the uniform lower bound
`1 < 2 / (1 + r) = 1 + (1 - r) / (1 + r) ≤ 1 + (1 - r²) / |z - a|²`.

**Intuition:** Every circle point is strictly expanded under `blaschke2 a`, at a rate bounded
uniformly away from `1` by `2 / (1 + |a|) > 1`.
-/
@[unconditional]
theorem blaschke2_poisson_dilation {a z : ℂ}
    (ha : Complex.normSq a < 1) (hz : Complex.normSq z = 1) :
    let r := Real.sqrt (Complex.normSq a)
    z * blaschke2Deriv a z / blaschke2 a z =
      (1 : ℂ) + (((1 - Complex.normSq a) / Complex.normSq (z - a) : ℝ) : ℂ) ∧
    1 + (1 - r) / (1 + r) = 2 / (1 + r) ∧
    2 / (1 + r) ≤ 1 + (1 - r ^ 2) / Complex.normSq (z - a) ∧
    1 < 2 / (1 + r) := by
  intro r
  have hden : 1 - star a * z ≠ 0 := blaschke2_denom_ne_zero_of_circle ha hz
  have hsub : z - a ≠ 0 := sub_ne_zero_of_circle ha hz
  have hz_ne : z ≠ 0 := by intro h; rw [h, Complex.normSq_zero] at hz; norm_num at hz
  have hns_sub_pos : 0 < Complex.normSq (z - a) := Complex.normSq_pos.mpr hsub
  have hns_sub_c : ((Complex.normSq (z - a) : ℝ) : ℂ) = (z - a) * (star z - star a) := by
    rw [← star_sub, Complex.star_def, Complex.mul_conj]
  have hns_a_c : ((Complex.normSq a : ℝ) : ℂ) = a * star a := by
    rw [Complex.star_def, Complex.mul_conj]
  have hzz : z * star z = 1 := complex_mul_star_self_of_normSq_one hz
  have h1_eq : 1 - star a * z = z * (star z - star a) := by
    calc 1 - star a * z = z * star z - star a * z := by rw [hzz]
      _ = z * (star z - star a) := by ring
  have hst_sub_ne : star z - star a ≠ 0 := by
    intro h; rw [h, mul_zero] at h1_eq; exact hden h1_eq
  have hpoisson :
      z * blaschke2Deriv a z / blaschke2 a z =
        (1 : ℂ) + (((1 - Complex.normSq a) / Complex.normSq (z - a) : ℝ) : ℂ) := by
    have hns_sub_c_ne : ((Complex.normSq (z - a) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt hns_sub_pos
    unfold blaschke2 blaschke2Deriv
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, hns_sub_c, hns_a_c, h1_eq]
    field_simp [hsub, hst_sub_ne, hz_ne]
    linear_combination hzz
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = Complex.normSq a := Real.sq_sqrt (Complex.normSq_nonneg a)
  have hr_lt : r < 1 := by
    have h1 : Real.sqrt (Complex.normSq a) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (Complex.normSq_nonneg a) ha
    simpa using h1
  have h1r_pos : 0 < 1 + r := by linarith
  have heq_two : 1 + (1 - r) / (1 + r) = 2 / (1 + r) := by
    field_simp [ne_of_gt h1r_pos]
    ring
  have hbound_sq : Complex.normSq (z - a) ≤ (1 + r) ^ 2 := normSq_sub_le_sq_one_add hz
  have hlow : 2 / (1 + r) ≤ 1 + (1 - r ^ 2) / Complex.normSq (z - a) := by
    rw [← heq_two]
    have hnum_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
    have hdiv : (1 - r) / (1 + r) ≤ (1 - r ^ 2) / Complex.normSq (z - a) := by
      have hfactor : (1 - r) / (1 + r) = (1 - r ^ 2) / (1 + r) ^ 2 := by
        field_simp [ne_of_gt h1r_pos]
        ring
      rw [hfactor]
      exact div_le_div_of_nonneg_left hnum_nn hns_sub_pos hbound_sq
    linarith
  have hgt_one : 1 < 2 / (1 + r) := by
    rw [one_lt_div h1r_pos]
    linarith
  exact ⟨hpoisson, heq_two, hlow, hgt_one⟩

/--
**Proved:** For `|a|² < 1`, `z ≠ 0`, and any `w : ℂ`, `blaschke2 a w = z` if and only if `w`
solves the monic quadratic `w² - (a - ā z) w - z = 0`. (The condition `z ≠ 0` excludes the pole
`1 - ā w = 0`, where Lean's total division returns `0`.)

**Intuition:** Clearing the denominator of `w(w - a) / (1 - ā w) = z` yields the exact Vieta
quadratic whose roots are the two preimages of `z`.
-/
@[unconditional]
theorem blaschke2_vieta_preimage_eq {a w z : ℂ} (ha : Complex.normSq a < 1) (hz : z ≠ 0) :
    blaschke2 a w = z ↔ w ^ 2 - (a - star a * z) * w - z = 0 := by
  constructor
  · intro h
    by_cases hden : 1 - star a * w = 0
    · exfalso
      rw [blaschke2, hden, div_zero, mul_zero] at h
      exact hz h.symm
    · unfold blaschke2 at h
      have hmul : w * (w - a) = z * (1 - star a * w) := by
        have h' : w * (w - a) / (1 - star a * w) = z := by
          simpa [mul_div_assoc] using h
        exact (div_eq_iff hden).mp h'
      linear_combination hmul
  · intro hq
    have hmul : w * (w - a) = z * (1 - star a * w) := by
      linear_combination hq
    have hden : 1 - star a * w ≠ 0 := by
      intro hd
      rw [hd, mul_zero] at hmul
      rcases mul_eq_zero.mp hmul with hw0 | hwa
      · rw [hw0, mul_zero] at hd; simp at hd
      · have hw_eq : w = a := sub_eq_zero.mp hwa
        rw [hw_eq] at hd
        have hns : Complex.normSq (star a * a) = 1 := by
          have : star a * a = 1 := (sub_eq_zero.mp hd).symm
          rw [this, Complex.normSq_one]
        rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj] at hns
        have hna : 0 ≤ Complex.normSq a := Complex.normSq_nonneg a
        nlinarith
    unfold blaschke2
    rw [← mul_div_assoc, div_eq_iff hden]
    exact hmul

/--
**Proved:** For `|a|² < 1`, `|z|² = 1`, and distinct Vieta roots `w₁ ≠ w₂` satisfying
`w₁ + w₂ = a - ā z` and `w₁ * w₂ = -z`, both roots lie on the unit circle (`|w₁|² = |w₂|² = 1`),
map to `z` under `blaschke2 a`, have nonzero derivatives
`blaschke2Deriv a wᵢ = (wᵢ - wⱼ) / (1 - ā wᵢ)`, and their transfer-operator weights satisfy
`((w₁ * blaschke2Deriv a w₁) / z)⁻¹ + ((w₂ * blaschke2Deriv a w₂) / z)⁻¹ = 1`.

**Intuition:** The reciprocals of the log-derivatives at the two unimodular preimages of `z`
are exact positive transfer-operator weights summing identically to `1`.
-/
@[unconditional]
theorem blaschke2_vieta_jacobian_sum {a z w1 w2 : ℂ}
    (ha : Complex.normSq a < 1) (hz : Complex.normSq z = 1)
    (hsum : w1 + w2 = a - star a * z) (hprod : w1 * w2 = -z) (hne : w1 ≠ w2) :
    Complex.normSq w1 = 1 ∧
    Complex.normSq w2 = 1 ∧
    blaschke2 a w1 = z ∧
    blaschke2 a w2 = z ∧
    blaschke2Deriv a w1 = (w1 - w2) / (1 - star a * w1) ∧
    blaschke2Deriv a w2 = (w2 - w1) / (1 - star a * w2) ∧
    ((w1 * blaschke2Deriv a w1) / z)⁻¹ + ((w2 * blaschke2Deriv a w2) / z)⁻¹ = 1 := by
  have hq1 : w1 ^ 2 - (a - star a * z) * w1 - z = 0 := by
    rw [← hsum]; linear_combination -hprod
  have hq2 : w2 ^ 2 - (a - star a * z) * w2 - z = 0 := by
    rw [← hsum]; linear_combination -hprod
  have hden_ne_of_q : ∀ w : ℂ, w ^ 2 - (a - star a * z) * w - z = 0 → 1 - star a * w ≠ 0 := by
    intro w hq hd
    have hmul : w * (w - a) = z * (1 - star a * w) := by linear_combination hq
    rw [hd, mul_zero] at hmul
    rcases mul_eq_zero.mp hmul with hw0 | hwa
    · rw [hw0, mul_zero] at hd; simp at hd
    · have : w = a := sub_eq_zero.mp hwa
      rw [this] at hd
      have hns : Complex.normSq (star a * a) = 1 := by
        rw [(sub_eq_zero.mp hd).symm, Complex.normSq_one]
      rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj] at hns
      nlinarith [Complex.normSq_nonneg a]
  have hd1 : 1 - star a * w1 ≠ 0 := hden_ne_of_q w1 hq1
  have hd2 : 1 - star a * w2 ≠ 0 := hden_ne_of_q w2 hq2
  have hb1 : blaschke2 a w1 = z := by
    unfold blaschke2; rw [← mul_div_assoc, div_eq_iff hd1]; linear_combination hq1
  have hb2 : blaschke2 a w2 = z := by
    unfold blaschke2; rw [← mul_div_assoc, div_eq_iff hd2]; linear_combination hq2
  have hprod_ns : Complex.normSq w1 * Complex.normSq w2 = 1 := by
    have h := congrArg Complex.normSq hprod
    rw [Complex.normSq_mul, Complex.normSq_neg, hz] at h
    exact h
  have hno_lt1 : ∀ w : ℂ, 1 - star a * w ≠ 0 → blaschke2 a w = z → ¬ Complex.normSq w < 1 := by
    intro w hdw hbw hlt
    by_cases hw0 : w = 0
    · rw [hw0] at hbw; simp [blaschke2] at hbw; rw [← hbw, Complex.normSq_zero] at hz; norm_num at hz
    · have hwpos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
      have hlt_b := (blaschke2_interior_contraction ha hwpos hlt).2.2.2.2.2
      rw [hbw, hz] at hlt_b
      linarith
  have hw1_ge : 1 ≤ Complex.normSq w1 := not_lt.mp (hno_lt1 w1 hd1 hb1)
  have hw2_ge : 1 ≤ Complex.normSq w2 := not_lt.mp (hno_lt1 w2 hd2 hb2)
  have hw1_ns : Complex.normSq w1 = 1 := by nlinarith
  have hw2_ns : Complex.normSq w2 = 1 := by nlinarith
  have hz_ne : z ≠ 0 := by intro h; rw [h, Complex.normSq_zero] at hz; norm_num at hz
  have hw1_ne : w1 ≠ 0 := by intro h; rw [h, Complex.normSq_zero] at hw1_ns; norm_num at hw1_ns
  have hw2_ne : w2 ≠ 0 := by intro h; rw [h, Complex.normSq_zero] at hw2_ns; norm_num at hw2_ns
  have hdiff1 : w1 - w2 ≠ 0 := sub_ne_zero.mpr hne
  have hdiff2 : w2 - w1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hder1 : blaschke2Deriv a w1 = (w1 - w2) / (1 - star a * w1) := by
    have hm1 : w1 * (w1 - a) = z * (1 - star a * w1) := by linear_combination hq1
    unfold blaschke2Deriv
    have hnum : (2 * w1 - a) * (1 - star a * w1) + star a * (z * (1 - star a * w1)) =
        (w1 - w2) * (1 - star a * w1) := by
      linear_combination (1 - star a * w1) * hsum
    have hrearr : (2 * w1 - a) * (1 - star a * w1) + star a * w1 * (w1 - a) =
        (2 * w1 - a) * (1 - star a * w1) + star a * (z * (1 - star a * w1)) := by
      linear_combination star a * hm1
    rw [hrearr, hnum, pow_two]
    field_simp [hd1]
  have hder2 : blaschke2Deriv a w2 = (w2 - w1) / (1 - star a * w2) := by
    have hm2 : w2 * (w2 - a) = z * (1 - star a * w2) := by linear_combination hq2
    unfold blaschke2Deriv
    have hnum : (2 * w2 - a) * (1 - star a * w2) + star a * (z * (1 - star a * w2)) =
        (w2 - w1) * (1 - star a * w2) := by
      linear_combination (1 - star a * w2) * hsum
    have hrearr : (2 * w2 - a) * (1 - star a * w2) + star a * w2 * (w2 - a) =
        (2 * w2 - a) * (1 - star a * w2) + star a * (z * (1 - star a * w2)) := by
      linear_combination star a * hm2
    rw [hrearr, hnum, pow_two]
    field_simp [hd2]
  have hvsum : ((w1 * blaschke2Deriv a w1) / z)⁻¹ + ((w2 * blaschke2Deriv a w2) / z)⁻¹ = 1 := by
    rw [hder1, hder2]
    field_simp [hz_ne, hw1_ne, hw2_ne, hd1, hd2, hdiff1, hdiff2]
    have hz_eq : z = -(w1 * w2) := by rw [hprod]; ring
    rw [hz_eq]
    ring
  exact ⟨hw1_ns, hw2_ns, hb1, hb2, hder1, hder2, hvsum⟩

-- ## Section 2: Symmetric Degree-3 Blaschke Map & Poisson Dilation Bound

/-- Symmetric degree-3 Blaschke product with zeros at `0, r, -r` (for real `r ∈ [0, 1)`).
-/
noncomputable def blaschke3 (r : ℝ) (z : ℂ) : ℂ :=
  z * ((z - (r : ℂ)) / (1 - (r : ℂ) * z)) * ((z + (r : ℂ)) / (1 + (r : ℂ) * z))

/-- Exact algebraic derivative of `blaschke3 r z` with respect to `z`.
-/
noncomputable def blaschke3Deriv (r : ℝ) (z : ℂ) : ℂ :=
  ((3 * z ^ 2 - (r : ℂ) ^ 2) * (1 - (r : ℂ) ^ 2 * z ^ 2) +
    2 * (r : ℂ) ^ 2 * z ^ 2 * (z ^ 2 - (r : ℂ) ^ 2)) / (1 - (r : ℂ) ^ 2 * z ^ 2) ^ 2

private lemma real_normSq_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.normSq (r : ℂ) < 1 := by
  simp [Complex.normSq_apply]
  nlinarith

private lemma real_neg_normSq_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.normSq (-(r : ℂ)) < 1 := by
  rw [Complex.normSq_neg]
  exact real_normSq_lt_one hr0 hr1

/--
**Proved:** For `0 ≤ r < 1` and `|z|² = 1`, both denominators `1 - r z` and `1 + r z` are nonzero
and `|blaschke3 r z|² = 1`.

**Intuition:** Composing the origin factor with the symmetric antipodal Möbius pair at `±r`
preserves the unit circle `S¹`.
-/
@[unconditional]
theorem blaschke3_circle_invariant {r : ℝ} {z : ℂ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hz : Complex.normSq z = 1) :
    1 - (r : ℂ) * z ≠ 0 ∧ 1 + (r : ℂ) * z ≠ 0 ∧ Complex.normSq (blaschke3 r z) = 1 := by
  have ha : Complex.normSq (r : ℂ) < 1 := real_normSq_lt_one hr0 hr1
  have hna : Complex.normSq (-(r : ℂ)) < 1 := real_neg_normSq_lt_one hr0 hr1
  have hden1 : 1 - (r : ℂ) * z ≠ 0 := by
    have := blaschke2_denom_ne_zero_of_circle ha hz
    simpa [Complex.star_def] using this
  have hden2 : 1 + (r : ℂ) * z ≠ 0 := by
    have := blaschke2_denom_ne_zero_of_circle hna hz
    simpa [Complex.star_def, sub_neg_eq_add] using this
  have hgap1 := mobius_schwarz_pick_gap ha (le_of_eq hz)
  rw [hz, sub_self, mul_zero, zero_div] at hgap1
  have hm1 : Complex.normSq ((z - (r : ℂ)) / (1 - (r : ℂ) * z)) = 1 := by
    have : Complex.normSq ((z - (r : ℂ)) / (1 - star (r : ℂ) * z)) = 1 := by linarith
    simpa [Complex.star_def] using this
  have hgap2 := mobius_schwarz_pick_gap hna (le_of_eq hz)
  rw [hz, sub_self, mul_zero, zero_div] at hgap2
  have hm2 : Complex.normSq ((z + (r : ℂ)) / (1 + (r : ℂ) * z)) = 1 := by
    have : Complex.normSq ((z - -(r : ℂ)) / (1 - star (-(r : ℂ)) * z)) = 1 := by linarith
    simpa [Complex.star_def, sub_neg_eq_add] using this
  have hb3 : Complex.normSq (blaschke3 r z) = 1 := by
    rw [blaschke3, Complex.normSq_mul, Complex.normSq_mul, hz, hm1, hm2]
    norm_num
  exact ⟨hden1, hden2, hb3⟩

/--
**Proved:** For `0 ≤ r < 1` and `|z|² = 1`, `blaschke3 r z` satisfies the exact two-pole Poisson
dilation identity
`z * blaschke3Deriv r z / blaschke3 r z = 1 + (1 - r²) / |z - r|² + (1 - r²) / |z + r|²`
and the uniform expansion lower bound `1 < 1 + 2 * (1 - r²) / (1 + r²) ≤ 1 + (1 - r²)/|z - r|² + (1 - r²)/|z + r|²`.

**Intuition:** Both symmetric zeros contribute positive Poisson terms adding above `1`, giving a
uniformly expanding degree-3 circle covering map.
-/
@[unconditional]
theorem blaschke3_poisson_dilation {r : ℝ} {z : ℂ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hz : Complex.normSq z = 1) :
    z * blaschke3Deriv r z / blaschke3 r z =
      (1 : ℂ) +
        (((1 - r ^ 2) / Complex.normSq (z - (r : ℂ)) : ℝ) : ℂ) +
        (((1 - r ^ 2) / Complex.normSq (z + (r : ℂ)) : ℝ) : ℂ) ∧
    1 + 2 * (1 - r ^ 2) / (1 + r ^ 2) ≤
      1 + (1 - r ^ 2) / Complex.normSq (z - (r : ℂ)) +
        (1 - r ^ 2) / Complex.normSq (z + (r : ℂ)) ∧
    1 < 1 + 2 * (1 - r ^ 2) / (1 + r ^ 2) := by
  have ha : Complex.normSq (r : ℂ) < 1 := real_normSq_lt_one hr0 hr1
  have hna : Complex.normSq (-(r : ℂ)) < 1 := real_neg_normSq_lt_one hr0 hr1
  have hz_ne : z ≠ 0 := by intro h; rw [h, Complex.normSq_zero] at hz; norm_num at hz
  have hsub1 : z - (r : ℂ) ≠ 0 := sub_ne_zero_of_circle ha hz
  have hsub2 : z + (r : ℂ) ≠ 0 := by
    simpa [sub_neg_eq_add] using sub_ne_zero_of_circle hna hz
  have hns1_pos : 0 < Complex.normSq (z - (r : ℂ)) := Complex.normSq_pos.mpr hsub1
  have hns2_pos : 0 < Complex.normSq (z + (r : ℂ)) := Complex.normSq_pos.mpr hsub2
  have hden_prod : 1 - (r : ℂ) ^ 2 * z ^ 2 ≠ 0 := by
    have ⟨hd1, hd2, _⟩ := blaschke3_circle_invariant hr0 hr1 hz
    have hfac : 1 - (r : ℂ) ^ 2 * z ^ 2 = (1 - (r : ℂ) * z) * (1 + (r : ℂ) * z) := by ring
    rw [hfac]; exact mul_ne_zero hd1 hd2
  have hzz : z * star z = 1 := complex_mul_star_self_of_normSq_one hz
  have hns1_c : ((Complex.normSq (z - (r : ℂ)) : ℝ) : ℂ) = (z - (r : ℂ)) * (star z - (r : ℂ)) := by
    have hst : star (z - (r : ℂ)) = star z - (r : ℂ) := by simp
    rw [← hst, Complex.star_def, Complex.mul_conj]
  have hns2_c : ((Complex.normSq (z + (r : ℂ)) : ℝ) : ℂ) = (z + (r : ℂ)) * (star z + (r : ℂ)) := by
    have hst : star (z + (r : ℂ)) = star z + (r : ℂ) := by simp
    rw [← hst, Complex.star_def, Complex.mul_conj]
  have h1_fac : 1 - (r : ℂ) ^ 2 * z ^ 2 = z ^ 2 * ((star z - (r : ℂ)) * (star z + (r : ℂ))) := by
    calc 1 - (r : ℂ) ^ 2 * z ^ 2
        = (z * star z) ^ 2 - (r : ℂ) ^ 2 * z ^ 2 := by rw [hzz, one_pow]
      _ = z ^ 2 * ((star z - (r : ℂ)) * (star z + (r : ℂ))) := by ring
  have hst1_ne : star z - (r : ℂ) ≠ 0 := by
    intro h; rw [h, zero_mul, mul_zero] at h1_fac; exact hden_prod h1_fac
  have hst2_ne : star z + (r : ℂ) ≠ 0 := by
    intro h; rw [h, mul_zero, mul_zero] at h1_fac; exact hden_prod h1_fac
  have hpoisson :
      z * blaschke3Deriv r z / blaschke3 r z =
        (1 : ℂ) +
          (((1 - r ^ 2) / Complex.normSq (z - (r : ℂ)) : ℝ) : ℂ) +
          (((1 - r ^ 2) / Complex.normSq (z + (r : ℂ)) : ℝ) : ℂ) := by
    have hb3_eq : blaschke3 r z = z * ((z - (r : ℂ)) * (z + (r : ℂ))) / (1 - (r : ℂ) ^ 2 * z ^ 2) := by
      have ⟨hd1, hd2, _⟩ := blaschke3_circle_invariant hr0 hr1 hz
      unfold blaschke3
      have hfac : 1 - (r : ℂ) ^ 2 * z ^ 2 = (1 - (r : ℂ) * z) * (1 + (r : ℂ) * z) := by ring
      rw [hfac]
      field_simp [hd1, hd2]
    rw [hb3_eq]
    unfold blaschke3Deriv
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    rw [hns1_c, hns2_c, h1_fac]
    field_simp [hz_ne, hsub1, hsub2, hst1_ne, hst2_ne]
    linear_combination 2 * (z * star z + (r : ℂ) ^ 2) * hzz
  have hsum_ns : Complex.normSq (z - (r : ℂ)) + Complex.normSq (z + (r : ℂ)) = 2 * (1 + r ^ 2) := by
    have hpar : Complex.normSq (z - (r : ℂ)) + Complex.normSq (z + (r : ℂ)) =
        2 * (Complex.normSq z + Complex.normSq (r : ℂ)) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hpar, hz]
    simp [Complex.normSq_apply, pow_two]
  have hprod_ns_le : Complex.normSq (z - (r : ℂ)) * Complex.normSq (z + (r : ℂ)) ≤ (1 + r ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (Complex.normSq (z - (r : ℂ)) - Complex.normSq (z + (r : ℂ)))]
  have hlow_sum :
      2 * (1 - r ^ 2) / (1 + r ^ 2) ≤
        (1 - r ^ 2) / Complex.normSq (z - (r : ℂ)) +
          (1 - r ^ 2) / Complex.normSq (z + (r : ℂ)) := by
    have h1r2_pos : 0 < 1 + r ^ 2 := by nlinarith
    have hnum_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
    have hcomb :
        (1 - r ^ 2) / Complex.normSq (z - (r : ℂ)) +
          (1 - r ^ 2) / Complex.normSq (z + (r : ℂ)) =
        (1 - r ^ 2) * (2 * (1 + r ^ 2)) /
          (Complex.normSq (z - (r : ℂ)) * Complex.normSq (z + (r : ℂ))) := by
      field_simp [ne_of_gt hns1_pos, ne_of_gt hns2_pos]
      linear_combination (1 - r ^ 2) * hsum_ns
    rw [hcomb]
    have hlhs_rw : 2 * (1 - r ^ 2) / (1 + r ^ 2) =
        (1 - r ^ 2) * (2 * (1 + r ^ 2)) / (1 + r ^ 2) ^ 2 := by
      field_simp [ne_of_gt h1r2_pos]
    rw [hlhs_rw]
    exact div_le_div_of_nonneg_left (by nlinarith) (mul_pos hns1_pos hns2_pos) hprod_ns_le
  have hgt_one : 1 < 1 + 2 * (1 - r ^ 2) / (1 + r ^ 2) := by
    have : 0 < 2 * (1 - r ^ 2) / (1 + r ^ 2) := div_pos (by nlinarith) (by nlinarith)
    linarith
  exact ⟨hpoisson, by linarith, hgt_one⟩

-- ## Section 3: Exact Jensen Entropy Closed Forms & Strict Deficit

/-- Exact degree-2 Jensen entropy closed form `h(r) = log(1 + √(1 - r²))`.
-/
noncomputable def jensenH2 (r : ℝ) : ℝ :=
  Real.log (1 + Real.sqrt (1 - r ^ 2))

/-- Exact symmetric degree-3 Jensen entropy closed form
`h₃(r) = log((3 - r⁴ + √((1 - r⁴)(9 - r⁴))) / 2)`.
-/
noncomputable def jensenH3 (r : ℝ) : ℝ :=
  Real.log ((3 - r ^ 4 + Real.sqrt ((1 - r ^ 4) * (9 - r ^ 4))) / 2)

/--
**Proved:** For `0 < r < 1`, `c₁ = (1 - √(1 - r²)) / r` and `c₂ = (1 + √(1 - r²)) / r` solve
`-r c² + 2 c - r = 0` (and hence `blaschke2Deriv r c = 0`), satisfy `c₁ * c₂ = 1`,
`0 < c₁ < 1 < c₂`, and `r * c₂ = 1 + √(1 - r²)`.

**Intuition:** The degree-2 critical points form a reciprocal real pair straddling `S¹`, and the
outer critical point determines the exact Jensen entropy factor `r c₂ = 1 + √(1 - r²)`.
-/
@[unconditional]
theorem deg2_critical_points {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let c1 := (1 - Real.sqrt (1 - r ^ 2)) / r
    let c2 := (1 + Real.sqrt (1 - r ^ 2)) / r
    (-r * c1 ^ 2 + 2 * c1 - r = 0 ∧
      -r * c2 ^ 2 + 2 * c2 - r = 0 ∧
      c1 * c2 = 1 ∧
      0 < c1 ∧ c1 < 1 ∧ 1 < c2 ∧
      r * c2 = 1 + Real.sqrt (1 - r ^ 2) ∧
      blaschke2Deriv (r : ℂ) (c2 : ℂ) = 0) := by
  intro c1 c2
  set s := Real.sqrt (1 - r ^ 2) with hs_def
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hs_sq : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (le_of_lt h1r2_pos)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1r2_pos
  have hs_lt : s < 1 := by
    have : Real.sqrt (1 - r ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt h1r2_pos) (by nlinarith)
    simpa using this
  have hq1 : -r * c1 ^ 2 + 2 * c1 - r = 0 := by
    dsimp only [c1]
    field_simp [ne_of_gt hr0]
    nlinarith [hs_sq]
  have hq2 : -r * c2 ^ 2 + 2 * c2 - r = 0 := by
    dsimp only [c2]
    field_simp [ne_of_gt hr0]
    nlinarith [hs_sq]
  have hprod : c1 * c2 = 1 := by
    dsimp only [c1, c2]
    field_simp [ne_of_gt hr0]
    nlinarith [hs_sq]
  have hc1_pos : 0 < c1 := div_pos (by linarith) hr0
  have hc2_gt : 1 < c2 := by
    dsimp only [c2]
    rw [one_lt_div hr0]
    linarith
  have hc1_lt : c1 < 1 := by nlinarith
  have hrc2 : r * c2 = 1 + s := by
    dsimp only [c2]
    rw [hs_def]
    field_simp [ne_of_gt hr0]
  have hder2 : blaschke2Deriv (r : ℂ) (c2 : ℂ) = 0 := by
    unfold blaschke2Deriv
    have hnum_r : (2 * c2 - r) * (1 - r * c2) + r * c2 * (c2 - r) = 0 := by
      linear_combination hq2
    have hnum_c :
        (2 * (c2 : ℂ) - star (r : ℂ)) * (1 - star (r : ℂ) * (c2 : ℂ)) +
          star (r : ℂ) * (c2 : ℂ) * ((c2 : ℂ) - star (r : ℂ)) = 0 := by
      simp
      exact_mod_cast hnum_r
    have hnum_c' :
        (2 * (c2 : ℂ) - (r : ℂ)) * (1 - star (r : ℂ) * (c2 : ℂ)) +
          star (r : ℂ) * (c2 : ℂ) * ((c2 : ℂ) - (r : ℂ)) = 0 := by
      simpa [Complex.star_def] using hnum_c
    rw [hnum_c', zero_div]
  exact ⟨hq1, hq2, hprod, hc1_pos, hc1_lt, hc2_gt, hrc2, hder2⟩

/--
**Proved:** `jensenH2 0 = log 2`, and for every `0 < r < 1`,
`0 < jensenH2 r < log 2` and `0 < log 2 - jensenH2 r`.

**Intuition:** Displacing the nonzero zero from `0` to `r ∈ (0, 1)` strictly depresses the
degree-2 Jensen entropy below the uniform value `log 2` while keeping it strictly positive.
-/
@[unconditional]
theorem deg2_entropy_strict_deficit {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    jensenH2 0 = Real.log 2 ∧
    0 < jensenH2 r ∧
    jensenH2 r < Real.log 2 ∧
    0 < Real.log 2 - jensenH2 r := by
  have h0 : jensenH2 0 = Real.log 2 := by
    unfold jensenH2; norm_num
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hs_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1r2_pos
  have hs_lt : Real.sqrt (1 - r ^ 2) < 1 := by
    have : Real.sqrt (1 - r ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt h1r2_pos) (by nlinarith)
    simpa using this
  have hpos : 0 < jensenH2 r := Real.log_pos (by linarith)
  have hlt : jensenH2 r < Real.log 2 := Real.log_lt_log (by linarith) (by linarith)
  exact ⟨h0, hpos, hlt, by linarith⟩

/--
**Proved:** For `0 < r < 1`, `u₂ = (3 - r⁴ + √((1 - r⁴)(9 - r⁴))) / (2 r²)` solves
`r² u² - (3 - r⁴) u + r² = 0`, satisfies `1 < u₂`, `r² u₂ = (3 - r⁴ + √((1 - r⁴)(9 - r⁴))) / 2`,
and `blaschke3Deriv r √u₂ = 0`; moreover `jensenH3 0 = log 3`, `0 < jensenH3 r`,
`jensenH3 r < log 3`, and `0 < log 3 - jensenH3 r`.

**Intuition:** The symmetric degree-3 Blaschke family exhibits the same strict entropy deficit
below `log 3` governed by its outer critical pair `±√u₂`.
-/
@[unconditional]
theorem deg3_sym_outer_root_and_entropy {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let u2 := (3 - r ^ 4 + Real.sqrt ((1 - r ^ 4) * (9 - r ^ 4))) / (2 * r ^ 2)
    r ^ 2 * u2 ^ 2 - (3 - r ^ 4) * u2 + r ^ 2 = 0 ∧
    1 < u2 ∧
    r ^ 2 * u2 = (3 - r ^ 4 + Real.sqrt ((1 - r ^ 4) * (9 - r ^ 4))) / 2 ∧
    blaschke3Deriv r ((Real.sqrt u2 : ℝ) : ℂ) = 0 ∧
    jensenH3 0 = Real.log 3 ∧
    0 < jensenH3 r ∧
    jensenH3 r < Real.log 3 ∧
    0 < Real.log 3 - jensenH3 r := by
  intro u2
  have hr4_pos : 0 < r ^ 4 := by positivity
  have hr4_lt : r ^ 4 < 1 := by
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    have hr2_pos : 0 < r ^ 2 := by positivity
    nlinarith
  have hdisc_pos : 0 < (1 - r ^ 4) * (9 - r ^ 4) := mul_pos (by linarith) (by linarith)
  set d := Real.sqrt ((1 - r ^ 4) * (9 - r ^ 4)) with hd_def
  have hd_sq : d ^ 2 = (1 - r ^ 4) * (9 - r ^ 4) := Real.sq_sqrt (le_of_lt hdisc_pos)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc_pos
  have hd_lt : d < 3 := by
    have hlt9 : (1 - r ^ 4) * (9 - r ^ 4) < 9 := by nlinarith
    have hsq9 : Real.sqrt ((1 - r ^ 4) * (9 - r ^ 4)) < Real.sqrt 9 :=
      Real.sqrt_lt_sqrt (le_of_lt hdisc_pos) hlt9
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      have : (9 : ℝ) = 3 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    linarith
  have hr2_pos : 0 < r ^ 2 := by positivity
  have hquad : r ^ 2 * u2 ^ 2 - (3 - r ^ 4) * u2 + r ^ 2 = 0 := by
    dsimp only [u2]
    field_simp [ne_of_gt hr2_pos]
    nlinarith [hd_sq]
  have hu2_gt : 1 < u2 := by
    dsimp only [u2]
    rw [one_lt_div (by positivity : 0 < 2 * r ^ 2)]
    have : 0 < (1 - r ^ 2) * (3 + r ^ 2) := mul_pos (by nlinarith) (by nlinarith)
    nlinarith
  have hr2u2 : r ^ 2 * u2 = (3 - r ^ 4 + d) / 2 := by
    dsimp only [u2]
    rw [hd_def]
    field_simp [ne_of_gt hr2_pos]
  have hder3 : blaschke3Deriv r ((Real.sqrt u2 : ℝ) : ℂ) = 0 := by
    unfold blaschke3Deriv
    have hsu_sq : Real.sqrt u2 ^ 2 = u2 := Real.sq_sqrt (by linarith)
    have hnum_r : (3 * u2 - r ^ 2) * (1 - r ^ 2 * u2) + 2 * r ^ 2 * u2 * (u2 - r ^ 2) = 0 := by
      linear_combination -hquad
    have hnum_c :
        (3 * ((Real.sqrt u2 : ℝ) : ℂ) ^ 2 - (r : ℂ) ^ 2) *
            (1 - (r : ℂ) ^ 2 * ((Real.sqrt u2 : ℝ) : ℂ) ^ 2) +
          2 * (r : ℂ) ^ 2 * ((Real.sqrt u2 : ℝ) : ℂ) ^ 2 *
            (((Real.sqrt u2 : ℝ) : ℂ) ^ 2 - (r : ℂ) ^ 2) = 0 := by
      have hsu_c : ((Real.sqrt u2 : ℝ) : ℂ) ^ 2 = (u2 : ℂ) := by exact_mod_cast hsu_sq
      rw [hsu_c]
      exact_mod_cast hnum_r
    rw [hnum_c, zero_div]
  have h0 : jensenH3 0 = Real.log 3 := by
    unfold jensenH3
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      have : (9 : ℝ) = 3 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    norm_num [h9]
  have harg_gt1 : 1 < (3 - r ^ 4 + d) / 2 := by linarith
  have harg_lt3 : (3 - r ^ 4 + d) / 2 < 3 := by linarith
  have hpos : 0 < jensenH3 r := Real.log_pos harg_gt1
  have hlt : jensenH3 r < Real.log 3 := Real.log_lt_log (by linarith) harg_lt3
  exact ⟨hquad, hu2_gt, hr2u2, hder3, h0, hpos, hlt, by linarith⟩

-- ## Section 4: Negative Control — Cantor-Tearing Boundary Sink

/-- Circle-preserving degree-2 rational map with no zero at the origin: `((2 z + 1) / (z + 2))²`.
-/
noncomputable def cantorSink (z : ℂ) : ℂ :=
  ((2 * z + 1) / (z + 2)) ^ 2

/-- Exact algebraic derivative of `cantorSink z`.
-/
noncomputable def cantorSinkDeriv (z : ℂ) : ℂ :=
  6 * (2 * z + 1) / (z + 2) ^ 3

/--
**Proved:** `cantorSink` maps `S¹ → S¹` (`z + 2 ≠ 0` and `|cantorSink z|² = 1`), does not fix `0`
(`cantorSink 0 = 1/4 ≠ 0`), fixes `1` with contracting derivative `cantorSinkDeriv 1 = 2/3`
(strictly below `1`, contrasting the uniform expansion `2 / (1 + r) > 1` of `blaschke2`), and
sends `-1 ↦ 1` with `cantorSinkDeriv (-1) = -6`.

**Intuition:** Dropping the fixed interior zero destroys uniform circle expansion and admits an
attracting boundary sink on `S¹` even for a degree-2 circle-preserving rational map.
-/
@[unconditional]
theorem cantor_sink_negative_control {z : ℂ} (hz : Complex.normSq z = 1) :
    z + 2 ≠ 0 ∧
    Complex.normSq (cantorSink z) = 1 ∧
    cantorSink 0 = (1 : ℂ) / 4 ∧
    cantorSink 0 ≠ 0 ∧
    cantorSink 1 = 1 ∧
    cantorSinkDeriv 1 = (2 : ℂ) / 3 ∧
    (2 / 3 : ℝ) < 1 ∧
    cantorSink (-1) = 1 ∧
    cantorSinkDeriv (-1) = -6 := by
  have ha : Complex.normSq (-(1 / 2 : ℂ)) < 1 := by
    simp [Complex.normSq_apply]; norm_num
  have hden_raw := blaschke2_denom_ne_zero_of_circle ha hz
  have hden : z + 2 ≠ 0 := by
    intro h
    apply hden_raw
    have hz_eq : z = -2 := by linear_combination h
    rw [hz_eq]
    norm_num [Complex.star_def]
  have hgap := mobius_schwarz_pick_gap ha (le_of_eq hz)
  rw [hz, sub_self, mul_zero, zero_div] at hgap
  have hm : Complex.normSq ((z - -(1 / 2 : ℂ)) / (1 - star (-(1 / 2 : ℂ)) * z)) = 1 := by linarith
  have hm_eq : (z - -(1 / 2 : ℂ)) / (1 - star (-(1 / 2 : ℂ)) * z) = (2 * z + 1) / (z + 2) := by
    have hden' : (1 : ℂ) + (1 / 2 : ℂ) * z ≠ 0 := by
      simpa [Complex.star_def, sub_neg_eq_add] using hden_raw
    have hden2 : (2 : ℂ) + z ≠ 0 := by rwa [add_comm]
    simp only [Complex.star_def, map_neg, map_div₀, map_one, map_ofNat]
    field_simp [hden, hden2, hden']
    ring
  rw [hm_eq] at hm
  have hc_ns : Complex.normSq (cantorSink z) = 1 := by
    rw [cantorSink, pow_two, Complex.normSq_mul, hm, one_mul]
  have h0 : cantorSink 0 = (1 : ℂ) / 4 := by norm_num [cantorSink]
  have h0_ne : cantorSink 0 ≠ 0 := by rw [h0]; norm_num
  have h1 : cantorSink 1 = 1 := by norm_num [cantorSink]
  have hd1 : cantorSinkDeriv 1 = (2 : ℂ) / 3 := by norm_num [cantorSinkDeriv]
  have hm1 : cantorSink (-1) = 1 := by norm_num [cantorSink]
  have hdm1 : cantorSinkDeriv (-1) = -6 := by norm_num [cantorSinkDeriv]
  exact ⟨hden, hc_ns, h0, h0_ne, h1, hd1, by norm_num, hm1, hdm1⟩

-- ## Section 5: Directional Hyperbolic Clock Law & Degree-2 Uniqueness

/-- Hyperbolic Poincaré radius `r(ρ) = (e^ρ - 1) / (e^ρ + 1) = tanh(ρ / 2)`.
-/
noncomputable def rOfRho (ρ : ℝ) : ℝ :=
  (Real.exp ρ - 1) / (Real.exp ρ + 1)

/-- Generalized directional Poisson dilation factor of degree `k + 1` at radius `q` and cosine `s`:
`1 + k (1 - q²) / (1 - 2 q s + q²)`.
-/
noncomputable def bSpeedK (k : ℕ) (q s : ℝ) : ℝ :=
  1 + (k : ℝ) * (1 - q ^ 2) / (1 - 2 * q * s + q ^ 2)

private lemma rOfRho_mem_Ioo (ρ : ℝ) : -1 < rOfRho ρ ∧ rOfRho ρ < 1 := by
  have he : 0 < Real.exp ρ := Real.exp_pos ρ
  have hd : 0 < Real.exp ρ + 1 := by linarith
  constructor
  · rw [rOfRho, lt_div_iff₀ hd]; linarith
  · rw [rOfRho, div_lt_iff₀ hd]; linarith

private lemma one_sub_div_one_add_rOfRho (ρ : ℝ) :
    (1 - rOfRho ρ) / (1 + rOfRho ρ) = Real.exp (-ρ) := by
  have he : 0 < Real.exp ρ := Real.exp_pos ρ
  have hd : Real.exp ρ + 1 ≠ 0 := by linarith
  rw [rOfRho, Real.exp_neg]
  field_simp [hd, he.ne']
  ring

private lemma bSpeedK_neg_one (k : ℕ) {q : ℝ} (hq : 1 + q ≠ 0) :
    bSpeedK k q (-1) = (((k : ℝ) + 1) - ((k : ℝ) - 1) * q) / (1 + q) := by
  have hden : 1 - 2 * q * (-1) + q ^ 2 = (1 + q) ^ 2 := by ring
  rw [bSpeedK, hden]
  field_simp [hq]
  ring

private lemma bSpeedK_one (k : ℕ) {q : ℝ} (hq : 1 - q ≠ 0) :
    bSpeedK k q 1 = (((k : ℝ) + 1) + ((k : ℝ) - 1) * q) / (1 - q) := by
  have hden : 1 - 2 * q * 1 + q ^ 2 = (1 - q) ^ 2 := by ring
  rw [bSpeedK, hden]
  field_simp [hq]
  ring

private lemma bSpeedK_ratio (k : ℕ) {q : ℝ} (hpos : 1 + q ≠ 0) (hneg : 1 - q ≠ 0) :
    bSpeedK k q (-1) / bSpeedK k q 1 =
      ((1 - q) * (((k : ℝ) + 1) - ((k : ℝ) - 1) * q)) /
        ((1 + q) * (((k : ℝ) + 1) + ((k : ℝ) - 1) * q)) := by
  rw [bSpeedK_neg_one k hpos, bSpeedK_one k hneg]
  have hplus_ne : (((k : ℝ) + 1) + ((k : ℝ) - 1) * q) ≠ 0 →
      ((((k : ℝ) + 1) - ((k : ℝ) - 1) * q) / (1 + q)) /
        ((((k : ℝ) + 1) + ((k : ℝ) - 1) * q) / (1 - q)) =
        ((1 - q) * (((k : ℝ) + 1) - ((k : ℝ) - 1) * q)) /
          ((1 + q) * (((k : ℝ) + 1) + ((k : ℝ) - 1) * q)) := by
    intro hp
    field_simp [hpos, hneg, hp]
  by_cases hp : (((k : ℝ) + 1) + ((k : ℝ) - 1) * q) = 0
  · simp [hp]
  · exact hplus_ne hp

private lemma bSpeedK_one_ratio {q : ℝ} (hpos : 1 + q ≠ 0) (hneg : 1 - q ≠ 0) :
    bSpeedK 1 q (-1) / bSpeedK 1 q 1 = (1 - q) / (1 + q) := by
  rw [bSpeedK_ratio 1 hpos hneg]
  norm_num
  field_simp [hpos]

private lemma bSpeedK_denom_pos (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < ((k : ℝ) + 1) + ((k : ℝ) - 1) * q := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/--
**Proved:** For every `ρ : ℝ`, setting `r = rOfRho ρ = (e^ρ - 1) / (e^ρ + 1)`, we have
`-1 < r < 1`, `(1 - r) / (1 + r) = e^(-ρ)`, `bSpeedK 1 r (-1) / bSpeedK 1 r 1 = e^(-ρ)`,
and `-log (bSpeedK 1 r (-1) / bSpeedK 1 r 1) = ρ`.

**Intuition:** Evaluating the degree-2 Poisson speed at antipodal directions `s = ±1`
recovers the hyperbolic rapidity `ρ` exactly with zero distortion.
-/
@[unconditional]
theorem directional_hyperbolic_clock_law (ρ : ℝ) :
    let r := rOfRho ρ
    (-1 < r ∧ r < 1) ∧
    (1 - r) / (1 + r) = Real.exp (-ρ) ∧
    bSpeedK 1 r (-1) / bSpeedK 1 r 1 = Real.exp (-ρ) ∧
    -Real.log (bSpeedK 1 r (-1) / bSpeedK 1 r 1) = ρ := by
  intro r
  have hmem : -1 < r ∧ r < 1 := rOfRho_mem_Ioo ρ
  have hpos : 1 + r ≠ 0 := by linarith
  have hneg : 1 - r ≠ 0 := by linarith
  have hmob : (1 - r) / (1 + r) = Real.exp (-ρ) := one_sub_div_one_add_rOfRho ρ
  have hrat : bSpeedK 1 r (-1) / bSpeedK 1 r 1 = Real.exp (-ρ) := by
    rw [bSpeedK_one_ratio hpos hneg, hmob]
  have hlog : -Real.log (bSpeedK 1 r (-1) / bSpeedK 1 r 1) = ρ := by
    rw [hrat, Real.log_exp, neg_neg]
  exact ⟨hmem, hmob, hrat, hlog⟩

/--
**Proved:** For every `k : ℕ` with `2 ≤ k` and every `q : ℝ` with `0 < q < 1`,
`bSpeedK k q (-1) / bSpeedK k q 1 - (1 - q) / (1 + q)` equals
`-(2 q (k - 1) (1 - q)) / ((1 + q) ((k + 1) + (k - 1) q))`, and consequently
`bSpeedK k q (-1) / bSpeedK k q 1 < (1 - q) / (1 + q)` (hence strictly unequal).

**Intuition:** Adding extra off-centre zeros (`k ≥ 2`) systematically depresses the
antipodal speed ratio below the hyperbolic Möbius law `(1 - q) / (1 + q)`.
-/
@[unconditional]
theorem degree2_uniqueness_directional_ratio (k : ℕ) (hk : 2 ≤ k) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    bSpeedK k q (-1) / bSpeedK k q 1 - (1 - q) / (1 + q) =
      -(2 * q * ((k : ℝ) - 1) * (1 - q)) /
        ((1 + q) * (((k : ℝ) + 1) + ((k : ℝ) - 1) * q)) ∧
    bSpeedK k q (-1) / bSpeedK k q 1 < (1 - q) / (1 + q) ∧
    bSpeedK k q (-1) / bSpeedK k q 1 ≠ (1 - q) / (1 + q) := by
  have hpos : 0 < 1 + q := by linarith
  have hneg : 0 < 1 - q := by linarith
  have hden : 0 < ((k : ℝ) + 1) + ((k : ℝ) - 1) * q := bSpeedK_denom_pos k hq0 hq1
  have hdiff :
      bSpeedK k q (-1) / bSpeedK k q 1 - (1 - q) / (1 + q) =
        -(2 * q * ((k : ℝ) - 1) * (1 - q)) /
          ((1 + q) * (((k : ℝ) + 1) + ((k : ℝ) - 1) * q)) := by
    rw [bSpeedK_ratio k hpos.ne' hneg.ne']
    rw [div_sub_div _ _ (mul_ne_zero hpos.ne' hden.ne') hpos.ne']
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hpos.ne' hden.ne') hpos.ne')
      (mul_ne_zero hpos.ne' hden.ne')]
    ring
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnum_pos : 0 < 2 * q * ((k : ℝ) - 1) * (1 - q) := by
    have hk1 : 0 < (k : ℝ) - 1 := by linarith
    positivity
  have hden_pos : 0 < (1 + q) * (((k : ℝ) + 1) + ((k : ℝ) - 1) * q) :=
    mul_pos hpos hden
  have hdiff_neg : bSpeedK k q (-1) / bSpeedK k q 1 - (1 - q) / (1 + q) < 0 := by
    rw [hdiff, neg_div]
    exact neg_lt_zero.mpr (div_pos hnum_pos hden_pos)
  have hlt : bSpeedK k q (-1) / bSpeedK k q 1 < (1 - q) / (1 + q) :=
    sub_neg.mp hdiff_neg
  exact ⟨hdiff, hlt, hlt.ne⟩

/--
**Proved:** For any `q : ℝ` with `0 < q < 1` and any `k : ℕ`,
`bSpeedK k q (-1) / bSpeedK k q 1 = (1 - q) / (1 + q)` holds if and only if `k = 1`.

**Intuition:** Both the trivial constant case `k = 0` (ratio `1`) and all higher degrees
`k ≥ 2` fail the directional Möbius law; only `k = 1` passes.
-/
@[unconditional]
theorem bSpeedK_ratio_eq_mobius_iff (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    bSpeedK k q (-1) / bSpeedK k q 1 = (1 - q) / (1 + q) ↔ k = 1 := by
  constructor
  · intro h
    match k with
    | 0 =>
      have hpos : 1 + q ≠ 0 := by linarith
      have h0 : bSpeedK 0 q (-1) / bSpeedK 0 q 1 = 1 := by simp [bSpeedK]
      rw [h0] at h
      have hmul : 1 + q = 1 - q := by
        have := (eq_div_iff hpos).mp h
        linarith
      linarith
    | 1 => rfl
    | k + 2 =>
      exact absurd h (degree2_uniqueness_directional_ratio (k + 2) (by omega) hq0 hq1).2.2
  · rintro rfl
    exact bSpeedK_one_ratio (by linarith) (by linarith)

/--
**Proved:** At `q = 1 / 2`, the ratio `bSpeedK k (1 / 2) (-1) / bSpeedK k (1 / 2) 1` equals
`1 / 3` (`k = 1`), `5 / 21` (`k = 2`), `1 / 5` (`k = 3`), `7 / 39` (`k = 4`), and `1 / 6`
(`k = 5`), with `1 / 6 ≠ 2 / 11`.

**Intuition:** Explicit rational spot checks witness strict monotone depression below `1 / 3`
and certify the exact `k = 5` value `1 / 6`.
-/
@[unconditional]
theorem bSpeedK_ratio_at_half_samples :
    bSpeedK 1 (1 / 2) (-1) / bSpeedK 1 (1 / 2) 1 = 1 / 3 ∧
    bSpeedK 2 (1 / 2) (-1) / bSpeedK 2 (1 / 2) 1 = 5 / 21 ∧
    bSpeedK 3 (1 / 2) (-1) / bSpeedK 3 (1 / 2) 1 = 1 / 5 ∧
    bSpeedK 4 (1 / 2) (-1) / bSpeedK 4 (1 / 2) 1 = 7 / 39 ∧
    bSpeedK 5 (1 / 2) (-1) / bSpeedK 5 (1 / 2) 1 = 1 / 6 ∧
    bSpeedK 5 (1 / 2) (-1) / bSpeedK 5 (1 / 2) 1 ≠ 2 / 11 := by
  have h1 : bSpeedK 1 (1 / 2) (-1) / bSpeedK 1 (1 / 2) 1 = 1 / 3 := by
    norm_num [bSpeedK]
  have h2 : bSpeedK 2 (1 / 2) (-1) / bSpeedK 2 (1 / 2) 1 = 5 / 21 := by
    norm_num [bSpeedK]
  have h3 : bSpeedK 3 (1 / 2) (-1) / bSpeedK 3 (1 / 2) 1 = 1 / 5 := by
    norm_num [bSpeedK]
  have h4 : bSpeedK 4 (1 / 2) (-1) / bSpeedK 4 (1 / 2) 1 = 7 / 39 := by
    norm_num [bSpeedK]
  have h5 : bSpeedK 5 (1 / 2) (-1) / bSpeedK 5 (1 / 2) 1 = 1 / 6 := by
    norm_num [bSpeedK]
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [h5]
  norm_num

-- ## Section 6: Headline Theorem

/--
**Proved:** Bundles the unconditional degree-2 and symmetric degree-3 Blaschke circle invariance,
interior contraction, exact Poisson dilation identities and uniform expansion bounds, Vieta
preimage transfer-operator conservation, Jensen entropy closed forms and strict deficits, the
Cantor-tearing boundary-sink negative control, the directional hyperbolic clock law with the
rigidity equivalence `bSpeedK k q (-1) / bSpeedK k q 1 = (1 - q) / (1 + q) ↔ k = 1`, and exact
rational checks at `q = 1 / 2`.

**Intuition:** Assembles the complete inviolate-circle Blaschke geometry and contrasts it with
both a boundary-sink counterexample and higher-degree Poisson speed distortions.
-/
@[unconditional]
theorem blaschke_inviolate_circle_and_hyperbolic_clock_headline
    {a z u w1 w2 : ℂ} {r ρ q : ℝ} {k : ℕ}
    (ha : Complex.normSq a < 1) (hz : Complex.normSq z = 1) (hu : Complex.normSq u = 1)
    (hsum : w1 + w2 = a - star a * z) (hprod : w1 * w2 = -z) (hne : w1 ≠ w2)
    (hr0 : 0 < r) (hr1 : r < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    Complex.normSq (blaschke2 a z) = 1 ∧
    Complex.normSq (u * blaschke2 a z) = 1 ∧
    blaschke2 a 0 = 0 ∧
    blaschke2Deriv a 0 = -a ∧
    (∀ z' : ℂ, 0 < Complex.normSq z' → Complex.normSq z' < 1 →
      Complex.normSq (blaschke2 a z') < Complex.normSq z') ∧
    z * blaschke2Deriv a z / blaschke2 a z =
      (1 : ℂ) + (((1 - Complex.normSq a) / Complex.normSq (z - a) : ℝ) : ℂ) ∧
    1 < 2 / (1 + Real.sqrt (Complex.normSq a)) ∧
    ((w1 * blaschke2Deriv a w1) / z)⁻¹ + ((w2 * blaschke2Deriv a w2) / z)⁻¹ = 1 ∧
    Complex.normSq (blaschke3 r z) = 1 ∧
    z * blaschke3Deriv r z / blaschke3 r z =
      (1 : ℂ) +
        (((1 - r ^ 2) / Complex.normSq (z - (r : ℂ)) : ℝ) : ℂ) +
        (((1 - r ^ 2) / Complex.normSq (z + (r : ℂ)) : ℝ) : ℂ) ∧
    1 < 1 + 2 * (1 - r ^ 2) / (1 + r ^ 2) ∧
    jensenH2 0 = Real.log 2 ∧ 0 < jensenH2 r ∧ jensenH2 r < Real.log 2 ∧
    jensenH3 0 = Real.log 3 ∧ 0 < jensenH3 r ∧ jensenH3 r < Real.log 3 ∧
    Complex.normSq (cantorSink z) = 1 ∧
    cantorSink 0 = (1 : ℂ) / 4 ∧
    cantorSink 1 = 1 ∧ cantorSinkDeriv 1 = (2 : ℂ) / 3 ∧
    cantorSink (-1) = 1 ∧ cantorSinkDeriv (-1) = -6 ∧
    bSpeedK 1 (rOfRho ρ) (-1) / bSpeedK 1 (rOfRho ρ) 1 = Real.exp (-ρ) ∧
    -Real.log (bSpeedK 1 (rOfRho ρ) (-1) / bSpeedK 1 (rOfRho ρ) 1) = ρ ∧
    (bSpeedK k q (-1) / bSpeedK k q 1 = (1 - q) / (1 + q) ↔ k = 1) ∧
    bSpeedK 1 (1 / 2) (-1) / bSpeedK 1 (1 / 2) 1 = 1 / 3 ∧
    bSpeedK 2 (1 / 2) (-1) / bSpeedK 2 (1 / 2) 1 = 5 / 21 ∧
    bSpeedK 3 (1 / 2) (-1) / bSpeedK 3 (1 / 2) 1 = 1 / 5 ∧
    bSpeedK 4 (1 / 2) (-1) / bSpeedK 4 (1 / 2) 1 = 7 / 39 ∧
    bSpeedK 5 (1 / 2) (-1) / bSpeedK 5 (1 / 2) 1 = 1 / 6 := by
  have hinv2 := blaschke2_circle_invariant ha hz hu
  have hpois2 := blaschke2_poisson_dilation ha hz
  have hvieta := blaschke2_vieta_jacobian_sum ha hz hsum hprod hne
  have hinv3 := blaschke3_circle_invariant (le_of_lt hr0) hr1 hz
  have hpois3 := blaschke3_poisson_dilation (le_of_lt hr0) hr1 hz
  have hh2 := deg2_entropy_strict_deficit hr0 hr1
  have hh3 := deg3_sym_outer_root_and_entropy hr0 hr1
  have hsink := cantor_sink_negative_control hz
  have hclk := directional_hyperbolic_clock_law ρ
  have huniq := bSpeedK_ratio_eq_mobius_iff k hq0 hq1
  have hsamp := bSpeedK_ratio_at_half_samples
  exact ⟨hinv2.2.1, hinv2.2.2,
    by simp [blaschke2], by simp [blaschke2Deriv],
    fun z' hz'0 hz'1 => (blaschke2_interior_contraction ha hz'0 hz'1).2.2.2.2.2,
    hpois2.1, hpois2.2.2.2, hvieta.2.2.2.2.2.2,
    hinv3.2.2, hpois3.1, hpois3.2.2,
    hh2.1, hh2.2.1, hh2.2.2.1,
    hh3.2.2.2.2.1, hh3.2.2.2.2.2.1, hh3.2.2.2.2.2.2.1,
    hsink.2.1, hsink.2.2.1,
    hsink.2.2.2.2.1, hsink.2.2.2.2.2.1,
    hsink.2.2.2.2.2.2.2.1, hsink.2.2.2.2.2.2.2.2,
    hclk.2.2.1, hclk.2.2.2, huniq,
    hsamp.1, hsamp.2.1, hsamp.2.2.1, hsamp.2.2.2.1, hsamp.2.2.2.2.1⟩

end UniversalRelativityCert.FoundingObject.BlaschkeInviolateCircleAndHyperbolicClock
