import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# Blaschke Commutation Rigidity, Zero-Orbit Rigidity & `k`-Fold Refinement Transport

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of Blaschke commutation obstructions,
exponential zero-orbit rigidity, the general `k`-fold refinement transport square, exact
`k`-fold clock-profile conservation on `S¹`, universal `k`-fold Jensen entropy deficits, and
wrong-parameter negative controls:
1. **Blaschke Commutation Obstruction (`[z²]` and `[z³]`):** For
   `blaschkeF a z = z (z - a) / (1 - ā z)` and `blaschkeG r z = z (z² - r²) / (1 - r² z²)`,
   proves the explicit identity
   `blaschkeF a (blaschkeG r z) - blaschkeG r (blaschkeF a z) = coeff2 a r * z² + coeff3 a r * z³ + z⁴ * blaschkeCommRem a r z`
   (with all four denominators in `blaschkeCommRem` equal to `1` at `z = 0`), the `r = 0`
   specialization `coeff3 a 0 = a (a² - 1)`, and
   `(coeff2 a r = 0 ∧ coeff3 a r = 0) ↔ (a = 0 ∧ r = 0)` on `|a|² < 1`, `0 ≤ r < 1`.
2. **Zero-Orbit Rigidity (`z ↦ z^m`, `m ≥ 2`):** For `0 < s < 1` and `m ≥ 2`, proves
   `0 < s ^ (m ^ k)` and `s ^ (m ^ (k + 1)) < s ^ (m ^ k)`, hence injectivity of
   `k ↦ s ^ (m ^ k)` and of `k ↦ a ^ (m ^ k)` for `0 < |a|² < 1`.
3. **General `k`-Fold Refinement Transport Square (`k ≥ 1`):** Defines
   `Bk r k z = z (z^k - r^k) / (1 - r^k z^k)` and `Btilde q k w = w ((w - q) / (1 - q w))^k`,
   proves `Bk r k z ^ k = Btilde (r ^ k) k (z ^ k)` unconditionally, circle invariance on `S¹`
   with non-vanishing denominator, and centre contraction `(r ^ k) ^ k = r ^ (k * k)`
   (strictly smaller than `r ^ k` for `0 < r < 1`, `k ≥ 2`).
4. **Exact `k`-Fold Clock-Profile Conservation on `S¹`:** For `k ≥ 1`, `0 ≤ r < 1`, `|z|² = 1`,
   proves `z * BkDeriv r k z / Bk r k z = z^k * BtildeDeriv (r^k) k (z^k) / Btilde (r^k) k (z^k)`
   and both equal `1 + k (1 - r^(2k)) / |z^k - r^k|²`.
5. **Universal `k`-Fold Jensen Discriminant, Outer Root & Strict Deficit:** Proves the
   discriminant factorization `((k + 1) - (k - 1) Q)² - 4 Q = (1 - Q) ((k + 1)² - (k - 1)² Q)`,
   identifies `u₂ = ((k + 1) - (k - 1) q² + √((1 - q²)((k + 1)² - (k - 1)² q²))) / (2 q) > 1`
   solving `q u₂² - ((k + 1) - (k - 1) q²) u₂ + q = 0` and `BtildeDeriv q k u₂ = 0`, proves
   `jensenHk k 0 = log (k + 1)` and `0 < jensenHk k q < log (k + 1)` for `k ≥ 1`, `0 < q < 1`,
   and records the exact specializations `k = 1, 2, 3`.
6. **Negative Control (`q = r`):** Exhibits both an interior witness (`r = 1/2, z = 1/2`,
   `0 ≠ 1/49`) and a circle witness (`r = 1/2, z = ⟨√2/2, √2/2⟩`, `z² = i`) breaking
   `Bk r 2 z ^ 2 = Btilde r 2 (z ^ 2)`.

**Intuition:** Off-centre finite Blaschke maps of degrees `2` and `3` commute near `0` only
when both vanish, no nonzero interior point has a finite orbit under `z ↦ z^m`, and `k`-fold
refinement semiconjugates `Bk` to `Btilde` with parameter `r^k`, conserving the clock profile
on `S¹` while strictly lowering the Jensen entropy below `log (k + 1)`.

* **Scope:** Covers exact algebraic identities over `ℝ` and `ℂ`, `Complex.normSq` bounds,
  real square roots, and `Real.log` monotonicity. Derivatives are explicit rational formulas.
* **Verification status:** Every theorem is unconditional (`𝒱 = ∅`) from standard Lean
  kernel foundations (`[propext, Classical.choice, Quot.sound]`). Physical interpretations
  remain prospective and require derivation from the founding datum.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.FoundingObject.BlaschkeCommutationAndKFoldTransport

/-!
## Section 1: Blaschke Commutation Obstruction (`[z²]` and `[z³]` Exact Coefficients)
-/

/-- Degree-2 finite Blaschke product with zeros at `0` and `a`: `z (z - a) / (1 - ā z)`.
-/
noncomputable def blaschkeF (a z : ℂ) : ℂ := z * ((z - a) / (1 - star a * z))

/-- Symmetric degree-3 finite Blaschke product with real parameter `r`.
-/
noncomputable def blaschkeG (r : ℝ) (z : ℂ) : ℂ :=
  z * ((z ^ 2 - (r : ℂ) ^ 2) / (1 - (r : ℂ) ^ 2 * z ^ 2))

/-- Exact `[z²]` Taylor coefficient of `blaschkeF a (blaschkeG r z) - blaschkeG r (blaschkeF a z)`.
-/
noncomputable def coeff2 (a : ℂ) (r : ℝ) : ℂ :=
  (((1 - Complex.normSq a) * r ^ 2 * (1 + r ^ 2) : ℝ) : ℂ)

/-- Exact `[z³]` Taylor coefficient of `blaschkeF a (blaschkeG r z) - blaschkeG r (blaschkeF a z)`.
-/
noncomputable def coeff3 (a : ℂ) (r : ℝ) : ℂ :=
  ((1 - r ^ 4 : ℝ) : ℂ) * a * (a ^ 2 - 1) +
    ((r ^ 2 * (1 - r ^ 4) : ℝ) : ℂ) * star a * ((1 - Complex.normSq a : ℝ) : ℂ)

/-- Explicit `z⁴`-cofactor of `blaschkeF a (blaschkeG r z) - blaschkeG r (blaschkeF a z)`.
All four denominators equal `1` at `z = 0`, so there is no pole at the origin.
-/
noncomputable def blaschkeCommRem (a : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  let c1 : ℂ := ((1 - Complex.normSq a : ℝ) : ℂ)
  let d1 : ℂ := ((1 - r ^ 4 : ℝ) : ℂ)
  let fR : ℂ := star a ^ 2 * c1 / (1 - star a * z)
  let gR : ℂ := (r : ℂ) ^ 2 * d1 / (1 - (r : ℂ) ^ 2 * z ^ 2)
  let f1 : ℂ := c1 + star a * c1 * z + z ^ 2 * fR
  let g2 : ℂ := d1 + z ^ 2 * gR
  let f : ℂ := -a + z * f1
  let g : ℂ := -(r : ℂ) ^ 2 + z ^ 2 * g2
  let FG_R : ℂ := star a ^ 2 * c1 / (1 - star a * blaschkeG r z)
  let GF_R : ℂ := (r : ℂ) ^ 2 * d1 / (1 - (r : ℂ) ^ 2 * blaschkeF a z ^ 2)
  g ^ 4 * FG_R - a * z * gR
    + c1 * (-2 * (r : ℂ) ^ 2 * g2 + z ^ 2 * g2 ^ 2)
    + star a * c1 * z * (3 * (r : ℂ) ^ 4 * g2 - 3 * (r : ℂ) ^ 2 * z ^ 2 * g2 ^ 2 + z ^ 4 * g2 ^ 3)
    + (r : ℂ) ^ 2 * fR
    - d1 * (3 * a ^ 2 * f1 - 3 * a * z * f1 ^ 2 + z ^ 2 * f1 ^ 3)
    - z * f ^ 5 * GF_R

private lemma complex_normSq_eq_mul_star (a : ℂ) :
    (Complex.normSq a : ℂ) = a * star a := by
  apply Complex.ext
  · simp [Complex.normSq_apply, Complex.mul_re]
  · simp [Complex.mul_im]; ring

private lemma normSq_pow_eq (z : ℂ) (k : ℕ) :
    Complex.normSq (z ^ k) = (Complex.normSq z) ^ k :=
  map_pow Complex.normSq z k

private lemma blaschkeF_taylor {a w : ℂ} (hden : 1 - star a * w ≠ 0) :
    let c1 : ℂ := ((1 - Complex.normSq a : ℝ) : ℂ)
    blaschkeF a w = -a * w + c1 * w ^ 2 + star a * c1 * w ^ 3 +
      w ^ 4 * (star a ^ 2 * c1 / (1 - star a * w)) := by
  intro c1
  have hc1 : c1 = 1 - a * star a := by
    dsimp only [c1]; push_cast; rw [complex_normSq_eq_mul_star]
  unfold blaschkeF
  rw [hc1]
  have h1 : w * ((w - a) / (1 - star a * w)) = w * (w - a) / (1 - star a * w) := by ring
  rw [h1]
  have hden' : 1 - w * star a ≠ 0 := by simpa [mul_comm] using hden
  field_simp [hden, hden']
  ring

private lemma blaschkeG_taylor {r : ℝ} {w : ℂ} (hden : 1 - (r : ℂ) ^ 2 * w ^ 2 ≠ 0) :
    let d1 : ℂ := ((1 - r ^ 4 : ℝ) : ℂ)
    blaschkeG r w = -(r : ℂ) ^ 2 * w + d1 * w ^ 3 +
      w ^ 5 * ((r : ℂ) ^ 2 * d1 / (1 - (r : ℂ) ^ 2 * w ^ 2)) := by
  intro d1
  have hd1 : d1 = 1 - (r : ℂ) ^ 4 := by dsimp only [d1]; push_cast; ring
  unfold blaschkeG
  rw [hd1]
  have h1 : w * ((w ^ 2 - (r : ℂ) ^ 2) / (1 - (r : ℂ) ^ 2 * w ^ 2)) =
      w * (w ^ 2 - (r : ℂ) ^ 2) / (1 - (r : ℂ) ^ 2 * w ^ 2) := by ring
  rw [h1]
  have hden' : 1 - w ^ 2 * (r : ℂ) ^ 2 ≠ 0 := by simpa [mul_comm] using hden
  field_simp [hden, hden']
  ring

private lemma comm_taylor_core (a abar c1 d1 r2 fR gR FG_R GF_R z : ℂ)
    (hd1 : d1 = 1 - r2 ^ 2) :
    let f1 : ℂ := c1 + abar * c1 * z + z ^ 2 * fR
    let g2 : ℂ := d1 + z ^ 2 * gR
    let f : ℂ := -a + z * f1
    let g : ℂ := -r2 + z ^ 2 * g2
    (-a * (z * g) + c1 * (z * g) ^ 2 + abar * c1 * (z * g) ^ 3 + (z * g) ^ 4 * FG_R) -
      (-r2 * (z * f) + d1 * (z * f) ^ 3 + (z * f) ^ 5 * GF_R) =
      (c1 * r2 * (1 + r2)) * z ^ 2 +
        (d1 * a * (a ^ 2 - 1) + r2 * d1 * abar * c1) * z ^ 3 +
        z ^ 4 * (g ^ 4 * FG_R - a * z * gR
          + c1 * (-2 * r2 * g2 + z ^ 2 * g2 ^ 2)
          + abar * c1 * z * (3 * r2 ^ 2 * g2 - 3 * r2 * z ^ 2 * g2 ^ 2 + z ^ 4 * g2 ^ 3)
          + r2 * fR
          - d1 * (3 * a ^ 2 * f1 - 3 * a * z * f1 ^ 2 + z ^ 2 * f1 ^ 3)
          - z * f ^ 5 * GF_R) := by
  intro f1 g2 f g
  have hG1 : z * g = -r2 * z + d1 * z ^ 3 + z ^ 5 * gR := by dsimp only [g, g2]; ring
  have hG2 : (z * g) ^ 2 = r2 ^ 2 * z ^ 2 + z ^ 4 * (-2 * r2 * g2 + z ^ 2 * g2 ^ 2) := by
    dsimp only [g]; ring
  have hG3 : (z * g) ^ 3 = -r2 ^ 3 * z ^ 3 +
      z ^ 5 * (3 * r2 ^ 2 * g2 - 3 * r2 * z ^ 2 * g2 ^ 2 + z ^ 4 * g2 ^ 3) := by
    dsimp only [g]; ring
  have hG4 : (z * g) ^ 4 * FG_R = z ^ 4 * (g ^ 4 * FG_R) := by ring
  have hF1 : z * f = -a * z + c1 * z ^ 2 + abar * c1 * z ^ 3 + z ^ 4 * fR := by
    dsimp only [f, f1]; ring
  have hF3 : (z * f) ^ 3 = -a ^ 3 * z ^ 3 +
      z ^ 4 * (3 * a ^ 2 * f1 - 3 * a * z * f1 ^ 2 + z ^ 2 * f1 ^ 3) := by
    dsimp only [f]; ring
  have hF5 : (z * f) ^ 5 * GF_R = z ^ 5 * (f ^ 5 * GF_R) := by ring
  have hlin : ∀ (tG4 tF5 tG2 tG3 tF3 : ℂ),
      (-a * (-r2 * z + d1 * z ^ 3 + z ^ 5 * gR) +
        c1 * (r2 ^ 2 * z ^ 2 + z ^ 4 * tG2) +
        abar * c1 * (-r2 ^ 3 * z ^ 3 + z ^ 5 * tG3) +
        z ^ 4 * tG4) -
      (-r2 * (-a * z + c1 * z ^ 2 + abar * c1 * z ^ 3 + z ^ 4 * fR) +
        d1 * (-a ^ 3 * z ^ 3 + z ^ 4 * tF3) +
        z ^ 5 * tF5) =
      (c1 * r2 * (1 + r2)) * z ^ 2 +
        (d1 * a * (a ^ 2 - 1) + r2 * d1 * abar * c1) * z ^ 3 +
        z ^ 4 * (tG4 - a * z * gR + c1 * tG2 + abar * c1 * z * tG3 +
          r2 * fR - d1 * tF3 - z * tF5) := by
    intro tG4 tF5 tG2 tG3 tF3; rw [hd1]; ring
  rw [hG4, hG3, hG2, hG1, hF5, hF3, hF1, mul_assoc z (f ^ 5) GF_R]
  exact hlin (g ^ 4 * FG_R) (f ^ 5 * GF_R)
    (-2 * r2 * g2 + z ^ 2 * g2 ^ 2)
    (3 * r2 ^ 2 * g2 - 3 * r2 * z ^ 2 * g2 ^ 2 + z ^ 4 * g2 ^ 3)
    (3 * a ^ 2 * f1 - 3 * a * z * f1 ^ 2 + z ^ 2 * f1 ^ 3)

/--
**Proved:** Whenever the four Blaschke composition denominators are nonzero,
`blaschkeF a (blaschkeG r z) - blaschkeG r (blaschkeF a z)` equals
`coeff2 a r * z² + coeff3 a r * z³ + z⁴ * blaschkeCommRem a r z`, and at `z = 0` all four
denominators occurring in `blaschkeCommRem` equal `1`.

**Intuition:** Exhibits `coeff2 a r` and `coeff3 a r` directly as the exact `[z²]` and `[z³]`
Taylor coefficients of the Blaschke commutator at the origin.
-/
@[unconditional]
theorem blaschke_commutation_taylor {a z : ℂ} {r : ℝ}
    (hF : 1 - star a * z ≠ 0) (hG : 1 - (r : ℂ) ^ 2 * z ^ 2 ≠ 0)
    (hFG : 1 - star a * blaschkeG r z ≠ 0) (hGF : 1 - (r : ℂ) ^ 2 * blaschkeF a z ^ 2 ≠ 0) :
    blaschkeF a (blaschkeG r z) - blaschkeG r (blaschkeF a z) =
      coeff2 a r * z ^ 2 + coeff3 a r * z ^ 3 + z ^ 4 * blaschkeCommRem a r z ∧
    (1 - star a * (0 : ℂ) = 1 ∧ 1 - (r : ℂ) ^ 2 * (0 : ℂ) ^ 2 = 1 ∧
      1 - star a * blaschkeG r 0 = 1 ∧ 1 - (r : ℂ) ^ 2 * blaschkeF a 0 ^ 2 = 1) := by
  refine ⟨?_, by simp [blaschkeF, blaschkeG]⟩
  let c1 : ℂ := ((1 - Complex.normSq a : ℝ) : ℂ)
  let d1 : ℂ := ((1 - r ^ 4 : ℝ) : ℂ)
  let fR : ℂ := star a ^ 2 * c1 / (1 - star a * z)
  let gR : ℂ := (r : ℂ) ^ 2 * d1 / (1 - (r : ℂ) ^ 2 * z ^ 2)
  let FG_R : ℂ := star a ^ 2 * c1 / (1 - star a * blaschkeG r z)
  let GF_R : ℂ := (r : ℂ) ^ 2 * d1 / (1 - (r : ℂ) ^ 2 * blaschkeF a z ^ 2)
  have hd1 : d1 = 1 - ((r : ℂ) ^ 2) ^ 2 := by dsimp only [d1]; push_cast; ring
  have hFz : blaschkeF a z = z * (-a + z * (c1 + star a * c1 * z + z ^ 2 * fR)) := by
    have h := blaschkeF_taylor (a := a) (w := z) hF
    change blaschkeF a z = -a * z + c1 * z ^ 2 + star a * c1 * z ^ 3 + z ^ 4 * fR at h
    rw [h]; ring
  have hGz : blaschkeG r z = z * (-(r : ℂ) ^ 2 + z ^ 2 * (d1 + z ^ 2 * gR)) := by
    have h := blaschkeG_taylor (r := r) (w := z) hG
    change blaschkeG r z = -(r : ℂ) ^ 2 * z + d1 * z ^ 3 + z ^ 5 * gR at h
    rw [h]; ring
  have hFGz : blaschkeF a (blaschkeG r z) =
      -a * blaschkeG r z + c1 * blaschkeG r z ^ 2 + star a * c1 * blaschkeG r z ^ 3 +
        blaschkeG r z ^ 4 * FG_R := blaschkeF_taylor (a := a) (w := blaschkeG r z) hFG
  have hGFz : blaschkeG r (blaschkeF a z) =
      -(r : ℂ) ^ 2 * blaschkeF a z + d1 * blaschkeF a z ^ 3 + blaschkeF a z ^ 5 * GF_R :=
    blaschkeG_taylor (r := r) (w := blaschkeF a z) hGF
  have hcore := comm_taylor_core a (star a) c1 d1 ((r : ℂ) ^ 2) fR gR FG_R GF_R z hd1
  rw [hFGz, hGFz, hFz, hGz]
  have hr4 : (r : ℂ) ^ 4 = ((r : ℂ) ^ 2) ^ 2 := by ring
  have hc2 : coeff2 a r = c1 * (r : ℂ) ^ 2 * (1 + (r : ℂ) ^ 2) := by
    unfold coeff2; dsimp only [c1]; push_cast; ring
  have hc3 : coeff3 a r = d1 * a * (a ^ 2 - 1) + (r : ℂ) ^ 2 * d1 * star a * c1 := by
    unfold coeff3; dsimp only [c1, d1]; push_cast; ring
  rw [hc2, hc3]
  unfold blaschkeCommRem
  rw [hr4]
  exact hcore

/--
**Proved:** For `Complex.normSq a < 1` and `0 ≤ r < 1`, both commutator coefficients `coeff2 a r`
and `coeff3 a r` vanish if and only if `a = 0` and `r = 0`.

**Intuition:** No off-centre degree-2 Blaschke map commutes with any off-centre symmetric
degree-3 Blaschke map; commutation forces both to collapse to `z²` and `z³`.
-/
@[unconditional]
theorem blaschke_commutation_obstruction {a : ℂ} {r : ℝ}
    (ha : Complex.normSq a < 1) (_hr0 : 0 ≤ r) (_hr1 : r < 1) :
    (coeff2 a r = 0 ∧ coeff3 a r = 0) ↔ (a = 0 ∧ r = 0) := by
  constructor
  · rintro ⟨h2, h3⟩
    have h2r : (1 - Complex.normSq a) * r ^ 2 * (1 + r ^ 2) = 0 := by
      unfold coeff2 at h2; exact_mod_cast h2
    have h1a : 1 - Complex.normSq a ≠ 0 := by linarith
    have h1r2 : 1 + r ^ 2 ≠ 0 := by positivity
    have hr_sq : r ^ 2 = 0 := by
      rcases mul_eq_zero.mp h2r with h12 | h3'
      · rcases mul_eq_zero.mp h12 with h1 | h2'
        · exact absurd h1 h1a
        · exact h2'
      · exact absurd h3' h1r2
    have hr_eq : r = 0 := by nlinarith
    rw [hr_eq] at h3
    have h3' : a * (a ^ 2 - 1) = 0 := by unfold coeff3 at h3; simpa using h3
    have ha_eq : a = 0 := by
      rcases mul_eq_zero.mp h3' with ha0 | hsq
      · exact ha0
      · exfalso
        have ha2 : a ^ 2 = 1 := sub_eq_zero.mp hsq
        have hns := congrArg Complex.normSq ha2
        rw [normSq_pow_eq, Complex.normSq_one] at hns
        have hna : 0 ≤ Complex.normSq a := Complex.normSq_nonneg a
        nlinarith
    exact ⟨ha_eq, hr_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp [coeff2], by simp [coeff3]⟩

/--
**Proved:** At `r = 0`, `blaschkeG 0 z = z³`, `coeff2 a 0 = 0`, `coeff3 a 0 = a (a² - 1)`, and
`blaschkeF a (z³) - (blaschkeF a z)³ = a (a² - 1) z³ + z⁴ * blaschkeCommRem a 0 z` whenever
`1 - star a * z ≠ 0` and `1 - star a * z³ ≠ 0`.

**Intuition:** Isolates the pure cubic commutation defect `a (a² - 1)` when the degree-3 map is
centred at the origin.
-/
@[unconditional]
theorem blaschke_comm_at_r_zero {a z : ℂ}
    (hF : 1 - star a * z ≠ 0) (hFG : 1 - star a * z ^ 3 ≠ 0) :
    blaschkeG 0 z = z ^ 3 ∧ coeff2 a 0 = 0 ∧ coeff3 a 0 = a * (a ^ 2 - 1) ∧
    blaschkeF a (z ^ 3) - blaschkeF a z ^ 3 =
      a * (a ^ 2 - 1) * z ^ 3 + z ^ 4 * blaschkeCommRem a 0 z := by
  have hG0 : ∀ w : ℂ, blaschkeG 0 w = w ^ 3 := fun w => by unfold blaschkeG; simp; ring
  have hc2 : coeff2 a 0 = 0 := by simp [coeff2]
  have hc3 : coeff3 a 0 = a * (a ^ 2 - 1) := by simp [coeff3]
  have ht := (blaschke_commutation_taylor hF (by norm_num : 1 - ((0 : ℝ) : ℂ) ^ 2 * z ^ 2 ≠ 0)
    (by rw [hG0]; exact hFG) (by norm_num : 1 - ((0 : ℝ) : ℂ) ^ 2 * blaschkeF a z ^ 2 ≠ 0)).1
  rw [hG0, hG0, hc2, hc3] at ht
  exact ⟨hG0 z, hc2, hc3, by simpa using ht⟩

/-!
## Section 2: Zero-Orbit Rigidity Under `z ↦ z^m` (`m ≥ 2`)
-/

/--
**Proved:** For `0 < s < 1` and `m ≥ 2`, `k ↦ s ^ (m ^ k)` is strictly positive, strictly
decreasing (`s ^ (m ^ (k + 1)) < s ^ (m ^ k)` for all `k`), and injective.

**Intuition:** Every nonzero modulus inside the open unit disk is driven strictly and
monotonically toward `0` under repeated powering, never returning to a previous value.
-/
@[unconditional]
theorem zero_orbit_strictly_decreasing {s : ℝ} {m : ℕ}
    (hs0 : 0 < s) (hs1 : s < 1) (hm : 2 ≤ m) :
    (∀ k : ℕ, 0 < s ^ (m ^ k)) ∧
    (∀ k : ℕ, s ^ (m ^ (k + 1)) < s ^ (m ^ k)) ∧
    Function.Injective (fun k : ℕ => s ^ (m ^ k)) := by
  have hdec : ∀ k : ℕ, s ^ (m ^ (k + 1)) < s ^ (m ^ k) := by
    intro k
    have hmk : 0 < m ^ k := Nat.pow_pos (by omega)
    have hexp : m ^ k < m ^ (k + 1) := by
      rw [pow_succ]
      calc m ^ k = m ^ k * 1 := (Nat.mul_one _).symm
        _ < m ^ k * m := Nat.mul_lt_mul_of_pos_left (by omega) hmk
    exact pow_lt_pow_right_of_lt_one₀ hs0 hs1 hexp
  exact ⟨fun k => pow_pos hs0 _, hdec, (strictAnti_nat_of_succ_lt hdec).injective⟩

/--
**Proved:** For any `a : ℂ` with `0 < Complex.normSq a < 1` and `m ≥ 2`, `k ↦ a ^ (m ^ k)` is
injective, so no nonzero point of the open unit disk has a finite forward orbit under `z ↦ z^m`.

**Intuition:** Exponential modulus contraction rules out any periodic or eventually periodic
nonzero interior orbit under centred power maps.
-/
@[unconditional]
theorem zero_orbit_complex_injective {a : ℂ} {m : ℕ}
    (ha0 : 0 < Complex.normSq a) (ha1 : Complex.normSq a < 1) (hm : 2 ≤ m) :
    Function.Injective (fun k : ℕ => a ^ (m ^ k)) := by
  have hinj := (zero_orbit_strictly_decreasing ha0 ha1 hm).2.2
  intro i j hij
  apply hinj
  have hns := congrArg Complex.normSq hij
  simpa [normSq_pow_eq] using hns

/-!
## Section 3: General `k`-Fold Refinement Transport Square (`k ≥ 1`)
-/

/-- The `k`-fold Blaschke refinement map `Bk r k z = z (z^k - r^k) / (1 - r^k z^k)`.
-/
noncomputable def Bk (r : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  z * ((z ^ k - (r : ℂ) ^ k) / (1 - (r : ℂ) ^ k * z ^ k))

/-- The transported Blaschke map `Btilde q k w = w ((w - q) / (1 - q w))^k`.
-/
noncomputable def Btilde (q : ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  w * ((w - (q : ℂ)) / (1 - (q : ℂ) * w)) ^ k

/--
**Proved:** For all `r : ℝ`, `k : ℕ`, and `z : ℂ`, `Bk r k z ^ k = Btilde (r ^ k) k (z ^ k)`.

**Intuition:** Raising `Bk` to the `k`-th power exact-semiconjugates it to `Btilde` with
transported parameter `q = r^k`, forming a commutative refinement transport square.
-/
@[unconditional]
theorem kfold_refinement_transport_square (r : ℝ) (k : ℕ) (z : ℂ) :
    Bk r k z ^ k = Btilde (r ^ k) k (z ^ k) := by
  unfold Bk Btilde; rw [mul_pow]; push_cast; rfl

private lemma kfold_denom_ne_zero {r : ℝ} {k : ℕ} {z : ℂ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hk : 1 ≤ k) (hz : Complex.normSq z = 1) :
    1 - (r : ℂ) ^ k * z ^ k ≠ 0 := by
  intro h
  have hns := congrArg Complex.normSq (sub_eq_zero.mp h).symm
  rw [Complex.normSq_mul, normSq_pow_eq, normSq_pow_eq, hz, one_pow, mul_one,
    Complex.normSq_ofReal, Complex.normSq_one] at hns
  have hpow : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hrk0 : 0 ≤ r ^ k := pow_nonneg hr0 k
  have hsq : (r ^ k) ^ 2 = 1 := by rw [pow_two, ← mul_pow]; exact hns
  nlinarith

private lemma mobius_real_circle {q : ℝ} {w : ℂ}
    (hden : 1 - (q : ℂ) * w ≠ 0) (hw : Complex.normSq w = 1) :
    Complex.normSq ((w - (q : ℂ)) / (1 - (q : ℂ) * w)) = 1 := by
  have hden_ns : Complex.normSq (1 - (q : ℂ) * w) ≠ 0 :=
    ne_of_gt (Complex.normSq_pos.mpr hden)
  rw [Complex.normSq_div, div_eq_one_iff_eq hden_ns]
  have hexp :
      Complex.normSq (w - (q : ℂ)) - Complex.normSq (1 - (q : ℂ) * w) =
        (1 - q ^ 2) * (Complex.normSq w - 1) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hw] at hexp
  linarith

/--
**Proved:** For `0 ≤ r < 1`, `k ≥ 1`, and `Complex.normSq z = 1`, `1 - r^k z^k ≠ 0`, both
`Bk r k z` and `Btilde (r ^ k) k (z ^ k)` lie on `S¹`, and `(r ^ k) ^ k = r ^ (k * k) ∈ [0, 1)`.

**Intuition:** Both legs of the `k`-fold refinement square preserve `S¹` inviolate while
contracting the effective off-centre parameter from `r^k` to `r^(k²)`.
-/
@[unconditional]
theorem kfold_circle_invariant_and_contraction {r : ℝ} {k : ℕ} {z : ℂ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hk : 1 ≤ k) (hz : Complex.normSq z = 1) :
    1 - (r : ℂ) ^ k * z ^ k ≠ 0 ∧
    Complex.normSq (Bk r k z) = 1 ∧
    Complex.normSq (Btilde (r ^ k) k (z ^ k)) = 1 ∧
    (r ^ k) ^ k = r ^ (k * k) ∧
    0 ≤ r ^ (k * k) ∧ r ^ (k * k) < 1 := by
  have hden := kfold_denom_ne_zero hr0 hr1 hk hz
  have hzk : Complex.normSq (z ^ k) = 1 := by rw [normSq_pow_eq, hz, one_pow]
  have hmob : Complex.normSq ((z ^ k - (r : ℂ) ^ k) / (1 - (r : ℂ) ^ k * z ^ k)) = 1 := by
    simpa using mobius_real_circle (q := r ^ k) (w := z ^ k) (by simpa using hden) hzk
  have hBk : Complex.normSq (Bk r k z) = 1 := by
    unfold Bk; rw [Complex.normSq_mul, hz, hmob, one_mul]
  have hBt : Complex.normSq (Btilde (r ^ k) k (z ^ k)) = 1 := by
    rw [← kfold_refinement_transport_square, normSq_pow_eq, hBk, one_pow]
  exact ⟨hden, hBk, hBt, (pow_mul r k k).symm, pow_nonneg hr0 _,
    pow_lt_one₀ hr0 hr1 (Nat.mul_ne_zero (by omega) (by omega))⟩

/--
**Proved:** For `0 < r < 1` and `k ≥ 2`, `r ^ (k * k) < r ^ k`.

**Intuition:** Every genuine refinement (`k ≥ 2`) strictly contracts any nonzero off-centre
parameter `r ∈ (0, 1)`.
-/
@[unconditional]
theorem kfold_centre_strict_contraction {r : ℝ} {k : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hk : 2 ≤ k) :
    r ^ (k * k) < r ^ k := by
  apply pow_lt_pow_right_of_lt_one₀ hr0 hr1
  calc k = k * 1 := (Nat.mul_one k).symm
    _ < k * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-!
## Section 4: Exact `k`-Fold Clock-Profile Conservation on `S¹`
-/

/-- Exact algebraic derivative of `Bk r k z` with respect to `z`.
-/
noncomputable def BkDeriv (r : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ((z ^ k - (r : ℂ) ^ k) / (1 - (r : ℂ) ^ k * z ^ k)) +
    (k : ℂ) * z ^ k * (1 - (r : ℂ) ^ (2 * k)) / (1 - (r : ℂ) ^ k * z ^ k) ^ 2

/-- Exact algebraic derivative of `Btilde q k w` with respect to `w`.
-/
noncomputable def BtildeDeriv (q : ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  ((w - (q : ℂ)) / (1 - (q : ℂ) * w)) ^ k +
    (k : ℂ) * w * ((w - (q : ℂ)) / (1 - (q : ℂ) * w)) ^ (k - 1) *
      (1 - (q : ℂ) ^ 2) / (1 - (q : ℂ) * w) ^ 2

private lemma circle_mobius_poisson {q : ℝ} {w : ℂ}
    (hw : Complex.normSq w = 1) (hnum : w - (q : ℂ) ≠ 0) :
    w * (1 - (q : ℂ) ^ 2) / ((w - (q : ℂ)) * (1 - (q : ℂ) * w)) =
      (((1 - q ^ 2) / Complex.normSq (w - (q : ℂ)) : ℝ) : ℂ) := by
  have hw_mul : w * star w = 1 := by
    rw [← complex_normSq_eq_mul_star, hw, Complex.ofReal_one]
  have h1qw : 1 - (q : ℂ) * w = w * star (w - (q : ℂ)) := by
    rw [star_sub, Complex.star_def, Complex.conj_ofReal]
    calc 1 - (q : ℂ) * w = w * star w - (q : ℂ) * w := by rw [← hw_mul]
      _ = w * ((starRingEnd ℂ) w - (q : ℂ)) := by rw [Complex.star_def]; ring
  have hprod : (w - (q : ℂ)) * (1 - (q : ℂ) * w) = w * (Complex.normSq (w - (q : ℂ)) : ℂ) := by
    rw [h1qw, complex_normSq_eq_mul_star]; ring
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, Complex.normSq_zero] at hw; norm_num at hw
  have hns_ne : (Complex.normSq (w - (q : ℂ)) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Complex.normSq_pos.mpr hnum)
  rw [hprod]; push_cast; field_simp [hw_ne, hns_ne]

/--
**Proved:** For `k ≥ 1`, `0 ≤ r < 1`, and `Complex.normSq z = 1`, both `Bk r k z` and
`Btilde (r ^ k) k (z ^ k)` are nonzero, their logarithmic derivatives agree identically, and both
equal `1 + k * (1 - r ^ (2 * k)) / Complex.normSq (z ^ k - r ^ k)`.

**Intuition:** The `k`-fold refinement square preserves the instantaneous circle-expansion rate
(clock speed) identically between `Bk` on `z` and `Btilde` on `z^k`.
-/
@[unconditional]
theorem kfold_clock_profile_conservation {r : ℝ} {k : ℕ} {z : ℂ}
    (hk : 1 ≤ k) (hr0 : 0 ≤ r) (hr1 : r < 1) (hz : Complex.normSq z = 1) :
    Bk r k z ≠ 0 ∧ Btilde (r ^ k) k (z ^ k) ≠ 0 ∧
    z * BkDeriv r k z / Bk r k z =
      z ^ k * BtildeDeriv (r ^ k) k (z ^ k) / Btilde (r ^ k) k (z ^ k) ∧
    z * BkDeriv r k z / Bk r k z =
      ((1 + (k : ℝ) * (1 - r ^ (2 * k)) / Complex.normSq (z ^ k - (r : ℂ) ^ k) : ℝ) : ℂ) := by
  have hinv := kfold_circle_invariant_and_contraction hr0 hr1 hk hz
  have hden := hinv.1
  have hBk_ne : Bk r k z ≠ 0 := fun h0 => by
    have := hinv.2.1; rw [h0, Complex.normSq_zero] at this; norm_num at this
  have hBt_ne : Btilde (r ^ k) k (z ^ k) ≠ 0 := fun h0 => by
    have := hinv.2.2.1; rw [h0, Complex.normSq_zero] at this; norm_num at this
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0, Complex.normSq_zero] at hz; norm_num at hz
  have hzk : Complex.normSq (z ^ k) = 1 := by rw [normSq_pow_eq, hz, one_pow]
  have hzk_ne : z ^ k ≠ 0 := pow_ne_zero k hz_ne
  have hnum_ne : z ^ k - (r : ℂ) ^ k ≠ 0 := by
    intro h0
    have hns := congrArg Complex.normSq (sub_eq_zero.mp h0)
    rw [hzk, normSq_pow_eq, Complex.normSq_ofReal] at hns
    have hrk : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (by omega)
    have hrk0 : 0 ≤ r ^ k := pow_nonneg hr0 k
    have hsq : (r ^ k) ^ 2 = 1 := by rw [pow_two, ← mul_pow]; exact hns.symm
    nlinarith
  have hsq_rk : ((r : ℂ) ^ k) ^ 2 = (r : ℂ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hden' : 1 - z ^ k * (r : ℂ) ^ k ≠ 0 := by simpa [mul_comm] using hden
  have hlog_Bk :
      z * BkDeriv r k z / Bk r k z =
        1 + (k : ℂ) * (z ^ k * (1 - ((r : ℂ) ^ k) ^ 2) /
          ((z ^ k - (r : ℂ) ^ k) * (1 - (r : ℂ) ^ k * z ^ k))) := by
    unfold BkDeriv Bk; rw [hsq_rk]; field_simp [hz_ne, hnum_ne, hden, hden']
  have hlog_Bt :
      z ^ k * BtildeDeriv (r ^ k) k (z ^ k) / Btilde (r ^ k) k (z ^ k) =
        1 + (k : ℂ) * (z ^ k * (1 - ((r : ℂ) ^ k) ^ 2) /
          ((z ^ k - (r : ℂ) ^ k) * (1 - (r : ℂ) ^ k * z ^ k))) := by
    unfold BtildeDeriv Btilde
    set m : ℂ := (z ^ k - ((r ^ k : ℝ) : ℂ)) / (1 - ((r ^ k : ℝ) : ℂ) * z ^ k)
    have hpow_split : m ^ k = m ^ (k - 1) * m := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    have hm_ne : m ≠ 0 := div_ne_zero (by simpa using hnum_ne) (by simpa using hden)
    have hmpow_ne : m ^ (k - 1) ≠ 0 := pow_ne_zero _ hm_ne
    have hfac :
        z ^ k * (m ^ k + (k : ℂ) * z ^ k * m ^ (k - 1) * (1 - ((r ^ k : ℝ) : ℂ) ^ 2) /
          (1 - ((r ^ k : ℝ) : ℂ) * z ^ k) ^ 2) / (z ^ k * m ^ k) =
        1 + (k : ℂ) * z ^ k * (1 - ((r ^ k : ℝ) : ℂ) ^ 2) /
          (m * (1 - ((r ^ k : ℝ) : ℂ) * z ^ k) ^ 2) := by
      rw [hpow_split]; field_simp [hzk_ne, hmpow_ne, hm_ne]
    rw [hfac]; dsimp only [m]; push_cast
    field_simp [hnum_ne, hden, hden']
  have hpois := circle_mobius_poisson (q := r ^ k) (w := z ^ k) hzk (by simpa using hnum_ne)
  have hpois_eq :
      z * BkDeriv r k z / Bk r k z =
        ((1 + (k : ℝ) * (1 - r ^ (2 * k)) / Complex.normSq (z ^ k - (r : ℂ) ^ k) : ℝ) : ℂ) := by
    rw [hlog_Bk]
    have hq2 : (r ^ k) ^ 2 = r ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hpois' : z ^ k * (1 - ((r : ℂ) ^ k) ^ 2) /
        ((z ^ k - (r : ℂ) ^ k) * (1 - (r : ℂ) ^ k * z ^ k)) =
        (((1 - r ^ (2 * k)) / Complex.normSq (z ^ k - (r : ℂ) ^ k) : ℝ) : ℂ) := by
      simpa [hq2] using hpois
    rw [hpois']; push_cast; ring
  exact ⟨hBk_ne, hBt_ne, hlog_Bk.trans hlog_Bt.symm, hpois_eq⟩

/-!
## Section 5: Universal `k`-Fold Jensen Discriminant, Outer Root & Strict Entropy Deficit
-/

/--
**Proved:** For every `k : ℕ` and `Q : ℝ`,
`(((k : ℝ) + 1) - ((k : ℝ) - 1) * Q)² - 4 * Q = (1 - Q) * (((k : ℝ) + 1)² - ((k : ℝ) - 1)² * Q)`.

**Intuition:** Factors `(1 - Q)` out of the critical-point discriminant of every `k`-fold
Blaschke family, isolating the vanishing at `Q = 1`.
-/
@[unconditional]
theorem kfold_jensen_disc_factor (k : ℕ) (Q : ℝ) :
    (((k : ℝ) + 1) - ((k : ℝ) - 1) * Q) ^ 2 - 4 * Q =
      (1 - Q) * (((k : ℝ) + 1) ^ 2 - ((k : ℝ) - 1) ^ 2 * Q) := by ring

/-- Exact closed-form Jensen entropy for the `k`-fold Blaschke family with parameter `q`.
-/
noncomputable def jensenHk (k : ℕ) (q : ℝ) : ℝ :=
  Real.log ((((k : ℝ) + 1) - ((k : ℝ) - 1) * q ^ 2 +
    Real.sqrt ((1 - q ^ 2) * (((k : ℝ) + 1) ^ 2 - ((k : ℝ) - 1) ^ 2 * q ^ 2))) / 2)

/-- Outer critical root of `q * u² - ((k + 1) - (k - 1) q²) * u + q = 0`.
-/
noncomputable def jensenOuterRoot (k : ℕ) (q : ℝ) : ℝ :=
  (((k : ℝ) + 1) - ((k : ℝ) - 1) * q ^ 2 +
    Real.sqrt ((1 - q ^ 2) * (((k : ℝ) + 1) ^ 2 - ((k : ℝ) - 1) ^ 2 * q ^ 2))) / (2 * q)

/--
**Proved:** For `k ≥ 1` and `0 < q < 1`, `u₂ := jensenOuterRoot k q` satisfies
`q * u₂² - ((k + 1) - (k - 1) q²) * u₂ + q = 0`, `1 < u₂`,
`q * u₂ = ((k + 1) - (k - 1) q² + √((1 - q²)((k + 1)² - (k - 1)² q²))) / 2`, and
`BtildeDeriv q k (u₂ : ℂ) = 0`; moreover `jensenHk k 0 = log (k + 1)` and
`0 < jensenHk k q < log (k + 1)`.

**Intuition:** Every degree `k + 1 ≥ 2` with `q ∈ (0, 1)` has an outer critical root `u₂ > 1`
whose image scale `q u₂` lies strictly in `(1, k + 1)`, yielding a strictly positive Jensen
entropy deficit below `log (k + 1)`.
-/
@[unconditional]
theorem kfold_jensen_outer_root_and_deficit {k : ℕ} {q : ℝ}
    (hk : 1 ≤ k) (hq0 : 0 < q) (hq1 : q < 1) :
    let u2 := jensenOuterRoot k q
    q * u2 ^ 2 - (((k : ℝ) + 1) - ((k : ℝ) - 1) * q ^ 2) * u2 + q = 0 ∧
    1 < u2 ∧
    q * u2 = (((k : ℝ) + 1) - ((k : ℝ) - 1) * q ^ 2 +
      Real.sqrt ((1 - q ^ 2) * (((k : ℝ) + 1) ^ 2 - ((k : ℝ) - 1) ^ 2 * q ^ 2))) / 2 ∧
    BtildeDeriv q k (u2 : ℂ) = 0 ∧
    jensenHk k 0 = Real.log ((k : ℝ) + 1) ∧
    0 < jensenHk k q ∧
    jensenHk k q < Real.log ((k : ℝ) + 1) ∧
    0 < Real.log ((k : ℝ) + 1) - jensenHk k q := by
  intro u2
  set K : ℝ := (k : ℝ)
  have hK1 : (1 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast hk
  set Q : ℝ := q ^ 2
  have hQ0 : 0 < Q := pow_pos hq0 2
  have hQ1 : Q < 1 := by nlinarith
  set b : ℝ := (K + 1) - (K - 1) * Q
  set D : ℝ := (1 - Q) * ((K + 1) ^ 2 - (K - 1) ^ 2 * Q)
  have hD_fac : b ^ 2 - 4 * Q = D := kfold_jensen_disc_factor k Q
  have hD_pos : 0 < D := by
    apply mul_pos (by linarith)
    have : (K + 1) ^ 2 - (K - 1) ^ 2 * Q = (K + 1) ^ 2 * (1 - Q) + 4 * K * Q := by ring
    rw [this]; nlinarith
  set d : ℝ := Real.sqrt D
  have hd_sq : d ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hD_pos
  have hd_lt : d < K + 1 := by
    have hD_lt : D < (K + 1) ^ 2 := by
      have hdiff : (K + 1) ^ 2 - D = Q * ((K + 1) ^ 2 + (K - 1) ^ 2 * (1 - Q)) := by
        dsimp only [D]; ring
      have hpos_term : 0 < Q * ((K + 1) ^ 2 + (K - 1) ^ 2 * (1 - Q)) :=
        mul_pos hQ0 (add_pos_of_pos_of_nonneg (by nlinarith)
          (mul_nonneg (sq_nonneg _) (by linarith)))
      linarith
    have h := Real.sqrt_lt_sqrt (le_of_lt hD_pos) hD_lt
    rwa [Real.sqrt_sq (by linarith)] at h
  have hquad : q * u2 ^ 2 - b * u2 + q = 0 := by
    change q * ((b + d) / (2 * q)) ^ 2 - b * ((b + d) / (2 * q)) + q = 0
    have h2q : 2 * q ≠ 0 := by linarith
    field_simp [h2q]; nlinarith [hd_sq, hD_fac]
  have hu2_gt : 1 < u2 := by
    change 1 < (b + d) / (2 * q)
    rw [one_lt_div (by linarith)]
    have : b - 2 * q = (1 - q) * ((K + 1) + (K - 1) * q) := by dsimp only [b, Q]; ring
    nlinarith
  have hqu2 : q * u2 = (b + d) / 2 := by
    change q * ((b + d) / (2 * q)) = (b + d) / 2
    field_simp [ne_of_gt hq0]
  have hder : BtildeDeriv q k (u2 : ℂ) = 0 := by
    unfold BtildeDeriv
    have hpow_split :
        (((u2 : ℂ) - (q : ℂ)) / (1 - (q : ℂ) * (u2 : ℂ))) ^ k =
          (((u2 : ℂ) - (q : ℂ)) / (1 - (q : ℂ) * (u2 : ℂ))) ^ (k - 1) *
            (((u2 : ℂ) - (q : ℂ)) / (1 - (q : ℂ) * (u2 : ℂ))) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    have hnum_r : (u2 - q) * (1 - q * u2) + K * u2 * (1 - q ^ 2) = 0 := by
      dsimp only [b, Q] at hquad; nlinarith
    have hnum_c : ((u2 : ℂ) - (q : ℂ)) * (1 - (q : ℂ) * (u2 : ℂ)) +
        (k : ℂ) * (u2 : ℂ) * (1 - (q : ℂ) ^ 2) = 0 := by exact_mod_cast hnum_r
    rw [hpow_split]
    by_cases hden : 1 - (q : ℂ) * (u2 : ℂ) = 0
    · simp [hden]
    · have hfac :
          (((u2 : ℂ) - (q : ℂ)) / (1 - (q : ℂ) * (u2 : ℂ))) ^ (k - 1) *
            (((u2 : ℂ) - (q : ℂ)) / (1 - (q : ℂ) * (u2 : ℂ))) +
            (k : ℂ) * (u2 : ℂ) *
              (((u2 : ℂ) - (q : ℂ)) / (1 - (q : ℂ) * (u2 : ℂ))) ^ (k - 1) *
              (1 - (q : ℂ) ^ 2) / (1 - (q : ℂ) * (u2 : ℂ)) ^ 2 =
          (((u2 : ℂ) - (q : ℂ)) / (1 - (q : ℂ) * (u2 : ℂ))) ^ (k - 1) *
            ((((u2 : ℂ) - (q : ℂ)) * (1 - (q : ℂ) * (u2 : ℂ)) +
              (k : ℂ) * (u2 : ℂ) * (1 - (q : ℂ) ^ 2)) / (1 - (q : ℂ) * (u2 : ℂ)) ^ 2) := by
        field_simp [hden]
      rw [hfac, hnum_c, zero_div, mul_zero]
  have h0 : jensenHk k 0 = Real.log (K + 1) := by
    unfold jensenHk
    change Real.log ((K + 1 - (K - 1) * 0 ^ 2 +
      Real.sqrt ((1 - 0 ^ 2) * ((K + 1) ^ 2 - (K - 1) ^ 2 * 0 ^ 2))) / 2) = Real.log (K + 1)
    rw [show (1 - (0 : ℝ) ^ 2) * ((K + 1) ^ 2 - (K - 1) ^ 2 * 0 ^ 2) = (K + 1) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
    congr 1; ring
  have hb_ge2 : 2 ≤ b := by
    have : b - 2 = (K - 1) * (1 - Q) := by dsimp only [b]; ring
    nlinarith
  have hb_le : b ≤ K + 1 := by dsimp only [b]; nlinarith
  have hpos : 0 < jensenHk k q := by unfold jensenHk; exact Real.log_pos (by linarith)
  have hlt : jensenHk k q < Real.log (K + 1) := by
    unfold jensenHk; exact Real.log_lt_log (by linarith) (by linarith)
  exact ⟨hquad, hu2_gt, hqu2, hder, h0, hpos, hlt, by linarith⟩

/--
**Proved:** Exact closed-form specializations of `jensenHk` at `k = 1`, `k = 2`, and `k = 3`.

**Intuition:** Recovers the degree-2, symmetric degree-3, and cubic-fibre degree-4 Jensen
entropy formulas from the single universal formula `jensenHk`.
-/
@[unconditional]
theorem kfold_jensen_specializations (r : ℝ) :
    jensenHk 1 r = Real.log (1 + Real.sqrt (1 - r ^ 2)) ∧
    jensenHk 2 (r ^ 2) =
      Real.log ((3 - r ^ 4 + Real.sqrt ((1 - r ^ 4) * (9 - r ^ 4))) / 2) ∧
    jensenHk 3 (r ^ 3) =
      Real.log (2 - r ^ 6 + Real.sqrt ((1 - r ^ 6) * (4 - r ^ 6))) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold jensenHk; congr 1
    have h4 : (1 - r ^ 2) * ((((1 : ℕ) : ℝ) + 1) ^ 2 - (((1 : ℕ) : ℝ) - 1) ^ 2 * r ^ 2) =
        2 ^ 2 * (1 - r ^ 2) := by norm_num; ring
    rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num; ring
  · unfold jensenHk; congr 1; norm_num; ring_nf
  · unfold jensenHk; congr 1
    have h4 : (1 - (r ^ 3) ^ 2) * ((((3 : ℕ) : ℝ) + 1) ^ 2 - (((3 : ℕ) : ℝ) - 1) ^ 2 * (r ^ 3) ^ 2) =
        2 ^ 2 * ((1 - r ^ 6) * (4 - r ^ 6)) := by norm_num; ring
    rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num; ring

/-!
## Section 6: Negative Control (Wrong Parameter Transport `q = r`)
-/

/--
**Proved:** At `r = 1/2` and `z = 1/2`, `Bk (1/2) 2 (1/2) ^ 2 = 0 ≠ 1/49 = Btilde (1/2) 2 ((1/2) ^ 2)`.

**Intuition:** Using the naive parameter `q = r` instead of `q = r²` breaks the `k = 2`
refinement transport square immediately.
-/
@[unconditional]
theorem wrong_transport_param_control_interior :
    Bk (1 / 2) 2 (1 / 2) ^ 2 = 0 ∧
    Btilde (1 / 2) 2 ((1 / 2 : ℂ) ^ 2) = (1 / 49 : ℂ) ∧
    Bk (1 / 2) 2 (1 / 2) ^ 2 ≠ Btilde (1 / 2) 2 ((1 / 2 : ℂ) ^ 2) := by
  have hL : Bk (1 / 2) 2 (1 / 2) ^ 2 = 0 := by unfold Bk; norm_num
  have hR : Btilde (1 / 2) 2 ((1 / 2 : ℂ) ^ 2) = (1 / 49 : ℂ) := by unfold Btilde; norm_num
  exact ⟨hL, hR, by rw [hL, hR]; norm_num⟩

/--
**Proved:** For `z = ⟨√2 / 2, √2 / 2⟩` on `S¹` (`Complex.normSq z = 1`, `z ^ 2 = Complex.I`),
`Bk (1/2) 2 z ^ 2 ≠ Btilde (1/2) 2 (z ^ 2)`.

**Intuition:** The wrong-parameter defect `q = r ≠ r²` persists on the unit circle `S¹` itself.
-/
@[unconditional]
theorem wrong_transport_param_control_circle :
    let z : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩
    Complex.normSq z = 1 ∧ z ^ 2 = Complex.I ∧
    Bk (1 / 2) 2 z ^ 2 ≠ Btilde (1 / 2) 2 (z ^ 2) := by
  intro z
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hz : Complex.normSq z = 1 := by simp [Complex.normSq_apply, z]; linarith
  have hz2 : z ^ 2 = Complex.I := by
    apply Complex.ext
    · simp [pow_two, z]
    · simp [pow_two, z]; linarith
  refine ⟨hz, hz2, ?_⟩
  rw [kfold_refinement_transport_square, hz2]
  intro heq
  have h1 : (1 - (1 / 4 : ℂ) * Complex.I) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (fun h => by have := congrArg Complex.re h; norm_num at this)
  have h2 : (1 - (1 / 2 : ℂ) * Complex.I) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (fun h => by have := congrArg Complex.re h; norm_num at this)
  have hL : Btilde ((1 / 2 : ℝ) ^ 2) 2 Complex.I =
      (240 / 289 : ℂ) - (161 / 289 : ℂ) * Complex.I := by
    unfold Btilde; norm_num; rw [div_pow, ← mul_div_assoc, div_eq_iff h1]
    apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im]
  have hR : Btilde (1 / 2) 2 Complex.I =
      (24 / 25 : ℂ) + (7 / 25 : ℂ) * Complex.I := by
    unfold Btilde; norm_num; rw [div_pow, ← mul_div_assoc, div_eq_iff h2]
    apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im]
  rw [hL, hR] at heq
  have him := congrArg Complex.im heq
  norm_num at him

/-!
## Section 7: Headline Unconditional Theorem
-/

/--
**Proved:** Unconditional (`𝒱 = ∅`) synthesis bundling the `[z²]/[z³]` Blaschke commutation
expansion and vanishing obstruction (`a = 0 ∧ r = 0`), zero-orbit injectivity under `z ↦ z^m`
(`m ≥ 2`), general `k`-fold refinement transport `Bk r k z ^ k = Btilde (r ^ k) k (z ^ k)` with
centre contraction `(r ^ k) ^ k = r ^ (k * k) < r ^ k` (`0 < r < 1`, `k ≥ 2`), exact `k`-fold
clock-profile conservation on `S¹`, universal `k`-fold Jensen outer root and strict entropy
deficit `0 < jensenHk k q < log (k + 1)` (plus exact `k = 1, 2, 3` specializations), and both
interior and circle `q = r` negative controls.

**Intuition:** Packages the complete commutation rigidity, orbit rigidity, refinement transport,
clock conservation, entropy-deficit structure, and parameter-mismatch controls in one
kernel-checked statement.
-/
@[unconditional]
theorem blaschke_commutation_and_kfold_transport_headline :
    (∀ (a z : ℂ) (r : ℝ),
      1 - star a * z ≠ 0 → 1 - (r : ℂ) ^ 2 * z ^ 2 ≠ 0 →
      1 - star a * blaschkeG r z ≠ 0 → 1 - (r : ℂ) ^ 2 * blaschkeF a z ^ 2 ≠ 0 →
      blaschkeF a (blaschkeG r z) - blaschkeG r (blaschkeF a z) =
        coeff2 a r * z ^ 2 + coeff3 a r * z ^ 3 + z ^ 4 * blaschkeCommRem a r z) ∧
    (∀ (a : ℂ) (r : ℝ), Complex.normSq a < 1 → 0 ≤ r → r < 1 →
      ((coeff2 a r = 0 ∧ coeff3 a r = 0) ↔ (a = 0 ∧ r = 0))) ∧
    (∀ (a : ℂ) (m : ℕ), 0 < Complex.normSq a → Complex.normSq a < 1 → 2 ≤ m →
      Function.Injective (fun k : ℕ => a ^ (m ^ k))) ∧
    (∀ (r : ℝ) (k : ℕ) (z : ℂ), Bk r k z ^ k = Btilde (r ^ k) k (z ^ k)) ∧
    (∀ (r : ℝ) (k : ℕ), 0 < r → r < 1 → 2 ≤ k →
      (r ^ k) ^ k = r ^ (k * k) ∧ r ^ (k * k) < r ^ k) ∧
    (∀ (r : ℝ) (k : ℕ) (z : ℂ), 1 ≤ k → 0 ≤ r → r < 1 → Complex.normSq z = 1 →
      z * BkDeriv r k z / Bk r k z =
        z ^ k * BtildeDeriv (r ^ k) k (z ^ k) / Btilde (r ^ k) k (z ^ k) ∧
      z * BkDeriv r k z / Bk r k z =
        ((1 + (k : ℝ) * (1 - r ^ (2 * k)) / Complex.normSq (z ^ k - (r : ℂ) ^ k) : ℝ) : ℂ)) ∧
    (∀ (k : ℕ) (q : ℝ), 1 ≤ k → 0 < q → q < 1 →
      1 < jensenOuterRoot k q ∧
      0 < jensenHk k q ∧
      jensenHk k q < Real.log ((k : ℝ) + 1) ∧
      0 < Real.log ((k : ℝ) + 1) - jensenHk k q) ∧
    (∀ r : ℝ,
      jensenHk 1 r = Real.log (1 + Real.sqrt (1 - r ^ 2)) ∧
      jensenHk 2 (r ^ 2) =
        Real.log ((3 - r ^ 4 + Real.sqrt ((1 - r ^ 4) * (9 - r ^ 4))) / 2) ∧
      jensenHk 3 (r ^ 3) =
        Real.log (2 - r ^ 6 + Real.sqrt ((1 - r ^ 6) * (4 - r ^ 6)))) ∧
    (Bk (1 / 2) 2 (1 / 2) ^ 2 ≠ Btilde (1 / 2) 2 ((1 / 2 : ℂ) ^ 2) ∧
      Bk (1 / 2) 2 ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ ^ 2 ≠
        Btilde (1 / 2) 2 (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ ^ 2)) := by
  refine ⟨fun a z r hF hG hFG hGF => (blaschke_commutation_taylor hF hG hFG hGF).1,
    fun a r => blaschke_commutation_obstruction,
    fun a m => zero_orbit_complex_injective,
    kfold_refinement_transport_square,
    fun r k hr0 hr1 hk => ⟨(pow_mul r k k).symm, kfold_centre_strict_contraction hr0 hr1 hk⟩,
    fun r k z hk hr0 hr1 hz => ?_,
    fun k q hk hq0 hq1 => ?_,
    kfold_jensen_specializations,
    ⟨wrong_transport_param_control_interior.2.2, wrong_transport_param_control_circle.2.2⟩⟩
  · have h := kfold_clock_profile_conservation hk hr0 hr1 hz
    exact ⟨h.2.2.1, h.2.2.2⟩
  · have h := kfold_jensen_outer_root_and_deficit hk hq0 hq1
    exact ⟨h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end UniversalRelativityCert.FoundingObject.BlaschkeCommutationAndKFoldTransport
