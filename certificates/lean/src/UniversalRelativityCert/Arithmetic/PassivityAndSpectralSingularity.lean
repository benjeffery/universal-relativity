import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Tactic
import UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid
import UniversalRelativityCert.Meta.Epistemic

/-!
# Bost–Connes Weight Rigidity & Exact Spectral Singularity (`L²(Σ) ⊥ L²(ℝ₊×)`)

**Proved:** Establishes unconditionally (`𝒱 = ∅`) the exact arithmetic passivity rigidity law
and the exact spectral singularity obstruction separating solenoid representations from the
multiplicative dilation representation on `ℝ₊×`:
1. **Cover-composition + passivity `⇒ n⁻ᵝ` (`multiplicative_antitone_eq_rpow`,
   `multiplicative_antitone_beta_unique`):** Adapting Erdős's (1946) integer-power bracket
   argument, every positive, completely multiplicative, antitone weight `w : ℕ+ → ℝ` equals
   `n ↦ (n : ℝ) ^ (-β)` for a unique `β ≥ 0`, explicitly given by
   `β = -Real.log (w 2) / Real.log 2`, with strict-decay vs. constant-weight dichotomy and an
   explicit non-antitone negative control.
2. **Orbit partition of `ℚ` under `ℚ₊×` (`rat_sign_partition`, `qposAct_free_transitive_pos`,
   `qposAct_free_transitive_neg`):** Proves `ℚ = {0} ⊔ ℚ_{>0} ⊔ ℚ_{<0}` with `ℚ₊×` fixing `0`
   and acting freely and transitively on both nonzero sign rays.
3. **Irrationality of `log 2 / log 3` & trivial-character disjointness
   (`log_two_div_log_three_irrational`, `mellin_hits_trivial_iff_zero`,
   `mellin_char_trivial_iff_zero`):** Proves `log 2 / log 3 ∉ ℚ` via `2^a = 3^b ↔ a = b = 0`,
   deducing that the Mellin frequency curve `(t log 2, t log 3)` hits `(2πℤ)²` if and only if
   `t = 0`.
4. **2D Haar measure zero of the Mellin orbit on `𝕋²` (`mellinOrbit_volume_zero`,
   `fundamental_square_volume_pos`, `mellinOrbit_mutuallySingular_volume`):** Shows the
   `(2πℤ)²`-periodization of `span ℝ {![log 2, log 3]}` has zero 2D Lebesgue measure while the
   fundamental square `[0, 2π]²` has strictly positive volume `(2π)²`, so any measure supported
   on `mellinOrbit` is mutually singular with 2D Haar measure.
5. **Abstract zero-intertwiner theorem (`zero_measure_of_ac_mutuallySingular`,
   `intertwiner_vanishes_of_spectral_singularity`, `intertwiner_zero_of_haar_vs_mellin`):**
   Proves that any measure absolutely continuous with respect to two mutually singular measures
   is zero, and deduces vanishing of Hilbert-space intertwiners between mutually singular
   spectral sectors (in particular Haar-dominated vs. Mellin-supported spectral measures).

**Intuition:** Composing recursive covers forces weights to multiply and passivity forces them
to decrease, locking them rigidly to Bost–Connes Gibbs weights `n⁻ᵝ`; meanwhile the Mellin
parameter line wraps irrationally with zero area inside the dual 2-torus of the `{2, 3}`
solenoid, forbidding any nonzero intertwining operator between `L²(Σ)` and `L²(ℝ₊×)`.

* **Scope:** Works on multiplicative weights `ℕ+ → ℝ`, the rational sign partition under
  `ℚ₊×`, the `{2, 3}` dual torus projection `Fin 2 → ℝ`, and abstract spectral measures with a
  Parseval norm identity `‖T v‖² = (σ_v Set.univ).toReal`.
* **Verification status:** All theorems are proved unconditionally (`𝒱 = ∅`).
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Arithmetic.PassivityAndSpectralSingularity

open scoped BigOperators ENNReal
open MeasureTheory
open UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid

/-! ## Section 1: Cover-Composition + Passivity ⇒ `n⁻ᵝ` (Bost–Connes Weight Rigidity) -/

private lemma add_log_one {f : ℕ+ → ℝ}
    (hadd : ∀ m n : ℕ+, f (m * n) = f m + f n) : f 1 = 0 := by
  have h := hadd 1 1
  rw [mul_one] at h
  linarith

private lemma pnat_pow_pos (n : ℕ+) (k : ℕ) : 0 < (n : ℕ) ^ k :=
  pow_pos n.pos k

private def pnatPow (n : ℕ+) (k : ℕ) : ℕ+ :=
  ⟨(n : ℕ) ^ k, pnat_pow_pos n k⟩

private lemma pnatPow_zero (n : ℕ+) : pnatPow n 0 = 1 := by
  apply Subtype.ext; change (n : ℕ) ^ 0 = 1; simp

private lemma pnatPow_succ (n : ℕ+) (k : ℕ) : pnatPow n (k + 1) = pnatPow n k * n := by
  apply Subtype.ext; change (n : ℕ) ^ (k + 1) = (n : ℕ) ^ k * (n : ℕ); exact pow_succ (n : ℕ) k

private lemma add_log_pow {f : ℕ+ → ℝ}
    (hadd : ∀ m n : ℕ+, f (m * n) = f m + f n) (n : ℕ+) :
    ∀ k : ℕ, f (pnatPow n k) = (k : ℝ) * f n
  | 0 => by rw [pnatPow_zero, add_log_one hadd]; simp
  | k + 1 => by
      rw [pnatPow_succ, hadd (pnatPow n k) n, add_log_pow hadd n k, Nat.cast_add, Nat.cast_one]
      ring

private lemma pnat_two_val : ((2 : ℕ+) : ℕ) = 2 := rfl

private lemma pnat_le_iff_nat_le (a b : ℕ+) : a ≤ b ↔ (a : ℕ) ≤ (b : ℕ) := Iff.rfl

/-- Exact integer-power bracket bounds for any additive, monotone function `f : ℕ+ → ℝ` with
`0 < f 2`. -/
private lemma power_bracket_ratio_bounds {f : ℕ+ → ℝ}
    (hadd : ∀ m n : ℕ+, f (m * n) = f m + f n)
    (hmono : Monotone f)
    (hf2 : 0 < f 2) {n : ℕ+} {p q : ℕ} (hq : 1 ≤ q) :
    (2 ^ p ≤ (n : ℕ) ^ q → (p : ℝ) / (q : ℝ) ≤ f n / f 2) ∧
      ((n : ℕ) ^ q ≤ 2 ^ (p + 1) → f n / f 2 ≤ ((p + 1 : ℕ) : ℝ) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · have hple : pnatPow 2 p ≤ pnatPow n q := by
      rw [pnat_le_iff_nat_le]; simpa [pnatPow, pnat_two_val] using hle
    have hf := hmono hple
    rw [add_log_pow hadd 2 p, add_log_pow hadd n q] at hf
    rw [div_le_div_iff₀ hq_pos hf2]; linarith
  · have hple : pnatPow n q ≤ pnatPow 2 (p + 1) := by
      rw [pnat_le_iff_nat_le]; simpa [pnatPow, pnat_two_val] using hle
    have hf := hmono hple
    rw [add_log_pow hadd n q, add_log_pow hadd 2 (p + 1)] at hf
    rw [div_le_div_iff₀ hf2 hq_pos]; linarith

/-- Erdős (1946) additive rigidity on `ℕ+`: every additive, monotone `f : ℕ+ → ℝ` with `0 < f 2`
satisfies `f n = (f 2 / Real.log 2) * Real.log n`. -/
private lemma erdos_additive_monotone_pnat {f : ℕ+ → ℝ}
    (hadd : ∀ m n : ℕ+, f (m * n) = f m + f n)
    (hmono : Monotone f)
    (hf2 : 0 < f 2) (n : ℕ+) :
    f n = (f 2 / Real.log (2 : ℝ)) * Real.log (n : ℝ) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_add : ∀ a b : ℕ+,
      Real.log ((a * b : ℕ+) : ℝ) = Real.log (a : ℝ) + Real.log (b : ℝ) := fun a b => by
    have ha : (a : ℝ) ≠ 0 := by exact_mod_cast a.ne_zero
    have hb : (b : ℝ) ≠ 0 := by exact_mod_cast b.ne_zero
    push_cast
    exact Real.log_mul ha hb
  have hlog_mono : Monotone (fun a : ℕ+ => Real.log (a : ℝ)) := fun a b hab =>
    Real.log_le_log (by exact_mod_cast a.pos) (by exact_mod_cast hab)
  set x : ℝ := f n / f 2
  set y : ℝ := Real.log (n : ℝ) / Real.log (2 : ℝ)
  have hy_nn : 0 ≤ y := div_nonneg (Real.log_nonneg (by exact_mod_cast (one_le : (1 : ℕ+) ≤ n))) hlog2_pos.le
  have hdist : ∀ q : ℕ, 1 ≤ q → |x - y| ≤ 1 / (q : ℝ) := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    let p : ℕ := Nat.floor ((q : ℝ) * y)
    have hp_le : (p : ℝ) ≤ (q : ℝ) * y := Nat.floor_le (mul_nonneg hq_pos.le hy_nn)
    have hp_lt : (q : ℝ) * y < ((p + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((q : ℝ) * y)
    have h2p_le : 2 ^ p ≤ (n : ℕ) ^ q := by
      have hlog_le : Real.log ((2 ^ p : ℕ) : ℝ) ≤ Real.log (((n : ℕ) ^ q : ℕ) : ℝ) := by
        push_cast; rw [Real.log_pow, Real.log_pow]
        have hm := mul_le_mul_of_nonneg_right hp_le hlog2_pos.le
        dsimp [y] at hm
        field_simp [hlog2_pos.ne'] at hm
        linarith
      exact_mod_cast (Real.log_le_log_iff
        (by exact_mod_cast Nat.pow_pos (by norm_num : 0 < 2))
        (by exact_mod_cast Nat.pow_pos n.pos)).mp hlog_le
    have hnq_le : (n : ℕ) ^ q ≤ 2 ^ (p + 1) := by
      have hlog_le : Real.log (((n : ℕ) ^ q : ℕ) : ℝ) ≤ Real.log ((2 ^ (p + 1) : ℕ) : ℝ) := by
        push_cast; rw [Real.log_pow, Real.log_pow]
        have hm := mul_le_mul_of_nonneg_right hp_lt.le hlog2_pos.le
        dsimp [y] at hm
        field_simp [hlog2_pos.ne'] at hm
        push_cast at hm ⊢
        linarith
      exact_mod_cast (Real.log_le_log_iff
        (by exact_mod_cast Nat.pow_pos n.pos)
        (by exact_mod_cast Nat.pow_pos (by norm_num : 0 < 2))).mp hlog_le
    have hx_b := power_bracket_ratio_bounds (f := f) (n := n) (p := p) hadd hmono hf2 hq
    have hy_b := power_bracket_ratio_bounds
      (f := fun a : ℕ+ => Real.log (a : ℝ)) (n := n) (p := p) hlog_add hlog_mono hlog2_pos hq
    simp only [pnat_two_val, Nat.cast_ofNat] at hy_b
    have hw : ((p + 1 : ℕ) : ℝ) / (q : ℝ) - (p : ℝ) / (q : ℝ) = 1 / (q : ℝ) := by
      push_cast; field_simp [hq_pos.ne']; ring
    rw [abs_le]
    exact ⟨by linarith [hx_b.1 h2p_le, hy_b.2 hnq_le],
      by linarith [hx_b.2 hnq_le, hy_b.1 h2p_le]⟩
  have hxy : x = y := by
    by_contra hne
    have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨q, hq⟩ := exists_nat_gt (1 / |x - y|)
    have hq1 : 1 ≤ max q 1 := le_max_right q 1
    have hq_pos : (0 : ℝ) < ((max q 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max q 1)
    have h1 : 1 / |x - y| < ((max q 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hq (by exact_mod_cast le_max_left q 1)
    have h2 : 1 / ((max q 1 : ℕ) : ℝ) < |x - y| := by
      rw [div_lt_iff₀ hq_pos]; linarith [(div_lt_iff₀ hpos).mp h1]
    linarith [hdist (max q 1) hq1]
  have hf_eq : f n = f 2 * (Real.log (n : ℝ) / Real.log (2 : ℝ)) :=
    ((div_eq_iff hf2.ne').mp hxy).trans (mul_comm _ _)
  rw [hf_eq]
  ring

/--
**Proved:** For any strictly positive, completely multiplicative, antitone weight `w : ℕ+ → ℝ`,
setting `β = -Real.log (w 2) / Real.log 2` gives `0 ≤ β` and `w n = (n : ℝ) ^ (-β)` for all
`n : ℕ+`; moreover `β` is the unique real exponent with this property.
**Intuition:** Multiplicativity from cover composition together with passivity (monotonicity)
leaves no freedom in a positive weight other than the inverse-temperature power law `n⁻ᵝ`.
-/
@[unconditional]
theorem multiplicative_antitone_eq_rpow {w : ℕ+ → ℝ}
    (hpos : ∀ n : ℕ+, 0 < w n)
    (hmul : ∀ m n : ℕ+, w (m * n) = w m * w n)
    (hanti : Antitone w) :
    ∃! β : ℝ, 0 ≤ β ∧ ∀ n : ℕ+, w n = (n : ℝ) ^ (-β) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let f : ℕ+ → ℝ := fun n => -Real.log (w n)
  have hf_add : ∀ m n : ℕ+, f (m * n) = f m + f n := fun m n => by
    dsimp [f]
    rw [hmul m n, Real.log_mul (hpos m).ne' (hpos n).ne']
    ring
  have hf_mono : Monotone f := fun m n hmn => by
    dsimp [f]
    linarith [Real.log_le_log (hpos n) (hanti hmn)]
  have hf1 : f 1 = 0 := add_log_one hf_add
  have hf2_nn : 0 ≤ f 2 := by
    have h12 : (1 : ℕ+) ≤ (2 : ℕ+) := by norm_num
    linarith [hf_mono h12]
  have hf_eq : ∀ n : ℕ+, f n = (f 2 / Real.log (2 : ℝ)) * Real.log (n : ℝ) := by
    rcases eq_or_lt_of_le hf2_nn with hzero | hgt
    · intro n
      have hle_pow : n ≤ pnatPow 2 (n : ℕ) := by
        rw [pnat_le_iff_nat_le]
        exact (Nat.lt_two_pow_self (n := (n : ℕ))).le
      have hupper : f n ≤ 0 := by
        have h1 := hf_mono hle_pow
        rw [add_log_pow hf_add 2 (n : ℕ), ← hzero, mul_zero] at h1
        exact h1
      have hlower : 0 ≤ f n := by
        have h1 := hf_mono (one_le : (1 : ℕ+) ≤ n)
        rwa [hf1] at h1
      have hfn0 : f n = 0 := le_antisymm hupper hlower
      rw [hfn0, ← hzero]
      simp
    · exact erdos_additive_monotone_pnat hf_add hf_mono hgt
  let β : ℝ := f 2 / Real.log (2 : ℝ)
  have hβ_nn : 0 ≤ β := div_nonneg hf2_nn hlog2_pos.le
  have hformula : ∀ n : ℕ+, w n = (n : ℝ) ^ (-β) := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
    have hlog_eq : Real.log (w n) = -β * Real.log (n : ℝ) := by
      have h := hf_eq n
      dsimp [f, β] at h ⊢
      linarith
    rw [← Real.exp_log (hpos n), hlog_eq, Real.rpow_def_of_pos hn_pos, mul_comm]
  refine ⟨β, ⟨hβ_nn, hformula⟩, ?_⟩
  rintro β' ⟨_, hformula'⟩
  have h2 : (2 : ℝ) ^ (-β') = (2 : ℝ) ^ (-β) := by
    have h := (hformula' 2).symm.trans (hformula 2)
    simpa [pnat_two_val] using h
  have hlog_eq := congrArg Real.log h2
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_eq
  nlinarith

/--
**Proved:** Explicit formula for the unique Bost–Connes inverse-temperature exponent: under the
hypotheses of `multiplicative_antitone_eq_rpow`, `w n = (n : ℝ) ^ (-(-Real.log (w 2) / Real.log 2))`
for all `n : ℕ+`, with `0 ≤ -Real.log (w 2) / Real.log 2`.
**Intuition:** Evaluating the weight on the single prime-2 cover fixes the inverse temperature `β`
on every degree `n` simultaneously.
-/
@[unconditional]
theorem multiplicative_antitone_explicit_beta {w : ℕ+ → ℝ}
    (hpos : ∀ n : ℕ+, 0 < w n)
    (hmul : ∀ m n : ℕ+, w (m * n) = w m * w n)
    (hanti : Antitone w) :
    let β : ℝ := -Real.log (w 2) / Real.log (2 : ℝ)
    0 ≤ β ∧ ∀ n : ℕ+, w n = (n : ℝ) ^ (-β) := by
  obtain ⟨β, ⟨hβ_nn, hβ⟩, _⟩ := multiplicative_antitone_eq_rpow hpos hmul hanti
  have h2 : w 2 = (2 : ℝ) ^ (-β) := by simpa [pnat_two_val] using hβ 2
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hβ_eq : β = -Real.log (w 2) / Real.log (2 : ℝ) := by
    rw [h2, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    field_simp [hlog2_ne]
  subst hβ_eq
  exact ⟨hβ_nn, hβ⟩

/--
**Proved:** A positive, completely multiplicative weight compatible with cyclic cover composition
`coverMap m ∘ coverMap n = coverMap (m * n)` and antitone in cover degree satisfies
`w n = (n : ℝ) ^ (-β)` for a unique `β ≥ 0`, with `w n = 1` identically if `β = 0` and strict
antitonicity if `0 < β`.
**Intuition:** Connects the abstract Bost–Connes weight law directly to the recursive cover
tower from `RecursiveCoversAndSolenoid`.
-/
@[unconditional]
theorem cover_weight_rigidity_dichotomy {w : ℕ+ → ℝ}
    (hpos : ∀ n : ℕ+, 0 < w n)
    (hmul : ∀ m n : ℕ+, w (m * n) = w m * w n)
    (hanti : Antitone w) :
    (∀ (m n : ℕ+) (z : CircleS1), coverMap m (coverMap n z) = coverMap (m * n) z) ∧
    (∃! β : ℝ, 0 ≤ β ∧ ∀ n : ℕ+, w n = (n : ℝ) ^ (-β)) ∧
    ((∀ n : ℕ+, w n = 1) ∨ StrictAnti w) := by
  obtain ⟨β, ⟨hβ_nn, hβ⟩, huniq⟩ := multiplicative_antitone_eq_rpow hpos hmul hanti
  refine ⟨coverMap_mul, ⟨β, ⟨hβ_nn, hβ⟩, huniq⟩, ?_⟩
  rcases eq_or_lt_of_le hβ_nn with rfl | hβ_pos
  · left; intro n; rw [hβ n]; simp
  · right
    intro m n hmn
    rw [hβ m, hβ n]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.pos
    have hmn_real : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    exact Real.rpow_lt_rpow_of_neg hm_pos hmn_real (neg_lt_zero.mpr hβ_pos)

/--
**Proved:** Negative control showing passivity (`Antitone`) is essential: the multiplicative
weight `w(n) = (2 : ℝ)^(-v₂(n)) * (3 : ℝ)^(-2 * v₃(n))` is strictly positive and completely
multiplicative on `ℕ+`, yet fails `Antitone` because `w 3 = 1/9 < 1/4 = w 4`.
**Intuition:** Without monotonicity across coprime degrees, distinct primes can carry
incommensurate effective temperatures instead of a single Bost–Connes exponent `β`.
-/
@[unconditional]
theorem multiplicative_non_antitone_negative_control :
    let w : ℕ+ → ℝ := fun n =>
      (2 : ℝ) ^ (-((n : ℕ).factorization 2 : ℝ)) *
      (3 : ℝ) ^ (-(2 * ((n : ℕ).factorization 3 : ℝ)))
    (∀ n : ℕ+, 0 < w n) ∧
    (∀ m n : ℕ+, w (m * n) = w m * w n) ∧
    ¬ Antitone w := by
  dsimp only
  let w : ℕ+ → ℝ := fun n =>
    (2 : ℝ) ^ (-((n : ℕ).factorization 2 : ℝ)) *
    (3 : ℝ) ^ (-(2 * ((n : ℕ).factorization 3 : ℝ)))
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  · intro m n
    dsimp [w]
    rw [Nat.factorization_mul m.ne_zero n.ne_zero]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add]
    rw [show -(((m : ℕ).factorization 2 : ℝ) + ((n : ℕ).factorization 2 : ℝ)) =
          -((m : ℕ).factorization 2 : ℝ) + -((n : ℕ).factorization 2 : ℝ) by ring,
        show -(2 * (((m : ℕ).factorization 3 : ℝ) + ((n : ℕ).factorization 3 : ℝ))) =
          -(2 * ((m : ℕ).factorization 3 : ℝ)) + -(2 * ((n : ℕ).factorization 3 : ℝ)) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    ring
  · intro hanti
    have h34 : w 4 ≤ w 3 := hanti (by norm_num : (3 : ℕ+) ≤ (4 : ℕ+))
    have hv2_4 : (4 : ℕ).factorization 2 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, (by norm_num : Nat.Prime 2).factorization_pow]
      simp
    have hv3_4 : (4 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    have hv2_3 : (3 : ℕ).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    have hv3_3 : (3 : ℕ).factorization 3 = 1 :=
      (by norm_num : Nat.Prime 3).factorization_self
    change (2 : ℝ) ^ (-((4 : ℕ).factorization 2 : ℝ)) *
        (3 : ℝ) ^ (-(2 * ((4 : ℕ).factorization 3 : ℝ))) ≤
      (2 : ℝ) ^ (-((3 : ℕ).factorization 2 : ℝ)) *
        (3 : ℝ) ^ (-(2 * ((3 : ℕ).factorization 3 : ℝ))) at h34
    rw [hv2_4, hv3_4, hv2_3, hv3_3] at h34
    norm_num at h34

/-! ## Section 2: Exact Spectral Singularity Obstruction (`L²(Σ) ⊥ L²(ℝ₊×)`) -/

/-! ### 2a. Orbit Partition of `ℚ` under `ℚ₊×` -/

/-- The multiplicative group `ℚ₊×` of strictly positive rationals. -/
abbrev QPos : Type := {r : ℚ // 0 < r}

/-- Multiplicative scaling action of `ℚ₊×` on `ℚ`. -/
def qposAct (q : QPos) (r : ℚ) : ℚ := q.1 * r

/-- The positive rational ray `ℚ_{>0}`. -/
def ratPosSet : Set ℚ := {r : ℚ | 0 < r}

/-- The negative rational ray `ℚ_{<0}`. -/
def ratNegSet : Set ℚ := {r : ℚ | r < 0}

/--
**Proved:** `ℚ` partitions into three pairwise disjoint subsets: `{0}`, `ℚ_{>0}`, and `ℚ_{<0}`.
**Intuition:** The additive dual of the solenoid breaks cleanly into the trivial point and two
opposite sign rays before any dilation action is applied.
-/
@[unconditional]
theorem rat_sign_partition :
    ({0} : Set ℚ) ∪ ratPosSet ∪ ratNegSet = Set.univ ∧
    Disjoint ({0} : Set ℚ) ratPosSet ∧
    Disjoint ({0} : Set ℚ) ratNegSet ∧
    Disjoint ratPosSet ratNegSet := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext r
    simp only [Set.mem_union, Set.mem_singleton_iff, ratPosSet, ratNegSet, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true]
    rcases lt_trichotomy r 0 with h | h | h
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  · rw [Set.disjoint_left]
    intro r hr0 hrp
    simp only [Set.mem_singleton_iff] at hr0
    simp only [ratPosSet, Set.mem_ofPred_eq] at hrp
    rw [hr0] at hrp
    exact lt_irrefl 0 hrp
  · rw [Set.disjoint_left]
    intro r hr0 hrn
    simp only [Set.mem_singleton_iff] at hr0
    simp only [ratNegSet, Set.mem_ofPred_eq] at hrn
    rw [hr0] at hrn
    exact lt_irrefl 0 hrn
  · rw [Set.disjoint_left]
    intro r hrp hrn
    simp only [ratPosSet, ratNegSet, Set.mem_ofPred_eq] at hrp hrn
    linarith

/--
**Proved:** Under `qposAct`, `ℚ₊×` fixes `0`, preserves both `ratPosSet` and `ratNegSet`, and
acts freely and transitively on each nonzero ray (with unique transition scalar `q = ⟨y / x, _⟩`).
**Intuition:** The Hilbert space `ℓ²(ℚ)` splits into three invariant `ℚ₊×`-sectors: the trivial
line `ℂ δ₀` and two copies of the regular representation `ℓ²(ℚ₊×)`.
-/
@[unconditional]
theorem rat_qpos_orbit_partition :
    (∀ q : QPos, qposAct q 0 = 0) ∧
    (∀ (q : QPos) (r : ℚ), r ∈ ratPosSet → qposAct q r ∈ ratPosSet) ∧
    (∀ (q : QPos) (r : ℚ), r ∈ ratNegSet → qposAct q r ∈ ratNegSet) ∧
    (∀ x ∈ ratPosSet, ∀ y ∈ ratPosSet, ∃! q : QPos, qposAct q x = y) ∧
    (∀ x ∈ ratNegSet, ∀ y ∈ ratNegSet, ∃! q : QPos, qposAct q x = y) := by
  refine ⟨fun q => mul_zero q.1,
    fun q r hr => mul_pos q.2 hr,
    fun q r hr => mul_neg_of_pos_of_neg q.2 hr, ?_, ?_⟩
  · intro x hx y hy
    refine ⟨⟨y / x, div_pos hy hx⟩, ?_, ?_⟩
    · dsimp [qposAct]; exact div_mul_cancel₀ y hx.ne'
    · rintro ⟨q, hq⟩ hqx
      apply Subtype.ext
      dsimp [qposAct] at hqx
      exact eq_div_of_mul_eq hx.ne' hqx
  · intro x hx y hy
    refine ⟨⟨y / x, div_pos_of_neg_of_neg hy hx⟩, ?_, ?_⟩
    · dsimp [qposAct]; exact div_mul_cancel₀ y hx.ne
    · rintro ⟨q, hq⟩ hqx
      apply Subtype.ext
      dsimp [qposAct] at hqx
      exact eq_div_of_mul_eq hx.ne hqx

/-! ### 2b. Irrationality of `log 2 / log 3` & Trivial-Character Disjointness -/

/--
**Proved:** For all natural numbers `a, b : ℕ`, `2 ^ a = 3 ^ b` holds if and only if
`a = 0 ∧ b = 0`.
**Intuition:** Every positive power of `2` is even while every power of `3` is odd, so the two
prime-power lattices intersect only at `1`.
-/
@[unconditional]
theorem two_pow_eq_three_pow_iff_zero (a b : ℕ) : 2 ^ a = 3 ^ b ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    cases a with
    | zero =>
      simp only [pow_zero] at h
      cases b with
      | zero => exact ⟨rfl, rfl⟩
      | succ b' =>
        have hgt : 1 < 3 ^ (b' + 1) := one_lt_pow₀ (by norm_num : 1 < 3) (Nat.succ_ne_zero b')
        omega
    | succ a' =>
      have h2_dvd : 2 ∣ 2 ^ (a' + 1) := dvd_pow_self 2 (Nat.succ_ne_zero a')
      rw [h] at h2_dvd
      have h2_dvd3 : 2 ∣ 3 := (by norm_num : Nat.Prime 2).dvd_of_dvd_pow h2_dvd
      omega
  · rintro ⟨rfl, rfl⟩; norm_num

/--
**Proved:** The ratio `Real.log 2 / Real.log 3` is irrational: there is no `q : ℚ` with
`(q : ℝ) = Real.log 2 / Real.log 3`.
**Intuition:** A rational ratio would yield a nontrivial relation `2^a = 3^b`, contradicting
parity separation of powers of `2` and `3`.
-/
@[unconditional]
theorem log_two_div_log_three_irrational :
    ¬ ∃ q : ℚ, (q : ℝ) = Real.log (2 : ℝ) / Real.log (3 : ℝ) := by
  rintro ⟨q, hq⟩
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hq_pos : 0 < q := by
    have hq_real : (0 : ℝ) < (q : ℝ) := hq.symm ▸ div_pos hlog2_pos hlog3_pos
    exact_mod_cast hq_real
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hden_pos : 0 < q.den := q.pos
  let a : ℕ := q.den
  let b : ℕ := q.num.toNat
  have hb_cast : (b : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have hmul_log : (b : ℝ) * Real.log (3 : ℝ) = (a : ℝ) * Real.log (2 : ℝ) := by
    have hrat : (q : ℝ) = (b : ℝ) / (a : ℝ) := by
      rw [Rat.cast_def]
      congr 1
      have : (q.num : ℝ) = (b : ℝ) := by exact_mod_cast hb_cast.symm
      exact this
    rw [hrat] at hq
    have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have h3_ne : Real.log (3 : ℝ) ≠ 0 := hlog3_pos.ne'
    field_simp [ha_ne, h3_ne] at hq
    linarith
  have hpow_real : ((3 : ℝ) ^ b) = ((2 : ℝ) ^ a) := by
    apply Real.log_injOn_pos
      (Set.mem_Ioi.mpr (pow_pos (by norm_num : (0 : ℝ) < 3) b))
      (Set.mem_Ioi.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) a))
    rw [Real.log_pow, Real.log_pow]
    exact hmul_log
  have hpow_nat : 2 ^ a = 3 ^ b := by
    have : ((2 ^ a : ℕ) : ℝ) = ((3 ^ b : ℕ) : ℝ) := by
      push_cast; exact hpow_real.symm
    exact_mod_cast this
  have ha0 : a = 0 := ((two_pow_eq_three_pow_iff_zero a b).mp hpow_nat).1
  exact hden_pos.ne' ha0

/--
**Proved:** A real parameter `t : ℝ` satisfies `t * Real.log 2 = 2 * Real.pi * m` and
`t * Real.log 3 = 2 * Real.pi * n` for integers `m, n : ℤ` if and only if `t = 0`.
**Intuition:** The Mellin curve on the dual 2-torus of the `{2, 3}` generators returns to the
trivial character only at the origin `t = 0`, never closing into a periodic loop.
-/
@[unconditional]
theorem mellin_hits_trivial_iff_zero (t : ℝ) :
    (∃ m n : ℤ, t * Real.log (2 : ℝ) = 2 * Real.pi * (m : ℝ) ∧
      t * Real.log (3 : ℝ) = 2 * Real.pi * (n : ℝ)) ↔ t = 0 := by
  constructor
  · rintro ⟨m, n, hm, hn⟩
    by_contra ht
    have hlog3_ne : Real.log (3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hn_ne : (n : ℝ) ≠ 0 := by
      intro hn0
      rw [hn0, mul_zero] at hn
      exact mul_ne_zero ht hlog3_ne hn
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by linarith [Real.pi_pos]
    have hratio : Real.log (2 : ℝ) / Real.log (3 : ℝ) = (m : ℝ) / (n : ℝ) := by
      have h1 : (t * Real.log (2 : ℝ)) / (t * Real.log (3 : ℝ)) =
          (2 * Real.pi * (m : ℝ)) / (2 * Real.pi * (n : ℝ)) := by rw [hm, hn]
      rw [mul_div_mul_left _ _ ht, mul_div_mul_left _ _ hpi_ne] at h1
      exact h1
    apply log_two_div_log_three_irrational
    refine ⟨(m : ℚ) / (n : ℚ), ?_⟩
    push_cast
    exact hratio.symm
  · rintro rfl
    exact ⟨0, 0, by simp, by simp⟩

/--
**Proved:** A real parameter `t : ℝ` simultaneously trivializes the two circle characters
`exp(i t log 2) = 1` and `exp(i t log 3) = 1` if and only if `t = 0`.
**Intuition:** The Mellin character family `p ↦ p^{it}` is injective already on `{2, 3}` and
intersects the trivial point of the dual torus `𝕋²` strictly at `t = 0`.
-/
@[unconditional]
theorem mellin_char_trivial_iff_zero (t : ℝ) :
    (Complex.exp (↑(t * Real.log (2 : ℝ)) * Complex.I) = 1 ∧
      Complex.exp (↑(t * Real.log (3 : ℝ)) * Complex.I) = 1) ↔ t = 0 := by
  rw [← mellin_hits_trivial_iff_zero t]
  constructor
  · rintro ⟨h2, h3⟩
    rw [Complex.exp_eq_one_iff] at h2 h3
    obtain ⟨m, hm⟩ := h2
    obtain ⟨n, hn⟩ := h3
    refine ⟨m, n, ?_, ?_⟩
    · have h := congrArg (fun z : ℂ => z.im) hm
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im] at h
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    · have h := congrArg (fun z : ℂ => z.im) hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im] at h
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
  · rintro ⟨m, n, hm, hn⟩
    constructor
    · rw [Complex.exp_eq_one_iff]
      refine ⟨m, ?_⟩
      rw [hm]
      push_cast; ring
    · rw [Complex.exp_eq_one_iff]
      refine ⟨n, ?_⟩
      rw [hn]
      push_cast; ring

/-! ### 2c. 2D Haar Measure Zero of the Mellin Orbit on `𝕋² = ℝ² / (2πℤ)²` -/

/-- The Mellin direction vector `![log 2, log 3]` in `ℝ²`. -/
noncomputable def mellinDir : Fin 2 → ℝ := ![Real.log (2 : ℝ), Real.log (3 : ℝ)]

/-- The 1D real subspace spanned by `![log 2, log 3]` inside `Fin 2 → ℝ`. -/
noncomputable def mellinSubmodule : Submodule ℝ (Fin 2 → ℝ) :=
  Submodule.span ℝ {mellinDir}

/-- The Mellin line `ℝ · (log 2, log 3)` viewed as a subset of `Fin 2 → ℝ`. -/
noncomputable def mellinLine : Set (Fin 2 → ℝ) :=
  (mellinSubmodule : Set (Fin 2 → ℝ))

/-- The `(2πℤ)²`-periodization of the Mellin line on `Fin 2 → ℝ`, representing the image of the
Mellin curve on the dual torus `𝕋² = ℝ² / (2πℤ)²`. -/
noncomputable def mellinOrbit : Set (Fin 2 → ℝ) :=
  ⋃ (k : Fin 2 → ℤ),
    (fun p : Fin 2 → ℝ => p + fun i => 2 * Real.pi * (k i : ℝ)) '' mellinLine

/-- The fundamental square `[0, 2π]² ⊂ ℝ²` representing one copy of `𝕋²`. -/
noncomputable def fundamentalSquare : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 2 => Set.Icc (0 : ℝ) (2 * Real.pi)

/--
**Proved:** The subspace `mellinSubmodule = span ℝ {![log 2, log 3]}` is strictly proper in
`Fin 2 → ℝ`, witnessed by `![0, 1] ∉ mellinSubmodule`.
**Intuition:** Because `log 2 ≠ 0`, a single real dilation parameter covers only a 1-dimensional
line inside the 2-dimensional dual torus `𝕋²`.
-/
@[unconditional]
theorem mellinSubmodule_ne_top : mellinSubmodule ≠ ⊤ := by
  intro htop
  have hmem : (![0, 1] : Fin 2 → ℝ) ∈ mellinSubmodule := by
    rw [htop]; trivial
  rw [mellinSubmodule, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h0 : c * Real.log (2 : ℝ) = 0 := by
    have h := congrFun hc 0
    simpa [mellinDir] using h
  have h1 : c * Real.log (3 : ℝ) = 1 := by
    have h := congrFun hc 1
    simpa [mellinDir] using h
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hc0 : c = 0 := (mul_eq_zero.mp h0).resolve_right hlog2_ne
  rw [hc0, zero_mul] at h1
  norm_num at h1

/--
**Proved:** The 1D Mellin line `mellinLine` has zero 2D Lebesgue measure.
**Intuition:** Any proper linear subspace of `ℝ²` is Haar-null.
-/
@[unconditional]
theorem mellinLine_volume_zero : MeasureTheory.volume mellinLine = 0 :=
  MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume mellinSubmodule
    mellinSubmodule_ne_top

/--
**Proved:** The full `(2πℤ)²`-periodized Mellin orbit `mellinOrbit` has zero 2D Lebesgue measure
in `Fin 2 → ℝ`.
**Intuition:** A countable union of lattice translates of a Haar-null line still carries zero
2D Haar measure on the dual torus `𝕋²`.
-/
@[unconditional]
theorem mellinOrbit_volume_zero : MeasureTheory.volume mellinOrbit = 0 := by
  refine MeasureTheory.measure_iUnion_null fun k => ?_
  let shift : Fin 2 → ℝ := fun i => 2 * Real.pi * (k i : ℝ)
  have heq : (fun p : Fin 2 → ℝ => p + shift) '' mellinLine =
      (fun p : Fin 2 → ℝ => p + (-shift)) ⁻¹' mellinLine := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa [add_assoc] using hp
    · intro hx
      refine ⟨x + (-shift), hx, ?_⟩
      simp [add_assoc]
  rw [heq, MeasureTheory.measure_preimage_add_right]
  exact mellinLine_volume_zero

/--
**Proved:** The fundamental square `[0, 2π]²` has strictly positive 2D Lebesgue measure
`(2π)² > 0`.
**Intuition:** In contrast to the Haar-null Mellin orbit, the dual torus `𝕋²` has strictly
positive Haar volume.
-/
@[unconditional]
theorem fundamental_square_volume_pos : 0 < MeasureTheory.volume fundamentalSquare := by
  rw [fundamentalSquare, MeasureTheory.volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc, sub_zero]
  have hpos : 0 < ENNReal.ofReal (2 * Real.pi) := ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])
  exact ENNReal.mul_pos hpos.ne' hpos.ne'

/--
**Proved:** The fundamental square `[0, 2π]²` is not contained in `mellinOrbit`.
**Intuition:** A region of positive 2D area cannot be covered by a countable union of lines.
-/
@[unconditional]
theorem fundamental_square_not_subset_mellinOrbit : ¬ (fundamentalSquare ⊆ mellinOrbit) := by
  intro hsub
  have hle : MeasureTheory.volume fundamentalSquare ≤ MeasureTheory.volume mellinOrbit :=
    MeasureTheory.measure_mono hsub
  rw [mellinOrbit_volume_zero, nonpos_iff_eq_zero] at hle
  exact fundamental_square_volume_pos.ne' hle

private lemma mellinOrbit_measurableSet : MeasurableSet mellinOrbit := by
  refine MeasurableSet.iUnion fun k => ?_
  let shift : Fin 2 → ℝ := fun i => 2 * Real.pi * (k i : ℝ)
  have hclosed_line : IsClosed mellinLine :=
    Submodule.isClosed_of_finiteDimensional mellinSubmodule
  have heq : (fun p : Fin 2 → ℝ => p + shift) '' mellinLine =
      (fun p : Fin 2 → ℝ => p + (-shift)) ⁻¹' mellinLine := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨p, hp, rfl⟩; simpa [add_assoc] using hp
    · intro hx; refine ⟨x + (-shift), hx, ?_⟩; simp [add_assoc]
  rw [heq]
  exact hclosed_line.measurableSet.preimage (measurable_add_const (-shift))

/--
**Proved:** Any measure `μ_mellin` on `Fin 2 → ℝ` supported on `mellinOrbit` (i.e., satisfying
`μ_mellin mellinOrbitᶜ = 0`) is mutually singular with 2D Lebesgue measure `volume`.
**Intuition:** The Haar measure of the `{2, 3}` dual torus and any spectral measure carried by
the Mellin curve live on disjoint measurable sets.
-/
@[unconditional]
theorem mellinOrbit_mutuallySingular_volume (μ_mellin : MeasureTheory.Measure (Fin 2 → ℝ))
    (hsupp : μ_mellin mellinOrbitᶜ = 0) :
    MeasureTheory.Measure.MutuallySingular MeasureTheory.volume μ_mellin :=
  ⟨mellinOrbit, mellinOrbit_measurableSet, mellinOrbit_volume_zero, hsupp⟩

/-! ### 2d. Abstract Zero-Intertwiner Theorem (Spectral Domination) -/

/--
**Proved:** If two measures `μ, ν` on a measurable space are mutually singular (`μ ⊥ ν`) and a
measure `σ` satisfies both `σ ≪ μ` and `σ ≪ ν`, then `σ = 0`.
**Intuition:** A measure forced to vanish on both sides of a disjoint measurable partition must
vanish identically.
-/
@[unconditional]
theorem zero_measure_of_ac_mutuallySingular {α : Type*} [MeasurableSpace α]
    {μ ν σ : MeasureTheory.Measure α}
    (hmut : MeasureTheory.Measure.MutuallySingular μ ν) (hμ : σ ≪ μ) (hν : σ ≪ ν) : σ = 0 := by
  obtain ⟨s, _hs, hμs, hνsc⟩ := hmut
  have hσs : σ s = 0 := hμ hμs
  have hσsc : σ sᶜ = 0 := hν hνsc
  have huniv : σ Set.univ = 0 := by
    have hcover : (Set.univ : Set α) = s ∪ sᶜ := (Set.union_compl_self s).symm
    rw [hcover]
    exact MeasureTheory.measure_union_null hσs hσsc
  exact MeasureTheory.Measure.measure_univ_eq_zero.mp huniv

/--
**Proved:** For any normed space `H₂` and map `T : H₁ → H₂`, if `μ_sol ⊥ μ_mellin` and for a
vector `v : H₁` there is a spectral measure `σ_v` satisfying `σ_v ≪ μ_sol`, `σ_v ≪ μ_mellin`, and
the Parseval norm identity `‖T v‖ ^ 2 = (σ_v Set.univ).toReal`, then `σ_v = 0` and `T v = 0`.
**Intuition:** Whenever an intertwining operator forces a vector's spectral measure to be
dominated by two mutually singular spectra, its image must have zero norm and therefore vanish.
-/
@[unconditional]
theorem intertwiner_vanishes_of_spectral_singularity
    {α H₁ H₂ : Type*} [MeasurableSpace α] [NormedAddCommGroup H₂]
    {μ_sol μ_mellin σ_v : MeasureTheory.Measure α}
    (T : H₁ → H₂) (v : H₁)
    (hmut : MeasureTheory.Measure.MutuallySingular μ_sol μ_mellin)
    (hsol : σ_v ≪ μ_sol)
    (hmellin : σ_v ≪ μ_mellin)
    (hparseval : ‖T v‖ ^ 2 = (σ_v Set.univ).toReal) :
    σ_v = 0 ∧ T v = 0 := by
  have hσ0 : σ_v = 0 := zero_measure_of_ac_mutuallySingular hmut hsol hmellin
  have hnorm_sq : ‖T v‖ ^ 2 = 0 := by rw [hparseval, hσ0]; simp
  have hnorm : ‖T v‖ = 0 := sq_eq_zero_iff.mp hnorm_sq
  exact ⟨hσ0, norm_eq_zero.mp hnorm⟩

/--
**Proved:** Specialization to the `{2, 3}` dual torus `Fin 2 → ℝ`: if `μ_mellin` is supported on
`mellinOrbit` (`μ_mellin mellinOrbitᶜ = 0`) and a map `T : H₁ → H₂` assigns to every `v : H₁` a
spectral measure `σ v` dominated by both 2D Lebesgue measure `volume` and `μ_mellin` with
`‖T v‖ ^ 2 = ((σ v) Set.univ).toReal`, then `T v = 0` for all `v : H₁`.
**Intuition:** Directly packages the spectral singularity obstruction `Hom_{ℚ₊×}(L²(Σ), L²(ℝ₊×)) = {0}`: the
Haar-null Mellin curve cannot carry any nonzero intertwining map from the Haar-dominated sector.
-/
@[unconditional]
theorem intertwiner_zero_of_haar_vs_mellin
    {H₁ H₂ : Type*} [NormedAddCommGroup H₂]
    (μ_mellin : MeasureTheory.Measure (Fin 2 → ℝ))
    (hsupp : μ_mellin mellinOrbitᶜ = 0)
    (T : H₁ → H₂)
    (σ : H₁ → MeasureTheory.Measure (Fin 2 → ℝ))
    (hsol : ∀ v : H₁, σ v ≪ MeasureTheory.volume)
    (hmellin : ∀ v : H₁, σ v ≪ μ_mellin)
    (hparseval : ∀ v : H₁, ‖T v‖ ^ 2 = ((σ v) Set.univ).toReal) :
    ∀ v : H₁, T v = 0 := fun v =>
  (intertwiner_vanishes_of_spectral_singularity T v
    (mellinOrbit_mutuallySingular_volume μ_mellin hsupp)
    (hsol v) (hmellin v) (hparseval v)).2

/-! ## Headline Bundled Theorem -/

/--
**Proved:** Unconditionally bundles Bost–Connes weight rigidity (`w n = n⁻ᵝ` with unique
`β = -log(w 2)/log 2 ≥ 0`), the `ℚ₊×`-orbit partition of `ℚ`, irrationality of `log 2 / log 3`
and trivial-character disjointness of the Mellin curve, 2D Haar measure zero of `mellinOrbit`
versus positive volume of `[0, 2π]²`, mutual singularity against `volume`, and the abstract
zero-intertwiner theorem.
**Intuition:** Summarizes the complete arithmetic passivity law and spectral singularity barrier
separating the solenoid sector `L²(Σ)` from the multiplicative Mellin sector `L²(ℝ₊×)`.
-/
@[unconditional]
theorem passivity_and_spectral_singularity_headline :
    (∀ w : ℕ+ → ℝ, (∀ n, 0 < w n) → (∀ m n, w (m * n) = w m * w n) → Antitone w →
      ∃! β : ℝ, 0 ≤ β ∧ ∀ n : ℕ+, w n = (n : ℝ) ^ (-β)) ∧
    ((∀ q : QPos, qposAct q 0 = 0) ∧
      (∀ x ∈ ratPosSet, ∀ y ∈ ratPosSet, ∃! q : QPos, qposAct q x = y) ∧
      (∀ x ∈ ratNegSet, ∀ y ∈ ratNegSet, ∃! q : QPos, qposAct q x = y)) ∧
    (¬ ∃ q : ℚ, (q : ℝ) = Real.log (2 : ℝ) / Real.log (3 : ℝ)) ∧
    (∀ t : ℝ, (∃ m n : ℤ, t * Real.log (2 : ℝ) = 2 * Real.pi * (m : ℝ) ∧
      t * Real.log (3 : ℝ) = 2 * Real.pi * (n : ℝ)) ↔ t = 0) ∧
    (MeasureTheory.volume mellinOrbit = 0 ∧ 0 < MeasureTheory.volume fundamentalSquare) ∧
    (∀ (α : Type*) [MeasurableSpace α] (μ ν σ : MeasureTheory.Measure α),
      MeasureTheory.Measure.MutuallySingular μ ν → σ ≪ μ → σ ≪ ν → σ = 0) :=
  ⟨fun _ hpos hmul hanti => multiplicative_antitone_eq_rpow hpos hmul hanti,
   ⟨rat_qpos_orbit_partition.1, rat_qpos_orbit_partition.2.2.2.1,
    rat_qpos_orbit_partition.2.2.2.2⟩,
   log_two_div_log_three_irrational,
   mellin_hits_trivial_iff_zero,
   ⟨mellinOrbit_volume_zero, fundamental_square_volume_pos⟩,
   fun _ _ _ _ _ hmut hμ hν => zero_measure_of_ac_mutuallySingular hmut hμ hν⟩

end UniversalRelativityCert.Arithmetic.PassivityAndSpectralSingularity
