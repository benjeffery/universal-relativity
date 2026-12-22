import UniversalRelativityCert.Frontiers.FiveObserverShearDescentAndVonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Minimum refinement and the prime-power coefficient

**Proved:** Injective block encodings cost the ceiling logarithm. Their
normalised cost converges to log n independently of the branching number.
At prime powers the resulting discounted cost agrees with the measured
cyclotomic coefficient. A cyclic period obeys a different test.
**Intuition:** Block refinement removes the integer rounding cost.

**Scope:** Finite alphabets with separate addresses and joint encoding.
Only a fixed prime power is discounted at a time.
**Verification status:** All injections are allowed, with no prefix or
equivariance constraint. The real logarithmic unit and discount exponent
are supplied. No smooth founder is used.
-/

namespace UniversalRelativityCert.Frontiers.MinimumRefinementAndPrimeWeight

open Filter Topology
open UniversalRelativityCert.Frontiers.FiveObserverShearDescentAndVonMangoldt
open UniversalRelativityCert.Frontiers.SobolevPrimeWeightingAndWeilSquare (weilPrimeWeight)

noncomputable section

/-- **Proved:** The least length of an injective block code is the ceiling
logarithm of its state count. No labelling of the code is chosen.
**Intuition:** Distinct histories require distinct addresses. -/
@[unconditional]
theorem minimum {d : ℕ} (hd : 1 < d) (n k j : ℕ) :
    Nonempty ((Fin k → Fin n) ↪ (Fin j → Fin d)) ↔ Nat.clog d (n^k) ≤ j := by
  rw [Function.Embedding.nonempty_iff_card_le,Nat.clog_le_iff_le_pow hd]
  simp

def cost (d n k : ℕ) : ℝ := (Nat.clog d (n^k) : ℝ) * Real.log d / k

/-- **Proved:** Block cost differs from log n by less than one digit per block. -/
@[unconditional]
theorem rounding {d n k : ℕ} (hd : 1 < d) (hn : 0 < n) (hk : 0 < k) :
    Real.log n ≤ cost d n k ∧ cost d n k < Real.log n + Real.log d / k := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hl := Real.log_pos hd'
  have hk' : (0:ℝ) < k := by positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hz : 0 ≤ Real.logb d ((n^k : ℕ) : ℝ) :=
    Real.logb_nonneg hd' (by push_cast; exact one_le_pow₀ hn')
  have ha := Nat.le_ceil (Real.logb d ((n^k : ℕ) : ℝ))
  have hb := Nat.ceil_lt_add_one hz
  rw [Real.natCeil_logb_natCast,Nat.cast_pow,Real.logb_pow,Real.logb] at ha hb
  unfold cost
  constructor
  · rw [le_div_iff₀ hk']
    rw [← mul_div_assoc] at ha
    linarith [(div_le_iff₀ hl).mp ha]
  · rw [div_lt_iff₀ hk',add_mul,div_mul_cancel₀ _ hk'.ne']
    rw [← mul_div_assoc,← sub_lt_iff_lt_add] at hb
    linarith [(lt_div_iff₀ hl).mp hb]

/-- **Proved:** Every fixed arity above one gives the same asymptotic
cost after measuring a digit in natural logarithmic units.
**Intuition:** The two-leg nine-way and single-leg three-way capacities agree. -/
@[unconditional]
theorem stable {d n : ℕ} (hd : 1 < d) (hn : 0 < n) :
    Tendsto (cost d n) atTop (𝓝 (Real.log n)) := by
  have h : Tendsto (fun k : ℕ ↦ Real.log d / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun k : ℕ ↦ Real.log n + Real.log d / k) atTop (𝓝 (Real.log n)) by
      simpa using h.const_add (Real.log n))
  · filter_upwards [eventually_gt_atTop 0] with k hk using (rounding hd hn hk).1
  · filter_upwards [eventually_gt_atTop 0] with k hk using (rounding hd hn hk).2.le

/-- **Proved:** Pay the cost of a single prime and discount by the cost
of its entire power. The limit is the independently computed Weil coefficient.
**Intuition:** A repeated orbit keeps its primitive length in the numerator. -/
@[unconditional]
theorem prime_weight {d p m : ℕ} (hd : 1 < d) (hp : p.Prime) (hm : 1 ≤ m) (s : ℝ) :
    Tendsto (fun k ↦ cost d p k * Real.exp (-s * cost d (p^m) k))
      atTop (𝓝 (weilPrimeWeight p m s)) := by
  have h := (stable hd hp.pos).mul
    (((stable hd (pow_pos hp.pos m)).const_mul (-s)).rexp)
  obtain ⟨he,hw⟩ := cyclotomic_chord_descent_and_von_mangoldt.2.2.2.1 p m hp hm
  rw [← hw s, he,Real.rpow_def_of_pos (by exact_mod_cast hp.pos),div_eq_mul_inv,
    ← Real.exp_neg]
  rw [Nat.cast_pow,Real.log_pow,show -s * ((m:ℝ)*Real.log p) =
    -(Real.log p * ((m:ℝ)*s)) by ring] at h
  exact h

/-- **Proved:** Ternary cyclic refinement admits only three as a prime
divisor. The distinct primes five and seven both fit in two ternary digits.
**Intuition:** Sufficient capacity does not supply a cyclic quotient. -/
@[unconditional]
theorem period_test {p : ℕ} (hp : p.Prime) :
    ((∃ j : ℕ, p ∣ 3^j) ↔ p = 3) ∧ Nat.clog 3 5 = 2 ∧ Nat.clog 3 7 = 2 := by
  refine ⟨⟨?_,?_⟩,by decide,by decide⟩
  · rintro ⟨j,h⟩
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h)
  · rintro rfl
    exact ⟨1,by simp⟩

/-- **Proved:** At a common fine depth, disjoint cylinders for all labels
require total cylinder weight at most one. This uses joint injectivity of
the extensions, with no chosen order on the labels.
**Intuition:** Discounting by address volume cannot by itself enter the
strictly expanding regime of the disjoint-sheet energy bound. -/
@[unconditional]
theorem cylinder_budget {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 < d)
    (l : ι → ℕ) (j : ℕ) (hl : ∀ i, l i ≤ j)
    (enc : (Σ i, Fin (d^(j-l i))) ↪ Fin (d^j)) :
    ∑ i, (1:ℝ)/(d:ℝ)^(l i) ≤ 1 := by
  have h := Fintype.card_le_of_injective enc enc.injective
  simp only [Fintype.card_sigma,Fintype.card_fin] at h
  have hp : 0 < (d:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ (pow_pos hp j)
  rw [one_mul,Finset.sum_mul]
  have he (i : ι) : 1/(d:ℝ)^l i * (d:ℝ)^j = (d:ℝ)^(j-l i) := by
    rw [div_mul_eq_mul_div,one_mul,div_eq_iff (pow_ne_zero _ hp.ne'),
      ← pow_add,Nat.sub_add_cancel (hl i)]
  simp_rw [he]
  exact_mod_cast h

end

end UniversalRelativityCert.Frontiers.MinimumRefinementAndPrimeWeight
