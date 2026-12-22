import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# All-Infinities Log-Covolume Balance (`∞_ℝ ∪ {∞_p}`)

**Proved:** Establishes an unconditional (`@[unconditional]`, `𝒱 = ∅`) Lean 4.36.0
formalisation of all-infinities log-covolume balance anchored in `∞_ℝ ∪ {∞_p}`:
for any finite family of positive real embeddings `σ : Fin f → ℝ` with rational norm
`N : ℚˣ` (`((N : ℚ) : ℝ) = ∏ i, σ i`) and any finite prime set `S` covering
`ratPrimeSupport N`, `∑ i, Real.log (σ i) + ∑ p ∈ S, padicLogNorm p N = 0` follows
directly from `scalar_product_formula`. Specialises to `f = 1` (`ℚ`, `ℚ(i)`, `ℚ(ω)`)
and `f = 2` (`ℚ(√2)`), paired with exact negative controls proving that dropping any
single non-unit Archimedean observer `σ j ≠ 1` or any single finite prime
`p₀ ∈ ratPrimeSupport N` leaves an exact nonzero residual.

**Intuition:** Every infinite real embedding and every finite prime dividing the
rational norm carries independent balance data; omitting any single place breaks the
global product formula.

* **Scope:** Finite positive real-embedding norm families over `ℚˣ`, together with
  concrete norm witnesses for `ℚ`, `ℚ(i)`, `ℚ(ω)`, and `ℚ(√2)`.
* **Verification status:** Every exported theorem in this module is tagged
  `@[unconditional]` with empty variation surface (`𝒱 = ∅`).
-/

namespace UniversalRelativityCert.Arithmetic.AllInfinitiesLogCovolumeBalance

open BigOperators Finset
open UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy

/-! ## All-Infinities Log-Covolume Balance and Drop Controls
-/

/--
**Proved:** For any `f : ℕ`, positive real embeddings `σ : Fin f → ℝ`, rational norm
`N : ℚˣ` satisfying `((N : ℚ) : ℝ) = ∏ i, σ i`, and finite prime set `S` covering
`ratPrimeSupport N`, the sum of Archimedean log-embeddings plus `p`-adic log-norms
equals `0`.

**Intuition:** Expresses exact balance across all infinite and finite places
`∞_ℝ ∪ {∞_p}` from the scalar rational product formula.
-/
@[unconditional]
theorem all_infinities_log_covolume_balance {f : ℕ} (σ : Fin f → ℝ)
    (hpos : ∀ i, 0 < σ i) (N : ℚˣ) (hnorm : ((N : ℚ) : ℝ) = ∏ i : Fin f, σ i)
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport N ⊆ S) :
    ∑ i : Fin f, Real.log (σ i) + ∑ p ∈ S, padicLogNorm p N = 0 := by
  have hprod_pos : 0 < ∏ i : Fin f, σ i := Finset.prod_pos (fun i _ => hpos i)
  have harch : archLogNorm N = ∑ i : Fin f, Real.log (σ i) := by
    unfold archLogNorm
    rw [hnorm, abs_of_pos hprod_pos, Real.log_prod (fun i _ => (hpos i).ne')]
  rw [← harch]
  exact scalar_product_formula N S hprime hsub

/--
**Proved:** Specialisation of `all_infinities_log_covolume_balance` to `f = 1`: for any
positive real `σ` with `((N : ℚ) : ℝ) = σ` and `ratPrimeSupport N ⊆ S`,
`Real.log σ + ∑ p ∈ S, padicLogNorm p N = 0`.
-/
@[unconditional]
theorem all_infinities_balance_f1 (σ : ℝ) (hpos : 0 < σ) (N : ℚˣ)
    (hnorm : ((N : ℚ) : ℝ) = σ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport N ⊆ S) :
    Real.log σ + ∑ p ∈ S, padicLogNorm p N = 0 := by
  have h := all_infinities_log_covolume_balance (f := 1) (fun _ => σ) (fun _ => hpos) N
    (by simpa using hnorm) S hprime hsub
  simpa using h

/--
**Proved:** Specialisation of `all_infinities_log_covolume_balance` to `f = 2`: for any
positive reals `σ₁, σ₂` with `((N : ℚ) : ℝ) = σ₁ * σ₂` and `ratPrimeSupport N ⊆ S`,
`Real.log σ₁ + Real.log σ₂ + ∑ p ∈ S, padicLogNorm p N = 0`.
-/
@[unconditional]
theorem all_infinities_balance_f2 (σ₁ σ₂ : ℝ) (hpos₁ : 0 < σ₁) (hpos₂ : 0 < σ₂)
    (N : ℚˣ) (hnorm : ((N : ℚ) : ℝ) = σ₁ * σ₂) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport N ⊆ S) :
    Real.log σ₁ + Real.log σ₂ + ∑ p ∈ S, padicLogNorm p N = 0 := by
  let σ : Fin 2 → ℝ := ![σ₁, σ₂]
  have hpos : ∀ i : Fin 2, 0 < σ i := by
    intro i; fin_cases i <;> assumption
  have h := all_infinities_log_covolume_balance σ hpos N
    (by simpa [σ, Fin.prod_univ_two] using hnorm) S hprime hsub
  simpa [σ, Fin.sum_univ_two] using h

/--
Helper: prime factors of a prime `p` equal `{p}`.
-/
private theorem primeFactors_eq_singleton {p : ℕ} (hp : p.Prime) : p.primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hqd, _⟩
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqd
  · rintro rfl
    exact ⟨hp, dvd_rfl, hp.ne_zero⟩

/--
Helper showing that `ratPrimeSupport` of `natToRatUnit` of a prime `p` is `{p}`.
-/
private theorem ratPrimeSupport_natToRatUnit_prime {p : ℕ} (hp : p.Prime) :
    ratPrimeSupport (natToRatUnit hp.ne_zero) = {p} := by
  rw [ratPrimeSupport_natToRatUnit hp.ne_zero]
  exact primeFactors_eq_singleton hp

/--
Norm form `N_{ℚ(i)/ℚ}(a + bi) = a² + b²`.
-/
def normQi (a b : ℤ) : ℤ := a ^ 2 + b ^ 2

/--
Norm form `N_{ℚ(ω)/ℚ}(a + bω) = a² - ab + b²` (for `ω² + ω + 1 = 0`).
-/
def normQw (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/--
**Proved:** Concrete `f = 1` all-infinities balance witnesses for `ℚ` (`N = 6`,
`N = 2/3`), `ℚ(i)` (`normQi 2 1 = 5`), and `ℚ(ω)` (`normQw 3 1 = 7`), matching exact
norm evaluations.

**Intuition:** Exhibits the `f = 1` Archimedean-plus-`p`-adic cancellation on rational
and imaginary-quadratic norm witnesses.
-/
@[unconditional]
theorem all_infinities_balance_f1_witnesses :
    let q6 : ℚˣ := natToRatUnit (by norm_num : (6 : ℕ) ≠ 0)
    let q5 : ℚˣ := natToRatUnit (by norm_num : (5 : ℕ) ≠ 0)
    let q7 : ℚˣ := natToRatUnit (by norm_num : (7 : ℕ) ≠ 0)
    let q23 : ℚˣ := Units.mk0 ((2 : ℚ) / 3) (by norm_num)
    normQi 2 1 = 5 ∧
    normQw 3 1 = 7 ∧
    (Real.log 6 + (padicLogNorm 2 q6 + padicLogNorm 3 q6) = 0) ∧
    (Real.log 5 + padicLogNorm 5 q5 = 0) ∧
    (Real.log 7 + padicLogNorm 7 q7 = 0) ∧
    (Real.log ((2 : ℝ) / 3) + (padicLogNorm 2 q23 + padicLogNorm 3 q23) = 0) := by
  intro q6 q5 q7 q23
  have h23_sub : ratPrimeSupport q23 ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    unfold ratPrimeSupport ratSupportNat at hp
    have hq23 : (q23 : ℚ) = 2 / 3 := rfl
    have hnum : ((2 : ℚ) / 3).num = 2 := by norm_num
    have hden : ((2 : ℚ) / 3).den = 3 := by norm_num
    rw [hq23, hnum, hden] at hp
    have hnat : (2 : ℤ).natAbs * 3 = 2 * 3 := by decide
    rw [hnat, Nat.primeFactors_mul (by norm_num) (by norm_num),
      primeFactors_eq_singleton Nat.prime_two, primeFactors_eq_singleton Nat.prime_three] at hp
    simpa using hp
  have h6_sub : ratPrimeSupport q6 ⊆ ({2, 3} : Finset ℕ) := by
    rw [ratPrimeSupport_natToRatUnit (by norm_num : (6 : ℕ) ≠ 0)]
    have : (6 : ℕ) = 2 * 3 := by norm_num
    rw [this, Nat.primeFactors_mul (by norm_num) (by norm_num),
      primeFactors_eq_singleton Nat.prime_two, primeFactors_eq_singleton Nat.prime_three]
    intro p hp; simpa using hp
  have hp23 : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
    intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide
  refine ⟨by norm_num [normQi], by norm_num [normQw], ?_, ?_, ?_, ?_⟩
  · have h := all_infinities_balance_f1 6 (by norm_num) q6 (by simp [q6, natToRatUnit])
      {2, 3} hp23 h6_sub
    simpa [Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)] using h
  · have h := all_infinities_balance_f1 5 (by norm_num) q5 (by simp [q5, natToRatUnit])
      {5} (by intro p hp; simp at hp; subst hp; decide)
      (by rw [ratPrimeSupport_natToRatUnit_prime (by decide : Nat.Prime 5)])
    simpa using h
  · have h := all_infinities_balance_f1 7 (by norm_num) q7 (by simp [q7, natToRatUnit])
      {7} (by intro p hp; simp at hp; subst hp; decide)
      (by rw [ratPrimeSupport_natToRatUnit_prime (by decide : Nat.Prime 7)])
    simpa using h
  · have h := all_infinities_balance_f1 ((2 : ℝ) / 3) (by norm_num) q23
      (by simp [q23]) {2, 3} hp23 h23_sub
    simpa [Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)] using h

/--
**Proved:** Concrete `f = 2` all-infinities balance witnesses for `F = ℚ(√2)` under its
two real embeddings `σ₁(a, b) = a + b √2` and `σ₂(a, b) = a - b √2`: for `α = 3 + √2`
(norm `7`) and the fundamental unit square `ε² = 3 + 2√2` (norm `1`).

**Intuition:** Demonstrates that both real infinite observers of `ℚ(√2)` enter the
global product formula symmetrically alongside the finite places.
-/
@[unconditional]
theorem all_infinities_balance_sqrt2_witnesses :
    let q7 : ℚˣ := natToRatUnit (by norm_num : (7 : ℕ) ≠ 0)
    let σ₁ : ℝ := 3 + Real.sqrt 2
    let σ₂ : ℝ := 3 - Real.sqrt 2
    let u₁ : ℝ := 3 + 2 * Real.sqrt 2
    let u₂ : ℝ := 3 - 2 * Real.sqrt 2
    (0 < σ₁ ∧ 0 < σ₂ ∧ σ₁ * σ₂ = 7) ∧
    (Real.log σ₁ + Real.log σ₂ + padicLogNorm 7 q7 = 0) ∧
    (0 < u₁ ∧ 0 < u₂ ∧ u₁ * u₂ = 1) ∧
    (Real.log u₁ + Real.log u₂ = 0) := by
  intro q7 σ₁ σ₂ u₁ u₂
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt3 : Real.sqrt 2 < 3 := by
    nlinarith [Real.sqrt_nonneg 2, hsq]
  have hlt32 : 2 * Real.sqrt 2 < 3 := by
    nlinarith [Real.sqrt_nonneg 2, hsq]
  have hσ₁ : 0 < σ₁ := by dsimp [σ₁]; linarith [Real.sqrt_nonneg 2]
  have hσ₂ : 0 < σ₂ := by dsimp [σ₂]; linarith
  have hσp : σ₁ * σ₂ = 7 := by dsimp [σ₁, σ₂]; nlinarith [hsq]
  have hu₁ : 0 < u₁ := by dsimp [u₁]; linarith [Real.sqrt_nonneg 2]
  have hu₂ : 0 < u₂ := by dsimp [u₂]; linarith
  have hup : u₁ * u₂ = 1 := by dsimp [u₁, u₂]; nlinarith [hsq]
  refine ⟨⟨hσ₁, hσ₂, hσp⟩, ?_, ⟨hu₁, hu₂, hup⟩, ?_⟩
  · have h := all_infinities_balance_f2 σ₁ σ₂ hσ₁ hσ₂ q7
      (by simp [q7, natToRatUnit, hσp]) {7}
      (by intro p hp; simp at hp; subst hp; decide)
      (by rw [ratPrimeSupport_natToRatUnit_prime (by decide : Nat.Prime 7)])
    simpa using h
  · have h := all_infinities_balance_f2 u₁ u₂ hu₁ hu₂ 1
      (by simp [hup]) ∅ (by simp) (by simp [ratPrimeSupport, ratSupportNat])
    simpa using h

/--
**Proved:** Negative control (dropped Archimedean observer): removing any single
embedding `j : Fin f` with `σ j ≠ 1` leaves exact nonzero residual `-Real.log (σ j) ≠ 0`.

**Intuition:** Every infinite place carries independent balance data; omitting a
non-unit Archimedean observer destroys the product formula.
-/
@[unconditional]
theorem drop_archimedean_fin_breaks_balance {f : ℕ} (σ : Fin f → ℝ)
    (hpos : ∀ i, 0 < σ i) (N : ℚˣ) (hnorm : ((N : ℚ) : ℝ) = ∏ i : Fin f, σ i)
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport N ⊆ S)
    (j : Fin f) (hne : σ j ≠ 1) :
    ((∑ i ∈ Finset.univ.erase j, Real.log (σ i)) + ∑ p ∈ S, padicLogNorm p N =
      -Real.log (σ j)) ∧
    ((∑ i ∈ Finset.univ.erase j, Real.log (σ i)) + ∑ p ∈ S, padicLogNorm p N ≠ 0) := by
  have hbal := all_infinities_log_covolume_balance σ hpos N hnorm S hprime hsub
  have hsplit : ∑ i : Fin f, Real.log (σ i) =
      Real.log (σ j) + ∑ i ∈ Finset.univ.erase j, Real.log (σ i) := by
    rw [Finset.add_sum_erase Finset.univ (fun i => Real.log (σ i)) (Finset.mem_univ j)]
  have heq : (∑ i ∈ Finset.univ.erase j, Real.log (σ i)) + ∑ p ∈ S, padicLogNorm p N =
      -Real.log (σ j) := by linarith
  have hlog_ne : Real.log (σ j) ≠ 0 := by
    intro h0
    have := Real.log_eq_zero.mp h0
    rcases this with h | h | h
    · exact (hpos j).ne' h
    · exact hne h
    · linarith [hpos j]
  exact ⟨heq, by rw [heq]; exact neg_ne_zero.mpr hlog_ne⟩

/--
**Proved:** Concrete `f = 2` (`ℚ(√2)`) negative control: dropping the second real
embedding `σ₂ = 3 - 2√2 ≠ 1` on the fundamental unit square `3 + 2√2` breaks balance
with strictly positive residual `Real.log (3 + 2√2) > 0`.
-/
@[unconditional]
theorem drop_archimedean_sqrt2_control :
    let u₁ : ℝ := 3 + 2 * Real.sqrt 2
    let u₂ : ℝ := 3 - 2 * Real.sqrt 2
    u₂ ≠ 1 ∧ Real.log u₁ = -Real.log u₂ ∧ 0 < Real.log u₁ ∧ Real.log u₁ ≠ 0 := by
  intro u₁ u₂
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu₂_lt : u₂ < 1 := by dsimp [u₂]; nlinarith [hsq, hsqrt_pos]
  have hu₂_ne : u₂ ≠ 1 := ne_of_lt hu₂_lt
  have hbal := all_infinities_balance_sqrt2_witnesses.2.2.2
  have heq : Real.log u₁ = -Real.log u₂ := by linarith
  have hpos : 0 < Real.log u₁ := Real.log_pos (by dsimp [u₁]; linarith)
  exact ⟨hu₂_ne, heq, hpos, hpos.ne'⟩

/--
**Proved:** Negative control (dropped finite prime): for any `N : ℚˣ`, finite prime set
`S` covering `ratPrimeSupport N`, and any prime `p₀ ∈ ratPrimeSupport N`, erasing `p₀`
from `S` leaves exact nonzero residual `-padicLogNorm p₀ N ≠ 0`.

**Intuition:** Omitting even one prime dividing the numerator or denominator of `N`
breaks all-infinities balance.
-/
@[unconditional]
theorem drop_prime_place_breaks_balance (N : ℚˣ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport N ⊆ S)
    (p₀ : ℕ) (hp₀ : p₀ ∈ ratPrimeSupport N) :
    (archLogNorm N + ∑ p ∈ S.erase p₀, padicLogNorm p N = -padicLogNorm p₀ N) ∧
    (archLogNorm N + ∑ p ∈ S.erase p₀, padicLogNorm p N ≠ 0) := by
  have hp₀S : p₀ ∈ S := hsub hp₀
  have hp₀_prime : p₀.Prime := hprime p₀ hp₀S
  have hbal := scalar_product_formula N S hprime hsub
  have hsplit : ∑ p ∈ S, padicLogNorm p N =
      padicLogNorm p₀ N + ∑ p ∈ S.erase p₀, padicLogNorm p N := by
    rw [Finset.add_sum_erase S (fun p => padicLogNorm p N) hp₀S]
  have heq : archLogNorm N + ∑ p ∈ S.erase p₀, padicLogNorm p N = -padicLogNorm p₀ N := by
    linarith
  have hpadic_ne : padicLogNorm p₀ N ≠ 0 := by
    have : Fact p₀.Prime := ⟨hp₀_prime⟩
    have hlog_pos : 0 < Real.log (p₀ : ℝ) := Real.log_pos (by exact_mod_cast hp₀_prime.one_lt)
    have hnum_ne : (N : ℚ).num.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr N.ne_zero)
    have hden_ne : (N : ℚ).den ≠ 0 := (N : ℚ).den_nz
    have hmem_union : p₀ ∈ (N : ℚ).num.natAbs.primeFactors ∪ (N : ℚ).den.primeFactors := by
      rw [← Nat.primeFactors_mul hnum_ne hden_ne]
      exact hp₀
    have hcop : Nat.Coprime (N : ℚ).num.natAbs (N : ℚ).den := (N : ℚ).reduced
    have hqdf : (N : ℚ) = Rat.divInt (N : ℚ).num (N : ℚ).den := (N : ℚ).num_divInt_den.symm
    have hval_eq : padicValRat p₀ (N : ℚ) =
        (multiplicity p₀ (N : ℚ).num.natAbs : ℤ) - (multiplicity p₀ (N : ℚ).den : ℤ) := by
      rw [padicValRat.defn p₀ N.ne_zero hqdf,
        ← Int.multiplicity_natAbs p₀ (N : ℚ).num,
        Int.natCast_multiplicity p₀ (N : ℚ).den]
    have hmult_pos : ∀ {n : ℕ}, n ≠ 0 → p₀ ∣ n → 0 < multiplicity p₀ n := by
      intro n hn hd
      rw [← Nat.factorization_def n hp₀_prime]
      refine Nat.pos_of_ne_zero fun hz => ?_
      rw [Nat.factorization_eq_zero_iff] at hz
      rcases hz with hnp | hnd | hnz
      · exact hnp hp₀_prime
      · exact hnd hd
      · exact hn hnz
    have hmult_zero : ∀ {n : ℕ}, ¬ p₀ ∣ n → multiplicity p₀ n = 0 := by
      intro n hnd
      rw [← Nat.factorization_def n hp₀_prime, Nat.factorization_eq_zero_iff]
      exact Or.inr (Or.inl hnd)
    have hval_ne : padicValRat p₀ (N : ℚ) ≠ 0 := by
      rw [hval_eq]
      rcases Finset.mem_union.mp hmem_union with hnum | hden
      · have hd1 : p₀ ∣ (N : ℚ).num.natAbs := (Nat.mem_primeFactors.mp hnum).2.1
        have hnd2 : ¬ p₀ ∣ (N : ℚ).den := fun hd2 => by
          have hg := Nat.dvd_gcd hd1 hd2
          rw [hcop.gcd_eq_one] at hg
          exact hp₀_prime.not_dvd_one hg
        have hm1 := hmult_pos hnum_ne hd1
        have hm2 := hmult_zero hnd2
        omega
      · have hd2 : p₀ ∣ (N : ℚ).den := (Nat.mem_primeFactors.mp hden).2.1
        have hnd1 : ¬ p₀ ∣ (N : ℚ).num.natAbs := fun hd1 => by
          have hg := Nat.dvd_gcd hd1 hd2
          rw [hcop.gcd_eq_one] at hg
          exact hp₀_prime.not_dvd_one hg
        have hm2 := hmult_pos hden_ne hd2
        have hm1 := hmult_zero hnd1
        omega
    unfold padicLogNorm
    intro h0
    have hvalR : (padicValRat p₀ (N : ℚ) : ℝ) = 0 := by
      have := mul_eq_zero.mp h0
      rcases this with hl | hr
      · linarith
      · linarith
    exact hval_ne (by exact_mod_cast hvalR)
  exact ⟨heq, by rw [heq]; exact neg_ne_zero.mpr hpadic_ne⟩

/--
**Proved:** Concrete `ℚ(√2)` dropped-prime control: on `α = 3 + √2` (`N = 7`, `S = {7}`),
omitting `p₀ = 7` leaves residual `Real.log (3 + √2) + Real.log (3 - √2) = Real.log 7 ≠ 0`.
-/
@[unconditional]
theorem drop_prime_place_sqrt2_control :
    let q7 : ℚˣ := natToRatUnit (by norm_num : (7 : ℕ) ≠ 0)
    (Real.log (3 + Real.sqrt 2) + Real.log (3 - Real.sqrt 2) = Real.log 7) ∧
    (archLogNorm q7 + ∑ p ∈ ({7} : Finset ℕ).erase 7, padicLogNorm p q7 ≠ 0) := by
  intro q7
  have h1 := drop_prime_place_breaks_balance q7 {7}
    (by intro p hp; simp at hp; subst hp; decide)
    (by rw [ratPrimeSupport_natToRatUnit_prime (by decide : Nat.Prime 7)])
    7 (by rw [ratPrimeSupport_natToRatUnit_prime (by decide : Nat.Prime 7)]; simp)
  have hlog : Real.log (3 + Real.sqrt 2) + Real.log (3 - Real.sqrt 2) = Real.log 7 := by
    have hw := all_infinities_balance_sqrt2_witnesses
    rw [← Real.log_mul hw.1.1.ne' hw.1.2.1.ne', hw.1.2.2]
  exact ⟨hlog, h1.2⟩

/--
**Proved:** Bundles the general all-infinities log-covolume balance theorem, its `f = 1`
and `f = 2` specialisations, concrete witnesses for `ℚ`, `ℚ(i)`, `ℚ(ω)`, and `ℚ(√2)`,
and exact dropped-Archimedean and dropped-prime negative controls (general and `ℚ(√2)`).

**Intuition:** Records the full balance identity across `∞_ℝ ∪ {∞_p}` alongside the
exact residuals produced by omitting any single non-trivial infinite or finite place.
-/
@[unconditional]
theorem all_infinities_log_covolume_balance_headline :
    (∀ {f : ℕ} (σ : Fin f → ℝ), (∀ i, 0 < σ i) → ∀ (N : ℚˣ),
      ((N : ℚ) : ℝ) = ∏ i : Fin f, σ i → ∀ (S : Finset ℕ),
      (∀ p ∈ S, p.Prime) → ratPrimeSupport N ⊆ S →
      ∑ i : Fin f, Real.log (σ i) + ∑ p ∈ S, padicLogNorm p N = 0) ∧
    (∀ (σ : ℝ), 0 < σ → ∀ (N : ℚˣ), ((N : ℚ) : ℝ) = σ → ∀ (S : Finset ℕ),
      (∀ p ∈ S, p.Prime) → ratPrimeSupport N ⊆ S →
      Real.log σ + ∑ p ∈ S, padicLogNorm p N = 0) ∧
    (∀ (σ₁ σ₂ : ℝ), 0 < σ₁ → 0 < σ₂ → ∀ (N : ℚˣ), ((N : ℚ) : ℝ) = σ₁ * σ₂ →
      ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport N ⊆ S →
      Real.log σ₁ + Real.log σ₂ + ∑ p ∈ S, padicLogNorm p N = 0) ∧
    (let q6 : ℚˣ := natToRatUnit (by norm_num : (6 : ℕ) ≠ 0)
     let q5 : ℚˣ := natToRatUnit (by norm_num : (5 : ℕ) ≠ 0)
     let q7 : ℚˣ := natToRatUnit (by norm_num : (7 : ℕ) ≠ 0)
     let q23 : ℚˣ := Units.mk0 ((2 : ℚ) / 3) (by norm_num)
     normQi 2 1 = 5 ∧ normQw 3 1 = 7 ∧
     (Real.log 6 + (padicLogNorm 2 q6 + padicLogNorm 3 q6) = 0) ∧
     (Real.log 5 + padicLogNorm 5 q5 = 0) ∧
     (Real.log 7 + padicLogNorm 7 q7 = 0) ∧
     (Real.log ((2 : ℝ) / 3) + (padicLogNorm 2 q23 + padicLogNorm 3 q23) = 0)) ∧
    (let q7 : ℚˣ := natToRatUnit (by norm_num : (7 : ℕ) ≠ 0)
     let σ₁ : ℝ := 3 + Real.sqrt 2
     let σ₂ : ℝ := 3 - Real.sqrt 2
     let u₁ : ℝ := 3 + 2 * Real.sqrt 2
     let u₂ : ℝ := 3 - 2 * Real.sqrt 2
     (0 < σ₁ ∧ 0 < σ₂ ∧ σ₁ * σ₂ = 7) ∧
     (Real.log σ₁ + Real.log σ₂ + padicLogNorm 7 q7 = 0) ∧
     (0 < u₁ ∧ 0 < u₂ ∧ u₁ * u₂ = 1) ∧
     (Real.log u₁ + Real.log u₂ = 0)) ∧
    (∀ {f : ℕ} (σ : Fin f → ℝ), (∀ i, 0 < σ i) → ∀ (N : ℚˣ),
      ((N : ℚ) : ℝ) = ∏ i : Fin f, σ i → ∀ (S : Finset ℕ),
      (∀ p ∈ S, p.Prime) → ratPrimeSupport N ⊆ S → ∀ (j : Fin f), σ j ≠ 1 →
      ((∑ i ∈ Finset.univ.erase j, Real.log (σ i)) + ∑ p ∈ S, padicLogNorm p N =
        -Real.log (σ j)) ∧
      ((∑ i ∈ Finset.univ.erase j, Real.log (σ i)) + ∑ p ∈ S, padicLogNorm p N ≠ 0)) ∧
    (let u₁ : ℝ := 3 + 2 * Real.sqrt 2
     let u₂ : ℝ := 3 - 2 * Real.sqrt 2
     u₂ ≠ 1 ∧ Real.log u₁ = -Real.log u₂ ∧ 0 < Real.log u₁ ∧ Real.log u₁ ≠ 0) ∧
    (∀ (N : ℚˣ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport N ⊆ S →
      ∀ (p₀ : ℕ), p₀ ∈ ratPrimeSupport N →
      (archLogNorm N + ∑ p ∈ S.erase p₀, padicLogNorm p N = -padicLogNorm p₀ N) ∧
      (archLogNorm N + ∑ p ∈ S.erase p₀, padicLogNorm p N ≠ 0)) ∧
    (let q7 : ℚˣ := natToRatUnit (by norm_num : (7 : ℕ) ≠ 0)
     (Real.log (3 + Real.sqrt 2) + Real.log (3 - Real.sqrt 2) = Real.log 7) ∧
     (archLogNorm q7 + ∑ p ∈ ({7} : Finset ℕ).erase 7, padicLogNorm p q7 ≠ 0)) :=
  ⟨all_infinities_log_covolume_balance,
   all_infinities_balance_f1,
   all_infinities_balance_f2,
   all_infinities_balance_f1_witnesses,
   all_infinities_balance_sqrt2_witnesses,
   drop_archimedean_fin_breaks_balance,
   drop_archimedean_sqrt2_control,
   drop_prime_place_breaks_balance,
   drop_prime_place_sqrt2_control⟩

end UniversalRelativityCert.Arithmetic.AllInfinitiesLogCovolumeBalance
