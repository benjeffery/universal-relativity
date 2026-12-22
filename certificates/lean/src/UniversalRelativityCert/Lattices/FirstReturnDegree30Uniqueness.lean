import UniversalRelativityCert.Meta.Epistemic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# First-Return All-Degree Classification (`N = 30` Unimodular Uniqueness & Obstructions)

**Proved:**
Unconditional (`𝒱 = ∅`) classification of integers `N > 1` satisfying first-return symmetry and
primitive mode phase positivity:
1. **Adjoint law, squarefreeness & unimodularity dichotomy:** Defines `omegaCount N`,
   `firstReturnSum N`, and `isFirstReturnSymmetric N := Odd (omegaCount N) ∧ firstReturnSum N ≡ 1 [MOD N]`.
   Proves that for any primitive `N`-th root of unity `z : ℂ` (`1 < N`),
   `(-1 : ℂ) ^ (omegaCount N + 1) * z ^ (firstReturnSum N - 1) = 1 ↔ isFirstReturnSymmetric N`
   (including `exp (2πi / N)`), deduces `Squarefree N`, and proves
   `(Polynomial.cyclotomic N ℤ).eval 1 = 1 ↔ 2 ≤ omegaCount N` alongside the prime-power branch
   `(Polynomial.cyclotomic (p ^ k) ℤ).eval 1 = p` (`k ≥ 1`).
2. **All-degree classification:** Defines
   `modePhase N k = ∑ p ∈ N.primeFactors, (1/2 - k p / p)` over `ValidMode N k` (`1 ≤ k p < p`) and
   `isFirstReturnPositive N := ∀ k, ValidMode N k → 0 < cos (π * modePhase N k)`. Proves
   `isFirstReturnSymmetric N ∧ isFirstReturnPositive N ↔ N.Prime ∨ N = 30` for all `1 < N`, and
   `isFirstReturnSymmetric N ∧ isFirstReturnPositive N ∧ (Polynomial.cyclotomic N ℤ).eval 1 = 1 ↔ N = 30`.
3. **Load-bearing controls & structural obstructions:** Exhibits `N = 6` (even `ω = 2`), `N = 42`
   (odd `ω = 3`, `s = 41`), `N = 858` (4-prime Giuga, even `ω = 4`), and `N = 66198` (5-prime odd
   Giuga failing positivity at `k _ = 1`); proves `z ^ 15 = -1` and non-squareness of `30`,
   pairwise non-conjugacy of elements of orders `2, 3, 5` under any group automorphism, omitted-fold
   totients `(8, 4, 2, 8)`, and the rank-24 even positive-definite control `A₄^{⊕6}`
   (`det = 5⁶ = 15625 ≠ 1`).

**Intuition:**
Among all composite moduli `N > 1` with unimodular cyclotomic value `Φ_N(1) = 1`, `N = 30 = 2·3·5`
is the unique modulus combining the first-return Giuga congruence with strict cosine positivity
across all primitive mode phases; lower- and higher-factor controls isolate each condition as
load-bearing.

* **Scope:** Arithmetic, cyclotomic, group-order, and finite Gram-matrix classification over
  `ℕ, ℤ, ℝ, ℂ`.
* **Verification status:** All theorems are proved unconditionally (`𝒱 = ∅`) from standard
  kernel axioms and Mathlib definitions without extra inputs; identification of `isFirstReturnSymmetric`
  and `isFirstReturnPositive` with the return–comparison dynamics is external to this file.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Lattices.FirstReturnDegree30Uniqueness

open Finset
open scoped BigOperators Matrix ComplexOrder

/-! ## Section 1: Definitions, Adjoint Law, Squarefreeness & Unimodularity Dichotomy -/

/-- Number of distinct prime factors `ω(N) = |N.primeFactors|`. -/
def omegaCount (N : ℕ) : ℕ := N.primeFactors.card

/-- First-return sum `s(N) = ∑_{p ∣ N} N / p` over distinct prime divisors of `N`. -/
def firstReturnSum (N : ℕ) : ℕ := ∑ p ∈ N.primeFactors, N / p

/-- First-return symmetry condition: odd `ω(N)` and Giuga congruence `s(N) ≡ 1 [MOD N]`. -/
def isFirstReturnSymmetric (N : ℕ) : Prop :=
  Odd (omegaCount N) ∧ firstReturnSum N ≡ 1 [MOD N]

private lemma firstReturnSum_pos {N : ℕ} (hN : 1 < N) : 1 ≤ firstReturnSum N := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
  have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
  exact le_trans (Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)

private lemma modEq_one_iff_dvd_sub_one {a N : ℕ} (ha : 1 ≤ a) (hN : 1 < N) :
    a ≡ 1 [MOD N] ↔ N ∣ a - 1 := by
  constructor
  · intro h
    rw [Nat.ModEq, Nat.mod_eq_of_lt hN] at h
    exact ⟨a / N, by have := Nat.div_add_mod a N; omega⟩
  · rintro ⟨k, hk⟩
    rw [Nat.ModEq, show a = N * k + 1 by omega]
    simp [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hN]

private lemma firstReturnSum_mod_two_of_even {N : ℕ} (hN : 1 < N) (heven : 2 ∣ N) :
    firstReturnSum N % 2 = (N / 2) % 2 := by
  have h2mem : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, by omega⟩
  unfold firstReturnSum
  rw [← Finset.add_sum_erase _ _ h2mem]
  have hdvd : 2 ∣ ∑ p ∈ N.primeFactors.erase 2, N / p := by
    apply Finset.dvd_sum; intro p hp
    have ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2
    rcases Nat.prime_two.dvd_mul.mp (by rwa [Nat.mul_div_cancel' hpd]) with h2p | h2q
    · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2p).symm
        (Finset.mem_erase.mp hp).1
    · exact h2q
  obtain ⟨k, hk⟩ := hdvd; rw [hk]; omega

/--
**Proved:** For every `N > 1` and every primitive `N`-th root of unity `z : ℂ`,
`(-1)^(ω(N) + 1) * z^(s(N) - 1) = 1` holds if and only if `isFirstReturnSymmetric N`.

**Intuition:** The sign flip from an even number of prime factors cannot be cancelled by
`z^(s(N) - 1) = -1` because parity of `s(N)` contradicts `s(N) ≡ 1 + N/2 [MOD N]`.
-/
@[unconditional]
theorem adjoint_law_iff_isFirstReturnSymmetric {N : ℕ} (hN : 1 < N) {z : ℂ}
    (hz : IsPrimitiveRoot z N) :
    (-1 : ℂ) ^ (omegaCount N + 1) * z ^ (firstReturnSum N - 1) = 1 ↔
      isFirstReturnSymmetric N := by
  have hs1 : 1 ≤ firstReturnSum N := firstReturnSum_pos hN
  constructor
  · intro h
    rcases Nat.even_or_odd (omegaCount N) with heven | hodd
    · exfalso
      rw [heven.add_one.neg_one_pow] at h
      have hpow : z ^ (firstReturnSum N - 1) = -1 := by linear_combination -h
      have hdvd2 : N ∣ 2 * (firstReturnSum N - 1) :=
        hz.dvd_of_pow_eq_one _ (by rw [mul_comm, pow_mul, hpow]; norm_num)
      have hndvd : ¬ N ∣ firstReturnSum N - 1 := fun ⟨k, hk⟩ => by
        rw [hk, pow_mul, hz.pow_eq_one, one_pow] at hpow; norm_num at hpow
      have hNeven : 2 ∣ N := by
        by_contra hoddN
        exact hndvd ((Nat.coprime_comm.mp
          (Nat.prime_two.coprime_iff_not_dvd.mpr hoddN)).dvd_of_dvd_mul_left hdvd2)
      obtain ⟨M, hM⟩ := hNeven
      obtain ⟨q, hq⟩ : M ∣ firstReturnSum N - 1 := by
        obtain ⟨k, hk⟩ := hdvd2; exact ⟨k, by nlinarith⟩
      have hq_odd : q % 2 = 1 := by
        by_contra hqe
        obtain ⟨t, ht⟩ : 2 ∣ q := by omega
        exact hndvd ⟨t, by rw [hq, ht, hM]; ring⟩
      obtain ⟨t, ht⟩ : ∃ t, q = 2 * t + 1 := ⟨q / 2, by omega⟩
      have hmod_root : firstReturnSum N % 2 = (M + 1) % 2 := by
        rw [ht] at hq
        have h1 : firstReturnSum N = M * (2 * t + 1) + 1 := by omega
        rw [show firstReturnSum N = 2 * (M * t) + (M + 1) by linarith]
        omega
      have hmod_sum : firstReturnSum N % 2 = M % 2 := by
        simpa [show N / 2 = M by omega] using firstReturnSum_mod_two_of_even hN ⟨M, hM⟩
      omega
    · refine ⟨hodd, ?_⟩
      rw [(hodd.add_odd odd_one).neg_one_pow, one_mul] at h
      exact (modEq_one_iff_dvd_sub_one hs1 hN).mpr (hz.dvd_of_pow_eq_one _ h)
  · rintro ⟨hodd, hmod⟩
    obtain ⟨k, hk⟩ := (modEq_one_iff_dvd_sub_one hs1 hN).mp hmod
    rw [(hodd.add_odd odd_one).neg_one_pow, one_mul, hk, pow_mul, hz.pow_eq_one, one_pow]

/--
**Proved:** Specialization of `adjoint_law_iff_isFirstReturnSymmetric` to `exp (2πi / N)` for `N > 1`.

**Intuition:** Checks the first-return adjoint law directly on the fundamental clock phase `e^{2πi/N}`.
-/
@[unconditional]
theorem adjoint_law_exp_iff_isFirstReturnSymmetric {N : ℕ} (hN : 1 < N) :
    (-1 : ℂ) ^ (omegaCount N + 1) *
        (Complex.exp (2 * Real.pi * Complex.I / N)) ^ (firstReturnSum N - 1) = 1 ↔
      isFirstReturnSymmetric N :=
  adjoint_law_iff_isFirstReturnSymmetric hN (Complex.isPrimitiveRoot_exp N (by omega))

/--
**Proved:** Every `N > 1` satisfying `isFirstReturnSymmetric N` is squarefree.

**Intuition:** If `p² ∣ N`, then `p` divides every summand `N / q`, forcing `p ∣ s(N)` and
contradicting the Giuga congruence `s(N) ≡ 1 [MOD N]`.
-/
@[unconditional]
theorem isFirstReturnSymmetric_imp_squarefree {N : ℕ} (hN : 1 < N)
    (hsym : isFirstReturnSymmetric N) : Squarefree N := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp_dvd_N : p ∣ N := dvd_trans (dvd_mul_right p p) hpp
  have hp_dvd_sum : p ∣ firstReturnSum N := by
    unfold firstReturnSum
    apply Finset.dvd_sum; intro q hq
    have ⟨hqr, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases hpq : p = q
    · subst hpq; obtain ⟨m, hm⟩ := hpp
      exact ⟨m, by rw [hm, mul_assoc, Nat.mul_div_right _ hp.pos]⟩
    · rcases hp.dvd_mul.mp (by rwa [Nat.mul_div_cancel' hqd]) with hpq' | hpd
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hqr).mp hpq') hpq
      · exact hpd
  have hs1 : 1 ≤ firstReturnSum N := firstReturnSum_pos hN
  have hp_dvd_sub : p ∣ firstReturnSum N - 1 :=
    dvd_trans hp_dvd_N ((modEq_one_iff_dvd_sub_one hs1 hN).mp hsym.2)
  exact hp.not_dvd_one (by
    rw [show (1 : ℕ) = firstReturnSum N - (firstReturnSum N - 1) by omega]
    exact Nat.dvd_sub hp_dvd_sum hp_dvd_sub)

/--
**Proved:** For any prime `p`, `(Polynomial.cyclotomic p ℤ).eval 1 = p`.

**Intuition:** Prime moduli are non-unimodular (`Φ_p(1) = p > 1`) and form the non-composite
branch of the first-return classification.
-/
@[unconditional]
theorem cyclotomic_eval_one_prime {p : ℕ} (hp : p.Prime) :
    (Polynomial.cyclotomic p ℤ).eval 1 = (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  exact Polynomial.eval_one_cyclotomic_prime

/--
**Proved:** Explicit prime-power branch of `Φ_N(1)`: for `p` prime and `k ≥ 1`,
`(Polynomial.cyclotomic (p ^ k) ℤ).eval 1 = p`.

**Intuition:** Pairs with `cyclotomic_eval_one_eq_one_iff` to give the full evaluation of `Φ_N(1)`.
-/
@[unconditional]
theorem cyclotomic_eval_one_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (Polynomial.cyclotomic (p ^ k) ℤ).eval 1 = (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact Polynomial.eval_one_cyclotomic_prime_pow m

private lemma omegaCount_eq_one_iff_isPrimePow {N : ℕ} (hN : 1 < N) :
    omegaCount N = 1 ↔ IsPrimePow N := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    have ⟨hpr, _, _⟩ := Nat.mem_primeFactors.mp (by simp [hp] : p ∈ N.primeFactors)
    have hfactor : ∏ q ∈ N.primeFactors, q ^ N.factorization q = N := by
      have := Nat.prod_factorization_pow_eq_self (by omega : N ≠ 0)
      simpa [Finsupp.prod, Nat.support_factorization] using this
    rw [hp, Finset.prod_singleton] at hfactor
    have hpos : 0 < N.factorization p := by
      by_contra h0; rw [show N.factorization p = 0 by omega, pow_zero] at hfactor; omega
    exact ⟨p, N.factorization p, hpr.prime, hpos, hfactor⟩
  · rintro ⟨p, k, hp, hk, rfl⟩
    have hpr : p.Prime := hp.nat_prime
    have hpf : (p ^ k).primeFactors = {p} := by
      ext q; rw [Nat.mem_primeFactors, Finset.mem_singleton]
      exact ⟨fun ⟨hq, hqd, _⟩ => (Nat.prime_dvd_prime_iff_eq hq hpr).mp (hq.dvd_of_dvd_pow hqd),
        by rintro rfl
           exact ⟨hpr, dvd_pow_self q (by intro hk0; rw [hk0, pow_zero] at hN; omega),
             pow_ne_zero k hpr.ne_zero⟩⟩
    simp [omegaCount, hpf]

/--
**Proved:** Unimodularity dichotomy for `Φ_N(1)` over `ℤ`: for every `N > 1`,
`(Polynomial.cyclotomic N ℤ).eval 1 = 1 ↔ 2 ≤ omegaCount N`.

**Intuition:** A cyclotomic polynomial is unimodular at `1` precisely when its modulus has at
least two distinct prime factors.
-/
@[unconditional]
theorem cyclotomic_eval_one_eq_one_iff {N : ℕ} (hN : 1 < N) :
    (Polynomial.cyclotomic N ℤ).eval 1 = 1 ↔ 2 ≤ omegaCount N := by
  have hpos : 1 ≤ omegaCount N := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  constructor
  · intro heval; by_contra hlt
    obtain ⟨p, k, hp, hk, rfl⟩ := (omegaCount_eq_one_iff_isPrimePow hN).mp (by omega)
    rw [cyclotomic_eval_one_prime_pow hp.nat_prime (by omega)] at heval
    have := hp.nat_prime.two_le; omega
  · intro hge
    refine Polynomial.eval_one_cyclotomic_not_prime_pow fun {p} hp k heq => ?_
    rcases k with _ | m
    · rw [pow_zero] at heq; omega
    · have := (omegaCount_eq_one_iff_isPrimePow hN).mpr ⟨p, m + 1, hp.prime, Nat.succ_pos m, heq⟩
      omega

/-! ## Section 2: Primitive Mode Phase Positivity & All-Degree Classification -/

/-- Primitive mode phase `b(N, k) = ∑_{p ∣ N} (1/2 - k_p / p)`. -/
noncomputable def modePhase (N : ℕ) (k : ℕ → ℕ) : ℝ :=
  ∑ p ∈ N.primeFactors, ((1 : ℝ) / 2 - (k p : ℝ) / (p : ℝ))

/-- Admissible primitive residue indices: `1 ≤ k_p < p` for every prime `p ∣ N`. -/
def ValidMode (N : ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ p ∈ N.primeFactors, 1 ≤ k p ∧ k p < p

/-- Strict cosine positivity across all valid primitive mode phases. -/
def isFirstReturnPositive (N : ℕ) : Prop :=
  ∀ k, ValidMode N k → 0 < Real.cos (Real.pi * modePhase N k)

private lemma cos_pi_mul_pos_of_abs_lt_half {b : ℝ} (hb : |b| < 1 / 2) :
    0 < Real.cos (Real.pi * b) := by
  rw [abs_lt] at hb
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private lemma cos_pi_mul_neg_of_mem_Ioo {b : ℝ} (hlo : 1 / 2 < b) (hhi : b < 3 / 2) :
    Real.cos (Real.pi * b) < 0 := by
  rw [show Real.pi * b = Real.pi * (b - 1) + Real.pi by ring, Real.cos_add_pi]
  have habs : |b - 1| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith [cos_pi_mul_pos_of_abs_lt_half habs]

private lemma prime_ge_5_of_prime_gt_3 {p : ℕ} (hp : p.Prime) (h : 3 < p) : 5 ≤ p := by
  by_contra hlt; have : p = 4 := by omega
  rw [this] at hp; norm_num at hp

private lemma prime_ge_7_of_prime_gt_5 {p : ℕ} (hp : p.Prime) (h : 5 < p) : 7 ≤ p := by
  by_contra hlt; have : p = 6 := by omega
  rw [this] at hp; norm_num at hp

private lemma sort_pairwise_lt (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun ⟨hle, hne⟩ =>
    lt_of_le_of_ne hle hne

private lemma primeFactors_6 : (6 : ℕ).primeFactors = {2, 3} := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  ext x; simp

private lemma primeFactors_30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  ext x; simp; tauto

private lemma primeFactors_42 : (42 : ℕ).primeFactors = {2, 3, 7} := by
  rw [show (42 : ℕ) = 2 * (3 * 7) by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  ext x; simp; tauto

private lemma primeFactors_858 : (858 : ℕ).primeFactors = {2, 3, 11, 13} := by
  rw [show (858 : ℕ) = 2 * (3 * (11 * 13)) by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  ext x; simp; tauto

private lemma primeFactors_66198 : (66198 : ℕ).primeFactors = {2, 3, 11, 17, 59} := by
  rw [show (66198 : ℕ) = 2 * (3 * (11 * (17 * 59))) by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num)]
  ext x; simp; tauto

private lemma prime_isFirstReturnSymmAndPos {p : ℕ} (hp : p.Prime) :
    isFirstReturnSymmetric p ∧ isFirstReturnPositive p := by
  refine ⟨⟨by simp [omegaCount, hp.primeFactors],
    by simp [firstReturnSum, hp.primeFactors, Nat.div_self hp.pos]; exact Nat.ModEq.refl 1⟩, ?_⟩
  intro k hk
  have ⟨hk1, hkp⟩ := hk p (by simp [hp.primeFactors])
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hk1R : (1 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast hk1
  have hkpR : (k p : ℝ) < (p : ℝ) := by exact_mod_cast hkp
  rw [show modePhase p k = (1 : ℝ) / 2 - (k p : ℝ) / (p : ℝ) by simp [modePhase, hp.primeFactors]]
  refine cos_pi_mul_pos_of_abs_lt_half (abs_lt.mpr ⟨by linarith [(div_lt_one hpR).mpr hkpR], ?_⟩)
  linarith [show (0 : ℝ) < (k p : ℝ) / (p : ℝ) by positivity]

private lemma thirty_isFirstReturnSymmAndPos :
    isFirstReturnSymmetric 30 ∧ isFirstReturnPositive 30 := by
  refine ⟨⟨by rw [omegaCount, primeFactors_30]; norm_num,
    by rw [firstReturnSum, primeFactors_30]; norm_num [Nat.ModEq]⟩, ?_⟩
  intro k hk
  have ⟨h2lo, h2hi⟩ := hk 2 (by rw [primeFactors_30]; simp)
  have ⟨h3lo, h3hi⟩ := hk 3 (by rw [primeFactors_30]; simp)
  have ⟨h5lo, h5hi⟩ := hk 5 (by rw [primeFactors_30]; simp)
  have hk2 : k 2 = 1 := by omega
  have hk3_lo : (1 : ℝ) ≤ (k 3 : ℝ) := by exact_mod_cast h3lo
  have hk3_hi : (k 3 : ℝ) ≤ 2 := by exact_mod_cast (by omega : k 3 ≤ 2)
  have hk5_lo : (1 : ℝ) ≤ (k 5 : ℝ) := by exact_mod_cast h5lo
  have hk5_hi : (k 5 : ℝ) ≤ 4 := by exact_mod_cast (by omega : k 5 ≤ 4)
  rw [modePhase, primeFactors_30]; norm_num [Finset.sum_insert]
  rw [hk2]
  exact cos_pi_mul_pos_of_abs_lt_half (abs_lt.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩)

private lemma exists_validMode_in_neg_cos_window {N : ℕ} :
    ∀ (fuel : ℕ) (k : ℕ → ℕ),
      (∑ p ∈ N.primeFactors, (p - 1 - k p)) ≤ fuel →
      ValidMode N k →
      (1 : ℝ) / 2 < modePhase N k →
      ∃ k', ValidMode N k' ∧ (1 : ℝ) / 2 < modePhase N k' ∧ modePhase N k' ≤ 5 / 6 := by
  have hmax_nonpos : ∀ k, ValidMode N k → (∀ p ∈ N.primeFactors, p ≠ 2 → k p = p - 1) →
      modePhase N k ≤ 0 := fun k hval hmax => Finset.sum_nonpos fun p hp => by
    have ⟨hpr, _, _⟩ := Nat.mem_primeFactors.mp hp
    have ⟨hk1, hklt⟩ := hval p hp
    by_cases hp2 : p = 2
    · subst hp2; simp [show k 2 = 1 by omega]
    · have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hpos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [show (k p : ℝ) = (p : ℝ) - 1 by
          rw [hmax p hp hp2, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one],
        show ((p : ℝ) - 1) / (p : ℝ) = 1 - 1 / (p : ℝ) by field_simp]
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hpR]
  intro fuel
  induction fuel with
  | zero =>
    intro k hfuel hval hgt
    have hle0 := hmax_nonpos k hval fun p hp _ => by
      have h0 := (Finset.sum_eq_zero_iff.mp (by omega : ∑ q ∈ N.primeFactors, (q - 1 - k q) = 0)) p hp
      have := (hval p hp).2; omega
    linarith
  | succ m ih =>
    intro k hfuel hval hgt
    by_cases hle : modePhase N k ≤ 5 / 6
    · exact ⟨k, hval, hgt, hle⟩
    · have hex : ∃ p ∈ N.primeFactors, p ≠ 2 ∧ k p < p - 1 := by
        by_contra hnone; push Not at hnone
        have := hmax_nonpos k hval fun p hp hp2 => by have := hnone p hp hp2; have := (hval p hp).2; omega
        linarith
      obtain ⟨p, hp, hpne2, hkp_lt⟩ := hex
      have hp3 : 3 ≤ p := by have := (Nat.mem_primeFactors.mp hp).1.two_le; omega
      let k' : ℕ → ℕ := Function.update k p (k p + 1)
      have hval' : ValidMode N k' := fun q hq => by
        by_cases hqp : q = p
        · subst hqp; simp only [k', Function.update_self]; have := (hval q hq).1; omega
        · simp only [k', Function.update_of_ne hqp]; exact hval q hq
      have hphase' : modePhase N k' = modePhase N k - 1 / (p : ℝ) := by
        unfold modePhase
        rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hp]
        have hsum_eq : ∑ q ∈ N.primeFactors.erase p, ((1 : ℝ) / 2 - (k' q : ℝ) / (q : ℝ)) =
            ∑ q ∈ N.primeFactors.erase p, ((1 : ℝ) / 2 - (k q : ℝ) / (q : ℝ)) :=
          Finset.sum_congr rfl fun q hq => by simp [k', Function.update_of_ne (Finset.mem_erase.mp hq).1]
        rw [hsum_eq]; simp only [k', Function.update_self, Nat.cast_add, Nat.cast_one]; ring
      have hgt' : (1 : ℝ) / 2 < modePhase N k' := by
        rw [hphase']
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hp3 : (3 : ℝ) ≤ p)]
      have hfuel' : (∑ q ∈ N.primeFactors, (q - 1 - k' q)) ≤ m := by
        have hdec : ∑ q ∈ N.primeFactors, (q - 1 - k' q) + 1 = ∑ q ∈ N.primeFactors, (q - 1 - k q) := by
          rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hp]
          have hsum_eq : ∑ q ∈ N.primeFactors.erase p, (q - 1 - k' q) =
              ∑ q ∈ N.primeFactors.erase p, (q - 1 - k q) :=
            Finset.sum_congr rfl fun q hq => by simp [k', Function.update_of_ne (Finset.mem_erase.mp hq).1]
          rw [hsum_eq]; simp only [k', Function.update_self]; omega
        omega
      exact ih k' hfuel' hval' hgt'

private lemma not_isFirstReturnPositive_of_five_le_omega {N : ℕ}
    (hge5 : 5 ≤ omegaCount N) : ¬ isFirstReturnPositive N := by
  intro hpos
  have hScard : 4 ≤ (N.primeFactors.erase 2).card := by
    have hcard := Finset.pred_card_le_card_erase (s := N.primeFactors) (a := 2)
    unfold omegaCount at hge5; omega
  have hlen : 3 ≤ ((N.primeFactors.erase 2).sort (· ≤ ·)).length := by
    rw [Finset.length_sort]; omega
  obtain ⟨p₁, p₂, p₃, t, hl⟩ :
      ∃ p₁ p₂ p₃ t, (N.primeFactors.erase 2).sort (· ≤ ·) = p₁ :: p₂ :: p₃ :: t := by
    cases h : (N.primeFactors.erase 2).sort (· ≤ ·) with
    | nil => rw [h] at hlen; simp at hlen
    | cons a l1 =>
      cases l1 with
      | nil => rw [h] at hlen; simp at hlen
      | cons b l2 =>
        cases l2 with
        | nil => rw [h] at hlen; simp at hlen
        | cons c t => exact ⟨a, b, c, t, rfl⟩
  have hsorted : ((N.primeFactors.erase 2).sort (· ≤ ·)).Pairwise (· < ·) :=
    sort_pairwise_lt (N.primeFactors.erase 2)
  rw [hl] at hsorted
  have hlt12 : p₁ < p₂ := (List.pairwise_cons.mp hsorted).1 p₂ (by simp)
  have hlt23 : p₂ < p₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p₃ (by simp)
  have hmemS1 : p₁ ∈ N.primeFactors.erase 2 := (Finset.mem_sort (· ≤ ·)).mp (by rw [hl]; simp)
  have hmemS2 : p₂ ∈ N.primeFactors.erase 2 := (Finset.mem_sort (· ≤ ·)).mp (by rw [hl]; simp)
  have hmemS3 : p₃ ∈ N.primeFactors.erase 2 := (Finset.mem_sort (· ≤ ·)).mp (by rw [hl]; simp)
  have hp1_mem := (Finset.mem_erase.mp hmemS1).2
  have hp2_mem := (Finset.mem_erase.mp hmemS2).2
  have hp3_mem := (Finset.mem_erase.mp hmemS3).2
  have hp1_ge3 : 3 ≤ p₁ := by
    have := (Nat.mem_primeFactors.mp hp1_mem).1.two_le; have := (Finset.mem_erase.mp hmemS1).1; omega
  have hp2_ge5 := prime_ge_5_of_prime_gt_3 (Nat.mem_primeFactors.mp hp2_mem).1 (by omega)
  have hp3_ge7 := prime_ge_7_of_prime_gt_5 (Nat.mem_primeFactors.mp hp3_mem).1 (by omega)
  let k₀ : ℕ → ℕ := fun _ => 1
  have hval0 : ValidMode N k₀ := fun p hp => ⟨le_rfl, (Nat.mem_primeFactors.mp hp).1.one_lt⟩
  have hsub : ({p₁, p₂, p₃} : Finset ℕ) ⊆ N.primeFactors := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hgt_half : (1 : ℝ) / 2 < modePhase N k₀ := by
    have hsum_le :
        ∑ p ∈ ({p₁, p₂, p₃} : Finset ℕ), ((1 : ℝ) / 2 - (k₀ p : ℝ) / (p : ℝ)) ≤
        modePhase N k₀ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
        dsimp only [k₀]; rw [Nat.cast_one]
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
    have hsum_eq : ∑ p ∈ ({p₁, p₂, p₃} : Finset ℕ), ((1 : ℝ) / 2 - (k₀ p : ℝ) / (p : ℝ)) =
        ((1 : ℝ) / 2 - 1 / (p₁ : ℝ)) + ((1 : ℝ) / 2 - 1 / (p₂ : ℝ)) +
        ((1 : ℝ) / 2 - 1 / (p₃ : ℝ)) := by
      simp [hlt12.ne, (lt_trans hlt12 hlt23).ne, hlt23.ne, k₀]; ring
    linarith [
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hp1_ge3 : (3 : ℝ) ≤ p₁),
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) (by exact_mod_cast hp2_ge5 : (5 : ℝ) ≤ p₂),
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7) (by exact_mod_cast hp3_ge7 : (7 : ℝ) ≤ p₃)]
  obtain ⟨k', hval', hlo', hhi'⟩ :=
    exists_validMode_in_neg_cos_window (∑ p ∈ N.primeFactors, (p - 1 - k₀ p)) k₀ le_rfl hval0 hgt_half
  linarith [cos_pi_mul_neg_of_mem_Ioo hlo' (by linarith), hpos k' hval']

private lemma eq_30_of_omegaCount_eq_three {N : ℕ} (hN : 1 < N)
    (hsym : isFirstReturnSymmetric N) (h3 : omegaCount N = 3) : N = 30 := by
  have hsq : Squarefree N := isFirstReturnSymmetric_imp_squarefree hN hsym
  have hlen : (N.primeFactors.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort]; exact h3
  obtain ⟨p₁, p₂, p₃, hl⟩ : ∃ p₁ p₂ p₃, N.primeFactors.sort (· ≤ ·) = [p₁, p₂, p₃] := by
    cases h : N.primeFactors.sort (· ≤ ·) with
    | nil => rw [h] at hlen; simp at hlen
    | cons a l1 =>
      cases l1 with
      | nil => rw [h] at hlen; simp at hlen
      | cons b l2 =>
        cases l2 with
        | nil => rw [h] at hlen; simp at hlen
        | cons c l3 =>
          cases l3 with
          | nil => exact ⟨a, b, c, rfl⟩
          | cons d _ => rw [h] at hlen; simp at hlen
  have hsorted : (N.primeFactors.sort (· ≤ ·)).Pairwise (· < ·) := sort_pairwise_lt N.primeFactors
  rw [hl] at hsorted
  have hlt12 : p₁ < p₂ := (List.pairwise_cons.mp hsorted).1 p₂ (by simp)
  have hlt23 : p₂ < p₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p₃ (by simp)
  have hpf : N.primeFactors = {p₁, p₂, p₃} := by
    ext q; rw [← Finset.mem_sort (· ≤ ·), hl]; simp
  have hp1_pr := (Nat.mem_primeFactors.mp (by rw [hpf]; simp : p₁ ∈ N.primeFactors)).1
  have hp2_pr := (Nat.mem_primeFactors.mp (by rw [hpf]; simp : p₂ ∈ N.primeFactors)).1
  have hp3_pr := (Nat.mem_primeFactors.mp (by rw [hpf]; simp : p₃ ∈ N.primeFactors)).1
  have hN_eq : N = p₁ * p₂ * p₃ := by
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [hpf] at hprod; simp [hlt12.ne, (lt_trans hlt12 hlt23).ne, hlt23.ne] at hprod; linarith
  have hs_eq : firstReturnSum N = p₂ * p₃ + p₁ * p₃ + p₁ * p₂ := by
    rw [firstReturnSum, hpf, hN_eq]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hlt12.ne, (lt_trans hlt12 hlt23).ne, hlt23.ne, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [show p₁ * p₂ * p₃ / p₁ = p₂ * p₃ by rw [mul_assoc, Nat.mul_div_right _ hp1_pr.pos],
      show p₁ * p₂ * p₃ / p₂ = p₁ * p₃ by
        rw [show p₁ * p₂ * p₃ = p₂ * (p₁ * p₃) by ring, Nat.mul_div_right _ hp2_pr.pos],
      Nat.mul_div_cancel _ hp3_pr.pos]; ring
  have hs_gt1 : 1 < firstReturnSum N := by
    rw [hs_eq]
    have := hp1_pr.two_le; have := prime_ge_5_of_prime_gt_3 hp3_pr (by omega); nlinarith
  have hN_lt_sum : N < firstReturnSum N := by
    have := Nat.le_of_dvd (by omega) ((modEq_one_iff_dvd_sub_one (le_of_lt hs_gt1) hN).mp hsym.2)
    omega
  have hQ_gt1 : (1 : ℚ) < 1 / (p₁ : ℚ) + 1 / (p₂ : ℚ) + 1 / (p₃ : ℚ) := by
    have hp1pos : (0 : ℚ) < p₁ := by exact_mod_cast hp1_pr.pos
    have hp2pos : (0 : ℚ) < p₂ := by exact_mod_cast hp2_pr.pos
    have hp3pos : (0 : ℚ) < p₃ := by exact_mod_cast hp3_pr.pos
    have hltQ : ((p₁ * p₂ * p₃ : ℕ) : ℚ) < ((p₂ * p₃ + p₁ * p₃ + p₁ * p₂ : ℕ) : ℚ) := by
      rw [← hN_eq, ← hs_eq]; exact_mod_cast hN_lt_sum
    push_cast at hltQ
    rw [show (1 : ℚ) / p₁ + 1 / p₂ + 1 / p₃ =
      ((p₂ : ℚ) * p₃ + p₁ * p₃ + p₁ * p₂) / (p₁ * p₂ * p₃) by field_simp]
    exact (one_lt_div (by positivity)).mpr hltQ
  have hp1_eq2 : p₁ = 2 := by
    have := hp1_pr.two_le; by_contra hne2
    have h1 : (1 : ℚ) / p₁ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 3 ≤ p₁))
    have h2 : (1 : ℚ) / p₂ ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast prime_ge_5_of_prime_gt_3 hp2_pr (by omega))
    have h3 : (1 : ℚ) / p₃ ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast prime_ge_7_of_prime_gt_5 hp3_pr (by
        have := prime_ge_5_of_prime_gt_3 hp2_pr (by omega); omega))
    linarith
  have hp2_eq3 : p₂ = 3 := by
    by_contra hne3
    have hp2_ge5 := prime_ge_5_of_prime_gt_3 hp2_pr (by omega)
    have h1 : (1 : ℚ) / p₁ = 1 / 2 := by rw [hp1_eq2]; norm_num
    have h2 : (1 : ℚ) / p₂ ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp2_ge5)
    have h3 : (1 : ℚ) / p₃ ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast prime_ge_7_of_prime_gt_5 hp3_pr (by omega))
    linarith
  have hp3_eq5 : p₃ = 5 := by
    have hp3_ge5 := prime_ge_5_of_prime_gt_3 hp3_pr (by omega)
    have h1 : (1 : ℚ) / p₁ = 1 / 2 := by rw [hp1_eq2]; norm_num
    have h2 : (1 : ℚ) / p₂ = 1 / 3 := by rw [hp2_eq3]; norm_num
    have hp3pos : (0 : ℚ) < p₃ := by exact_mod_cast hp3_pr.pos
    have hp3_lt6 : p₃ < 6 := by
      exact_mod_cast (one_div_lt_one_div (by norm_num : (0 : ℚ) < 6) hp3pos).mp (by linarith)
    omega
  rw [hN_eq, hp1_eq2, hp2_eq3, hp3_eq5]

/--
**Proved:** All-degree first-return classification: for every integer `N > 1`, `N`
satisfies `isFirstReturnSymmetric N` and `isFirstReturnPositive N` iff `N.Prime ∨ N = 30`.

**Intuition:** Every odd composite with `≥ 5` prime factors enters the negative-cosine window
`(1/2, 5/6]`, while among 3-prime squarefree moduli the Giuga inequality `∑ 1/p > 1` uniquely
forces `{2, 3, 5}`, i.e. `N = 30`.
-/
@[unconditional]
theorem firstReturn_symm_pos_iff {N : ℕ} (hN : 1 < N) :
    isFirstReturnSymmetric N ∧ isFirstReturnPositive N ↔ N.Prime ∨ N = 30 := by
  constructor
  · rintro ⟨hsym, hpos⟩
    have hsq := isFirstReturnSymmetric_imp_squarefree hN hsym
    obtain ⟨m, hm⟩ := hsym.1
    rcases m with _ | _ | m'
    · left
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : omegaCount N = 1)
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      rw [hp, Finset.prod_singleton] at hprod; rw [← hprod]
      exact (Nat.mem_primeFactors.mp (by simp [hp] : p ∈ N.primeFactors)).1
    · right; exact eq_30_of_omegaCount_eq_three hN hsym (by omega)
    · exfalso; exact not_isFirstReturnPositive_of_five_le_omega (by omega) hpos
  · rintro (hp | rfl)
    · exact prime_isFirstReturnSymmAndPos hp
    · exact thirty_isFirstReturnSymmAndPos

/--
**Proved:** Unimodular sharpening: for every `N > 1`, `isFirstReturnSymmetric N`,
`isFirstReturnPositive N`, and `(Polynomial.cyclotomic N ℤ).eval 1 = 1` hold iff `N = 30`.

**Intuition:** Adding cyclotomic unimodularity removes the prime family (`Φ_p(1) = p > 1`) and
isolates `N = 30` as the unique solution across all degrees.
-/
@[unconditional]
theorem firstReturn_symm_pos_unimodular_iff {N : ℕ} (hN : 1 < N) :
    isFirstReturnSymmetric N ∧ isFirstReturnPositive N ∧
        (Polynomial.cyclotomic N ℤ).eval 1 = 1 ↔ N = 30 := by
  constructor
  · rintro ⟨hsym, hpos, hunim⟩
    rcases (firstReturn_symm_pos_iff hN).mp ⟨hsym, hpos⟩ with hp | h30
    · have := (cyclotomic_eval_one_eq_one_iff hN).mp hunim
      simp [omegaCount, hp.primeFactors] at this
    · exact h30
  · rintro rfl
    exact ⟨thirty_isFirstReturnSymmAndPos.1, thirty_isFirstReturnSymmAndPos.2,
      (cyclotomic_eval_one_eq_one_iff (by norm_num)).mpr (by rw [omegaCount, primeFactors_30]; norm_num)⟩

/-! ## Section 3: Load-Bearing Controls & Structural Obstructions -/

/--
**Proved:** Control `N = 6 = 2·3`: `Φ_6(1) = 1`, yet `¬ isFirstReturnSymmetric 6` (`ω(6) = 2`).

**Intuition:** Unimodularity alone does not imply first-return symmetry.
-/
@[unconditional]
theorem control_N6 :
    (Polynomial.cyclotomic 6 ℤ).eval 1 = 1 ∧ ¬ isFirstReturnSymmetric 6 :=
  ⟨(cyclotomic_eval_one_eq_one_iff (by norm_num)).mpr (by rw [omegaCount, primeFactors_6]; norm_num),
    by rintro ⟨⟨k, hk⟩, _⟩; rw [omegaCount, primeFactors_6] at hk; norm_num at hk⟩

/--
**Proved:** Control `N = 42 = 2·3·7`: odd `ω(42) = 3`, `Φ_42(1) = 1`, `s(42) = 41`, yet
`¬ isFirstReturnSymmetric 42`.

**Intuition:** Odd factor count and unimodularity still fail without `s(N) ≡ 1 [MOD N]`.
-/
@[unconditional]
theorem control_N42 :
    Odd (omegaCount 42) ∧ (Polynomial.cyclotomic 42 ℤ).eval 1 = 1 ∧
      firstReturnSum 42 = 41 ∧ ¬ isFirstReturnSymmetric 42 := by
  have homega : omegaCount 42 = 3 := by rw [omegaCount, primeFactors_42]; norm_num
  have hsum : firstReturnSum 42 = 41 := by rw [firstReturnSum, primeFactors_42]; norm_num
  exact ⟨⟨1, by omega⟩, (cyclotomic_eval_one_eq_one_iff (by norm_num)).mpr (by omega), hsum,
    by rintro ⟨_, hmod⟩; rw [hsum] at hmod; norm_num [Nat.ModEq] at hmod⟩

/--
**Proved:** Control `N = 858 = 2·3·11·13`: `s(858) ≡ 1 [MOD 858]`, `Φ_858(1) = 1`, even
`ω(858) = 4`, yet `¬ isFirstReturnSymmetric 858`.

**Intuition:** Isolates `Odd (ω(N))` as independent of the Giuga congruence and unimodularity.
-/
@[unconditional]
theorem control_N858 :
    firstReturnSum 858 ≡ 1 [MOD 858] ∧ (Polynomial.cyclotomic 858 ℤ).eval 1 = 1 ∧
      Even (omegaCount 858) ∧ ¬ isFirstReturnSymmetric 858 := by
  have homega : omegaCount 858 = 4 := by rw [omegaCount, primeFactors_858]; norm_num
  have hsum : firstReturnSum 858 = 859 := by rw [firstReturnSum, primeFactors_858]; norm_num
  exact ⟨by rw [hsum]; norm_num [Nat.ModEq],
    (cyclotomic_eval_one_eq_one_iff (by norm_num)).mpr (by omega), ⟨2, by omega⟩,
    by rintro ⟨⟨k, hk⟩, _⟩; omega⟩

/--
**Proved:** Control `N = 66198 = 2·3·11·17·59`: satisfies `isFirstReturnSymmetric 66198` and
`Φ_66198(1) = 1`, yet fails `isFirstReturnPositive 66198` at `k _ = 1` (`modePhase = 49648 / 33099`).

**Intuition:** Rules out the 5-prime odd Giuga number strictly by primitive mode phase positivity.
-/
@[unconditional]
theorem control_N66198 :
    isFirstReturnSymmetric 66198 ∧ (Polynomial.cyclotomic 66198 ℤ).eval 1 = 1 ∧
      ¬ isFirstReturnPositive 66198 := by
  have homega : omegaCount 66198 = 5 := by rw [omegaCount, primeFactors_66198]; norm_num
  have hsum : firstReturnSum 66198 = 66199 := by rw [firstReturnSum, primeFactors_66198]; norm_num
  refine ⟨⟨⟨2, by omega⟩, by rw [hsum]; norm_num [Nat.ModEq]⟩,
    (cyclotomic_eval_one_eq_one_iff (by norm_num)).mpr (by omega), fun hpos => ?_⟩
  have hphase : modePhase 66198 (fun _ => 1) = (49648 : ℝ) / 33099 := by
    rw [modePhase, primeFactors_66198]; norm_num [Finset.sum_insert]
  have hval : ValidMode 66198 (fun _ => 1) := fun p hp =>
    ⟨le_rfl, (Nat.mem_primeFactors.mp hp).1.one_lt⟩
  linarith [cos_pi_mul_neg_of_mem_Ioo (b := (49648 : ℝ) / 33099) (by norm_num) (by norm_num),
    hphase ▸ hpos (fun _ => 1) hval]

/--
**Proved:** Every primitive 30th root of unity satisfies `z ^ 15 = -1`, and `30` is not a square in `ℤ`.

**Intuition:** Records centered half-period negation and irrationality of `√30` at `N = 30`.
-/
@[unconditional]
theorem dual_centered_clocks_N30 :
    (∀ z : ℂ, IsPrimitiveRoot z 30 → z ^ 15 = -1) ∧ ¬ ∃ d : ℤ, d ^ 2 = 30 := by
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases sq_eq_one_iff.mp
        (by rw [← pow_mul]; simpa using hz.pow_eq_one : (z ^ 15) ^ 2 = 1) with h1 | hm1
    · exfalso; have := hz.dvd_of_pow_eq_one 15 h1; omega
    · exact hm1
  · rintro ⟨d, hd⟩
    have : -6 < d := by nlinarith
    have : d < 6 := by nlinarith
    interval_cases d <;> norm_num at hd

/--
**Proved:** In any group `G`, elements of orders `2`, `3`, and `5` are pairwise non-conjugate
under every group automorphism `φ : G ≃* G`.

**Intuition:** Separates the three prime-order clock factors `{2, 3, 5}` of `N = 30`.
-/
@[unconditional]
theorem distinct_orders_2_3_5_no_conjugacy {G : Type*} [Group G] (s₂ s₃ s₅ : G)
    (h2 : orderOf s₂ = 2) (h3 : orderOf s₃ = 3) (h5 : orderOf s₅ = 5) :
    ¬ (∃ φ : G ≃* G, φ s₂ = s₃) ∧
    ¬ (∃ φ : G ≃* G, φ s₂ = s₅) ∧
    ¬ (∃ φ : G ≃* G, φ s₃ = s₅) :=
  ⟨by rintro ⟨φ, hφ⟩; have := MulEquiv.orderOf_eq φ s₂; rw [hφ, h2, h3] at this; norm_num at this,
   by rintro ⟨φ, hφ⟩; have := MulEquiv.orderOf_eq φ s₂; rw [hφ, h2, h5] at this; norm_num at this,
   by rintro ⟨φ, hφ⟩; have := MulEquiv.orderOf_eq φ s₃; rw [hφ, h3, h5] at this; norm_num at this⟩

/--
**Proved:** Euler totients of the omitted-fold complements and full modulus of `30 = 2·3·5` are
`φ(15) = 8`, `φ(10) = 4`, `φ(6) = 2`, and `φ(30) = 8`.

**Intuition:** Records the cyclotomic degree profile of the pairwise quotients and `N = 30`.
-/
@[unconditional]
theorem omitted_fold_complements_N30 :
    Nat.totient 15 = 8 ∧ Nat.totient 10 = 4 ∧ Nat.totient 6 = 2 ∧ Nat.totient 30 = 8 := by
  have ht2 : Nat.totient 2 = 1 := Nat.totient_prime (by norm_num)
  have ht3 : Nat.totient 3 = 2 := Nat.totient_prime (by norm_num)
  have ht5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.totient_mul (by norm_num), ht3, ht5]
  · rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.totient_mul (by norm_num), ht2, ht5]
  · rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.totient_mul (by norm_num), ht2, ht3]
  · rw [show (30 : ℕ) = 2 * 15 by norm_num, Nat.totient_mul (by norm_num),
      show (15 : ℕ) = 3 * 5 by norm_num, Nat.totient_mul (by norm_num), ht2, ht3, ht5]

/-- Standard `A_4` Cartan/Gram matrix over `ℤ`. -/
def gramA4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0;
    -1,  2, -1, 0;
     0, -1,  2, -1;
     0,  0, -1, 2]

/-- Direct-sum Gram matrix `A_4^{⊕6}` of rank `24` over `ℤ`. -/
def gramA4Six : Matrix (Fin 6 × Fin 4) (Fin 6 × Fin 4) ℤ :=
  (Matrix.blockDiagonal (fun _ : Fin 6 => gramA4)).reindex
    (Equiv.prodComm (Fin 4) (Fin 6)) (Equiv.prodComm (Fin 4) (Fin 6))

private lemma gramA4_det : gramA4.det = 5 := by decide

private lemma gramA4_isSymm : gramA4.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gramA4]

private lemma gramA4_posDef : (gramA4.map (Int.cast : ℤ → ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [gramA4], fun x hx => ?_⟩
  have hq : star x ⬝ᵥ (gramA4.map (Int.cast : ℤ → ℝ)) *ᵥ x =
      (x 0) ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 3) ^ 2 + (x 3) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, gramA4]; ring
  rw [hq]; by_contra hle; push Not at hle
  have h0 : x 0 = 0 := by nlinarith
  have h1 : x 1 = 0 := by nlinarith
  have h2 : x 2 = 0 := by nlinarith
  have h3 : x 3 = 0 := by nlinarith
  exact hx (funext fun i => by fin_cases i <;> assumption)

/--
**Proved:** The rank-24 lattice Gram matrix `A_4^{⊕6}` is symmetric, has even diagonal entries
(all `2`), is positive definite over `ℝ`, has rank `24`, and has determinant `15625 = 5^6 ≠ 1`.

**Intuition:** Rank-24 even positive-definite false-positive control showing why unimodularity
(`det = 1`) is load-bearing to separate `E_8^3` / Niemeier lattices from `A_4^{⊕6}`.
-/
@[unconditional]
theorem control_lattice_A4_six :
    gramA4Six.IsSymm ∧
    (∀ i, gramA4Six i i = 2) ∧
    (gramA4Six.map (Int.cast : ℤ → ℝ)).PosDef ∧
    Fintype.card (Fin 6 × Fin 4) = 24 ∧
    gramA4Six.det = 15625 ∧
    gramA4Six.det ≠ 1 := by
  have hsymm : gramA4Six.IsSymm := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [gramA4Six, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
    by_cases hab : a = b
    · subst hab; simpa using (congrArg (fun M => M j i) gramA4_isSymm).symm
    · simp [hab, Ne.symm hab]
  have hdiag : ∀ i, gramA4Six i i = 2 := by
    rintro ⟨a, i⟩
    simp only [gramA4Six, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply, ite_true]
    fin_cases i <;> simp [gramA4]
  have hpos : (gramA4Six.map (Int.cast : ℤ → ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext ⟨a, i⟩ ⟨b, j⟩
               simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
               exact congrArg (Int.cast : ℤ → ℝ)
                 (by simpa [Matrix.transpose_apply] using congrArg (fun M => M (a, i) (b, j)) hsymm),
      fun x hx => ?_⟩
    have hsplit : star x ⬝ᵥ (gramA4Six.map (Int.cast : ℤ → ℝ)) *ᵥ x =
        ∑ a : Fin 6, star (fun i : Fin 4 => x (a, i)) ⬝ᵥ
          (gramA4.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i : Fin 4 => x (a, i)) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [gramA4Six, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hsplit]
    obtain ⟨⟨a₀, i₀⟩, hne⟩ : ∃ p : Fin 6 × Fin 4, x p ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    have hnn : ∀ a : Fin 6, 0 ≤ star (fun i : Fin 4 => x (a, i)) ⬝ᵥ
        (gramA4.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i : Fin 4 => x (a, i)) := fun a => by
      by_cases ha : (fun i : Fin 4 => x (a, i)) = 0
      · simp [ha]
      · exact le_of_lt ((Matrix.posDef_iff_dotProduct_mulVec.mp gramA4_posDef).2 ha)
    have hlt0 := (Matrix.posDef_iff_dotProduct_mulVec.mp gramA4_posDef).2
      (fun hz => hne (congrFun hz i₀) : (fun i : Fin 4 => x (a₀, i)) ≠ 0)
    exact lt_of_lt_of_le hlt0 (Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ a₀))
  have hdet : gramA4Six.det = 15625 := by
    simp only [gramA4Six, Matrix.det_reindex_self, Matrix.det_blockDiagonal, gramA4_det,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  exact ⟨hsymm, hdiag, hpos, by decide, hdet, by omega⟩

/-! ## Section 4: Headline Theorem -/

/--
**Proved:** Unconditional (`𝒱 = ∅`) summary theorem for first-return uniqueness at `N = 30`:
1. For all `N > 1`, `isFirstReturnSymmetric N ∧ isFirstReturnPositive N ↔ N.Prime ∨ N = 30`.
2. For all `N > 1`, adding `(Polynomial.cyclotomic N ℤ).eval 1 = 1` uniquely forces `N = 30`.
3. Load-bearing arithmetic controls at `N = 6, 42, 858, 66198` separate unimodularity, odd
   `ω(N)`, Giuga congruence, and strict primitive mode positivity.
4. Dual centered clocks (`z ^ 15 = -1` for every primitive 30th root, `30` non-square in `ℤ`),
   pairwise automorphism non-conjugacy of elements of orders `2, 3, 5`, and omitted-fold totients
   `φ(15) = 8`, `φ(10) = 4`, `φ(6) = 2`, `φ(30) = 8`.
5. Rank-24 even positive-definite control `A₄^{⊕6}` satisfies `det = 5⁶ = 15625 ≠ 1`.

**Intuition:** Packages the arithmetic uniqueness of `N = 30` alongside every load-bearing
negative control and structural obstruction separating `N = 30` from adjacent moduli and
non-unimodular rank-24 lattices.
-/
@[unconditional]
theorem first_return_degree30_uniqueness_headline :
    (∀ {N : ℕ}, 1 < N →
      (isFirstReturnSymmetric N ∧ isFirstReturnPositive N ↔ N.Prime ∨ N = 30)) ∧
    (∀ {N : ℕ}, 1 < N →
      (isFirstReturnSymmetric N ∧ isFirstReturnPositive N ∧
        (Polynomial.cyclotomic N ℤ).eval 1 = 1 ↔ N = 30)) ∧
    ((Polynomial.cyclotomic 6 ℤ).eval 1 = 1 ∧ ¬ isFirstReturnSymmetric 6) ∧
    (Odd (omegaCount 42) ∧ (Polynomial.cyclotomic 42 ℤ).eval 1 = 1 ∧
      firstReturnSum 42 = 41 ∧ ¬ isFirstReturnSymmetric 42) ∧
    (firstReturnSum 858 ≡ 1 [MOD 858] ∧ (Polynomial.cyclotomic 858 ℤ).eval 1 = 1 ∧
      Even (omegaCount 858) ∧ ¬ isFirstReturnSymmetric 858) ∧
    (isFirstReturnSymmetric 66198 ∧ (Polynomial.cyclotomic 66198 ℤ).eval 1 = 1 ∧
      ¬ isFirstReturnPositive 66198) ∧
    ((∀ z : ℂ, IsPrimitiveRoot z 30 → z ^ 15 = -1) ∧ ¬ ∃ d : ℤ, d ^ 2 = 30) ∧
    (∀ {G : Type} [Group G] (s₂ s₃ s₅ : G),
      orderOf s₂ = 2 → orderOf s₃ = 3 → orderOf s₅ = 5 →
      ¬ (∃ φ : G ≃* G, φ s₂ = s₃) ∧
      ¬ (∃ φ : G ≃* G, φ s₂ = s₅) ∧
      ¬ (∃ φ : G ≃* G, φ s₃ = s₅)) ∧
    (Nat.totient 15 = 8 ∧ Nat.totient 10 = 4 ∧ Nat.totient 6 = 2 ∧ Nat.totient 30 = 8) ∧
    (gramA4Six.IsSymm ∧
      (∀ i, gramA4Six i i = 2) ∧
      (gramA4Six.map (Int.cast : ℤ → ℝ)).PosDef ∧
      Fintype.card (Fin 6 × Fin 4) = 24 ∧
      gramA4Six.det = 5 ^ 6 ∧
      gramA4Six.det ≠ 1) := by
  refine ⟨fun hN => firstReturn_symm_pos_iff hN,
    fun hN => firstReturn_symm_pos_unimodular_iff hN,
    control_N6, control_N42, control_N858, control_N66198,
    dual_centered_clocks_N30,
    fun s₂ s₃ s₅ h2 h3 h5 => distinct_orders_2_3_5_no_conjugacy s₂ s₃ s₅ h2 h3 h5,
    omitted_fold_complements_N30,
    ⟨control_lattice_A4_six.1, control_lattice_A4_six.2.1, control_lattice_A4_six.2.2.1,
      control_lattice_A4_six.2.2.2.1, by rw [control_lattice_A4_six.2.2.2.2.1]; norm_num,
      control_lattice_A4_six.2.2.2.2.2⟩⟩

end UniversalRelativityCert.Lattices.FirstReturnDegree30Uniqueness
