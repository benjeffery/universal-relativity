import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false

/-!
# Adelic Additive Character Compatibility and Coherent-Refinement Half-Density

**Proved:** For every rational `x : ℚ` and every prime `p`, the Bézout-defined `p`-primary
fractional part `padicFracPart p x ∈ [0, 1)` is the unique rational in `ℤ[1/p] ∩ [0, 1)` whose
difference from `x` is `p`-locally integral (`¬ p ∣ (x - r).den`). Defining the archimedean
additive character `archPsi x := exp(-2πi x)` and finite-place additive characters
`padicPsi p x := exp(2πi · padicFracPart p x)` yields unit-modulus additive homomorphisms
trivial on `ℤ` and at all primes not dividing `x.den`, satisfying the global **Adelic Phase
Product Formula** `archPsi x * ∏ p ∈ S, padicPsi p x = 1` for every finite prime set `S`
covering `x.den.primeFactors`. This is paired side-by-side with the reused scalar magnitude
product formula (`scalar_product_formula` and `abs_product_formula`) alongside negative controls
for an omitted prime (`x = 1/2, S = ∅`) and a flipped archimedean sign (`x = 1/3`).
Independently, for every natural number `p ≥ 2` and `a : ℂ`, the isometric `p`-fold coherent
refinement condition `p · ‖p^(-a)‖² = 1` holds if and only if `a.re = 1 / 2`, while the
residual phase `exp(-i t log p)` is unitary and multiplicative.

**Intuition:** Formalises the exact magnitude/phase pairing (`∏_v |x|_v = 1` together with
`∏_v ψ_v(x) = 1`) and the half-density normalisation law (`p |p^{-a}|² = 1 ↔ Re a = 1/2`,
with unitary multiplicative phases).

* **Inputs:** The additive characters use rational arithmetic and Bézout identities. Real and
  complex operations enter through logarithms, exponentials and norms.
* **Scope:** Additive characters are defined on `ℚ`, magnitude balances on `ℚˣ`, and the
  isometric refinement lemma on finite multiplicities `p ≥ 2` and `m ≥ 1` with `a : ℂ`.
* **Verification status:** Every headline and supporting theorem in this module is tagged
  `@[unconditional]` with empty variation surface (`𝒱 = ∅`).
-/

namespace UniversalRelativityCert.Arithmetic.AdelicPhaseCompatibility

open BigOperators Finset
open UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy

/-! ### 1. Local Integrality and `p`-Power Denominators
-/

/-- A rational `z` is `q`-locally integral if `q` does not divide its reduced denominator.
-/
def isLocalInt (q : ℕ) (z : ℚ) : Prop :=
  ¬ q ∣ z.den

/-- A rational `r` lies in `ℤ[1/p]` if it can be written as `c / p^k` with `c : ℤ`, `k : ℕ`.
-/
def isPPowerDenom (p : ℕ) (r : ℚ) : Prop :=
  ∃ (k : ℕ) (c : ℤ), r = (c : ℚ) / ((p : ℚ) ^ k)

/-- If `z = a / b` with `0 < b`, then the reduced denominator `z.den` divides `b`.
-/
private theorem den_dvd_of_eq_int_div_nat {z : ℚ} {a : ℤ} {b : ℕ} (hb : 0 < b)
    (h : z = (a : ℚ) / (b : ℚ)) : z.den ∣ b := by
  have hbz : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hdz : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
  have hmulQ : (z.num : ℚ) * (b : ℚ) = (a : ℚ) * (z.den : ℚ) := by
    calc (z.num : ℚ) * (b : ℚ)
        = (z.num : ℚ) / (z.den : ℚ) * (z.den : ℚ) * (b : ℚ) := by
            rw [div_mul_cancel₀ _ hdz]
      _ = z * (z.den : ℚ) * (b : ℚ) := by rw [Rat.num_div_den z]
      _ = ((a : ℚ) / (b : ℚ)) * (b : ℚ) * (z.den : ℚ) := by rw [h]; ring
      _ = (a : ℚ) * (z.den : ℚ) := by rw [div_mul_cancel₀ _ hbz]
  have hmulZ : z.num * (b : ℤ) = a * (z.den : ℤ) := by exact_mod_cast hmulQ
  have hdvdZ : (z.den : ℤ) ∣ z.num * (b : ℤ) := ⟨a, by linarith⟩
  have hdvdN : z.den ∣ z.num.natAbs * b := by
    have := Int.natCast_dvd.mp hdvdZ
    simpa [Int.natAbs_mul] using this
  exact (z.reduced.symm).dvd_of_dvd_mul_left hdvdN

/-- Representation `z = a / b` with `0 < b` and `¬ q ∣ b` implies `isLocalInt q z`.
-/
private theorem isLocalInt_of_eq_int_div_nat {q : ℕ} {z : ℚ} {a : ℤ} {b : ℕ}
    (hb : 0 < b) (hndvd : ¬ q ∣ b) (h : z = (a : ℚ) / (b : ℚ)) : isLocalInt q z := by
  intro hd
  exact hndvd (dvd_trans hd (den_dvd_of_eq_int_div_nat hb h))

/-- `0` is `q`-locally integral for every prime `q`.
-/
private theorem isLocalInt_zero {q : ℕ} (hq : q.Prime) : isLocalInt q 0 := by
  unfold isLocalInt
  simpa using hq.not_dvd_one

/-- Every integer is `q`-locally integral for every prime `q`.
-/
private theorem isLocalInt_intCast {q : ℕ} (hq : q.Prime) (n : ℤ) : isLocalInt q (n : ℚ) := by
  unfold isLocalInt
  simpa [Rat.den_intCast] using hq.not_dvd_one

/-- Negation preserves `q`-local integrality.
-/
private theorem isLocalInt_neg {q : ℕ} {x : ℚ} (hx : isLocalInt q x) : isLocalInt q (-x) := by
  unfold isLocalInt at *
  simpa [Rat.neg_den] using hx

/-- Addition preserves `q`-local integrality when `q` is prime.
-/
private theorem isLocalInt_add {q : ℕ} (hq : q.Prime) {x y : ℚ}
    (hx : isLocalInt q x) (hy : isLocalInt q y) : isLocalInt q (x + y) := by
  have hb : 0 < x.den * y.den := Nat.mul_pos x.den_pos y.den_pos
  have hndvd : ¬ q ∣ x.den * y.den := by
    intro hd
    exact (hq.dvd_mul.mp hd).elim hx hy
  have hxy : x + y =
      ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    have hdx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hdy : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    calc x + y
        = (x.num : ℚ) / (x.den : ℚ) + (y.num : ℚ) / (y.den : ℚ) := by
            rw [Rat.num_div_den x, Rat.num_div_den y]
      _ = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
            push_cast
            field_simp [hdx, hdy]
  exact isLocalInt_of_eq_int_div_nat hb hndvd hxy

/-- Subtraction preserves `q`-local integrality when `q` is prime.
-/
private theorem isLocalInt_sub {q : ℕ} (hq : q.Prime) {x y : ℚ}
    (hx : isLocalInt q x) (hy : isLocalInt q y) : isLocalInt q (x - y) := by
  rw [sub_eq_add_neg]
  exact isLocalInt_add hq hx (isLocalInt_neg hy)

/-- Finite sums preserve `q`-local integrality when `q` is prime.
-/
private theorem isLocalInt_sum {ι : Type*} [DecidableEq ι] {q : ℕ} (hq : q.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, isLocalInt q (f i)) :
    isLocalInt q (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isLocalInt_zero hq
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact isLocalInt_add hq (hf a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Any element of `ℤ[1/p]` is `q`-locally integral at every prime `q ≠ p`.
-/
private theorem isLocalInt_of_isPPowerDenom_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) {r : ℚ} (hr : isPPowerDenom p r) : isLocalInt q r := by
  rcases hr with ⟨k, c, rfl⟩
  have hb : 0 < p ^ k := pow_pos hp.pos k
  have hndvd : ¬ q ∣ p ^ k := by
    intro hd
    have hqp : q ∣ p := hq.dvd_of_dvd_pow hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
  have hr' : (c : ℚ) / ((p : ℚ) ^ k) = (c : ℚ) / ((p ^ k : ℕ) : ℚ) := by
    push_cast; rfl
  exact isLocalInt_of_eq_int_div_nat hb hndvd hr'

/-- A rational that is `q`-locally integral at every prime `q` is an integer.
-/
private theorem exists_int_of_forall_prime_isLocalInt {z : ℚ}
    (h : ∀ q : ℕ, q.Prime → isLocalInt q z) : ∃ n : ℤ, z = (n : ℚ) := by
  have hden : z.den = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    exact h q hq hqd
  refine ⟨z.num, ?_⟩
  rw [← Rat.num_div_den z, hden]
  simp

/-- `0` lies in `ℤ[1/p]`.
-/
private theorem isPPowerDenom_zero (p : ℕ) : isPPowerDenom p 0 :=
  ⟨0, 0, by simp⟩

/-- `ℤ[1/p]` is closed under negation.
-/
private theorem isPPowerDenom_neg {p : ℕ} {r : ℚ} (hr : isPPowerDenom p r) :
    isPPowerDenom p (-r) := by
  rcases hr with ⟨k, c, rfl⟩
  refine ⟨k, -c, ?_⟩
  push_cast
  ring

/-- `ℤ[1/p]` is closed under addition.
-/
private theorem isPPowerDenom_add {p : ℕ} (hp : p.Prime) {r₁ r₂ : ℚ}
    (h₁ : isPPowerDenom p r₁) (h₂ : isPPowerDenom p r₂) : isPPowerDenom p (r₁ + r₂) := by
  rcases h₁ with ⟨k₁, c₁, rfl⟩
  rcases h₂ with ⟨k₂, c₂, rfl⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨k₁ + k₂, c₁ * (p : ℤ) ^ k₂ + c₂ * (p : ℤ) ^ k₁, ?_⟩
  push_cast
  rw [pow_add]
  field_simp [hp0]

/-- `ℤ[1/p]` is closed under subtraction.
-/
private theorem isPPowerDenom_sub {p : ℕ} (hp : p.Prime) {r₁ r₂ : ℚ}
    (h₁ : isPPowerDenom p r₁) (h₂ : isPPowerDenom p r₂) : isPPowerDenom p (r₁ - r₂) := by
  rw [sub_eq_add_neg]
  exact isPPowerDenom_add hp h₁ (isPPowerDenom_neg h₂)

/-- Subtracting an integer keeps a rational inside `ℤ[1/p]`.
-/
private theorem isPPowerDenom_sub_intCast {p : ℕ} (hp : p.Prime) {r : ℚ}
    (hr : isPPowerDenom p r) (n : ℤ) : isPPowerDenom p (r - (n : ℚ)) := by
  refine isPPowerDenom_sub hp hr ⟨0, n, ?_⟩
  simp

/-- Uniqueness engine: `ℤ[1/p] ∩ ℤ_(p) = ℤ`.
-/
private theorem exists_int_of_isPPowerDenom_of_isLocalInt {p : ℕ} (hp : p.Prime) {z : ℚ}
    (hpow : isPPowerDenom p z) (hloc : isLocalInt p z) : ∃ n : ℤ, z = (n : ℚ) := by
  refine exists_int_of_forall_prime_isLocalInt fun q hq => ?_
  by_cases hqp : p = q
  · subst hqp; exact hloc
  · exact isLocalInt_of_isPPowerDenom_ne hp hq hqp hpow

/-! ### 2. Canonical `p`-Primary Fractional Part via Bézout Decomposition
-/

/--
Raw Bézout `p`-primary fractional part of `x : ℚ`: decomposing `x.den = p^k · m` with
`k = x.den.factorization p` and `p ∤ m`, let `u = Int.gcdA m (p^k)` so `u · m + v · p^k = 1`,
and return `(x.num · u) / p^k`.
-/
def padicFracRaw (p : ℕ) (x : ℚ) : ℚ :=
  let k : ℕ := x.den.factorization p
  let m : ℕ := x.den / p ^ k
  let u : ℤ := Int.gcdA (m : ℤ) ((p ^ k : ℕ) : ℤ)
  ((x.num * u : ℤ) : ℚ) / ((p : ℚ) ^ k)

/--
Canonical `p`-primary fractional part `padicFracPart p x ∈ [0, 1)` of a rational `x : ℚ`:
takes `Int.fract (padicFracRaw p x)` when `p` is prime and divides `x.den`, and `0` otherwise.
-/
def padicFracPart (p : ℕ) (x : ℚ) : ℚ :=
  if p.Prime ∧ p ∣ x.den then Int.fract (padicFracRaw p x) else 0

/-- `padicFracPart p x` is always nonnegative.
-/
@[unconditional]
theorem padicFracPart_nonneg (p : ℕ) (x : ℚ) : 0 ≤ padicFracPart p x := by
  unfold padicFracPart
  split_ifs
  · exact Int.fract_nonneg _
  · exact le_rfl

/-- `padicFracPart p x` is always strictly less than `1`.
-/
@[unconditional]
theorem padicFracPart_lt_one (p : ℕ) (x : ℚ) : padicFracPart p x < 1 := by
  unfold padicFracPart
  split_ifs
  · exact Int.fract_lt_one _
  · norm_num

/-- `padicFracPart p x = 0` when `p` is not prime.
-/
@[unconditional]
theorem padicFracPart_eq_zero_of_not_prime {p : ℕ} (hp : ¬ p.Prime) (x : ℚ) :
    padicFracPart p x = 0 := by
  unfold padicFracPart
  simp [hp]

/-- `padicFracPart p x = 0` when `p` does not divide `x.den`.
-/
@[unconditional]
theorem padicFracPart_eq_zero_of_not_dvd_den {p : ℕ} {x : ℚ} (h : ¬ p ∣ x.den) :
    padicFracPart p x = 0 := by
  unfold padicFracPart
  simp [h]

/-- `padicFracPart p n = 0` for every integer `n` and every `p : ℕ`.
-/
@[unconditional]
theorem padicFracPart_int (p : ℕ) (n : ℤ) : padicFracPart p (n : ℚ) = 0 := by
  by_cases hp : p.Prime
  · exact padicFracPart_eq_zero_of_not_dvd_den (by simpa [Rat.den_intCast] using hp.not_dvd_one)
  · exact padicFracPart_eq_zero_of_not_prime hp (n : ℚ)

/-- `padicFracPart p x` always lies in `ℤ[1/p]` whenever `p` is prime.
-/
private theorem padicFracPart_isPPowerDenom {p : ℕ} (hp : p.Prime) (x : ℚ) :
    isPPowerDenom p (padicFracPart p x) := by
  unfold padicFracPart
  split_ifs with h
  · rw [Int.fract]
    refine isPPowerDenom_sub_intCast hp ?_ ⌊padicFracRaw p x⌋
    unfold padicFracRaw
    exact ⟨x.den.factorization p,
      x.num * Int.gcdA ((x.den / p ^ x.den.factorization p : ℕ) : ℤ)
        ((p ^ x.den.factorization p : ℕ) : ℤ), rfl⟩
  · exact isPPowerDenom_zero p

/-- Core Bézout identity: `x - padicFracRaw p x` is `p`-locally integral.
-/
private theorem sub_padicFracRaw_isLocalInt {p : ℕ} (hp : p.Prime) (x : ℚ) :
    isLocalInt p (x - padicFracRaw p x) := by
  let k : ℕ := x.den.factorization p
  let m : ℕ := x.den / p ^ k
  have hpk_dvd : p ^ k ∣ x.den := Nat.ordProj_dvd x.den p
  have hden_eq : p ^ k * m = x.den := Nat.mul_div_cancel' hpk_dvd
  have hm_pos : 0 < m := by
    by_contra h
    push Not at h
    have hm0 : m = 0 := Nat.le_zero.mp h
    have : x.den = 0 := by rw [← hden_eq, hm0, mul_zero]
    exact x.den_nz this
  have hndvd_m : ¬ p ∣ m := by
    intro hpm
    have hpow_dvd : p ^ (k + 1) ∣ x.den := by
      rcases hpm with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc x.den = p ^ k * m := hden_eq.symm
        _ = p ^ k * (p * t) := by rw [ht]
        _ = p ^ (k + 1) * t := by rw [pow_succ]; ring
    have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization x.den_nz).mp hpow_dvd
    omega
  have hcop : Nat.Coprime m (p ^ k) :=
    ((hp.coprime_iff_not_dvd).mpr hndvd_m).symm.pow_right k
  let u : ℤ := Int.gcdA (m : ℤ) ((p ^ k : ℕ) : ℤ)
  let v : ℤ := Int.gcdB (m : ℤ) ((p ^ k : ℕ) : ℤ)
  have hbez : (m : ℤ) * u + ((p ^ k : ℕ) : ℤ) * v = 1 := by
    have hgcd := Int.gcd_eq_gcd_ab (m : ℤ) ((p ^ k : ℕ) : ℤ)
    have hgcd1 : Int.gcd (m : ℤ) ((p ^ k : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hcop.gcd_eq_one
    rw [hgcd1] at hgcd
    exact hgcd.symm
  have hdiff : x - padicFracRaw p x = ((x.num * v : ℤ) : ℚ) / (m : ℚ) := by
    let a : ℤ := x.num
    have hpk_ne : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hdenQ : (x.den : ℚ) = (p : ℚ) ^ k * (m : ℚ) := by exact_mod_cast hden_eq.symm
    have hbezQ : (m : ℚ) * (u : ℚ) + (p : ℚ) ^ k * (v : ℚ) = 1 := by exact_mod_cast hbez
    have hxeq : x = (a : ℚ) / ((p : ℚ) ^ k * (m : ℚ)) := by
      rw [← hdenQ, Rat.num_div_den]
    have hraw : padicFracRaw p x = ((a : ℚ) * (u : ℚ)) / ((p : ℚ) ^ k) := by
      change ((a * u : ℤ) : ℚ) / ((p : ℚ) ^ k) = _
      push_cast; rfl
    change x - padicFracRaw p x = ((a * v : ℤ) : ℚ) / (m : ℚ)
    rw [hraw, hxeq]
    push_cast
    field_simp [hpk_ne, hm_ne]
    linear_combination -(a : ℚ) * hbezQ
  exact isLocalInt_of_eq_int_div_nat hm_pos hndvd_m hdiff

/-- `x - padicFracPart p x` is `p`-locally integral for every prime `p` and `x : ℚ`.
-/
private theorem padicFracPart_sub_isLocalInt {p : ℕ} (hp : p.Prime) (x : ℚ) :
    isLocalInt p (x - padicFracPart p x) := by
  unfold padicFracPart
  split_ifs with h
  · have hrew : x - Int.fract (padicFracRaw p x) =
        (x - padicFracRaw p x) + (⌊padicFracRaw p x⌋ : ℚ) := by
      rw [Int.fract]; ring
    rw [hrew]
    exact isLocalInt_add hp (sub_padicFracRaw_isLocalInt hp x)
      (isLocalInt_intCast hp ⌊padicFracRaw p x⌋)
  · rw [sub_zero]
    exact fun hd => h ⟨hp, hd⟩

/--
**Proved:** (Rigidity of `padicFracPart`) For any prime `p` and `x : ℚ`, any rational
`r ∈ [0, 1) ∩ ℤ[1/p]` with `¬ p ∣ (x - r).den` equals `padicFracPart p x`.

**Intuition:** Shows `padicFracPart p x` is completely independent of the choice of Bézout
witness `(u, v)` and exponent `k`.
-/
@[unconditional]
theorem padicFracPart_unique {p : ℕ} (hp : p.Prime) {x r : ℚ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hpow : isPPowerDenom p r) (hloc : isLocalInt p (x - r)) :
    r = padicFracPart p x := by
  have hdiff_pow : isPPowerDenom p (r - padicFracPart p x) :=
    isPPowerDenom_sub hp hpow (padicFracPart_isPPowerDenom hp x)
  have hdiff_loc : isLocalInt p (r - padicFracPart p x) := by
    have hrew : r - padicFracPart p x = (x - padicFracPart p x) - (x - r) := by ring
    rw [hrew]
    exact isLocalInt_sub hp (padicFracPart_sub_isLocalInt hp x) hloc
  obtain ⟨n, hn⟩ := exists_int_of_isPPowerDenom_of_isLocalInt hp hdiff_pow hdiff_loc
  have h0 : 0 ≤ padicFracPart p x := padicFracPart_nonneg p x
  have h1 : padicFracPart p x < 1 := padicFracPart_lt_one p x
  have hn_gt : (-1 : ℚ) < (n : ℚ) := by linarith
  have hn_lt : (n : ℚ) < 1 := by linarith
  have hn_gtZ : (-1 : ℤ) < n := by exact_mod_cast hn_gt
  have hn_ltZ : n < (1 : ℤ) := by exact_mod_cast hn_lt
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero] at hn
  linarith

/-- Any rational `r ∈ ℤ[1/p]` with `¬ p ∣ (x - r).den` differs from `padicFracPart p x` by an
integer.
-/
private theorem sub_padicFracPart_mem_int_of_spec {p : ℕ} (hp : p.Prime) {x r : ℚ}
    (hpow : isPPowerDenom p r) (hloc : isLocalInt p (x - r)) :
    ∃ n : ℤ, r - padicFracPart p x = (n : ℚ) := by
  have hdiff_pow : isPPowerDenom p (r - padicFracPart p x) :=
    isPPowerDenom_sub hp hpow (padicFracPart_isPPowerDenom hp x)
  have hdiff_loc : isLocalInt p (r - padicFracPart p x) := by
    have hrew : r - padicFracPart p x = (x - padicFracPart p x) - (x - r) := by ring
    rw [hrew]
    exact isLocalInt_sub hp (padicFracPart_sub_isLocalInt hp x) hloc
  exact exists_int_of_isPPowerDenom_of_isLocalInt hp hdiff_pow hdiff_loc

/-- `padicFracPart p` is additive modulo `ℤ` for every prime `p`.
-/
@[unconditional]
theorem padicFracPart_add_sub_mem_int {p : ℕ} (hp : p.Prime) (x y : ℚ) :
    ∃ n : ℤ, padicFracPart p (x + y) - (padicFracPart p x + padicFracPart p y) = (n : ℚ) := by
  have hpow : isPPowerDenom p (padicFracPart p x + padicFracPart p y) :=
    isPPowerDenom_add hp (padicFracPart_isPPowerDenom hp x) (padicFracPart_isPPowerDenom hp y)
  have hloc : isLocalInt p ((x + y) - (padicFracPart p x + padicFracPart p y)) := by
    have hrew : (x + y) - (padicFracPart p x + padicFracPart p y) =
        (x - padicFracPart p x) + (y - padicFracPart p y) := by ring
    rw [hrew]
    exact isLocalInt_add hp (padicFracPart_sub_isLocalInt hp x)
      (padicFracPart_sub_isLocalInt hp y)
  obtain ⟨m, hm⟩ := sub_padicFracPart_mem_int_of_spec hp hpow hloc
  exact ⟨-m, by push_cast; linarith⟩

/--
**Proved:** (Global Partial-Fraction Integrality) For any `x : ℚ` and any finite prime set `S`
containing `x.den.primeFactors`, the difference `(∑ p ∈ S, padicFracPart p x) - x` is an integer.

**Intuition:** Every prime factor of `x.den` is removed by its matching `p`-primary fractional
part without introducing denominators at any other prime, leaving no prime dividing the reduced
denominator.
-/
@[unconditional]
theorem global_frac_part_sub_mem_int (x : ℚ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : x.den.primeFactors ⊆ S) :
    ∃ n : ℤ, (∑ p ∈ S, padicFracPart p x) - x = (n : ℚ) := by
  classical
  refine exists_int_of_forall_prime_isLocalInt fun q hq => ?_
  by_cases hqS : q ∈ S
  · have hrew : (∑ p ∈ S, padicFracPart p x) - x =
        (∑ p ∈ S.erase q, padicFracPart p x) - (x - padicFracPart q x) := by
      have hsplit := Finset.add_sum_erase S (fun p => padicFracPart p x) hqS
      linarith
    rw [hrew]
    refine isLocalInt_sub hq ?_ (padicFracPart_sub_isLocalInt hq x)
    refine isLocalInt_sum hq (S.erase q) _ fun p hp => ?_
    have hne : p ≠ q := (Finset.mem_erase.mp hp).1
    have hpS : p ∈ S := (Finset.mem_erase.mp hp).2
    exact isLocalInt_of_isPPowerDenom_ne (hprime p hpS) hq hne
      (padicFracPart_isPPowerDenom (hprime p hpS) x)
  · refine isLocalInt_sub hq ?_ ?_
    · refine isLocalInt_sum hq S _ fun p hp => ?_
      have hne : p ≠ q := fun heq => hqS (heq ▸ hp)
      exact isLocalInt_of_isPPowerDenom_ne (hprime p hp) hq hne
        (padicFracPart_isPPowerDenom (hprime p hp) x)
    · unfold isLocalInt
      intro hd
      have hmem : q ∈ x.den.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, x.den_nz⟩
      exact hqS (hsub hmem)

/-! ### 3. Compatible Additive Characters `ψ_∞`, `ψ_p` and Adelic Phase Product Formula
-/

/-- Archimedean additive character `ψ_∞(x) = exp(-2πi x)` on `ℚ`.
-/
noncomputable def archPsi (x : ℚ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))

/-- Finite-place `p`-adic additive character `ψ_p(x) = exp(2πi · padicFracPart p x)` on `ℚ`.
-/
noncomputable def padicPsi (p : ℕ) (x : ℚ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (padicFracPart p x : ℂ))

/-- Place-indexed additive character on `Option ℕ`: `none ↦ ψ_∞`, `some p ↦ ψ_p`.
-/
noncomputable def placePsi (v : Option ℕ) (x : ℚ) : ℂ :=
  match v with
  | none => archPsi x
  | some p => padicPsi p x

/-- Helper: `exp(2πi · n) = 1` for every integer `n : ℤ`.
-/
private theorem exp_two_pi_I_int (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
  have hrew : 2 * Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [hrew]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- `archPsi 0 = 1`.
-/
@[unconditional]
theorem archPsi_zero : archPsi 0 = 1 := by
  simp [archPsi]

/-- `archPsi` is trivial on every integer.
-/
@[unconditional]
theorem archPsi_int (n : ℤ) : archPsi (n : ℚ) = 1 := by
  unfold archPsi
  have hrew : -2 * Real.pi * Complex.I * ((n : ℚ) : ℂ) =
      2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) := by
    push_cast; ring
  rw [hrew]
  exact exp_two_pi_I_int (-n)

/-- `archPsi` is an additive character on `ℚ`.
-/
@[unconditional]
theorem archPsi_add (x y : ℚ) : archPsi (x + y) = archPsi x * archPsi y := by
  unfold archPsi
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `archPsi` has unit complex modulus for every `x : ℚ`.
-/
@[unconditional]
theorem norm_archPsi_eq_one (x : ℚ) : ‖archPsi x‖ = 1 := by
  unfold archPsi
  have hrew : -2 * Real.pi * Complex.I * (x : ℂ) =
      ((-2 * Real.pi * (x : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `padicPsi p` equals `1` when `p` is not prime.
-/
@[unconditional]
theorem padicPsi_eq_one_of_not_prime {p : ℕ} (hp : ¬ p.Prime) (x : ℚ) : padicPsi p x = 1 := by
  simp [padicPsi, padicFracPart_eq_zero_of_not_prime hp]

/-- `padicPsi p x = 1` whenever `p` does not divide the reduced denominator `x.den`.
-/
@[unconditional]
theorem padicPsi_eq_one_of_not_dvd_den {p : ℕ} {x : ℚ} (h : ¬ p ∣ x.den) :
    padicPsi p x = 1 := by
  simp [padicPsi, padicFracPart_eq_zero_of_not_dvd_den h]

/-- `padicPsi p` is trivial on every integer `n : ℤ` and every `p : ℕ`.
-/
@[unconditional]
theorem padicPsi_int (p : ℕ) (n : ℤ) : padicPsi p (n : ℚ) = 1 := by
  simp [padicPsi, padicFracPart_int]

/-- `padicPsi p` is an additive character on `ℚ` for every `p : ℕ`.
-/
@[unconditional]
theorem padicPsi_add (p : ℕ) (x y : ℚ) : padicPsi p (x + y) = padicPsi p x * padicPsi p y := by
  by_cases hp : p.Prime
  · obtain ⟨n, hn⟩ := padicFracPart_add_sub_mem_int hp x y
    unfold padicPsi
    rw [← Complex.exp_add]
    have hsplit : (padicFracPart p (x + y) : ℂ) =
        ((padicFracPart p x : ℂ) + (padicFracPart p y : ℂ)) + (n : ℂ) := by
      have hQ : padicFracPart p (x + y) = (padicFracPart p x + padicFracPart p y) + (n : ℚ) := by
        linarith
      exact_mod_cast hQ
    rw [hsplit]
    have hrew : 2 * Real.pi * Complex.I *
        ((padicFracPart p x : ℂ) + (padicFracPart p y : ℂ) + (n : ℂ)) =
        (2 * Real.pi * Complex.I * (padicFracPart p x : ℂ) +
         2 * Real.pi * Complex.I * (padicFracPart p y : ℂ)) +
        2 * Real.pi * Complex.I * (n : ℂ) := by ring
    rw [hrew, Complex.exp_add, exp_two_pi_I_int n, mul_one]
  · simp [padicPsi_eq_one_of_not_prime hp]

/-- `padicPsi p` has unit complex modulus for every `p : ℕ` and `x : ℚ`.
-/
@[unconditional]
theorem norm_padicPsi_eq_one (p : ℕ) (x : ℚ) : ‖padicPsi p x‖ = 1 := by
  unfold padicPsi
  have hrew : 2 * Real.pi * Complex.I * (padicFracPart p x : ℂ) =
      ((2 * Real.pi * (padicFracPart p x : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I _

/--
**Proved:** (Adelic Phase Product Formula) For every rational `x : ℚ` and every finite set `S`
of primes containing `x.den.primeFactors`, `archPsi x * ∏ p ∈ S, padicPsi p x = 1`.

**Intuition:** Formalises `∏_v ψ_v(x) = 1`: the archimedean phase cancels the finite product of
all `p`-adic phases because `(∑ p ∈ S, {x}_p) - x ∈ ℤ`.
-/
@[unconditional]
theorem adelic_phase_product_formula (x : ℚ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : x.den.primeFactors ⊆ S) :
    archPsi x * ∏ p ∈ S, padicPsi p x = 1 := by
  obtain ⟨n, hn⟩ := global_frac_part_sub_mem_int x S hprime hsub
  have hprod : ∏ p ∈ S, padicPsi p x =
      Complex.exp (∑ p ∈ S, 2 * Real.pi * Complex.I * (padicFracPart p x : ℂ)) := by
    unfold padicPsi
    exact (Complex.exp_sum S (fun p => 2 * Real.pi * Complex.I * (padicFracPart p x : ℂ))).symm
  rw [hprod]
  unfold archPsi
  rw [← Complex.exp_add]
  have hsum_factor : ∑ p ∈ S, 2 * Real.pi * Complex.I * (padicFracPart p x : ℂ) =
      2 * Real.pi * Complex.I * ((∑ p ∈ S, padicFracPart p x : ℚ) : ℂ) := by
    rw [← Finset.mul_sum]
    congr 1
    push_cast
    rfl
  rw [hsum_factor]
  have harg : -2 * Real.pi * Complex.I * (x : ℂ) +
      2 * Real.pi * Complex.I * ((∑ p ∈ S, padicFracPart p x : ℚ) : ℂ) =
      2 * Real.pi * Complex.I * (n : ℂ) := by
    have hnC : ((∑ p ∈ S, padicFracPart p x : ℚ) : ℂ) - (x : ℂ) = (n : ℂ) := by
      exact_mod_cast hn
    linear_combination 2 * Real.pi * Complex.I * hnC
  rw [harg]
  exact exp_two_pi_I_int n

/-- `Option ℕ` place-indexed form of the Adelic Phase Product Formula.
-/
@[unconditional]
theorem prod_placePsi_eq_one (x : ℚ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : x.den.primeFactors ⊆ S) :
    ∏ v ∈ insert none (S.image some), placePsi v x = 1 := by
  have hnot : (none : Option ℕ) ∉ S.image some := by simp
  rw [Finset.prod_insert hnot, Finset.prod_image (by intro a _ b _ h; exact Option.some.inj h)]
  exact adelic_phase_product_formula x S hprime hsub

/-! ### 4. Side-by-Side Magnitude & Phase Product Formulas and Negative Controls
-/

/--
**Proved:** (Paired Magnitude & Phase Product Formulas) For every `x : ℚˣ` and every finite set
`S` of primes containing `ratPrimeSupport x`, both the magnitude product formula
(`archLogNorm x + ∑ p ∈ S, padicLogNorm p x = 0` and `|x| · ∏ p ∈ S, p^(-v_p(x)) = 1`, reused
from `AllPlacesProductFormulaAndGramDegeneracy`) and the phase product formula
(`archPsi x * ∏ p ∈ S, padicPsi p x = 1`) hold simultaneously.

**Intuition:** Side-by-side statement of the two global compatibility laws: no residual change of
total magnitude or phase across all places.
-/
@[unconditional]
theorem magnitude_and_phase_product_formula (x : ℚˣ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport x ⊆ S) :
    (archLogNorm x + ∑ p ∈ S, padicLogNorm p x = 0) ∧
    (|((x : ℚ) : ℝ)| * ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (x : ℚ) : ℝ)) = 1) ∧
    (archPsi (x : ℚ) * ∏ p ∈ S, padicPsi p (x : ℚ) = 1) := by
  have hnum_ne : (x : ℚ).num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr x.ne_zero)
  have hden_sub : (x : ℚ).den.primeFactors ⊆ S := by
    have hmul : (x : ℚ).num.natAbs.primeFactors ∪ (x : ℚ).den.primeFactors ⊆ S := by
      rwa [← Nat.primeFactors_mul hnum_ne (x : ℚ).den_nz]
    exact Finset.Subset.trans Finset.subset_union_right hmul
  exact ⟨scalar_product_formula x S hprime hsub,
    abs_product_formula x S hprime hsub,
    adelic_phase_product_formula (x : ℚ) S hprime hden_sub⟩

/-- Helper: `archPsi (1 / 2) = -1`.
-/
@[unconditional]
theorem archPsi_half : archPsi (1 / 2 : ℚ) = -1 := by
  unfold archPsi
  have hrew : -2 * Real.pi * Complex.I * ((1 / 2 : ℚ) : ℂ) = -(Real.pi * Complex.I) := by
    push_cast; ring
  rw [hrew, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/--
**Proved:** (Negative Control — Omitted Prime) For `x = 1/2` and `S = ∅`,
`archPsi (1/2) = -1`, so omitting the prime `2 ∣ x.den` breaks the phase product formula:
`archPsi (1/2) * ∏ p ∈ ∅, padicPsi p (1/2) ≠ 1`.

**Intuition:** Every prime dividing `x.den` must participate in the phase product; dropping `p = 2`
leaves a sign defect of `-1`.
-/
@[unconditional]
theorem neg_control_omitted_prime_half :
    archPsi (1 / 2 : ℚ) = -1 ∧
    archPsi (1 / 2 : ℚ) * ∏ p ∈ (∅ : Finset ℕ), padicPsi p (1 / 2 : ℚ) ≠ 1 := by
  refine ⟨archPsi_half, ?_⟩
  rw [Finset.prod_empty, mul_one, archPsi_half]
  norm_num

/-- Helper: `padicFracPart 3 (1 / 3) = 1 / 3`.
-/
@[unconditional]
theorem padicFracPart_three_third : padicFracPart 3 (1 / 3 : ℚ) = 1 / 3 := by
  refine (padicFracPart_unique (by decide : Nat.Prime 3) (by norm_num) (by norm_num) ?_ ?_).symm
  · exact ⟨1, 1, by norm_num⟩
  · rw [sub_self]
    exact isLocalInt_zero (by decide : Nat.Prime 3)

/--
**Proved:** (Negative Control — Wrong Sign on `archPsi`) For `x = 1/3`, replacing `archPsi`
with `exp(+2πi · x)` breaks phase compatibility at `S = {3}`:
`exp(2πi · (1/3)) * padicPsi 3 (1/3) ≠ 1` (its real part is `-1/2 ≠ 1`), whereas the true
`archPsi (1/3) * padicPsi 3 (1/3) = 1`.

**Intuition:** The relative minus sign between the archimedean character `exp(-2πi x)` and the
finite-place characters `exp(+2πi {x}_p)` is strictly necessary; flipping it doubles the phase
instead of cancelling it.
-/
@[unconditional]
theorem neg_control_wrong_sign_third :
    Complex.exp (2 * Real.pi * Complex.I * ((1 / 3 : ℚ) : ℂ)) * padicPsi 3 (1 / 3 : ℚ) ≠ 1 ∧
    archPsi (1 / 3 : ℚ) * padicPsi 3 (1 / 3 : ℚ) = 1 := by
  constructor
  · unfold padicPsi
    rw [padicFracPart_three_third, ← Complex.exp_add]
    intro heq
    have hre := congrArg Complex.re heq
    have harg : 2 * Real.pi * Complex.I * ((1 / 3 : ℚ) : ℂ) +
        2 * Real.pi * Complex.I * ((1 / 3 : ℚ) : ℂ) =
        ((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hcos : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
      have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_three]
      ring
    linarith
  · have hsub : (1 / 3 : ℚ).den.primeFactors ⊆ ({3} : Finset ℕ) := by
      intro p hp
      have hden_dvd : (1 / 3 : ℚ).den ∣ 3 :=
        den_dvd_of_eq_int_div_nat (a := 1) (b := 3) (by norm_num) (by norm_num)
      have hpr := (Nat.mem_primeFactors.mp hp).1
      have hdvd := dvd_trans (Nat.mem_primeFactors.mp hp).2.1 hden_dvd
      have : p = 3 := (Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 3)).mp hdvd
      simp [this]
    simpa using adelic_phase_product_formula (1 / 3 : ℚ) {3}
      (by simp [show Nat.Prime 3 by decide]) hsub

/-! ### 5. Isometric `p`-Fold Coherent Refinement and Half-Density Lemma
-/

/--
**Proved:** (Isometric `p`-Fold Coherent Refinement Half-Density Lemma) For every natural
number `p ≥ 2` and every `a : ℂ`, `(p : ℝ) * ‖(p : ℂ) ^ (-a)‖ ^ 2 = 1 ↔ a.re = 1 / 2`.

**Intuition:** Distributing a single occurrence coherently across `p` equivalent lifts with
amplitude `p^(-a)` preserves squared norm if and only if `Re a = 1/2`.
-/
@[unconditional]
theorem half_density_iff_re_eq_half {p : ℕ} (hp : 2 ≤ p) (a : ℂ) :
    (p : ℝ) * ‖(p : ℂ) ^ (-a)‖ ^ 2 = 1 ↔ a.re = 1 / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hnorm : ‖(p : ℂ) ^ (-a)‖ = (p : ℝ) ^ (-a.re) := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-a)
    simpa [Complex.neg_re] using h
  rw [hnorm]
  have hpow : (p : ℝ) * ((p : ℝ) ^ (-a.re)) ^ 2 = (p : ℝ) ^ (1 - 2 * a.re) := by
    calc (p : ℝ) * ((p : ℝ) ^ (-a.re)) ^ 2
        = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ ((-a.re) * (2 : ℝ)) := by
            rw [Real.rpow_one, ← Real.rpow_natCast ((p : ℝ) ^ (-a.re)) 2,
              ← Real.rpow_mul hp_pos.le]
            norm_num
      _ = (p : ℝ) ^ ((1 : ℝ) + (-a.re) * 2) := (Real.rpow_add hp_pos _ _).symm
      _ = (p : ℝ) ^ (1 - 2 * a.re) := by ring_nf
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt_one
  rw [hpow, Real.rpow_def_of_pos hp_pos, Real.exp_eq_one_iff, mul_eq_zero]
  constructor
  · rintro (hlog0 | h0)
    · linarith
    · linarith
  · intro ha
    right
    linarith

/--
**Proved:** (Iterated `m`-Fold Refinement Half-Density) For every `p ≥ 2`, `m ≥ 1`, and
`a : ℂ`, `p^m * ‖p^(-m·a)‖² = 1 ↔ a.re = 1 / 2`.

**Intuition:** Iterating the `p`-fold coherent lift `m` times multiplies the amplitude to
`p^(-m/2) · p^(-i m t)` precisely on the critical line `Re a = 1/2`.
-/
@[unconditional]
theorem iterated_refinement_half_density_iff {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (a : ℂ) :
    (p : ℝ) ^ m * ‖(p : ℂ) ^ (-(m : ℂ) * a)‖ ^ 2 = 1 ↔ a.re = 1 / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hnorm : ‖(p : ℂ) ^ (-(m : ℂ) * a)‖ = (p : ℝ) ^ (-(m : ℝ) * a.re) := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-(m : ℂ) * a)
    simpa [Complex.mul_re, Complex.neg_re, Complex.natCast_re, Complex.natCast_im] using h
  rw [hnorm]
  have hpow : (p : ℝ) ^ m * ((p : ℝ) ^ (-(m : ℝ) * a.re)) ^ 2 =
      (p : ℝ) ^ ((m : ℝ) * (1 - 2 * a.re)) := by
    calc (p : ℝ) ^ m * ((p : ℝ) ^ (-(m : ℝ) * a.re)) ^ 2
        = (p : ℝ) ^ (m : ℝ) * (p : ℝ) ^ ((-(m : ℝ) * a.re) * (2 : ℝ)) := by
            rw [Real.rpow_natCast, ← Real.rpow_natCast ((p : ℝ) ^ (-(m : ℝ) * a.re)) 2,
              ← Real.rpow_mul hp_pos.le]
            norm_num
      _ = (p : ℝ) ^ ((m : ℝ) + (-(m : ℝ) * a.re) * 2) := (Real.rpow_add hp_pos _ _).symm
      _ = (p : ℝ) ^ ((m : ℝ) * (1 - 2 * a.re)) := by ring_nf
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt_one
  rw [hpow, Real.rpow_def_of_pos hp_pos, Real.exp_eq_one_iff, mul_eq_zero]
  constructor
  · rintro (hlog0 | h0)
    · linarith
    · have : 1 - 2 * a.re = 0 := (mul_eq_zero.mp h0).resolve_left hm_pos.ne'
      linarith
  · intro ha
    right
    rw [ha]; ring

/--
**Proved:** (Amplitude–Phase Split on the Critical Line) For any real `p > 0` and `t : ℝ`,
`(p : ℂ)^(-(1/2 + i·t)) = p^(-1/2) · exp(-i·t·log p)`.

**Intuition:** Separates the critical-line factor `p^(-s)` into the forced half-density amplitude
`p^(-1/2)` and the free unitary phase `exp(-i t log p)`.
-/
@[unconditional]
theorem half_density_amplitude_phase_split {p : ℝ} (hp : 0 < p) (t : ℝ) :
    (p : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ))) =
      ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * Real.log p) := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Complex.cpow_def_of_ne_zero hpC, Real.rpow_def_of_pos hp, Complex.ofReal_exp, ← Complex.exp_add]
  have hlog : Complex.log (p : ℂ) = (Real.log p : ℂ) := (Complex.ofReal_log hp.le).symm
  rw [hlog]
  congr 1
  push_cast
  ring

/--
**Proved:** (Multiplicative Unitary Phase Law) For all positive reals `p, q > 0` and `t : ℝ`,
`exp(-i·t·log(p·q)) = exp(-i·t·log p) · exp(-i·t·log q)`.

**Intuition:** Residual critical-line phases form a multiplicative character of `ℝ₊ˣ` converting
composition of refinements into addition of phase angles `t log p`.
-/
@[unconditional]
theorem unitary_phase_mul {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ) * Real.log (p * q)) =
      Complex.exp (-Complex.I * (t : ℂ) * Real.log p) *
      Complex.exp (-Complex.I * (t : ℂ) * Real.log q) := by
  rw [Real.log_mul hp.ne' hq.ne', ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The residual phase `exp(-i·t·log p)` has unit modulus for all `p, t : ℝ`.
-/
@[unconditional]
theorem norm_unitary_phase_eq_one (p t : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * Real.log p)‖ = 1 := by
  have hrew : -Complex.I * (t : ℂ) * (Real.log p : ℂ) =
      ((-t * Real.log p : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Negative control: leaving `Re a = 1 / 2` breaks the `p`-fold refinement isometry.
-/
@[unconditional]
theorem neg_control_off_critical_line {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) * ‖(p : ℂ) ^ (-(0 : ℂ))‖ ^ 2 ≠ 1 ∧
    (p : ℝ) * ‖(p : ℂ) ^ (-(1 : ℂ))‖ ^ 2 ≠ 1 := by
  constructor
  · rw [ne_eq, half_density_iff_re_eq_half hp]; norm_num
  · rw [ne_eq, half_density_iff_re_eq_half hp]; norm_num

/-! ### 6. Master Headline Theorem
-/

/--
**Proved:** (Adelic Phase Compatibility Headline) Bundles unconditionally:
1. The additive adelic phase product formula `archPsi x * ∏ p ∈ S, padicPsi p x = 1` for every
   `x : ℚ` and finite prime set `S` covering `x.den.primeFactors`;
2. Both logarithmic and multiplicative forms of the magnitude product formula on `ℚˣ` (reused
   from `AllPlacesProductFormulaAndGramDegeneracy`);
3. Negative controls for an omitted prime (`x = 1/2, S = ∅`) and a wrong sign on `archPsi`
   (`x = 1/3`);
4. The isometric `p`-fold coherent refinement half-density law
   `(p : ℝ) * ‖(p : ℂ) ^ (-a)‖ ^ 2 = 1 ↔ a.re = 1 / 2` for every `p ≥ 2` and `a : ℂ`.

**Intuition:** Top-level unconditional entry point pairing the global additive phase and
magnitude product formulas with their sensitivity controls and the isometric refinement
characterisation of the critical line.
-/
@[unconditional]
theorem adelic_phase_compatibility_headline :
    (∀ (x : ℚ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → x.den.primeFactors ⊆ S →
      archPsi x * ∏ p ∈ S, padicPsi p x = 1) ∧
    (∀ (x : ℚˣ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport x ⊆ S →
      (archLogNorm x + ∑ p ∈ S, padicLogNorm p x = 0) ∧
      (|((x : ℚ) : ℝ)| * ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (x : ℚ) : ℝ)) = 1)) ∧
    (archPsi (1 / 2 : ℚ) = -1 ∧
      archPsi (1 / 2 : ℚ) * ∏ p ∈ (∅ : Finset ℕ), padicPsi p (1 / 2 : ℚ) ≠ 1) ∧
    (Complex.exp (2 * Real.pi * Complex.I * ((1 / 3 : ℚ) : ℂ)) * padicPsi 3 (1 / 3 : ℚ) ≠ 1 ∧
      archPsi (1 / 3 : ℚ) * padicPsi 3 (1 / 3 : ℚ) = 1) ∧
    (∀ (p : ℕ), 2 ≤ p → ∀ (a : ℂ), (p : ℝ) * ‖(p : ℂ) ^ (-a)‖ ^ 2 = 1 ↔ a.re = 1 / 2) :=
  ⟨adelic_phase_product_formula,
    fun x S hprime hsub => ⟨scalar_product_formula x S hprime hsub, abs_product_formula x S hprime hsub⟩,
    neg_control_omitted_prime_half,
    neg_control_wrong_sign_third,
    fun _ hp a => half_density_iff_re_eq_half hp a⟩

end UniversalRelativityCert.Arithmetic.AdelicPhaseCompatibility
