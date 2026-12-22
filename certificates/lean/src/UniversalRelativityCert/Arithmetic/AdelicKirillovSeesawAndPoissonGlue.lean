import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Arithmetic.AdelicPhaseCompatibility
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Adelic Kirillov–Seesaw Adjointness, Discrete Poisson Summation, and Hecke Euler Factors

**Proved:** Establishes the unconditional (`@[unconditional]`, `𝒱 = ∅`) algebraic and
harmonic-analytic core uniting finite-place valuations, compatible additive characters,
discrete Weil–Seesaw adjointness, finite-group Poisson summation, and unramified Hecke Euler
factors:
1. **Restricted-product `1_{ℤ_p}` vacuum & finite-place infinity split (`v_p < 0`):** Proves the
   disjoint dichotomy `isLocalInt p x ∨ ∃ k ≥ 1, padicValRat p x = -k` for nonzero `x : ℚ`,
   `GL_r(ℤ)` (`IsUnit A.det`) and explicit `GL₂(ℤ)`/`SL₂(ℤ)` invariance of the unramified
   Bruhat–Schwartz indicator `indZpVec p r` / `indZp2 p`, and the non-integral `diag(p, p⁻¹)`
   negative control landing at `v_p(1/p) = -1`.
2. **Adelic phase product & multi-prime CRT `(k, r)` Weil–Seesaw adjointness:** Re-exports
   `AdelicPhaseCompatibility.adelic_phase_product_formula` with the omitted-prime control
   `neg_control_omitted_prime_half`. Defines `chi M` on `ZMod M`, proves `chi p (a : ZMod p) =
   padicPsi p (a / p)`, CRT Bézout tensor factorisation of `chi (p₁ * p₂)`, exact `(k, r)`
   Weil–Seesaw adjointness on `Matrix (Fin k) (Fin r) (ZMod M)` with unique quantifier-uniform
   scalar `c = 1` across all twists and test functions, Parseval isometry for unit-modulus twists,
   CRT factorisation of the transform, and a column-rescaling negative control.
3. **Discrete Poisson summation & unramified Hecke Euler factors:** Proves exact Poisson summation
   `∑_{h ∈ H} f h = (|H| / M) * ∑_{ξ ∈ H^⊥} f̂ ξ` for `H = d · ZMod M` (`d ∣ M`) with a
   dropped-place control at `M = 6, d = 2`. Over any commutative ring `R`, proves
   `(1 - a_p X + p X²) * (∑ a_{p^k} X^k) = 1` uniquely characterises the Hecke recurrence and
   matches the Satake sum `∑ α^j β^{k-j}`, plus Ramanujan-bound non-vanishing
   `1 - a_p p^{-s} + p^{1-2s} ≠ 0` for `|a_p| ≤ 2√p` and `Re(s) > 1/2` (hence `Re(s) > 3/2`),
   paired with a violation witness at `p = 2, a_p = 3, s = 1`.

**Intuition:** Isolates the smoothness-free finite-place arithmetic glue uniting `1_{ℤ_p}`
vacua, compatible additive phases, CRT-factorised Weil–Seesaw adjointness, Poisson summation,
and Hecke Euler factors.

* **Scope:** Rational valuations `ℚ`, finite matrices over `ℤ` and `ZMod M`, finite-group
  subgroups `d · ZMod M`, and local unramified Hecke Euler factors.
-/

namespace UniversalRelativityCert.Arithmetic.AdelicKirillovSeesawAndPoissonGlue

open BigOperators Finset
open UniversalRelativityCert.Arithmetic.AdelicPhaseCompatibility

/-! ### 1. Restricted-Product `1_{ℤ_p}` Vacuum & Finite-Place Infinity Split (`v_p < 0`)
-/

/--
**Proved:** For every prime `p` and nonzero `x : ℚ`, `isLocalInt p x ↔ 0 ≤ padicValRat p x`.

**Intuition:** Identifies the `p`-local subring `ℤ_(p) ⊂ ℚ` with non-negative `p`-adic valuation
`v_p(x) ≥ 0`.
-/
@[unconditional]
theorem isLocalInt_iff_padicValRat_nonneg {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) :
    isLocalInt p x ↔ 0 ≤ padicValRat p x := by
  have hp : p.Prime := Fact.out
  have hval : padicValRat p x = (padicValInt p x.num : ℤ) - (multiplicity p x.den : ℤ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [padicValRat.div (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hx))
      (Nat.cast_ne_zero.mpr x.den_nz), padicValRat.of_int, padicValRat.of_nat]
  rw [hval]; unfold isLocalInt
  constructor
  · intro hndvd
    rw [multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero, sub_zero]
    exact Int.natCast_nonneg _
  · intro hnn hdvd
    have hden_pos : 0 < multiplicity p x.den := by
      have hfac : x.den.factorization p = multiplicity p x.den := Nat.factorization_def x.den hp
      have hge1 : 1 ≤ x.den.factorization p :=
        (hp.pow_dvd_iff_le_factorization x.den_nz).mp (by simpa using hdvd)
      omega
    have hnum_ndvd : ¬ p ∣ x.num.natAbs := fun hpn => by
      have hg : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hpn hdvd
      rw [x.reduced] at hg; exact hp.not_dvd_one hg
    have hnum0 : padicValInt p x.num = 0 := multiplicity_eq_zero_of_not_dvd hnum_ndvd
    rw [hnum0, Nat.cast_zero, zero_sub] at hnn; omega

/--
**Proved:** (Finite-Place Infinity Split) Every nonzero `x : ℚ` satisfies the mutually exclusive
dichotomy `isLocalInt p x ∨ ∃ k ≥ 1, padicValRat p x = -(k : ℤ)`.

**Intuition:** Every nonzero rational lies either in `ℤ_p` (`v_p ≥ 0`) or escapes toward the
finite-place infinity `∞_p` (`v_p < 0`).
-/
@[unconditional]
theorem localInt_or_finite_place_infinity {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) :
    (isLocalInt p x ∨ ∃ k : ℕ, 1 ≤ k ∧ padicValRat p x = -(k : ℤ)) ∧
    ¬ (isLocalInt p x ∧ ∃ k : ℕ, 1 ≤ k ∧ padicValRat p x = -(k : ℤ)) := by
  have hiff := isLocalInt_iff_padicValRat_nonneg (p := p) hx
  refine ⟨?_, fun ⟨hl, k, hk, hv⟩ => by have := hiff.mp hl; omega⟩
  by_cases h : isLocalInt p x
  · exact Or.inl h
  · have hlt : padicValRat p x < 0 := lt_of_not_ge (fun hg => h (hiff.mpr hg))
    exact Or.inr ⟨(-padicValRat p x).toNat, by omega, by omega⟩

/-- Decidable `p`-local integrality predicate.
-/
instance instDecidableIsLocalInt (p : ℕ) (x : ℚ) : Decidable (isLocalInt p x) := by
  unfold isLocalInt; infer_instance

/-- Unramified Bruhat–Schwartz indicator `1_{ℤ_p}(x)` on `ℚ`.
-/
def indZp (p : ℕ) (x : ℚ) : ℂ := if isLocalInt p x then 1 else 0

@[unconditional] theorem indZp_eq_one_iff (p : ℕ) (x : ℚ) : indZp p x = 1 ↔ isLocalInt p x := by
  unfold indZp; split_ifs with h <;> simp [h]

@[unconditional] theorem indZp_eq_zero_iff (p : ℕ) (x : ℚ) : indZp p x = 0 ↔ ¬ isLocalInt p x := by
  unfold indZp; split_ifs with h <;> simp [h]

private theorem isLocalInt_zero_p {p : ℕ} [Fact p.Prime] : isLocalInt p 0 := by
  unfold isLocalInt; simpa using (Fact.out : p.Prime).not_dvd_one

private theorem isLocalInt_intCast_p {p : ℕ} [Fact p.Prime] (n : ℤ) : isLocalInt p (n : ℚ) := by
  unfold isLocalInt; simpa [Rat.den_intCast] using (Fact.out : p.Prime).not_dvd_one

private theorem isLocalInt_add_p {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : isLocalInt p x) (hy : isLocalInt p y) : isLocalInt p (x + y) := by
  by_cases hxy : x + y = 0
  · rw [hxy]; exact isLocalInt_zero_p
  · by_cases hx0 : x = 0
    · simpa [hx0] using hy
    · by_cases hy0 : y = 0
      · simpa [hy0] using hx
      · rw [isLocalInt_iff_padicValRat_nonneg hxy]
        exact le_trans (le_min ((isLocalInt_iff_padicValRat_nonneg hx0).mp hx)
          ((isLocalInt_iff_padicValRat_nonneg hy0).mp hy))
          (padicValRat.min_le_padicValRat_add hxy)

private theorem isLocalInt_mul_p {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : isLocalInt p x) (hy : isLocalInt p y) : isLocalInt p (x * y) := by
  by_cases hx0 : x = 0
  · simp [hx0, isLocalInt_zero_p]
  · by_cases hy0 : y = 0
    · simp [hy0, isLocalInt_zero_p]
    · rw [isLocalInt_iff_padicValRat_nonneg (mul_ne_zero hx0 hy0), padicValRat.mul hx0 hy0]
      exact add_nonneg ((isLocalInt_iff_padicValRat_nonneg hx0).mp hx)
        ((isLocalInt_iff_padicValRat_nonneg hy0).mp hy)

private theorem isLocalInt_sum_p {p : ℕ} {ι : Type*} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, isLocalInt p (f i)) : isLocalInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocalInt_zero_p
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact isLocalInt_add_p (hf a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Product unramified Bruhat–Schwartz indicator `1_{ℤ_p^r}` on `Fin r → ℚ`.
-/
def indZpVec (p r : ℕ) (v : Fin r → ℚ) : ℂ := ∏ i : Fin r, indZp p (v i)

@[unconditional] theorem indZpVec_eq_one_iff (p r : ℕ) (v : Fin r → ℚ) :
    indZpVec p r v = 1 ↔ ∀ i : Fin r, isLocalInt p (v i) := by
  unfold indZpVec
  refine ⟨fun h i => by by_contra hi; rw [Finset.prod_eq_zero (Finset.mem_univ i)
    ((indZp_eq_zero_iff p (v i)).mpr hi)] at h; exact zero_ne_one h,
    fun h => Finset.prod_eq_one fun i _ => (indZp_eq_one_iff p (v i)).mpr (h i)⟩

@[unconditional] theorem indZpVec_eq_zero_iff (p r : ℕ) (v : Fin r → ℚ) :
    indZpVec p r v = 0 ↔ ∃ i : Fin r, ¬ isLocalInt p (v i) := by
  unfold indZpVec
  refine ⟨fun h => let ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h; ⟨i, (indZp_eq_zero_iff p _).mp hi⟩,
    fun ⟨i, hi⟩ => Finset.prod_eq_zero (Finset.mem_univ i) ((indZp_eq_zero_iff p _).mpr hi)⟩

/-- Integer matrix action on `Fin r → ℚ`.
-/
def matIntAct {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (v : Fin r → ℚ) : Fin r → ℚ :=
  fun i => ∑ j : Fin r, (A i j : ℚ) * v j

private theorem matIntAct_preserves_localInt {p r : ℕ} [Fact p.Prime]
    (A : Matrix (Fin r) (Fin r) ℤ) {v : Fin r → ℚ}
    (hv : ∀ j, isLocalInt p (v j)) : ∀ i, isLocalInt p (matIntAct A v i) := fun i =>
  isLocalInt_sum_p Finset.univ (fun j => (A i j : ℚ) * v j) fun j _ =>
    isLocalInt_mul_p (isLocalInt_intCast_p (A i j)) (hv j)

private theorem matIntAct_mul {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℤ) (v : Fin r → ℚ) :
    matIntAct A (matIntAct B v) = matIntAct (A * B) v := by
  ext i; unfold matIntAct
  simp_rw [Finset.mul_sum, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/--
**Proved:** (`GL_r(ℤ)` Invariance) Every `A : Matrix (Fin r) (Fin r) ℤ` with `IsUnit A.det`
(`det A = ±1`) preserves `indZpVec p r` identically at every prime `p`.

**Intuition:** Unimodular integral changes of basis preserve the unramified vacuum `1_{ℤ_p^r}`.
-/
@[unconditional]
theorem indZpVec_gl_int_invariant {p r : ℕ} [Fact p.Prime]
    (A : Matrix (Fin r) (Fin r) ℤ) (hdet : IsUnit A.det) (v : Fin r → ℚ) :
    indZpVec p r (matIntAct A v) = indZpVec p r v := by
  rcases hdet with ⟨u, hu⟩
  let B : Matrix (Fin r) (Fin r) ℤ := (↑u⁻¹ : ℤ) • A.adjugate
  have hBA : B * A = 1 := by
    change ((↑u⁻¹ : ℤ) • A.adjugate) * A = 1
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, ← hu, Units.inv_mul, one_smul]
  have hiff : (∀ i, isLocalInt p (matIntAct A v i)) ↔ (∀ i, isLocalInt p (v i)) :=
    ⟨fun h => by
      have hB := matIntAct_preserves_localInt B h
      rw [matIntAct_mul, hBA] at hB
      simpa [matIntAct, Matrix.one_apply] using hB,
     matIntAct_preserves_localInt A⟩
  by_cases hv : ∀ i, isLocalInt p (v i)
  · rw [(indZpVec_eq_one_iff p r _).mpr (hiff.mpr hv), (indZpVec_eq_one_iff p r _).mpr hv]
  · have hnv : ∃ i, ¬ isLocalInt p (v i) := by
      by_contra h; exact hv fun i => by by_contra hi; exact h ⟨i, hi⟩
    have hna : ∃ i, ¬ isLocalInt p (matIntAct A v i) := by
      by_contra h; exact hv (hiff.mp fun i => by by_contra hi; exact h ⟨i, hi⟩)
    rw [(indZpVec_eq_zero_iff p r _).mpr hna, (indZpVec_eq_zero_iff p r _).mpr hnv]

/-- Unramified indicator `1_{ℤ_p × ℤ_p}` on `ℚ × ℚ`.
-/
def indZp2 (p : ℕ) (v : ℚ × ℚ) : ℂ := indZp p v.1 * indZp p v.2

/-- Explicit `2 × 2` integer matrix action on `ℚ × ℚ`.
-/
def gl2IntAct (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℚ × ℚ) : ℚ × ℚ :=
  ((A 0 0 : ℚ) * v.1 + (A 0 1 : ℚ) * v.2, (A 1 0 : ℚ) * v.1 + (A 1 1 : ℚ) * v.2)

/--
**Proved:** Explicit `GL₂(ℤ)` (`det A = ±1`) invariance of `indZp2 p` on `ℚ × ℚ`.

**Intuition:** Rank-2 specialisation covering `SL₂(ℤ)` and the full modular group `GL₂(ℤ)`.
-/
@[unconditional]
theorem indZp2_gl2_int_invariant {p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1 ∨ A.det = -1) (v : ℚ × ℚ) :
    indZp2 p (gl2IntAct A v) = indZp2 p v := by
  have hu : IsUnit A.det := by
    rcases hdet with h1 | hm1
    · rw [h1]; exact isUnit_one
    · rw [hm1]; exact isUnit_one.neg
  let w : Fin 2 → ℚ := fun i => if i = 0 then v.1 else v.2
  have hL : indZp2 p (gl2IntAct A v) = indZpVec p 2 (matIntAct A w) := by
    simp [indZp2, indZpVec, Fin.prod_univ_two, matIntAct, Fin.sum_univ_two, gl2IntAct, w]
  have hR : indZp2 p v = indZpVec p 2 w := by simp [indZp2, indZpVec, Fin.prod_univ_two, w]
  rw [hL, hR]; exact indZpVec_gl_int_invariant A hu w

/-- Explicit `SL₂(ℤ)` corollary of `indZp2_gl2_int_invariant`.
-/
@[unconditional]
theorem indZp2_sl2_int_invariant {p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1) (v : ℚ × ℚ) :
    indZp2 p (gl2IntAct A v) = indZp2 p v :=
  indZp2_gl2_int_invariant A (Or.inl hdet) v

/--
**Proved:** (Negative Control — `diag(p, p⁻¹)`) Non-integral `diag(p, p⁻¹)` keeps `indZp2 p = 1`
on `(1, 0) ↦ (p, 0)`, yet maps `(0, 1) ↦ (0, 1/p)` dropping `indZp2 p` to `0` with
`padicValRat p (1/p) = -1`.

**Intuition:** Dropping integrality breaks `1_{ℤ_p²}` invariance by sending a unit vector to `∞_p`.
-/
@[unconditional]
theorem neg_control_nonintegral_diag_breaks_invariance (p : ℕ) [Fact p.Prime] :
    let d : ℚ × ℚ → ℚ × ℚ := fun v => ((p : ℚ) * v.1, v.2 / (p : ℚ))
    indZp2 p (1, 0) = 1 ∧ indZp2 p (d (1, 0)) = 1 ∧
    indZp2 p (0, 1) = 1 ∧ indZp2 p (d (0, 1)) = 0 ∧
    padicValRat p ((d (0, 1)).2) = -1 := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : isLocalInt p 1 := by simpa using isLocalInt_intCast_p (p := p) 1
  have hp_loc : isLocalInt p (p : ℚ) := by simpa using isLocalInt_intCast_p (p := p) (p : ℤ)
  have hval : padicValRat p (1 / (p : ℚ)) = -1 := by
    rw [one_div, padicValRat.inv, padicValRat.self hp.one_lt]
  have hnot_loc : ¬ isLocalInt p (p : ℚ)⁻¹ := fun hloc => by
    have hg := (isLocalInt_iff_padicValRat_nonneg (inv_ne_zero hp_ne)).mp hloc
    rw [← one_div, hval] at hg; omega
  exact ⟨by simp [indZp2, (indZp_eq_one_iff p 1).mpr h1, (indZp_eq_one_iff p 0).mpr isLocalInt_zero_p],
    by simp [indZp2, (indZp_eq_one_iff p _).mpr hp_loc, (indZp_eq_one_iff p 0).mpr isLocalInt_zero_p],
    by simp [indZp2, (indZp_eq_one_iff p 0).mpr isLocalInt_zero_p, (indZp_eq_one_iff p 1).mpr h1],
    by simp [indZp2, (indZp_eq_zero_iff p _).mpr hnot_loc], hval⟩

/-! ### 2. Adelic Phase Product & Multi-Prime CRT `(k, r)` Weil–Seesaw Adjointness
-/

/--
**Proved:** Re-exports `AdelicPhaseCompatibility.adelic_phase_product_formula` and the
omitted-prime negative control `AdelicPhaseCompatibility.neg_control_omitted_prime_half`.

**Intuition:** Connects this module directly to `ψ_∞ · ∏_p ψ_p = 1`.
-/
@[unconditional]
theorem adelic_phase_compatibility_reexport :
    (∀ (x : ℚ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → x.den.primeFactors ⊆ S →
      archPsi x * ∏ p ∈ S, padicPsi p x = 1) ∧
    (archPsi (1 / 2 : ℚ) = -1 ∧
      archPsi (1 / 2 : ℚ) * ∏ p ∈ (∅ : Finset ℕ), padicPsi p (1 / 2 : ℚ) ≠ 1) :=
  ⟨adelic_phase_product_formula, neg_control_omitted_prime_half⟩

/-- Discrete additive character `χ_M(a) = exp(2πi · a.val / M)` on `ZMod M`.
-/
noncomputable def chi (M : ℕ) (a : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (M : ℂ))

private theorem exp_two_pi_I_int' (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
  rw [show 2 * Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

@[unconditional] theorem chi_zero (M : ℕ) : chi M 0 = 1 := by simp [chi]

@[unconditional] theorem chi_intCast {M : ℕ} [NeZero M] (n : ℤ) :
    chi M (n : ZMod M) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (M : ℂ)) := by
  have hM : 0 < M := NeZero.pos M
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hval : (((n : ZMod M).val : ℕ) : ℤ) = n % (M : ℤ) := ZMod.val_intCast n
  have hdiv : n = (M : ℤ) * (n / (M : ℤ)) + n % (M : ℤ) := (Int.mul_ediv_add_emod n M).symm
  have hdiff : ((n : ZMod M).val : ℂ) - (n : ℂ) = (M : ℂ) * ((-(n / (M : ℤ)) : ℤ) : ℂ) := by
    have hZ : (((n : ZMod M).val : ℕ) : ℤ) - n = (M : ℤ) * (-(n / (M : ℤ))) := by
      rw [hval]; linarith
    exact_mod_cast hZ
  unfold chi
  have harg : 2 * Real.pi * Complex.I * ((n : ZMod M).val : ℂ) / (M : ℂ) =
      2 * Real.pi * Complex.I * (n : ℂ) / (M : ℂ) +
      2 * Real.pi * Complex.I * ((-(n / (M : ℤ)) : ℤ) : ℂ) := by
    have hstep : ((n : ZMod M).val : ℂ) = (n : ℂ) + (M : ℂ) * ((-(n / (M : ℤ)) : ℤ) : ℂ) := by
      linear_combination hdiff
    rw [hstep]; field_simp [hMC]
  rw [harg, Complex.exp_add, exp_two_pi_I_int', mul_one]

@[unconditional] theorem chi_add {M : ℕ} [NeZero M] (a b : ZMod M) :
    chi M (a + b) = chi M a * chi M b := by
  rw [show a = ((a.val : ℤ) : ZMod M) by simp, show b = ((b.val : ℤ) : ZMod M) by simp,
    ← Int.cast_add, chi_intCast, chi_intCast, chi_intCast, ← Complex.exp_add]
  congr 1; push_cast; ring

@[unconditional] theorem norm_chi_eq_one (M : ℕ) (a : ZMod M) : ‖chi M a‖ = 1 := by
  unfold chi
  rw [show 2 * Real.pi * Complex.I * (a.val : ℂ) / (M : ℂ) =
    ((2 * Real.pi * (a.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

@[unconditional] theorem conj_chi_eq_chi_neg {M : ℕ} [NeZero M] (a : ZMod M) :
    starRingEnd ℂ (chi M a) = chi M (-a) := by
  rw [show a = ((a.val : ℤ) : ZMod M) by simp, ← Int.cast_neg, chi_intCast, chi_intCast,
    ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

@[unconditional] theorem chi_eq_one_iff {M : ℕ} [NeZero M] (a : ZMod M) :
    chi M a = 1 ↔ a = 0 := by
  have hM : 0 < M := NeZero.pos M
  refine ⟨fun h => ?_, fun h => by subst h; exact chi_zero M⟩
  unfold chi at h; rw [Complex.exp_eq_one_iff] at h; obtain ⟨n, hn⟩ := h
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : (a.val : ℂ) / (M : ℂ) = (n : ℂ) := mul_left_cancel₀ hpi (by linear_combination hn)
  have hmulZ : (a.val : ℤ) = n * (M : ℤ) := by exact_mod_cast (div_eq_iff hMC).mp hdiv
  have hlt : a.val < M := ZMod.val_lt a
  have hn0 : n = 0 := by
    have hMZ : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos <;> nlinarith
  have hval0 : a.val = 0 := by rw [hn0, zero_mul] at hmulZ; exact_mod_cast hmulZ
  exact (ZMod.val_eq_zero a).mp hval0

@[unconditional] theorem chi_sum_mul_eq {M : ℕ} [NeZero M] (a : ZMod M) :
    ∑ x : ZMod M, chi M (a * x) = if a = 0 then (M : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha, chi_zero]
  · simp only [ha, ↓reduceIte]
    have hne : chi M a ≠ 1 := fun h => ha ((chi_eq_one_iff a).mp h)
    let S : ℂ := ∑ x : ZMod M, chi M (a * x)
    have hshift : S = chi M a * S := by
      calc S = ∑ x : ZMod M, chi M (a * (x + 1)) :=
              (Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _ (fun _ => rfl)).symm
        _ = ∑ x : ZMod M, chi M a * chi M (a * x) := Finset.sum_congr rfl fun x _ => by
              rw [mul_add, mul_one, add_comm, chi_add]
        _ = chi M a * S := (Finset.mul_sum Finset.univ _ _).symm
    exact (mul_eq_zero.mp (show (1 - chi M a) * S = 0 by linear_combination hshift)).resolve_left
      (sub_ne_zero.mpr hne.symm)

/--
**Proved:** Compatibility bridge `chi p (a : ZMod p) = padicPsi p ((a : ℚ) / (p : ℚ))`.

**Intuition:** Shows `chi p` agrees identically with `AdelicPhaseCompatibility.padicPsi p`.
-/
@[unconditional]
theorem chi_eq_padicPsi (p : ℕ) [Fact p.Prime] (a : ℤ) :
    chi p (a : ZMod p) = padicPsi p ((a : ℚ) / (p : ℚ)) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let r : ℚ := ((a : ZMod p).val : ℚ) / (p : ℚ)
  have hdiff : (a : ℚ) / (p : ℚ) - r = ((a / (p : ℤ) : ℤ) : ℚ) := by
    have hdiv : a = (p : ℤ) * (a / (p : ℤ)) + a % (p : ℤ) := (Int.mul_ediv_add_emod a p).symm
    have hQ : (a : ℚ) - ((a : ZMod p).val : ℚ) = (p : ℚ) * ((a / (p : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast (show a - (((a : ZMod p).val : ℕ) : ℤ) = (p : ℤ) * (a / (p : ℤ)) by
        rw [ZMod.val_intCast a]; linarith)
    unfold r; field_simp [hp_ne]; exact hQ
  have hfp : padicFracPart p ((a : ℚ) / (p : ℚ)) = r :=
    (padicFracPart_unique hp (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      ((div_lt_one (Nat.cast_pos.mpr hp.pos)).mpr (Nat.cast_lt.mpr (ZMod.val_lt _)))
      ⟨1, ((a : ZMod p).val : ℤ), by simp⟩
      (by rw [hdiff]; exact isLocalInt_intCast_p _)).symm
  unfold chi padicPsi; rw [hfp]; congr 1; simp only [r]; push_cast; ring

/--
**Proved:** (CRT Bézout Tensor Factorisation) For coprime `p₁, p₂ ≥ 1` with Bézout coefficients
`u := Int.gcdA p₁ p₂`, `v := Int.gcdB p₁ p₂`, `(p₁ : ℤ) * u + (p₂ : ℤ) * v = 1` and
`chi (p₁ * p₂) e = chi p₁ (v * (e.val : ZMod p₁)) * chi p₂ (u * (e.val : ZMod p₂))`.

**Intuition:** Factors the global additive character on `ZMod (p₁ * p₂)` into local characters
twisted by the canonical Bézout units.
-/
@[unconditional]
theorem chi_crt_factorization_bezout {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂]
    (hcop : p₁.Coprime p₂) (e : ZMod (p₁ * p₂)) :
    let u : ℤ := Int.gcdA (p₁ : ℤ) (p₂ : ℤ)
    let v : ℤ := Int.gcdB (p₁ : ℤ) (p₂ : ℤ)
    ((p₁ : ℤ) * u + (p₂ : ℤ) * v = 1) ∧
    chi (p₁ * p₂) e =
      chi p₁ ((v : ZMod p₁) * (e.val : ZMod p₁)) *
      chi p₂ ((u : ZMod p₂) * (e.val : ZMod p₂)) := by
  have : NeZero (p₁ * p₂) := ⟨Nat.mul_ne_zero (NeZero.ne p₁) (NeZero.ne p₂)⟩
  set u : ℤ := Int.gcdA (p₁ : ℤ) (p₂ : ℤ)
  set v : ℤ := Int.gcdB (p₁ : ℤ) (p₂ : ℤ)
  have hbez : (p₁ : ℤ) * u + (p₂ : ℤ) * v = 1 := by
    have h := Int.gcd_eq_gcd_ab (p₁ : ℤ) (p₂ : ℤ)
    rw [Int.gcd_natCast_natCast, hcop.gcd_eq_one] at h; exact h.symm
  refine ⟨hbez, ?_⟩
  have hp₁C : (p₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p₁)
  have hp₂C : (p₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p₂)
  have hbezC : (p₁ : ℂ) * (u : ℂ) + (p₂ : ℂ) * (v : ℂ) = 1 := by exact_mod_cast hbez
  have hL : chi (p₁ * p₂) e =
      Complex.exp (2 * Real.pi * Complex.I * (e.val : ℂ) / ((p₁ : ℂ) * (p₂ : ℂ))) := by
    unfold chi; push_cast; rfl
  have hR1 : chi p₁ ((v : ZMod p₁) * (e.val : ZMod p₁)) =
      Complex.exp (2 * Real.pi * Complex.I * ((v : ℂ) * (e.val : ℂ)) / (p₁ : ℂ)) := by
    rw [show ((v * (e.val : ℤ) : ℤ) : ZMod p₁) = (v : ZMod p₁) * (e.val : ZMod p₁) by push_cast; rfl
        |> Eq.symm, chi_intCast]; push_cast; rfl
  have hR2 : chi p₂ ((u : ZMod p₂) * (e.val : ZMod p₂)) =
      Complex.exp (2 * Real.pi * Complex.I * ((u : ℂ) * (e.val : ℂ)) / (p₂ : ℂ)) := by
    rw [show ((u * (e.val : ℤ) : ℤ) : ZMod p₂) = (u : ZMod p₂) * (e.val : ZMod p₂) by push_cast; rfl
        |> Eq.symm, chi_intCast]; push_cast; rfl
  rw [hL, hR1, hR2, ← Complex.exp_add]; congr 1
  have hsum_eq : 2 * Real.pi * Complex.I * ((v : ℂ) * (e.val : ℂ)) / (p₁ : ℂ) +
      2 * Real.pi * Complex.I * ((u : ℂ) * (e.val : ℂ)) / (p₂ : ℂ) =
      2 * Real.pi * Complex.I * (e.val : ℂ) *
        ((p₁ : ℂ) * (u : ℂ) + (p₂ : ℂ) * (v : ℂ)) / ((p₁ : ℂ) * (p₂ : ℂ)) := by
    field_simp [hp₁C, hp₂C]; ring
  rw [hsum_eq, hbezC, mul_one]

/-- Trace pairing `∑ i, ∑ j, X i j * Y i j` on `Matrix (Fin k) (Fin r) (ZMod M)`.
-/
def matTrPair {M k r : ℕ} (X Y : Matrix (Fin k) (Fin r) (ZMod M)) : ZMod M :=
  ∑ i : Fin k, ∑ j : Fin r, X i j * Y i j

/-- Left `(k, k)` seesaw transpose identity for `matTrPair`.
-/
@[unconditional] theorem matTrPair_mul_left {M k r : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod M))
    (X Y : Matrix (Fin k) (Fin r) (ZMod M)) :
    matTrPair (A * X) Y = matTrPair X (A.transpose * Y) := by
  unfold matTrPair; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ i, ∑ j, ∑ l, A i l * X l j * Y i j
      = ∑ i, ∑ l, ∑ j, A i l * X l j * Y i j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, A i l * X l j * Y i j := Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ i, X l j * (A i l * Y i j) := Finset.sum_congr rfl fun _ _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

/-- Right `(r, r)` seesaw transpose identity for `matTrPair`.
-/
@[unconditional] theorem matTrPair_mul_right {M k r : ℕ} (B : Matrix (Fin r) (Fin r) (ZMod M))
    (X Y : Matrix (Fin k) (Fin r) (ZMod M)) :
    matTrPair (X * B) Y = matTrPair X (Y * B.transpose) := by
  unfold matTrPair; refine Finset.sum_congr rfl fun _ _ => ?_
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Hermitian inner product on `Matrix (Fin k) (Fin r) (ZMod M) → ℂ`.
-/
def matInner {M k r : ℕ} [NeZero M] (φ ψ : Matrix (Fin k) (Fin r) (ZMod M) → ℂ) : ℂ :=
  ∑ X : Matrix (Fin k) (Fin r) (ZMod M), φ X * starRingEnd ℂ (ψ X)

/-- Discrete twisted `(k, r)` Weil–Fourier transform on `Matrix (Fin k) (Fin r) (ZMod M)`.
-/
noncomputable def weilTransform (M k r : ℕ) [NeZero M]
    (θ f : Matrix (Fin k) (Fin r) (ZMod M) → ℂ) : Matrix (Fin k) (Fin r) (ZMod M) → ℂ :=
  fun Y => ∑ X : Matrix (Fin k) (Fin r) (ZMod M), θ X * f X * chi M (matTrPair X Y)

/-- Formal adjoint of `weilTransform` with respect to `matInner`.
-/
noncomputable def weilAdjoint (M k r : ℕ) [NeZero M]
    (θ g : Matrix (Fin k) (Fin r) (ZMod M) → ℂ) : Matrix (Fin k) (Fin r) (ZMod M) → ℂ :=
  fun X => starRingEnd ℂ (θ X) *
    ∑ Y : Matrix (Fin k) (Fin r) (ZMod M), g Y * chi M (-(matTrPair X Y))

/--
**Proved:** (Multi-Prime CRT `(k, r)` Weil–Seesaw Adjointness) For every `M ≥ 1`, `k, r : ℕ`,
every twist `θ`, and all test functions `f, g` on `Matrix (Fin k) (Fin r) (ZMod M)`,
`matInner (weilTransform M k r θ f) g = 1 * matInner f (weilAdjoint M k r θ g)`, and `c = 1` is
the unique quantifier-uniform scalar satisfying this across all `θ, f, g`.

**Intuition:** Establishes discrete Weil–Seesaw adjointness with quantifier-uniform scalar `c = 1`.
-/
@[unconditional]
theorem weil_seesaw_adjointness {M k r : ℕ} [NeZero M] :
    (∀ (θ f g : Matrix (Fin k) (Fin r) (ZMod M) → ℂ),
      matInner (weilTransform M k r θ f) g =
        (1 : ℂ) * matInner f (weilAdjoint M k r θ g)) ∧
    (∀ c : ℂ,
      (∀ (θ f g : Matrix (Fin k) (Fin r) (ZMod M) → ℂ),
        matInner (weilTransform M k r θ f) g =
          c * matInner f (weilAdjoint M k r θ g)) → c = 1) := by
  have hmain : ∀ (θ f g : Matrix (Fin k) (Fin r) (ZMod M) → ℂ),
      matInner (weilTransform M k r θ f) g = matInner f (weilAdjoint M k r θ g) := fun θ f g => by
    unfold matInner weilTransform weilAdjoint
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, map_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [map_mul, conj_chi_eq_chi_neg, neg_neg]; ring
  refine ⟨fun θ f g => by simpa using hmain θ f g, fun c hc => ?_⟩
  let δ0 : Matrix (Fin k) (Fin r) (ZMod M) → ℂ := fun X => if X = 0 then 1 else 0
  have htest := hc (fun _ => 1) δ0 δ0
  have hpair : matInner (weilTransform M k r (fun _ => 1) δ0) δ0 = 1 := by
    unfold matInner weilTransform
    rw [Finset.sum_eq_single (0 : Matrix (Fin k) (Fin r) (ZMod M))]
    · rw [Finset.sum_eq_single (0 : Matrix (Fin k) (Fin r) (ZMod M))]
      · simp only [δ0, ↓reduceIte, mul_one, map_one, matTrPair, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, chi_zero]
      · intro X _ hX; simp [δ0, hX]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro Y _ hY; simp [δ0, hY]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs : matInner δ0 (weilAdjoint M k r (fun _ => 1) δ0) = 1 := by
    rw [← hmain]; exact hpair
  rw [hpair, hrhs, mul_one] at htest; exact htest.symm

private theorem matTrPair_sum_chi {M k r : ℕ} [NeZero M] (D : Matrix (Fin k) (Fin r) (ZMod M)) :
    ∑ Y : Matrix (Fin k) (Fin r) (ZMod M), chi M (matTrPair D Y) =
      if D = 0 then (M : ℂ) ^ (k * r) else 0 := by
  have hfold : ∀ {ι : Type} (s : Finset ι) (g : ι → ZMod M),
      chi M (∑ a ∈ s, g a) = ∏ a ∈ s, chi M (g a) := fun s g => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [chi_zero]
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]
  let e : (Fin k × Fin r → ZMod M) ≃ Matrix (Fin k) (Fin r) (ZMod M) :=
    ⟨fun f i j => f (i, j), fun Y p => Y p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  have hprod : ∑ Y : Matrix (Fin k) (Fin r) (ZMod M), chi M (matTrPair D Y) =
      ∏ i : Fin k, ∏ j : Fin r, ∑ y : ZMod M, chi M (D i j * y) := by
    have hc : ∀ Y : Matrix (Fin k) (Fin r) (ZMod M),
        chi M (matTrPair D Y) = ∏ i, ∏ j, chi M (D i j * Y i j) := fun Y => by
      unfold matTrPair; rw [hfold]; exact Finset.prod_congr rfl fun _ _ => hfold _ _
    simp_rw [hc]
    rw [← Fintype.sum_equiv e (fun f => ∏ p : Fin k × Fin r, chi M (D p.1 p.2 * f p))
      (fun Y => ∏ i, ∏ j, chi M (D i j * Y i j)) (fun f => by
        rw [Fintype.prod_prod_type]; rfl)]
    rw [← Fintype.prod_sum (fun (p : Fin k × Fin r) (y : ZMod M) => chi M (D p.1 p.2 * y)),
      Fintype.prod_prod_type]
  rw [hprod]; simp_rw [chi_sum_mul_eq]
  by_cases hD : D = 0
  · subst hD; simp [← pow_mul, mul_comm]
  · simp only [hD, ↓reduceIte]
    have hex : ∃ i j, D i j ≠ 0 := by
      by_contra h; exact hD (by ext i j; by_contra hij; exact h ⟨i, j, hij⟩)
    obtain ⟨i0, j0, hne⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0)
      (Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hne]))

/--
**Proved:** (Parseval Isometry) For every unit-modulus twist `θ` (`∀ X, ‖θ X‖ = 1`),
`matInner (weilTransform M k r θ f) (weilTransform M k r θ g) = M^(k * r) * matInner f g`.

**Intuition:** Every unitary twist preserves inner products up to the volume factor `M^(k * r)`.
-/
@[unconditional]
theorem weil_seesaw_parseval {M k r : ℕ} [NeZero M]
    (θ : Matrix (Fin k) (Fin r) (ZMod M) → ℂ) (hθ : ∀ X, ‖θ X‖ = 1)
    (f g : Matrix (Fin k) (Fin r) (ZMod M) → ℂ) :
    matInner (weilTransform M k r θ f) (weilTransform M k r θ g) =
      (M : ℂ) ^ (k * r) * matInner f g := by
  have hsq : ∀ X, θ X * starRingEnd ℂ (θ X) = 1 := fun X => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ X]; norm_num
  unfold matInner weilTransform
  calc ∑ Y, (∑ X, θ X * f X * chi M (matTrPair X Y)) *
          starRingEnd ℂ (∑ X', θ X' * g X' * chi M (matTrPair X' Y))
      = ∑ Y, ∑ X, ∑ X', (θ X * f X) * (starRingEnd ℂ (θ X') * starRingEnd ℂ (g X')) *
          chi M (matTrPair (X - X') Y) := Finset.sum_congr rfl fun Y _ => by
          rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun X _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun X' _ => ?_
          rw [map_mul, map_mul, conj_chi_eq_chi_neg,
            show matTrPair (X - X') Y = matTrPair X Y + -(matTrPair X' Y) by
              unfold matTrPair
              simp only [Matrix.sub_apply, sub_eq_add_neg, add_mul, Finset.sum_add_distrib,
                neg_mul, Finset.sum_neg_distrib], chi_add]
          ring
    _ = ∑ X, ∑ X', (θ X * f X) * (starRingEnd ℂ (θ X') * starRingEnd ℂ (g X')) *
          ∑ Y, chi M (matTrPair (X - X') Y) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum Finset.univ _ _).symm
    _ = ∑ X, (M : ℂ) ^ (k * r) * (f X * starRingEnd ℂ (g X)) :=
          Finset.sum_congr rfl fun X _ => by
            simp_rw [matTrPair_sum_chi, sub_eq_zero]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero]
            linear_combination (M : ℂ) ^ (k * r) * f X * starRingEnd ℂ (g X) * hsq X
    _ = (M : ℂ) ^ (k * r) * ∑ X, f X * starRingEnd ℂ (g X) :=
          (Finset.mul_sum Finset.univ _ _).symm

/-- Entrywise reduction `Matrix (Fin k) (Fin r) (ZMod M) → Matrix (Fin k) (Fin r) (ZMod q)`.
-/
def matMod {M q k r : ℕ} (X : Matrix (Fin k) (Fin r) (ZMod M)) :
    Matrix (Fin k) (Fin r) (ZMod q) := fun i j => ((X i j).val : ZMod q)

/--
**Proved:** (CRT Factorisation of `weilTransform`) For coprime `p₁, p₂ ≥ 1`, `weilTransform` on
`ZMod (p₁ * p₂)` of a factorised twist `θ₁ ⊗ θ₂` and test function `f₁ ⊗ f₂` factors as the
product of the local transforms on `ZMod p₁` and `ZMod p₂` evaluated at the Bézout-scaled duals.

**Intuition:** Splits the multi-prime `(k, r)` Weil–Seesaw operator across coprime finite places.
-/
@[unconditional]
theorem weilTransform_crt_factorization {p₁ p₂ k r : ℕ} [NeZero p₁] [NeZero p₂]
    (hcop : p₁.Coprime p₂)
    (θ₁ f₁ : Matrix (Fin k) (Fin r) (ZMod p₁) → ℂ)
    (θ₂ f₂ : Matrix (Fin k) (Fin r) (ZMod p₂) → ℂ)
    (Y : Matrix (Fin k) (Fin r) (ZMod (p₁ * p₂))) :
    haveI : NeZero (p₁ * p₂) := ⟨Nat.mul_ne_zero (NeZero.ne p₁) (NeZero.ne p₂)⟩
    let u : ℤ := Int.gcdA (p₁ : ℤ) (p₂ : ℤ)
    let v : ℤ := Int.gcdB (p₁ : ℤ) (p₂ : ℤ)
    weilTransform (p₁ * p₂) k r
      (fun X => θ₁ (matMod X) * θ₂ (matMod X))
      (fun X => f₁ (matMod X) * f₂ (matMod X)) Y =
      weilTransform p₁ k r θ₁ f₁ (fun i j => (v : ZMod p₁) * matMod Y i j) *
      weilTransform p₂ k r θ₂ f₂ (fun i j => (u : ZMod p₂) * matMod Y i j) := by
  have : NeZero (p₁ * p₂) := ⟨Nat.mul_ne_zero (NeZero.ne p₁) (NeZero.ne p₂)⟩
  set u : ℤ := Int.gcdA (p₁ : ℤ) (p₂ : ℤ)
  set v : ℤ := Int.gcdB (p₁ : ℤ) (p₂ : ℤ)
  let crt := ZMod.chineseRemainder hcop
  have hmod1 : ∀ z : ZMod (p₁ * p₂), ((z.val : ℕ) : ZMod p₁) = (crt z).1 := fun z => by
    have h := congrArg (fun t => (crt t).1) (show ((z.val : ℕ) : ZMod (p₁ * p₂)) = z by simp)
    rw [map_natCast] at h; exact h
  have hmod2 : ∀ z : ZMod (p₁ * p₂), ((z.val : ℕ) : ZMod p₂) = (crt z).2 := fun z => by
    have h := congrArg (fun t => (crt t).2) (show ((z.val : ℕ) : ZMod (p₁ * p₂)) = z by simp)
    rw [map_natCast] at h; exact h
  let me : Matrix (Fin k) (Fin r) (ZMod (p₁ * p₂)) ≃
      Matrix (Fin k) (Fin r) (ZMod p₁) × Matrix (Fin k) (Fin r) (ZMod p₂) :=
    ⟨fun X => (matMod X, matMod X), fun P i j => crt.symm (P.1 i j, P.2 i j),
     fun X => by ext i j; simp only [matMod, hmod1, hmod2, crt.symm_apply_apply],
     fun P => by ext i j <;> simp only [matMod, hmod1, hmod2, crt.apply_symm_apply]⟩
  have htr1 : ∀ X, (((matTrPair X Y).val : ℕ) : ZMod p₁) = matTrPair (matMod X) (matMod Y) :=
    fun X => by
      rw [hmod1]; unfold matTrPair matMod; simp_rw [hmod1]
      simp [map_sum, map_mul, Prod.fst_sum]
  have htr2 : ∀ X, (((matTrPair X Y).val : ℕ) : ZMod p₂) = matTrPair (matMod X) (matMod Y) :=
    fun X => by
      rw [hmod2]; unfold matTrPair matMod; simp_rw [hmod2]
      simp [map_sum, map_mul, Prod.snd_sum]
  have hsc : ∀ {q : ℕ} (c : ZMod q) (A B : Matrix (Fin k) (Fin r) (ZMod q)),
      c * matTrPair A B = matTrPair A (fun i j => c * B i j) := fun c A B => by
    unfold matTrPair; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  unfold weilTransform
  calc ∑ X, (θ₁ (matMod X) * θ₂ (matMod X)) * (f₁ (matMod X) * f₂ (matMod X)) *
          chi (p₁ * p₂) (matTrPair X Y)
      = ∑ X, (θ₁ (matMod X) * f₁ (matMod X) *
            chi p₁ (matTrPair (matMod X) (fun i j => (v : ZMod p₁) * matMod Y i j))) *
          (θ₂ (matMod X) * f₂ (matMod X) *
            chi p₂ (matTrPair (matMod X) (fun i j => (u : ZMod p₂) * matMod Y i j))) :=
          Finset.sum_congr rfl fun X _ => by
            rw [(chi_crt_factorization_bezout hcop (matTrPair X Y)).2, htr1, htr2, hsc, hsc]; ring
    _ = ∑ P : Matrix (Fin k) (Fin r) (ZMod p₁) × Matrix (Fin k) (Fin r) (ZMod p₂),
          (θ₁ P.1 * f₁ P.1 * chi p₁ (matTrPair P.1 (fun i j => (v : ZMod p₁) * matMod Y i j))) *
          (θ₂ P.2 * f₂ P.2 * chi p₂ (matTrPair P.2 (fun i j => (u : ZMod p₂) * matMod Y i j))) :=
          Fintype.sum_equiv me _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]

/--
**Proved:** (Negative Control — Column-Dependent Rescaling) No single scalar `c : ℂ` satisfies
two inconsistent column scalings (`2 = c * 1` and `1 = c * 1`).

**Intuition:** Rules out per-column fits; Weil–Seesaw adjointness requires one uniform scalar.
-/
@[unconditional] theorem neg_control_column_rescaling :
    ¬ ∃ c : ℂ, (2 : ℂ) = c * 1 ∧ (1 : ℂ) = c * 1 := by
  rintro ⟨c, h0, h1⟩
  have h21 : (2 : ℂ) = 1 := by linear_combination h0 - h1
  norm_num at h21

/-! ### 3. Exact Finite-Group Adelic Poisson Summation & Unramified Hecke Euler Factors
-/

/-- Discrete Fourier transform `f̂(ξ) = ∑_x f(x) · χ_M(x · ξ)` on `ZMod M`.
-/
noncomputable def dft (M : ℕ) [NeZero M] (f : ZMod M → ℂ) (ξ : ZMod M) : ℂ :=
  ∑ x : ZMod M, f x * chi M (x * ξ)

/-- Subgroup `H = d · ZMod M = {h ∈ ZMod M | (M / d) · h = 0}`.
-/
def poissonSubgroup (M d : ℕ) [NeZero M] : Finset (ZMod M) :=
  Finset.univ.filter (fun h : ZMod M => ((M / d : ℕ) : ZMod M) * h = 0)

/-- Dual orthogonal complement `H^⊥ = {ξ ∈ ZMod M | ∀ h ∈ H, χ_M(h · ξ) = 1}`.
-/
noncomputable def poissonDual (M d : ℕ) [NeZero M] : Finset (ZMod M) :=
  letI := Classical.propDecidable
  Finset.univ.filter (fun ξ : ZMod M => ∀ h ∈ poissonSubgroup M d, chi M (h * ξ) = 1)

private theorem div_pos_of_dvd {M d : ℕ} (hM : 0 < M) (hd : d ∣ M) : 0 < d ∧ 0 < M / d := by
  have hdq : d * (M / d) = M := Nat.mul_div_cancel' hd
  exact ⟨Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hdq; omega,
         Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hdq; omega⟩

private theorem mem_poissonSubgroup_iff {M d : ℕ} [NeZero M] (hd : d ∣ M) (h : ZMod M) :
    h ∈ poissonSubgroup M d ↔ d ∣ h.val := by
  have hdq : d * (M / d) = M := Nat.mul_div_cancel' hd
  have hq : 0 < M / d := (div_pos_of_dvd (NeZero.pos M) hd).2
  simp only [poissonSubgroup, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcast : ((M / d : ℕ) : ZMod M) * h = (((M / d) * h.val : ℕ) : ZMod M) := by simp
  rw [hcast, ZMod.natCast_eq_zero_iff]
  exact ⟨fun hm => (Nat.mul_dvd_mul_iff_left hq).mp (by
            have : (M / d) * d = M := by rw [mul_comm, hdq]
            rwa [this]),
         fun ⟨t, ht⟩ => ⟨t, by
            calc (M / d) * h.val = (M / d) * (d * t) := by rw [ht]
              _ = (d * (M / d)) * t := by ring
              _ = M * t := by rw [hdq]⟩⟩

private theorem poissonSubgroup_card {M d : ℕ} [NeZero M] (hd : d ∣ M) :
    (poissonSubgroup M d).card = M / d := by
  have hdq : d * (M / d) = M := Nat.mul_div_cancel' hd
  have hd_pos : 0 < d := (div_pos_of_dvd (NeZero.pos M) hd).1
  let e : Fin (M / d) → ZMod M := fun j => ((d * j.val : ℕ) : ZMod M)
  have hltM : ∀ j : Fin (M / d), d * j.val < M := fun j =>
    calc d * j.val < d * (M / d) := Nat.mul_lt_mul_of_pos_left j.isLt hd_pos
      _ = M := hdq
  have hinj : Function.Injective e := fun j₁ j₂ h => by
    have hv := congrArg ZMod.val h
    simp only [e, ZMod.val_natCast, Nat.mod_eq_of_lt (hltM j₁), Nat.mod_eq_of_lt (hltM j₂)] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd_pos hv)
  have heq : poissonSubgroup M d = Finset.univ.image e := by
    ext h; rw [mem_poissonSubgroup_iff hd, Finset.mem_image]
    exact ⟨fun ⟨t, ht⟩ => ⟨⟨t, Nat.lt_of_mul_lt_mul_left (by rw [hdq, ← ht]; exact ZMod.val_lt h)⟩,
        Finset.mem_univ _, by dsimp only [e]; rw [← ht]; simp⟩,
      fun ⟨j, _, hj⟩ => by
        subst hj; dsimp only [e]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hltM j)]
        exact dvd_mul_right d j.val⟩
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private theorem poissonDual_eq_image {M d : ℕ} [NeZero M] (hd : d ∣ M) :
    poissonDual M d = Finset.univ.image (fun m : Fin d => (((M / d) * m.val : ℕ) : ZMod M)) := by
  have hdq : d * (M / d) = M := Nat.mul_div_cancel' hd
  obtain ⟨hd_pos, hq_pos⟩ := div_pos_of_dvd (NeZero.pos M) hd
  ext ξ; unfold poissonDual; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun hall => ?_, fun ⟨m, hm⟩ h hh => ?_⟩
  · have hd_mem : ((d : ℕ) : ZMod M) ∈ poissonSubgroup M d := by
      rw [mem_poissonSubgroup_iff hd]
      by_cases hlt : d < M
      · simp [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      · have hdM : d = M := le_antisymm (by rw [← hdq]; exact Nat.le_mul_of_pos_right d hq_pos)
          (Nat.le_of_not_lt hlt)
        simp [hdM, ZMod.val_zero]
    have hmul0 : (((d * ξ.val : ℕ) : ZMod M)) = 0 := by
      simpa using (chi_eq_one_iff _).mp (hall ((d : ℕ) : ZMod M) hd_mem)
    have hmul_dvd : d * (M / d) ∣ d * ξ.val := by
      rw [hdq]; exact (ZMod.natCast_eq_zero_iff _ _).mp hmul0
    obtain ⟨m, hm⟩ := (Nat.mul_dvd_mul_iff_left hd_pos).mp hmul_dvd
    have hmlt : m < d := Nat.lt_of_mul_lt_mul_left
      (calc (M / d) * m = ξ.val := hm.symm
        _ < M := ZMod.val_lt ξ
        _ = (M / d) * d := by rw [mul_comm, hdq])
    exact ⟨⟨m, hmlt⟩, by simp only [← hm, ZMod.natCast_zmod_val]⟩
  · subst hm; rw [chi_eq_one_iff]
    obtain ⟨t, ht⟩ := (mem_poissonSubgroup_iff hd h).mp hh
    have hht : h = ((d * t : ℕ) : ZMod M) := by rw [← ht]; simp
    have hmul_eq : d * t * (M / d * m.val) = M * (t * m.val) := by
      calc d * t * (M / d * m.val) = (d * (M / d)) * (t * m.val) := by ring
        _ = M * (t * m.val) := by rw [hdq]
    rw [hht, ← Nat.cast_mul, hmul_eq, Nat.cast_mul, ZMod.natCast_self, zero_mul]

/--
**Proved:** (Exact Finite-Group Adelic Poisson Summation) For every `M ≥ 1`, `d ∣ M`, and
`f : ZMod M → ℂ`,
`∑ h ∈ poissonSubgroup M d, f h = (|H| / M) * ∑ ξ ∈ poissonDual M d, dft M f ξ`.

**Intuition:** Exact discrete prototype of adelic Poisson summation pairing `H` with `H^⊥`.
-/
@[unconditional]
theorem discrete_poisson_summation {M d : ℕ} [NeZero M] (hd : d ∣ M) (f : ZMod M → ℂ) :
    ∑ h ∈ poissonSubgroup M d, f h =
      ((poissonSubgroup M d).card : ℂ) / (M : ℂ) * ∑ ξ ∈ poissonDual M d, dft M f ξ := by
  have hdq : d * (M / d) = M := Nat.mul_div_cancel' hd
  obtain ⟨hd_pos, hq_pos⟩ := div_pos_of_dvd (NeZero.pos M) hd
  have : NeZero d := ⟨hd_pos.ne'⟩
  let emb : Fin d → ZMod M := fun m => (((M / d) * m.val : ℕ) : ZMod M)
  have hltM : ∀ m : Fin d, (M / d) * m.val < M := fun m =>
    calc (M / d) * m.val < (M / d) * d := Nat.mul_lt_mul_of_pos_left m.isLt hq_pos
      _ = M := by rw [mul_comm, hdq]
  have hinj : Function.Injective emb := fun m₁ m₂ h => by
    have hv := congrArg ZMod.val h
    simp only [emb, ZMod.val_natCast, Nat.mod_eq_of_lt (hltM m₁), Nat.mod_eq_of_lt (hltM m₂)] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq_pos hv)
  have hdual_sum : ∀ x : ZMod M, ∑ ξ ∈ poissonDual M d, chi M (x * ξ) =
      if x ∈ poissonSubgroup M d then (d : ℂ) else 0 := fun x => by
    rw [poissonDual_eq_image hd, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hterm : ∀ m : Fin d, chi M (x * emb m) = chi d ((x.val : ZMod d) * (m.val : ZMod d)) :=
      fun m => by
        have hL : (((x.val : ℤ) * ((M / d : ℕ) : ℤ) * (m.val : ℤ) : ℤ) : ZMod M) = x * emb m := by
          simp only [emb, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Nat.cast_mul,
            mul_assoc]
        have hR : (((x.val : ℤ) * (m.val : ℤ) : ℤ) : ZMod d) =
            (x.val : ZMod d) * (m.val : ZMod d) := by push_cast; rfl
        rw [← hL, ← hR, chi_intCast, chi_intCast]
        congr 1
        have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hqC : ((M / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        have hMC : (M : ℂ) = (d : ℂ) * ((M / d : ℕ) : ℂ) := by exact_mod_cast hdq.symm
        rw [hMC]; simp only [Int.cast_mul, Int.cast_natCast]; field_simp [hdC, hqC]
    simp_rw [hterm]
    let eFin : Fin d ≃ ZMod d :=
      ⟨fun m => (m.val : ZMod d), fun z => ⟨z.val, ZMod.val_lt z⟩,
       fun m => by ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt m.isLt], fun z => by simp⟩
    rw [Fintype.sum_equiv eFin (fun m => chi d ((x.val : ZMod d) * (m.val : ZMod d)))
      (fun z => chi d ((x.val : ZMod d) * z)) (fun _ => rfl), chi_sum_mul_eq]
    have hiff : (x.val : ZMod d) = 0 ↔ x ∈ poissonSubgroup M d := by
      rw [ZMod.natCast_eq_zero_iff, mem_poissonSubgroup_iff hd]
    by_cases hx : x ∈ poissonSubgroup M d
    · simp [hx, hiff.mpr hx]
    · have hne : (x.val : ZMod d) ≠ 0 := fun h => hx (hiff.mp h)
      simp only [hx, hne, ↓reduceIte]
  have hRHS : ∑ ξ ∈ poissonDual M d, dft M f ξ = (d : ℂ) * ∑ h ∈ poissonSubgroup M d, f h := by
    unfold dft; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hdual_sum, mul_ite, mul_zero, ← Finset.sum_filter]
    rw [show (Finset.univ.filter fun x => x ∈ poissonSubgroup M d) = poissonSubgroup M d by
      ext x; simp, ← Finset.sum_mul, mul_comm]
  rw [hRHS, poissonSubgroup_card hd]
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hdqC : ((M / d : ℕ) : ℂ) * (d : ℂ) = (M : ℂ) := by rw [mul_comm]; exact_mod_cast hdq
  field_simp [hMC]; rw [mul_assoc, hdqC]

/--
**Proved:** (Negative Control — Dropped Place) At `M = 6, d = 2` for `f = δ₀`, the full Poisson
sum equals `1`, while omitting `ξ = 3` from `H^⊥` leaves `1 / 2 ≠ 1`.

**Intuition:** Dropping a single dual character breaks Poisson summation exactly.
-/
@[unconditional]
theorem neg_control_poisson_dropped_place :
    let f : ZMod 6 → ℂ := fun x => if x = 0 then 1 else 0
    (∑ h ∈ poissonSubgroup 6 2, f h =
      ((poissonSubgroup 6 2).card : ℂ) / 6 * ∑ ξ ∈ poissonDual 6 2, dft 6 f ξ) ∧
    (∑ h ∈ poissonSubgroup 6 2, f h ≠
      ((poissonSubgroup 6 2).card : ℂ) / 6 * ∑ ξ ∈ (poissonDual 6 2).erase 3, dft 6 f ξ) := by
  let f : ZMod 6 → ℂ := fun x => if x = 0 then 1 else 0
  refine ⟨discrete_poisson_summation (by norm_num : 2 ∣ 6) f, ?_⟩
  have h3_mem : (3 : ZMod 6) ∈ poissonDual 6 2 := by
    rw [poissonDual_eq_image (by norm_num : 2 ∣ 6), Finset.mem_image]
    exact ⟨⟨1, by norm_num⟩, Finset.mem_univ _, by norm_num⟩
  have hdft : ∀ ξ : ZMod 6, dft 6 f ξ = 1 := fun _ => by simp [dft, f, chi_zero]
  have hLHS : ∑ h ∈ poissonSubgroup 6 2, f h = 1 := by
    simp [f, (mem_poissonSubgroup_iff (by norm_num : 2 ∣ 6) (0 : ZMod 6)).mpr (by simp)]
  have hcard_dual : (poissonDual 6 2).card = 2 := by
    rw [poissonDual_eq_image (by norm_num : 2 ∣ 6)]
    have hinj : Function.Injective (fun m : Fin 2 => (((6 / 2) * m.val : ℕ) : ZMod 6)) := by
      intro a b h; fin_cases a <;> fin_cases b
      · rfl
      · exfalso; have := congrArg ZMod.val h; revert this; decide
      · exfalso; have := congrArg ZMod.val h; revert this; decide
      · rfl
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcard_sub : (poissonSubgroup 6 2).card = 3 := by
    simpa using poissonSubgroup_card (M := 6) (d := 2) (by norm_num)
  have hdrop : ∑ ξ ∈ (poissonDual 6 2).erase 3, dft 6 f ξ = 1 := by
    rw [Finset.sum_congr rfl (fun ξ _ => hdft ξ), Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem h3_mem, hcard_dual]; norm_num
  rw [hLHS, hcard_sub, hdrop]; norm_num

/-- Unramified Hecke sequence: `a_0 = 1`, `a_1 = a_p`, `a_{k+2} = a_p * a_{k+1} - p * a_k`.
-/
def heckeCoeff {R : Type*} [CommRing R] (p a₁ : R) : ℕ → R
  | 0 => 1
  | 1 => a₁
  | k + 2 => a₁ * heckeCoeff p a₁ (k + 1) - p * heckeCoeff p a₁ k

/-- Unramified Hecke Euler polynomial `1 - a_p X + p X²` in `PowerSeries R`.
-/
noncomputable def heckePoly {R : Type*} [CommRing R] (p a₁ : R) : PowerSeries R :=
  1 - PowerSeries.C a₁ * PowerSeries.X + PowerSeries.C p * PowerSeries.X ^ 2

/-- Formal generating series `∑_{k ≥ 0} a_{p^k} X^k` in `PowerSeries R`.
-/
noncomputable def heckeSeries {R : Type*} [CommRing R] (p a₁ : R) : PowerSeries R :=
  PowerSeries.mk (heckeCoeff p a₁)

private theorem coeff_heckePoly_mul {R : Type*} [CommRing R] (p a₁ : R) (b : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (heckePoly p a₁ * PowerSeries.mk b) =
      match n with
      | 0 => b 0
      | 1 => b 1 - a₁ * b 0
      | k + 2 => b (k + 2) - a₁ * b (k + 1) + p * b k := by
  unfold heckePoly
  rw [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [pow_two, mul_assoc]
  | succ m => cases m <;> simp [pow_two, mul_assoc]

/--
**Proved:** (Hecke Power-Series Inverse) Over any commutative ring `R`,
`(1 - a_p X + p X²) * (∑ a_{p^k} X^k) = 1` in `PowerSeries R`, uniquely determining `heckeCoeff`.

**Intuition:** Encodes the unramified Hecke recurrence as the inverse of the degree-2 Euler factor.
-/
@[unconditional]
theorem hecke_euler_power_series_inv {R : Type*} [CommRing R] (p a₁ : R) :
    heckePoly p a₁ * heckeSeries p a₁ = 1 ∧
    ∀ b : ℕ → R, heckePoly p a₁ * PowerSeries.mk b = 1 → b = heckeCoeff p a₁ := by
  refine ⟨by
    ext n; unfold heckeSeries; rw [coeff_heckePoly_mul]
    cases n with
    | zero => simp [heckeCoeff]
    | succ m => cases m with
      | zero => simp [heckeCoeff]
      | succ k => simp [heckeCoeff], fun b hb => ?_⟩
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hm : PowerSeries.coeff n (heckePoly p a₁ * PowerSeries.mk b) =
        PowerSeries.coeff n (1 : PowerSeries R) := by rw [hb]
    rw [coeff_heckePoly_mul] at hm
    cases n with
    | zero => simpa [heckeCoeff] using hm
    | succ m => cases m with
      | zero =>
        simp only [PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte] at hm
        rw [ih 0 (by omega), heckeCoeff] at hm; simp only [heckeCoeff]; linear_combination hm
      | succ k =>
        simp only [PowerSeries.coeff_one, show k + 2 ≠ 0 by omega, ↓reduceIte] at hm
        rw [ih k (by omega), ih (k + 1) (by omega)] at hm
        simp only [heckeCoeff]; linear_combination hm

/-- Satake expansion: `heckeCoeff (α * β) (α + β) k = ∑_{j=0}^k α^j β^{k-j}`.
-/
@[unconditional]
theorem heckeCoeff_satake {R : Type*} [CommRing R] (α β : R) :
    ∀ k : ℕ, heckeCoeff (α * β) (α + β) k = ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [heckeCoeff]
    | succ m => cases m with
      | zero => simp [heckeCoeff, Finset.sum_range_succ, add_comm]
      | succ k =>
        change (α + β) * heckeCoeff (α * β) (α + β) (k + 1) -
          (α * β) * heckeCoeff (α * β) (α + β) k = _
        rw [ih (k + 1) (by omega), ih k (by omega)]
        have hsplit : ∑ j ∈ Finset.range (k + 3), α ^ j * β ^ (k + 2 - j) =
            α ^ (k + 2) + β ^ (k + 2) +
              ∑ j ∈ Finset.range (k + 1), α ^ (j + 1) * β ^ (k + 1 - j) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ']
          simp only [Nat.sub_self, pow_zero, mul_one, one_mul, Nat.sub_zero]
          have hsub : ∀ x ∈ Finset.range (k + 1),
              α ^ (x + 1) * β ^ (k + 2 - (x + 1)) = α ^ (x + 1) * β ^ (k + 1 - x) := fun x _ => by
            rw [show k + 2 - (x + 1) = k + 1 - x by omega]
          rw [Finset.sum_congr rfl hsub]
          ring
        have ht1 : α * ∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j) =
            α ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), α ^ (j + 1) * β ^ (k + 1 - j) := by
          rw [Finset.sum_range_succ, mul_add, Finset.mul_sum,
            show α * (α ^ (k + 1) * β ^ (k + 1 - (k + 1))) = α ^ (k + 2) by simp [pow_succ, mul_comm],
            add_comm]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by simp [pow_succ]; ring
        have ht2 : β * ∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j) =
            β ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), α ^ (j + 1) * β ^ (k + 1 - j) := by
          rw [Finset.sum_range_succ', mul_add, Finset.mul_sum,
            show β * (α ^ 0 * β ^ (k + 1 - 0)) = β ^ (k + 2) by simp [pow_succ, mul_comm], add_comm]
          congr 1; exact Finset.sum_congr rfl fun j hj => by
            have hs : k + 1 - (j + 1) + 1 = k + 1 - j := by have := Finset.mem_range.mp hj; omega
            calc β * (α ^ (j + 1) * β ^ (k + 1 - (j + 1)))
                = α ^ (j + 1) * (β ^ (k + 1 - (j + 1)) * β) := by ring
              _ = α ^ (j + 1) * β ^ (k + 1 - j) := by rw [← pow_succ, hs]
        have ht3 : (α * β) * ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) =
            ∑ j ∈ Finset.range (k + 1), α ^ (j + 1) * β ^ (k + 1 - j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj => by
            have hs : k - j + 1 = k + 1 - j := by have := Finset.mem_range.mp hj; omega
            calc (α * β) * (α ^ j * β ^ (k - j))
                = (α ^ j * α) * (β ^ (k - j) * β) := by ring
              _ = α ^ (j + 1) * β ^ (k + 1 - j) := by rw [← pow_succ, ← pow_succ, hs]
        rw [add_mul, ht1, ht2, ht3, hsplit]; ring

/--
**Proved:** (Ramanujan-Bound Euler Factor Non-Vanishing) For `p ≥ 2`, `|a_p| ≤ 2√p`, and
`1 / 2 < s.re`, `1 - (a_p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s) ≠ 0`.

**Intuition:** Satake roots `α, β` both have modulus `√p`, so neither factor vanishes for `Re(s) > 1/2`.
-/
@[unconditional]
theorem hecke_euler_nonvanishing_ramanujan {p : ℕ} (hp : 2 ≤ p) {a_p : ℝ}
    (hram : |a_p| ≤ 2 * Real.sqrt (p : ℝ)) {s : ℂ} (hs : 1 / 2 < s.re) :
    1 - (a_p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s) ≠ 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hdisc : 0 ≤ 4 * (p : ℝ) - a_p ^ 2 := by
    have hsq : a_p ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
      rw [← sq_abs a_p]; exact pow_le_pow_left₀ (abs_nonneg a_p) hram 2
    rw [mul_pow, Real.sq_sqrt hp_pos.le] at hsq; linarith
  have hd2 : (Real.sqrt (4 * (p : ℝ) - a_p ^ 2) / 2) ^ 2 = (4 * (p : ℝ) - a_p ^ 2) / 4 := by
    rw [div_pow, Real.sq_sqrt hdisc]; norm_num
  let α : ℂ := ⟨a_p / 2, Real.sqrt (4 * (p : ℝ) - a_p ^ 2) / 2⟩
  let β : ℂ := ⟨a_p / 2, -(Real.sqrt (4 * (p : ℝ) - a_p ^ 2) / 2)⟩
  have hsum : α + β = (a_p : ℂ) := Complex.ext (by simp [α, β]) (by simp [α, β])
  have hmul : α * β = (p : ℂ) :=
    Complex.ext (by simp only [α, β, Complex.mul_re, Complex.natCast_re]; nlinarith)
                (by simp [α, β]; ring)
  have hnorm_α : ‖α‖ = Real.sqrt (p : ℝ) := by
    rw [Complex.norm_def, show Complex.normSq α = (p : ℝ) by
      simp only [α, Complex.normSq_apply]; nlinarith]
  have hnorm_β : ‖β‖ = Real.sqrt (p : ℝ) := by
    rw [Complex.norm_def, show Complex.normSq β = (p : ℝ) by
      simp only [β, Complex.normSq_apply]; nlinarith]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow2 : (p : ℂ) ^ (1 - 2 * s) = (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2 := by
    calc (p : ℂ) ^ (1 - 2 * s)
        = (p : ℂ) ^ ((1 : ℂ) + (-s + -s)) := by congr 1; ring
      _ = (p : ℂ) ^ (1 : ℂ) * (p : ℂ) ^ (-s + -s) := Complex.cpow_add _ _ hpC
      _ = (p : ℂ) * ((p : ℂ) ^ (-s) * (p : ℂ) ^ (-s)) := by
            rw [Complex.cpow_one, Complex.cpow_add _ _ hpC]
      _ = (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2 := by rw [pow_two]
  have hlt1 : Real.sqrt (p : ℝ) * (p : ℝ) ^ (-s.re) < 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
  have hns : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    simpa [Complex.neg_re] using Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-s)
  have hne : ∀ γ : ℂ, ‖γ‖ = Real.sqrt (p : ℝ) → 1 - γ * (p : ℂ) ^ (-s) ≠ 0 := fun γ hγ h0 => by
    have hn : ‖γ * (p : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, hγ, hns] at hn; linarith
  rw [show 1 - (a_p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s) =
      (1 - α * (p : ℂ) ^ (-s)) * (1 - β * (p : ℂ) ^ (-s)) by rw [hpow2, ← hsum, ← hmul]; ring]
  exact mul_ne_zero (hne α hnorm_α) (hne β hnorm_β)

/-- Direct corollary on the half-plane `Re(s) > 3/2`.
-/
@[unconditional]
theorem hecke_euler_nonvanishing_gt_three_halves {p : ℕ} (hp : 2 ≤ p) {a_p : ℝ}
    (hram : |a_p| ≤ 2 * Real.sqrt (p : ℝ)) {s : ℂ} (hs : 3 / 2 < s.re) :
    1 - (a_p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s) ≠ 0 :=
  hecke_euler_nonvanishing_ramanujan hp hram (by linarith)

/--
**Proved:** (Negative Control — Ramanujan Violation) At `p = 2, a_p = 3 > 2√2, s = 1`,
`1 - 3 * 2^(-1) + 2^(-1) = 0`.

**Intuition:** Shows the Ramanujan bound is necessary for Euler-factor non-vanishing on `Re(s) > 1/2`.
-/
@[unconditional]
theorem neg_control_ramanujan_violation :
    (2 * Real.sqrt (2 : ℝ) < 3) ∧
    (1 - (3 : ℂ) * (2 : ℂ) ^ (-(1 : ℂ)) + (2 : ℂ) ^ (1 - 2 * (1 : ℂ)) = 0) := by
  refine ⟨by
    have hsq : (2 * Real.sqrt (2 : ℝ)) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [Real.sqrt_nonneg (2 : ℝ)], ?_⟩
  have h1 : (2 : ℂ) ^ (-(1 : ℂ)) = (2 : ℂ)⁻¹ := by rw [Complex.cpow_neg, Complex.cpow_one]
  rw [h1, show (1 - 2 * (1 : ℂ)) = -(1 : ℂ) by norm_num, h1]; norm_num

/-! ### 4. Master Headline Theorem
-/

/--
**Proved:** (Adelic Kirillov–Seesaw and Poisson Glue Headline) Bundles unconditionally (`𝒱 = ∅`):
1. The finite-place infinity split (`v_p ≥ 0` vs `v_p = -k`), `GL_r(ℤ)`/`SL₂(ℤ)` invariance of
   `1_{ℤ_p^r}`, and the non-integral `diag(p, p⁻¹)` negative control;
2. Adelic phase product formula `ψ_∞ · ∏_p ψ_p = 1` (with omitted-prime control), CRT Bézout
   factorisation of `chi (p₁ * p₂)`, multi-prime `(k, r)` Weil–Seesaw adjointness with unique
   uniform scalar `c = 1`, and the column-rescaling negative control;
3. Exact finite-group Poisson summation on `ZMod M`, the formal Hecke power-series inverse,
   Ramanujan-bound non-vanishing for `Re(s) > 3/2`, and the violation witness at `p = 2, a_p = 3`.

**Intuition:** Top-level unconditional entry point for the smoothness-free finite-place
Kirillov–Seesaw, Poisson, and Euler-factor core.
-/
@[unconditional]
theorem adelic_kirillov_seesaw_and_poisson_glue_headline :
    (∀ (p : ℕ) [Fact p.Prime] (x : ℚ), x ≠ 0 →
      (isLocalInt p x ∨ ∃ k : ℕ, 1 ≤ k ∧ padicValRat p x = -(k : ℤ)) ∧
      ¬ (isLocalInt p x ∧ ∃ k : ℕ, 1 ≤ k ∧ padicValRat p x = -(k : ℤ))) ∧
    (∀ (p r : ℕ) [Fact p.Prime] (A : Matrix (Fin r) (Fin r) ℤ), IsUnit A.det →
      ∀ v : Fin r → ℚ, indZpVec p r (matIntAct A v) = indZpVec p r v) ∧
    (∀ (p : ℕ) [Fact p.Prime] (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = 1 →
      ∀ v : ℚ × ℚ, indZp2 p (gl2IntAct A v) = indZp2 p v) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      indZp2 p ((p : ℚ) * 1, (0 : ℚ) / (p : ℚ)) = 1 ∧
      indZp2 p ((p : ℚ) * 0, (1 : ℚ) / (p : ℚ)) = 0 ∧
      padicValRat p ((1 : ℚ) / (p : ℚ)) = -1) ∧
    (∀ (x : ℚ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → x.den.primeFactors ⊆ S →
      archPsi x * ∏ p ∈ S, padicPsi p x = 1) ∧
    (∀ (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂], p₁.Coprime p₂ → ∀ e : ZMod (p₁ * p₂),
      chi (p₁ * p₂) e =
        chi p₁ ((Int.gcdB (p₁ : ℤ) (p₂ : ℤ) : ZMod p₁) * (e.val : ZMod p₁)) *
        chi p₂ ((Int.gcdA (p₁ : ℤ) (p₂ : ℤ) : ZMod p₂) * (e.val : ZMod p₂))) ∧
    (∀ (M k r : ℕ) [NeZero M],
      (∀ (θ f g : Matrix (Fin k) (Fin r) (ZMod M) → ℂ),
        matInner (weilTransform M k r θ f) g =
          (1 : ℂ) * matInner f (weilAdjoint M k r θ g)) ∧
      (∀ c : ℂ,
        (∀ (θ f g : Matrix (Fin k) (Fin r) (ZMod M) → ℂ),
          matInner (weilTransform M k r θ f) g =
            c * matInner f (weilAdjoint M k r θ g)) → c = 1)) ∧
    (¬ ∃ c : ℂ, (2 : ℂ) = c * 1 ∧ (1 : ℂ) = c * 1) ∧
    (∀ (M d : ℕ) [NeZero M], d ∣ M → ∀ f : ZMod M → ℂ,
      ∑ h ∈ poissonSubgroup M d, f h =
        ((poissonSubgroup M d).card : ℂ) / (M : ℂ) * ∑ ξ ∈ poissonDual M d, dft M f ξ) ∧
    (∀ (p a₁ : ℤ), heckePoly p a₁ * heckeSeries p a₁ = 1) ∧
    (∀ (p : ℕ), 2 ≤ p → ∀ (a_p : ℝ), |a_p| ≤ 2 * Real.sqrt (p : ℝ) →
      ∀ (s : ℂ), 3 / 2 < s.re →
        1 - (a_p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s) ≠ 0) ∧
    (2 * Real.sqrt (2 : ℝ) < 3 ∧
      1 - (3 : ℂ) * (2 : ℂ) ^ (-(1 : ℂ)) + (2 : ℂ) ^ (1 - 2 * (1 : ℂ)) = 0) :=
  ⟨fun p _ _ hx => localInt_or_finite_place_infinity (p := p) hx,
   fun _ _ _ A hdet v => indZpVec_gl_int_invariant A hdet v,
   fun _ _ A hdet v => indZp2_sl2_int_invariant A hdet v,
   fun p _ => by
     have h := neg_control_nonintegral_diag_breaks_invariance p
     exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩,
   adelic_phase_product_formula,
   fun _ _ _ _ hcop e => (chi_crt_factorization_bezout hcop e).2,
   fun _ _ _ _ => weil_seesaw_adjointness,
   neg_control_column_rescaling,
   fun _ _ _ hd f => discrete_poisson_summation hd f,
   fun p a₁ => (hecke_euler_power_series_inv p a₁).1,
   fun _ hp _ hram _ hs => hecke_euler_nonvanishing_gt_three_halves hp hram hs,
   neg_control_ramanujan_violation⟩

end UniversalRelativityCert.Arithmetic.AdelicKirillovSeesawAndPoissonGlue
