import UniversalRelativityCert.Meta.Epistemic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# All-Places Scalar Product Formula, Smith `240` Law, Gram Degeneracy, and Cauchy–Blaschke Anti-Collapse

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 certificate establishing connected arithmetic,
linear-algebraic, and complex-disk results over `ℚ`, `ℤ`, `ZMod ℓ`, `ℝ`, and `ℂ`:
1. **Scalar Adelic Product Formula and Gram Height Lower Bound:** For every rational unit
   `q : ℚˣ` and every finite set `S` of primes covering `ratPrimeSupport q`, the additive
   balance `archLogNorm q + ∑ p ∈ S, padicLogNorm p q = 0` and multiplicative balances (in both
   integer-power and real-power forms) hold, while omitting `p = 2` at `q = 2` yields
   `Real.log 2 ≠ 0`. Using `scalar_product_formula`, any `G_inf : ℚˣ` obeying local finite-prime
   recombination bounds `padicLogNorm p G_inf ≤ 2 * e p + k * g p` on `S` satisfies
   `-2 * δ - k * g_tot ≤ archLogNorm G_inf` (with ratio form against a reference `G_o`), paired
   with `det (mᵀ * G * m) = det m ^ 2 * det G`, a local recombination bound, and denominator-prime
   drop negative controls (including the `{1, 2}` placewise-minimum witness).
2. **All-Places Anti-Collapse Lower Bound and `n = 2` Rational Cauchy–Blaschke Witness:** Lower
   bounds `-(e p : ℤ) ≤ padicValRat p q` on `S ⊇ ratPrimeSupport q` force
   `∏ p ∈ S, (p : ℝ) ^ (-(e p : ℤ)) ≤ |q|` (with the integral case `1 ≤ |q|`). For the rational
   `2 × 2` Szegő–Cauchy matrix at distinct points `a0, a1 ∈ (-1, 1)`, its determinant equals
   `szegoDet2Q a0 a1 > 0`, satisfies the cleared-denominator identity with factor `d ^ 6`, and
   obeys the explicit lower bound `1 / (d ^ 2 * (d ^ 2 - m0 ^ 2) * (d ^ 2 - m1 ^ 2))`.
3. **Ambient-vs.-Restricted Smith `240` Law and Rank Collapse:** Every prime `p > 5` satisfies
   `240 ∣ (p ^ 4 - 1)` sharply (`Nat.gcd (7 ^ 4 - 1) (11 ^ 4 - 1) = 240`). Explicit unimodular
   Smith reductions are proved for `H1 q` (`2 × 2`), `H2 q` (`3 × 3`), and the general
   `(k + 1) × (k + 1)` family `restrictedGram q k i j := q ^ (k - |i - j|)` for all `q : ℤ` and
   `k ≥ 1`, diagonalising to `[1, q ^ 2 - 1, q ^ k * (q ^ 2 - 1), …, q ^ k * (q ^ 2 - 1)]`.
   Modulo every `ℓ ∈ {2, 3, 5}`, `H1 (p ^ 2)` acquires the explicit nonzero kernel vector
   `![1, -(p ^ 2)]` and `restrictedGram (p ^ 2) k` drops to rank `1`, whereas `H1 (11 ^ 2)` stays
   invertible modulo `7`, the ambient `2 × 2` identity minor stays invertible over every
   commutative ring, and the `(k + 1) × (k + 1)` residual-subgroup incidence matrix equals `1`.
4. **Three Layers of Algebraic Cauchy–Blaschke Anti-Collapse:** Over `ℂ`, the exact kernel
   identity `‖1 - a * star b‖ ^ 2 - ‖a - b‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2)` yields the
   pseudo-hyperbolic bound inside the open unit disc and the exact `2 × 2` determinant identity.
   Layer A (`f = 1`) proves the single-observer product-formula lower bound with concrete
   witnesses over `ℚ`, `ℚ(i)`, and `ℚ(ω)`; Layer B (`f ≥ 1`) proves the multi-observer bound
   and its automatic CM unit-disc corollary (`B_i = 1`, zero external conjugate bounds); Layer C
   gives the `ℚ(√2)` Pell-unit negative control where `N(r₁₂²) = 1` yet `0 < (√2 - 1)^(2m) < (1/4)^m`
   while `|(-√2 - 1)^m| > 1` escapes the unit disc.

**Intuition:** Every place is required for exact global balance, height bounds, and anti-collapse
estimates; ambient primitivity persists at all depths even when compressed Gram matrices suffer
forced modulo-`{2, 3, 5}` rank loss; and simultaneous unit-disc containment prevents archimedean
collapse across conjugate observers without external bounds.

* **Inputs:** The arithmetic uses `ℚˣ`, `ℤ` and `ZMod ℓ`. Logarithms, exponentials, square roots
  and unit-disc norm identities use `ℝ` and `ℂ`.
* **Scope:** The explicit rational Szegő–Cauchy formula covers `n = 2`, while the general
  Smith reduction covers `restrictedGram q k` for all `q : ℤ` and `k ≥ 1`, and the multi-observer
  anti-collapse theorem covers finite families inside the open unit disc.
* **Verification status:** Every headline and supporting theorem in this module is tagged
  `@[unconditional]` with empty variation surface (`𝒱 = ∅`).
-/

namespace UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy

open BigOperators Finset Matrix

/-! ## Part 1: Scalar Adelic Product Formula on `ℚˣ`
-/

/-- Archimedean log-norm contribution `log |q|` of a rational unit `q : ℚˣ`. -/
noncomputable def archLogNorm (q : ℚˣ) : ℝ :=
  Real.log |((q : ℚ) : ℝ)|

/-- Finite-place `p`-adic log-norm contribution `-v_p(q) · log p` of a rational unit `q : ℚˣ`. -/
noncomputable def padicLogNorm (p : ℕ) (q : ℚˣ) : ℝ :=
  -(padicValRat p (q : ℚ) : ℝ) * Real.log (p : ℝ)

/-- Positive integer whose prime factors cover the numerator and denominator of `q : ℚˣ`. -/
def ratSupportNat (q : ℚˣ) : ℕ :=
  (q : ℚ).num.natAbs * (q : ℚ).den

/-- Finite set of primes dividing either the numerator or denominator of `q : ℚˣ`. -/
def ratPrimeSupport (q : ℚˣ) : Finset ℕ :=
  (ratSupportNat q).primeFactors

/-- Sign reversal leaves `archLogNorm` unchanged. -/
@[unconditional]
theorem archLogNorm_neg (q : ℚˣ) : archLogNorm (-q) = archLogNorm q := by
  simp [archLogNorm, abs_neg]

/-- Sign reversal leaves `padicLogNorm` unchanged. -/
@[unconditional]
theorem padicLogNorm_neg (p : ℕ) (q : ℚˣ) : padicLogNorm p (-q) = padicLogNorm p q := by
  simp [padicLogNorm, padicValRat.neg]

/-- `archLogNorm` maps `1` to `0`. -/
@[unconditional]
theorem archLogNorm_one : archLogNorm 1 = 0 := by
  simp [archLogNorm]

/-- `padicLogNorm` maps `1` to `0`. -/
@[unconditional]
theorem padicLogNorm_one (p : ℕ) : padicLogNorm p 1 = 0 := by
  simp [padicLogNorm, padicValRat.one]

/-- `archLogNorm` is additive under multiplication in `ℚˣ`. -/
@[unconditional]
theorem archLogNorm_mul (q r : ℚˣ) : archLogNorm (q * r) = archLogNorm q + archLogNorm r := by
  unfold archLogNorm
  have hq : ((q : ℚ) : ℝ) ≠ 0 := by exact_mod_cast q.ne_zero
  have hr : ((r : ℚ) : ℝ) ≠ 0 := by exact_mod_cast r.ne_zero
  push_cast
  rw [abs_mul, Real.log_mul (abs_ne_zero.mpr hq) (abs_ne_zero.mpr hr)]

/-- `padicLogNorm` at any prime `p` is additive under multiplication in `ℚˣ`. -/
@[unconditional]
theorem padicLogNorm_mul {p : ℕ} (hp : p.Prime) (q r : ℚˣ) :
    padicLogNorm p (q * r) = padicLogNorm p q + padicLogNorm p r := by
  have : Fact p.Prime := ⟨hp⟩
  unfold padicLogNorm
  push_cast
  rw [padicValRat.mul q.ne_zero r.ne_zero]
  push_cast
  ring

/-- Sum of `v_p(n) · log p` over any prime finset covering `n.primeFactors` equals `log n`. -/
private theorem sum_multiplicity_log_eq_log {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (multiplicity p n : ℝ) * Real.log (p : ℝ) = Real.log (n : ℝ) := by
  have hprod : ∏ p ∈ S, p ^ n.factorization p = n := by
    calc
      ∏ p ∈ S, p ^ n.factorization p
          = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
              refine (Finset.prod_subset hsub ?_).symm
              intro p _ hnot
              have hzero : n.factorization p = 0 := by
                rw [Nat.factorization_eq_zero_iff]
                by_contra h
                push Not at h
                exact hnot (Nat.mem_primeFactors.mpr ⟨h.1, h.2.1, h.2.2⟩)
              simp [hzero]
      _ = n := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have hprodR : (∏ p ∈ S, ((p : ℝ) ^ n.factorization p)) = (n : ℝ) := by
    exact_mod_cast hprod
  rw [← hprodR, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Real.log_pow, Nat.factorization_def n (hprime p hp)]
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hprime p hp).ne_zero)

/-- Express `padicValRat p q` as the difference of integer multiplicities of `|num|` and `den`. -/
private theorem padicValRat_eq_multiplicity_sub {p : ℕ} (hp : p.Prime) (q : ℚˣ) :
    padicValRat p (q : ℚ) =
      (multiplicity p (q : ℚ).num.natAbs : ℤ) - (multiplicity p (q : ℚ).den : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hqdf : (q : ℚ) = Rat.divInt (q : ℚ).num (q : ℚ).den := (q : ℚ).num_divInt_den.symm
  rw [padicValRat.defn p q.ne_zero hqdf]
  have hm_num : multiplicity (p : ℤ) (q : ℚ).num = multiplicity p (q : ℚ).num.natAbs :=
    (Int.multiplicity_natAbs p (q : ℚ).num).symm
  have hm_den : multiplicity (p : ℤ) ((q : ℚ).den : ℤ) = multiplicity p (q : ℚ).den :=
    Int.natCast_multiplicity p (q : ℚ).den
  rw [hm_num, hm_den]

/-- Decompose `|q|` over `ℝ` as `(|num(q)| : ℝ) / (den(q) : ℝ)`. -/
private theorem abs_rat_eq_num_div_den (q : ℚˣ) :
    |((q : ℚ) : ℝ)| = ((q : ℚ).num.natAbs : ℝ) / ((q : ℚ).den : ℝ) := by
  have hq : ((q : ℚ) : ℝ) = ((q : ℚ).num : ℝ) / ((q : ℚ).den : ℝ) := by
    exact_mod_cast (q : ℚ).num_div_den.symm
  rw [hq, abs_div, Nat.abs_cast]
  congr 1
  simp [Int.cast_abs]

/--
**Proved:** (Additive Scalar Product Formula) For every rational unit `q : ℚˣ` and every finite
set `S` of primes covering `ratPrimeSupport q`, `archLogNorm q + ∑ p ∈ S, padicLogNorm p q = 0`.

**Intuition:** Every prime factor cancels between the archimedean term `log |q|` and the finite
`p`-adic terms `-v_p(q) log p`, forcing exact all-places balance.
-/
@[unconditional]
theorem scalar_product_formula (q : ℚˣ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport q ⊆ S) :
    archLogNorm q + ∑ p ∈ S, padicLogNorm p q = 0 := by
  have hnum_ne : (q : ℚ).num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr q.ne_zero)
  have hden_ne : (q : ℚ).den ≠ 0 := (q : ℚ).den_nz
  have hsub_union : (q : ℚ).num.natAbs.primeFactors ∪ (q : ℚ).den.primeFactors ⊆ S := by
    rwa [← Nat.primeFactors_mul hnum_ne hden_ne]
  have hsub_num : (q : ℚ).num.natAbs.primeFactors ⊆ S :=
    Finset.Subset.trans Finset.subset_union_left hsub_union
  have hsub_den : (q : ℚ).den.primeFactors ⊆ S :=
    Finset.Subset.trans Finset.subset_union_right hsub_union
  have harch :
      archLogNorm q = Real.log ((q : ℚ).num.natAbs : ℝ) - Real.log ((q : ℚ).den : ℝ) := by
    unfold archLogNorm
    rw [abs_rat_eq_num_div_den, Real.log_div (by positivity) (by positivity)]
  have hsum :
      ∑ p ∈ S, padicLogNorm p q =
        (∑ p ∈ S, (multiplicity p (q : ℚ).den : ℝ) * Real.log (p : ℝ)) -
        (∑ p ∈ S, (multiplicity p (q : ℚ).num.natAbs : ℝ) * Real.log (p : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    unfold padicLogNorm
    have hval := padicValRat_eq_multiplicity_sub (hprime p hp) q
    have hvalR : ((padicValRat p (q : ℚ) : ℤ) : ℝ) =
        (multiplicity p (q : ℚ).num.natAbs : ℝ) - (multiplicity p (q : ℚ).den : ℝ) := by
      rw [hval, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rw [hvalR]
    ring
  rw [harch, hsum, sum_multiplicity_log_eq_log hden_ne S hprime hsub_den,
    sum_multiplicity_log_eq_log hnum_ne S hprime hsub_num]
  ring

/-- Alias for `scalar_product_formula`. -/
@[unconditional]
theorem scalar_product_formula_add (q : ℚˣ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport q ⊆ S) :
    archLogNorm q + ∑ p ∈ S, padicLogNorm p q = 0 :=
  scalar_product_formula q S hprime hsub

/-- Exponentiating `padicLogNorm p q` recovers the real `p`-adic norm `p ^ (-v_p(q))`. -/
private theorem exp_padicLogNorm {p : ℕ} (hp : p.Prime) (q : ℚˣ) :
    Real.exp (padicLogNorm p q) = (p : ℝ) ^ (-(padicValRat p (q : ℚ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  unfold padicLogNorm
  have hcast :
      -(padicValRat p (q : ℚ) : ℝ) * Real.log (p : ℝ) =
        Real.log (p : ℝ) * ((-(padicValRat p (q : ℚ)) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hcast, ← Real.rpow_def_of_pos hp_pos, Real.rpow_intCast]

/--
**Proved:** (Multiplicative Scalar Product Formula) For every rational unit `q : ℚˣ` and every
finite set `S` of primes covering `ratPrimeSupport q`,
`|q| * ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p q)) = 1`.

**Intuition:** Exponentiating the additive balance turns the sum of log-norms into the exact
product of the archimedean absolute value and all finite `p`-adic absolute values.
-/
@[unconditional]
theorem scalar_product_formula_mul (q : ℚˣ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport q ⊆ S) :
    |((q : ℚ) : ℝ)| * ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (q : ℚ))) = 1 := by
  have hq_pos : 0 < |((q : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast q.ne_zero)
  have hexp := congrArg Real.exp (scalar_product_formula_add q S hprime hsub)
  rw [Real.exp_zero, Real.exp_add, Real.exp_sum] at hexp
  have harch : Real.exp (archLogNorm q) = |((q : ℚ) : ℝ)| := Real.exp_log hq_pos
  have hprod :
      ∏ p ∈ S, Real.exp (padicLogNorm p q) =
        ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (q : ℚ))) :=
    Finset.prod_congr rfl fun p hp => exp_padicLogNorm (hprime p hp) q
  rwa [harch, hprod] at hexp

/-- Real-exponent form of the multiplicative scalar product formula on `ℚˣ`. -/
@[unconditional]
theorem abs_product_formula (q : ℚˣ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport q ⊆ S) :
    |((q : ℚ) : ℝ)| * ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (q : ℚ) : ℝ)) = 1 := by
  have h := scalar_product_formula_mul q S hprime hsub
  have hprod :
      ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (q : ℚ) : ℝ)) =
        ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (q : ℚ))) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [show (-(padicValRat p (q : ℚ) : ℝ)) = ((-(padicValRat p (q : ℚ)) : ℤ) : ℝ) by push_cast; rfl,
      Real.rpow_intCast]
  rwa [hprod]

/-- Canonical unit in `ℚˣ` representing a natural number `n ≥ 1`. -/
def natToRatUnit {n : ℕ} (hn : n ≠ 0) : ℚˣ :=
  Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn)

/-- For `n ≠ 0`, `archLogNorm (natToRatUnit hn) = Real.log n`. -/
@[unconditional]
theorem archLogNorm_natToRatUnit {n : ℕ} (hn : n ≠ 0) :
    archLogNorm (natToRatUnit hn) = Real.log (n : ℝ) := by
  unfold archLogNorm natToRatUnit
  simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

/-- For `n ≠ 0` and any prime `p`, `padicLogNorm p (natToRatUnit hn) ≤ 0`. -/
@[unconditional]
theorem padicLogNorm_natToRatUnit_nonpos {n : ℕ} (hn : n ≠ 0) {p : ℕ} (hp : p.Prime) :
    padicLogNorm p (natToRatUnit hn) ≤ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold padicLogNorm natToRatUnit
  have hval : (padicValRat p (n : ℚ) : ℝ) = (multiplicity p n : ℝ) := by
    rw [padicValRat.of_nat]; exact Int.cast_natCast _
  simp only [Units.val_mk0]
  rw [hval]
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hm : (0 : ℝ) ≤ (multiplicity p n : ℝ) := Nat.cast_nonneg _
  have hmul : 0 ≤ (multiplicity p n : ℝ) * Real.log (p : ℝ) := mul_nonneg hm hlog
  linarith

/-- Prime support of `natToRatUnit hn` equals `n.primeFactors`. -/
@[unconditional]
theorem ratPrimeSupport_natToRatUnit {n : ℕ} (hn : n ≠ 0) :
    ratPrimeSupport (natToRatUnit hn) = n.primeFactors := by
  unfold ratPrimeSupport ratSupportNat natToRatUnit
  simp [Rat.num_natCast, Rat.den_natCast]

/-- Specialised `{1, 2}` placewise-minimum witness on the two-place set `{∞, 2}`. -/
@[unconditional]
theorem pair_one_two_singleton_min_neg :
    let q2 : ℚˣ := natToRatUnit (by norm_num : (2 : ℕ) ≠ 0)
    min (archLogNorm 1) (archLogNorm q2) + min (padicLogNorm 2 1) (padicLogNorm 2 q2) =
      -Real.log 2 := by
  intro q2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harch : archLogNorm q2 = Real.log 2 := by
    simpa using archLogNorm_natToRatUnit (by norm_num : (2 : ℕ) ≠ 0)
  have hpadic_nonpos : padicLogNorm 2 q2 ≤ 0 :=
    padicLogNorm_natToRatUnit_nonpos (by norm_num : (2 : ℕ) ≠ 0) Nat.prime_two
  have hsub : ratPrimeSupport q2 ⊆ ({2} : Finset ℕ) := by
    rw [ratPrimeSupport_natToRatUnit (by norm_num : (2 : ℕ) ≠ 0)]
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    simp [(Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).mp hp.2.1]
  have hpf := scalar_product_formula q2 {2} (by simp [Nat.prime_two]) hsub
  simp only [Finset.sum_singleton, harch] at hpf
  rw [archLogNorm_one, harch, min_eq_left hlog2.le, padicLogNorm_one,
    min_eq_right hpadic_nonpos]
  linarith

/-- The rational unit representing `2`. -/
def twoUnit : ℚˣ :=
  Units.mk0 (2 : ℚ) (by norm_num)

/--
**Proved:** (Omitted-Prime Negative Control) At `q = 2` with the empty prime set `S = ∅`, the
truncated log-norm sum equals `Real.log 2`, which is nonzero.

**Intuition:** Dropping even a single prime dividing `q` breaks the scalar product formula.
-/
@[unconditional]
theorem omitted_prime_negative_control :
    archLogNorm twoUnit + ∑ p ∈ (∅ : Finset ℕ), padicLogNorm p twoUnit = Real.log 2 ∧
      archLogNorm twoUnit + ∑ p ∈ (∅ : Finset ℕ), padicLogNorm p twoUnit ≠ 0 := by
  have hval : archLogNorm twoUnit + ∑ p ∈ (∅ : Finset ℕ), padicLogNorm p twoUnit = Real.log 2 := by
    simp [archLogNorm, twoUnit]
  refine ⟨hval, ?_⟩
  rw [hval]
  exact ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-! ## Part 2: Abstract All-Places Gram Height Lower Bound
-/

/--
**Proved:** (All-Places Gram Height Lower Bound) For any `G_inf : ℚˣ`, finite prime set `S`
covering `ratPrimeSupport G_inf`, `k ≥ 0`, and `∀ p ∈ S, padicLogNorm p G_inf ≤ 2 * e p + k * g p`
with `∑ p ∈ S, e p ≤ δ` and `∑ p ∈ S, g p ≤ g_tot`, `-2 * δ - k * g_tot ≤ archLogNorm G_inf`.

**Intuition:** Converts finite-prime recombination bounds directly into a global archimedean lower
bound via `scalar_product_formula`.
-/
@[unconditional]
theorem gram_height_lower_bound (G_inf : ℚˣ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport G_inf ⊆ S)
    (e g : ℕ → ℝ) (k δ g_tot : ℝ) (hk : 0 ≤ k)
    (hloc : ∀ p ∈ S, padicLogNorm p G_inf ≤ 2 * e p + k * g p)
    (he : ∑ p ∈ S, e p ≤ δ) (hg : ∑ p ∈ S, g p ≤ g_tot) :
    -2 * δ - k * g_tot ≤ archLogNorm G_inf := by
  have hpf := scalar_product_formula G_inf S hprime hsub
  have hsum_le : ∑ p ∈ S, padicLogNorm p G_inf ≤ 2 * (∑ p ∈ S, e p) + k * (∑ p ∈ S, g p) := by
    calc ∑ p ∈ S, padicLogNorm p G_inf
        ≤ ∑ p ∈ S, (2 * e p + k * g p) := Finset.sum_le_sum hloc
      _ = 2 * (∑ p ∈ S, e p) + k * (∑ p ∈ S, g p) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left hg hk]

/--
**Proved:** (Ratio Form Against Reference Gram) Under the hypotheses of
`gram_height_lower_bound`, for any reference `G_o : ℚˣ` with `archLogNorm G_o ≤ α`,
`-α - 2 * δ - k * g_tot ≤ archLogNorm (G_inf * G_o⁻¹) = archLogNorm G_inf - archLogNorm G_o`.

**Intuition:** Adds the reference ceiling `α = log |G_o|` to control the relative volume
`det G_inf / det G_o`.
-/
@[unconditional]
theorem gram_height_ratio_lower_bound (G_inf G_o : ℚˣ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport G_inf ⊆ S)
    (e g : ℕ → ℝ) (k δ g_tot α : ℝ) (hk : 0 ≤ k)
    (hloc : ∀ p ∈ S, padicLogNorm p G_inf ≤ 2 * e p + k * g p)
    (he : ∑ p ∈ S, e p ≤ δ) (hg : ∑ p ∈ S, g p ≤ g_tot) (hGo : archLogNorm G_o ≤ α) :
    -α - 2 * δ - k * g_tot ≤ archLogNorm (G_inf * G_o⁻¹) ∧
    archLogNorm (G_inf * G_o⁻¹) = archLogNorm G_inf - archLogNorm G_o := by
  have hlb := gram_height_lower_bound G_inf S hprime hsub e g k δ g_tot hk hloc he hg
  have hinv : archLogNorm G_o⁻¹ = -archLogNorm G_o := by
    have h1 := archLogNorm_mul G_o G_o⁻¹
    rw [mul_inv_cancel, archLogNorm_one] at h1; linarith
  have hratio : archLogNorm (G_inf * G_o⁻¹) = archLogNorm G_inf - archLogNorm G_o := by
    rw [archLogNorm_mul, hinv]; ring
  exact ⟨by linarith, hratio⟩

/-- Recombination determinant identity `det (mᵀ * G * m) = det m ^ 2 * det G`. -/
@[unconditional]
theorem recomb_gram_det {r : ℕ} (G m : Matrix (Fin r) (Fin r) ℚ) :
    (mᵀ * G * m).det = m.det ^ 2 * G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/--
**Proved:** (Local Recombination Bound) If `M_det = m_det ^ 2 * G_det` is `p`-integral
(`padicLogNorm p M_det ≤ 0`) and `k * padicLogNorm p γ - e_p ≤ padicLogNorm p m_det`, then
`padicLogNorm p G_det ≤ 2 * e_p + 2 * k * (-padicLogNorm p γ)`.

**Intuition:** Clearing denominators converts a lower bound on the recombination determinant into
the local finite-prime input required by `gram_height_lower_bound`.
-/
@[unconditional]
theorem local_recomb_padicLogNorm_bound {p : ℕ} (hp : p.Prime) (G_det m_det M_det γ : ℚˣ)
    (hdet : (M_det : ℚ) = (m_det : ℚ) ^ 2 * (G_det : ℚ)) (hint : padicLogNorm p M_det ≤ 0)
    (e_p k : ℝ) (hrecomb : k * padicLogNorm p γ - e_p ≤ padicLogNorm p m_det) :
    padicLogNorm p G_det ≤ 2 * e_p + 2 * k * (-padicLogNorm p γ) := by
  have hM : M_det = m_det * m_det * G_det := by
    apply Units.ext; push_cast; simpa [sq] using hdet
  have hadd : padicLogNorm p M_det =
      padicLogNorm p m_det + padicLogNorm p m_det + padicLogNorm p G_det := by
    rw [hM, padicLogNorm_mul hp, padicLogNorm_mul hp]
  linarith

/--
**Proved:** (Denominator-Prime-Drop Negative Control) Dropping any prime `p₀ ∈ S` with
`0 < padicLogNorm p₀ G_inf` strictly breaks the lower bound:
`archLogNorm G_inf < -∑ p ∈ S.erase p₀, padicLogNorm p G_inf`.

**Intuition:** Omitting a denominator prime creates spurious positive slack and invalidates the
product-formula lower bound.
-/
@[unconditional]
theorem drop_denom_prime_breaks_lower_bound (G_inf : ℚˣ) (S : Finset ℕ) (p₀ : ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport G_inf ⊆ S)
    (hp₀ : p₀ ∈ S) (hdenom : 0 < padicLogNorm p₀ G_inf) :
    archLogNorm G_inf < -∑ p ∈ S.erase p₀, padicLogNorm p G_inf := by
  linarith [scalar_product_formula G_inf S hprime hsub,
    Finset.add_sum_erase S (fun p => padicLogNorm p G_inf) hp₀]

/-- Concrete negative control on `G_inf = 1 / 2` paired with `pair_one_two_singleton_min_neg`. -/
@[unconditional]
theorem half_drop_prime_two_neg_control :
    let q2 : ℚˣ := natToRatUnit (by norm_num : (2 : ℕ) ≠ 0)
    archLogNorm q2⁻¹ = -Real.log 2 ∧ 0 < padicLogNorm 2 q2⁻¹ ∧
    archLogNorm q2⁻¹ < -∑ p ∈ (({2} : Finset ℕ).erase 2), padicLogNorm p q2⁻¹ ∧
    min (archLogNorm 1) (archLogNorm q2) + min (padicLogNorm 2 1) (padicLogNorm 2 q2) =
      archLogNorm q2⁻¹ := by
  intro q2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_arch : archLogNorm q2⁻¹ = -Real.log 2 := by
    have h1 := archLogNorm_mul q2 q2⁻¹
    rw [mul_inv_cancel, archLogNorm_one, archLogNorm_natToRatUnit (by norm_num : (2 : ℕ) ≠ 0)] at h1
    norm_num at h1; linarith
  have hsub : ratPrimeSupport q2⁻¹ ⊆ ({2} : Finset ℕ) := by
    intro p hp
    have hnum : ((q2⁻¹ : ℚˣ) : ℚ).num.natAbs = 1 := by
      rw [Units.val_inv_eq_inv_val, show (q2 : ℚ) = 2 by simp [q2, natToRatUnit]]; norm_num
    have hden : ((q2⁻¹ : ℚˣ) : ℚ).den = 2 := by
      rw [Units.val_inv_eq_inv_val, show (q2 : ℚ) = 2 by simp [q2, natToRatUnit]]; norm_num
    have hp2 : p ∈ (2 : ℕ).primeFactors := by
      unfold ratPrimeSupport ratSupportNat at hp
      rw [hnum, hden, one_mul] at hp; exact hp
    rw [Nat.mem_primeFactors] at hp2
    simp [(Nat.prime_dvd_prime_iff_eq hp2.1 Nat.prime_two).mp hp2.2.1]
  have hpf := scalar_product_formula q2⁻¹ {2} (by simp [Nat.prime_two]) hsub
  simp only [Finset.sum_singleton] at hpf
  refine ⟨hinv_arch, by linarith, ?_, by linarith [pair_one_two_singleton_min_neg]⟩
  simp only [Finset.erase_singleton, Finset.sum_empty, neg_zero]; linarith

/-! ## Part 3: All-Places Anti-Collapse Lower Bound and `n = 2` Cauchy–Blaschke Witness
-/

/--
**Proved:** (All-Places Anti-Collapse Lower Bound) If `q : ℚˣ` has prime support contained in a
finite prime set `S` and satisfies `-(e p : ℤ) ≤ padicValRat p q` for all `p ∈ S`, then
`∏ p ∈ S, (p : ℝ) ^ (-(e p : ℤ)) ≤ |q|`.

**Intuition:** Bounding the finite-place denominators prevents the archimedean magnitude from
collapsing arbitrarily close to zero.
-/
@[unconditional]
theorem arch_abs_ge_prod_pow_neg (q : ℚˣ) (S : Finset ℕ) (e : ℕ → ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport q ⊆ S)
    (hval : ∀ p ∈ S, -(e p : ℤ) ≤ padicValRat p (q : ℚ)) :
    ∏ p ∈ S, (p : ℝ) ^ (-(e p : ℤ)) ≤ |((q : ℚ) : ℝ)| := by
  have hprod_eq := scalar_product_formula_mul q S hprime hsub
  have hq_nonneg : 0 ≤ |((q : ℚ) : ℝ)| := abs_nonneg _
  have hterm_le : ∀ p ∈ S,
      (p : ℝ) ^ (-(padicValRat p (q : ℚ))) ≤ (p : ℝ) ^ ((e p : ℤ)) := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprime p hp).one_le
    have hexp_le : -(padicValRat p (q : ℚ)) ≤ (e p : ℤ) := by linarith [hval p hp]
    exact zpow_le_zpow_right₀ hp1 hexp_le
  have hterm_nonneg : ∀ p ∈ S, 0 ≤ (p : ℝ) ^ (-(padicValRat p (q : ℚ))) := by
    intro p _
    exact zpow_nonneg (by positivity) _
  have hprod_le :
      ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (q : ℚ))) ≤ ∏ p ∈ S, (p : ℝ) ^ ((e p : ℤ)) := by
    have aux : ∀ T : Finset ℕ, T ⊆ S →
        ∏ p ∈ T, (p : ℝ) ^ (-(padicValRat p (q : ℚ))) ≤ ∏ p ∈ T, (p : ℝ) ^ ((e p : ℤ)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a T ha ih =>
        intro hT
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have haS : a ∈ S := hT (Finset.mem_insert_self a T)
        have hTS : T ⊆ S := Finset.Subset.trans (Finset.subset_insert a T) hT
        exact mul_le_mul (hterm_le a haS) (ih hTS)
          (Finset.prod_nonneg fun p hp => hterm_nonneg p (hTS hp))
          (le_trans (hterm_nonneg a haS) (hterm_le a haS))
    exact aux S (Finset.Subset.refl S)
  have hmul_le : 1 ≤ |((q : ℚ) : ℝ)| * ∏ p ∈ S, (p : ℝ) ^ ((e p : ℤ)) := by
    calc
      (1 : ℝ) = |((q : ℚ) : ℝ)| * ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (q : ℚ))) := hprod_eq.symm
      _ ≤ |((q : ℚ) : ℝ)| * ∏ p ∈ S, (p : ℝ) ^ ((e p : ℤ)) :=
        mul_le_mul_of_nonneg_left hprod_le hq_nonneg
  have hinv_pos : 0 ≤ ∏ p ∈ S, (p : ℝ) ^ (-(e p : ℤ)) :=
    Finset.prod_nonneg fun p _ => zpow_nonneg (by positivity) _
  have hcancel :
      (∏ p ∈ S, (p : ℝ) ^ ((e p : ℤ))) * (∏ p ∈ S, (p : ℝ) ^ (-(e p : ℤ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hprime p hp).ne_zero
    rw [← zpow_add₀ hp_ne, add_neg_cancel, zpow_zero]
  calc
    ∏ p ∈ S, (p : ℝ) ^ (-(e p : ℤ))
        = 1 * ∏ p ∈ S, (p : ℝ) ^ (-(e p : ℤ)) := (one_mul _).symm
    _ ≤ (|((q : ℚ) : ℝ)| * ∏ p ∈ S, (p : ℝ) ^ ((e p : ℤ))) *
          ∏ p ∈ S, (p : ℝ) ^ (-(e p : ℤ)) := mul_le_mul_of_nonneg_right hmul_le hinv_pos
    _ = |((q : ℚ) : ℝ)| *
          ((∏ p ∈ S, (p : ℝ) ^ ((e p : ℤ))) * ∏ p ∈ S, (p : ℝ) ^ (-(e p : ℤ))) := by ring
    _ = |((q : ℚ) : ℝ)| := by rw [hcancel, mul_one]

/--
**Proved:** (Integral Specialisation) If every prime in `S ⊇ ratPrimeSupport q` satisfies
`0 ≤ padicValRat p q`, then `1 ≤ |q|`.

**Intuition:** A nonzero integer has archimedean magnitude at least `1`.
-/
@[unconditional]
theorem arch_abs_ge_one_of_nonneg_padicVal (q : ℚˣ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport q ⊆ S)
    (hval : ∀ p ∈ S, 0 ≤ padicValRat p (q : ℚ)) :
    1 ≤ |((q : ℚ) : ℝ)| := by
  have h := arch_abs_ge_prod_pow_neg q S (fun _ => 0) hprime hsub (by simpa using hval)
  simpa using h

/-- Rational `2 × 2` Szegő–Cauchy matrix with entries `(1 - a_i a_j)⁻¹`. -/
def szegoMatrix2Q (a0 a1 : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![(1 - a0 ^ 2)⁻¹, (1 - a0 * a1)⁻¹],
              ![(1 - a0 * a1)⁻¹, (1 - a1 ^ 2)⁻¹]]

/-- Closed-form rational `2 × 2` Cauchy–Blaschke discriminant. -/
def szegoDet2Q (a0 a1 : ℚ) : ℚ :=
  (a0 - a1) ^ 2 / ((1 - a0 ^ 2) * (1 - a1 ^ 2) * (1 - a0 * a1) ^ 2)

/-- For `|a0| < 1` and `|a1| < 1`, the determinant of `szegoMatrix2Q a0 a1` equals `szegoDet2Q`. -/
@[unconditional]
theorem szegoMatrix2Q_det_eq {a0 a1 : ℚ} (h0 : |a0| < 1) (h1 : |a1| < 1) :
    (szegoMatrix2Q a0 a1).det = szegoDet2Q a0 a1 := by
  have h0b := abs_lt.mp h0
  have h1b := abs_lt.mp h1
  have hd0 : 1 - a0 ^ 2 ≠ 0 := by nlinarith
  have hd1 : 1 - a1 ^ 2 ≠ 0 := by nlinarith
  have hd01 : 1 - a0 * a1 ≠ 0 := by nlinarith
  rw [Matrix.det_fin_two]
  simp only [szegoMatrix2Q, szegoDet2Q, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hd0, hd1, hd01]
  ring

/-- For distinct `a0, a1 ∈ (-1, 1)`, the rational Cauchy–Blaschke discriminant is strictly positive. -/
@[unconditional]
theorem szegoDet2Q_pos {a0 a1 : ℚ} (hne : a0 ≠ a1) (h0 : |a0| < 1) (h1 : |a1| < 1) :
    0 < szegoDet2Q a0 a1 := by
  have h0b := abs_lt.mp h0
  have h1b := abs_lt.mp h1
  have hnum : 0 < (a0 - a1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hd0 : 0 < 1 - a0 ^ 2 := by nlinarith
  have hd1 : 0 < 1 - a1 ^ 2 := by nlinarith
  have hd01 : 0 < 1 - a0 * a1 := by nlinarith
  unfold szegoDet2Q
  positivity

/--
**Proved:** Clearing a common denominator `d > 0` for `a0 = m0 / d`, `a1 = m1 / d` with
`|m0|, |m1| < d` expresses `szegoDet2Q (m0 / d) (m1 / d)` exactly with numerator factor `d ^ 6`.

**Intuition:** Clearing `d ^ (-2)` from each of `(1 - a0^2)` and `(1 - a1^2)` and `d ^ (-4)` from
`(1 - a0 a1)^2` against `d ^ (-2)` in `(a0 - a1)^2` yields the net factor `d ^ 6`.
-/
@[unconditional]
theorem szegoDet2Q_div_eq {m0 m1 : ℤ} {d : ℕ} (hd : 0 < d)
    (h0 : m0.natAbs < d) (h1 : m1.natAbs < d) :
    szegoDet2Q ((m0 : ℚ) / (d : ℚ)) ((m1 : ℚ) / (d : ℚ)) =
      ((d : ℚ) ^ 6 * ((m0 : ℚ) - (m1 : ℚ)) ^ 2) /
        (((d : ℚ) ^ 2 - (m0 : ℚ) ^ 2) * ((d : ℚ) ^ 2 - (m1 : ℚ) ^ 2) *
          ((d : ℚ) ^ 2 - (m0 : ℚ) * (m1 : ℚ)) ^ 2) := by
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hm0 : |(m0 : ℚ)| < (d : ℚ) := by
    have : (m0.natAbs : ℚ) < (d : ℚ) := by exact_mod_cast h0
    simpa [Int.cast_abs] using this
  have hm1 : |(m1 : ℚ)| < (d : ℚ) := by
    have : (m1.natAbs : ℚ) < (d : ℚ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using this
  have hm0b := abs_lt.mp hm0
  have hm1b := abs_lt.mp hm1
  have hden0 : (d : ℚ) ^ 2 - (m0 : ℚ) ^ 2 ≠ 0 := by nlinarith
  have hden1 : (d : ℚ) ^ 2 - (m1 : ℚ) ^ 2 ≠ 0 := by nlinarith
  have hden01 : (d : ℚ) ^ 2 - (m0 : ℚ) * (m1 : ℚ) ≠ 0 := by nlinarith
  have hd_ne : (d : ℚ) ≠ 0 := ne_of_gt hdQ
  have ha0 : 1 - ((m0 : ℚ) / (d : ℚ)) ^ 2 ≠ 0 := by
    intro h; apply hden0; field_simp [hd_ne] at h; linarith
  have ha1 : 1 - ((m1 : ℚ) / (d : ℚ)) ^ 2 ≠ 0 := by
    intro h; apply hden1; field_simp [hd_ne] at h; linarith
  have ha01 : 1 - ((m0 : ℚ) / (d : ℚ)) * ((m1 : ℚ) / (d : ℚ)) ≠ 0 := by
    intro h; apply hden01; field_simp [hd_ne] at h; linarith
  unfold szegoDet2Q
  field_simp [hd_ne, hden0, hden1, hden01, ha0, ha1, ha01]

/--
**Proved:** For distinct integers `m0 ≠ m1` with `m0.natAbs < d` and `m1.natAbs < d` (`d > 0`),
the rational Cauchy–Blaschke discriminant satisfies the explicit denominator-bounded lower bound
`1 / (d ^ 2 * (d ^ 2 - m0 ^ 2) * (d ^ 2 - m1 ^ 2)) ≤ szegoDet2Q (m0 / d) (m1 / d)`.

**Intuition:** Because distinct integers differ by at least `1` and `d^2 - m0 m1 < 2 d^2`, the
cleared-denominator exact formula yields an explicit positive floor in terms of `d`.
-/
@[unconditional]
theorem szegoDet2Q_div_lower_bound {m0 m1 : ℤ} {d : ℕ} (hne : m0 ≠ m1) (hd : 0 < d)
    (h0 : m0.natAbs < d) (h1 : m1.natAbs < d) :
    (1 : ℚ) / ((d : ℚ) ^ 2 * ((d : ℚ) ^ 2 - (m0 : ℚ) ^ 2) * ((d : ℚ) ^ 2 - (m1 : ℚ) ^ 2)) ≤
      szegoDet2Q ((m0 : ℚ) / (d : ℚ)) ((m1 : ℚ) / (d : ℚ)) := by
  rw [szegoDet2Q_div_eq hd h0 h1]
  have hd2 : 2 ≤ d := by
    by_contra h
    have hd1 : d = 1 := by omega
    subst hd1
    have : m0 = 0 := Int.natAbs_eq_zero.mp (by omega)
    have : m1 = 0 := Int.natAbs_eq_zero.mp (by omega)
    exact hne (by omega)
  have hdQ : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd2
  have hm0 : |(m0 : ℚ)| < (d : ℚ) := by
    have : (m0.natAbs : ℚ) < (d : ℚ) := by exact_mod_cast h0
    simpa [Int.cast_abs] using this
  have hm1 : |(m1 : ℚ)| < (d : ℚ) := by
    have : (m1.natAbs : ℚ) < (d : ℚ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using this
  have hm0b := abs_lt.mp hm0
  have hm1b := abs_lt.mp hm1
  have hden0 : 0 < (d : ℚ) ^ 2 - (m0 : ℚ) ^ 2 := by nlinarith
  have hden1 : 0 < (d : ℚ) ^ 2 - (m1 : ℚ) ^ 2 := by nlinarith
  have hden01_pos : 0 < (d : ℚ) ^ 2 - (m0 : ℚ) * (m1 : ℚ) := by nlinarith
  have hden01_upper : (d : ℚ) ^ 2 - (m0 : ℚ) * (m1 : ℚ) < 2 * (d : ℚ) ^ 2 := by nlinarith
  have hdiff_ge_one : (1 : ℚ) ≤ ((m0 : ℚ) - (m1 : ℚ)) ^ 2 := by
    have hZ : (1 : ℤ) ≤ (m0 - m1) ^ 2 := by
      have habs : 1 ≤ |m0 - m1| := Int.one_le_abs (sub_ne_zero.mpr hne)
      nlinarith [sq_abs (m0 - m1)]
    exact_mod_cast hZ
  have hsq_upper : ((d : ℚ) ^ 2 - (m0 : ℚ) * (m1 : ℚ)) ^ 2 ≤ 4 * (d : ℚ) ^ 4 := by nlinarith
  have hlhs_pos : 0 < (d : ℚ) ^ 2 * ((d : ℚ) ^ 2 - (m0 : ℚ) ^ 2) * ((d : ℚ) ^ 2 - (m1 : ℚ) ^ 2) := by
    positivity
  have hrhs_pos : 0 < ((d : ℚ) ^ 2 - (m0 : ℚ) ^ 2) * ((d : ℚ) ^ 2 - (m1 : ℚ) ^ 2) *
      ((d : ℚ) ^ 2 - (m0 : ℚ) * (m1 : ℚ)) ^ 2 := by positivity
  rw [div_le_div_iff₀ hlhs_pos hrhs_pos]
  have hkey : ((d : ℚ) ^ 2 - (m0 : ℚ) * (m1 : ℚ)) ^ 2 ≤ (d : ℚ) ^ 8 * ((m0 : ℚ) - (m1 : ℚ)) ^ 2 := by
    have hd2sq : (4 : ℚ) ≤ (d : ℚ) ^ 2 := by nlinarith
    have hd4 : (4 : ℚ) ≤ (d : ℚ) ^ 4 := by nlinarith
    have hd8 : 4 * (d : ℚ) ^ 4 ≤ (d : ℚ) ^ 8 := by nlinarith
    calc
      ((d : ℚ) ^ 2 - (m0 : ℚ) * (m1 : ℚ)) ^ 2 ≤ 4 * (d : ℚ) ^ 4 := hsq_upper
      _ ≤ (d : ℚ) ^ 8 := hd8
      _ = (d : ℚ) ^ 8 * 1 := (mul_one _).symm
      _ ≤ (d : ℚ) ^ 8 * ((m0 : ℚ) - (m1 : ℚ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hdiff_ge_one (by positivity)
  have hpos_factor : 0 < ((d : ℚ) ^ 2 - (m0 : ℚ) ^ 2) * ((d : ℚ) ^ 2 - (m1 : ℚ) ^ 2) := by positivity
  have := mul_le_mul_of_nonneg_left hkey (le_of_lt hpos_factor)
  linarith

/-! ## Part 4: Ambient-vs.-Restricted Gram Degeneracy and Sharp `240` Law
-/

/--
**Proved:** Every prime `p > 5` satisfies `240 ∣ (p ^ 4 - 1)` (elementary proof via congruences
modulo `16`, `3`, and `5`).

**Intuition:** Every unit in `(ℤ/240ℤ)ˣ` has order dividing `4`, so `240` divides `p ^ 4 - 1`
uniformly across all primes `p > 5`.
-/
@[unconditional]
theorem dvd_240_pow_four_sub_one {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    240 ∣ (p ^ 4 - 1) := by
  have hp_ge : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp.pos
  have hZ : (240 : ℤ) ∣ ((p : ℤ) ^ 4 - 1) := by
    have h16 : (16 : ℤ) ∣ ((p : ℤ) ^ 4 - 1) := by
      have hodd : p % 2 = 1 := by
        have := hp.eq_one_or_self_of_dvd 2
        by_contra h
        have h2 : 2 ∣ p := by omega
        rcases this h2 with h' | h' <;> omega
      set k : ℤ := ((p / 2 : ℕ) : ℤ)
      have hp_eq : (p : ℤ) = 2 * k + 1 := by dsimp only [k]; omega
      have hk_even : (2 : ℤ) ∣ k * (k + 1) := by
        rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (2 * m + 1), by rw [hm]; ring⟩
        · exact ⟨(2 * m + 1) * (m + 1), by rw [hm]; ring⟩
      rcases hk_even with ⟨t, ht⟩
      refine ⟨t * (2 * k ^ 2 + 2 * k + 1), ?_⟩
      rw [hp_eq]
      calc
        (2 * k + 1) ^ 4 - 1 = 8 * (k * (k + 1)) * (2 * k ^ 2 + 2 * k + 1) := by ring
        _ = 8 * (2 * t) * (2 * k ^ 2 + 2 * k + 1) := by rw [ht]
        _ = 16 * (t * (2 * k ^ 2 + 2 * k + 1)) := by ring
    have h3 : (3 : ℤ) ∣ ((p : ℤ) ^ 4 - 1) := by
      have hnd : ¬ 3 ∣ p := fun h => by
        rcases hp.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
      have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hmod with hr | hr <;> (
        set k : ℤ := ((p / 3 : ℕ) : ℤ)
        have hp_eq : (p : ℤ) = 3 * k + (p % 3 : ℕ) := by dsimp only [k]; omega
        rw [hr] at hp_eq
        norm_num at hp_eq
        rw [hp_eq])
      · exact ⟨27 * k ^ 4 + 36 * k ^ 3 + 18 * k ^ 2 + 4 * k, by ring⟩
      · exact ⟨27 * k ^ 4 + 72 * k ^ 3 + 72 * k ^ 2 + 32 * k + 5, by ring⟩
    have h5d : (5 : ℤ) ∣ ((p : ℤ) ^ 4 - 1) := by
      have hnd : ¬ 5 ∣ p := fun h => by
        rcases hp.eq_one_or_self_of_dvd 5 h with h' | h' <;> omega
      have hmod : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
      rcases hmod with hr | hr | hr | hr <;> (
        set k : ℤ := ((p / 5 : ℕ) : ℤ)
        have hp_eq : (p : ℤ) = 5 * k + (p % 5 : ℕ) := by dsimp only [k]; omega
        rw [hr] at hp_eq
        norm_num at hp_eq
        rw [hp_eq])
      · exact ⟨125 * k ^ 4 + 100 * k ^ 3 + 30 * k ^ 2 + 4 * k, by ring⟩
      · exact ⟨125 * k ^ 4 + 200 * k ^ 3 + 120 * k ^ 2 + 32 * k + 3, by ring⟩
      · exact ⟨125 * k ^ 4 + 300 * k ^ 3 + 270 * k ^ 2 + 108 * k + 16, by ring⟩
      · exact ⟨125 * k ^ 4 + 400 * k ^ 3 + 480 * k ^ 2 + 256 * k + 51, by ring⟩
    have h48 : (48 : ℤ) ∣ ((p : ℤ) ^ 4 - 1) := by
      have hc : IsCoprime (16 : ℤ) 3 := ⟨1, -5, by norm_num⟩
      simpa using hc.mul_dvd h16 h3
    have hc2 : IsCoprime (48 : ℤ) 5 := ⟨2, -19, by norm_num⟩
    simpa using hc2.mul_dvd h48 h5d
  have hcast : (((p ^ 4 - 1 : ℕ) : ℤ)) = (p : ℤ) ^ 4 - 1 := by
    rw [Int.ofNat_sub hp_ge]
    push_cast
    rfl
  rw [← hcast] at hZ
  exact Int.ofNat_dvd.mp hZ

/--
**Proved:** (Sharpness of `240`) `Nat.gcd (7 ^ 4 - 1) (11 ^ 4 - 1) = 240`.

**Intuition:** No integer strictly larger than `240` divides `p ^ 4 - 1` for all primes `p > 5`.
-/
@[unconditional]
theorem gcd_7_11_pow_four_sub_one : Nat.gcd (7 ^ 4 - 1) (11 ^ 4 - 1) = 240 := by
  norm_num

/-- The `2 × 2` symmetric Toeplitz–Gram matrix over any commutative ring `R`. -/
def H1R {R : Type*} [CommRing R] (q : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![q, 1], ![1, q]]

/-- The `2 × 2` integer Toeplitz–Gram matrix `H1 q`. -/
def H1 (q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  H1R q

/-- Left unimodular factor reducing `H1 q` to its Smith normal form over `ℤ`. -/
def U1 (q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![0, 1], ![-1, q]]

/-- Right unimodular factor reducing `H1 q` to its Smith normal form over `ℤ`. -/
def V1 (q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![1, -q], ![0, 1]]

/-- Determinant of `H1R q` over any commutative ring `R`. -/
@[unconditional]
theorem H1R_det {R : Type*} [CommRing R] (q : R) : (H1R q).det = q ^ 2 - 1 := by
  rw [Matrix.det_fin_two]
  simp only [H1R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/--
**Proved:** Explicit unimodular Smith reduction of `H1 q` over `ℤ`:
`det (U1 q) = 1`, `det (V1 q) = 1`, `det (H1 q) = q ^ 2 - 1`, and
`U1 q * H1 q * V1 q = Matrix.diagonal ![1, q ^ 2 - 1]`.

**Intuition:** `H1 q` has exact invariant factors `(1, q ^ 2 - 1)` uniformly over `ℤ[q]`.
-/
@[unconditional]
theorem H1_smith_reduction (q : ℤ) :
    (H1 q).det = q ^ 2 - 1 ∧
      (U1 q).det = 1 ∧
      (V1 q).det = 1 ∧
      U1 q * H1 q * V1 q = Matrix.diagonal ![1, q ^ 2 - 1] := by
  refine ⟨H1R_det q, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [U1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [Matrix.det_fin_two]
    simp only [V1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U1, H1, H1R, V1, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- The `3 × 3` symmetric Toeplitz–Gram matrix `H2 q` over `ℤ`. -/
def H2 (q : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![q ^ 2, q, 1],
              ![q, q ^ 2, q],
              ![1, q, q ^ 2]]

/-- Left unimodular factor reducing `H2 q` to its Smith normal form over `ℤ`. -/
def U2 (q : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, 0, 1],
              ![-1, 0, q ^ 2],
              ![-q, 1, q ^ 3 - q]]

/-- Right unimodular factor reducing `H2 q` to its Smith normal form over `ℤ`. -/
def V2 (q : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, 0, -q],
              ![0, -q, q ^ 2 + 1],
              ![0, 1, -q]]

/--
**Proved:** Explicit unimodular Smith reduction of `H2 q` over `ℤ`:
`det (U2 q) = -1`, `det (V2 q) = -1`, `det (H2 q) = q ^ 2 * (q ^ 2 - 1) ^ 2`, and
`U2 q * H2 q * V2 q = Matrix.diagonal ![1, q ^ 2 - 1, q ^ 2 * (q ^ 2 - 1)]`.

**Intuition:** `H2 q` has exact invariant factors `(1, q ^ 2 - 1, q ^ 2 (q ^ 2 - 1))` uniformly
over `ℤ[q]`.
-/
@[unconditional]
theorem H2_smith_reduction (q : ℤ) :
    (H2 q).det = q ^ 2 * (q ^ 2 - 1) ^ 2 ∧
      (U2 q).det = -1 ∧
      (V2 q).det = -1 ∧
      U2 q * H2 q * V2 q = Matrix.diagonal ![1, q ^ 2 - 1, q ^ 2 * (q ^ 2 - 1)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp only [H2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · rw [Matrix.det_fin_three]
    simp only [U2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · rw [Matrix.det_fin_three]
    simp only [V2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [U2, H2, V2, Matrix.of_apply, Matrix.diagonal_apply, Fin.isValue, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.reduceEq] <;> ring

/--
**Proved:** For every prime `p > 5` and every modulus `ℓ ∈ {2, 3, 5}`, `H1R ((p : ZMod ℓ) ^ 2)`
has determinant `0`, and the nonzero vector `![1, -(p : ZMod ℓ) ^ 2]` lies in its kernel.

**Intuition:** Because `240 ∣ p ^ 4 - 1` and `2, 3, 5 ∣ 240`, the compressed Gram matrix
collapses in rank modulo every prime factor of `240`.
-/
@[unconditional]
theorem H1_mod_collapse {p ℓ : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hℓ : ℓ ∈ ({2, 3, 5} : Finset ℕ)) :
    (H1R ((p : ZMod ℓ) ^ 2)).det = 0 ∧
      (![(1 : ZMod ℓ), -((p : ZMod ℓ) ^ 2)] : Fin 2 → ZMod ℓ) ≠ 0 ∧
      (H1R ((p : ZMod ℓ) ^ 2)).mulVec ![(1 : ZMod ℓ), -((p : ZMod ℓ) ^ 2)] = 0 := by
  have hdvd240 : 240 ∣ (p ^ 4 - 1) := dvd_240_pow_four_sub_one hp h5
  have hℓ_dvd : ℓ ∣ (p ^ 4 - 1) := by
    have hℓ240 : ℓ ∣ 240 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl | rfl <;> norm_num
    exact dvd_trans hℓ240 hdvd240
  have hp_ge : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp.pos
  have hzero : ((p : ZMod ℓ) ^ 2) ^ 2 - 1 = 0 := by
    have hnat : ((p ^ 4 - 1 : ℕ) : ZMod ℓ) = 0 :=
      (ZMod.natCast_eq_zero_iff (p ^ 4 - 1) ℓ).mpr hℓ_dvd
    have hcast : ((p ^ 4 - 1 : ℕ) : ZMod ℓ) = (p : ZMod ℓ) ^ 4 - 1 := by
      rw [Nat.cast_sub hp_ge]
      push_cast
      rfl
    rw [hcast] at hnat
    linear_combination hnat
  have hne : (![(1 : ZMod ℓ), -((p : ZMod ℓ) ^ 2)] : Fin 2 → ZMod ℓ) ≠ 0 := by
    have : Fact (1 < ℓ) := ⟨by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl | rfl <;> norm_num⟩
    intro h
    have h0 := congrFun h 0
    simp at h0
  refine ⟨by rw [H1R_det, hzero], hne, ?_⟩
  ext i
  fin_cases i
  · simp [H1R, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [H1R, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination -hzero

/--
**Proved:** (Non-Degeneracy Control) Modulo `7`, `H1R ((11 : ZMod 7) ^ 2)` is invertible with
nonzero determinant.

**Intuition:** Rank collapse occurs at the forced divisors `2, 3, 5` of `240`, not at arbitrary
primes like `7`.
-/
@[unconditional]
theorem H1_mod_seven_nondegenerate : (H1R ((11 : ZMod 7) ^ 2)).det ≠ 0 := by
  rw [H1R_det]
  decide

/--
**Proved:** (Ambient Identity-Minor Contrast) Over every commutative ring `R`, the ambient
`2 × 2` identity minor `1 : Matrix (Fin 2) (Fin 2) R` has determinant `1` and trivial kernel.

**Intuition:** The modulo-`{2, 3, 5}` kernel of `H1 (p ^ 2)` is an artefact of Gram compression
rather than a degeneracy of the ambient identity minor.
-/
@[unconditional]
theorem ambient_identity_minor_nondegenerate (R : Type*) [CommRing R] :
    (1 : Matrix (Fin 2) (Fin 2) R).det = 1 ∧
      ∀ v : Fin 2 → R, (1 : Matrix (Fin 2) (Fin 2) R).mulVec v = 0 → v = 0 := by
  refine ⟨Matrix.det_one, fun v hv => ?_⟩
  simpa using hv

/-! ## Part 5: All-`(q, k)` Smith Normal Form, Mod-`{2, 3, 5}` Rank-`1` Collapse, and Ambient Minor
-/

/-- The `(k + 1) × (k + 1)` restricted Gram matrix `H(q, k) i j = q ^ (k - |i - j|)`. -/
def restrictedGram (q : ℤ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  fun i j => q ^ (k - Int.natAbs ((i.val : ℤ) - (j.val : ℤ)))

/-- Exact Smith diagonal of `H(q, k)`: `[1, q ^ 2 - 1, q ^ k * (q ^ 2 - 1), …, q ^ k * (q ^ 2 - 1)]`. -/
def smithDiagH (q : ℤ) (k : ℕ) : Fin (k + 1) → ℤ :=
  fun j => if j.val = 0 then 1 else if j.val = 1 then q ^ 2 - 1 else q ^ k * (q ^ 2 - 1)

private def elimR1 (q : ℤ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  fun i j => if i = j then 1 else if j.val + 1 = i.val then -q else 0

private def elimC1 (q : ℤ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  fun i j => if i = j then 1 else if i.val = k ∧ j.val < k then -(q ^ (k - j.val)) else 0

private def elimC2 (q : ℤ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  fun i j => if i = j then 1 else if i.val + 1 = j.val ∧ j.val < k then -q else 0

private def elimR2 (q : ℤ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  fun i j => if i = j then 1 else if j.val = k ∧ 1 ≤ i.val ∧ i.val < k then -(q ^ (k - i.val)) else 0

private def negRowK (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.diagonal fun i => if i.val = k then (-1 : ℤ) else 1

private def permRow (k : ℕ) (hk : 1 ≤ k) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.swap ⟨1, by omega⟩ ⟨k, by omega⟩

private def permCol (k : ℕ) (hk : 1 ≤ k) : Equiv.Perm (Fin (k + 1)) :=
  (Equiv.swap ⟨1, by omega⟩ ⟨k, by omega⟩).trans (Equiv.swap ⟨0, by omega⟩ ⟨k, by omega⟩)

private theorem det_elimR1 (q : ℤ) (k : ℕ) : (elimR1 q k).det = 1 := by
  have h : (elimR1 q k)ᵀ.IsUpperTriangular := fun i j hij => by
    have hlt : j.val < i.val := hij
    simp [elimR1, show j ≠ i by intro e; subst e; omega, show ¬(i.val + 1 = j.val) by omega]
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular h]; simp [elimR1]

private theorem det_elimC1 (q : ℤ) (k : ℕ) : (elimC1 q k).det = 1 := by
  have h : (elimC1 q k)ᵀ.IsUpperTriangular := fun i j hij => by
    have hlt : j.val < i.val := hij
    simp [elimC1, show j ≠ i by intro e; subst e; omega, show ¬(j.val = k ∧ i.val < k) by omega]
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular h]; simp [elimC1]

private theorem det_elimC2 (q : ℤ) (k : ℕ) : (elimC2 q k).det = 1 := by
  have h : (elimC2 q k).IsUpperTriangular := fun i j hij => by
    have hlt : j.val < i.val := hij
    simp [elimC2, show i ≠ j by intro e; subst e; omega, show ¬(i.val + 1 = j.val ∧ j.val < k) by omega]
  rw [Matrix.det_of_isUpperTriangular h]; simp [elimC2]

private theorem det_elimR2 (q : ℤ) (k : ℕ) : (elimR2 q k).det = 1 := by
  have h : (elimR2 q k).IsUpperTriangular := fun i j hij => by
    have hlt : j.val < i.val := hij
    simp [elimR2, show i ≠ j by intro e; subst e; omega, show ¬(j.val = k ∧ 1 ≤ i.val ∧ i.val < k) by omega]
  rw [Matrix.det_of_isUpperTriangular h]; simp [elimR2]

private theorem entry_elimR1_mul_H (q : ℤ) (k : ℕ) (i j : Fin (k + 1)) :
    (elimR1 q k * restrictedGram q k) i j =
      if i.val = 0 then q ^ (k - j.val)
      else if j.val < i.val then (1 - q ^ 2) * q ^ (k - i.val + j.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi0 : i.val = 0
  · rw [Finset.sum_eq_single i]
    · simp only [elimR1, restrictedGram, ↓reduceIte, hi0, one_mul]
      congr 1; omega
    · intro l _ hli
      simp [elimR1, Ne.symm hli, show ¬(l.val + 1 = i.val) by omega]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · let prev : Fin (k + 1) := ⟨i.val - 1, by omega⟩
    have hne : prev ≠ i := fun h => by have := congrArg Fin.val h; simp [prev] at this; omega
    have hsum : ∑ l : Fin (k + 1), elimR1 q k i l * restrictedGram q k l j =
        restrictedGram q k i j - q * restrictedGram q k prev j := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, prev} : Finset (Fin (k + 1))))]
      · rw [Finset.sum_pair hne.symm]
        simp only [elimR1, hne.symm, ↓reduceIte, show prev.val + 1 = i.val by simp [prev]; omega]; ring
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [elimR1, Ne.symm hl.1,
          show ¬(l.val + 1 = i.val) by intro e; exact hl.2 (Fin.ext (by simp [prev]; omega))]
    rw [hsum]; simp only [hi0, ↓reduceIte, restrictedGram, prev]
    by_cases hlt : j.val < i.val
    · simp only [hlt, ↓reduceIte, show Int.natAbs ((i.val : ℤ) - j.val) = i.val - j.val by omega,
        show Int.natAbs (((i.val - 1 : ℕ) : ℤ) - j.val) = i.val - 1 - j.val by omega,
        show k - (i.val - j.val) = k - i.val + j.val by omega,
        show k - (i.val - 1 - j.val) = (k - i.val + j.val) + 1 by omega, pow_succ]; ring
    · simp only [hlt, ↓reduceIte, show Int.natAbs ((i.val : ℤ) - j.val) = j.val - i.val by omega,
        show Int.natAbs (((i.val - 1 : ℕ) : ℤ) - j.val) = j.val - i.val + 1 by omega,
        show k - (j.val - i.val) = (k - (j.val - i.val + 1)) + 1 by omega, pow_succ]; ring

private theorem entry_A1_mul_C1 (q : ℤ) (k : ℕ) (i j : Fin (k + 1)) :
    (elimR1 q k * restrictedGram q k * elimC1 q k) i j =
      if i.val = 0 then (if j.val = k then 1 else 0)
      else if j.val < i.val then (1 - q ^ 2) * q ^ (k - i.val + j.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j.val = k
  · rw [Finset.sum_eq_single j]
    · simp only [elimC1, ↓reduceIte, mul_one, entry_elimR1_mul_H, hj]
      by_cases hi0 : i.val = 0 <;> simp [hi0, show ¬(k < i.val) by omega]
    · intro l _ hlj; simp [elimC1, hlj, show ¬(l.val = k ∧ j.val < k) by omega]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · let last : Fin (k + 1) := ⟨k, by omega⟩
    have hne : j ≠ last := fun h => by have := congrArg Fin.val h; simp [last] at this; omega
    have hsum : ∑ l : Fin (k + 1), (elimR1 q k * restrictedGram q k) i l * elimC1 q k l j =
        (elimR1 q k * restrictedGram q k) i j -
        (elimR1 q k * restrictedGram q k) i last * q ^ (k - j.val) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({j, last} : Finset (Fin (k + 1))))]
      · rw [Finset.sum_pair hne]
        simp only [elimC1, hne.symm, ↓reduceIte,
          show last.val = k ∧ j.val < k from ⟨rfl, by omega⟩, and_self]; ring
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [elimC1, hl.1,
          show ¬(l.val = k ∧ j.val < k) by rintro ⟨e, _⟩; exact hl.2 (Fin.ext (by simp [last, e]))]
    rw [hsum, entry_elimR1_mul_H, entry_elimR1_mul_H]
    by_cases hi0 : i.val = 0 <;> simp [hi0, hj, last, show ¬(k < i.val) by omega]

private theorem entry_A2_mul_C2 (q : ℤ) {k : ℕ} (hk : 1 ≤ k) (i j : Fin (k + 1)) :
    (elimR1 q k * restrictedGram q k * elimC1 q k * elimC2 q k) i j =
      if i.val = 0 then (if j.val = k then 1 else 0)
      else if j.val = 0 then (1 - q ^ 2) * q ^ (k - i.val)
      else if i.val = j.val ∧ j.val < k then q ^ k * (q ^ 2 - 1) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj0 : j.val = 0
  · rw [Finset.sum_eq_single j]
    · simp only [elimC2, ↓reduceIte, mul_one, entry_A1_mul_C1, hj0]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · simp [hi0, show 0 < i.val by omega]
    · intro l _ hlj; simp [elimC2, hlj, show ¬(l.val + 1 = j.val ∧ j.val < k) by omega]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · by_cases hjk : j.val = k
    · rw [Finset.sum_eq_single j]
      · simp only [elimC2, ↓reduceIte, mul_one, entry_A1_mul_C1, hjk]
        by_cases hi0 : i.val = 0 <;> simp [hi0, show ¬(k < i.val) by omega, show k ≠ 0 by omega]
      · intro l _ hlj; simp [elimC2, hlj, show ¬(l.val + 1 = j.val ∧ j.val < k) by omega]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · have hjlt : j.val < k := by omega
      let prev : Fin (k + 1) := ⟨j.val - 1, by omega⟩
      have hne : prev ≠ j := fun h => by have := congrArg Fin.val h; simp [prev] at this; omega
      have hsum : ∑ l : Fin (k + 1),
          (elimR1 q k * restrictedGram q k * elimC1 q k) i l * elimC2 q k l j =
          (elimR1 q k * restrictedGram q k * elimC1 q k) i j -
          (elimR1 q k * restrictedGram q k * elimC1 q k) i prev * q := by
        rw [← Finset.sum_subset (Finset.subset_univ ({j, prev} : Finset (Fin (k + 1))))]
        · rw [Finset.sum_pair hne.symm]
          simp only [elimC2, hne, ↓reduceIte,
            show prev.val + 1 = j.val ∧ j.val < k by simp [prev]; omega, and_self]; ring
        · intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          simp [elimC2, hl.1,
            show ¬(l.val + 1 = j.val ∧ j.val < k) by rintro ⟨e, _⟩; exact hl.2 (Fin.ext (by simp [prev]; omega))]
      rw [hsum, entry_A1_mul_C1, entry_A1_mul_C1]
      by_cases hi0 : i.val = 0
      · simp [hi0, hjk, prev, show ¬(j.val - 1 = k) by omega]
      · simp only [hi0, ↓reduceIte, hj0, prev]
        by_cases h1 : i.val = j.val
        · simp only [h1, hjlt, and_self, ↓reduceIte, Nat.lt_irrefl,
            show j.val - 1 < j.val by omega, show k - j.val + (j.val - 1) = k - 1 by omega]
          have hpow : q ^ (k - 1) * q = q ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
          linear_combination -(1 - q ^ 2) * hpow
        · simp only [h1, false_and, ↓reduceIte]
          by_cases hlt1 : j.val < i.val
          · simp only [hlt1, show j.val - 1 < i.val by omega, ↓reduceIte,
              show k - i.val + j.val = (k - i.val + (j.val - 1)) + 1 by omega, pow_succ]; ring
          · simp [hlt1, show ¬(j.val - 1 < i.val) by omega]

private theorem entry_D0 (q : ℤ) {k : ℕ} (hk : 1 ≤ k) (i j : Fin (k + 1)) :
    (elimR2 q k * (elimR1 q k * restrictedGram q k * elimC1 q k * elimC2 q k)) i j =
      if i.val = 0 then (if j.val = k then 1 else 0)
      else if i.val = k then (if j.val = 0 then 1 - q ^ 2 else 0)
      else if i.val = j.val then q ^ k * (q ^ 2 - 1) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hmid : 1 ≤ i.val ∧ i.val < k
  · let last : Fin (k + 1) := ⟨k, by omega⟩
    have hne : i ≠ last := fun h => by have := congrArg Fin.val h; simp [last] at this; omega
    have hsum : ∑ l : Fin (k + 1),
        elimR2 q k i l * (elimR1 q k * restrictedGram q k * elimC1 q k * elimC2 q k) l j =
        (elimR1 q k * restrictedGram q k * elimC1 q k * elimC2 q k) i j -
        q ^ (k - i.val) * (elimR1 q k * restrictedGram q k * elimC1 q k * elimC2 q k) last j := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, last} : Finset (Fin (k + 1))))]
      · rw [Finset.sum_pair hne]
        simp only [elimR2, hne, ↓reduceIte,
          show last.val = k ∧ 1 ≤ i.val ∧ i.val < k from ⟨rfl, hmid.1, hmid.2⟩, and_self]; ring
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [elimR2, Ne.symm hl.1,
          show ¬(l.val = k ∧ 1 ≤ i.val ∧ i.val < k) by rintro ⟨e, _⟩; exact hl.2 (Fin.ext (by simp [last, e]))]
    rw [hsum, entry_A2_mul_C2 q hk, entry_A2_mul_C2 q hk]
    simp only [show i.val ≠ 0 by omega, show i.val ≠ k by omega, ↓reduceIte, last,
      show k ≠ 0 by omega, show ¬(k = j.val ∧ j.val < k) by omega, Nat.sub_self, pow_zero, mul_one]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte, show i.val ≠ 0 by omega]; ring
    · simp only [hj0, ↓reduceIte, mul_zero, sub_zero]
      by_cases hij : i.val = j.val
      · simp [hij, show j.val < k by omega]
      · simp [hij]
  · rw [Finset.sum_eq_single i]
    · simp only [elimR2, ↓reduceIte, one_mul, entry_A2_mul_C2 q hk]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · simp [show i.val = k by omega, show ¬(k = j.val ∧ j.val < k) by omega]
    · intro l _ hli
      have h2 : ¬(l.val = k ∧ 1 ≤ i.val ∧ i.val < k) := fun h => hmid h.2
      simp [elimR2, Ne.symm hli, h2]
    · intro h; exact (h (Finset.mem_univ i)).elim

/--
**Proved:** (All-`(q, k)` Smith Normal Form Theorem) For every `q : ℤ` and `k ≥ 1`, there exist
unimodular integer matrices `U, V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ` (`det U = ±1`,
`det V = ±1`) with `U * restrictedGram q k * V = Matrix.diagonal (smithDiagH q k)`.

**Intuition:** Explicit elementary elimination diagonalises the entire Toeplitz–Gram family
uniformly across all `q : ℤ` and depths `k ≥ 1`.
-/
@[unconditional]
theorem restrictedGram_smith_diagonal (q : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ U V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ,
      (U.det = 1 ∨ U.det = -1) ∧ (V.det = 1 ∨ V.det = -1) ∧
      U * restrictedGram q k * V = Matrix.diagonal (smithDiagH q k) := by
  let σr := permRow k hk; let σc := permCol k hk
  let Pr : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun i j => if j = σr i then 1 else 0
  let Pc : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun i j => if i = σc j then 1 else 0
  let U := Pr * negRowK k * elimR2 q k * elimR1 q k
  let V := elimC1 q k * elimC2 q k * Pc
  have hdetPr : Pr.det = ((Equiv.Perm.sign σr : ℤˣ) : ℤ) := by
    have heq : Pr = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ).submatrix σr id := by
      ext i j; simp [Pr, Matrix.one_apply, eq_comm]
    rw [heq, Matrix.det_permute, Matrix.det_one, mul_one]; rfl
  have hdetPc : Pc.det = ((Equiv.Perm.sign σc : ℤˣ) : ℤ) := by
    have heq : Pc = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ).submatrix id σc := by
      ext i j; simp [Pc, Matrix.one_apply]
    rw [heq, Matrix.det_permute', Matrix.det_one, mul_one]; rfl
  have hdetNeg : (negRowK k).det = -1 := by
    rw [negRowK, Matrix.det_diagonal, Finset.prod_eq_single (⟨k, by omega⟩ : Fin (k + 1))]
    · simp
    · intro l _ hl; simp [show l.val ≠ k from fun h => hl (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hUdet : U.det = 1 ∨ U.det = -1 := by
    change (Pr * negRowK k * elimR2 q k * elimR1 q k).det = 1 ∨ _
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hdetPr, hdetNeg, det_elimR2, det_elimR1]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σr) with h | h <;> simp [h]
  have hVdet : V.det = 1 ∨ V.det = -1 := by
    change (elimC1 q k * elimC2 q k * Pc).det = 1 ∨ _
    rw [Matrix.det_mul, Matrix.det_mul, det_elimC1, det_elimC2, hdetPc]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σc) with h | h <;> simp [h]
  refine ⟨U, V, hUdet, hVdet, ?_⟩
  have hassoc : U * restrictedGram q k * V =
      Pr * (negRowK k * (elimR2 q k * (elimR1 q k * restrictedGram q k * elimC1 q k * elimC2 q k))) * Pc := by
    simp only [U, V, Matrix.mul_assoc]
  rw [hassoc]; ext i j
  have hmulP : ∀ M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ, (Pr * M * Pc) i j = M (σr i) (σc j) := by
    intro M; rw [Matrix.mul_apply, Finset.sum_eq_single (σc j)]
    · simp only [Pc, Matrix.of_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single (σr i)]
      · simp [Pr]
      · intro l _ hl; simp [Pr, hl]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro l _ hl; simp [Pc, hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hmulP, negRowK, Matrix.diagonal_mul, entry_D0 q hk]
  by_cases hk1 : k = 1
  · subst hk1
    fin_cases i <;> fin_cases j <;> simp [σr, σc, permRow, permCol, smithDiagH]
  · have hsr : ∀ x : Fin (k + 1), (σr x).val =
        if x.val = 1 then k else if x.val = k then 1 else x.val := by
      intro x
      by_cases h1 : x = ⟨1, by omega⟩
      · subst h1; simp [σr, permRow]
      · by_cases h2 : x = ⟨k, by omega⟩
        · subst h2; simp [σr, permRow, show k ≠ 1 from hk1]
        · have hx1 : x.val ≠ 1 := fun e => h1 (Fin.ext e)
          have hxk : x.val ≠ k := fun e => h2 (Fin.ext e)
          simp [σr, permRow, Equiv.swap_apply_of_ne_of_ne h1 h2, hx1, hxk]
    have hsc : ∀ x : Fin (k + 1), (σc x).val =
        if x.val = 0 then k else if x.val = 1 then 0 else if x.val = k then 1 else x.val := by
      intro x
      let f0 : Fin (k + 1) := ⟨0, by omega⟩
      let f1 : Fin (k + 1) := ⟨1, by omega⟩
      let fk : Fin (k + 1) := ⟨k, by omega⟩
      have h01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this
      have h0k : f0 ≠ fk := fun h => by have := congrArg Fin.val h; simp [f0, fk] at this; omega
      have h1k : f1 ≠ fk := fun h => by have := congrArg Fin.val h; simp [f1, fk] at this; omega
      change (Equiv.swap f0 fk (Equiv.swap f1 fk x)).val = _
      by_cases hx0 : x = f0
      · subst hx0
        rw [Equiv.swap_apply_of_ne_of_ne h01 h0k, Equiv.swap_apply_left]; rfl
      · by_cases hx1 : x = f1
        · subst hx1
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
          simp [f0, f1]
        · by_cases hxk : x = fk
          · subst hxk
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01.symm h1k]
            simp [f1, fk, show k ≠ 0 by omega, hk1]
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hxk, Equiv.swap_apply_of_ne_of_ne hx0 hxk]
            have v0 : x.val ≠ 0 := fun e => hx0 (Fin.ext e)
            have v1 : x.val ≠ 1 := fun e => hx1 (Fin.ext e)
            have vk : x.val ≠ k := fun e => hxk (Fin.ext e)
            simp [v0, v1, vk]
    have hrv := hsr i; have hcv := hsc j
    simp only [Matrix.diagonal_apply, smithDiagH]
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i.val = 0
      · simp [h0, hrv, hcv, show (0 : ℕ) ≠ k by omega]
      · by_cases h1 : i.val = 1
        · simp [h1, hrv, hcv, show k ≠ 0 by omega]
        · by_cases hkm : i.val = k
          · simp [hkm, hrv, hcv, hk1, show k ≠ 0 by omega, show (1 : ℕ) ≠ k by omega]
          · simp [h0, h1, hkm, hrv, hcv]
    · have hijv : i.val ≠ j.val := fun e => hij (Fin.ext e)
      simp only [hij, ↓reduceIte]
      by_cases a : (σr i).val = 0
      · have hi0 : i.val = 0 := by
          rw [hrv] at a; split_ifs at a <;> omega
        have hj0 : j.val ≠ 0 := by omega
        have b : (σc j).val ≠ k := by
          rw [hcv]; split_ifs <;> omega
        simp [a, b]
      · by_cases c : (σr i).val = k
        · have hi1 : i.val = 1 := by
            rw [hrv] at c; split_ifs at c <;> omega
          have hj1 : j.val ≠ 1 := by omega
          have d : (σc j).val ≠ 0 := by
            rw [hcv]; split_ifs <;> omega
          simp [c, d, show k ≠ 0 by omega]
        · have hne : (σr i).val ≠ (σc j).val := by
            have h1k : (1 : ℕ) ≠ k := Ne.symm hk1
            have hi1 : i.val ≠ 1 := by
              intro h; rw [hrv, ite_eq_left h] at c; exact c rfl
            have hi0 : i.val ≠ 0 := by
              intro h; rw [hrv, ite_eq_right hi1, ite_eq_right (by omega : i.val ≠ k)] at a; exact a h
            have hsr_if : (σr i).val = if i.val = k then 1 else i.val := by
              rw [hrv, ite_eq_right hi1]
            rw [hsr_if, hcv]
            by_cases hik : i.val = k
            · rw [ite_eq_left hik]
              by_cases g0 : j.val = 0
              · rw [ite_eq_left g0]; exact h1k
              · rw [ite_eq_right g0]
                by_cases g1 : j.val = 1
                · rw [ite_eq_left g1]; exact one_ne_zero
                · rw [ite_eq_right g1]
                  by_cases g2 : j.val = k
                  · exact absurd (by omega : i.val = j.val) hijv
                  · rw [ite_eq_right g2]; exact Ne.symm g1
            · rw [ite_eq_right hik]
              by_cases g0 : j.val = 0
              · rw [ite_eq_left g0]; exact hik
              · rw [ite_eq_right g0]
                by_cases g1 : j.val = 1
                · rw [ite_eq_left g1]; exact hi0
                · rw [ite_eq_right g1]
                  by_cases g2 : j.val = k
                  · rw [ite_eq_left g2]; exact hi1
                  · rw [ite_eq_right g2]; exact hijv
          simp [a, c, hne]

private theorem rank_eq_one_of_equiv_e00 {K : Type*} [CommRing K] [StrongRankCondition K] {k : ℕ}
    (U H V : Matrix (Fin (k + 1)) (Fin (k + 1)) K)
    (hU : IsUnit U.det) (hV : IsUnit V.det)
    (hUV : U * H * V = Matrix.diagonal (fun j : Fin (k + 1) => if j.val = 0 then (1 : K) else 0)) :
    H.rank = 1 := by
  have hrk : H.rank = (U * H * V).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det V (U * H) hV,
        Matrix.rank_mul_eq_right_of_isUnit_det U H hU]
  rw [hrk, hUV]
  let e0 : Fin (k + 1) → K := Pi.single 0 1
  have hrange : LinearMap.range (Matrix.mulVecLin
      (Matrix.diagonal (fun j : Fin (k + 1) => if j.val = 0 then (1 : K) else 0))) =
      Submodule.span K {e0} := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x 0, ?_⟩
      ext j; rw [Matrix.mulVec_diagonal]
      by_cases hj0 : j.val = 0
      · have hj : j = 0 := Fin.ext hj0; simp [hj, e0]
      · have hj : j ≠ 0 := fun h => hj0 (congrArg Fin.val h); simp [hj0, e0, Pi.single_eq_of_ne hj]
    · rintro ⟨c, rfl⟩
      refine ⟨c • e0, ?_⟩
      ext j; rw [Matrix.mulVec_diagonal]
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · have hj : j ≠ 0 := fun h => hj0 (congrArg Fin.val h); simp [hj0, e0, Pi.single_eq_of_ne hj]
  have hlin : LinearIndependent K (fun _ : Unit => e0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg u
    cases u
    simpa [e0] using congrFun hg 0
  rw [Matrix.rank, hrange,
    show Submodule.span K {e0} = Submodule.span K (Set.range fun _ : Unit => e0) by simp,
    finrank_span_eq_card hlin]
  simp

/--
**Proved:** (Mod-`ℓ` Rank Collapse of `H(p ^ 2, k)`) For every prime `p > 5`, depth `k ≥ 1`,
and prime `ℓ ∈ {2, 3, 5}`, every Smith diagonal entry beyond index `0` vanishes in `ZMod ℓ`,
and `((restrictedGram (p ^ 2) k).map (Int.castRingHom (ZMod ℓ))).rank = 1`.

**Intuition:** Because `240 ∣ p ^ 4 - 1`, the restricted Gram collapses to rank `1` modulo
`2, 3, 5` at every prime `p > 5` and every depth `k ≥ 1`.
-/
@[unconditional]
theorem restrictedGram_rank_one_mod_235 {p k ℓ : ℕ} [Fact ℓ.Prime] (hp : p.Prime) (hp5 : 5 < p)
    (hk : 1 ≤ k) (hℓ : ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 5) :
    (∀ j : Fin (k + 1), j.val ≠ 0 → ((smithDiagH ((p : ℤ) ^ 2) k j : ℤ) : ZMod ℓ) = 0) ∧
    ((restrictedGram ((p : ℤ) ^ 2) k).map (Int.castRingHom (ZMod ℓ))).rank = 1 := by
  have hℓ240 : ℓ ∣ 240 := by
    rcases hℓ with h | h | h <;> rw [h] <;> norm_num
  have hℓ_dvd_p4 : (ℓ : ℤ) ∣ ((p : ℤ) ^ 2) ^ 2 - 1 := by
    have hnat : ℓ ∣ p ^ 4 - 1 := dvd_trans hℓ240 (dvd_240_pow_four_sub_one hp hp5)
    have hcast : (ℓ : ℤ) ∣ ((p ^ 4 - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hnat
    rwa [Nat.cast_sub (Nat.one_le_pow 4 p hp.pos), Nat.cast_pow, Nat.cast_one,
      show (p : ℤ) ^ 4 = ((p : ℤ) ^ 2) ^ 2 by ring] at hcast
  have hdiag_zero : ∀ j : Fin (k + 1), j.val ≠ 0 →
      ((smithDiagH ((p : ℤ) ^ 2) k j : ℤ) : ZMod ℓ) = 0 := fun j hj => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr ?_
    unfold smithDiagH; simp only [hj, ↓reduceIte]
    split_ifs
    · exact hℓ_dvd_p4
    · exact dvd_mul_of_dvd_right hℓ_dvd_p4 _
  refine ⟨hdiag_zero, ?_⟩
  obtain ⟨U, V, hUdet, hVdet, hUV⟩ := restrictedGram_smith_diagonal ((p : ℤ) ^ 2) hk
  let φ : ℤ →+* ZMod ℓ := Int.castRingHom (ZMod ℓ)
  have hUunit : IsUnit (U.map φ).det := by
    rw [show (U.map φ).det = φ U.det from (RingHom.map_det φ U).symm]
    rcases hUdet with h | h <;> simp [h]
  have hVunit : IsUnit (V.map φ).det := by
    rw [show (V.map φ).det = φ V.det from (RingHom.map_det φ V).symm]
    rcases hVdet with h | h <;> simp [h]
  have hmul : U.map φ * (restrictedGram ((p : ℤ) ^ 2) k).map φ * V.map φ =
      Matrix.diagonal (fun j : Fin (k + 1) => if j.val = 0 then (1 : ZMod ℓ) else 0) := by
    have hmap : U.map φ * (restrictedGram ((p : ℤ) ^ 2) k).map φ * V.map φ =
        (U * restrictedGram ((p : ℤ) ^ 2) k * V).map φ := by
      rw [← Matrix.map_mul, ← Matrix.map_mul]
    rw [hmap, hUV]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.map_apply, Matrix.diagonal_apply_eq]
      by_cases hi0 : i.val = 0
      · simp [smithDiagH, hi0]
      · simp only [hi0, ↓reduceIte]
        exact hdiag_zero i hi0
    · simp [Matrix.map_apply, Matrix.diagonal_apply_ne _ hij]
  exact rank_eq_one_of_equiv_e00 (U.map φ) ((restrictedGram ((p : ℤ) ^ 2) k).map φ) (V.map φ)
    hUunit hVunit hmul

/-- Residual isotropic subgroup `D_i = p^i R ⊕ p^(k-i) R` over `R = ZMod (p^k)`. -/
def residualSubgroup (p k : ℕ) (i : Fin (k + 1)) : Set (ZMod (p ^ k) × ZMod (p ^ k)) :=
  { x | p ^ i.val ∣ x.1.val ∧ p ^ (k - i.val) ∣ x.2.val }

/-- Distinguishing generator pair `((p^i, 0), (0, p^(k-i)))` for `D_i`. -/
def residualGeneratorPair (p k : ℕ) (i : Fin (k + 1)) :
    (ZMod (p ^ k) × ZMod (p ^ k)) × (ZMod (p ^ k) × ZMod (p ^ k)) :=
  (((p ^ i.val : ZMod (p ^ k)), 0), (0, (p ^ (k - i.val) : ZMod (p ^ k))))

/--
**Proved:** (Ambient Identity Minor) For every `p ≥ 2` and `k : ℕ`, `((p^i, 0), (0, p^(k-i)))`
generates `D_i` and lies in `D_j × D_j` iff `i = j`, so the ambient incidence matrix restricted
to these `k + 1` rows equals `1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ`.

**Intuition:** Ambient primitivity persists across all `k + 1` states even when the restricted
Gram collapses to rank `1` modulo `2, 3, 5`.
-/
@[unconditional]
theorem ambient_incidence_identity_minor {p k : ℕ} (hp : 2 ≤ p) :
    (∀ i : Fin (k + 1), ∀ x ∈ residualSubgroup p k i,
      ∃ a b : ZMod (p ^ k),
        x = a • (residualGeneratorPair p k i).1 + b • (residualGeneratorPair p k i).2) ∧
    (∀ i j : Fin (k + 1),
      (p ^ j.val ∣ ((residualGeneratorPair p k i).1).1.val ∧
       p ^ (k - j.val) ∣ ((residualGeneratorPair p k i).2).2.val) ↔ i = j) ∧
    (Matrix.of (fun i j : Fin (k + 1) =>
      if p ^ j.val ∣ ((residualGeneratorPair p k i).1).1.val ∧
         p ^ (k - j.val) ∣ ((residualGeneratorPair p k i).2).2.val
      then (1 : ℤ) else 0)) = 1 := by
  have hval : ∀ a : ℕ, a ≤ k → ((p ^ a : ZMod (p ^ k))).val = p ^ a ∨ a = k := by
    intro a ha
    by_cases hlt : a < k
    · left
      have hpa : p ^ a < p ^ k := Nat.pow_lt_pow_right (by omega : 1 < p) hlt
      rw [show (p ^ a : ZMod (p ^ k)) = ((p ^ a : ℕ) : ZMod (p ^ k)) by push_cast; rfl,
        ZMod.val_natCast_of_lt hpa]
    · right; omega
  have hdvd_iff : ∀ a b : ℕ, a ≤ k → b ≤ k →
      (p ^ b ∣ ((p ^ a : ZMod (p ^ k))).val ↔ b ≤ a) := by
    intro a b ha hb
    rcases hval a ha with hv | hak
    · rw [hv]; exact Nat.pow_dvd_pow_iff_le_right (by omega : 1 < p)
    · rw [hak]
      have hz : ((p ^ k : ZMod (p ^ k))).val = 0 := by
        have : (p ^ k : ZMod (p ^ k)) = 0 := by
          rw [show (p ^ k : ZMod (p ^ k)) = ((p ^ k : ℕ) : ZMod (p ^ k)) by push_cast; rfl,
            ZMod.natCast_self]
        rw [this, ZMod.val_zero]
      rw [hz]; exact ⟨fun _ => hb, fun _ => dvd_zero _⟩
  have hgen : ∀ i : Fin (k + 1), ∀ x ∈ residualSubgroup p k i,
      ∃ a b : ZMod (p ^ k),
        x = a • (residualGeneratorPair p k i).1 + b • (residualGeneratorPair p k i).2 := by
    have : NeZero (p ^ k) := ⟨pow_ne_zero k (by omega : p ≠ 0)⟩
    rintro i ⟨x1, x2⟩ ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
    refine ⟨(q1 : ZMod (p ^ k)), (q2 : ZMod (p ^ k)), ?_⟩
    apply Prod.ext
    · simp only [residualGeneratorPair, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
      have : x1 = ((x1.val : ℕ) : ZMod (p ^ k)) := (ZMod.natCast_zmod_val x1).symm
      rw [this, hq1]; push_cast; ring
    · simp only [residualGeneratorPair, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
      have : x2 = ((x2.val : ℕ) : ZMod (p ^ k)) := (ZMod.natCast_zmod_val x2).symm
      rw [this, hq2]; push_cast; ring
  have hiff : ∀ i j : Fin (k + 1),
      (p ^ j.val ∣ ((residualGeneratorPair p k i).1).1.val ∧
       p ^ (k - j.val) ∣ ((residualGeneratorPair p k i).2).2.val) ↔ i = j := by
    intro i j
    simp only [residualGeneratorPair]
    rw [hdvd_iff i.val j.val (by omega) (by omega),
        hdvd_iff (k - i.val) (k - j.val) (by omega) (by omega)]
    exact ⟨fun ⟨h1, h2⟩ => Fin.ext (by omega), fun h => by subst h; omega⟩
  refine ⟨hgen, hiff, ?_⟩
  ext i j; simp [Matrix.of_apply, Matrix.one_apply, hiff]

/-! ## Part 6: Three Layers of Algebraic Cauchy–Blaschke Anti-Collapse
-/

/-- Exact Blaschke-disc identity: `‖1 - a * star b‖ ^ 2 - ‖a - b‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2)`. -/
@[unconditional]
theorem blaschke_kernel_norm_sq_identity (a b : ℂ) :
    ‖1 - a * star b‖ ^ 2 - ‖a - b‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hn, hn, hn, hn]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- Inside the open unit disc, `1 - a * star b ≠ 0` and `0 ≤ ‖(a - b) / (1 - a * star b)‖ ^ 2 < 1`
(strictly positive when `a ≠ b`).
-/
@[unconditional]
theorem pseudo_hyperbolic_norm_sq_lt_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    1 - a * star b ≠ 0 ∧ ‖(a - b) / (1 - a * star b)‖ ^ 2 < 1 ∧
    (a ≠ b → 0 < ‖(a - b) / (1 - a * star b)‖ ^ 2) := by
  have hprod : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg b])
  have hden_pos : 0 < ‖1 - a * star b‖ ^ 2 := by
    linarith [blaschke_kernel_norm_sq_identity a b, sq_nonneg ‖a - b‖]
  have hden_ne : 1 - a * star b ≠ 0 := fun hz => by rw [hz, norm_zero] at hden_pos; norm_num at hden_pos
  have hquot : ‖(a - b) / (1 - a * star b)‖ ^ 2 = ‖a - b‖ ^ 2 / ‖1 - a * star b‖ ^ 2 := by
    rw [norm_div, div_pow]
  refine ⟨hden_ne, ?_, fun hab => ?_⟩
  · rw [hquot, div_lt_one hden_pos]; linarith [blaschke_kernel_norm_sq_identity a b]
  · rw [hquot]; exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab))) hden_pos

/-- Exact `2 × 2` Cauchy–Blaschke determinant identity over `ℂ` inside the open unit disc. -/
@[unconditional]
theorem cauchy_blaschke_det_two {a₀ a₁ : ℂ} (ha₀ : ‖a₀‖ < 1) (ha₁ : ‖a₁‖ < 1) :
    let S : Matrix (Fin 2) (Fin 2) ℂ := fun i j => (1 - star (![a₀, a₁] i) * ![a₀, a₁] j)⁻¹
    (1 - ‖a₀‖ ^ 2) * (1 - ‖a₁‖ ^ 2) * (S.det).re = ‖(a₀ - a₁) / (1 - a₀ * star a₁)‖ ^ 2 := by
  intro S
  have h0 : 0 < 1 - ‖a₀‖ ^ 2 := by nlinarith [norm_nonneg a₀]
  have h1 : 0 < 1 - ‖a₁‖ ^ 2 := by nlinarith [norm_nonneg a₁]
  have h01_ne : (1 : ℂ) - a₀ * star a₁ ≠ 0 := (pseudo_hyperbolic_norm_sq_lt_one ha₀ ha₁).1
  have hs : ∀ z : ℂ, (1 : ℂ) - star z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; apply Complex.ext <;> simp; ring
  have hsp : ((1 : ℂ) - star a₀ * a₁) * ((1 : ℂ) - star a₁ * a₀) = ((‖1 - a₀ * star a₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - star a₀ * a₁ = star (1 - a₀ * star a₁) by simp [mul_comm],
      show (1 : ℂ) - star a₁ * a₀ = 1 - a₀ * star a₁ by ring,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hdet_eq : S.det = ((‖a₀ - a₁‖ ^ 2 : ℝ) : ℂ) /
      (((1 - ‖a₀‖ ^ 2) * (1 - ‖a₁‖ ^ 2) * ‖1 - a₀ * star a₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    change (1 - star a₀ * a₀)⁻¹ * (1 - star a₁ * a₁)⁻¹ -
      (1 - star a₀ * a₁)⁻¹ * (1 - star a₁ * a₀)⁻¹ = _
    rw [hs a₀, hs a₁, ← mul_inv, ← mul_inv, hsp]
    have d0 : ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have d1 : ((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    have d2 : ((‖1 - a₀ * star a₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_ne_zero 2 (norm_ne_zero_iff.mpr h01_ne))
    have hnumR : ‖1 - a₀ * star a₁‖ ^ 2 - (1 - ‖a₀‖ ^ 2) * (1 - ‖a₁‖ ^ 2) = ‖a₀ - a₁‖ ^ 2 := by
      linarith [blaschke_kernel_norm_sq_identity a₀ a₁]
    have hnumC : ((‖1 - a₀ * star a₁‖ ^ 2 : ℝ) : ℂ) -
        ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ) = ((‖a₀ - a₁‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hnumR
    have hinv_sub : (((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ))⁻¹ -
        (((‖1 - a₀ * star a₁‖ ^ 2 : ℝ) : ℂ))⁻¹ =
        (((‖1 - a₀ * star a₁‖ ^ 2 : ℝ) : ℂ) -
          ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ)) /
        (((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ) *
          ((‖1 - a₀ * star a₁‖ ^ 2 : ℝ) : ℂ)) := by
      rw [inv_sub_inv (mul_ne_zero d0 d1) d2]
    rw [hinv_sub, hnumC, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [hdet_eq, Complex.div_ofReal_re, Complex.ofReal_re, norm_div, div_pow]
  field_simp [h0.ne', h1.ne']

/--
**Proved:** (Layer A — Single-Observer Anti-Collapse) For any positive rational `q : ℚˣ` and
covering prime set `S ⊇ ratPrimeSupport q`, `0 < q` and `∏ p ∈ S, p ^ v_p(q) ≤ q` (in fact
equality), with zero conjugate hypotheses.

**Intuition:** At `f = 1`, `scalar_product_formula` alone prevents archimedean collapse of
positive rational determinants over `ℚ`, `ℚ(i)`, or `ℚ(ω)`.
-/
@[unconditional]
theorem layerA_single_observer_anticollapse (q : ℚˣ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport q ⊆ S) (hpos : 0 < (q : ℚ)) :
    0 < ((q : ℚ) : ℝ) ∧ ∏ p ∈ S, (p : ℝ) ^ (padicValRat p (q : ℚ) : ℝ) ≤ ((q : ℚ) : ℝ) := by
  have hqR : 0 < ((q : ℚ) : ℝ) := by exact_mod_cast hpos
  have hpf := abs_product_formula q S hprime hsub; rw [abs_of_pos hqR] at hpf
  have hinv : (∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (q : ℚ) : ℝ))) *
      (∏ p ∈ S, (p : ℝ) ^ (padicValRat p (q : ℚ) : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    rw [← Real.rpow_add (Nat.cast_pos.mpr (hprime p hp).pos), neg_add_cancel, Real.rpow_zero]
  have heq : ∏ p ∈ S, (p : ℝ) ^ (padicValRat p (q : ℚ) : ℝ) = ((q : ℚ) : ℝ) := by
    calc ∏ p ∈ S, (p : ℝ) ^ (padicValRat p (q : ℚ) : ℝ)
        = (((q : ℚ) : ℝ) * ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (q : ℚ) : ℝ))) *
            ∏ p ∈ S, (p : ℝ) ^ (padicValRat p (q : ℚ) : ℝ) := by rw [hpf, one_mul]
      _ = ((q : ℚ) : ℝ) := by rw [mul_assoc, hinv, mul_one]
  exact ⟨hqR, heq.le⟩

/-- Concrete Layer A witnesses over `ℚ` (`n = 2, 3`), `ℚ(i)` (`n = 2`), and `ℚ(ω)` (`n = 2`). -/
@[unconditional]
theorem layerA_witnesses_Q_Qi_Qw :
    (((1 / 3 - (-1 / 2) : ℚ) ^ 2) / ((1 - (1 / 3) * (-1 / 2) : ℚ) ^ 2) = 25 / 49) ∧
    (((1 / 3 - (-1 / 2) : ℚ) ^ 2 / (1 - (1 / 3) * (-1 / 2) : ℚ) ^ 2) *
     ((1 / 3 - 2 / 5 : ℚ) ^ 2 / (1 - (1 / 3) * (2 / 5) : ℚ) ^ 2) *
     ((-1 / 2 - 2 / 5 : ℚ) ^ 2 / (1 - (-1 / 2) * (2 / 5) : ℚ) ^ 2) = 225 / 132496) ∧
    (let nQi (x y : ℚ) := x ^ 2 + y ^ 2
     nQi (1 / 3) (1 / 4) < 1 ∧ nQi (-1 / 5) (2 / 5) < 1 ∧
     0 < nQi (1 / 3 - (-1 / 5)) (1 / 4 - 2 / 5) /
         nQi (1 - ((1 / 3) * (-1 / 5) + (1 / 4) * (2 / 5)))
             (-((1 / 3) * (2 / 5) - (1 / 4) * (-1 / 5)))) ∧
    (let nQw (a b : ℚ) := a ^ 2 - a * b + b ^ 2
     nQw (1 / 3) (1 / 5) < 1 ∧ nQw (-1 / 4) (1 / 2) < 1 ∧
     0 < nQw (1 / 3 - (-1 / 4)) (1 / 5 - 1 / 2)) := by
  norm_num

private theorem finset_prod_le_prod_real {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_f := hf a (Finset.mem_insert_self a t)
      have ha_le := hfg a (Finset.mem_insert_self a t)
      have ht_f : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have ht_le := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul ha_le ht_le ht_f (le_trans ha_f ha_le)

/--
**Proved:** (Layer B — General Multi-Observer Bound) For `f ≥ 1`, positive `v : Fin f → ℝ`,
and `0 < B i`, `v i ≤ B i` for `i ≠ 0`, `(∏ i, v i) / (∏ i ∈ univ.erase ⟨0, hf⟩, B i) ≤ v ⟨0, hf⟩`.

**Intuition:** Isolates the conjugate ceiling `∏_{i ≠ 0} B_i` required when conjugate values may
exceed `1`.
-/
@[unconditional]
theorem layerB_multi_observer_lower_bound {f : ℕ} (hf : 1 ≤ f) (v B : Fin f → ℝ)
    (hv : ∀ i, 0 < v i) (hB_pos : ∀ i, i ≠ ⟨0, hf⟩ → 0 < B i)
    (hB_ub : ∀ i, i ≠ ⟨0, hf⟩ → v i ≤ B i) :
    (∏ i : Fin f, v i) / (∏ i ∈ Finset.univ.erase ⟨0, hf⟩, B i) ≤ v ⟨0, hf⟩ := by
  have hprod_v : ∏ i : Fin f, v i = v ⟨0, hf⟩ * ∏ i ∈ Finset.univ.erase ⟨0, hf⟩, v i :=
    (Finset.mul_prod_erase Finset.univ v (Finset.mem_univ _)).symm
  have hprod_le := finset_prod_le_prod_real (Finset.univ.erase ⟨0, hf⟩) v B
    (fun i _ => (hv i).le) (fun i hi => hB_ub i (Finset.mem_erase.mp hi).1)
  have hB_prod_pos : 0 < ∏ i ∈ Finset.univ.erase ⟨0, hf⟩, B i :=
    Finset.prod_pos fun i hi => hB_pos i (Finset.mem_erase.mp hi).1
  rw [div_le_iff₀ hB_prod_pos, hprod_v]
  exact mul_le_mul_of_nonneg_left hprod_le (hv ⟨0, hf⟩).le

/--
**Proved:** (Layer B — Automatic CM Inviolate-Disc Corollary) For `n ≥ 2` pairwise distinct
points inside the open unit disc at every observer `i : Fin f`, each Blaschke product
`v_i = ∏_{j < l} r_{jl} ^ 2` lies strictly in `(0, 1)`, yielding
`∏_i v_i ≤ v_0` (strictly when `f ≥ 2`) with no external conjugate bound.

**Intuition:** Simultaneous containment inside the open unit disc traps every conjugate factor in
`(0, 1)`, eliminating the external upper bound `B_i`.
-/
@[unconditional]
theorem layerB_cm_inviolate_disk_anticollapse {f n : ℕ} (hf : 1 ≤ f) (hn : 2 ≤ n)
    (a : Fin f → Fin n → ℂ) (hdisk : ∀ i j, ‖a i j‖ < 1)
    (hdist : ∀ i j l, j ≠ l → a i j ≠ a i l) :
    let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
    let v : Fin f → ℝ := fun i => ∏ p ∈ pairs, ‖(a i p.1 - a i p.2) / (1 - a i p.1 * star (a i p.2))‖ ^ 2
    (∀ i, 0 < v i ∧ v i < 1) ∧ (∏ i : Fin f, v i ≤ v ⟨0, hf⟩) ∧
    (2 ≤ f → ∏ i : Fin f, v i < v ⟨0, hf⟩) := by
  intro pairs v
  have hpairs_ne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
  have hbounds : ∀ i : Fin f, 0 < v i ∧ v i < 1 := by
    intro i
    have ht_pos : ∀ p ∈ pairs, 0 < ‖(a i p.1 - a i p.2) / (1 - a i p.1 * star (a i p.2))‖ ^ 2 :=
      fun p hp => (pseudo_hyperbolic_norm_sq_lt_one (hdisk i p.1) (hdisk i p.2)).2.2
        (hdist i p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2))
    have ht_lt1 : ∀ p ∈ pairs, ‖(a i p.1 - a i p.2) / (1 - a i p.1 * star (a i p.2))‖ ^ 2 < 1 :=
      fun p _ => (pseudo_hyperbolic_norm_sq_lt_one (hdisk i p.1) (hdisk i p.2)).2.1
    refine ⟨Finset.prod_pos ht_pos, ?_⟩
    obtain ⟨p₀, hp₀⟩ := hpairs_ne
    have hsplit : v i = ‖(a i p₀.1 - a i p₀.2) / (1 - a i p₀.1 * star (a i p₀.2))‖ ^ 2 *
        ∏ p ∈ pairs.erase p₀, ‖(a i p.1 - a i p.2) / (1 - a i p.1 * star (a i p.2))‖ ^ 2 :=
      (Finset.mul_prod_erase pairs
        (fun p => ‖(a i p.1 - a i p.2) / (1 - a i p.1 * star (a i p.2))‖ ^ 2) hp₀).symm
    have hrest_le : ∏ p ∈ pairs.erase p₀,
        ‖(a i p.1 - a i p.2) / (1 - a i p.1 * star (a i p.2))‖ ^ 2 ≤ 1 := by
      simpa using finset_prod_le_prod_real (pairs.erase p₀) _ (fun _ => 1)
        (fun _ _ => sq_nonneg _) (fun p hp => (ht_lt1 p (Finset.mem_erase.mp hp).2).le)
    rw [hsplit]
    calc _ ≤ ‖(a i p₀.1 - a i p₀.2) / (1 - a i p₀.1 * star (a i p₀.2))‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hrest_le (ht_pos p₀ hp₀).le
      _ < 1 := by simpa using ht_lt1 p₀ hp₀
  have hle : ∏ i : Fin f, v i ≤ v ⟨0, hf⟩ := by
    simpa using layerB_multi_observer_lower_bound hf v (fun _ => 1)
      (fun i => (hbounds i).1) (fun _ _ => zero_lt_one) (fun i _ => (hbounds i).2.le)
  have hlt : 2 ≤ f → ∏ i : Fin f, v i < v ⟨0, hf⟩ := fun hf2 => by
    have h1_mem : (⟨1, by omega⟩ : Fin f) ∈ Finset.univ.erase ⟨0, hf⟩ := by simp [Fin.ext_iff]
    have hrest2_le : ∏ i ∈ (Finset.univ.erase ⟨0, hf⟩).erase ⟨1, by omega⟩, v i ≤ 1 := by
      simpa using finset_prod_le_prod_real _ v (fun _ => 1)
        (fun i _ => (hbounds i).1.le) (fun i _ => (hbounds i).2.le)
    have hrest_lt1 : ∏ i ∈ Finset.univ.erase ⟨0, hf⟩, v i < 1 := by
      rw [← Finset.mul_prod_erase (Finset.univ.erase ⟨0, hf⟩) v h1_mem]
      calc _ ≤ v ⟨1, by omega⟩ * 1 := mul_le_mul_of_nonneg_left hrest2_le (hbounds _).1.le
        _ < 1 := by simpa using (hbounds ⟨1, by omega⟩).2
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ ⟨0, hf⟩)]
    calc _ < v ⟨0, hf⟩ * 1 := mul_lt_mul_of_pos_left hrest_lt1 (hbounds _).1
      _ = v ⟨0, hf⟩ := mul_one _
  exact ⟨hbounds, hle, hlt⟩

/--
**Proved:** (Layer C — Pell-Unit Negative Control) In `ℚ(√2)`, for all `m ≥ 1`,
`u₁ = √2 - 1` and `u₂ = -√2 - 1` satisfy `u₁ ^ m * u₂ ^ m = (-1) ^ m`,
`(u₁ ^ m) ^ 2 * (u₂ ^ m) ^ 2 = 1`, `∀ p, padicLogNorm p 1 = 0`,
`0 < (u₁ ^ m) ^ 2 < (1 / 4) ^ m`, and `1 < |u₂ ^ m|` (escaping the unit disc).

**Intuition:** Shows why conjugate unit-disc containment in Layer B is essential: a unit norm
`N = 1` cannot prevent archimedean collapse when a conjugate leaves the open unit disc.
-/
@[unconditional]
theorem layerC_pell_unit_negative_control {m : ℕ} (hm : 1 ≤ m) :
    let u₁ : ℝ := Real.sqrt 2 - 1
    let u₂ : ℝ := -Real.sqrt 2 - 1
    (u₁ ^ m * u₂ ^ m = (-1 : ℝ) ^ m) ∧ ((u₁ ^ m) ^ 2 * (u₂ ^ m) ^ 2 = 1) ∧
    (∀ p : ℕ, padicLogNorm p 1 = 0) ∧
    (0 < (u₁ ^ m) ^ 2 ∧ (u₁ ^ m) ^ 2 < (1 / 4 : ℝ) ^ m) ∧ (1 < |u₂ ^ m|) := by
  intro u₁ u₂
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt : (11 / 8 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hnorm_a2 : u₁ ^ m * u₂ ^ m = (-1 : ℝ) ^ m := by
    rw [← mul_pow]; congr 1; dsimp [u₁, u₂]; nlinarith
  have hnorm_r2 : (u₁ ^ m) ^ 2 * (u₂ ^ m) ^ 2 = 1 := by
    calc (u₁ ^ m) ^ 2 * (u₂ ^ m) ^ 2 = (u₁ ^ m * u₂ ^ m) ^ 2 := by ring
      _ = ((-1 : ℝ) ^ m) ^ 2 := by rw [hnorm_a2]
      _ = ((-1 : ℝ) ^ 2) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = 1 := by norm_num
  have hlt : (u₁ ^ m) ^ 2 < (1 / 4 : ℝ) ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_lt_pow_left₀ (by dsimp [u₁]; nlinarith) (sq_nonneg u₁) (by omega)
  have hσ2 : 1 < |u₂ ^ m| := by
    rw [abs_pow, show |u₂| = Real.sqrt 2 + 1 by dsimp [u₂]; rw [abs_of_neg (by linarith)]; ring]
    exact one_lt_pow₀ (by linarith) (by omega)
  exact ⟨hnorm_a2, hnorm_r2, padicLogNorm_one,
    ⟨sq_pos_of_pos (pow_pos (by dsimp [u₁]; linarith) m), hlt⟩, hσ2⟩

/-! ## Part 7: Headline Synthesis Theorem
-/

/--
**Proved:** Bundles the additive and multiplicative scalar adelic product formulas on `ℚˣ`
(with the omitted-prime negative control at `q = 2, S = ∅`), the all-places anti-collapse lower
bound (and integral case), the rational `n = 2` Cauchy–Blaschke discriminant positivity and lower
bound, the sharp divisibility `240 ∣ (p ^ 4 - 1)` for all primes `p > 5`, the exact unimodular
Smith reductions of `H1 q`, `H2 q`, and `restrictedGram q k` (`k ≥ 1`) over `ℤ`, the
modulo-`{2, 3, 5}` kernel collapse of `H1 (p ^ 2)`, the modulo-`7` non-degeneracy control at
`p = 11`, the `2 × 2` and `(k + 1) × (k + 1)` ambient identity-minor contrasts, the abstract
all-places Gram height lower bound, the complex pseudo-hyperbolic unit-disc bound, and the
`ℚ(√2)` Pell-unit negative control into one `@[unconditional]` certificate.

**Intuition:** Keeps all places active for exact scalar balance, height bounds, and denominator
control, exposes the exact arithmetic rank loss introduced by Gram compression at all depths,
and verifies why simultaneous unit-disc containment prevents archimedean collapse across
conjugate observers.
-/
@[unconditional]
theorem all_places_product_formula_and_gram_degeneracy_headline :
    (∀ (q : ℚˣ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport q ⊆ S →
        archLogNorm q + ∑ p ∈ S, padicLogNorm p q = 0 ∧
        |((q : ℚ) : ℝ)| * ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (q : ℚ))) = 1) ∧
    (archLogNorm twoUnit + ∑ p ∈ (∅ : Finset ℕ), padicLogNorm p twoUnit = Real.log 2 ∧
        archLogNorm twoUnit + ∑ p ∈ (∅ : Finset ℕ), padicLogNorm p twoUnit ≠ 0) ∧
    (∀ (q : ℚˣ) (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport q ⊆ S →
        (∀ p ∈ S, -(e p : ℤ) ≤ padicValRat p (q : ℚ)) →
        ∏ p ∈ S, (p : ℝ) ^ (-(e p : ℤ)) ≤ |((q : ℚ) : ℝ)|) ∧
    (∀ (q : ℚˣ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport q ⊆ S →
        (∀ p ∈ S, 0 ≤ padicValRat p (q : ℚ)) → 1 ≤ |((q : ℚ) : ℝ)|) ∧
    (∀ (a0 a1 : ℚ), a0 ≠ a1 → |a0| < 1 → |a1| < 1 →
        (szegoMatrix2Q a0 a1).det = szegoDet2Q a0 a1 ∧ 0 < szegoDet2Q a0 a1) ∧
    (∀ (m0 m1 : ℤ) (d : ℕ), m0 ≠ m1 → 0 < d → m0.natAbs < d → m1.natAbs < d →
        (1 : ℚ) / ((d : ℚ) ^ 2 * ((d : ℚ) ^ 2 - (m0 : ℚ) ^ 2) * ((d : ℚ) ^ 2 - (m1 : ℚ) ^ 2)) ≤
          szegoDet2Q ((m0 : ℚ) / (d : ℚ)) ((m1 : ℚ) / (d : ℚ))) ∧
    ((∀ p : ℕ, p.Prime → 5 < p → 240 ∣ (p ^ 4 - 1)) ∧
        Nat.gcd (7 ^ 4 - 1) (11 ^ 4 - 1) = 240) ∧
    (∀ q : ℤ,
        (H1 q).det = q ^ 2 - 1 ∧ (U1 q).det = 1 ∧ (V1 q).det = 1 ∧
        U1 q * H1 q * V1 q = Matrix.diagonal ![1, q ^ 2 - 1]) ∧
    (∀ q : ℤ,
        (H2 q).det = q ^ 2 * (q ^ 2 - 1) ^ 2 ∧ (U2 q).det = -1 ∧ (V2 q).det = -1 ∧
        U2 q * H2 q * V2 q = Matrix.diagonal ![1, q ^ 2 - 1, q ^ 2 * (q ^ 2 - 1)]) ∧
    (∀ (p ℓ : ℕ), p.Prime → 5 < p → ℓ ∈ ({2, 3, 5} : Finset ℕ) →
        (H1R ((p : ZMod ℓ) ^ 2)).det = 0 ∧
        (![(1 : ZMod ℓ), -((p : ZMod ℓ) ^ 2)] : Fin 2 → ZMod ℓ) ≠ 0 ∧
        (H1R ((p : ZMod ℓ) ^ 2)).mulVec ![(1 : ZMod ℓ), -((p : ZMod ℓ) ^ 2)] = 0) ∧
    (H1R ((11 : ZMod 7) ^ 2)).det ≠ 0 ∧
    (∀ (ℓ : ℕ), ℓ ∈ ({2, 3, 5, 7} : Finset ℕ) →
        (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).det = 1 ∧
        ∀ v : Fin 2 → ZMod ℓ, (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).mulVec v = 0 → v = 0) ∧
    (∀ (G_inf : ℚˣ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport G_inf ⊆ S →
        ∀ (e g : ℕ → ℝ) (k δ g_tot : ℝ), 0 ≤ k →
        (∀ p ∈ S, padicLogNorm p G_inf ≤ 2 * e p + k * g p) →
        (∑ p ∈ S, e p ≤ δ) → (∑ p ∈ S, g p ≤ g_tot) →
        -2 * δ - k * g_tot ≤ archLogNorm G_inf) ∧
    (∀ (q : ℤ) (k : ℕ), 1 ≤ k →
        ∃ U V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ,
          (U.det = 1 ∨ U.det = -1) ∧ (V.det = 1 ∨ V.det = -1) ∧
          U * restrictedGram q k * V = Matrix.diagonal (smithDiagH q k)) ∧
    (∀ (p k : ℕ), 2 ≤ p →
        (Matrix.of (fun i j : Fin (k + 1) =>
          if p ^ j.val ∣ ((residualGeneratorPair p k i).1).1.val ∧
             p ^ (k - j.val) ∣ ((residualGeneratorPair p k i).2).2.val
          then (1 : ℤ) else 0)) = 1) ∧
    (∀ (a b : ℂ), ‖a‖ < 1 → ‖b‖ < 1 →
        1 - a * star b ≠ 0 ∧ ‖(a - b) / (1 - a * star b)‖ ^ 2 < 1) ∧
    (∀ (m : ℕ), 1 ≤ m →
        let u₁ : ℝ := Real.sqrt 2 - 1; let u₂ : ℝ := -Real.sqrt 2 - 1
        (u₁ ^ m * u₂ ^ m = (-1 : ℝ) ^ m) ∧
        (0 < (u₁ ^ m) ^ 2 ∧ (u₁ ^ m) ^ 2 < (1 / 4 : ℝ) ^ m) ∧ (1 < |u₂ ^ m|)) :=
  ⟨fun q S hp hs => ⟨scalar_product_formula_add q S hp hs, scalar_product_formula_mul q S hp hs⟩,
   omitted_prime_negative_control,
   arch_abs_ge_prod_pow_neg,
   arch_abs_ge_one_of_nonneg_padicVal,
   fun _ _ hne h0 h1 => ⟨szegoMatrix2Q_det_eq h0 h1, szegoDet2Q_pos hne h0 h1⟩,
   fun _ _ _ hne hd h0 h1 => szegoDet2Q_div_lower_bound hne hd h0 h1,
   ⟨fun _ hp h5 => dvd_240_pow_four_sub_one hp h5, gcd_7_11_pow_four_sub_one⟩,
   H1_smith_reduction,
   H2_smith_reduction,
   fun _ _ hp h5 hℓ => H1_mod_collapse hp h5 hℓ,
   H1_mod_seven_nondegenerate,
   fun ℓ _ => ambient_identity_minor_nondegenerate (ZMod ℓ),
   fun G_inf S hp hsub e g k δ g_tot hk hloc he hg =>
     gram_height_lower_bound G_inf S hp hsub e g k δ g_tot hk hloc he hg,
   fun q _ hk => restrictedGram_smith_diagonal q hk,
   fun _ _ hp => (ambient_incidence_identity_minor hp).2.2,
   fun _ _ ha hb => ⟨(pseudo_hyperbolic_norm_sq_lt_one ha hb).1,
     (pseudo_hyperbolic_norm_sq_lt_one ha hb).2.1⟩,
   fun _ hm => let h := layerC_pell_unit_negative_control hm; ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩⟩

end UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
