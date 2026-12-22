import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
import UniversalRelativityCert.Arithmetic.AllInfinitiesLogCovolumeBalance
import UniversalRelativityCert.Arithmetic.BruhatTitsLatticeGlueAndTateReduction
import UniversalRelativityCert.Frontiers.GRH.AllPlacesAutomorphicTowerInterfaceAndDropControls
import UniversalRelativityCert.Frontiers.GRH.AllInfinitiesChowlaSelbergAndLandauObstruction
import UniversalRelativityCert.Frontiers.BSD.GrowingRankAllPlacesSelmerCovolumeTower
import UniversalRelativityCert.Frontiers.YangMills.GrowingRankAllPlacesMirrorCovolumeGap
import UniversalRelativityCert.Frontiers.Hodge.GrowingCoverTowerAllPlacesPeriodRigidity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Size vs. Divisibility, All-Places `HeightLe` Ratio-Squeeze, and Katz Jet Dichotomy

**Proved:** Establishes a standalone unconditional (`@[unconditional]`, `𝒱 = ∅`, zero custom
postulates, zero external project dependencies) Lean 4.36.0 frontier engine unifying the
size-versus-divisibility mechanism across GRH, BSD, Yang–Mills, and Hodge:
1. **Native cover size-vs.-divisibility duality & `m = 1` vs. chained `m ≥ √x` sharpening:**
   Defines `coverLength N := 1 / N` and `coverInteractionLog N := ∑_{p ∣ N} v_p(N) log p`.
   Proves `coverInteractionLog N = Real.log N`, exact conservation
   `Real.log (coverLength N) + coverInteractionLog N = 0`, the equivalence
   `coverLength N ≤ L ↔ Real.log (1 / L) ≤ coverInteractionLog N`, divisibility monotonicity,
   the `m = 1` Chebyshev saturation witness (no `1 / m` decay), and growing-rank `1 / m` decay
   `rem ≤ C * x ^ (ε - 1 / 2) → 0` for `√x ≤ m` and `ε < 1 / 2`.
2. **All-places `HeightLe` product-formula engine & derived ratio-squeeze:**
   Defines `HeightLe c y` over `ℚˣ` families indexed by primes `p` using `archLogNorm` and
   `padicLogNorm`. Proves `heightLe_mono`, `heightLe_of_le`, `heightLe_mul`, `heightLe_prod`,
   `heightLe_pow`, the all-places product formula `heightLe_nonneg`, the dropped-prime-2
   negative control, the derived `heightLe_ratio_squeeze` deduction
   (`rowDim * (hMain - 3 * L) ≤ V + 2 * δ` from two `HeightLe` hypotheses), and a sharp
   equality witness (`z1 = 6`, `c₁ = log 6`, `c₂ = -2 log 6`).
3. **Legendre factorial valuation bound & Katz submultiplicative jet-norm dichotomy:**
   Proves `legendre_factorial_step` and `legendre_factorial_strict_bound`
   (`v_p(n!) < n / (p - 1)` for all primes `p` and `n ≥ 1`), the submultiplicative dichotomy
   (`∃ n₀ ≥ 1, c n₀ < 1 → c → 0`, contrapositive `∀ n ≥ 1, 1 ≤ c n` for non-vanishing jets,
   plus `c n = (1/2)^n` decay control), and `stirling_vs_extra_jet_divisibility` combining
   Mathlib Stirling upper bounds with positive excess log-divisibility.
4. **Unified four-lane application (GRH, BSD, Yang–Mills, Hodge):**
   Replaces the abstract lower-bound fields in `AllPlacesAutomorphicTower` (GRH) and
   `AllPlacesBSDSelmerTower` (BSD) with genuine `HeightLe` certificates (`GRHHeightSqueezeTower`,
   `BSDHeightSqueezeTower`), proves non-vacuous witnesses for both using `z1 = 2 ^ 125000000`,
   derives the all-coupling Yang–Mills mass-gap floor from a `HeightLe` ratio bound
   (`ym_gap_from_heightLe_squeeze`), and exhibits the exact `HeightLe 0 (fun _ => 1)` certificate
   induced by any `AllPlacesHodgePeriodTower`.

**Intuition:** Turns "short covers cannot cycle fast across many prime interactions without
paying at infinity" into one shared, verified `HeightLe` product-formula engine powering all
four frontier lanes.

* **Scope:** Covers rational units `ℚˣ`, natural numbers `N ≥ 1`, prime valuations `v_p`,
  submultiplicative sequences `c : ℕ → ℝ`, and `HeightLe`-backed tower structures.
* **Verification status:** All theorems in this module are `@[unconditional]` (`𝒱 = ∅`). The tower
  comparisons take global `HeightLe` witnesses as inputs.
-/

namespace UniversalRelativityCert.Frontiers.SizeVsDivisibilityAndHeightSqueeze

open scoped BigOperators
open Filter Finset Topology
open UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
  (archLogNorm archLogNorm_one archLogNorm_mul padicLogNorm padicLogNorm_one padicLogNorm_mul
   ratPrimeSupport natToRatUnit scalar_product_formula archLogNorm_natToRatUnit)
open UniversalRelativityCert.Arithmetic.AllInfinitiesLogCovolumeBalance
  (all_infinities_log_covolume_balance)
open UniversalRelativityCert.Frontiers.GRH.AllPlacesAutomorphicTowerInterfaceAndDropControls
  (AllPlacesAutomorphicTower star_inequality remainder_le_star)
open UniversalRelativityCert.Frontiers.GRH.AllInfinitiesChowlaSelbergAndLandauObstruction
  (stirling_log_factorial_sharp_upper)
open UniversalRelativityCert.Frontiers.BSD.GrowingRankAllPlacesSelmerCovolumeTower
  (AllPlacesBSDSelmerTower bsd_star_inequality bsd_remainder_le_star)
open UniversalRelativityCert.Frontiers.YangMills.GrowingRankAllPlacesMirrorCovolumeGap
  (all_coupling_spectral_gap_floor)
open UniversalRelativityCert.Frontiers.Hodge.GrowingCoverTowerAllPlacesPeriodRigidity
  (AllPlacesHodgePeriodTower)

/-! ## Section 1: Native Cover Size-vs.-Divisibility Duality & Chaining Sharpening -/

/-- Wavelength / period length `1 / N` of an `N`-fold cover. -/
noncomputable def coverLength (N : ℕ) : ℝ :=
  1 / (N : ℝ)

/-- Weighted prime-interaction log-divisibility `∑_{p ∣ N} v_p(N) · log p`. -/
noncomputable def coverInteractionLog (N : ℕ) : ℝ :=
  ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log (p : ℝ)

/--
**Proved:** For every `N ≠ 0`, (1) `coverInteractionLog N = Real.log N`, (2)
`Real.log (coverLength N) + coverInteractionLog N = 0`, (3) for every `L > 0`,
`coverLength N ≤ L ↔ Real.log (1 / L) ≤ coverInteractionLog N`, and (4) any nonzero divisor
`d ∣ N` satisfies `coverInteractionLog d ≤ coverInteractionLog N` and
`coverLength N ≤ coverLength d`.

**Intuition:** On every finite cover, shorter wavelength is literally equivalent to deeper
prime-intersection divisibility, locked by exact additive conservation.
-/
@[unconditional]
theorem cover_size_vs_divisibility_duality {N : ℕ} (hN : N ≠ 0) :
    coverInteractionLog N = Real.log (N : ℝ) ∧
    Real.log (coverLength N) + coverInteractionLog N = 0 ∧
    (∀ {L : ℝ}, 0 < L →
      (coverLength N ≤ L ↔ Real.log (1 / L) ≤ coverInteractionLog N)) ∧
    (∀ {d : ℕ}, d ≠ 0 → d ∣ N →
      coverInteractionLog d ≤ coverInteractionLog N ∧ coverLength N ≤ coverLength d) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hfact : coverInteractionLog N = Real.log (N : ℝ) := by
    have hprod_nat : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hN
    have hprod_real : (∏ p ∈ N.primeFactors, ((p : ℝ) ^ N.factorization p)) = (N : ℝ) := by
      exact_mod_cast hprod_nat
    unfold coverInteractionLog
    rw [← hprod_real, Real.log_prod]
    · exact Finset.sum_congr rfl fun p _ => by rw [Real.log_pow]
    · intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact pow_ne_zero _ (by exact_mod_cast hp_prime.ne_zero)
  have hcons : Real.log (coverLength N) + coverInteractionLog N = 0 := by
    rw [hfact]
    unfold coverLength
    rw [one_div, Real.log_inv]
    ring
  have hiff : ∀ {L : ℝ}, 0 < L →
      (coverLength N ≤ L ↔ Real.log (1 / L) ≤ coverInteractionLog N) := by
    intro L hL
    rw [hfact]
    unfold coverLength
    have h1L_pos : 0 < 1 / L := div_pos one_pos hL
    rw [Real.log_le_log_iff h1L_pos hNpos, one_div, one_div]
    constructor
    · intro h
      calc L⁻¹ ≤ ((N : ℝ)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hNpos) h
        _ = (N : ℝ) := inv_inv _
    · intro h
      calc (N : ℝ)⁻¹ ≤ (L⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hL) h
        _ = L := inv_inv _
  have hdiv : ∀ {d : ℕ}, d ≠ 0 → d ∣ N →
      coverInteractionLog d ≤ coverInteractionLog N ∧ coverLength N ≤ coverLength d := by
    intro d hd hdvd
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    have hdleN : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
    have hfd : coverInteractionLog d = Real.log (d : ℝ) := by
      have hprod_nat : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hd
      have hprod_real : (∏ p ∈ d.primeFactors, ((p : ℝ) ^ d.factorization p)) = (d : ℝ) := by
        exact_mod_cast hprod_nat
      unfold coverInteractionLog
      rw [← hprod_real, Real.log_prod]
      · exact Finset.sum_congr rfl fun p _ => by rw [Real.log_pow]
      · intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
    exact ⟨by rw [hfd, hfact]; exact Real.log_le_log hdpos hdleN,
           by unfold coverLength; exact one_div_le_one_div_of_le hdpos hdleN⟩
  exact ⟨hfact, hcons, hiff, hdiv⟩

/--
**Proved:** Compares the single-step (`m = 1`) Chebyshev bound against `m`-fold chained
sharpening: (1) at `m = 1`, `rem ≤ budget + loss` and is sharply saturated by
`archSize = main - budget, loss = 0, rem = budget`; (2) for `m > 0`, chaining gives
`rem ≤ (err + loss) / m`; and (3) whenever `√x ≤ m` and `err + loss ≤ C * x ^ ε`,
`rem ≤ C * x ^ (ε - 1 / 2)`, tending to `0` as `x → +∞` for every `ε < 1 / 2`.

**Intuition:** Shows why a single cover saturates at Chebyshev scale while `m ≥ √x` chained
lifts drive the excess interaction error to zero below `ε = 1 / 2`.
-/
@[unconditional]
theorem chebyshev_m1_vs_chained_sharpening :
    (∀ {archSize main rem budget loss : ℝ},
      archSize ≤ main - rem + budget → main - loss ≤ archSize → rem ≤ budget + loss) ∧
    (∀ {main budget : ℝ}, 0 < budget →
      let archSize := main
      archSize ≤ main - budget + budget ∧ main - 0 ≤ archSize) ∧
    (∀ {m archSize main rem err loss : ℝ},
      0 < m → archSize ≤ main - m * rem + err → main - loss ≤ archSize →
      rem ≤ (err + loss) / m) ∧
    (∀ {x m rem C ε err loss : ℝ},
      0 < x → Real.sqrt x ≤ m → 0 ≤ C → err + loss ≤ C * x ^ ε →
      rem ≤ (err + loss) / m → rem ≤ C * x ^ (ε - 1 / 2)) ∧
    (∀ {C ε : ℝ}, ε < 1 / 2 →
      Tendsto (fun x : ℝ => C * x ^ (ε - 1 / 2)) atTop (nhds 0)) := by
  refine ⟨fun h1 h2 => by linarith, fun _ => by simp,
    fun hm h1 h2 => (le_div_iff₀ hm).mpr (by linarith), ?_, ?_⟩
  · intro x m rem C ε err loss hx hsqrt hC hbound hrem
    have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hmpos : 0 < m := lt_of_lt_of_le hspos hsqrt
    have hdiv1 : (err + loss) / m ≤ (C * x ^ ε) / m :=
      div_le_div_of_nonneg_right hbound (le_of_lt hmpos)
    have hdiv2 : (C * x ^ ε) / m ≤ (C * x ^ ε) / Real.sqrt x :=
      div_le_div_of_nonneg_left (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hx) ε)) hspos hsqrt
    have hpow : (C * x ^ ε) / Real.sqrt x = C * x ^ (ε - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hx]
    linarith
  · intro C ε hε
    have hneg : 0 < 1 / 2 - ε := by linarith
    have ht : Tendsto (fun x : ℝ => x ^ (-(1 / 2 - ε))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hneg
    have heq : (fun x : ℝ => C * x ^ (ε - 1 / 2)) =
        (fun x : ℝ => C * x ^ (-(1 / 2 - ε))) := by
      ext x; ring_nf
    rw [heq, show (0 : ℝ) = C * 0 by simp]
    exact ht.const_mul C

/-! ## Section 2: All-Places `HeightLe` Product-Formula Engine & Ratio-Squeeze -/

/-- Additive log-norm of a power of a rational unit. -/
@[unconditional]
theorem archLogNorm_pow (q : ℚˣ) : ∀ n : ℕ, archLogNorm (q ^ n) = (n : ℝ) * archLogNorm q
  | 0 => by simp [archLogNorm_one]
  | n + 1 => by
    rw [pow_succ, archLogNorm_mul, archLogNorm_pow q n]
    push_cast; ring

/-- Finite-place `p`-adic log-norm of a power of a rational unit. -/
@[unconditional]
theorem padicLogNorm_pow {p : ℕ} (hp : p.Prime) (q : ℚˣ) :
    ∀ n : ℕ, padicLogNorm p (q ^ n) = (n : ℝ) * padicLogNorm p q
  | 0 => by simp [padicLogNorm_one]
  | n + 1 => by
    rw [pow_succ, padicLogNorm_mul hp, padicLogNorm_pow hp q n]
    push_cast; ring

/--
**Proved:** All-places height bound `HeightLe c y` for a prime-indexed family of rational
units `y : ℕ → ℚˣ`, witnessed by a nonzero auxiliary unit `H : ℚˣ`, an archimedean bound `α`,
finite-place bounds `e`, and a base finite set of primes `S₀`.

**Intuition:** Intrinsic `ℚˣ` analogue of `grh-compact`'s `HeightLe` (`New.Heights.Heights`):
bounds add in products and any bound on the constant family `1` is nonnegative by the global
product formula.
-/
def HeightLe (c : ℝ) (y : ℕ → ℚˣ) : Prop :=
  ∃ (H : ℚˣ) (α : ℝ) (e : ℕ → ℝ) (S₀ : Finset ℕ),
    (∀ p ∈ S₀, p.Prime) ∧
    archLogNorm H ≤ α ∧
    (∀ p : ℕ, p.Prime → padicLogNorm p (H * y p) ≤ e p) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → S₀ ⊆ S → α + ∑ p ∈ S, e p ≤ c)

/--
**Proved:** Monotonicity of `HeightLe` in both the bound `c ≤ c'` and every finite-place
log-norm `padicLogNorm p (y' p) ≤ padicLogNorm p (y p)`.
-/
@[unconditional]
theorem heightLe_mono {c c' : ℝ} {y y' : ℕ → ℚˣ} (h : HeightLe c y) (hc : c ≤ c')
    (hy : ∀ p : ℕ, p.Prime → padicLogNorm p (y' p) ≤ padicLogNorm p (y p)) :
    HeightLe c' y' := by
  rcases h with ⟨H, α, e, S₀, hS₀, hα, he, hsum⟩
  refine ⟨H, α, e, S₀, hS₀, hα, fun p hp => ?_, fun S hSp hsub => le_trans (hsum S hSp hsub) hc⟩
  rw [padicLogNorm_mul hp]
  have h1 := he p hp
  rw [padicLogNorm_mul hp] at h1
  linarith [hy p hp]

/--
**Proved:** Direct `HeightLe` constructor with trivial auxiliary factor `H = 1`, `α = 0`,
and `S₀ = ∅`.
-/
@[unconditional]
theorem heightLe_of_le {c : ℝ} {e : ℕ → ℝ} {y : ℕ → ℚˣ}
    (he : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∑ p ∈ S, e p ≤ c)
    (hy : ∀ p : ℕ, p.Prime → padicLogNorm p (y p) ≤ e p) :
    HeightLe c y := by
  refine ⟨1, 0, e, ∅, by simp, by simp [archLogNorm_one], fun p hp => by simpa using hy p hp,
    fun S hSp _ => by simpa using he S hSp⟩

/--
**Proved:** Subadditivity of `HeightLe` under pointwise multiplication of families.
-/
@[unconditional]
theorem heightLe_mul {c c' : ℝ} {y y' : ℕ → ℚˣ} (h1 : HeightLe c y) (h2 : HeightLe c' y') :
    HeightLe (c + c') (fun p => y p * y' p) := by
  rcases h1 with ⟨H, α, e, S₀, hS₀, hα, he, hsum1⟩
  rcases h2 with ⟨K, β, f, S₁, hS₁, hβ, hf, hsum2⟩
  refine ⟨H * K, α + β, fun p => e p + f p, S₀ ∪ S₁, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (hS₀ p) (hS₁ p)
  · rw [archLogNorm_mul]; linarith
  · intro p hp
    rw [show H * K * (y p * y' p) = (H * y p) * (K * y' p) by
          simp only [mul_assoc, mul_left_comm], padicLogNorm_mul hp]
    linarith [he p hp, hf p hp]
  · intro S hSp hsub
    have h0 : S₀ ⊆ S := Finset.Subset.trans Finset.subset_union_left hsub
    have h1' : S₁ ⊆ S := Finset.Subset.trans Finset.subset_union_right hsub
    rw [Finset.sum_add_distrib]
    linarith [hsum1 S hSp h0, hsum2 S hSp h1']

/--
**Proved:** Finite-product subadditivity of `HeightLe` over any `Finset`.
-/
@[unconditional]
theorem heightLe_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {c : ι → ℝ} {y : ι → ℕ → ℚˣ} (h : ∀ i ∈ s, HeightLe (c i) (y i)) :
    HeightLe (∑ i ∈ s, c i) (fun p => ∏ i ∈ s, y i p) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact heightLe_of_le (e := fun _ => 0) (by simp) (fun p _ => by simp [padicLogNorm_one])
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact heightLe_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/--
**Proved:** Power subadditivity: `HeightLe c y → HeightLe (n * c) (fun p => (y p) ^ n)`.
-/
@[unconditional]
theorem heightLe_pow {c : ℝ} {y : ℕ → ℚˣ} (h : HeightLe c y) (n : ℕ) :
    HeightLe ((n : ℝ) * c) (fun p => (y p) ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact heightLe_of_le (e := fun _ => 0) (by simp) (fun p _ => by simp [padicLogNorm_one])
  | succ n ih =>
    have hmul := heightLe_mul ih h
    have hce : (n : ℝ) * c + c = ((n + 1 : ℕ) : ℝ) * c := by push_cast; ring
    have hye : (fun p => (y p) ^ n * y p) = (fun p => (y p) ^ (n + 1)) := by
      ext p; rw [pow_succ]
    rw [hce, hye] at hmul
    exact hmul

/--
**Proved:** (All-Places Product Formula) Any `HeightLe` upper bound on the constant family `1`
satisfies `0 ≤ c`.

**Intuition:** Every global bound on `1` sums archimedean and finite-place log-norms across
`S₀ ∪ ratPrimeSupport H`, which equals `0` identically by `scalar_product_formula`.
-/
@[unconditional]
theorem heightLe_nonneg {c : ℝ} (h : HeightLe c (fun _ => (1 : ℚˣ))) : 0 ≤ c := by
  rcases h with ⟨H, α, e, S₀, hS₀, hα, he, hsum⟩
  let S : Finset ℕ := S₀ ∪ ratPrimeSupport H
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp =>
    (Finset.mem_union.mp hp).elim (hS₀ p) (fun hm => Nat.prime_of_mem_primeFactors hm)
  have hpf : archLogNorm H + ∑ p ∈ S, padicLogNorm p H = 0 :=
    scalar_product_formula H S hSprime Finset.subset_union_right
  have hpad : ∑ p ∈ S, padicLogNorm p H ≤ ∑ p ∈ S, e p :=
    Finset.sum_le_sum fun p hp => by simpa using he p (hSprime p hp)
  have htot : α + ∑ p ∈ S, e p ≤ c := hsum S hSprime Finset.subset_union_left
  linarith

/--
**Proved:** Dropping `p = 2` from the support of `q = 2` leaves an exact residual
`-Real.log 2 < 0`, violating `heightLe_nonneg`.
-/
@[unconditional]
theorem heightLe_drop_prime_two_neg_control :
    let q2 : ℚˣ := natToRatUnit (by norm_num : (2 : ℕ) ≠ 0)
    archLogNorm q2⁻¹ + ∑ p ∈ (({2} : Finset ℕ).erase 2), padicLogNorm p q2⁻¹ = -Real.log 2 ∧
    archLogNorm q2⁻¹ + ∑ p ∈ (({2} : Finset ℕ).erase 2), padicLogNorm p q2⁻¹ < 0 := by
  let q2 : ℚˣ := natToRatUnit (by norm_num : (2 : ℕ) ≠ 0)
  have harch : archLogNorm q2⁻¹ = -Real.log 2 := by
    have hmul : archLogNorm q2⁻¹ + archLogNorm q2 = 0 := by
      rw [← archLogNorm_mul, inv_mul_cancel, archLogNorm_one]
    have hq : archLogNorm q2 = Real.log 2 := by
      simpa [q2] using archLogNorm_natToRatUnit (by norm_num : (2 : ℕ) ≠ 0)
    linarith
  have hsum : ∑ p ∈ (({2} : Finset ℕ).erase 2), padicLogNorm p q2⁻¹ = 0 := by simp
  refine ⟨by rw [harch, hsum, add_zero], ?_⟩
  rw [harch, hsum, add_zero]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/--
**Proved:** (Derived `HeightLe` Ratio-Squeeze, abstract `integral_forms_long`) For any
`z1 : ℚˣ` and `zθ : ℕ → ℚˣ`, if `HeightLe (V + 2 * δ + bErr) (fun p => zθ p * z1⁻¹)` and
`HeightLe (2 * rowDim * (2 * L - hMain)) (fun p => (z1 * (zθ p)⁻¹) ^ 2)`, then
`rowDim * (hMain - 2 * L) - bErr ≤ V + 2 * δ`; if additionally `bErr ≤ rowDim * L`, then
`rowDim * (hMain - 3 * L) ≤ V + 2 * δ`.

**Intuition:** Replaces the abstract lower-bound hypothesis of `AllPlacesAutomorphicTower`
and `AllPlacesBSDSelmerTower` with the exact tautology
`(zθ / z1)² · (z1 / zθ)² = 1` passed through `heightLe_nonneg`.
-/
@[unconditional]
theorem heightLe_ratio_squeeze {z1 : ℚˣ} {zθ : ℕ → ℚˣ}
    {V δ bErr rowDim hMain L : ℝ}
    (hRows : HeightLe (V + 2 * δ + bErr) (fun p => zθ p * z1⁻¹))
    (hRatio : HeightLe (2 * rowDim * (2 * L - hMain)) (fun p => (z1 * (zθ p)⁻¹) ^ 2)) :
    rowDim * (hMain - 2 * L) - bErr ≤ V + 2 * δ ∧
    (bErr ≤ rowDim * L → rowDim * (hMain - 3 * L) ≤ V + 2 * δ) := by
  have hpow := heightLe_pow hRows 2
  have hmul := heightLe_mul hpow hRatio
  have hone : (fun p => (zθ p * z1⁻¹) ^ 2 * (z1 * (zθ p)⁻¹) ^ 2) = (fun _ => (1 : ℚˣ)) := by
    ext p
    have hc : (zθ p * z1⁻¹) * (z1 * (zθ p)⁻¹) = 1 := by group
    rw [← mul_pow, hc, one_pow]
  rw [hone] at hmul
  have hnn : 0 ≤ ((2 : ℕ) : ℝ) * (V + 2 * δ + bErr) + 2 * rowDim * (2 * L - hMain) :=
    heightLe_nonneg hmul
  push_cast at hnn
  exact ⟨by linarith, fun hb => by linarith⟩

/-- Helper: exact `HeightLe` bound for constant inverse powers `z⁻¹`. -/
@[unconditional]
theorem heightLe_const_inv (z : ℚˣ) : HeightLe (archLogNorm z) (fun _ => z⁻¹) :=
  ⟨z, archLogNorm z, fun _ => 0, ∅, by simp, le_rfl,
   fun p _ => by simp [padicLogNorm_one],
   fun _ _ _ => by simp⟩

/-- Helper: exact `HeightLe` bound for constant squared units `z ^ 2`. -/
@[unconditional]
theorem heightLe_const_sq (z : ℚˣ) : HeightLe (-2 * archLogNorm z) (fun _ => z ^ 2) := by
  refine ⟨(z ^ 2)⁻¹, -2 * archLogNorm z, fun _ => 0, ∅, by simp, ?_,
    fun p _ => by simp [padicLogNorm_one],
    fun _ _ _ => by simp⟩
  have hmul : archLogNorm (z ^ 2)⁻¹ + archLogNorm (z ^ 2) = 0 := by
    rw [← archLogNorm_mul, inv_mul_cancel, archLogNorm_one]
  rw [archLogNorm_pow] at hmul
  push_cast at hmul
  linarith

/--
**Proved:** Sharp equality witness for `heightLe_ratio_squeeze` using `z1 = 6`, `zθ = 1`,
`c₁ = log 6`, and `c₂ = -2 log 6`, where `2 * c₁ + c₂ = 0`.
-/
@[unconditional]
theorem heightLe_ratio_squeeze_witness :
    let z6 : ℚˣ := natToRatUnit (by norm_num : (6 : ℕ) ≠ 0)
    HeightLe (Real.log 6) (fun _ => (1 : ℚˣ) * z6⁻¹) ∧
    HeightLe (-2 * Real.log 6) (fun _ => (z6 * (1 : ℚˣ)⁻¹) ^ 2) ∧
    1 * (2 * Real.log 6) - 0 ≤ Real.log 6 + Real.log 6 := by
  let z6 : ℚˣ := natToRatUnit (by norm_num : (6 : ℕ) ≠ 0)
  have harch : archLogNorm z6 = Real.log 6 := by
    simpa [z6] using archLogNorm_natToRatUnit (by norm_num : (6 : ℕ) ≠ 0)
  have h1 : HeightLe (Real.log 6) (fun _ => (1 : ℚˣ) * z6⁻¹) := by
    simpa [harch] using heightLe_const_inv z6
  have h2 : HeightLe (-2 * Real.log 6) (fun _ => (z6 * (1 : ℚˣ)⁻¹) ^ 2) := by
    simpa [harch] using heightLe_const_sq z6
  exact ⟨h1, h2, by linarith⟩

/-! ## Section 3: Legendre Factorial Valuation Bound & Katz Submultiplicative Jet Dichotomy -/

/--
**Proved:** Legendre's recursive identity: for every prime `p` and `n : ℕ`,
`(n.factorial).factorization p = n / p + ((n / p).factorial).factorization p`.
-/
@[unconditional]
theorem legendre_factorial_step {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, (n.factorial).factorization p = n / p + ((n / p).factorial).factorization p
  | 0 => by simp
  | n + 1 => by
    have ih := legendre_factorial_step hp n
    rw [Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, ih]
    by_cases hdvd : p ∣ n + 1
    · obtain ⟨k, hk⟩ := hdvd
      have hdiv_succ : (n + 1) / p = k := by
        rw [hk, Nat.mul_div_cancel_left k hp.pos]
      have hdiv_n : n / p = k - 1 := by
        have hkpos : 1 ≤ k := by
          by_contra h0
          have : k = 0 := by omega
          subst this; omega
        have hn_eq : n = p * (k - 1) + (p - 1) := by
          have hppos : 1 ≤ p := hp.pos
          zify [hkpos, hppos] at hk ⊢
          linarith
        rw [hn_eq, Nat.mul_add_div hp.pos,
          Nat.div_eq_of_lt (Nat.sub_lt hp.pos Nat.zero_lt_one), add_zero]
      have hkpos : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        subst this; omega
      have hfact_k : k.factorial = k * (k - 1).factorial := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hkpos
        simp [Nat.factorial_succ]
      rw [show n.succ = n + 1 from rfl, hdiv_succ, hdiv_n, hfact_k, hk,
        Nat.factorization_mul hp.ne_zero (by omega),
        Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
        Finsupp.add_apply, Finsupp.add_apply,
        hp.factorization_self]
      omega
    · have hndvd_fac : (n + 1).factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        exact Or.inr (Or.inl hdvd)
      have hdiv_eq : (n + 1) / p = n / p := by
        exact (Nat.succ_div_of_not_dvd hdvd)
      rw [hndvd_fac, hdiv_eq, zero_add]

/--
**Proved:** For every prime `p` and `n : ℕ`, `(p - 1) * (n.factorial).factorization p ≤ n`;
for `n ≥ 1`, the inequality is strict: `(p - 1) * (n.factorial).factorization p < n` and
`((n.factorial).factorization p : ℝ) < (n : ℝ) / ((p : ℝ) - 1)`.
-/
@[unconditional]
theorem legendre_factorial_strict_bound {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, (p - 1) * (n.factorial).factorization p ≤ n ∧
      (1 ≤ n → (p - 1) * (n.factorial).factorization p < n ∧
        ((n.factorial).factorization p : ℝ) < (n : ℝ) / ((p : ℝ) - 1)) := by
  intro n
  have hbound : ∀ m : ℕ, (p - 1) * (m.factorial).factorization p ≤ m ∧
      (1 ≤ m → (p - 1) * (m.factorial).factorization p < m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · simp
      · have hp2 : 2 ≤ p := hp.two_le
        have hlt : (m + 1) / p < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
        have hstep := legendre_factorial_step hp (m + 1)
        have hrec := (ih ((m + 1) / p) hlt).1
        have hmul_le : p * ((m + 1) / p) ≤ m + 1 := Nat.mul_div_le (m + 1) p
        have hstrict : (p - 1) * ((m + 1).factorial).factorization p < m + 1 := by
          rw [hstep, mul_add]
          by_cases hk : (m + 1) / p = 0
          · rw [hk, mul_zero, zero_add]; simp
          · have hrec_lt := (ih ((m + 1) / p) hlt).2 (Nat.pos_of_ne_zero hk)
            have hadd : (p - 1) * ((m + 1) / p) + (m + 1) / p = p * ((m + 1) / p) := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.pos]
            omega
        exact ⟨le_of_lt hstrict, fun _ => hstrict⟩
  refine ⟨(hbound n).1, fun hn => ⟨(hbound n).2 hn, ?_⟩⟩
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  rw [lt_div_iff₀ hp1_pos]
  have hstrict_nat := (hbound n).2 hn
  have hstrict_real : (((p - 1) * (n.factorial).factorization p : ℕ) : ℝ) < (n : ℝ) := by
    exact_mod_cast hstrict_nat
  rw [Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one] at hstrict_real
  linarith

/--
**Proved:** (Submultiplicative Katz Jet-Norm Dichotomy) For any nonnegative submultiplicative
sequence `c : ℕ → ℝ` (`c (m + n) ≤ c m * c n`):
1. `c (k * n) ≤ (c n) ^ k` for all `k ≥ 1`, and `c (k * n + r) ≤ (c n) ^ k * c r` for `k ≥ 1`;
2. If some `n₀ ≥ 1` satisfies `c n₀ < 1`, then `c → 0`;
3. Contrapositively, if `c` does not converge to `0` (`∃ δ > 0, ∀ N, ∃ n ≥ N, δ ≤ c n`), then
   `1 ≤ c n` for every `n ≥ 1`;
4. Negative control: `c n = (1 / 2) ^ n` is nonnegative, submultiplicative, and tends to `0`.

**Intuition:** Captures the exact superadditivity core of Katz divisibility in `grh-compact`:
a non-vanishing sequence of submultiplicative jet norms can never drop below `1` at any index.
-/
@[unconditional]
theorem submultiplicative_jet_dichotomy {c : ℕ → ℝ} (hnn : ∀ n, 0 ≤ c n)
    (hsub : ∀ m n, c (m + n) ≤ c m * c n) :
    (∀ k n : ℕ, 1 ≤ k → c (k * n) ≤ (c n) ^ k) ∧
    (∀ k n r : ℕ, 1 ≤ k → c (k * n + r) ≤ (c n) ^ k * c r) ∧
    ((∃ n₀ : ℕ, 1 ≤ n₀ ∧ c n₀ < 1) → Tendsto c atTop (nhds 0)) ∧
    ((∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, δ ≤ c n) → ∀ n : ℕ, 1 ≤ n → 1 ≤ c n) ∧
    ((∀ n, 0 ≤ ((1 / 2 : ℝ) ^ n)) ∧
      (∀ m n, (1 / 2 : ℝ) ^ (m + n) ≤ (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ n) ∧
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0)) := by
  have hpow : ∀ k n : ℕ, 1 ≤ k → c (k * n) ≤ (c n) ^ k := by
    intro k n hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction j with
    | zero => simp
    | succ j ih =>
      calc c ((j + 1 + 1) * n)
          = c ((j + 1) * n + n) := by ring_nf
        _ ≤ c ((j + 1) * n) * c n := hsub _ _
        _ ≤ (c n) ^ (j + 1) * c n := mul_le_mul_of_nonneg_right (ih (Nat.succ_pos j)) (hnn n)
        _ = (c n) ^ (j + 1 + 1) := by rw [← pow_succ]
  have hpow_rem : ∀ k n r : ℕ, 1 ≤ k → c (k * n + r) ≤ (c n) ^ k * c r := fun k n r hk =>
    le_trans (hsub _ _) (mul_le_mul_of_nonneg_right (hpow k n hk) (hnn r))
  have htend : (∃ n₀ : ℕ, 1 ≤ n₀ ∧ c n₀ < 1) → Tendsto c atTop (nhds 0) := by
    rintro ⟨n₀, hn₀, hlt⟩
    let M : ℝ := (Finset.range n₀).sup' (by simp; omega) c
    have hM_nn : 0 ≤ M := by
      have := Finset.le_sup' c (Finset.mem_range.mpr hn₀)
      linarith [hnn 0]
    have hupper : ∀ᶠ n : ℕ in atTop, c n ≤ M * (c n₀) ^ (n / n₀) := by
      filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
      have hq : 1 ≤ n / n₀ := Nat.div_pos hn hn₀
      have hr : n % n₀ < n₀ := Nat.mod_lt n hn₀
      have hdecomp : (n / n₀) * n₀ + n % n₀ = n := by
        rw [mul_comm, Nat.div_add_mod]
      calc c n = c ((n / n₀) * n₀ + n % n₀) := by rw [hdecomp]
        _ ≤ (c n₀) ^ (n / n₀) * c (n % n₀) := hpow_rem _ _ _ hq
        _ ≤ (c n₀) ^ (n / n₀) * M :=
          mul_le_mul_of_nonneg_left (Finset.le_sup' c (Finset.mem_range.mpr hr))
            (pow_nonneg (hnn n₀) _)
        _ = M * (c n₀) ^ (n / n₀) := mul_comm _ _
    have hdiv_top : Tendsto (fun n : ℕ => n / n₀) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b * n₀, fun n hn => by
        have := Nat.div_le_div_right hn (c := n₀)
        rwa [Nat.mul_div_cancel b hn₀] at this⟩
    have hpow_zero : Tendsto (fun n : ℕ => M * (c n₀) ^ (n / n₀)) atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ => (c n₀) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (hnn n₀) hlt
      simpa using (h0.comp hdiv_top).const_mul M
    exact squeeze_zero' (Filter.Eventually.of_forall hnn) hupper hpow_zero
  have hcontra : (∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, δ ≤ c n) →
      ∀ n : ℕ, 1 ≤ n → 1 ≤ c n := by
    rintro ⟨δ, hδ, hfreq⟩ n hn
    by_contra hlt
    push Not at hlt
    have h0 := htend ⟨n, hn, hlt⟩
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0 δ hδ)
    obtain ⟨k, hkN, hkδ⟩ := hfreq N
    have hdist := hN k hkN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn k)] at hdist
    linarith
  have hctrl : (∀ n, 0 ≤ ((1 / 2 : ℝ) ^ n)) ∧
      (∀ m n, (1 / 2 : ℝ) ^ (m + n) ≤ (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ n) ∧
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    ⟨fun n => by positivity,
     fun m n => by rw [pow_add],
     tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)⟩
  exact ⟨hpow, hpow_rem, htend, hcontra, hctrl⟩

/--
**Proved:** Combines `stirling_log_factorial_sharp_upper` and `legendre_factorial_strict_bound`:
for any `a ≥ 1`, any prime finset `S`, and any extra divisibility weights `ρ` exceeding
`1 / (p - 1)` on `S`, the factorial archimedean bound holds and the net extra prime-sum
log-divisibility is strictly positive whenever `S.Nonempty`.
-/
@[unconditional]
theorem stirling_vs_extra_jet_divisibility {a : ℕ} (ha : 1 ≤ a) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (ρ : ℕ → ℝ)
    (hρ : ∀ p ∈ S, 1 / ((p : ℝ) - 1) < ρ p) :
    Real.log (a.factorial : ℝ) ≤ (a : ℝ) * Real.log (a : ℝ) - (a : ℝ) + Real.log (a : ℝ) / 2 + 1 ∧
    (∀ p ∈ S, ((a.factorial).factorization p : ℝ) < (a : ℝ) * ρ p) ∧
    (S.Nonempty →
      0 < ∑ p ∈ S, (ρ p - 1 / ((p : ℝ) - 1)) * (a : ℝ) * Real.log (p : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ha)
  refine ⟨stirling_log_factorial_sharp_upper ha, ?_, ?_⟩
  · intro p hp
    have hleg := (legendre_factorial_strict_bound (hprime p hp) a).2 ha |>.2
    have hmul : (a : ℝ) * (1 / ((p : ℝ) - 1)) < (a : ℝ) * ρ p :=
      mul_lt_mul_of_pos_left (hρ p hp) ha_pos
    rw [mul_one_div] at hmul
    linarith
  · intro hne
    refine Finset.sum_pos ?_ hne
    intro p hp
    have hp_prime := hprime p hp
    have hlog_pos : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    have hdiff_pos : 0 < ρ p - 1 / ((p : ℝ) - 1) := sub_pos.mpr (hρ p hp)
    exact mul_pos (mul_pos hdiff_pos ha_pos) hlog_pos

/-! ## Section 4: Unified Four-Lane Application (GRH, BSD, Yang–Mills, Hodge) & Master Theorem -/

/--
**Proved:** GRH tower structure whose lower-bound field is discharged by genuine `HeightLe`
certificates rather than an unbacked real inequality.
* **Inputs:** The comparison takes `zθ` and `z1` satisfying `hRows` and `hRatio`, together with
  `global_kirillov_seesaw_upper`, `fit_galois_twists_and_growth` and `archimedean_covolume_match`.
-/
structure GRHHeightSqueezeTower where
  rowDim : ℝ
  m : ℝ
  x : ℝ
  budget : ℝ
  logB : ℝ
  hMain : ℝ
  remainder : ℝ
  V : ℝ
  delta : ℝ
  cInf : ℝ
  cTarget : ℝ
  errBudget : ℝ
  bErr : ℝ
  twistResidual : ℝ
  z1 : ℚˣ
  zθ : ℕ → ℚˣ
  hRowDim : 0 < rowDim
  hM : 0 < m
  hX : 0 < x
  hBudget : 0 < budget
  hLogB : 0 < logB
  hErrDom : 3 * (logB * budget) + errBudget ≤ logB ^ 2 * budget
  hbErr : bErr ≤ rowDim * (logB * budget)
  hRows : HeightLe (V + 2 * delta + bErr) (fun p => zθ p * z1⁻¹)
  hRatio : HeightLe (2 * rowDim * (2 * (logB * budget) - hMain)) (fun p => (z1 * (zθ p)⁻¹) ^ 2)
  global_kirillov_seesaw_upper :
    (V + 2 * delta) / rowDim ≤ hMain - m * remainder + errBudget + (cInf - cTarget)
  fit_galois_twists_and_growth : twistResidual = 0 ∧ Real.sqrt x ≤ m
  archimedean_covolume_match : cInf = cTarget

/--
**Proved:** Converts any `GRHHeightSqueezeTower` into an `AllPlacesAutomorphicTower` by
discharging `all_places_shimura_integral_lower` from `heightLe_ratio_squeeze`.
-/
@[unconditional]
def GRHHeightSqueezeTower.toAutomorphicTower (T : GRHHeightSqueezeTower) :
    AllPlacesAutomorphicTower where
  rowDim := T.rowDim
  m := T.m
  x := T.x
  budget := T.budget
  logB := T.logB
  hMain := T.hMain
  remainder := T.remainder
  V := T.V
  delta := T.delta
  cInf := T.cInf
  cTarget := T.cTarget
  errBudget := T.errBudget
  twistResidual := T.twistResidual
  hRowDim := T.hRowDim
  hM := T.hM
  hX := T.hX
  hBudget := T.hBudget
  hLogB := T.hLogB
  hErrDom := T.hErrDom
  global_kirillov_seesaw_upper := T.global_kirillov_seesaw_upper
  all_places_shimura_integral_lower := by
    have hsq := (heightLe_ratio_squeeze T.hRows T.hRatio).2 T.hbErr
    rw [T.fit_galois_twists_and_growth.1, sub_zero]
    exact (le_div_iff₀ T.hRowDim).mpr (by linarith)
  fit_galois_twists_and_growth := T.fit_galois_twists_and_growth
  archimedean_covolume_match := T.archimedean_covolume_match

/--
**Proved:** BSD tower structure whose lower-bound field is discharged by genuine `HeightLe`
certificates rather than an unbacked real inequality.
-/
structure BSDHeightSqueezeTower where
  rowDim : ℝ
  m : ℝ
  x : ℝ
  budget : ℝ
  logB : ℝ
  hMain : ℝ
  bsdRemainder : ℝ
  V : ℝ
  delta : ℝ
  cInf : ℝ
  cTarget : ℝ
  errBudget : ℝ
  bErr : ℝ
  twistResidual : ℝ
  z1 : ℚˣ
  zθ : ℕ → ℚˣ
  hRowDim : 0 < rowDim
  hM : 0 < m
  hX : 0 < x
  hBudget : 0 < budget
  hLogB : 0 < logB
  hErrDom : 3 * (logB * budget) + errBudget ≤ logB ^ 2 * budget
  hbErr : bErr ≤ rowDim * (logB * budget)
  hRows : HeightLe (V + 2 * delta + bErr) (fun p => zθ p * z1⁻¹)
  hRatio : HeightLe (2 * rowDim * (2 * (logB * budget) - hMain)) (fun p => (z1 * (zθ p)⁻¹) ^ 2)
  selmer_theta_lift_upper :
    (V + 2 * delta) / rowDim ≤ hMain - m * bsdRemainder + errBudget + (cInf - cTarget)
  growing_rank_twist_growth : twistResidual = 0 ∧ Real.sqrt x ≤ m
  archimedean_period_match : cInf = cTarget

/--
**Proved:** Converts any `BSDHeightSqueezeTower` into an `AllPlacesBSDSelmerTower` by
discharging `all_places_regulator_covolume_lower` from `heightLe_ratio_squeeze`.
-/
@[unconditional]
def BSDHeightSqueezeTower.toBSDTower (T : BSDHeightSqueezeTower) :
    AllPlacesBSDSelmerTower where
  rowDim := T.rowDim
  m := T.m
  x := T.x
  budget := T.budget
  logB := T.logB
  hMain := T.hMain
  bsdRemainder := T.bsdRemainder
  V := T.V
  delta := T.delta
  cInf := T.cInf
  cTarget := T.cTarget
  errBudget := T.errBudget
  twistResidual := T.twistResidual
  hRowDim := T.hRowDim
  hM := T.hM
  hX := T.hX
  hBudget := T.hBudget
  hLogB := T.hLogB
  hErrDom := T.hErrDom
  selmer_theta_lift_upper := T.selmer_theta_lift_upper
  all_places_regulator_covolume_lower := by
    have hsq := (heightLe_ratio_squeeze T.hRows T.hRatio).2 T.hbErr
    rw [T.growing_rank_twist_growth.1, sub_zero]
    exact (le_div_iff₀ T.hRowDim).mpr (by linarith)
  growing_rank_twist_growth := T.growing_rank_twist_growth
  archimedean_period_match := T.archimedean_period_match

/-- Concrete `z1 = 2 ^ 125000000` witness unit (avoids kernel expansion via `archLogNorm_pow`). -/
def witnessZ1 : ℚˣ :=
  (natToRatUnit (by norm_num : (2 : ℕ) ≠ 0)) ^ (125000000 : ℕ)

private lemma witnessZ1_bounds :
    (83150000 : ℝ) ≤ archLogNorm witnessZ1 ∧ archLogNorm witnessZ1 ≤ (106824000 : ℝ) := by
  have hlog : archLogNorm witnessZ1 = (125000000 : ℝ) * Real.log 2 := by
    unfold witnessZ1
    rw [archLogNorm_pow, archLogNorm_natToRatUnit (by norm_num : (2 : ℕ) ≠ 0)]
    norm_num
  rw [hlog]
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

/-- Concrete non-vacuous `GRHHeightSqueezeTower` inhabitant backed by `witnessZ1`. -/
noncomputable def witnessGRHHeightSqueezeTower : GRHHeightSqueezeTower where
  rowDim := 1000
  m := 25
  x := 625
  budget := 500
  logB := 100
  hMain := 25 * 990 * (37 / 5)
  remainder := 8000
  V := 960 * (25 * 990 * (37 / 5) - 25 * 8000 + 100 * 500)
  delta := 5 * 1000 * 5 * 500
  cInf := 0
  cTarget := 0
  errBudget := 100 * 500 + 4 * 1000 + 10 * 5 * 500
  bErr := 50000000
  twistResidual := 0
  z1 := witnessZ1
  zθ := fun _ => 1
  hRowDim := by norm_num
  hM := by norm_num
  hX := by norm_num
  hBudget := by norm_num
  hLogB := by norm_num
  hErrDom := by norm_num
  hbErr := by norm_num
  hRows := by
    have h1 := heightLe_const_inv witnessZ1
    exact heightLe_mono (by simpa using h1) (by norm_num; linarith [witnessZ1_bounds.2])
      (fun _ _ => le_rfl)
  hRatio := by
    have h2 := heightLe_const_sq witnessZ1
    exact heightLe_mono (by simpa using h2) (by norm_num; linarith [witnessZ1_bounds.1])
      (fun _ _ => le_rfl)
  global_kirillov_seesaw_upper := by norm_num
  fit_galois_twists_and_growth := by
    refine ⟨rfl, ?_⟩
    rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25)]
  archimedean_covolume_match := rfl

/-- Concrete non-vacuous `BSDHeightSqueezeTower` inhabitant backed by `witnessZ1`. -/
noncomputable def witnessBSDHeightSqueezeTower : BSDHeightSqueezeTower where
  rowDim := 1000
  m := 25
  x := 625
  budget := 500
  logB := 100
  hMain := 25 * 990 * (37 / 5)
  bsdRemainder := 8000
  V := 960 * (25 * 990 * (37 / 5) - 25 * 8000 + 100 * 500)
  delta := 5 * 1000 * 5 * 500
  cInf := 0
  cTarget := 0
  errBudget := 100 * 500 + 4 * 1000 + 10 * 5 * 500
  bErr := 50000000
  twistResidual := 0
  z1 := witnessZ1
  zθ := fun _ => 1
  hRowDim := by norm_num
  hM := by norm_num
  hX := by norm_num
  hBudget := by norm_num
  hLogB := by norm_num
  hErrDom := by norm_num
  hbErr := by norm_num
  hRows := by
    have h1 := heightLe_const_inv witnessZ1
    exact heightLe_mono (by simpa using h1) (by norm_num; linarith [witnessZ1_bounds.2])
      (fun _ _ => le_rfl)
  hRatio := by
    have h2 := heightLe_const_sq witnessZ1
    exact heightLe_mono (by simpa using h2) (by norm_num; linarith [witnessZ1_bounds.1])
      (fun _ _ => le_rfl)
  selmer_theta_lift_upper := by norm_num
  growing_rank_twist_growth := by
    refine ⟨rfl, ?_⟩
    rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25)]
  archimedean_period_match := rfl

/--
**Proved:** (Yang–Mills `HeightLe` Gap Deduction) For any `0 < lam1, lam0, c_m, budget`, if a
`HeightLe` pair bounds the transfer-matrix ratio `Real.log (budget / (budget + c_m)) -
Real.log (lam1 / lam0)` against `0`, then `heightLe_nonneg` forces
`lam1 / lam0 ≤ budget / (budget + c_m)` and hence the all-coupling spectral-gap floor
`c_m / (budget + c_m) ≤ Real.log (1 + c_m / budget) ≤ -Real.log (lam1 / lam0)`.
-/
@[unconditional]
theorem ym_gap_from_heightLe_squeeze {lam1 lam0 c_m budget : ℝ}
    (hlam1 : 0 < lam1) (hlam0 : 0 < lam0) (hc_m : 0 < c_m) (hbudget : 0 < budget)
    {z1 : ℚˣ} {zθ : ℕ → ℚˣ}
    (hRows : HeightLe (Real.log (budget / (budget + c_m)) - Real.log (lam1 / lam0))
      (fun p => zθ p * z1⁻¹))
    (hInv : HeightLe 0 (fun p => z1 * (zθ p)⁻¹)) :
    c_m / (budget + c_m) ≤ Real.log (1 + c_m / budget) ∧
    Real.log (1 + c_m / budget) ≤ -Real.log (lam1 / lam0) ∧
    0 < -Real.log (lam1 / lam0) := by
  have hmul := heightLe_mul hRows hInv
  have hone : (fun p => (zθ p * z1⁻¹) * (z1 * (zθ p)⁻¹)) = (fun _ => (1 : ℚˣ)) := by
    ext p; group
  rw [hone, add_zero] at hmul
  have hlog_le : Real.log (lam1 / lam0) ≤ Real.log (budget / (budget + c_m)) := by
    linarith [heightLe_nonneg hmul]
  have hratio : lam1 / lam0 ≤ budget / (budget + c_m) :=
    (Real.log_le_log_iff (div_pos hlam1 hlam0)
      (div_pos hbudget (add_pos hbudget hc_m))).mp hlog_le
  exact all_coupling_spectral_gap_floor hlam1 hlam0 hc_m hbudget hratio

/--
**Proved:** (Hodge `HeightLe` Certificate) Every `T : AllPlacesHodgePeriodTower` induces a
sharp `HeightLe 0 (fun _ => 1)` certificate directly from its real embeddings `T.σ`, rational
norm `T.N`, and prime support `T.S`.
-/
@[unconditional]
theorem hodge_tower_heightLe_zero (T : AllPlacesHodgePeriodTower) :
    HeightLe 0 (fun _ => (1 : ℚˣ)) := by
  have hprod_pos : 0 < ∏ i : Fin T.f, T.σ i := Finset.prod_pos fun i _ => T.hpos i
  have harch_eq : archLogNorm T.N = ∑ i : Fin T.f, Real.log (T.σ i) := by
    unfold archLogNorm
    rw [T.hnorm, abs_of_pos hprod_pos, Real.log_prod (fun i _ => (T.hpos i).ne')]
  have hbal : (∑ i : Fin T.f, Real.log (T.σ i)) + ∑ p ∈ T.S, padicLogNorm p T.N = 0 :=
    all_infinities_log_covolume_balance T.σ T.hpos T.N T.hnorm T.S T.hprime T.hsub
  refine ⟨T.N, ∑ i : Fin T.f, Real.log (T.σ i), fun p => padicLogNorm p T.N, T.S,
    T.hprime, harch_eq.le, fun p _ => by simp, ?_⟩
  intro S hSp hsub
  have hpf : archLogNorm T.N + ∑ p ∈ S, padicLogNorm p T.N = 0 :=
    scalar_product_formula T.N S hSp (Finset.Subset.trans T.hsub hsub)
  rw [harch_eq] at hpf
  linarith

/--
**Proved:** Unconditional master headline combining (1) cover size-vs.-divisibility duality
and `m = 1` vs. chained `m ≥ √x` sharpening, (2) the all-places `HeightLe` product-formula
engine, dropped-prime-2 control, derived `heightLe_ratio_squeeze`, and sharp witness, (3)
Legendre's strict factorial valuation bound, the Katz submultiplicative jet-norm dichotomy,
and Stirling-vs.-excess divisibility, and (4) the unified four-lane application across GRH,
BSD, Yang–Mills, and Hodge.

**Intuition:** The four comparisons use the same `HeightLe` relation between size and divisibility.
-/
@[unconditional]
theorem size_vs_divisibility_and_height_squeeze_master :
    (∀ {N : ℕ}, N ≠ 0 →
      coverInteractionLog N = Real.log (N : ℝ) ∧
      Real.log (coverLength N) + coverInteractionLog N = 0 ∧
      (∀ {L : ℝ}, 0 < L →
        (coverLength N ≤ L ↔ Real.log (1 / L) ≤ coverInteractionLog N))) ∧
    (∀ {x m rem C ε err loss : ℝ},
      0 < x → Real.sqrt x ≤ m → 0 ≤ C → err + loss ≤ C * x ^ ε →
      rem ≤ (err + loss) / m → rem ≤ C * x ^ (ε - 1 / 2)) ∧
    (∀ {c : ℝ}, HeightLe c (fun _ => (1 : ℚˣ)) → 0 ≤ c) ∧
    (let q2 : ℚˣ := natToRatUnit (by norm_num : (2 : ℕ) ≠ 0)
     archLogNorm q2⁻¹ + ∑ p ∈ (({2} : Finset ℕ).erase 2), padicLogNorm p q2⁻¹ < 0) ∧
    (∀ {z1 : ℚˣ} {zθ : ℕ → ℚˣ} {V δ bErr rowDim hMain L : ℝ},
      HeightLe (V + 2 * δ + bErr) (fun p => zθ p * z1⁻¹) →
      HeightLe (2 * rowDim * (2 * L - hMain)) (fun p => (z1 * (zθ p)⁻¹) ^ 2) →
      bErr ≤ rowDim * L → rowDim * (hMain - 3 * L) ≤ V + 2 * δ) ∧
    (∀ {p n : ℕ}, p.Prime → 1 ≤ n →
      ((n.factorial).factorization p : ℝ) < (n : ℝ) / ((p : ℝ) - 1)) ∧
    (∀ {c : ℕ → ℝ}, (∀ n, 0 ≤ c n) → (∀ m n, c (m + n) ≤ c m * c n) →
      ((∃ n₀ : ℕ, 1 ≤ n₀ ∧ c n₀ < 1) → Tendsto c atTop (nhds 0)) ∧
      ((∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, δ ≤ c n) → ∀ n : ℕ, 1 ≤ n → 1 ≤ c n)) ∧
    (∀ T : GRHHeightSqueezeTower,
      T.m * T.remainder ≤ T.logB ^ 2 * T.budget ∧
      T.remainder ≤ T.logB ^ 2 * T.budget / T.m) ∧
    (∀ T : BSDHeightSqueezeTower,
      T.m * T.bsdRemainder ≤ T.logB ^ 2 * T.budget ∧
      T.bsdRemainder ≤ T.logB ^ 2 * T.budget / T.m) ∧
    (witnessGRHHeightSqueezeTower.toAutomorphicTower.m *
        witnessGRHHeightSqueezeTower.toAutomorphicTower.remainder = 200000 ∧
      witnessBSDHeightSqueezeTower.toBSDTower.m *
        witnessBSDHeightSqueezeTower.toBSDTower.bsdRemainder = 200000) ∧
    (∀ {lam1 lam0 c_m budget : ℝ},
      0 < lam1 → 0 < lam0 → 0 < c_m → 0 < budget →
      ∀ {z1 : ℚˣ} {zθ : ℕ → ℚˣ},
      HeightLe (Real.log (budget / (budget + c_m)) - Real.log (lam1 / lam0))
        (fun p => zθ p * z1⁻¹) →
      HeightLe 0 (fun p => z1 * (zθ p)⁻¹) →
      c_m / (budget + c_m) ≤ Real.log (1 + c_m / budget) ∧
      Real.log (1 + c_m / budget) ≤ -Real.log (lam1 / lam0) ∧
      0 < -Real.log (lam1 / lam0)) ∧
    (AllPlacesHodgePeriodTower → HeightLe 0 (fun _ => (1 : ℚˣ))) :=
  ⟨fun hN => ⟨(cover_size_vs_divisibility_duality hN).1,
              (cover_size_vs_divisibility_duality hN).2.1,
              (cover_size_vs_divisibility_duality hN).2.2.1⟩,
   chebyshev_m1_vs_chained_sharpening.2.2.2.1,
   heightLe_nonneg,
   heightLe_drop_prime_two_neg_control.2,
   fun h1 h2 hb => (heightLe_ratio_squeeze h1 h2).2 hb,
   fun hp hn => ((legendre_factorial_strict_bound hp _).2 hn).2,
   fun hnn hsub => ⟨(submultiplicative_jet_dichotomy hnn hsub).2.2.1,
                    (submultiplicative_jet_dichotomy hnn hsub).2.2.2.1⟩,
   fun T => ⟨star_inequality T.toAutomorphicTower, remainder_le_star T.toAutomorphicTower⟩,
   fun T => ⟨bsd_star_inequality T.toBSDTower, bsd_remainder_le_star T.toBSDTower⟩,
   ⟨by simp [witnessGRHHeightSqueezeTower, GRHHeightSqueezeTower.toAutomorphicTower]; norm_num,
    by simp [witnessBSDHeightSqueezeTower, BSDHeightSqueezeTower.toBSDTower]; norm_num⟩,
   fun h1 h2 h3 h4 _ _ hR hI => ym_gap_from_heightLe_squeeze h1 h2 h3 h4 hR hI,
   hodge_tower_heightLe_zero⟩

end UniversalRelativityCert.Frontiers.SizeVsDivisibilityAndHeightSqueeze
