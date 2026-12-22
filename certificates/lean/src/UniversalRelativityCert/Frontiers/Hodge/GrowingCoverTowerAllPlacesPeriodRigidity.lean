import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
import UniversalRelativityCert.Arithmetic.AllInfinitiesLogCovolumeBalance
import UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
import UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes
import UniversalRelativityCert.Frontiers.Hodge.W70kAllKAnalyticAndM110kTorsionTower

set_option autoImplicit false

/-!
# Growing Cover-Tower All-Places Period Rigidity for Hodge Frontiers

**Proved:**
Unconditional standalone formalization combining democratic all-places log-covolume balance
across real archimedean and finite p-adic places with infinite growing cover-tower
functoriality (`M = 70k` and `M = 110k`) and universal imaginary-quadratic Weil-character
separation:
1. **`AllPlacesHodgePeriodTower` interface and balance laws:** Packages a finite positive
   real-embedding family `σ : Fin f → ℝ`, rational norm `N : ℚˣ`, covering prime finset `S`,
   all-`k ≥ 1` exact order-`2` torsion on `k · a₇₀` (`M = 70k`), and all-`k ≥ 1` lifted
   integer identities for `orbA110` and `orbB110` (`M = 110k`). Proves that every tower
   instance satisfies exact all-places balance, preserves balance under cover-level scaling by
   any `k ≥ 1`, obeys the all-places archimedean anti-collapse floor, and breaks balance when
   any non-unit archimedean place or support prime is dropped. Exhibits a concrete non-vacuous
   inhabitant over `ℚ(√2)`.
2. **Universal all-`d > 0` Weil-character separation:** Proves for every `d : ℤ` with `0 < d`
   and all nonzero `a, b : ℤ` (in particular `(a, b) = (1, 1)` for every `d : ℕ` with `0 < d`)
   that `quadPow4 d (a, b) ≠ ((quadNorm d (a, b)) ^ 2, 0)` via the exact real-part defect
   `-8 * d * a ^ 2 * b ^ 2 < 0`, and deduces `div4Eigenspace T d ⊓ weilEigenspace T d = ⊥`
   for every `ℚ`-vector space `V`, every `T : V →ₗ[ℚ] V`, and every `d > 0`.
3. **Unified infinite-tower functoriality (`∀ k ≥ 1`):** Combines `M = 70k` Hodge/pair-free
   scaling, Galois-uniform `relSpanF2`/`relSpanZ` exclusion, exact order-`2` torsion for
   `ka70 k`, and the four lifted `M = 110k` integer identities alongside the `M = 110` base
   order-`2` torsion certificate.
4. **Sharp negative controls:** Records (a) failure of the naive doubled support lift
   `w220NaiveVec` at `M = 220` against `HD(2, 23)` and `HD_notail(2, 23)`, (b) exact nonzero
   residuals when dropping any non-unit archimedean embedding or support prime (general and
   `ℚ(√2)` witnesses), and (c) exact `d = 0` collapse: the real-part defect vanishes,
   the resultant `16 * d * (1 + d) ^ 2` vanishes, `div4Eigenspace T 0 ≤ weilEigenspace T 0`,
   and at `T = LinearMap.id : ℚ →ₗ[ℚ] ℚ` the intersection equals `⊤ ≠ ⊥` (noting precisely
   that `quadPow4 0 (1, 1) = (1, 4)` matches `(quadNorm 0 (1, 1)) ^ 2 = 1` in its real part
   while retaining the dual-number nilpotent part `4 ≠ 0`, and coincides identically at
   `(1, 0)`).

**Intuition:**
Unifies the arithmetic requirement that no archimedean or finite place may be omitted with the
functorial persistence of modular torsion across infinite cover towers and the universal
separation between divisor and Weil fourfold characters.

* **Inputs:** Finite modular arithmetic, integer and rational linear algebra, and real logarithms
  of finite norm products.
* **Scope:** The comparison covers finite positive real embeddings over `ℚˣ`, the explicit `H4`
  families at `M = 70k` and `M = 110k`, and imaginary-quadratic character separation for `α = a +
  b√-d` with `d > 0`.
* **Verification status:** Every exported theorem in this module is tagged
  `@[unconditional]` with empty variation surface (`𝒱 = ∅`).
-/

namespace UniversalRelativityCert.Frontiers.Hodge.GrowingCoverTowerAllPlacesPeriodRigidity

open BigOperators Finset
open UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
open UniversalRelativityCert.Arithmetic.AllInfinitiesLogCovolumeBalance
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
open UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes
open UniversalRelativityCert.Frontiers.Hodge.W70kAllKAnalyticAndM110kTorsionTower

/-! ## Part 1 — All-Places Hodge Period Tower Interface and Balance Laws
-/

/--
Public growing cover-tower interface combining democratic all-places log-covolume balance
across positive real archimedean embeddings `σ : Fin f → ℝ` and finite primes `S` covering
`ratPrimeSupport N` with all-`k ≥ 1` functorial torsion survival at `M = 70k` and lifted
integer relations at `M = 110k`.
-/
structure AllPlacesHodgePeriodTower where
  /--
  Number of real archimedean places.
  -/
  f : ℕ
  /--
  Positive real embeddings at the archimedean places.
  -/
  σ : Fin f → ℝ
  /--
  Positivity of every real embedding.
  -/
  hpos : ∀ i : Fin f, 0 < σ i
  /--
  Rational norm unit associated with the embedding family.
  -/
  N : ℚˣ
  /--
  Exact norm identity linking the rational unit to the product of real embeddings.
  -/
  hnorm : ((N : ℚ) : ℝ) = ∏ i : Fin f, σ i
  /--
  Finite set of primes covering the prime support of `N`.
  -/
  S : Finset ℕ
  /--
  Every element of `S` is prime.
  -/
  hprime : ∀ p ∈ S, p.Prime
  /--
  Prime support containment `ratPrimeSupport N ⊆ S`.
  -/
  hsub : ratPrimeSupport N ⊆ S
  /--
  All-level (`k ≥ 1`) exact order-`2` torsion on `ka70 k` at modulus `70 * k`.
  -/
  torsion70k : ∀ k : ℕ, 1 ≤ k →
    (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDSpanWithH4Z k ∧
    (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDNoTailSpanWithH4Z k ∧
    f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relWithH4SpanF2 k ∧
    charVecModZ (70 * k) (ka70 k) ∉ relWithH4SpanZ k ∧
    f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relSpanF2 (70 * k) ∧
    charVecModZ (70 * k) (ka70 k) ∉ relSpanZ (70 * k)
  /--
  All-level (`k ≥ 1`) lifted integer identities for `orbA110` and `orbB110` at `110 * k`.
  -/
  identities110k : ∀ k : ℕ, 1 ≤ k →
    (charVecModZ (110 * k) (fun i => k * orbA110 i) -
     charVecModZ (110 * k) (fun i => k * orbB110 i) ∈ m110kHDSpanZ k) ∧
    ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbA110 i) ∈ m110kHDSpanZ k) ∧
    ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbA110 i) ∈ m110kHDNoTailSpanZ k) ∧
    ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbB110 i) ∈ m110kHDSpanZ k)

/--
Canonical constructor building an `AllPlacesHodgePeriodTower` from any valid all-places norm
datum by supplying the unconditional `M = 70k` and `M = 110k` tower theorems.
-/
def AllPlacesHodgePeriodTower.ofPlaces {f : ℕ} (σ : Fin f → ℝ) (hpos : ∀ i : Fin f, 0 < σ i)
    (N : ℚˣ) (hnorm : ((N : ℚ) : ℝ) = ∏ i : Fin f, σ i) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hsub : ratPrimeSupport N ⊆ S) :
    AllPlacesHodgePeriodTower where
  f := f
  σ := σ
  hpos := hpos
  N := N
  hnorm := hnorm
  S := S
  hprime := hprime
  hsub := hsub
  torsion70k := fun _ hk => ka70_exact_order2_torsion_tower hk
  identities110k := fun _ hk => m110k_all_four_identities_lifted hk

/--
Concrete non-vacuous `AllPlacesHodgePeriodTower` inhabitant over `ℚ(√2)` using the element
`3 + √2` of rational norm `7` and finite prime set `S = {7}`.
-/
noncomputable def canonicalSqrt2PeriodTower : AllPlacesHodgePeriodTower :=
  AllPlacesHodgePeriodTower.ofPlaces
    (f := 2)
    ![3 + Real.sqrt 2, 3 - Real.sqrt 2]
    (by
      intro i
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hlt : Real.sqrt 2 < 3 := by nlinarith [Real.sqrt_nonneg 2, hsq]
      fin_cases i
      · dsimp; linarith [Real.sqrt_nonneg 2]
      · dsimp; linarith)
    (natToRatUnit (by norm_num : (7 : ℕ) ≠ 0))
    (by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, natToRatUnit,
        Units.val_mk0]
      norm_num
      nlinarith [hsq])
    {7}
    (by intro p hp; simp at hp; subst hp; decide)
    (by
      rw [ratPrimeSupport_natToRatUnit (by norm_num : (7 : ℕ) ≠ 0)]
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 7)).mp hp.2.1
      simp [hp7])

/--
**Proved:**
Every `T : AllPlacesHodgePeriodTower` satisfies the democratic all-places log-covolume balance
`∑ i : Fin T.f, Real.log (T.σ i) + ∑ p ∈ T.S, padicLogNorm p T.N = 0`.

**Intuition:**
Any period lift respecting the tower interface balances all real archimedean places against
all covering finite `p`-adic places with zero residual.
-/
@[unconditional]
theorem period_tower_all_places_balance (T : AllPlacesHodgePeriodTower) :
    ∑ i : Fin T.f, Real.log (T.σ i) + ∑ p ∈ T.S, padicLogNorm p T.N = 0 :=
  all_infinities_log_covolume_balance T.σ T.hpos T.N T.hnorm T.S T.hprime T.hsub

/--
**Proved:**
For any `T : AllPlacesHodgePeriodTower` and any cover level `k : ℕ` with `1 ≤ k`, scaling the
norm unit by `k` preserves exact all-places balance over `T.S ∪ k.primeFactors`:
`(Real.log (k : ℝ) + ∑ i, Real.log (T.σ i)) + ∑ p ∈ T.S ∪ k.primeFactors, padicLogNorm p (q_k * T.N) = 0`.

**Intuition:**
Refining the cover tower by degree `k` shifts both the archimedean and finite-prime sums
compatibly while keeping the net all-places balance strictly zero.
-/
@[unconditional]
theorem period_tower_scaled_level_balance (T : AllPlacesHodgePeriodTower) {k : ℕ} (hk : 1 ≤ k) :
    let qk : ℚˣ := natToRatUnit (Nat.ne_of_gt hk)
    (Real.log (k : ℝ) + ∑ i : Fin T.f, Real.log (T.σ i)) +
      ∑ p ∈ T.S ∪ k.primeFactors, padicLogNorm p (qk * T.N) = 0 := by
  intro qk
  have hk_ne : k ≠ 0 := Nat.ne_of_gt hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hprod_pos : 0 < ∏ i : Fin T.f, T.σ i := Finset.prod_pos fun i _ => T.hpos i
  have hprime_u : ∀ p ∈ T.S ∪ k.primeFactors, p.Prime := fun p hp => by
    rcases Finset.mem_union.mp hp with hpS | hpk
    · exact T.hprime p hpS
    · exact (Nat.mem_primeFactors.mp hpk).1
  have hsub_u : ratPrimeSupport (qk * T.N) ⊆ T.S ∪ k.primeFactors := by
    intro p hp
    unfold ratPrimeSupport ratSupportNat at hp
    have hmul_eq : ((qk * T.N : ℚˣ) : ℚ) = (k : ℚ) * (T.N : ℚ) := rfl
    have hden_dvd : ((qk * T.N : ℚˣ) : ℚ).den ∣ (T.N : ℚ).den := by
      rw [hmul_eq]
      have h := Rat.mul_den_dvd (k : ℚ) (T.N : ℚ)
      simpa [Rat.den_natCast] using h
    have hnum_dvd : ((qk * T.N : ℚˣ) : ℚ).num.natAbs ∣ k * (T.N : ℚ).num.natAbs := by
      have hrat : (((qk * T.N : ℚˣ) : ℚ).num : ℤ) * ((T.N : ℚ).den : ℤ) =
          (k : ℤ) * (T.N : ℚ).num * (((qk * T.N : ℚˣ) : ℚ).den : ℤ) := by
        have h1 : (((qk * T.N : ℚˣ) : ℚ).num : ℚ) / (((qk * T.N : ℚˣ) : ℚ).den : ℚ) =
            ((qk * T.N : ℚˣ) : ℚ) := by
          exact_mod_cast ((qk * T.N : ℚˣ) : ℚ).num_div_den
        have h2 : ((T.N : ℚ).num : ℚ) / ((T.N : ℚ).den : ℚ) = (T.N : ℚ) := by
          exact_mod_cast (T.N : ℚ).num_div_den
        have hd1 : (((qk * T.N : ℚˣ) : ℚ).den : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr ((qk * T.N : ℚˣ) : ℚ).den_nz
        have hd2 : ((T.N : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (T.N : ℚ).den_nz
        have heqQ : (((qk * T.N : ℚˣ) : ℚ).num : ℚ) * ((T.N : ℚ).den : ℚ) =
            (k : ℚ) * ((T.N : ℚ).num : ℚ) * (((qk * T.N : ℚˣ) : ℚ).den : ℚ) := by
          have hcross : (((qk * T.N : ℚˣ) : ℚ).num : ℚ) / (((qk * T.N : ℚˣ) : ℚ).den : ℚ) =
              ((k : ℚ) * ((T.N : ℚ).num : ℚ)) / ((T.N : ℚ).den : ℚ) := by
            calc (((qk * T.N : ℚˣ) : ℚ).num : ℚ) / (((qk * T.N : ℚˣ) : ℚ).den : ℚ)
                = ((qk * T.N : ℚˣ) : ℚ) := h1
              _ = (k : ℚ) * (T.N : ℚ) := hmul_eq
              _ = (k : ℚ) * (((T.N : ℚ).num : ℚ) / ((T.N : ℚ).den : ℚ)) :=
                  congrArg ((k : ℚ) * ·) h2.symm
              _ = ((k : ℚ) * ((T.N : ℚ).num : ℚ)) / ((T.N : ℚ).den : ℚ) :=
                  (mul_div_assoc _ _ _).symm
          exact (div_eq_div_iff hd1 hd2).mp hcross
        exact_mod_cast heqQ
      have habs : ((qk * T.N : ℚˣ) : ℚ).num.natAbs * (T.N : ℚ).den =
          k * (T.N : ℚ).num.natAbs * ((qk * T.N : ℚˣ) : ℚ).den := by
        have := congrArg Int.natAbs hrat
        simpa [Int.natAbs_mul] using this
      obtain ⟨c, hc⟩ := hden_dvd
      have hden_pos : 0 < ((qk * T.N : ℚˣ) : ℚ).den := Nat.pos_of_ne_zero ((qk * T.N : ℚˣ) : ℚ).den_nz
      have hc_mul : ((qk * T.N : ℚˣ) : ℚ).num.natAbs * c = k * (T.N : ℚ).num.natAbs := by
        apply Nat.eq_of_mul_eq_mul_right hden_pos
        have : ((qk * T.N : ℚˣ) : ℚ).num.natAbs * (T.N : ℚ).den =
            (((qk * T.N : ℚˣ) : ℚ).num.natAbs * c) * ((qk * T.N : ℚˣ) : ℚ).den := by
          rw [hc]; ring
        rw [← this, habs]
      exact ⟨c, hc_mul.symm⟩
    have hp_data := Nat.mem_primeFactors.mp hp
    have hnum_ne : (T.N : ℚ).num.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr T.N.ne_zero)
    have hden_ne : (T.N : ℚ).den ≠ 0 := (T.N : ℚ).den_nz
    rcases hp_data.1.dvd_mul.mp hp_data.2.1 with hpn | hpd
    · rcases hp_data.1.dvd_mul.mp (hpn.trans hnum_dvd) with hpk | hpN
      · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_data.1, hpk, hk_ne⟩)
      · exact Finset.mem_union_left _ (T.hsub (Nat.mem_primeFactors.mpr
          ⟨hp_data.1, dvd_mul_of_dvd_left hpN _, Nat.mul_ne_zero hnum_ne hden_ne⟩))
    · have hpN := hpd.trans hden_dvd
      exact Finset.mem_union_left _ (T.hsub (Nat.mem_primeFactors.mpr
        ⟨hp_data.1, dvd_mul_of_dvd_right hpN _, Nat.mul_ne_zero hnum_ne hden_ne⟩))
  have harch : archLogNorm (qk * T.N) = Real.log (k : ℝ) + ∑ i : Fin T.f, Real.log (T.σ i) := by
    rw [archLogNorm_mul, archLogNorm_natToRatUnit hk_ne]
    congr 1
    unfold archLogNorm
    rw [T.hnorm, abs_of_pos hprod_pos, Real.log_prod fun i _ => (T.hpos i).ne']
  rw [← harch]
  exact scalar_product_formula (qk * T.N) (T.S ∪ k.primeFactors) hprime_u hsub_u

/--
**Proved:**
In any `T : AllPlacesHodgePeriodTower`, omitting any non-unit archimedean place `j : Fin T.f`
(`T.σ j ≠ 1`) leaves exact nonzero residual `-Real.log (T.σ j) ≠ 0`.

**Intuition:**
No non-trivial infinite place can be discarded from the tower's period balance.
-/
@[unconditional]
theorem period_tower_cannot_drop_archimedean (T : AllPlacesHodgePeriodTower)
    (j : Fin T.f) (hne : T.σ j ≠ 1) :
    ((∑ i ∈ Finset.univ.erase j, Real.log (T.σ i)) + ∑ p ∈ T.S, padicLogNorm p T.N =
      -Real.log (T.σ j)) ∧
    ((∑ i ∈ Finset.univ.erase j, Real.log (T.σ i)) + ∑ p ∈ T.S, padicLogNorm p T.N ≠ 0) :=
  drop_archimedean_fin_breaks_balance T.σ T.hpos T.N T.hnorm T.S T.hprime T.hsub j hne

/--
**Proved:**
In any `T : AllPlacesHodgePeriodTower`, omitting any finite prime `p₀ ∈ ratPrimeSupport T.N`
leaves exact nonzero residual `-padicLogNorm p₀ T.N ≠ 0`.

**Intuition:**
No prime dividing the numerator or denominator of the tower norm can be dropped without
breaking exact all-places balance.
-/
@[unconditional]
theorem period_tower_cannot_drop_prime (T : AllPlacesHodgePeriodTower)
    (p₀ : ℕ) (hp₀ : p₀ ∈ ratPrimeSupport T.N) :
    ((∑ i : Fin T.f, Real.log (T.σ i)) + ∑ p ∈ T.S.erase p₀, padicLogNorm p T.N =
      -padicLogNorm p₀ T.N) ∧
    ((∑ i : Fin T.f, Real.log (T.σ i)) + ∑ p ∈ T.S.erase p₀, padicLogNorm p T.N ≠ 0) := by
  have hprod_pos : 0 < ∏ i : Fin T.f, T.σ i := Finset.prod_pos fun i _ => T.hpos i
  have harch : archLogNorm T.N = ∑ i : Fin T.f, Real.log (T.σ i) := by
    unfold archLogNorm
    rw [T.hnorm, abs_of_pos hprod_pos, Real.log_prod fun i _ => (T.hpos i).ne']
  rw [← harch]
  exact drop_prime_place_breaks_balance T.N T.S T.hprime T.hsub p₀ hp₀

/--
**Proved:**
In any `T : AllPlacesHodgePeriodTower`, lower bounds `-(e p : ℤ) ≤ padicValRat p T.N` on `T.S`
force the all-places archimedean anti-collapse bound
`∏ p ∈ T.S, (p : ℝ) ^ (-(e p : ℤ)) ≤ ∏ i : Fin T.f, T.σ i`.

**Intuition:**
Controlled finite-prime denominators prevent the product of real embeddings across the tower
from collapsing toward zero.
-/
@[unconditional]
theorem period_tower_arch_anti_collapse (T : AllPlacesHodgePeriodTower) (e : ℕ → ℕ)
    (hval : ∀ p ∈ T.S, -(e p : ℤ) ≤ padicValRat p (T.N : ℚ)) :
    ∏ p ∈ T.S, (p : ℝ) ^ (-(e p : ℤ)) ≤ ∏ i : Fin T.f, T.σ i := by
  have h := arch_abs_ge_prod_pow_neg T.N T.S e T.hprime T.hsub hval
  have hprod_pos : 0 < ∏ i : Fin T.f, T.σ i := Finset.prod_pos fun i _ => T.hpos i
  rwa [T.hnorm, abs_of_pos hprod_pos] at h

/-! ## Part 2 — Universal All-`d > 0` Imaginary Quadratic Weil-Character Separation
-/

/--
**Proved:**
For every `d : ℤ`, `quadPow4 d (1, 1) = (1 - 6 * d + d ^ 2, 4 * (1 - d))`.

**Intuition:**
Evaluates the fourth-power Weil character at `α = 1 + √-d` uniformly in the parameter `d`.
-/
@[unconditional]
theorem quadPow4_one_one_formula (d : ℤ) :
    quadPow4 d (1, 1) = (1 - 6 * d + d ^ 2, 4 * (1 - d)) := by
  rw [quadPow4_formula d 1 1]
  ext <;> ring

/--
**Proved:**
For all `d, a, b : ℤ`, the real-part difference between `quadPow4 d (a, b)` and
`(quadNorm d (a, b)) ^ 2` equals `-8 * d * a ^ 2 * b ^ 2`.

**Intuition:**
Isolates the exact algebraic defect separating the fourth-power Weil character from the
squared norm divisor character across all imaginary quadratic fields at once.
-/
@[unconditional]
theorem quadPow4_real_diff_eq (d a b : ℤ) :
    (quadPow4 d (a, b)).1 - (quadNorm d (a, b)) ^ 2 = -8 * d * a ^ 2 * b ^ 2 := by
  rw [quadPow4_formula d a b]
  unfold quadNorm
  ring

/--
**Proved:**
For every `d : ℤ` with `0 < d` and all nonzero `a, b : ℤ`,
`quadPow4 d (a, b) ≠ ((quadNorm d (a, b)) ^ 2, 0)`.

**Intuition:**
Whenever `d > 0` and neither coordinate vanishes, the real-part defect `-8 * d * a ^ 2 * b ^ 2`
is strictly negative, separating `α⁴` from `N(α)²` uniformly without finite case checks.
-/
@[unconditional]
theorem quadPow4_ne_normSq_all_pos_int {d a b : ℤ} (hd : 0 < d) (ha : a ≠ 0) (hb : b ≠ 0) :
    quadPow4 d (a, b) ≠ ((quadNorm d (a, b)) ^ 2, 0) := by
  intro heq
  have h1 : (quadPow4 d (a, b)).1 = (quadNorm d (a, b)) ^ 2 := congrArg Prod.fst heq
  have hdiff := quadPow4_real_diff_eq d a b
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hneg : -8 * d * a ^ 2 * b ^ 2 < 0 := by
    have hpos : 0 < d * a ^ 2 * b ^ 2 := mul_pos (mul_pos hd ha2) hb2
    linarith
  linarith

/--
**Proved:**
For every `d : ℕ` with `0 < d`,
`quadPow4 (d : ℤ) (1, 1) ≠ ((quadNorm (d : ℤ) (1, 1)) ^ 2, 0)`.

**Intuition:**
Specializes universal Weil-vs-divisor separation to `α = 1 + √-d` for every positive integer `d`,
generalizing the earlier `d ∈ {1, 3, 7}` check to the entire infinite family.
-/
@[unconditional]
theorem quadPow4_one_one_ne_normSq_all_pos_nat {d : ℕ} (hd : 0 < d) :
    quadPow4 (d : ℤ) (1, 1) ≠ ((quadNorm (d : ℤ) (1, 1)) ^ 2, 0) :=
  quadPow4_ne_normSq_all_pos_int (by exact_mod_cast hd) (by norm_num) (by norm_num)

/--
**Proved:**
For every `ℚ`-vector space `V`, every linear endomorphism `T : V →ₗ[ℚ] V`, and every `d : ℤ`
with `0 < d`, `div4Eigenspace T d ⊓ weilEigenspace T d = ⊥`.

**Intuition:**
The divisor eigenspace and the Weil eigenspace intersect trivially for every imaginary
quadratic parameter `d > 0`, without restriction to `d ∈ {1, 3, 7}`.
-/
@[unconditional]
theorem weil_disjoint_div4_all_pos_int {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : V →ₗ[ℚ] V) {d : ℤ} (hd : 0 < d) :
    div4Eigenspace T d ⊓ weilEigenspace T d = ⊥ :=
  weil_disjoint_div4 T hd

/--
**Proved:**
Natural-number specialization: for every `d : ℕ` with `0 < d`, every `ℚ`-vector space `V`, and
every `T : V →ₗ[ℚ] V`, `div4Eigenspace T (d : ℤ) ⊓ weilEigenspace T (d : ℤ) = ⊥`.

**Intuition:**
Packages universal trivial intersection of divisor and Weil eigenspaces indexed by all positive
integers `d : ℕ`.
-/
@[unconditional]
theorem weil_disjoint_div4_all_pos_nat {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : V →ₗ[ℚ] V) {d : ℕ} (hd : 0 < d) :
    div4Eigenspace T (d : ℤ) ⊓ weilEigenspace T (d : ℤ) = ⊥ :=
  weil_disjoint_div4 T (by exact_mod_cast hd)

/-! ## Part 3 — Unified Infinite-Tower Functoriality (`∀ k ≥ 1`)
-/

/--
**Proved:**
For every `k : ℕ` with `1 ≤ k`, simultaneously establishes:
1. Functorial preservation of `isHodge` and `pairFree` for `kH4_70 k` at `70 * k` and for
   `k • orbA110` and `k • orbB110` at `110 * k` (plus `isHodge` for `ka70 k` at `70 * k`).
2. Exact order-`2` torsion on `ka70 k` at `70 * k` via `ka70_exact_order2_torsion_tower`, plus
   full Galois-uniform exclusion of `u · (k · a₇₀)` for every unit `u : (ZMod (70 * k))ˣ`.
3. All four lifted integer identities at `110 * k` via `m110k_all_four_identities_lifted`.
4. Exact order-`2` torsion on both `orbA110` and `orbB110` at the base level `M = 110`.

**Intuition:**
Unifies the `M = 70k` and `M = 110k` infinite cover towers into one all-level functoriality
theorem separating lifted relation memberships from mod-`2` obstructions.
-/
@[unconditional]
theorem infinite_cover_tower_functoriality {k : ℕ} (hk : 1 ≤ k) :
    (isHodge (70 * k) 3 (ka70 k) ∧
     isHodge (70 * k) 2 (kH4_70 k) ∧ pairFree (70 * k) (kH4_70 k) ∧
     isHodge (110 * k) 3 (fun i => k * orbA110 i) ∧ pairFree (110 * k) (fun i => k * orbA110 i) ∧
     isHodge (110 * k) 3 (fun i => k * orbB110 i) ∧ pairFree (110 * k) (fun i => k * orbB110 i)) ∧
    ((2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDSpanWithH4Z k ∧
     (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDNoTailSpanWithH4Z k ∧
     f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relWithH4SpanF2 k ∧
     charVecModZ (70 * k) (ka70 k) ∉ relWithH4SpanZ k ∧
     f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relSpanF2 (70 * k) ∧
     charVecModZ (70 * k) (ka70 k) ∉ relSpanZ (70 * k)) ∧
    (∀ u : (ZMod (70 * k))ˣ,
      f2Red (charVecModZ (70 * k) (scaleMod (70 * k) (u : ZMod (70 * k)).val (ka70 k))) ∉
        relSpanF2 (70 * k) ∧
      charVecModZ (70 * k) (scaleMod (70 * k) (u : ZMod (70 * k)).val (ka70 k)) ∉
        relSpanZ (70 * k)) ∧
    ((charVecModZ (110 * k) (fun i => k * orbA110 i) -
      charVecModZ (110 * k) (fun i => k * orbB110 i) ∈ m110kHDSpanZ k) ∧
     ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbA110 i) ∈ m110kHDSpanZ k) ∧
     ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbA110 i) ∈ m110kHDNoTailSpanZ k) ∧
     ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbB110 i) ∈ m110kHDSpanZ k)) ∧
    (((2 : ℤ) • charVecModZ 110 orbA110 ∈ m110kHDSpanZ 1 ∧
      (2 : ℤ) • charVecModZ 110 orbA110 ∈ m110kHDNoTailSpanZ 1 ∧
      (2 : ℤ) • charVecModZ 110 orbB110 ∈ m110kHDSpanZ 1) ∧
     (f2Red (charVecModZ 110 orbA110) ∉ m110AllSpanF2 ∧
      charVecModZ 110 orbA110 ∉ m110AllSpanZ) ∧
     (f2Red (charVecModZ 110 orbB110) ∉ m110AllSpanF2 ∧
      charVecModZ 110 orbB110 ∉ m110AllSpanZ)) := by
  have h70 : k * 70 = 70 * k := by ring
  have h110 : k * 110 = 110 * k := by ring
  have hH4 := isHodge_pairFree_H4_70
  have hAB := orbA110_orbB110_valid
  refine ⟨⟨isHodge_ka70 hk,
           h70 ▸ isHodge_scale hk hH4.1,
           h70 ▸ pairFree_scale hk hH4.2,
           h110 ▸ isHodge_scale hk hAB.1.1,
           h110 ▸ pairFree_scale hk hAB.1.2.1,
           h110 ▸ isHodge_scale hk hAB.2.1,
           h110 ▸ pairFree_scale hk hAB.2.2.1⟩,
          ka70_exact_order2_torsion_tower hk,
          fun u => u_ka70_not_in_relSpanF2_and_relSpanZ hk u,
          m110k_all_four_identities_lifted hk,
          m110_exact_order2_torsion_orbA_orbB⟩

/-! ## Part 4 — Sharp Negative Controls
-/

/--
**Proved:**
The naive doubled support lift `w220NaiveVec` at `M = 220` (`k = 2`) pairs to `1 : ZMod 2`
against both `HD_{220}(2, 23)` and `HD_notail_{220}(2, 23)`.

**Intuition:**
Shows sharply that naive point-doubling fails to lift the `M = 110` mod-`2` obstruction
functional even one step up the tower to `M = 220`.
-/
@[unconditional]
theorem naive_m220_lift_failure_control :
    pairF2 220 w220NaiveVec (relVecF2 220 (.hd 2 23 (by decide) (by decide) (by decide) (by decide))) = 1 ∧
    pairF2 220 w220NaiveVec (relVecF2 220 (.hdNoTail 2 23 (by decide) (by decide) (by decide) (by decide))) = 1 :=
  w220Naive_fails_on_hd_2_23

/--
**Proved:**
Omitting any non-unit real embedding (`σ j ≠ 1`) or any prime in `ratPrimeSupport N` breaks
the all-places balance with an exact nonzero residual; concretely over `ℚ(√2)`, dropping
`σ₂ = 3 - 2√2` leaves positive residual `Real.log (3 + 2√2) > 0`, and dropping `p₀ = 7` on
`N = 7` leaves nonzero residual `Real.log 7`.

**Intuition:**
Certifies that the all-places balance requirement is sharp at both archimedean and finite
places simultaneously.
-/
@[unconditional]
theorem dropped_place_breaks_period_balance_controls :
    (∀ (T : AllPlacesHodgePeriodTower) (j : Fin T.f), T.σ j ≠ 1 →
      ((∑ i ∈ Finset.univ.erase j, Real.log (T.σ i)) + ∑ p ∈ T.S, padicLogNorm p T.N =
        -Real.log (T.σ j)) ∧
      ((∑ i ∈ Finset.univ.erase j, Real.log (T.σ i)) + ∑ p ∈ T.S, padicLogNorm p T.N ≠ 0)) ∧
    (∀ (T : AllPlacesHodgePeriodTower) (p₀ : ℕ), p₀ ∈ ratPrimeSupport T.N →
      ((∑ i : Fin T.f, Real.log (T.σ i)) + ∑ p ∈ T.S.erase p₀, padicLogNorm p T.N =
        -padicLogNorm p₀ T.N) ∧
      ((∑ i : Fin T.f, Real.log (T.σ i)) + ∑ p ∈ T.S.erase p₀, padicLogNorm p T.N ≠ 0)) ∧
    (let u₁ : ℝ := 3 + 2 * Real.sqrt 2
     let u₂ : ℝ := 3 - 2 * Real.sqrt 2
     u₂ ≠ 1 ∧ Real.log u₁ = -Real.log u₂ ∧ 0 < Real.log u₁ ∧ Real.log u₁ ≠ 0) ∧
    (let q7 : ℚˣ := natToRatUnit (by norm_num : (7 : ℕ) ≠ 0)
     (Real.log (3 + Real.sqrt 2) + Real.log (3 - Real.sqrt 2) = Real.log 7) ∧
     (archLogNorm q7 + ∑ p ∈ ({7} : Finset ℕ).erase 7, padicLogNorm p q7 ≠ 0)) :=
  ⟨period_tower_cannot_drop_archimedean,
   period_tower_cannot_drop_prime,
   drop_archimedean_sqrt2_control,
   drop_prime_place_sqrt2_control⟩

/--
**Proved:**
Sharp `d = 0` boundary control:
1. At `d = 0`, `quadPow4 0 (1, 1) = (1, 4)` while `((quadNorm 0 (1, 1)) ^ 2, 0) = (1, 0)`: the
   real-part defect `-8 * d` vanishes identically so `(quadPow4 0 (1, 1)).1 = (quadNorm 0 (1, 1)) ^ 2`,
   while the dual-number nilpotent coordinate `4` remains nonzero (and at `(1, 0)`, both pairs
   equal `(1, 0)` identically).
2. The resultant factor `16 * d * (1 + d) ^ 2` vanishes at `d = 0`.
3. For every `ℚ`-vector space `V` and `T : V →ₗ[ℚ] V`, `div4Eigenspace T 0 ≤ weilEigenspace T 0`.
4. For `T = LinearMap.id : ℚ →ₗ[ℚ] ℚ`, `div4Eigenspace LinearMap.id 0 ⊓ weilEigenspace LinearMap.id 0 = ⊤ ≠ ⊥`.

**Intuition:**
Demonstrates that positivity `0 < d` is strictly necessary for Weil-vs-divisor eigenspace
separation: at `d = 0` the divisor eigenspace sits inside the Weil eigenspace and their
intersection is maximally nontrivial on `ℚ`.
-/
@[unconditional]
theorem d_zero_collapse_control :
    (quadPow4 0 (1, 1) = (1, 4) ∧ ((quadNorm 0 (1, 1)) ^ 2, (0 : ℤ)) = (1, 0) ∧
     (quadPow4 0 (1, 1)).1 = (quadNorm 0 (1, 1)) ^ 2 ∧
     quadPow4 0 (1, 0) = ((quadNorm 0 (1, 0)) ^ 2, 0)) ∧
    ((16 : ℤ) * 0 * (1 + 0) ^ 2 = 0) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℚ V] (T : V →ₗ[ℚ] V),
      div4Eigenspace T 0 ≤ weilEigenspace T 0) ∧
    (div4Eigenspace (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 0 ⊓
       weilEigenspace (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 0 = ⊤ ∧
     (⊤ : Submodule ℚ ℚ) ≠ ⊥) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by norm_num, ?_, ?_⟩
  · intro V _ _ T v hv
    simp only [div4Eigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hv
    simp only [weilEigenspace, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    norm_num at hv ⊢
    rw [hv, hv]
    simp only [two_smul]
    abel
  · have hdiv : div4Eigenspace (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 0 = ⊤ := by
      ext v; simp [div4Eigenspace]
    have hweil : weilEigenspace (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 0 = ⊤ := by
      ext v; simp [weilEigenspace]; ring
    rw [hdiv, hweil, top_inf_eq]
    exact ⟨rfl, top_ne_bot⟩

/-! ## Part 5 — Master Headline Theorem
-/

/--
**Proved:**
Unconditional master theorem combining:
1. All-places log-covolume balance, scaled cover-level balance (`∀ k ≥ 1`), and all-places
   archimedean anti-collapse for every `T : AllPlacesHodgePeriodTower`, plus the concrete
   non-vacuous `canonicalSqrt2PeriodTower` witness.
2. Universal all-`d > 0` Weil-character separation: `quadPow4 (d : ℤ) (1, 1) ≠
   ((quadNorm (d : ℤ) (1, 1)) ^ 2, 0)` for every `d : ℕ` with `0 < d`, and
   `div4Eigenspace T d ⊓ weilEigenspace T d = ⊥` for every `d : ℤ` with `0 < d`, every
   `ℚ`-vector space `V`, and every `T : V →ₗ[ℚ] V`.
3. Unified infinite-tower functoriality (`∀ k ≥ 1`) combining `M = 70k` exact order-`2`
   torsion, Galois-uniform exclusion, `M = 110k` lifted integer identities, and `M = 110`
   base order-`2` torsion.
4. Sharp negative controls: naive `M = 220` lift failure on `HD(2, 23)` and
   `HD_notail(2, 23)`, dropped-place balance failures (general and `ℚ(√2)`), and exact
   `d = 0` eigenspace and real-part collapse.

**Intuition:**
Summarizes the kernel-verified period-rigidity frontier uniting democratic all-places balance,
universal `d > 0` Weil-vs-divisor separation, and infinite cover-tower torsion survival,
together with sharp failure controls whenever any hypothesis is relaxed.
-/
@[unconditional]
theorem growing_cover_tower_all_places_period_rigidity_headline :
    (∀ T : AllPlacesHodgePeriodTower,
      (∑ i : Fin T.f, Real.log (T.σ i) + ∑ p ∈ T.S, padicLogNorm p T.N = 0) ∧
      (∀ k : ℕ, ∀ hk : 1 ≤ k,
        ∀ qk : ℚˣ, qk = natToRatUnit (Nat.ne_of_gt hk) →
        (Real.log (k : ℝ) + ∑ i : Fin T.f, Real.log (T.σ i)) +
          ∑ p ∈ T.S ∪ k.primeFactors, padicLogNorm p (qk * T.N) = 0) ∧
      (∀ e : ℕ → ℕ, (∀ p ∈ T.S, -(e p : ℤ) ≤ padicValRat p (T.N : ℚ)) →
        ∏ p ∈ T.S, (p : ℝ) ^ (-(e p : ℤ)) ≤ ∏ i : Fin T.f, T.σ i)) ∧
    (canonicalSqrt2PeriodTower.f = 2 ∧
     ∑ i : Fin canonicalSqrt2PeriodTower.f, Real.log (canonicalSqrt2PeriodTower.σ i) +
       ∑ p ∈ canonicalSqrt2PeriodTower.S, padicLogNorm p canonicalSqrt2PeriodTower.N = 0) ∧
    (∀ d : ℕ, 0 < d → quadPow4 (d : ℤ) (1, 1) ≠ ((quadNorm (d : ℤ) (1, 1)) ^ 2, 0)) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℚ V] (T : V →ₗ[ℚ] V) (d : ℤ),
      0 < d → div4Eigenspace T d ⊓ weilEigenspace T d = ⊥) ∧
    (∀ k : ℕ, 1 ≤ k →
      ((2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDSpanWithH4Z k ∧
       (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDNoTailSpanWithH4Z k ∧
       f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relWithH4SpanF2 k ∧
       charVecModZ (70 * k) (ka70 k) ∉ relWithH4SpanZ k ∧
       f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relSpanF2 (70 * k) ∧
       charVecModZ (70 * k) (ka70 k) ∉ relSpanZ (70 * k)) ∧
      ((charVecModZ (110 * k) (fun i => k * orbA110 i) -
        charVecModZ (110 * k) (fun i => k * orbB110 i) ∈ m110kHDSpanZ k) ∧
       ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbA110 i) ∈ m110kHDSpanZ k) ∧
       ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbA110 i) ∈ m110kHDNoTailSpanZ k) ∧
       ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbB110 i) ∈ m110kHDSpanZ k))) ∧
    (pairF2 220 w220NaiveVec (relVecF2 220 (.hd 2 23 (by decide) (by decide) (by decide) (by decide))) = 1 ∧
     pairF2 220 w220NaiveVec (relVecF2 220 (.hdNoTail 2 23 (by decide) (by decide) (by decide) (by decide))) = 1) ∧
    (∀ (T : AllPlacesHodgePeriodTower) (j : Fin T.f), T.σ j ≠ 1 →
      (∑ i ∈ Finset.univ.erase j, Real.log (T.σ i)) + ∑ p ∈ T.S, padicLogNorm p T.N ≠ 0) ∧
    (∀ (T : AllPlacesHodgePeriodTower) (p₀ : ℕ), p₀ ∈ ratPrimeSupport T.N →
      (∑ i : Fin T.f, Real.log (T.σ i)) + ∑ p ∈ T.S.erase p₀, padicLogNorm p T.N ≠ 0) ∧
    ((quadPow4 0 (1, 1)).1 = (quadNorm 0 (1, 1)) ^ 2 ∧
     quadPow4 0 (1, 0) = ((quadNorm 0 (1, 0)) ^ 2, 0) ∧
     div4Eigenspace (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 0 ⊓
       weilEigenspace (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 0 = ⊤ ∧
     (⊤ : Submodule ℚ ℚ) ≠ ⊥) :=
  ⟨fun T =>
     ⟨period_tower_all_places_balance T,
      fun _ hk _ hqk => by subst hqk; exact period_tower_scaled_level_balance T hk,
      fun e hval => period_tower_arch_anti_collapse T e hval⟩,
   ⟨rfl, period_tower_all_places_balance canonicalSqrt2PeriodTower⟩,
   fun _ hd => quadPow4_one_one_ne_normSq_all_pos_nat hd,
   fun _ _ _ T _ hd => weil_disjoint_div4_all_pos_int T hd,
   fun _ hk =>
     ⟨(infinite_cover_tower_functoriality hk).2.1,
      (infinite_cover_tower_functoriality hk).2.2.2.1⟩,
   naive_m220_lift_failure_control,
   fun T j hne => (dropped_place_breaks_period_balance_controls.1 T j hne).2,
   fun T p₀ hp₀ => (dropped_place_breaks_period_balance_controls.2.1 T p₀ hp₀).2,
   ⟨d_zero_collapse_control.{0}.1.2.2.1,
    d_zero_collapse_control.{0}.1.2.2.2,
    d_zero_collapse_control.{0}.2.2.2.1,
    d_zero_collapse_control.{0}.2.2.2.2⟩⟩

end UniversalRelativityCert.Frontiers.Hodge.GrowingCoverTowerAllPlacesPeriodRigidity
