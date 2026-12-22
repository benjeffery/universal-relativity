import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Arithmetic.AdelicPhaseCompatibility
import UniversalRelativityCert.Arithmetic.AdelicKirillovSeesawAndPoissonGlue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Finite-`S` Sobolev Prime Weighting, Projective Marginalisation, and Weil Square Cutoff

**Proved:** Establishes an unconditional (`@[unconditional]`, `𝒱 = ∅`, zero custom postulates,
zero external project dependencies) Lean 4.36.0 certificate formalizing the exact algebraic
and analytic core of both finite-prime Sobolev weighting mechanisms:
1. **Finite-`S` Euler-product renormalisation & exact projective marginalisation (Form 1):**
   Defines `localEulerFactor p β := (1 - p ^ (-β))⁻¹`, `finiteEulerZ S β`, and
   `finiteSmoothWeight S β N`. Proves strict positivity and insertion multiplicativity, exact
   geometric marginalisation
   `HasSum (fun j => finiteSmoothWeight (insert q S) β (N * q ^ j)) (finiteSmoothWeight S β N)`
   for every `q ∉ S` (`2 ≤ q`), the strict failure control when `(1 - q ^ (-β))` is omitted,
   and the exact rational witness at `β = 2, S = {2, 3}, q = 5, N = 18` (`3/2`, `25/16`, `1/486`,
   and ratio `25/24`).
2. **Critical-approach Sobolev exponent `s(X) = 1 / 2 + c / (2 log X)` & suspension (Form 1):**
   Defines `critSobolevExp X c` and `taperFactor p X c := p ^ (-(c / log X))`. Proves the exact
   exponential representation, uniform two-sided sandwich `exp (-c) ≤ taperFactor p X c < 1`
   for `2 ≤ p ≤ X`, exact factorization `p ^ (-(2 * s(X))) = (1 / p) * taperFactor p X c`,
   convergence `taperFactor p X c → 1` as `X → +∞` at every fixed prime `p`, and contrasts
   against fixed supercritical collapse (`s > 1 / 2 → 0`), subcritical blow-up (`s < 1 / 2 → +∞`),
   and critical flatness (`s = 1 / 2 → 1`).
3. **Phase-space Sobolev square `S_λ`, Weil half-density uniqueness, & rank-1/rank-2 Euler factors
   (Form 2):**
   Defines `weilPrimeWeight p k α := log p / p ^ (k * α)` and `squarePrimeSum S K α G`. Proves
   automatic prime truncation (`squarePrimeSum S K α G = squarePrimeSum (S.filter (· ≤ λ)) K α G`
   whenever `G` vanishes for `|x| > log λ`), re-links
   `AdelicPhaseCompatibility.half_density_iff_re_eq_half`, proves strict monotonicity of
   `weilPrimeWeight p k α` around `α = 1 / 2` (uniqueness of the critical half-density weight),
   proves strict drop when `p = 2` is omitted, proves rank-1 scalar `U(1)` Frobenius Euler-factor
   non-vanishing for `Re(s) > 0`, and re-links rank-2 modular/Hasse–Weil Euler-factor
   non-vanishing under the Ramanujan bound (`AdelicKirillovSeesawAndPoissonGlue`) with exact
   Satake factorization and the `p = 2, a_p = 3, s = 1` violation control.

**Intuition:** Formalizes the exact laws that keep a finite-prime observer suspended in the
middle — projective Euler normalisation `(1 - q^(-β))`, Mertens-rate tapering
`s(X) = 1/2 + c / (2 log X)`, automatic square cutoff `S_λ`, and strict uniqueness of the
critical Weil weight `log p / p^(k/2)`.

* **Scope:** Covers finite sets of naturals `p ≥ 2`, real Sobolev exponents `β > 0` and
  `α : ℝ`, compactly-supported test functions `G : ℝ → ℝ`, and local rank-1/rank-2 Euler
  factors.
* **Verification status:** All theorems in this module are `@[unconditional]` (`𝒱 = ∅`).
-/

namespace UniversalRelativityCert.Frontiers.SobolevPrimeWeightingAndWeilSquare

open scoped BigOperators
open Filter Finset Topology
open UniversalRelativityCert.Arithmetic.AdelicPhaseCompatibility
  (half_density_iff_re_eq_half)
open UniversalRelativityCert.Arithmetic.AdelicKirillovSeesawAndPoissonGlue
  (hecke_euler_nonvanishing_ramanujan neg_control_ramanujan_violation)

/-! ## Section 1: Finite-`S` Euler-Product Renormalisation & Projective Marginalisation -/

/-- Local Euler normalisation factor `(1 - p ^ (-β))⁻¹` at base `p` and inverse temperature `β`. -/
noncomputable def localEulerFactor (p : ℕ) (β : ℝ) : ℝ :=
  (1 - (p : ℝ) ^ (-β))⁻¹

/-- Finite-`S` Euler partition function `Z_S(β) = ∏_{p ∈ S} (1 - p ^ (-β))⁻¹`. -/
noncomputable def finiteEulerZ (S : Finset ℕ) (β : ℝ) : ℝ :=
  ∏ p ∈ S, localEulerFactor p β

/-- Normalised finite-`S` smooth Boltzmann weight `N ^ (-β) / Z_S(β)`. -/
noncomputable def finiteSmoothWeight (S : Finset ℕ) (β : ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) ^ (-β)) / finiteEulerZ S β

/--
**Proved:** For `β > 0` and any finite set `S` with `∀ p ∈ S, 2 ≤ p`, every local factor
satisfies `1 < localEulerFactor p β`, the partition function satisfies `0 < finiteEulerZ S β`
and `1 ≤ finiteEulerZ S β`, and inserting `q ∉ S` multiplies `finiteEulerZ` by
`localEulerFactor q β`.
-/
@[unconditional]
theorem finiteEulerZ_pos_and_insert {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p)
    {β : ℝ} (hβ : 0 < β) {q : ℕ} (hq : q ∉ S) :
    (∀ p ∈ S, 1 < localEulerFactor p β) ∧
    0 < finiteEulerZ S β ∧
    1 ≤ finiteEulerZ S β ∧
    finiteEulerZ (insert q S) β = localEulerFactor q β * finiteEulerZ S β := by
  have hloc : ∀ p ∈ S, 1 < localEulerFactor p β := by
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := hS p hp; omega : 1 < p)
    have hpow_pos : 0 < (p : ℝ) ^ (-β) := Real.rpow_pos_of_pos (by linarith) (-β)
    have hpow_lt : (p : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hβ)
    unfold localEulerFactor
    rw [one_lt_inv₀ (by linarith)]
    linarith
  have hge1 : 1 ≤ finiteEulerZ S β := by
    unfold finiteEulerZ
    exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      (fun p hp => le_of_lt (hloc p hp))
  have hpos : 0 < finiteEulerZ S β := by linarith
  have hins : finiteEulerZ (insert q S) β = localEulerFactor q β * finiteEulerZ S β := by
    unfold finiteEulerZ
    exact Finset.prod_insert hq
  exact ⟨hloc, hpos, hge1, hins⟩

/--
**Proved:** (Exact Projective Marginalisation) For `S` with `∀ p ∈ S, 2 ≤ p`, `q ∉ S` with
`2 ≤ q`, `β > 0`, and `1 ≤ N`:
1. `HasSum (fun j => finiteSmoothWeight (insert q S) β (N * q ^ j)) (finiteSmoothWeight S β N)`
   (adding prime `q` and summing out `q^j` recovers the exact `S`-level weight);
2. Omitting the `(1 - q ^ (-β))` renormalisation factor inflates the marginal sum by the
   strict factor `localEulerFactor q β > 1`.

**Intuition:** Adding a new prime link multiplies the vacuum normalisation by `(1 - q^(-β))`,
which is the exact compatibility law of a projective Araki–Woods / Bost–Connes state.
-/
@[unconditional]
theorem projective_marginalisation_exact {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p)
    {q : ℕ} (hq_mem : q ∉ S) (hq : 2 ≤ q) {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun j : ℕ => finiteSmoothWeight (insert q S) β (N * q ^ j))
      (finiteSmoothWeight S β N) ∧
    HasSum (fun j : ℕ => ((N * q ^ j : ℕ) : ℝ) ^ (-β) / finiteEulerZ S β)
      (localEulerFactor q β * finiteSmoothWeight S β N) ∧
    finiteSmoothWeight S β N < localEulerFactor q β * finiteSmoothWeight S β N := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hr_nn : 0 ≤ (q : ℝ) ^ (-β) := Real.rpow_nonneg (le_of_lt hqpos) (-β)
  have hr_lt : (q : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hβ)
  have hgeom : HasSum (fun j : ℕ => ((q : ℝ) ^ (-β)) ^ j) (localEulerFactor q β) := by
    simpa [localEulerFactor] using hasSum_geometric_of_lt_one hr_nn hr_lt
  have hterm : ∀ j : ℕ, ((N * q ^ j : ℕ) : ℝ) ^ (-β) =
      (N : ℝ) ^ (-β) * ((q : ℝ) ^ (-β)) ^ j := by
    intro j
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (le_of_lt hNpos) (pow_nonneg (le_of_lt hqpos) j)]
    congr 1
    rw [← Real.rpow_natCast (q : ℝ) j, ← Real.rpow_mul (le_of_lt hqpos),
        ← Real.rpow_natCast ((q : ℝ) ^ (-β)) j, ← Real.rpow_mul (le_of_lt hqpos)]
    ring_nf
  have ⟨_, hZpos, _, hins⟩ := finiteEulerZ_pos_and_insert hS hβ hq_mem
  have hr_pos : 0 < (q : ℝ) ^ (-β) := Real.rpow_pos_of_pos hqpos (-β)
  have hq_loc_gt : 1 < localEulerFactor q β := by
    unfold localEulerFactor
    rw [one_lt_inv₀ (by linarith)]
    linarith
  have hq_loc_pos : 0 < localEulerFactor q β := by linarith
  have hsum_exact : HasSum (fun j : ℕ => finiteSmoothWeight (insert q S) β (N * q ^ j))
      (finiteSmoothWeight S β N) := by
    have hrew : (fun j : ℕ => finiteSmoothWeight (insert q S) β (N * q ^ j)) =
        (fun j : ℕ => (finiteSmoothWeight S β N / localEulerFactor q β) * ((q : ℝ) ^ (-β)) ^ j) := by
      ext j
      unfold finiteSmoothWeight
      rw [hins, hterm j]
      field_simp [hZpos.ne', hq_loc_pos.ne']
    rw [hrew]
    have h := hgeom.mul_left (finiteSmoothWeight S β N / localEulerFactor q β)
    have hval : (finiteSmoothWeight S β N / localEulerFactor q β) * localEulerFactor q β =
        finiteSmoothWeight S β N := div_mul_cancel₀ _ hq_loc_pos.ne'
    rwa [hval] at h
  have hsum_bad : HasSum (fun j : ℕ => ((N * q ^ j : ℕ) : ℝ) ^ (-β) / finiteEulerZ S β)
      (localEulerFactor q β * finiteSmoothWeight S β N) := by
    have hrew : (fun j : ℕ => ((N * q ^ j : ℕ) : ℝ) ^ (-β) / finiteEulerZ S β) =
        (fun j : ℕ => finiteSmoothWeight S β N * ((q : ℝ) ^ (-β)) ^ j) := by
      ext j
      unfold finiteSmoothWeight
      rw [hterm j]
      ring
    rw [hrew]
    have h := hgeom.mul_left (finiteSmoothWeight S β N)
    rwa [mul_comm] at h
  have hw_pos : 0 < finiteSmoothWeight S β N := by
    unfold finiteSmoothWeight
    exact div_pos (Real.rpow_pos_of_pos hNpos (-β)) hZpos
  have hstrict : finiteSmoothWeight S β N < localEulerFactor q β * finiteSmoothWeight S β N := by
    nlinarith
  exact ⟨hsum_exact, hsum_bad, hstrict⟩

/--
**Proved:** Exact rational witness for `β = 2`, `S = {2, 3}`, `q = 5`, `N = 18`:
`Z_{2,3}(2) = 3/2`, `Z_{2,3,5}(2) = 25/16`, `localEulerFactor 5 2 = 25/24`,
`finiteSmoothWeight {2,3} 2 18 = 1/486`, and the exact infinite marginal sum over `5^j`
equals `1/486`.
-/
@[unconditional]
theorem projective_marginalisation_witness_235 :
    finiteEulerZ {2, 3} 2 = 3 / 2 ∧
    finiteEulerZ {2, 3, 5} 2 = 25 / 16 ∧
    localEulerFactor 5 2 = 25 / 24 ∧
    finiteSmoothWeight {2, 3} 2 18 = 1 / 486 ∧
    (∑' j : ℕ, finiteSmoothWeight {2, 3, 5} 2 (18 * 5 ^ j)) = 1 / 486 := by
  have h2 : localEulerFactor 2 2 = 4 / 3 := by
    unfold localEulerFactor
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have h3 : localEulerFactor 3 2 = 9 / 8 := by
    unfold localEulerFactor
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have h5 : localEulerFactor 5 2 = 25 / 24 := by
    unfold localEulerFactor
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hz23 : finiteEulerZ {2, 3} 2 = 3 / 2 := by
    unfold finiteEulerZ
    rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3), h2, h3]
    norm_num
  have hz235 : finiteEulerZ {2, 3, 5} 2 = 25 / 16 := by
    have hins : ({2, 3, 5} : Finset ℕ) = insert 5 {2, 3} := by decide
    rw [hins]
    unfold finiteEulerZ
    rw [Finset.prod_insert (by decide : (5 : ℕ) ∉ ({2, 3} : Finset ℕ))]
    rw [h5, show ∏ p ∈ ({2, 3} : Finset ℕ), localEulerFactor p 2 = 3 / 2 from hz23]
    norm_num
  have hw18 : finiteSmoothWeight {2, 3} 2 18 = 1 / 486 := by
    unfold finiteSmoothWeight
    rw [hz23, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
    norm_num
  have hmarg : (∑' j : ℕ, finiteSmoothWeight {2, 3, 5} 2 (18 * 5 ^ j)) = 1 / 486 := by
    have hins : ({2, 3, 5} : Finset ℕ) = insert 5 {2, 3} := by decide
    rw [hins]
    have h := (projective_marginalisation_exact (S := {2, 3})
      (by intro p hp; fin_cases hp <;> norm_num)
      (q := 5) (by decide) (by norm_num) (β := 2) (by norm_num) (N := 18) (by norm_num)).1
    rw [h.tsum_eq, hw18]
  exact ⟨hz23, hz235, h5, hw18, hmarg⟩

/-! ## Section 2: Critical-Approach Sobolev Exponent `s(X) = 1/2 + c/(2 log X)` -/

/-- Critical-approach Sobolev exponent `s(X) = 1 / 2 + c / (2 log X)`. -/
noncomputable def critSobolevExp (X c : ℝ) : ℝ :=
  1 / 2 + c / (2 * Real.log X)

/-- Smooth prime taper factor `p ^ (-(c / log X))`. -/
noncomputable def taperFactor (p : ℕ) (X c : ℝ) : ℝ :=
  (p : ℝ) ^ (-(c / Real.log X))

/--
**Proved:** For `1 < X`, `0 < c`, and `2 ≤ p ≤ X`:
1. `taperFactor p X c = Real.exp (-c * (Real.log p / Real.log X))`;
2. `Real.exp (-c) ≤ taperFactor p X c ∧ taperFactor p X c < 1` (uniformly bounded away from
   `0` and `1` across the entire finite prime set `S_X`);
3. `(p : ℝ) ^ (-(2 * critSobolevExp X c)) = (1 / (p : ℝ)) * taperFactor p X c`;
4. For any fixed `2 ≤ p` and `c : ℝ`, `taperFactor p X c → 1` as `X → +∞`.

**Intuition:** At the Mertens rate `s(X) = 1/2 + c / (2 log X)`, fixed small primes relax
smoothly to exact half-density `p^(-1/2)` while primes near the cutoff `X` are uniformly
tapered by `exp (-c)`.
-/
@[unconditional]
theorem critSobolev_taper_sandwich {X c : ℝ} (hX : 1 < X) (hc : 0 < c)
    {p : ℕ} (hp : 2 ≤ p) (hpX : (p : ℝ) ≤ X) :
    taperFactor p X c = Real.exp (-c * (Real.log (p : ℝ) / Real.log X)) ∧
    Real.exp (-c) ≤ taperFactor p X c ∧
    taperFactor p X c < 1 ∧
    (p : ℝ) ^ (-(2 * critSobolevExp X c)) = (1 / (p : ℝ)) * taperFactor p X c ∧
    (∀ (c' : ℝ), Tendsto (fun Y : ℝ => taperFactor p Y c') atTop (nhds 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hlog_le : Real.log (p : ℝ) ≤ Real.log X := Real.log_le_log hp_pos hpX
  have hratio_le : Real.log (p : ℝ) / Real.log X ≤ 1 := (div_le_one hlogX_pos).mpr hlog_le
  have hratio_pos : 0 < Real.log (p : ℝ) / Real.log X := div_pos hlogp_pos hlogX_pos
  have hexp_eq : taperFactor p X c = Real.exp (-c * (Real.log (p : ℝ) / Real.log X)) := by
    unfold taperFactor
    rw [Real.rpow_def_of_pos hp_pos]
    congr 1; ring
  have hge : Real.exp (-c) ≤ taperFactor p X c := by
    rw [hexp_eq]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hlt : taperFactor p X c < 1 := by
    rw [hexp_eq, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  have hfac : (p : ℝ) ^ (-(2 * critSobolevExp X c)) = (1 / (p : ℝ)) * taperFactor p X c := by
    unfold critSobolevExp taperFactor
    have hsum : -(2 * (1 / 2 + c / (2 * Real.log X))) = -1 + -(c / Real.log X) := by
      field_simp [hlogX_pos.ne']; ring
    rw [hsum, Real.rpow_add hp_pos, Real.rpow_neg_one, one_div]
  have htend : ∀ c' : ℝ, Tendsto (fun Y : ℝ => taperFactor p Y c') atTop (nhds 1) := by
    intro c'
    have hdiv : Tendsto (fun Y : ℝ => -c' * (Real.log (p : ℝ) / Real.log Y)) atTop (nhds 0) := by
      have h0 : Tendsto (fun Y : ℝ => Real.log (p : ℝ) / Real.log Y) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      simpa using h0.const_mul (-c')
    have hcomp : Tendsto (fun Y : ℝ => Real.exp (-c' * (Real.log (p : ℝ) / Real.log Y)))
        atTop (nhds (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto.comp hdiv
    rw [Real.exp_zero] at hcomp
    refine hcomp.congr fun Y => ?_
    unfold taperFactor
    rw [Real.rpow_def_of_pos hp_pos]
    congr 1; ring
  exact ⟨hexp_eq, hge, hlt, hfac, htend⟩

/--
**Proved:** Contrasts fixed Sobolev exponents:
1. Supercritical (`s > 1 / 2`): `p ^ (1 - 2 * s) → 0` as `p → +∞` (weight collapses onto `p = 2`);
2. Subcritical (`s < 1 / 2`): `p ^ (1 - 2 * s) → +∞` as `p → +∞` (weight blows up);
3. Critical (`s = 1 / 2`): `p ^ (1 - 2 * (1 / 2)) = 1` for every `p > 0`.
-/
@[unconditional]
theorem supercritical_vs_subcritical_controls :
    (∀ {s : ℝ}, 1 / 2 < s → Tendsto (fun p : ℝ => p ^ (1 - 2 * s)) atTop (nhds 0)) ∧
    (∀ {s : ℝ}, s < 1 / 2 → Tendsto (fun p : ℝ => p ^ (1 - 2 * s)) atTop atTop) ∧
    (∀ {p : ℝ}, 0 < p → p ^ (1 - 2 * (1 / 2 : ℝ)) = 1) := by
  refine ⟨?_, ?_, fun _ => by norm_num⟩
  · intro s hs
    have hpos : 0 < 2 * s - 1 := by linarith
    have harg : Tendsto (fun p : ℝ => -(2 * s - 1) * Real.log p) atTop atBot :=
      Real.tendsto_log_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
    have hexp : Tendsto (fun p : ℝ => Real.exp (-(2 * s - 1) * Real.log p)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp harg
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
    rw [Real.rpow_def_of_pos hp]
    congr 1; ring
  · intro s hs
    have hpos : 0 < 1 - 2 * s := by linarith
    have harg : Tendsto (fun p : ℝ => (1 - 2 * s) * Real.log p) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop hpos
    have hexp : Tendsto (fun p : ℝ => Real.exp ((1 - 2 * s) * Real.log p)) atTop atTop :=
      Real.tendsto_exp_atTop.comp harg
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
    rw [Real.rpow_def_of_pos hp]
    congr 1; ring

/-! ## Section 3: Phase-Space Sobolev Square `S_λ`, Weil Weight Uniqueness & Euler Factors -/

/-- Prime-power Weil weight `log p / p ^ (k * α)`. -/
noncomputable def weilPrimeWeight (p k : ℕ) (α : ℝ) : ℝ :=
  Real.log (p : ℝ) / ((p : ℝ) ^ ((k : ℝ) * α))

/-- Finite-square prime-power Weil sum over primes `p ∈ S` and powers `1 ≤ k ≤ K`. -/
noncomputable def squarePrimeSum (S : Finset ℕ) (K : ℕ) (α : ℝ) (G : ℝ → ℝ) : ℝ :=
  ∑ p ∈ S, ∑ k ∈ Finset.Icc 1 K,
    weilPrimeWeight p k α * (G ((k : ℝ) * Real.log (p : ℝ)) + G (-((k : ℝ) * Real.log (p : ℝ))))

/--
**Proved:** (Automatic Square Truncation) If `1 ≤ lam` and `G x = 0` whenever
`Real.log lam < |x|`, then every prime `p > lam` drops out identically from `squarePrimeSum`:
`squarePrimeSum S K α G = squarePrimeSum (S.filter (fun p => (p : ℝ) ≤ lam)) K α G`.

**Intuition:** Compact phase-space support in `[-log λ, log λ]` automatically determines the
finite active prime set `S_λ = {p ≤ λ}` with no ad-hoc prime cutoff.
-/
@[unconditional]
theorem sobolev_square_auto_truncates_primes {lam : ℝ} (hlam : 1 ≤ lam)
    {G : ℝ → ℝ} (hsupp : ∀ x : ℝ, Real.log lam < |x| → G x = 0)
    (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) (K : ℕ) (α : ℝ) :
    squarePrimeSum S K α G =
      squarePrimeSum (S.filter (fun p => (p : ℝ) ≤ lam)) K α G := by
  unfold squarePrimeSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hle : (p : ℝ) ≤ lam
  · simp [hle]
  · simp only [hle, ite_false]
    have hgt : lam < (p : ℝ) := lt_of_not_ge hle
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := hS p hp; omega : 0 < p)
    have hlam_pos : 0 < lam := by linarith
    have hlog_lt : Real.log lam < Real.log (p : ℝ) := Real.log_lt_log hlam_pos hgt
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkl : Real.log lam < (k : ℝ) * Real.log (p : ℝ) := by nlinarith
    have h1 : G ((k : ℝ) * Real.log (p : ℝ)) = 0 :=
      hsupp _ (by rw [abs_of_pos (by nlinarith)]; exact hkl)
    have h2 : G (-((k : ℝ) * Real.log (p : ℝ))) = 0 :=
      hsupp _ (by rw [abs_neg, abs_of_pos (by nlinarith)]; exact hkl)
    rw [h1, h2, add_zero, mul_zero]

/--
**Proved:** Strict uniqueness of the critical Weil half-density weight `α = 1 / 2`:
1. Re-links `half_density_iff_re_eq_half`: `p * ‖p ^ (-a)‖² = 1 ↔ a.re = 1 / 2`;
2. For all `2 ≤ p` and `1 ≤ k`, `weilPrimeWeight p k α` is strictly decreasing in `α` around
   `1 / 2` (`weilPrimeWeight p k α = weilPrimeWeight p k (1 / 2) ↔ α = 1 / 2`);
3. Omitted-prime-2 control: if `2 ∈ S`, `1 ≤ K`, and `G(k log 2) + G(-k log 2) > 0` for
   `1 ≤ k ≤ K`, then omitting `p = 2` strictly decreases `squarePrimeSum`.
-/
@[unconditional]
theorem weil_half_density_uniqueness_and_drop_two_control :
    (∀ {p : ℕ} (a : ℂ), 2 ≤ p → ((p : ℝ) * ‖(p : ℂ) ^ (-a)‖ ^ 2 = 1 ↔ a.re = 1 / 2)) ∧
    (∀ {p k : ℕ} {α : ℝ}, 2 ≤ p → 1 ≤ k →
      (α < 1 / 2 → weilPrimeWeight p k (1 / 2) < weilPrimeWeight p k α) ∧
      (1 / 2 < α → weilPrimeWeight p k α < weilPrimeWeight p k (1 / 2)) ∧
      (weilPrimeWeight p k α = weilPrimeWeight p k (1 / 2) ↔ α = 1 / 2)) ∧
    (∀ {S : Finset ℕ} {K : ℕ} {G : ℝ → ℝ}, (2 : ℕ) ∈ S → 1 ≤ K →
      (∀ k ∈ Finset.Icc 1 K, 0 < G ((k : ℝ) * Real.log 2) + G (-((k : ℝ) * Real.log 2))) →
      squarePrimeSum (S.erase 2) K (1 / 2) G < squarePrimeSum S K (1 / 2) G) := by
  refine ⟨fun {p} a hp => half_density_iff_re_eq_half (p := p) hp a, ?_, ?_⟩
  · intro p k α hp hk
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    have hlt_left : α < 1 / 2 → weilPrimeWeight p k (1 / 2) < weilPrimeWeight p k α := fun hα => by
      unfold weilPrimeWeight
      have hden_lt : (p : ℝ) ^ ((k : ℝ) * α) < (p : ℝ) ^ ((k : ℝ) * (1 / 2)) :=
        Real.rpow_lt_rpow_of_exponent_lt hp_gt1 (by nlinarith)
      exact div_lt_div_of_pos_left hlog_pos (Real.rpow_pos_of_pos hp_pos _) hden_lt
    have hlt_right : 1 / 2 < α → weilPrimeWeight p k α < weilPrimeWeight p k (1 / 2) := fun hα => by
      unfold weilPrimeWeight
      have hden_lt : (p : ℝ) ^ ((k : ℝ) * (1 / 2)) < (p : ℝ) ^ ((k : ℝ) * α) :=
        Real.rpow_lt_rpow_of_exponent_lt hp_gt1 (by nlinarith)
      exact div_lt_div_of_pos_left hlog_pos (Real.rpow_pos_of_pos hp_pos _) hden_lt
    have heq_iff : weilPrimeWeight p k α = weilPrimeWeight p k (1 / 2) ↔ α = 1 / 2 := by
      constructor
      · intro heq
        rcases lt_trichotomy α (1 / 2) with h | h | h
        · linarith [hlt_left h]
        · exact h
        · linarith [hlt_right h]
      · rintro rfl; rfl
    exact ⟨hlt_left, hlt_right, heq_iff⟩
  · intro S K G h2mem hK hpos
    unfold squarePrimeSum
    have hsplit := Finset.add_sum_erase S
      (fun p => ∑ k ∈ Finset.Icc 1 K,
        weilPrimeWeight p k (1 / 2) *
          (G ((k : ℝ) * Real.log (p : ℝ)) + G (-((k : ℝ) * Real.log (p : ℝ))))) h2mem
    have h2pos : 0 < ∑ k ∈ Finset.Icc 1 K,
        weilPrimeWeight 2 k (1 / 2) *
          (G ((k : ℝ) * Real.log (2 : ℝ)) + G (-((k : ℝ) * Real.log (2 : ℝ)))) := by
      refine Finset.sum_pos ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
      intro k hk
      have hw_pos : 0 < weilPrimeWeight 2 k (1 / 2) :=
        div_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) _)
      exact mul_pos hw_pos (hpos k hk)
    have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [← hsplit]
    rw [hcast]
    linarith

/--
**Proved:** Rank-1 scalar (`U(1)` Frobenius) vs. rank-2 matrix (Hasse–Weil / modular Frobenius)
local Euler-factor non-vanishing:
1. For any `2 ≤ p`, unit-modulus `χ : ℂ` (`‖χ‖ = 1`), and `0 < s.re`,
   `‖χ * p ^ (-s)‖ = p ^ (-s.re) < 1` and `1 - χ * p ^ (-s) ≠ 0`;
2. Over any commutative ring `R`, `(1 - α * u) * (1 - β * u) = 1 - (α + β) * u + (α * β) * u ^ 2`;
3. For any `2 ≤ p`, `|a_p| ≤ 2 * √p`, and `1 / 2 < s.re`,
   `1 - a_p * p ^ (-s) + p ^ (1 - 2 * s) ≠ 0` (re-linking
   `AdelicKirillovSeesawAndPoissonGlue.hecke_euler_nonvanishing_ramanujan`), paired with the
   violation witness at `p = 2, a_p = 3, s = 1`.
-/
@[unconditional]
theorem rank1_scalar_vs_rank2_matrix_euler_factor :
    (∀ {p : ℕ} {χ s : ℂ}, 2 ≤ p → ‖χ‖ = 1 → 0 < s.re →
      ‖χ * (p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) ∧
      ‖χ * (p : ℂ) ^ (-s)‖ < 1 ∧
      1 - χ * (p : ℂ) ^ (-s) ≠ 0) ∧
    (∀ {R : Type*} [CommRing R] (α β u : R),
      (1 - α * u) * (1 - β * u) = 1 - (α + β) * u + (α * β) * u ^ 2) ∧
    (∀ {p : ℕ} {a_p : ℝ} {s : ℂ}, 2 ≤ p → |a_p| ≤ 2 * Real.sqrt (p : ℝ) → 1 / 2 < s.re →
      1 - (a_p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s) ≠ 0) ∧
    (2 * Real.sqrt (2 : ℝ) < 3 ∧
      1 - (3 : ℂ) * (2 : ℂ) ^ (-(1 : ℂ)) + (2 : ℂ) ^ (1 - 2 * (1 : ℂ)) = 0) := by
  refine ⟨?_, fun _ _ _ => by ring,
    fun hp hram hs => hecke_euler_nonvanishing_ramanujan hp hram hs,
    neg_control_ramanujan_violation⟩
  intro p χ s hp hχ hs
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hnorm : ‖χ * (p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [norm_mul, hχ, one_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < p), Complex.neg_re]
  have hlt1 : ‖χ * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [hnorm]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (neg_lt_zero.mpr hs)
  have hne : 1 - χ * (p : ℂ) ^ (-s) ≠ 0 := by
    intro h
    have h1 : ‖χ * (p : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
    linarith
  exact ⟨hnorm, hlt1, hne⟩

/-! ## Section 4: Master Theorem -/

/--
**Proved:** Unconditional master headline combining (1) finite-`S` Euler-product
renormalisation, exact projective marginalisation, omitted-factor failure control, and the
`{2, 3, 5}` rational witness; (2) critical-approach Sobolev tapering `s(X) = 1/2 + c/(2 log X)`
versus supercritical collapse and subcritical blow-up; and (3) automatic Sobolev-square prime
truncation on `S_λ`, strict uniqueness of the Weil half-density weight `α = 1 / 2`, omitted-`p = 2`
control, and rank-1 scalar vs. rank-2 matrix Euler-factor non-vanishing.

**Intuition:** Pins down the exact algebraic and analytic rules governing how a finite-prime
observer weights its Sobolev space to remain suspended between collapse and blow-up.
-/
@[unconditional]
theorem sobolev_prime_weighting_and_weil_square_master :
    (∀ {S : Finset ℕ}, (∀ p ∈ S, 2 ≤ p) → ∀ {q : ℕ}, q ∉ S → 2 ≤ q →
      ∀ {β : ℝ}, 0 < β → ∀ {N : ℕ}, 1 ≤ N →
      HasSum (fun j : ℕ => finiteSmoothWeight (insert q S) β (N * q ^ j))
        (finiteSmoothWeight S β N) ∧
      finiteSmoothWeight S β N < localEulerFactor q β * finiteSmoothWeight S β N) ∧
    (finiteEulerZ {2, 3} 2 = 3 / 2 ∧
      finiteEulerZ {2, 3, 5} 2 = 25 / 16 ∧
      localEulerFactor 5 2 = 25 / 24 ∧
      (∑' j : ℕ, finiteSmoothWeight {2, 3, 5} 2 (18 * 5 ^ j)) = 1 / 486) ∧
    (∀ {X c : ℝ}, 1 < X → 0 < c → ∀ {p : ℕ}, 2 ≤ p → (p : ℝ) ≤ X →
      Real.exp (-c) ≤ taperFactor p X c ∧ taperFactor p X c < 1 ∧
      (p : ℝ) ^ (-(2 * critSobolevExp X c)) = (1 / (p : ℝ)) * taperFactor p X c ∧
      Tendsto (fun Y : ℝ => taperFactor p Y c) atTop (nhds 1)) ∧
    ((∀ {s : ℝ}, 1 / 2 < s → Tendsto (fun p : ℝ => p ^ (1 - 2 * s)) atTop (nhds 0)) ∧
      (∀ {s : ℝ}, s < 1 / 2 → Tendsto (fun p : ℝ => p ^ (1 - 2 * s)) atTop atTop) ∧
      (∀ {p : ℝ}, 0 < p → p ^ (1 - 2 * (1 / 2 : ℝ)) = 1)) ∧
    (∀ {lam : ℝ}, 1 ≤ lam → ∀ {G : ℝ → ℝ}, (∀ x : ℝ, Real.log lam < |x| → G x = 0) →
      ∀ (S : Finset ℕ), (∀ p ∈ S, 2 ≤ p) → ∀ (K : ℕ) (α : ℝ),
      squarePrimeSum S K α G = squarePrimeSum (S.filter (fun p => (p : ℝ) ≤ lam)) K α G) ∧
    (∀ {p k : ℕ} {α : ℝ}, 2 ≤ p → 1 ≤ k →
      (weilPrimeWeight p k α = weilPrimeWeight p k (1 / 2) ↔ α = 1 / 2)) ∧
    (∀ {S : Finset ℕ} {K : ℕ} {G : ℝ → ℝ}, (2 : ℕ) ∈ S → 1 ≤ K →
      (∀ k ∈ Finset.Icc 1 K, 0 < G ((k : ℝ) * Real.log 2) + G (-((k : ℝ) * Real.log 2))) →
      squarePrimeSum (S.erase 2) K (1 / 2) G < squarePrimeSum S K (1 / 2) G) ∧
    (∀ {p : ℕ} {χ s : ℂ}, 2 ≤ p → ‖χ‖ = 1 → 0 < s.re →
      1 - χ * (p : ℂ) ^ (-s) ≠ 0) ∧
    (∀ {p : ℕ} {a_p : ℝ} {s : ℂ}, 2 ≤ p → |a_p| ≤ 2 * Real.sqrt (p : ℝ) → 1 / 2 < s.re →
      1 - (a_p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s) ≠ 0) :=
  ⟨fun {_} hS {_} hqm hq {_} hβ {_} hN =>
     ⟨(projective_marginalisation_exact hS hqm hq hβ hN).1,
      (projective_marginalisation_exact hS hqm hq hβ hN).2.2⟩,
   ⟨projective_marginalisation_witness_235.1,
    projective_marginalisation_witness_235.2.1,
    projective_marginalisation_witness_235.2.2.1,
    projective_marginalisation_witness_235.2.2.2.2⟩,
   fun {_ _} hX hc {_} hp hpX =>
     ⟨(critSobolev_taper_sandwich hX hc hp hpX).2.1,
      (critSobolev_taper_sandwich hX hc hp hpX).2.2.1,
      (critSobolev_taper_sandwich hX hc hp hpX).2.2.2.1,
      (critSobolev_taper_sandwich hX hc hp hpX).2.2.2.2 _⟩,
   supercritical_vs_subcritical_controls,
   fun {_} hlam {_} hsupp S hS K α => sobolev_square_auto_truncates_primes hlam hsupp S hS K α,
   fun {_ _ _} hp hk => (weil_half_density_uniqueness_and_drop_two_control.2.1 hp hk).2.2,
   weil_half_density_uniqueness_and_drop_two_control.2.2,
   fun {_ _ _} hp hχ hs => (rank1_scalar_vs_rank2_matrix_euler_factor.{0}.1 hp hχ hs).2.2,
   fun {_ _ _} hp hram hs => rank1_scalar_vs_rank2_matrix_euler_factor.{0}.2.2.1 hp hram hs⟩

end UniversalRelativityCert.Frontiers.SobolevPrimeWeightingAndWeilSquare
