import UniversalRelativityCert.Meta.Epistemic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Chowla–Selberg CM Period Cancellation, Stirling Bounds, `remainder_eq`, and Landau Obstruction

**Proved:** Establishes a standalone unconditional (`@[unconditional]`, `𝒱 = ∅`) Lean 4.36.0
formalisation of the Chowla–Selberg cancellation, Stirling factorial bounds, odd quadratic
character identities, weighted prime-sum `remainder_eq` cancellation, and Landau off-line
zero sign-change obstruction (the companion all-infinities log-covolume balance theorem and
drop controls live separately in
`UniversalRelativityCert.Arithmetic.AllInfinitiesLogCovolumeBalance` and are not duplicated
here):
1. **Chowla–Selberg CM period cancellation, Stirling bounds, and odd characters:** Proves exact
   cancellation of any CM period constant `cCS : ℝ` in `jetSize a g rdE cCS - mainAsk a wBar cCS`,
   paired with the exact mismatched-period residual `(a : ℝ) * (cCS₁ - cCS₂) ≠ 0`
   (`cCS₁ - cCS₂ ≠ 0` at `a = 1`). Proves both sharp Mathlib Stirling bounds
   (`Real.log (2 * π) / 2 ≤ Real.log (a!) - a * Real.log a + a - Real.log a / 2 ≤ 1`) and
   elementary bounds (`a * Real.log a - a + 1 ≤ Real.log (a!) ≤ (a + 1) * Real.log a - a + 1`)
   for all `a ≥ 1`, combines them into a `cCS`-independent two-sided sandwich, and verifies
   exact zero-sum, oddness, multiplicativity, and first-moment identities for
   `χ_{-3}, χ_{-4}, χ_{-7}, χ_{-8}`.
2. **Weighted prime-sum `remainder_eq` identity and Landau sign-change obstruction:** Proves
   exact cancellation of `Real.log a`, `Real.log x`, `Real.log x₁`, and `-1 - cCS` in the
   weighted non-split prime-sum identity (with wrong-totient negative control `phiN0 - 1`),
   and proves Landau's one-sided off-line zero obstruction on
   `oscTerm β γ A x := -2 * A * x ^ β * Real.cos (γ * Real.log x)`: for any `β > 1 / 2`,
   `γ ≠ 0`, `A > 0`, `C > 0`, arbitrarily large `x` violate both
   `oscTerm β γ A x ≤ C * x ^ (1 / 2)` and `-C * x ^ (1 / 2) ≤ oscTerm β γ A x` (plus the real
   off-line case `γ = 0` and the sharp critical-line control `β = 1 / 2`).
3. **Headline summary:** Packages the Chowla–Selberg cancellation and mismatch control, sharp
   Stirling bounds, odd character sums, `remainder_eq` cancellation and wrong-totient control,
   and Landau off-line obstruction vs `O(x ^ (1 / 2))` critical-line control in
   `all_infinities_chowla_selberg_and_landau_headline`.

**Intuition:** Isolates the unconditional period-cancellation, factorial-growth, and
oscillatory sign-change mechanisms behind prime-sum remainder bounds without importing
unproved analytic hypotheses or continuum manifolds.

* **Scope:** CM period cancellation on `jetSize - mainAsk`, Stirling bounds for `a ≥ 1`,
  `d ∈ {3, 4, 7, 8}` odd quadratic characters, algebraic `remainder_eq` cancellation, and the
  model oscillatory zero term `oscTerm β γ A x`.
* **Verification status:** Every exported theorem in this module is tagged `@[unconditional]` with
  empty variation surface (`𝒱 = ∅`).
-/

namespace UniversalRelativityCert.Frontiers.GRH.AllInfinitiesChowlaSelbergAndLandauObstruction

open BigOperators Finset

/-! ## Section 1: Chowla–Selberg Cancellation, Stirling Bounds, and Odd Characters
-/

/--
Jet size `log(a!) - a · log(e^{cCS} · (2π / rdE) / g)` carrying CM period constant `cCS`.
-/
noncomputable def jetSize (a : ℕ) (g rdE cCS : ℝ) : ℝ :=
  Real.log (a.factorial : ℝ) - (a : ℝ) * Real.log (Real.exp cCS * (2 * Real.pi / rdE) / g)

/--
Main ask `a · (log a - 1 - cCS - wBar)` carrying the matching CM period constant `cCS`.
-/
noncomputable def mainAsk (a : ℕ) (wBar cCS : ℝ) : ℝ :=
  (a : ℝ) * (Real.log (a : ℝ) - 1 - cCS - wBar)

/--
**Proved:** (Chowla–Selberg CM Period Cancellation) For all `a : ℕ`, `g > 0`, `rdE > 0`,
`wBar : ℝ`, and arbitrary CM period constant `cCS : ℝ`, `cCS` cancels identically in
`jetSize a g rdE cCS - mainAsk a wBar cCS`, leaving a `cCS`-independent expression.

**Intuition:** Matching the Archimedean covolume period constant between `jetSize` and
`mainAsk` removes all dependence on the CM period `cCS` from the per-row height comparison.
-/
@[unconditional]
theorem chowla_selberg_jet_sub_mainAsk_cancel (a : ℕ) {g rdE : ℝ} (hg : 0 < g) (hrdE : 0 < rdE)
    (wBar cCS : ℝ) :
    jetSize a g rdE cCS - mainAsk a wBar cCS =
      (Real.log (a.factorial : ℝ) - (a : ℝ) * Real.log (a : ℝ) + (a : ℝ)) +
        (a : ℝ) * (wBar + Real.log (g * rdE / (2 * Real.pi))) := by
  unfold jetSize mainAsk
  have hpi : 0 < 2 * Real.pi := by positivity
  have hratio_pos : 0 < 2 * Real.pi / rdE / g := by positivity
  have h1 : Real.exp cCS * (2 * Real.pi / rdE) / g =
      Real.exp cCS * (2 * Real.pi / rdE / g) := by ring
  rw [h1, Real.log_mul (Real.exp_pos cCS).ne' hratio_pos.ne', Real.log_exp]
  have h2 : 2 * Real.pi / rdE / g = (g * rdE / (2 * Real.pi))⁻¹ := by
    field_simp [hg.ne', hrdE.ne', hpi.ne']
  rw [h2, Real.log_inv]
  ring

/--
**Proved:** (Chowla–Selberg Mismatched-Period Negative Control) Swapping `cCS₁ ≠ cCS₂` between
`mainAsk` and `jetSize` leaves exact residual `(a : ℝ) * (cCS₁ - cCS₂)` (strictly nonzero for
all `a ≥ 1`); at `a = 1`, the residual is identically `cCS₁ - cCS₂ ≠ 0`.

**Intuition:** Quantifies the exact defect caused by any CM period mismatch across
`d ∈ {3, 4, 7, 8}` (independent of the value of the period constant itself).
-/
@[unconditional]
theorem chowla_selberg_mismatched_period_residual (a : ℕ) (ha : 1 ≤ a) {g rdE : ℝ}
    (wBar cCS₁ cCS₂ : ℝ) (hne : cCS₁ ≠ cCS₂) :
    (jetSize a g rdE cCS₂ - mainAsk a wBar cCS₁ =
      (jetSize a g rdE cCS₂ - mainAsk a wBar cCS₂) + (a : ℝ) * (cCS₁ - cCS₂)) ∧
    ((a : ℝ) * (cCS₁ - cCS₂) ≠ 0) ∧
    (jetSize 1 g rdE cCS₂ - mainAsk 1 wBar cCS₁ -
      (jetSize 1 g rdE cCS₂ - mainAsk 1 wBar cCS₂) = cCS₁ - cCS₂) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ha)
  have hdiff : jetSize a g rdE cCS₂ - mainAsk a wBar cCS₁ =
      (jetSize a g rdE cCS₂ - mainAsk a wBar cCS₂) + (a : ℝ) * (cCS₁ - cCS₂) := by
    unfold mainAsk; ring
  have hres_ne : (a : ℝ) * (cCS₁ - cCS₂) ≠ 0 :=
    mul_ne_zero ha_pos.ne' (sub_ne_zero.mpr hne)
  have ha1 : jetSize 1 g rdE cCS₂ - mainAsk 1 wBar cCS₁ -
      (jetSize 1 g rdE cCS₂ - mainAsk 1 wBar cCS₂) = cCS₁ - cCS₂ := by
    unfold mainAsk; norm_num
  exact ⟨hdiff, hres_ne, ha1⟩

/--
**Proved:** (Sharp Stirling Upper Bound) For every integer `a ≥ 1`,
`Real.log (a !) ≤ a * Real.log a - a + Real.log a / 2 + 1`.

**Intuition:** Follows from monotonicity of Mathlib's `Stirling.log_stirlingSeq'_antitone`
evaluated between `1` and `a`, matching the `1 + (log a) / 2` budget term.
-/
@[unconditional]
theorem stirling_log_factorial_sharp_upper {a : ℕ} (ha : 1 ≤ a) :
    Real.log (a.factorial : ℝ) ≤ (a : ℝ) * Real.log (a : ℝ) - (a : ℝ) + Real.log (a : ℝ) / 2 + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hanti : Real.log (Stirling.stirlingSeq (n + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le n)
  rw [Stirling.log_stirlingSeq_formula (n + 1), Stirling.stirlingSeq_one] at hanti
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlhs_log : Real.log (2 * ((n + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_mul (by norm_num) hpos.ne'
  have hlhs_div : Real.log (((n + 1 : ℕ) : ℝ) / Real.exp 1) = Real.log ((n + 1 : ℕ) : ℝ) - 1 := by
    rw [Real.log_div hpos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hrhs : Real.log (Real.exp 1 / Real.sqrt 2) = 1 - Real.log 2 / 2 := by
    rw [Real.log_div (Real.exp_pos 1).ne' (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
      Real.log_exp, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hlhs_log, hlhs_div, hrhs] at hanti
  linarith

/--
**Proved:** (Sharp Stirling Lower Bound) For every integer `a ≥ 1`,
`a * Real.log a - a + Real.log a / 2 + Real.log (2 * π) / 2 ≤ Real.log (a !)`.

**Intuition:** Direct logarithmic corollary of Mathlib's `Stirling.le_log_factorial_stirling`,
pinning down the constant term to `log(2π) / 2`.
-/
@[unconditional]
theorem stirling_log_factorial_sharp_lower {a : ℕ} (ha : 1 ≤ a) :
    (a : ℝ) * Real.log (a : ℝ) - (a : ℝ) + Real.log (a : ℝ) / 2 + Real.log (2 * Real.pi) / 2 ≤
      Real.log (a.factorial : ℝ) :=
  Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one ha))

/--
**Proved:** (Elementary Two-Sided Stirling Bounds) For every integer `a ≥ 1`,
`a * Real.log a - a + 1 ≤ Real.log (a !) ≤ (a + 1) * Real.log a - a + 1`.

**Intuition:** Self-contained induction lower bound paired with the upper bound derived from
`stirling_log_factorial_sharp_upper`.
-/
@[unconditional]
theorem stirling_log_factorial_elementary_bounds {a : ℕ} (ha : 1 ≤ a) :
    (a : ℝ) * Real.log (a : ℝ) - (a : ℝ) + 1 ≤ Real.log (a.factorial : ℝ) ∧
    Real.log (a.factorial : ℝ) ≤ ((a : ℝ) + 1) * Real.log (a : ℝ) - (a : ℝ) + 1 := by
  have hlo : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ Real.log (n.factorial : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hfac : Real.log ((k + 1).factorial : ℝ) =
          Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul,
          Real.log_mul hk1_pos.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
      have hineq : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hineq
      have hstep : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left hineq hk_pos.le
        have hrhs : (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1) = 1 := by
          push_cast; field_simp [hk_pos.ne']; ring
        linarith
      rw [hfac]
      push_cast at hstep ⊢
      linarith
  have hup_sharp := stirling_log_factorial_sharp_upper ha
  have hlog_nonneg : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  exact ⟨hlo a ha, by linarith⟩

/--
**Proved:** Combines `chowla_selberg_jet_sub_mainAsk_cancel` with the sharp Stirling bounds to
give a `cCS`-independent two-sided sandwich on `jetSize a g rdE cCS - mainAsk a wBar cCS` for
all `a ≥ 1`, `g > 0`, `rdE > 0`.

**Intuition:** Traps the period-cancelled jet–ask difference inside an interval of constant
width `1 - log(2π) / 2` independent of `cCS`.
-/
@[unconditional]
theorem chowla_selberg_stirling_sandwich {a : ℕ} (ha : 1 ≤ a) {g rdE : ℝ}
    (hg : 0 < g) (hrdE : 0 < rdE) (wBar cCS : ℝ) :
    let G : ℝ := Real.log (g * rdE / (2 * Real.pi))
    (a : ℝ) * (wBar + G) + Real.log (a : ℝ) / 2 + Real.log (2 * Real.pi) / 2 ≤
      jetSize a g rdE cCS - mainAsk a wBar cCS ∧
    jetSize a g rdE cCS - mainAsk a wBar cCS ≤
      (a : ℝ) * (wBar + G) + Real.log (a : ℝ) / 2 + 1 := by
  intro G
  rw [chowla_selberg_jet_sub_mainAsk_cancel a hg hrdE wBar cCS]
  have hlo := stirling_log_factorial_sharp_lower ha
  have hhi := stirling_log_factorial_sharp_upper ha
  exact ⟨by dsimp [G]; linarith, by dsimp [G]; linarith⟩

/--
Odd primitive quadratic Dirichlet character `χ_{-3} = (-3 | ·)` modulo `3`.
-/
def chiNeg3 (a : ℕ) : ℤ :=
  match a % 3 with
  | 1 => 1
  | 2 => -1
  | _ => 0

/--
Odd primitive quadratic Dirichlet character `χ_{-4} = (-4 | ·)` modulo `4`.
-/
def chiNeg4 (a : ℕ) : ℤ :=
  match a % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

/--
Odd primitive quadratic Dirichlet character `χ_{-7} = (-7 | ·)` modulo `7`.
-/
def chiNeg7 (a : ℕ) : ℤ :=
  match a % 7 with | 1 | 2 | 4 => 1 | 3 | 5 | 6 => -1 | _ => 0

/--
Odd primitive quadratic Dirichlet character `χ_{-8} = (-8 | ·)` modulo `8`.
-/
def chiNeg8 (a : ℕ) : ℤ :=
  match a % 8 with | 1 | 3 => 1 | 5 | 7 => -1 | _ => 0

/--
**Proved:** Exact character-sum vanishing (`∑_{a=1}^{d-1} χ_{-d}(a) = 0`), oddness
(`χ_{-d}(d - a) = -χ_{-d}(a)`), finite-ring multiplicativity, and first-moment sums
(`-1, -2, -7, -8`) for `d ∈ {3, 4, 7, 8}`.

**Intuition:** Encodes the exact primitive odd quadratic character identities matching the
imaginary quadratic discriminants `-3, -4, -7, -8` used in the Chowla–Selberg CM period tests.
-/
@[unconditional]
theorem odd_quadratic_characters_3_4_7_8 :
    ((∑ a ∈ Finset.Ico (1 : ℕ) 3, chiNeg3 a = 0) ∧
      (∀ a ∈ Finset.Ico (1 : ℕ) 3, chiNeg3 (3 - a) = -chiNeg3 a) ∧
      (∑ a ∈ Finset.Ico (1 : ℕ) 3, (a : ℤ) * chiNeg3 a = -1) ∧
      (∀ a < 3, ∀ b < 3, chiNeg3 (a * b) = chiNeg3 a * chiNeg3 b)) ∧
    ((∑ a ∈ Finset.Ico (1 : ℕ) 4, chiNeg4 a = 0) ∧
      (∀ a ∈ Finset.Ico (1 : ℕ) 4, chiNeg4 (4 - a) = -chiNeg4 a) ∧
      (∑ a ∈ Finset.Ico (1 : ℕ) 4, (a : ℤ) * chiNeg4 a = -2) ∧
      (∀ a < 4, ∀ b < 4, chiNeg4 (a * b) = chiNeg4 a * chiNeg4 b)) ∧
    ((∑ a ∈ Finset.Ico (1 : ℕ) 7, chiNeg7 a = 0) ∧
      (∀ a ∈ Finset.Ico (1 : ℕ) 7, chiNeg7 (7 - a) = -chiNeg7 a) ∧
      (∑ a ∈ Finset.Ico (1 : ℕ) 7, (a : ℤ) * chiNeg7 a = -7) ∧
      (∀ a < 7, ∀ b < 7, chiNeg7 (a * b) = chiNeg7 a * chiNeg7 b)) ∧
    ((∑ a ∈ Finset.Ico (1 : ℕ) 8, chiNeg8 a = 0) ∧
      (∀ a ∈ Finset.Ico (1 : ℕ) 8, chiNeg8 (8 - a) = -chiNeg8 a) ∧
      (∑ a ∈ Finset.Ico (1 : ℕ) 8, (a : ℤ) * chiNeg8 a = -8) ∧
      (∀ a < 8, ∀ b < 8, chiNeg8 (a * b) = chiNeg8 a * chiNeg8 b)) := by
  decide

/-! ## Section 2: Exact `remainder_eq` Identity and Landau Off-Line Zero Obstruction
-/

/--
**Proved:** (Exact `remainder_eq` Weighted Non-Split Prime-Sum Cancellation) For all positive
reals `x, x₁, a, phiN0, nTops` and arbitrary `nThick, cCS, remX, remX1, remTops`, the terms
`Real.log a`, `Real.log x`, `Real.log x₁`, and `-1 - cCS` cancel identically between the
weighted non-split prime sum and `nTops * mainAsk / a`, leaving strictly
`nThick * (remX - remX1) / phiN0 + remTops`, with `Real.log x - Real.log x₁ = Real.log (x / x₁)`.

**Intuition:** Shows that the entire main term and CM constant drop out of `remainder_eq`,
isolating the pure prime-sum discrepancy.
-/
@[unconditional]
theorem remainder_eq_cancellation {x x₁ a phiN0 nTops : ℝ}
    (hx : 0 < x) (hx₁ : 0 < x₁) (ha : 0 < a) (hphi : 0 < phiN0) (htops : 0 < nTops)
    (nThick cCS remX remX1 remTops : ℝ) :
    let f : ℝ := nTops * phiN0
    let logA : ℝ := Real.log a
    let logX : ℝ := Real.log x
    let logX1 : ℝ := Real.log x₁
    let wBar : ℝ := (nThick * (logA - logX) + (f - nThick) * (logA - logX1)) / f
    let ask : ℝ := a * (logA - 1 - cCS - wBar)
    let pSumX : ℝ := logX + remX
    let pSumX1 : ℝ := logX1 + remX1
    let pSumTops : ℝ := nTops * (logX1 - 1 - cCS) + remTops
    (nTops * ask = a * (nThick * (logX - logX1) / phiN0 + nTops * (logX1 - 1 - cCS))) ∧
    ((nThick * (pSumX - pSumX1) / phiN0 + pSumTops) - nTops * ask / a =
      nThick * (remX - remX1) / phiN0 + remTops) ∧
    (logX - logX1 = Real.log (x / x₁)) := by
  intro f logA logX logX1 wBar ask pSumX pSumX1 pSumTops
  have hmain :
      nTops * ask = a * (nThick * (logX - logX1) / phiN0 + nTops * (logX1 - 1 - cCS)) := by
    dsimp [ask, wBar, f]
    field_simp [hphi.ne', htops.ne']
    ring
  have hrem :
      (nThick * (pSumX - pSumX1) / phiN0 + pSumTops) - nTops * ask / a =
        nThick * (remX - remX1) / phiN0 + remTops := by
    rw [hmain]
    dsimp [pSumX, pSumX1, pSumTops]
    field_simp [ha.ne', hphi.ne']
    ring
  exact ⟨hmain, hrem, (Real.log_div hx.ne' hx₁.ne').symm⟩

/--
**Proved:** Negative control for `remainder_eq_cancellation`: replacing `phiN0` by `phiN0 - 1`
(for `phiN0 ≥ 2`, `nThick ≠ 0`, `x ≠ x₁`, `x, x₁ > 0`) leaves a strictly nonzero residual.

**Intuition:** Confirms that the exact totient weight `phiN0` is necessary for the main
logarithmic difference to cancel out of `remainder_eq`.
-/
@[unconditional]
theorem remainder_eq_wrong_totient_breaks {x x₁ phiN0 nThick : ℝ}
    (hx : 0 < x) (hx₁ : 0 < x₁) (hne_x : x ≠ x₁) (hphi : 2 ≤ phiN0) (hthick : nThick ≠ 0) :
    nThick * (Real.log x - Real.log x₁) / (phiN0 - 1) -
      nThick * (Real.log x - Real.log x₁) / phiN0 ≠ 0 := by
  have hphi0 : phiN0 ≠ 0 := by linarith
  have hphi1 : phiN0 - 1 ≠ 0 := by linarith
  have hlog_ne : Real.log x - Real.log x₁ ≠ 0 := by
    intro h0
    exact hne_x (Real.log_injOn_pos hx hx₁ (sub_eq_zero.mp h0))
  have hdiff : nThick * (Real.log x - Real.log x₁) / (phiN0 - 1) -
      nThick * (Real.log x - Real.log x₁) / phiN0 =
      nThick * (Real.log x - Real.log x₁) / ((phiN0 - 1) * phiN0) := by
    field_simp [hphi0, hphi1]; ring
  rw [hdiff]
  exact div_ne_zero (mul_ne_zero hthick hlog_ne) (mul_ne_zero hphi1 hphi0)

/--
Model oscillatory zero contribution `-2 · A · x^β · cos(γ · log x)` from a zero `ρ = β + iγ`.
-/
noncomputable def oscTerm (β γ A x : ℝ) : ℝ :=
  -2 * A * x ^ β * Real.cos (γ * Real.log x)

/--
Helper: `Real.cos ((2 * k + 1) * π) = -1` for every `k : ℕ`.
-/
private theorem cos_odd_nat_mul_pi (k : ℕ) :
    Real.cos ((2 * (k : ℝ) + 1) * Real.pi) = -1 := by
  have h : (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_nat_mul_two_pi, Real.cos_pi]

/--
Helper: `Real.cos (2 * k * π) = 1` for every `k : ℕ`.
-/
private theorem cos_even_nat_mul_pi (k : ℕ) :
    Real.cos (2 * (k : ℝ) * Real.pi) = 1 := by
  have h : 2 * (k : ℝ) * Real.pi = 0 + (k : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_nat_mul_two_pi, Real.cos_zero]

/--
Shared helper: once `t` exceeds the threshold, `exp t > X` and `2 A (exp t)^β > C (exp t)^(1/2)`.
-/
private theorem exp_dominates_of_gt {β A C X t : ℝ} (hβ : 1 / 2 < β) (hA : 0 < A)
    (ht : max (Real.log (max X 1)) (Real.log (max (C / (2 * A)) 1) / (β - 1 / 2)) < t) :
    X < Real.exp t ∧ 0 < Real.exp t ∧ C * (Real.exp t) ^ (1 / 2 : ℝ) < 2 * A * (Real.exp t) ^ β := by
  have hδ : 0 < β - 1 / 2 := by linarith
  have hlogX : Real.log (max X 1) < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hmaxX : 0 < max X 1 := lt_of_lt_of_le (by norm_num) (le_max_right X 1)
  have hx_gt : X < Real.exp t := by
    have he := Real.exp_lt_exp.mpr hlogX
    rw [Real.exp_log hmaxX] at he
    exact lt_of_le_of_lt (le_max_left X 1) he
  have hlogC : Real.log (max (C / (2 * A)) 1) / (β - 1 / 2) < t :=
    lt_of_le_of_lt (le_max_right _ _) ht
  have hmul : Real.log (max (C / (2 * A)) 1) < (β - 1 / 2) * t := by
    have h := (div_lt_iff₀ hδ).mp hlogC
    rwa [mul_comm t] at h
  have hmaxC : 0 < max (C / (2 * A)) 1 :=
    lt_of_lt_of_le (by norm_num) (le_max_right (C / (2 * A)) 1)
  have hpow : C / (2 * A) < (Real.exp t) ^ (β - 1 / 2) := by
    have he := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log hmaxC] at he
    have hrp : (Real.exp t) ^ (β - 1 / 2) = Real.exp ((β - 1 / 2) * t) := by
      rw [← Real.exp_mul, mul_comm]
    rw [hrp]
    exact lt_of_le_of_lt (le_max_left (C / (2 * A)) 1) he
  have hx_pos : 0 < Real.exp t := Real.exp_pos t
  have hx12 : 0 < (Real.exp t) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have h2A : C < 2 * A * (Real.exp t) ^ (β - 1 / 2) := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * A)).mp hpow
    rwa [mul_comm] at h
  have hsplit : (Real.exp t) ^ β = (Real.exp t) ^ (β - 1 / 2) * (Real.exp t) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  exact ⟨hx_gt, hx_pos, by rw [hsplit]; nlinarith⟩

/--
Helper evaluating `cos (γ * (θ / |γ|)) = cos θ` for `γ ≠ 0`.
-/
private theorem cos_mul_div_abs {γ : ℝ} (hγ : γ ≠ 0) (θ : ℝ) :
    Real.cos (γ * (θ / |γ|)) = Real.cos θ := by
  rcases lt_or_gt_of_ne hγ with hn | hp
  · have harg : γ * (θ / |γ|) = -θ := by rw [abs_of_neg hn]; field_simp [hn.ne]
    rw [harg, Real.cos_neg]
  · have harg : γ * (θ / |γ|) = θ := by rw [abs_of_pos hp]; field_simp [hp.ne']
    rw [harg]

/--
**Proved:** (Landau Positive Sign-Change Obstruction) For any off-line zero exponent `β > 1 / 2`,
nonzero imaginary part `γ ≠ 0`, positive multiplicity/amplitude `A > 0`, constant `C > 0`, and
threshold `X : ℝ`, there exists `x > max X 0` with `C * x ^ (1 / 2) < oscTerm β γ A x`.

**Intuition:** Rules out any one-sided upper bound `R(x) ≤ C * x ^ (1 / 2)` whenever an off-line
complex zero `β + iγ` (`β > 1 / 2`, `γ ≠ 0`) is present.
-/
@[unconditional]
theorem landau_osc_pos_arbitrarily_large {β γ A C : ℝ}
    (hβ : 1 / 2 < β) (hγ : γ ≠ 0) (hA : 0 < A) (_hC : 0 < C) (X : ℝ) :
    ∃ x : ℝ, X < x ∧ 0 < x ∧ C * x ^ (1 / 2 : ℝ) < oscTerm β γ A x := by
  let T : ℝ := max (Real.log (max X 1)) (Real.log (max (C / (2 * A)) 1) / (β - 1 / 2))
  obtain ⟨k, hk⟩ := exists_nat_gt (|γ| * T / (2 * Real.pi))
  let t : ℝ := (2 * (k : ℝ) + 1) * Real.pi / |γ|
  have ht : T < t := by
    have h1 : |γ| * T < 2 * (k : ℝ) * Real.pi := by
      have h := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk
      rwa [show (k : ℝ) * (2 * Real.pi) = 2 * (k : ℝ) * Real.pi by ring] at h
    exact (lt_div_iff₀ (abs_pos.mpr hγ)).mpr (by linarith [Real.pi_pos])
  obtain ⟨hxX, hxpos, hdom⟩ := exp_dominates_of_gt hβ hA ht
  refine ⟨Real.exp t, hxX, hxpos, ?_⟩
  unfold oscTerm
  rw [Real.log_exp, show γ * t = γ * ((2 * (k : ℝ) + 1) * Real.pi / |γ|) from rfl,
    cos_mul_div_abs hγ, cos_odd_nat_mul_pi]
  have heq : -2 * A * Real.exp t ^ β * -1 = 2 * A * Real.exp t ^ β := by ring
  rw [heq]; exact hdom

/--
**Proved:** (Landau Negative Sign-Change Obstruction) For any `β > 1 / 2`, `γ ≠ 0`, `A > 0`,
`C > 0`, and threshold `X : ℝ`, there exists `x > max X 0` with
`oscTerm β γ A x < -C * x ^ (1 / 2)`.

**Intuition:** Pairs with `landau_osc_pos_arbitrarily_large` to rule out both one-sided
`O(x^(1/2))` bounds when an off-line complex zero exists.
-/
@[unconditional]
theorem landau_osc_neg_arbitrarily_large {β γ A C : ℝ}
    (hβ : 1 / 2 < β) (hγ : γ ≠ 0) (hA : 0 < A) (_hC : 0 < C) (X : ℝ) :
    ∃ x : ℝ, X < x ∧ 0 < x ∧ oscTerm β γ A x < -C * x ^ (1 / 2 : ℝ) := by
  let T : ℝ := max (Real.log (max X 1)) (Real.log (max (C / (2 * A)) 1) / (β - 1 / 2))
  obtain ⟨k, hk⟩ := exists_nat_gt (|γ| * T / (2 * Real.pi))
  let t : ℝ := 2 * (k : ℝ) * Real.pi / |γ|
  have ht : T < t := by
    have h1 : |γ| * T < 2 * (k : ℝ) * Real.pi := by
      have h := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk
      rwa [show (k : ℝ) * (2 * Real.pi) = 2 * (k : ℝ) * Real.pi by ring] at h
    exact (lt_div_iff₀ (abs_pos.mpr hγ)).mpr (by rw [mul_comm]; exact h1)
  obtain ⟨hxX, hxpos, hdom⟩ := exp_dominates_of_gt hβ hA ht
  refine ⟨Real.exp t, hxX, hxpos, ?_⟩
  unfold oscTerm
  rw [Real.log_exp, show γ * t = γ * (2 * (k : ℝ) * Real.pi / |γ|) from rfl,
    cos_mul_div_abs hγ, cos_even_nat_mul_pi]
  calc
    -2 * A * Real.exp t ^ β * 1 = -(2 * A * Real.exp t ^ β) := by ring
    _ < -(C * Real.exp t ^ (1 / 2 : ℝ)) := neg_lt_neg hdom
    _ = -C * Real.exp t ^ (1 / 2 : ℝ) := by ring

/--
**Proved:** (Landau Real Off-Line Zero & Critical-Line Sharpness Controls)
1. For a complex off-line zero (`β > 1 / 2`, `γ ≠ 0`, `A > 0`), neither
   `oscTerm β γ A x ≤ C * x ^ (1 / 2)` nor `-C * x ^ (1 / 2) ≤ oscTerm β γ A x` can hold
   eventually for any `C > 0`.
2. For a real off-line zero (`γ = 0`, `β > 1 / 2`, `A > 0`),
   `oscTerm β 0 A x = -2 * A * x ^ β` cannot satisfy `-C * x ^ (1 / 2) ≤ oscTerm β 0 A x`
   eventually for any `C > 0`.
3. On the critical line `β = 1 / 2`, `|oscTerm (1 / 2) γ A x| ≤ 2 * A * x ^ (1 / 2)` holds for
   every `γ : ℝ`, `A > 0`, and `x > 0`.

**Intuition:** Shows the `β > 1 / 2` sign-change obstruction is sharp right at the critical line.
-/
@[unconditional]
theorem landau_offline_obstruction_and_critical_line_control :
    (∀ {β γ A : ℝ}, 1 / 2 < β → γ ≠ 0 → 0 < A →
      (¬ ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X < x → oscTerm β γ A x ≤ C * x ^ (1 / 2 : ℝ)) ∧
      (¬ ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X < x → -C * x ^ (1 / 2 : ℝ) ≤ oscTerm β γ A x)) ∧
    (∀ {β A : ℝ}, 1 / 2 < β → 0 < A →
      ¬ ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X < x → -C * x ^ (1 / 2 : ℝ) ≤ oscTerm β 0 A x) ∧
    (∀ (γ A x : ℝ), 0 < A → 0 < x → |oscTerm (1 / 2) γ A x| ≤ 2 * A * x ^ (1 / 2 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro β γ A hβ hγ hA
    constructor
    · rintro ⟨C, hC, X, hbound⟩
      obtain ⟨x, hx, _, hgt⟩ := landau_osc_pos_arbitrarily_large hβ hγ hA hC X
      linarith [hbound x hx]
    · rintro ⟨C, hC, X, hbound⟩
      obtain ⟨x, hx, _, hlt⟩ := landau_osc_neg_arbitrarily_large hβ hγ hA hC X
      linarith [hbound x hx]
  · intro β A hβ hA
    rintro ⟨C, hC, X, hbound⟩
    let t : ℝ := max (Real.log (max X 1)) (Real.log (max (C / (2 * A)) 1) / (β - 1 / 2)) + 1
    obtain ⟨hxX, _, hdom⟩ := exp_dominates_of_gt hβ hA (lt_add_of_pos_right _ one_pos : _ < t)
    have hosc : oscTerm β 0 A (Real.exp t) = -2 * A * (Real.exp t) ^ β := by
      unfold oscTerm; simp
    have hle := hbound (Real.exp t) hxX
    rw [hosc] at hle
    have hlt : -2 * A * (Real.exp t) ^ β < -C * (Real.exp t) ^ (1 / 2 : ℝ) := by
      calc
        -2 * A * (Real.exp t) ^ β = -(2 * A * (Real.exp t) ^ β) := by ring
        _ < -(C * (Real.exp t) ^ (1 / 2 : ℝ)) := neg_lt_neg hdom
        _ = -C * (Real.exp t) ^ (1 / 2 : ℝ) := by ring
    exact not_lt_of_ge hle hlt
  · intro γ A x hA hx
    unfold oscTerm
    have hx12 : 0 ≤ x ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos hx _).le
    calc
      |-2 * A * x ^ (1 / 2 : ℝ) * Real.cos (γ * Real.log x)|
          = |-2 * A * x ^ (1 / 2 : ℝ)| * |Real.cos (γ * Real.log x)| := abs_mul _ _
      _ = (2 * A * x ^ (1 / 2 : ℝ)) * |Real.cos (γ * Real.log x)| := by
            congr 1; rw [abs_of_nonpos (by nlinarith)]; ring
      _ ≤ (2 * A * x ^ (1 / 2 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by nlinarith)
      _ = 2 * A * x ^ (1 / 2 : ℝ) := mul_one _

/-! ## Section 3: Headline Theorem
-/

/--
**Proved:** Unconditional (`@[unconditional]`, `𝒱 = ∅`) headline theorem packaging the
non-duplicated Chowla–Selberg, Stirling, odd-character, `remainder_eq`, and Landau
obstruction results:
1. Chowla–Selberg CM period cancellation in `jetSize - mainAsk` and exact nonzero
   mismatched-period residual for `cCS₁ ≠ cCS₂`, `a ≥ 1`;
2. Sharp lower (`log (2 * π) / 2`), elementary lower (`1`), and sharp upper
   (`Real.log a / 2 + 1`) Stirling bounds for `Real.log (a !)` at all `a ≥ 1`;
3. Exact zero-sum identities for the odd primitive quadratic characters
   `χ_{-3}, χ_{-4}, χ_{-7}, χ_{-8}`;
4. Exact `remainder_eq` weighted prime-sum cancellation and wrong-totient (`phiN0 - 1`)
   negative control;
5. Landau one-sided off-line zero sign-change obstructions (`β > 1 / 2`, complex and real)
   versus the sharp `O(x ^ (1 / 2))` bound on the critical line (`β = 1 / 2`).

**Intuition:** Period cancellation and factorial growth set the scale for the oscillatory
obstruction.
-/
@[unconditional]
theorem all_infinities_chowla_selberg_and_landau_headline :
    (∀ (a : ℕ) {g rdE : ℝ}, 0 < g → 0 < rdE → ∀ (wBar cCS : ℝ),
      jetSize a g rdE cCS - mainAsk a wBar cCS =
        (Real.log (a.factorial : ℝ) - (a : ℝ) * Real.log (a : ℝ) + (a : ℝ)) +
          (a : ℝ) * (wBar + Real.log (g * rdE / (2 * Real.pi)))) ∧
    (∀ (a : ℕ), 1 ≤ a → ∀ {g rdE : ℝ},
      ∀ (wBar cCS₁ cCS₂ : ℝ), cCS₁ ≠ cCS₂ →
      (jetSize a g rdE cCS₂ - mainAsk a wBar cCS₁ =
        (jetSize a g rdE cCS₂ - mainAsk a wBar cCS₂) + (a : ℝ) * (cCS₁ - cCS₂)) ∧
      ((a : ℝ) * (cCS₁ - cCS₂) ≠ 0)) ∧
    (∀ (a : ℕ), 1 ≤ a →
      (a : ℝ) * Real.log (a : ℝ) - (a : ℝ) + Real.log (a : ℝ) / 2 + Real.log (2 * Real.pi) / 2 ≤
        Real.log (a.factorial : ℝ) ∧
      (a : ℝ) * Real.log (a : ℝ) - (a : ℝ) + 1 ≤ Real.log (a.factorial : ℝ) ∧
      Real.log (a.factorial : ℝ) ≤
        (a : ℝ) * Real.log (a : ℝ) - (a : ℝ) + Real.log (a : ℝ) / 2 + 1) ∧
    ((∑ a ∈ Finset.Ico 1 3, chiNeg3 a = 0) ∧ (∑ a ∈ Finset.Ico 1 4, chiNeg4 a = 0) ∧
      (∑ a ∈ Finset.Ico 1 7, chiNeg7 a = 0) ∧ (∑ a ∈ Finset.Ico 1 8, chiNeg8 a = 0)) ∧
    (∀ {x x₁ a phiN0 nTops : ℝ},
      0 < x → 0 < x₁ → 0 < a → 0 < phiN0 → 0 < nTops →
      ∀ (nThick cCS remX remX1 remTops : ℝ),
      let f : ℝ := nTops * phiN0
      let wBar : ℝ := (nThick * (Real.log a - Real.log x) +
        (f - nThick) * (Real.log a - Real.log x₁)) / f
      let ask : ℝ := a * (Real.log a - 1 - cCS - wBar)
      (nThick * ((Real.log x + remX) - (Real.log x₁ + remX1)) / phiN0 +
        (nTops * (Real.log x₁ - 1 - cCS) + remTops)) - nTops * ask / a =
        nThick * (remX - remX1) / phiN0 + remTops) ∧
    (∀ {x x₁ phiN0 nThick : ℝ},
      0 < x → 0 < x₁ → x ≠ x₁ → 2 ≤ phiN0 → nThick ≠ 0 →
      nThick * (Real.log x - Real.log x₁) / (phiN0 - 1) -
        nThick * (Real.log x - Real.log x₁) / phiN0 ≠ 0) ∧
    (∀ {β γ A : ℝ}, 1 / 2 < β → γ ≠ 0 → 0 < A →
      (¬ ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X < x → oscTerm β γ A x ≤ C * x ^ (1 / 2 : ℝ)) ∧
      (¬ ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X < x → -C * x ^ (1 / 2 : ℝ) ≤ oscTerm β γ A x)) ∧
    (∀ {β A : ℝ}, 1 / 2 < β → 0 < A →
      ¬ ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X < x → -C * x ^ (1 / 2 : ℝ) ≤ oscTerm β 0 A x) ∧
    (∀ (γ A x : ℝ), 0 < A → 0 < x → |oscTerm (1 / 2) γ A x| ≤ 2 * A * x ^ (1 / 2 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a g rdE hg hrdE wBar cCS
    exact chowla_selberg_jet_sub_mainAsk_cancel a hg hrdE wBar cCS
  · intro a ha g rdE wBar cCS₁ cCS₂ hne
    have h := chowla_selberg_mismatched_period_residual a ha (g := g) (rdE := rdE) wBar cCS₁ cCS₂ hne
    exact ⟨h.1, h.2.1⟩
  · intro a ha
    exact ⟨stirling_log_factorial_sharp_lower ha,
      (stirling_log_factorial_elementary_bounds ha).1,
      stirling_log_factorial_sharp_upper ha⟩
  · have h := odd_quadratic_characters_3_4_7_8
    exact ⟨h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1⟩
  · intro x x₁ a phiN0 nTops hx hx₁ ha hphi htops nThick cCS remX remX1 remTops
    exact (remainder_eq_cancellation hx hx₁ ha hphi htops nThick cCS remX remX1 remTops).2.1
  · intro x x₁ phiN0 nThick hx hx₁ hne hphi hthick
    exact remainder_eq_wrong_totient_breaks hx hx₁ hne hphi hthick
  · exact landau_offline_obstruction_and_critical_line_control.1
  · exact landau_offline_obstruction_and_critical_line_control.2.1
  · exact landau_offline_obstruction_and_critical_line_control.2.2

end UniversalRelativityCert.Frontiers.GRH.AllInfinitiesChowlaSelbergAndLandauObstruction
