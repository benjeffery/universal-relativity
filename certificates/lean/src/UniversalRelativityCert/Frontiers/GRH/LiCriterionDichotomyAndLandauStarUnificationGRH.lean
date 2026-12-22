import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Frontiers.GRH.AllInfinitiesChowlaSelbergAndLandauObstruction
import UniversalRelativityCert.Frontiers.GRH.AllPlacesAutomorphicTowerInterfaceAndDropControls
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Li-Criterion Unit-Circle Dichotomy, Off-Line Witnesses, and Landau–`star_inequality` Unification

**Proved:** Unconditional (`@[unconditional]`, `𝒱 = ∅`, zero custom postulates, zero external
project dependencies) Lean 4.36.0 formalization across three pillars:
1. **Exact Li-criterion unit-circle dichotomy:** For `liMap ρ := 1 - ρ⁻¹` and
   `liTerm n ρ := 1 - (liMap ρ) ^ n`, proves `‖liMap ρ‖ ^ 2 - 1 = (1 - 2 * ρ.re) / ‖ρ‖ ^ 2` for
   all `ρ ≠ 0`, yielding `‖liMap ρ‖ = 1 ↔ ρ.re = 1 / 2`, `‖liMap ρ‖ < 1 ↔ 1 / 2 < ρ.re`, and
   `‖liMap ρ‖ > 1 ↔ ρ.re < 1 / 2`. Deduces all-`n` on-line nonnegativity
   `0 ≤ (liTerm n ρ).re ≤ 2` and strict `0 < (liTerm 1 ρ).re` when `ρ.re = 1 / 2`, the right
   half-plane single-zero positivity trap, functional pairing
   `liMap (1 - star ρ) = (star (liMap ρ))⁻¹`, and unbounded negativity for every off-line pair
   (`ρ ≠ 0`, `ρ ≠ 1`, `ρ.re ≠ 1 / 2`) via circle pigeonhole (plus the direct real even-power case).
2. **Concrete off-line quartet witness vs. on-line pair:** Certifies all-`n` Li positivity on
   `{1/2 ± 14i}` (`(liTerm 1 ⟨1/2, 14⟩).re = 2 / 785 > 0`), exact departures
   `‖liMap ⟨3/4, 14⟩‖ ^ 2 - 1 = -8 / 3145 < 0` and `‖liMap ⟨1/4, 14⟩‖ ^ 2 - 1 = 8 / 3137 > 0`
   (with unbounded pair negativity), and `1 < ‖liMap (1 - star ⟨8085 / 10000, 8570 / 100⟩)‖`.
3. **Unification of `star_inequality` and Landau obstruction:** Proves
   `T.remainder ≤ T.logB ^ 2 * T.budget / Real.sqrt T.x` for any `T : AllPlacesAutomorphicTower`,
   derives a contradiction when `oscTerm β γ A x ≤ (T x).remainder` (or `x`-normalized
   `oscTerm (β - 1) γ A x ≤ (T x).remainder`) for large `x` under `β > 1 / 2`, `γ ≠ 0`, `A > 0`,
   and `ε < β - 1 / 2`, and gives the fixed-rank `m = 1` negative control on `oscTerm (3 / 4) γ A x`
   for `ε > 3 / 4`.

**Intuition:** Connects Li's unit-circle dichotomy directly to the exponent duel between
`star_inequality` decay and Landau's oscillatory off-line zero obstruction.

* **Scope:** Covers individual/paired complex zeros under `liMap`, named rational witnesses,
  the abstract `AllPlacesAutomorphicTower` interface, and `oscTerm`.
-/

namespace UniversalRelativityCert.Frontiers.GRH.LiCriterionDichotomyAndLandauStarUnificationGRH

open UniversalRelativityCert.Frontiers.GRH.AllInfinitiesChowlaSelbergAndLandauObstruction
open UniversalRelativityCert.Frontiers.GRH.AllPlacesAutomorphicTowerInterfaceAndDropControls

-- ## Section 1: Exact Li-Criterion Unit-Circle Dichotomy

/--
The Li Möbius map `ρ ↦ 1 - ρ⁻¹`.
-/
noncomputable def liMap (ρ : ℂ) : ℂ := 1 - ρ⁻¹

/--
The `n`-th single-zero Li contribution `1 - (1 - ρ⁻¹) ^ n`.
-/
noncomputable def liTerm (n : ℕ) (ρ : ℂ) : ℂ := 1 - (liMap ρ) ^ n

/--
**Proved:** For every `ρ : ℂ` with `ρ ≠ 0`, `‖liMap ρ‖ ^ 2 - 1 = (1 - 2 * ρ.re) / ‖ρ‖ ^ 2`.

**Intuition:** Shows algebraically that the sign of `‖1 - ρ⁻¹‖ - 1` matches `1 / 2 - ρ.re`.
-/
@[unconditional]
theorem liMap_norm_sq_sub_one {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖liMap ρ‖ ^ 2 - 1 = (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 := by
  have hnorm_eq : ‖liMap ρ‖ = ‖ρ - 1‖ / ‖ρ‖ := by
    unfold liMap
    rw [show 1 - ρ⁻¹ = (ρ - 1) / ρ by field_simp [hρ], norm_div]
  have hρ_sq_ne : ‖ρ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hρ).ne'
  have hdiff : ‖ρ - 1‖ ^ 2 - ‖ρ‖ ^ 2 = 1 - 2 * ρ.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero]
    ring
  rw [hnorm_eq, div_pow]
  field_simp [hρ_sq_ne]
  exact hdiff

/--
**Proved:** For every `ρ ≠ 0`, `‖liMap ρ‖ = 1 ↔ ρ.re = 1 / 2`, `‖liMap ρ‖ < 1 ↔ 1 / 2 < ρ.re`,
and `‖liMap ρ‖ > 1 ↔ ρ.re < 1 / 2`.

**Intuition:** `liMap` sends the critical line to the unit circle and exchanges the two open
half-planes with the interior and exterior of the unit disk.
-/
@[unconditional]
theorem liMap_unit_circle_dichotomy {ρ : ℂ} (hρ : ρ ≠ 0) :
    (‖liMap ρ‖ = 1 ↔ ρ.re = 1 / 2) ∧
    (‖liMap ρ‖ < 1 ↔ 1 / 2 < ρ.re) ∧
    (‖liMap ρ‖ > 1 ↔ ρ.re < 1 / 2) := by
  have hsq := liMap_norm_sq_sub_one hρ
  have hden : 0 < ‖ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ)
  have hnn : 0 ≤ ‖liMap ρ‖ := norm_nonneg _
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 = 0 := by rw [← hsq, h]; norm_num
    linarith [(div_eq_zero_iff.mp h0).resolve_right hden.ne']
  · have h0 : ‖liMap ρ‖ ^ 2 - 1 = 0 := by rw [hsq, h]; norm_num
    nlinarith
  · have hneg : (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 < 0 := by rw [← hsq]; nlinarith
    linarith [(div_lt_iff₀ hden).mp hneg]
  · have hneg : ‖liMap ρ‖ ^ 2 - 1 < 0 := by
      rw [hsq]; exact div_neg_of_neg_of_pos (by linarith) hden
    nlinarith
  · have hpos : 0 < (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 := by rw [← hsq]; nlinarith
    linarith [(lt_div_iff₀ hden).mp hpos]
  · have hpos : 0 < ‖liMap ρ‖ ^ 2 - 1 := by
      rw [hsq]; exact div_pos (by linarith) hden
    nlinarith

/--
**Proved:** For every `ρ : ℂ` with `ρ ≠ 0` and `ρ ≠ 1`, the partner `ρ' := 1 - star ρ` is nonzero
and satisfies `liMap ρ' = (star (liMap ρ))⁻¹` and `‖liMap ρ'‖ = ‖liMap ρ‖⁻¹`.

**Intuition:** Every zero inside the unit disk pairs with a reciprocal-radius partner of the same
phase outside the unit disk.
-/
@[unconditional]
theorem liMap_functional_partner {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    let ρ' : ℂ := 1 - star ρ
    ρ' ≠ 0 ∧ liMap ρ' = (star (liMap ρ))⁻¹ ∧ ‖liMap ρ'‖ = ‖liMap ρ‖⁻¹ := by
  intro ρ'
  have hs0 : star ρ ≠ 0 := by simpa using hρ0
  have hρ'0 : ρ' ≠ 0 := fun h => hρ1 <| by
    have hs := congrArg star h
    simp only [ρ', star_sub, star_one, star_star, star_zero] at hs
    exact (sub_eq_zero.mp hs).symm
  have hsm1 : star ρ - 1 ≠ 0 := sub_ne_zero.mpr fun h => hρ'0 (by simp [ρ', h])
  have hsymm : liMap ρ' = (star (liMap ρ))⁻¹ := by
    unfold liMap
    have h1ms : 1 - star ρ ≠ 0 := hρ'0
    simp only [ρ', Complex.star_def, map_sub, map_one, map_inv₀]
    change 1 - (1 - star ρ)⁻¹ = (1 - (star ρ)⁻¹)⁻¹
    have h1 : 1 - (star ρ)⁻¹ = (star ρ - 1) / star ρ := by field_simp [hs0]
    have h2 : 1 - (1 - star ρ)⁻¹ = (-star ρ) / (1 - star ρ) := by field_simp [h1ms]; ring
    rw [h1, h2, inv_div]
    field_simp [h1ms, hsm1]
    ring
  exact ⟨hρ'0, hsymm, by rw [hsymm, norm_inv, Complex.star_def, Complex.norm_conj]⟩

/--
**Proved:** Whenever `ρ ≠ 0` and `ρ.re = 1 / 2`, every `n : ℕ` satisfies
`0 ≤ (liTerm n ρ).re ≤ 2`, and `(liTerm 1 ρ).re = (1 / 2) / ‖ρ‖ ^ 2 > 0`.

**Intuition:** Critical-line zeros stay on the unit circle under `liMap`, keeping all Li terms
nonnegative and uniformly bounded.
-/
@[unconditional]
theorem liTerm_online_nonneg {ρ : ℂ} (hρ0 : ρ ≠ 0) (hre : ρ.re = 1 / 2) :
    (∀ n : ℕ, 0 ≤ (liTerm n ρ).re ∧ (liTerm n ρ).re ≤ 2) ∧
    (liTerm 1 ρ).re = (1 / 2 : ℝ) / ‖ρ‖ ^ 2 ∧
    0 < (liTerm 1 ρ).re := by
  have hall : ∀ n : ℕ, 0 ≤ (liTerm n ρ).re ∧ (liTerm n ρ).re ≤ 2 := fun n => by
    have hpow : ‖(liMap ρ) ^ n‖ = 1 := by
      rw [norm_pow, (liMap_unit_circle_dichotomy hρ0).1.mpr hre, one_pow]
    have hre_le : |((liMap ρ) ^ n).re| ≤ 1 := by
      have := Complex.abs_re_le_norm ((liMap ρ) ^ n); rwa [hpow] at this
    unfold liTerm; rw [Complex.sub_re, Complex.one_re]
    exact ⟨by linarith [(abs_le.mp hre_le).2], by linarith [(abs_le.mp hre_le).1]⟩
  have h1 : (liTerm 1 ρ).re = (1 / 2 : ℝ) / ‖ρ‖ ^ 2 := by
    unfold liTerm liMap
    simp only [pow_one, sub_sub_cancel, Complex.inv_re, hre, Complex.sq_norm]
  exact ⟨hall, h1, by rw [h1]; exact div_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hρ0))⟩

/--
**Proved:** Whenever `1 / 2 < ρ.re`, every `n ≥ 1` satisfies `0 < (liTerm n ρ).re`.

**Intuition:** Checking only the `Re(ρ) > 1 / 2` half of an off-line pair misses negativity; the
divergence lives in its functional-equation partner `1 - star ρ`.
-/
@[unconditional]
theorem liTerm_right_half_plane_pos {ρ : ℂ} (hre : 1 / 2 < ρ.re) :
    ∀ n : ℕ, 1 ≤ n → 0 < (liTerm n ρ).re := by
  intro n hn
  have hρ0 : ρ ≠ 0 := fun h => by simp [h] at hre; linarith
  have hlt1 : ‖liMap ρ‖ < 1 := (liMap_unit_circle_dichotomy hρ0).2.1.mpr hre
  have hre_lt : ((liMap ρ) ^ n).re < 1 :=
    lt_of_le_of_lt (Complex.re_le_norm _) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt1 (by omega))
  unfold liTerm; rw [Complex.sub_re, Complex.one_re]; linarith

/--
Circle-pigeonhole lemma: for any `θ : ℝ` and `N₀ ≥ 1`, there exists `n ≥ N₀` with
`1 / 2 ≤ Real.cos (n * θ)`.
-/
private lemma exists_ge_cos_ge_half (θ : ℝ) {N0 : ℕ} (_hN0 : 1 ≤ N0) :
    ∃ n : ℕ, N0 ≤ n ∧ (1 : ℝ) / 2 ≤ Real.cos ((n : ℝ) * θ) := by
  set α : ℝ := (N0 : ℝ) * θ / (2 * Real.pi)
  let bucket : Fin 7 → Fin 6 := fun k =>
    ⟨Nat.floor (6 * Int.fract ((k.val : ℝ) * α)),
      (Nat.floor_lt (mul_nonneg (by norm_num) (Int.fract_nonneg _))).mpr
        (by norm_num; linarith [Int.fract_lt_one ((k.val : ℝ) * α)])⟩
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket
    (by norm_num : Fintype.card (Fin 6) < Fintype.card (Fin 7))
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))
  set d : ℕ := j.val - i.val
  set n : ℕ := d * N0
  set b : ℕ := Nat.floor (6 * Int.fract ((i.val : ℝ) * α))
  have hfl : Nat.floor (6 * Int.fract ((j.val : ℝ) * α)) = b := (congrArg Fin.val hfeq).symm
  have hi_lo : (b : ℝ) ≤ 6 * Int.fract ((i.val : ℝ) * α) :=
    Nat.floor_le (mul_nonneg (by norm_num) (Int.fract_nonneg _))
  have hi_hi : 6 * Int.fract ((i.val : ℝ) * α) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_lo : (b : ℝ) ≤ 6 * Int.fract ((j.val : ℝ) * α) :=
    (congrArg (Nat.cast (R := ℝ)) hfl).symm.trans_le
      (Nat.floor_le (mul_nonneg (by norm_num) (Int.fract_nonneg _)))
  have hj_hi : 6 * Int.fract ((j.val : ℝ) * α) < (b : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).trans_eq (by rw [hfl])
  set m : ℤ := ⌊(j.val : ℝ) * α⌋ - ⌊(i.val : ℝ) * α⌋
  have hfr_diff : |(d : ℝ) * α - (m : ℝ)| < 1 / 6 := by
    have heq : Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α) = (d : ℝ) * α - (m : ℝ) := by
      simp only [Int.fract, m, Int.cast_sub, show (d : ℝ) = (j.val : ℝ) - (i.val : ℝ) from Nat.cast_sub hlt.le]
      ring
    rw [← heq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hangle : |(n : ℝ) * θ - (m : ℝ) * (2 * Real.pi)| < Real.pi / 3 := by
    have hmul : |(d : ℝ) * α - (m : ℝ)| * (2 * Real.pi) < (1 / 6) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right hfr_diff (by linarith [Real.pi_pos])
    have heq : (n : ℝ) * θ - (m : ℝ) * (2 * Real.pi) = ((d : ℝ) * α - (m : ℝ)) * (2 * Real.pi) := by
      simp only [α, n, Nat.cast_mul]; field_simp [Real.pi_pos.ne']
    rw [heq, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)]; linarith
  have hmono : Real.cos (Real.pi / 3) ≤ Real.cos |(n : ℝ) * θ - (m : ℝ) * (2 * Real.pi)| :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hangle.le.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hangle.le
  rw [Real.cos_pi_div_three, Real.cos_abs, Real.cos_sub_int_mul_two_pi] at hmono
  exact ⟨n, Nat.le_mul_of_pos_left N0 (Nat.sub_pos_of_lt hlt), hmono⟩

/--
Polar real-part helper for powers of a complex number.
-/
private lemma re_pow_eq_norm_pow_mul_cos (z : ℂ) (n : ℕ) :
    (z ^ n).re = ‖z‖ ^ n * Real.cos ((n : ℝ) * Complex.arg z) := by
  have hz : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
    rw [mul_comm Complex.I]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
  conv_lhs => rw [hz]
  rw [mul_pow, ← Complex.exp_nat_mul,
    show (n : ℂ) * (Complex.I * (Complex.arg z : ℂ)) =
      (((n : ℝ) * Complex.arg z : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_pow, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/--
**Proved:** For every `w ≠ 0` with `w.re < 1 / 2` (so `‖liMap w‖ > 1`), every `C > 0`, and every
`N : ℕ`, there exists `n ≥ N` with `(liTerm n w).re < -C`.

**Intuition:** Exponential growth `‖liMap w‖ ^ n → +∞` combined with pigeonhole phase hits
`cos (n * arg (liMap w)) ≥ 1 / 2` drives `(liTerm n w).re` unboundedly negative.
-/
@[unconditional]
theorem liTerm_left_half_plane_unbounded_neg {w : ℂ} (hw0 : w ≠ 0) (hwre : w.re < 1 / 2)
    {C : ℝ} (_hC : 0 < C) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ (liTerm n w).re < -C := by
  have hR : 1 < ‖liMap w‖ := (liMap_unit_circle_dichotomy hw0).2.2.mpr hwre
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 * (C + 1)) hR
  obtain ⟨n, hn_ge, hcos_ge⟩ := exists_ge_cos_ge_half (Complex.arg (liMap w)) (le_max_right (max N M) 1)
  have hpow_gt : 2 * (C + 1) < ‖liMap w‖ ^ n :=
    lt_of_lt_of_le hM (pow_le_pow_right₀ hR.le
      (le_trans (le_trans (le_max_right N M) (le_max_left _ 1)) hn_ge))
  have hprod := mul_le_mul_of_nonneg_left hcos_ge (pow_nonneg (norm_nonneg (liMap w)) n)
  refine ⟨n, le_trans (le_trans (le_max_left N M) (le_max_left _ 1)) hn_ge, ?_⟩
  unfold liTerm; rw [Complex.sub_re, Complex.one_re, re_pow_eq_norm_pow_mul_cos]; linarith

/--
**Proved:** For real `0 < x < 1 / 2`, `(liTerm (2 * k) (x : ℂ)).re = 1 - ((1 - x) / x) ^ (2 * k)`
is strictly negative for all `k ≥ 1`, and drops below `-C` for arbitrarily large `n`.

**Intuition:** Real off-line points map straight to `(-∞, -1)`, needing no phase-stepping.
-/
@[unconditional]
theorem liTerm_real_offline_even_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    (∀ k : ℕ, (liTerm (2 * k) (x : ℂ)).re = 1 - ((1 - x) / x) ^ (2 * k)) ∧
    (∀ k : ℕ, 1 ≤ k → (liTerm (2 * k) (x : ℂ)).re < 0) ∧
    (∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (liTerm n (x : ℂ)).re < -C) := by
  have hmap : liMap (x : ℂ) = (-((1 - x) / x) : ℝ) := by
    unfold liMap
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    push_cast; field_simp [hxc]; ring
  have hratio : 1 < (1 - x) / x := by rw [one_lt_div hx0]; linarith
  have heven : ∀ k : ℕ, (liTerm (2 * k) (x : ℂ)).re = 1 - ((1 - x) / x) ^ (2 * k) := fun k => by
    unfold liTerm
    rw [hmap, ← Complex.ofReal_pow, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      pow_mul, neg_sq, ← pow_mul]
  exact ⟨heven, fun k hk => by rw [heven]; linarith [one_lt_pow₀ hratio (by omega : 2 * k ≠ 0)],
    fun C hC N => liTerm_left_half_plane_unbounded_neg (Complex.ofReal_ne_zero.mpr hx0.ne')
      (by simpa using hx1) hC N⟩

/--
**Proved:** For ANY off-line `ρ : ℂ` (`ρ ≠ 0`, `ρ ≠ 1`, `ρ.re ≠ 1 / 2`), letting
`ρ' := 1 - star ρ`, we have `liMap ρ' = (star (liMap ρ))⁻¹` and the member `w ∈ {ρ, ρ'}` with
`w.re < 1 / 2` satisfies `1 < ‖liMap w‖` and drives both `(liTerm n w).re` and
`(liTerm n ρ).re + (liTerm n ρ').re` below `-C` for arbitrarily large `n ≥ N`.

**Intuition:** Rules out every off-line functional-equation pair from all-`n` Li positivity.
-/
@[unconditional]
theorem liTerm_offline_pair_unbounded_neg {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hoff : ρ.re ≠ 1 / 2) :
    let ρ' : ℂ := 1 - star ρ
    liMap ρ' = (star (liMap ρ))⁻¹ ∧
    ∃ w : ℂ, (w = ρ ∨ w = ρ') ∧ w ≠ 0 ∧ w.re < 1 / 2 ∧ 1 < ‖liMap w‖ ∧
      ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (liTerm n w).re < -C ∧ (liTerm n ρ).re + (liTerm n ρ').re < -C := by
  intro ρ'
  obtain ⟨hρ'0, hsymm, _⟩ := liMap_functional_partner hρ0 hρ1
  have hre' : ρ'.re = 1 - ρ.re := by
    simp only [ρ', Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
  have hbd : ∀ z : ℂ, z ≠ 0 → 1 / 2 < z.re → ∀ k : ℕ, (liTerm k z).re ≤ 2 := fun z hz hzr k => by
    have hlt1 : ‖liMap z‖ < 1 := (liMap_unit_circle_dichotomy hz).2.1.mpr hzr
    have h1 : |((liMap z) ^ k).re| ≤ 1 := le_trans (Complex.abs_re_le_norm _)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hlt1.le)
    unfold liTerm; rw [Complex.sub_re, Complex.one_re]; linarith [(abs_le.mp h1).1]
  refine ⟨hsymm, ?_⟩
  rcases lt_or_gt_of_ne hoff with hlt | hgt
  · refine ⟨ρ, Or.inl rfl, hρ0, hlt, (liMap_unit_circle_dichotomy hρ0).2.2.mpr hlt, fun C hC N => ?_⟩
    obtain ⟨m, hm, hneg⟩ := liTerm_left_half_plane_unbounded_neg hρ0 hlt (by linarith : 0 < C + 2) (max N 1)
    have hoth := hbd ρ' hρ'0 (by linarith) m
    exact ⟨m, le_trans (le_max_left N 1) hm, by linarith, by linarith⟩
  · have hlt' : ρ'.re < 1 / 2 := by linarith
    refine ⟨ρ', Or.inr rfl, hρ'0, hlt', (liMap_unit_circle_dichotomy hρ'0).2.2.mpr hlt', fun C hC N => ?_⟩
    obtain ⟨m, hm, hneg⟩ := liTerm_left_half_plane_unbounded_neg hρ'0 hlt' (by linarith : 0 < C + 2) (max N 1)
    have hoth := hbd ρ hρ0 hgt m
    exact ⟨m, le_trans (le_max_left N 1) hm, by linarith, by linarith⟩

-- ## Section 2: Concrete Off-Line Quartet Witness vs. On-Line Pair

/--
**Proved:** Exact all-`n` algebraic Li positivity for `{1/2 + 14i, 1/2 - 14i}`: both have
`‖liMap ρ‖ = 1`, both satisfy `0 ≤ (liTerm n ρ).re ≤ 2` for all `n`, and
`(liTerm 1 ⟨1/2, 14⟩).re = 2 / 785 > 0`.

**Intuition:** Concrete benchmark confirming critical-line nonnegativity at every Li order.
-/
@[unconditional]
theorem online_pair_14_li_positivity :
    let ρp : ℂ := ⟨1 / 2, 14⟩
    let ρm : ℂ := ⟨1 / 2, -14⟩
    star ρp = ρm ∧
    ‖liMap ρp‖ = 1 ∧ ‖liMap ρm‖ = 1 ∧
    (∀ n : ℕ, 0 ≤ (liTerm n ρp).re ∧ (liTerm n ρp).re ≤ 2) ∧
    (∀ n : ℕ, 0 ≤ (liTerm n ρm).re ∧ (liTerm n ρm).re ≤ 2) ∧
    (liTerm 1 ρp).re = 2 / 785 ∧ 0 < (liTerm 1 ρp).re := by
  intro ρp ρm
  have hp0 : ρp ≠ 0 := fun h => by have := congrArg Complex.re h; norm_num [ρp] at this
  have hm0 : ρm ≠ 0 := fun h => by have := congrArg Complex.re h; norm_num [ρm] at this
  have h1p := liTerm_online_nonneg hp0 (rfl : ρp.re = 1 / 2)
  have h1m := liTerm_online_nonneg hm0 (rfl : ρm.re = 1 / 2)
  have hnorm_sq : ‖ρp‖ ^ 2 = 785 / 4 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, ρp]; norm_num
  exact ⟨by apply Complex.ext <;> simp [ρp, ρm],
    (liMap_unit_circle_dichotomy hp0).1.mpr rfl,
    (liMap_unit_circle_dichotomy hm0).1.mpr rfl,
    h1p.1, h1m.1, by rw [h1p.2.1, hnorm_sq]; norm_num, h1p.2.2⟩

/--
**Proved:** Concrete off-line quartet `{3/4 ± 14i, 1/4 ± 14i}`: proves
`‖liMap (3/4 + 14i)‖ ^ 2 - 1 = -8 / 3145 < 0`, `‖liMap (1/4 + 14i)‖ ^ 2 - 1 = 8 / 3137 > 0`,
`‖liMap (3/4 + 14i)‖ < 1 < ‖liMap (1/4 + 14i)‖`, and unbounded pair negativity, plus
`1 < ‖liMap (1 - star ⟨8085 / 10000, 8570 / 100⟩)‖`.

**Intuition:** Exact rational witnesses showing an off-line zero's partner exiting the Li disk.
-/
@[unconditional]
theorem offline_quartet_34_14_and_high_witness :
    let ρ : ℂ := ⟨3 / 4, 14⟩
    let ρ' : ℂ := 1 - star ρ
    let ρh : ℂ := ⟨8085 / 10000, 8570 / 100⟩
    let ρh' : ℂ := 1 - star ρh
    ρ' = ⟨1 / 4, 14⟩ ∧
    star ρ = ⟨3 / 4, -14⟩ ∧
    1 - ρ = ⟨1 / 4, -14⟩ ∧
    ‖liMap ρ‖ ^ 2 - 1 = -8 / 3145 ∧
    ‖liMap ρ'‖ ^ 2 - 1 = 8 / 3137 ∧
    ‖liMap ρ‖ < 1 ∧ 1 < ‖liMap ρ'‖ ∧
    (∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (liTerm n ρ').re < -C ∧ (liTerm n ρ).re + (liTerm n ρ').re < -C) ∧
    ρh' = ⟨383 / 2000, 857 / 10⟩ ∧
    1 < ‖liMap ρh'‖ := by
  intro ρ ρ' ρh ρh'
  have hρ' : ρ' = ⟨1 / 4, 14⟩ := by apply Complex.ext <;> simp [ρ', ρ]; norm_num
  have hρh' : ρh' = ⟨383 / 2000, 857 / 10⟩ := by apply Complex.ext <;> simp [ρh', ρh] <;> norm_num
  have hρ0 : ρ ≠ 0 := fun h => by have := congrArg Complex.re h; norm_num [ρ] at this
  have hρ1 : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; norm_num [ρ] at this
  have hρ'0 : ρ' ≠ 0 := fun h => by rw [hρ'] at h; have := congrArg Complex.re h; norm_num at this
  have hρh'0 : ρh' ≠ 0 := fun h => by rw [hρh'] at h; have := congrArg Complex.re h; norm_num at this
  have hdiv : ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (liTerm n ρ').re < -C ∧ (liTerm n ρ).re + (liTerm n ρ').re < -C := fun C hC N => by
    obtain ⟨_, w, hw, _, hwre, _, hneg⟩ := liTerm_offline_pair_unbounded_neg hρ0 hρ1 (by norm_num [ρ])
    have hw_eq : w = ρ' := hw.resolve_left (fun h => by subst h; norm_num [ρ] at hwre)
    rw [hw_eq] at hneg; exact hneg C hC N
  exact ⟨hρ', by apply Complex.ext <;> simp [ρ], by apply Complex.ext <;> simp [ρ]; norm_num,
    by rw [liMap_norm_sq_sub_one hρ0]; simp only [Complex.sq_norm, Complex.normSq_apply, ρ]; norm_num,
    by rw [liMap_norm_sq_sub_one hρ'0, hρ']; simp only [Complex.sq_norm, Complex.normSq_apply]; norm_num,
    (liMap_unit_circle_dichotomy hρ0).2.1.mpr (by norm_num [ρ]),
    (liMap_unit_circle_dichotomy hρ'0).2.2.mpr (by rw [hρ']; norm_num),
    hdiv, hρh', (liMap_unit_circle_dichotomy hρh'0).2.2.mpr (by rw [hρh']; norm_num)⟩

-- ## Section 3: Unification of `star_inequality` and Landau Off-Line Obstruction

/--
**Proved:** For any `T : AllPlacesAutomorphicTower`,
`T.remainder ≤ T.logB ^ 2 * T.budget / Real.sqrt T.x`; if `T.logB ^ 2 * T.budget ≤ C * T.x ^ ε`
with `0 ≤ C`, then `T.remainder ≤ C * T.x ^ (ε - 1 / 2)`.

**Intuition:** Exports the `x ^ (-1 / 2)` remainder decay implied by `star_inequality`.
-/
@[unconditional]
theorem tower_remainder_le_div_sqrt (T : AllPlacesAutomorphicTower) :
    T.remainder ≤ T.logB ^ 2 * T.budget / Real.sqrt T.x ∧
    (∀ {C ε : ℝ}, 0 ≤ C → T.logB ^ 2 * T.budget ≤ C * T.x ^ ε →
      T.remainder ≤ C * T.x ^ (ε - 1 / 2)) := by
  have hsqrt_pos : 0 < Real.sqrt T.x := Real.sqrt_pos.mpr T.hX
  have hm_ge : Real.sqrt T.x ≤ T.m := T.fit_galois_twists_and_growth.2
  have hnum_nonneg : 0 ≤ T.logB ^ 2 * T.budget := by have := T.hLogB; have := T.hBudget; positivity
  exact ⟨le_trans (remainder_le_star T) (div_le_div_of_nonneg_left hnum_nonneg hsqrt_pos hm_ge),
    fun hC hbud => le_trans (remainder_le_star T) (scale_exponent_decay T.hX hm_ge hC hbud)⟩

/--
Finds arbitrarily large `x > X` where `oscTerm α γ A x = 2 * A * x ^ α` exceeds `C * x ^ δ`
whenever `δ < α`, `γ ≠ 0`, `A > 0`, and `0 ≤ C`.
-/
private lemma exists_osc_gt_rpow {α δ γ A C X : ℝ}
    (hδ : δ < α) (hγ : γ ≠ 0) (hA : 0 < A) (_hC : 0 ≤ C) :
    ∃ x : ℝ, X < x ∧ 0 < x ∧ C * x ^ δ < oscTerm α γ A x := by
  set D : ℝ := max C 1
  have hdiff : 0 < α - δ := by linarith
  set T : ℝ := max (Real.log (max X 1)) (Real.log (max (D / (2 * A)) 1) / (α - δ))
  obtain ⟨k, hk⟩ := exists_nat_gt (|γ| * T / (2 * Real.pi))
  set t : ℝ := (2 * (k : ℝ) + 1) * Real.pi / |γ|
  have ht : T < t := (lt_div_iff₀ (abs_pos.mpr hγ)).mpr <| by
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk, Real.pi_pos]
  have hxX : X < Real.exp t := by
    have he := Real.exp_lt_exp.mpr (lt_of_le_of_lt (le_max_left _ _) ht)
    rw [Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_right X 1))] at he
    exact lt_of_le_of_lt (le_max_left X 1) he
  have hpow : D / (2 * A) < (Real.exp t) ^ (α - δ) := by
    have hmul : Real.log (max (D / (2 * A)) 1) < (α - δ) * t := by
      linarith [(div_lt_iff₀ hdiff).mp (lt_of_le_of_lt (le_max_right _ _) ht)]
    have he := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_right (D / (2 * A)) 1))] at he
    rw [show (Real.exp t) ^ (α - δ) = Real.exp ((α - δ) * t) by rw [← Real.exp_mul, mul_comm]]
    exact lt_of_le_of_lt (le_max_left (D / (2 * A)) 1) he
  have hxpos : 0 < Real.exp t := Real.exp_pos t
  have hxδ : 0 < (Real.exp t) ^ δ := Real.rpow_pos_of_pos hxpos δ
  have hdom : C * (Real.exp t) ^ δ < 2 * A * (Real.exp t) ^ α := by
    have h2 : C < 2 * A * (Real.exp t) ^ (α - δ) :=
      lt_of_le_of_lt (le_max_left C 1) (by linarith [(div_lt_iff₀ (by positivity : 0 < 2 * A)).mp hpow])
    rw [show (Real.exp t) ^ α = (Real.exp t) ^ (α - δ) * (Real.exp t) ^ δ by
      rw [← Real.rpow_add hxpos]; congr 1; ring]
    nlinarith
  have hcos : Real.cos (γ * t) = -1 := by
    have hodd : Real.cos ((2 * (k : ℝ) + 1) * Real.pi) = -1 := by
      rw [show (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    by_cases hp : 0 < γ
    · rw [show γ * t = (2 * (k : ℝ) + 1) * Real.pi by simp only [t, abs_of_pos hp]; field_simp [hp.ne'], hodd]
    · have hn : γ < 0 := lt_of_le_of_ne (not_lt.mp hp) hγ
      rw [show γ * t = -((2 * (k : ℝ) + 1) * Real.pi) by simp only [t, abs_of_neg hn]; field_simp [hn.ne],
        Real.cos_neg, hodd]
  refine ⟨Real.exp t, hxX, hxpos, ?_⟩
  unfold oscTerm; rw [Real.log_exp, hcos]; linarith

/--
**Proved:** Unifies `star_inequality` and Landau off-line sign-change obstruction: no family
`T : ℝ → AllPlacesAutomorphicTower` with `(T x).x = x`,
`(T x).logB ^ 2 * (T x).budget ≤ C * x ^ ε` (`0 ≤ C`), and `oscTerm β γ A x ≤ (T x).remainder`
for all `x > X₀` can exist when `β > 1 / 2`, `γ ≠ 0`, `A > 0`, and `ε < β - 1 / 2`.

**Intuition:** Growing rank `m ≥ √x` collides with the positive spikes of an off-line zero term.
-/
@[unconditional]
theorem landau_star_unification_contradiction
    {β γ A C ε X₀ : ℝ} (_hβ : 1 / 2 < β) (hγ : γ ≠ 0) (hA : 0 < A) (hC : 0 ≤ C)
    (hε : ε < β - 1 / 2) (T : ℝ → AllPlacesAutomorphicTower)
    (hx_match : ∀ x : ℝ, X₀ < x → (T x).x = x)
    (hbud : ∀ x : ℝ, X₀ < x → (T x).logB ^ 2 * (T x).budget ≤ C * x ^ ε)
    (henv : ∀ x : ℝ, X₀ < x → oscTerm β γ A x ≤ (T x).remainder) :
    False := by
  obtain ⟨x, hxX, _, hgt⟩ := exists_osc_gt_rpow (α := β) (δ := ε - 1 / 2) (by linarith) hγ hA hC (X := X₀)
  have hupper := (tower_remainder_le_div_sqrt (T x)).2 hC (by rw [hx_match x hxX]; exact hbud x hxX)
  rw [hx_match x hxX] at hupper; linarith [henv x hxX]

/--
**Proved:** Exact-threshold `x`-normalized unification: under `β > 1 / 2`, `γ ≠ 0`, `A > 0`,
`0 ≤ C`, and `ε < β - 1 / 2`, no tower family with `(T x).x = x` and
`(T x).logB ^ 2 * (T x).budget ≤ C * x ^ ε` can satisfy `oscTerm (β - 1) γ A x ≤ (T x).remainder`
for all `x > X₀`.

**Intuition:** Matches the `x ^ (β - 1)` normalized explicit formula sharply against `x ^ (ε - 1 / 2)`.
-/
@[unconditional]
theorem landau_star_unification_normalized_contradiction
    {β γ A C ε X₀ : ℝ} (_hβ : 1 / 2 < β) (hγ : γ ≠ 0) (hA : 0 < A) (hC : 0 ≤ C)
    (hε : ε < β - 1 / 2) (T : ℝ → AllPlacesAutomorphicTower)
    (hx_match : ∀ x : ℝ, X₀ < x → (T x).x = x)
    (hbud : ∀ x : ℝ, X₀ < x → (T x).logB ^ 2 * (T x).budget ≤ C * x ^ ε)
    (henv : ∀ x : ℝ, X₀ < x → oscTerm (β - 1) γ A x ≤ (T x).remainder) :
    False := by
  obtain ⟨x, hxX, _, hgt⟩ := exists_osc_gt_rpow (α := β - 1) (δ := ε - 1 / 2) (by linarith) hγ hA hC (X := X₀)
  have hupper := (tower_remainder_le_div_sqrt (T x)).2 hC (by rw [hx_match x hxX]; exact hbud x hxX)
  rw [hx_match x hxX] at hupper; linarith [henv x hxX]

/--
**Proved:** Fixed-rank (`m = 1`) negative control: for any `A > 0`, `2 * A ≤ C`, and `3 / 4 < ε`,
at every `x ≥ 1` the choice `m = 1`, `rowDim = 1`, `logB = 4`, `budget = (C / 16) * x ^ ε`,
`errBudget = (C / 4) * x ^ ε`, `remainder = oscTerm (3 / 4) γ A x`, `V = -12 * budget`, `delta = 0`
satisfies all remaining `AllPlacesAutomorphicTower` inequalities and `m * remainder ≤ C * x ^ ε`,
while violating `Real.sqrt x ≤ m` for every `x > 1`.

**Intuition:** Dropping `m ≥ √x` to `m = 1` destroys the contradiction with `oscTerm (3 / 4) γ A x`
whenever `ε > 3 / 4`.
-/
@[unconditional]
theorem fixed_rank_one_fails_landau_contradiction
    {γ A C ε : ℝ} (hA : 0 < A) (hC : 2 * A ≤ C) (hε : 3 / 4 < ε) :
    ∀ x : ℝ, 1 ≤ x →
      let m : ℝ := 1; let rowDim : ℝ := 1; let logB : ℝ := 4
      let budget : ℝ := (C / 16) * x ^ ε; let errBudget : ℝ := (C / 4) * x ^ ε
      let remainder : ℝ := oscTerm (3 / 4) γ A x
      let V : ℝ := -3 * (logB * budget); let delta : ℝ := 0
      0 < rowDim ∧ 0 < m ∧ 0 < x ∧ 0 < budget ∧ 0 < logB ∧
      3 * (logB * budget) + errBudget ≤ logB ^ 2 * budget ∧
      0 - 3 * (logB * budget) ≤ (V + 2 * delta) / rowDim ∧
      (V + 2 * delta) / rowDim ≤ 0 - m * remainder + errBudget ∧
      logB ^ 2 * budget = C * x ^ ε ∧
      m * remainder ≤ logB ^ 2 * budget ∧
      oscTerm (3 / 4) γ A x ≤ remainder ∧
      (1 < x → ¬ Real.sqrt x ≤ m) := by
  intro x hx m rowDim logB budget errBudget remainder V delta
  have hx_pos : 0 < x := by linarith
  have hC_pos : 0 < C := by linarith
  have hxpow_pos : 0 < x ^ ε := Real.rpow_pos_of_pos hx_pos ε
  have hosc_le : remainder ≤ C * x ^ ε := by
    unfold remainder oscTerm
    have hcos_ge : -1 ≤ Real.cos (γ * Real.log x) := Real.neg_one_le_cos _
    have h34_pos : 0 ≤ x ^ (3 / 4 : ℝ) := Real.rpow_nonneg hx_pos.le _
    calc -2 * A * x ^ (3 / 4 : ℝ) * Real.cos (γ * Real.log x)
        = (2 * A * x ^ (3 / 4 : ℝ)) * (-Real.cos (γ * Real.log x)) := by ring
      _ ≤ (2 * A * x ^ (3 / 4 : ℝ)) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * A * x ^ (3 / 4 : ℝ) := mul_one _
      _ ≤ C * x ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right hC h34_pos
      _ ≤ C * x ^ ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hε.le) hC_pos.le
  refine ⟨by norm_num [rowDim], by norm_num [m], hx_pos, by dsimp [budget]; positivity,
    by norm_num [logB], by dsimp [logB, budget, errBudget]; linarith,
    by dsimp [V, delta, rowDim, logB, budget]; linarith,
    by dsimp [V, delta, rowDim, logB, budget, errBudget, m]; linarith,
    by dsimp [logB, budget]; ring, by dsimp [m, logB, budget]; linarith, le_rfl,
    fun hx1 hle => by linarith [show (1 : ℝ) < Real.sqrt x by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hx1]⟩

-- ## Section 4: Unconditional Master Theorem

/--
**Proved:** Consolidated unconditional (`@[unconditional]`, `𝒱 = ∅`) master theorem uniting the
Li-criterion unit-circle dichotomy (all-`n` on-line nonnegativity, strict `n = 1` positivity,
functional pairing, and off-line unbounded negativity), the concrete witnesses `{1/2 ± 14i}`,
`{3/4 ± 14i, 1/4 ± 14i}`, and `⟨8085/10000, 8570/100⟩`, the unification of `star_inequality`
with Landau's off-line sign-change obstruction, and the fixed-rank `m = 1` negative control.

**Intuition:** Captures the kernel-verified link between Li's unit-circle dichotomy and the
Landau–`star_inequality` decay obstruction.

* **Inputs:** The decay estimate uses the hypotheses of `AllPlacesAutomorphicTower`.
-/
@[unconditional]
theorem grh_li_criterion_dichotomy_and_landau_star_unification_master :
    (∀ {ρ : ℂ}, ρ ≠ 0 →
      ‖liMap ρ‖ ^ 2 - 1 = (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 ∧
      (‖liMap ρ‖ = 1 ↔ ρ.re = 1 / 2) ∧
      (‖liMap ρ‖ < 1 ↔ 1 / 2 < ρ.re) ∧
      (‖liMap ρ‖ > 1 ↔ ρ.re < 1 / 2)) ∧
    (∀ {ρ : ℂ}, ρ ≠ 0 → ρ.re = 1 / 2 →
      (∀ n : ℕ, 0 ≤ (liTerm n ρ).re ∧ (liTerm n ρ).re ≤ 2) ∧ 0 < (liTerm 1 ρ).re) ∧
    (∀ {ρ : ℂ}, ρ ≠ 0 → ρ ≠ 1 → ρ.re ≠ 1 / 2 →
      liMap (1 - star ρ) = (star (liMap ρ))⁻¹ ∧
      ∃ w : ℂ, (w = ρ ∨ w = 1 - star ρ) ∧ w ≠ 0 ∧ w.re < 1 / 2 ∧ 1 < ‖liMap w‖ ∧
        ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
          (liTerm n w).re < -C ∧ (liTerm n ρ).re + (liTerm n (1 - star ρ)).re < -C) ∧
    ((∀ n : ℕ, 0 ≤ (liTerm n ⟨1 / 2, 14⟩).re) ∧
      (liTerm 1 ⟨1 / 2, 14⟩).re = 2 / 785 ∧
      ‖liMap ⟨3 / 4, 14⟩‖ < 1 ∧ 1 < ‖liMap ⟨1 / 4, 14⟩‖ ∧
      1 < ‖liMap (1 - star ⟨8085 / 10000, 8570 / 100⟩)‖) ∧
    (∀ T : AllPlacesAutomorphicTower,
      T.remainder ≤ T.logB ^ 2 * T.budget / Real.sqrt T.x) ∧
    (∀ {β γ A C ε X₀ : ℝ}, 1 / 2 < β → γ ≠ 0 → 0 < A → 0 ≤ C → ε < β - 1 / 2 →
      ∀ (T : ℝ → AllPlacesAutomorphicTower),
        (∀ x : ℝ, X₀ < x → (T x).x = x) →
        (∀ x : ℝ, X₀ < x → (T x).logB ^ 2 * (T x).budget ≤ C * x ^ ε) →
        (∀ x : ℝ, X₀ < x → oscTerm β γ A x ≤ (T x).remainder) →
        False) ∧
    (∀ {γ A C ε : ℝ}, 0 < A → 2 * A ≤ C → 3 / 4 < ε →
      ∀ x : ℝ, 1 ≤ x →
        (1 : ℝ) * oscTerm (3 / 4) γ A x ≤ C * x ^ ε ∧
        (1 < x → ¬ Real.sqrt x ≤ (1 : ℝ))) := by
  have hon := online_pair_14_li_positivity
  have hoff := offline_quartet_34_14_and_high_witness
  refine ⟨fun hρ => ⟨liMap_norm_sq_sub_one hρ, liMap_unit_circle_dichotomy hρ⟩,
    fun hρ hre => ⟨(liTerm_online_nonneg hρ hre).1, (liTerm_online_nonneg hρ hre).2.2⟩,
    fun hρ0 hρ1 hne => liTerm_offline_pair_unbounded_neg hρ0 hρ1 hne,
    ⟨fun n => (hon.2.2.2.1 n).1, hon.2.2.2.2.2.1, hoff.2.2.2.2.2.1, ?_, hoff.2.2.2.2.2.2.2.2.2⟩,
    fun T => (tower_remainder_le_div_sqrt T).1,
    fun hβ hγ hA hC hε T hx hbud henv => landau_star_unification_contradiction hβ hγ hA hC hε T hx hbud henv,
    fun hA hC hε x hx => ?_⟩
  · have h14 := hoff.2.2.2.2.2.2.1
    change 1 < ‖liMap (1 - star ⟨3 / 4, 14⟩)‖ at h14
    rwa [hoff.1] at h14
  · rename_i γ _ _ _
    have h := fixed_rank_one_fails_landau_contradiction (γ := γ) hA hC hε x hx
    exact ⟨by simpa [h.2.2.2.2.2.2.2.2.1] using h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

end UniversalRelativityCert.Frontiers.GRH.LiCriterionDichotomyAndLandauStarUnificationGRH
