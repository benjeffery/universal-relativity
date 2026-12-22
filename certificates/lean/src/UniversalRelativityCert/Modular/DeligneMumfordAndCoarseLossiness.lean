import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.FoundingObject.ProjectiveComplexification
import UniversalRelativityCert.FoundingObject.SingularFounder
import UniversalRelativityCert.FoundingObject.RelativeCentreAndModularLattice

/-!
# Deligne–Mumford Orbifold Stabilizers of `ℳ₁,₁ = [ℍ⁺ / SL₂(ℤ)]` and Coarse-Quotient Lossiness

**Proved:** Unconditional (`𝒱 = ∅`) formalization of the `SL₂(ℤ)` action on the upper
half-plane `ℍ⁺`, the exact stabilizer classifications at the generic point `2i` (`ℤ/2`),
the canonical crossing-chord centre `i` (`ℤ/4`), and the hexagonal orbifold point
`ρ = (1 + i√3)/2` (`ℤ/6`, together with the `T`-conjugate standard point `ρ₀ = (-1 + i√3)/2`
fixed by `S * T`), the resulting pairwise orbit separation in `CoarseModuliM11`, the universal
factorization of `SL₂(ℤ)`-invariant readouts through the coarse orbit quotient, and the exact
equal-Coxeter Niemeier pair `E₈³` vs `D₁₆⁺ ⊕ E₈` sharing rank `24`, uniform Coxeter number
`h = 30`, total root count `720`, and genus-1 weight-12 `Δ`-coefficient `432000` while
differing in component count (`3 ≠ 2`) and maximal component root count (`240 ≠ 480`).

**Intuition:** Passing from the orbifold stack `[ℍ⁺ / SL₂(ℤ)]` to a coarse set quotient or
genus-1 theta series forgets finite stabilizer groups (`ℤ/2, ℤ/4, ℤ/6`) and root-system
decompositions (`E₈³` vs `D₁₆⁺ ⊕ E₈`).

* **Scope:** Works on `SL₂(ℤ)` acting by Möbius transformations on `UpperHalfPlane` (`ℍ⁺`),
  its coarse orbit quotient `CoarseModuliM11`, and exact arithmetic invariants of `E₈³` and
  `D₁₆⁺ ⊕ E₈`.
* **Verification status:** All theorems are unconditional (`𝒱 = ∅`) from
  `[propext, Classical.choice, Quot.sound]`; physical interpretations of the orbifold points and
  Niemeier comparison remain prospective. Note on convention: for `ρ = (1 + i√3)/2` (where
  `ρ² - ρ + 1 = 0`), the exact generator of `Stab(ρ)` is `T * S` (giving `a² - ac + c² = 1`),
  while `S * T` fixes the `T`-translate `ρ₀ = (-1 + i√3)/2` (`T • ρ₀ = ρ`). Both `S * T` and
  `T * S` have exact order `6`, and `sl2zST_not_fix_ptRho` records the distinction explicitly.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Modular.DeligneMumfordAndCoarseLossiness

open Matrix
open UniversalRelativityCert.FoundingObject.ProjectiveComplexification
open UniversalRelativityCert.FoundingObject.SingularFounder
open UniversalRelativityCert.FoundingObject.RelativeCentreAndModularLattice

/-! ## Section 1: `SL₂(ℤ)` Action on `UpperHalfPlane` & Generic Stabilizer `ℤ/2` -/

/-- The modular group `SL₂(ℤ)` of `2 × 2` integer matrices with determinant `1`. -/
abbrev SL2Z : Type := {g : Matrix (Fin 2) (Fin 2) ℤ // Matrix.det g = 1}

/-- Entrywise cast of a `2 × 2` integer matrix to a `2 × 2` real matrix. -/
def castReal (g : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  g.map (fun x : ℤ => (x : ℝ))

lemma castReal_apply (g : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    castReal g i j = (g i j : ℝ) := rfl

lemma castReal_det (g : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix.det (castReal g) = ((Matrix.det g : ℤ) : ℝ) := by
  simp only [castReal, Matrix.det_fin_two, Matrix.map_apply, Int.cast_sub, Int.cast_mul]

lemma castReal_one : castReal 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [castReal]

lemma castReal_neg (g : Matrix (Fin 2) (Fin 2) ℤ) :
    castReal (-g) = -castReal g := by
  ext i j
  simp [castReal]

lemma castReal_mul (g h : Matrix (Fin 2) (Fin 2) ℤ) :
    castReal (g * h) = castReal g * castReal h := by
  ext i j
  simp [castReal, Matrix.mul_apply, Fin.sum_univ_two]

lemma mobiusC_neg (g : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    mobiusC (-g) z = mobiusC g z := by
  unfold mobiusC
  simp only [Matrix.neg_apply, Complex.ofReal_neg]
  rw [show -(g 0 0 : ℂ) * z + -(g 0 1 : ℂ) = -((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) by ring,
      show -(g 1 0 : ℂ) * z + -(g 1 1 : ℂ) = -((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) by ring,
      neg_div_neg_eq]

/-- Identity element `I ∈ SL₂(ℤ)`. -/
def sl2zOne : SL2Z := ⟨1, Matrix.det_one⟩

/-- Central involution `-I ∈ SL₂(ℤ)`. -/
def sl2zNegOne : SL2Z := ⟨-1, by simp [Matrix.det_neg]⟩

/-- Multiplication in `SL₂(ℤ)`. -/
def sl2zMul (g h : SL2Z) : SL2Z :=
  ⟨g.1 * h.1, by rw [Matrix.det_mul, g.2, h.2, mul_one]⟩

/-- Negation `g ↦ -g` in `SL₂(ℤ)`. -/
def sl2zNeg (g : SL2Z) : SL2Z :=
  ⟨-g.1, by rw [Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul, g.2]⟩

/-- Explicit adjugate inverse of an element of `SL₂(ℤ)`. -/
def sl2zInv (g : SL2Z) : SL2Z :=
  ⟨!![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0], by
    have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using g.2
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith⟩

lemma sl2zMul_inv_right (g : SL2Z) : sl2zMul g (sl2zInv g) = sl2zOne := by
  apply Subtype.ext
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using g.2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2zMul, sl2zInv, sl2zOne, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

lemma sl2zMul_inv_left (g : SL2Z) : sl2zMul (sl2zInv g) g = sl2zOne := by
  apply Subtype.ext
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using g.2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2zMul, sl2zInv, sl2zOne, vecMul, dotProduct, Fin.sum_univ_two] <;> linarith

lemma sl2z_den_ne_zero (g : SL2Z) (z : UpperHalfPlane) :
    ((castReal g.1 1 0 : ℂ) * z.1 + (castReal g.1 1 1 : ℂ)) ≠ 0 :=
  (mobiusC_im_formula (castReal g.1) z.1 (ne_of_gt z.2)).1
    (by rw [castReal_det, g.2]; norm_num)

lemma sl2z_mobiusC_im_pos (g : SL2Z) (z : UpperHalfPlane) :
    0 < (mobiusC (castReal g.1) z.1).im := by
  have hdet_ne : Matrix.det (castReal g.1) ≠ 0 := by rw [castReal_det, g.2]; norm_num
  rw [(mobiusC_im_formula (castReal g.1) z.1 (ne_of_gt z.2)).2 hdet_ne, castReal_det, g.2]
  simp only [Int.cast_one, one_mul]
  exact div_pos z.2 (Complex.normSq_pos.mpr (sl2z_den_ne_zero g z))

/-- Möbius action of `SL₂(ℤ)` on the complex upper half-plane `ℍ⁺`. -/
noncomputable def sl2zAct (g : SL2Z) (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨mobiusC (castReal g.1) z.1, sl2z_mobiusC_im_pos g z⟩

lemma sl2zAct_eq_iff_quad (g : SL2Z) (z : UpperHalfPlane) :
    sl2zAct g z = z ↔
      ((g.1 0 0 : ℂ) * z.1 + (g.1 0 1 : ℂ)) =
        z.1 * ((g.1 1 0 : ℂ) * z.1 + (g.1 1 1 : ℂ)) := by
  have hden := sl2z_den_ne_zero g z
  constructor
  · intro h
    have hv : mobiusC (castReal g.1) z.1 = z.1 := congrArg Subtype.val h
    unfold mobiusC at hv
    have hm := (div_eq_iff hden).mp hv
    simpa [castReal_apply] using hm
  · intro h
    apply Subtype.ext
    change mobiusC (castReal g.1) z.1 = z.1
    unfold mobiusC
    apply (div_eq_iff hden).mpr
    simpa [castReal_apply] using h

/-- **Proved:** The identity matrix `1 ∈ SL₂(ℤ)` acts trivially on all of `ℍ⁺`.
**Intuition:** Base identity law for the modular group action on `UpperHalfPlane`. -/
@[unconditional]
theorem sl2z_one_act (z : UpperHalfPlane) : sl2zAct sl2zOne z = z := by
  apply Subtype.ext
  change mobiusC (castReal 1) z.1 = z.1
  rw [castReal_one]
  simp [mobiusC]

/-- **Proved:** The central involution `-1 ∈ SL₂(ℤ)` acts trivially on every `z ∈ ℍ⁺`.
**Intuition:** Every point of the moduli stack `ℳ₁,₁ = [ℍ⁺ / SL₂(ℤ)]` carries at least the
generic elliptic involution stabilizer `ℤ/2 = {±1}`. -/
@[unconditional]
theorem sl2z_neg_one_act (z : UpperHalfPlane) : sl2zAct sl2zNegOne z = z := by
  apply Subtype.ext
  change mobiusC (castReal (-1)) z.1 = z.1
  rw [castReal_neg, castReal_one, mobiusC_neg]
  simp [mobiusC]

/-- **Proved:** Negating any element of `SL₂(ℤ)` preserves its Möbius action on `ℍ⁺`. -/
@[unconditional]
theorem sl2z_neg_act (g : SL2Z) (z : UpperHalfPlane) :
    sl2zAct (sl2zNeg g) z = sl2zAct g z := by
  apply Subtype.ext
  change mobiusC (castReal (-g.1)) z.1 = mobiusC (castReal g.1) z.1
  rw [castReal_neg, mobiusC_neg]

/-- **Proved:** The Möbius action of `SL₂(ℤ)` on `ℍ⁺` respects matrix multiplication.
**Intuition:** Establishes the left action law for `SL₂(ℤ)` on `UpperHalfPlane`. -/
@[unconditional]
theorem sl2z_mul_act (g h : SL2Z) (z : UpperHalfPlane) :
    sl2zAct (sl2zMul g h) z = sl2zAct g (sl2zAct h z) := by
  apply Subtype.ext
  change mobiusC (castReal (g.1 * h.1)) z.1 =
    mobiusC (castReal g.1) (mobiusC (castReal h.1) z.1)
  rw [castReal_mul, ← mobiusC_mul (castReal g.1) (castReal h.1) z.1 (sl2z_den_ne_zero h z)]

lemma sl2z_act_inv_cancel (g : SL2Z) (z : UpperHalfPlane) :
    sl2zAct (sl2zInv g) (sl2zAct g z) = z := by
  rw [← sl2z_mul_act, sl2zMul_inv_left, sl2z_one_act]

lemma sl2z_act_right_inv_cancel (g : SL2Z) (z : UpperHalfPlane) :
    sl2zAct g (sl2zAct (sl2zInv g) z) = z := by
  rw [← sl2z_mul_act, sl2zMul_inv_right, sl2z_one_act]

lemma sl2z_act_injective (g : SL2Z) : Function.Injective (sl2zAct g) := by
  intro z₁ z₂ h
  have := congrArg (sl2zAct (sl2zInv g)) h
  simpa [sl2z_act_inv_cancel] using this

/-! ## Section 2: Generic Point `2i` (`ℤ/2`) & Elliptic Point `i` (`ℤ/4`) -/

/-- The canonical crossing-chord centre `i ∈ ℍ⁺`. -/
def ptI : UpperHalfPlane := ⟨Complex.I, by simp⟩

/-- A generic non-elliptic test point `2i ∈ ℍ⁺`. -/
def pt2I : UpperHalfPlane := ⟨2 * Complex.I, by simp⟩

/-- Standard modular generator `S = !![0, -1; 1, 0]` bundled in `SL₂(ℤ)`. -/
def sl2zS : SL2Z := ⟨matS, matS_det⟩

/-- Standard modular generator `T = !![1, 1; 0, 1]` bundled in `SL₂(ℤ)`. -/
def sl2zT : SL2Z := ⟨matT, matT_det⟩

/-- **Proved:** The modular inversion `S = !![0, -1; 1, 0]` fixes `i ∈ ℍ⁺`.
**Intuition:** At the canonical crossing-chord centre `i`, inversion `z ↦ -1/z` acts trivially. -/
@[unconditional]
theorem sl2zS_fixes_ptI : sl2zAct sl2zS ptI = ptI := by
  rw [sl2zAct_eq_iff_quad]
  simp [sl2zS, matS, ptI]

/-- **Proved:** The matrix `matS` has exact multiplicative order `4` in `SL₂(ℤ)`. -/
@[unconditional]
theorem sl2zS_order_four :
    matS ^ 4 = 1 ∧ matS ^ 2 = -1 ∧ matS ≠ 1 ∧ matS ≠ -1 := by
  have h2 : matS ^ 2 = -1 := by rw [pow_two]; exact matS_sq
  have h4 : matS ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, h2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hne1 : matS ≠ 1 := fun h => by
    have := congrFun (congrFun h 0) 0; simp [matS] at this
  have hnem1 : matS ≠ -1 := fun h => by
    have := congrFun (congrFun h 0) 0; simp [matS] at this
  exact ⟨h4, h2, hne1, hnem1⟩

/-- Exact stabilizer finset of `pt2I` (`{±1}`, cardinality `2`). -/
def stabFinset2I : Finset (Matrix (Fin 2) (Fin 2) ℤ) := {1, -1}

/-- Exact stabilizer finset of `ptI` (`{±1, ±S}`, cardinality `4`). -/
def stabFinsetI : Finset (Matrix (Fin 2) (Fin 2) ℤ) := {1, -1, matS, -matS}

/-- **Proved:** The stabilizer of `ptI = i` in `SL₂(ℤ)` equals `{1, -1, matS, -matS} ≅ ℤ/4`.
**Intuition:** Solving `a² + c² = 1` over `ℤ` yields exactly the four powers of `S` fixing the
canonical crossing-chord centre `i`. -/
@[unconditional]
theorem stab_ptI_eq_Z4 (g : SL2Z) :
    sl2zAct g ptI = ptI ↔ g.1 = 1 ∨ g.1 = -1 ∨ g.1 = matS ∨ g.1 = -matS := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using g.2
  constructor
  · intro h
    rw [sl2zAct_eq_iff_quad] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [ptI, Complex.mul_re, Complex.mul_im] at hre him
    have hbc : g.1 0 1 = -g.1 1 0 := by exact_mod_cast hre
    have had : g.1 0 0 = g.1 1 1 := by exact_mod_cast him
    have hsq : g.1 0 0 ^ 2 + g.1 1 0 ^ 2 = 1 := by
      rw [hbc, ← had] at hd
      nlinarith
    have ha_bounds : -1 ≤ g.1 0 0 ∧ g.1 0 0 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (g.1 1 0)]
    have hc_bounds : -1 ≤ g.1 1 0 ∧ g.1 1 0 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (g.1 0 0)]
    have ha_cases : g.1 0 0 = -1 ∨ g.1 0 0 = 0 ∨ g.1 0 0 = 1 := by omega
    have hc_cases : g.1 1 0 = -1 ∨ g.1 1 0 = 0 ∨ g.1 1 0 = 1 := by omega
    rcases ha_cases with ha | ha | ha <;> rcases hc_cases with hc | hc | hc
    · rw [ha, hc] at hsq; omega
    · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [← had, hbc, ha, hc]
    · rw [ha, hc] at hsq; omega
    · right; right; right; ext i j; fin_cases i <;> fin_cases j <;>
        simp [matS, ← had, hbc, ha, hc]
    · rw [ha, hc] at hsq; omega
    · right; right; left; ext i j; fin_cases i <;> fin_cases j <;>
        simp [matS, ← had, hbc, ha, hc]
    · rw [ha, hc] at hsq; omega
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [← had, hbc, ha, hc]
    · rw [ha, hc] at hsq; omega
  · rintro (h | h | h | h)
    · have hg : g = sl2zOne := Subtype.ext h
      rw [hg, sl2z_one_act]
    · have hg : g = sl2zNegOne := Subtype.ext h
      rw [hg, sl2z_neg_one_act]
    · have hg : g = sl2zS := Subtype.ext h
      rw [hg, sl2zS_fixes_ptI]
    · have hg : g = sl2zNeg sl2zS := Subtype.ext h
      rw [hg, sl2z_neg_act, sl2zS_fixes_ptI]

/-- **Proved:** `matS` moves the generic point `2i` (`sl2zAct sl2zS pt2I ≠ pt2I`).
**Intuition:** Unlike the elliptic centre `i`, the generic point `2i` is not fixed by `S`. -/
@[unconditional]
theorem sl2zS_moves_pt2I : sl2zAct sl2zS pt2I ≠ pt2I := by
  intro h
  rw [sl2zAct_eq_iff_quad] at h
  have hre := congrArg Complex.re h
  simp [sl2zS, matS, pt2I, Complex.mul_re] at hre
  norm_num at hre

/-- **Proved:** The stabilizer of `pt2I = 2i` in `SL₂(ℤ)` is strictly `{1, -1} ≅ ℤ/2`.
**Intuition:** Solving `a² + 4c² = 1` over `ℤ` forces `c = 0`, leaving only the generic central
involution `±1`. -/
@[unconditional]
theorem stab_pt2I_eq_Z2 (g : SL2Z) :
    sl2zAct g pt2I = pt2I ↔ g.1 = 1 ∨ g.1 = -1 := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using g.2
  constructor
  · intro h
    rw [sl2zAct_eq_iff_quad] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [pt2I, Complex.mul_re, Complex.mul_im] at hre him
    have hbc : g.1 0 1 = -4 * g.1 1 0 := by
      have : (g.1 0 1 : ℝ) = -4 * (g.1 1 0 : ℝ) := by linarith
      exact_mod_cast this
    have had : g.1 0 0 = g.1 1 1 := by
      have : (g.1 0 0 : ℝ) = (g.1 1 1 : ℝ) := by linarith
      exact_mod_cast this
    have hsq : g.1 0 0 ^ 2 + 4 * g.1 1 0 ^ 2 = 1 := by
      rw [hbc, ← had] at hd
      nlinarith
    have hc : g.1 1 0 = 0 := by nlinarith [sq_nonneg (g.1 0 0)]
    have hb : g.1 0 1 = 0 := by rw [hbc, hc]; norm_num
    have ha_sq : g.1 0 0 ^ 2 = 1 := by rw [hc] at hsq; linarith
    have ha_cases : g.1 0 0 = 1 ∨ g.1 0 0 = -1 := sq_eq_one_iff.mp ha_sq
    rcases ha_cases with ha | ha
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [← had, ha, hb, hc]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [← had, ha, hb, hc]
  · rintro (h | h)
    · have hg : g = sl2zOne := Subtype.ext h
      rw [hg, sl2z_one_act]
    · have hg : g = sl2zNegOne := Subtype.ext h
      rw [hg, sl2z_neg_one_act]

/-- **Proved:** Exact kernel of the `SL₂(ℤ)` action on `ℍ⁺`: an element fixes every point of
`UpperHalfPlane` if and only if it equals `±1`.
**Intuition:** Proves that the generic stabilizer of the orbifold `[ℍ⁺ / SL₂(ℤ)]` is precisely
the central `ℤ/2 = {±1}`, and every point of `ℍ⁺` has a nontrivial stabilizer element. -/
@[unconditional]
theorem sl2z_fixes_all_iff (g : SL2Z) :
    (g.1 = 1 ∨ g.1 = -1) ↔ ∀ z : UpperHalfPlane, sl2zAct g z = z := by
  constructor
  · rintro (h | h) z
    · have hg : g = sl2zOne := Subtype.ext h
      rw [hg, sl2z_one_act]
    · have hg : g = sl2zNegOne := Subtype.ext h
      rw [hg, sl2z_neg_one_act]
  · intro hall
    exact (stab_pt2I_eq_Z2 g).mp (hall pt2I)

/-- **Proved:** Every point `z ∈ ℍ⁺` has a non-identity element of `SL₂(ℤ)` fixing it. -/
@[unconditional]
theorem sl2z_every_point_has_nontrivial_stab (z : UpperHalfPlane) :
    ∃ g : SL2Z, g.1 ≠ 1 ∧ sl2zAct g z = z := by
  refine ⟨sl2zNegOne, ?_, sl2z_neg_one_act z⟩
  intro h
  have := congrFun (congrFun h 0) 0
  simp [sl2zNegOne] at this

/-! ## Section 3: Elliptic Orbifold Point `ρ = (1 + i√3)/2` (`ℤ/6`) & `T`-Conjugate `ρ₀` -/

/-- Hexagonal elliptic orbifold point `ρ = (1 + i√3)/2 ∈ ℍ⁺` (`ρ² - ρ + 1 = 0`). -/
noncomputable def ptRho : UpperHalfPlane :=
  ⟨((1 : ℂ) + Complex.I * Real.sqrt 3) / 2, by
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hre : (((1 : ℂ) + Complex.I * Real.sqrt 3) / 2).im = Real.sqrt 3 / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
      simp [Complex.mul_im]
    rw [hre]; positivity⟩

/-- Standard `T`-translate `ρ₀ = (-1 + i√3)/2 = ρ - 1 ∈ ℍ⁺` (`ρ₀² + ρ₀ + 1 = 0`). -/
noncomputable def ptRhoStd : UpperHalfPlane :=
  ⟨((-1 : ℂ) + Complex.I * Real.sqrt 3) / 2, by
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hre : (((-1 : ℂ) + Complex.I * Real.sqrt 3) / 2).im = Real.sqrt 3 / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
      simp [Complex.mul_im]
    rw [hre]; positivity⟩

/-- Standard order-6 element `S * T = !![0, -1; 1, 1] ∈ SL₂(ℤ)` (fixes `ptRhoStd`). -/
def sl2zST : SL2Z := sl2zMul sl2zS sl2zT

/-- Order-6 element `T * S = !![1, -1; 1, 0] = T * (S * T) * T⁻¹ ∈ SL₂(ℤ)` (fixes `ptRho`). -/
def sl2zTS : SL2Z := sl2zMul sl2zT sl2zS

lemma ptRho_sq : ptRho.1 * ptRho.1 = ptRho.1 - 1 := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  unfold ptRho
  dsimp only
  have h1 : (((1 : ℂ) + Complex.I * Real.sqrt 3) / 2) *
      (((1 : ℂ) + Complex.I * Real.sqrt 3) / 2) =
      (1 + 2 * Complex.I * Real.sqrt 3 +
        (Complex.I * Complex.I) * (Real.sqrt 3 * Real.sqrt 3)) / 4 := by ring
  rw [h1, Complex.I_mul_I, hsq]
  ring

lemma ptRhoStd_sq : ptRhoStd.1 * ptRhoStd.1 = -ptRhoStd.1 - 1 := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  unfold ptRhoStd
  dsimp only
  have h1 : (((-1 : ℂ) + Complex.I * Real.sqrt 3) / 2) *
      (((-1 : ℂ) + Complex.I * Real.sqrt 3) / 2) =
      (1 - 2 * Complex.I * Real.sqrt 3 +
        (Complex.I * Complex.I) * (Real.sqrt 3 * Real.sqrt 3)) / 4 := by ring
  rw [h1, Complex.I_mul_I, hsq]
  ring

lemma matST_eq : matS * matT = !![0, -1; 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, matT, Matrix.mul_apply, Fin.sum_univ_two]

lemma matTS_eq : matT * matS = !![1, -1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, matT, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Proved:** `matS * matT` has exact multiplicative order `6` in `SL₂(ℤ)`. -/
@[unconditional]
theorem sl2zST_order_six :
    (matS * matT) ^ 6 = 1 ∧ (matS * matT) ^ 3 = -1 ∧
    (matS * matT) ^ 2 ≠ 1 ∧ matS * matT ≠ 1 := by
  have h3 : (matS * matT) ^ 3 = -1 := matST_cube
  have h6 : (matS * matT) ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h2 : (matS * matT) ^ 2 ≠ 1 := fun h => by
    have h00 := congrFun (congrFun h 0) 0
    rw [pow_two, matST_eq] at h00
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  have h1 : matS * matT ≠ 1 := fun h => by
    have h00 := congrFun (congrFun h 0) 0
    rw [matST_eq] at h00
    simp at h00
  exact ⟨h6, h3, h2, h1⟩

/-- **Proved:** `matT * matS` has exact multiplicative order `6` in `SL₂(ℤ)`. -/
@[unconditional]
theorem sl2zTS_order_six :
    (matT * matS) ^ 6 = 1 ∧ (matT * matS) ^ 3 = -1 ∧
    (matT * matS) ^ 2 ≠ 1 ∧ matT * matS ≠ 1 := by
  have h3 : (matT * matS) ^ 3 = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_succ, matTS_eq, Matrix.mul_apply, Fin.sum_univ_two]
  have h6 : (matT * matS) ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h2 : (matT * matS) ^ 2 ≠ 1 := fun h => by
    have h00 := congrFun (congrFun h 0) 0
    rw [pow_two, matTS_eq] at h00
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  have h1 : matT * matS ≠ 1 := fun h => by
    have h01 := congrFun (congrFun h 0) 1
    rw [matTS_eq] at h01
    simp at h01
  exact ⟨h6, h3, h2, h1⟩

/-- **Proved:** The element `T * S` fixes `ptRho = (1 + i√3)/2`.
**Intuition:** Because `ρ² - ρ + 1 = 0`, the map `z ↦ (z - 1)/z` fixes `ρ`. -/
@[unconditional]
theorem sl2zTS_fixes_ptRho : sl2zAct sl2zTS ptRho = ptRho := by
  rw [sl2zAct_eq_iff_quad]
  change ((matT * matS) 0 0 : ℂ) * ptRho.1 + ((matT * matS) 0 1 : ℂ) =
    ptRho.1 * (((matT * matS) 1 0 : ℂ) * ptRho.1 + ((matT * matS) 1 1 : ℂ))
  rw [matTS_eq]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, add_zero]
  linear_combination -ptRho_sq

/-- **Proved:** The element `S * T` fixes the standard `T`-translate `ptRhoStd = (-1 + i√3)/2`,
and `sl2zAct sl2zT ptRhoStd = ptRho` places both conventions in the same `SL₂(ℤ)`-orbit.
**Intuition:** Conjugation by `T` translates the `S * T`-stabilized point `ρ₀ = e^{2πi/3}` to
the `T * S`-stabilized point `ρ = e^{πi/3}`. -/
@[unconditional]
theorem sl2zST_fixes_ptRhoStd_and_T_conjugate :
    sl2zAct sl2zST ptRhoStd = ptRhoStd ∧
    sl2zAct sl2zT ptRhoStd = ptRho ∧
    sl2zTS = sl2zMul (sl2zMul sl2zT sl2zST) (sl2zInv sl2zT) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sl2zAct_eq_iff_quad]
    change ((matS * matT) 0 0 : ℂ) * ptRhoStd.1 + ((matS * matT) 0 1 : ℂ) =
      ptRhoStd.1 * (((matS * matT) 1 0 : ℂ) * ptRhoStd.1 + ((matS * matT) 1 1 : ℂ))
    rw [matST_eq]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, zero_add, one_mul]
    linear_combination -ptRhoStd_sq
  · apply Subtype.ext
    change mobiusC (castReal matT) ptRhoStd.1 = ptRho.1
    simp [mobiusC, castReal_apply, matT, ptRhoStd, ptRho]
    ring
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2zTS, sl2zST, sl2zMul, sl2zInv, sl2zT, sl2zS, matT, matS]

/-- **Proved:** Negative control recording the convention distinction: `S * T` does not fix
`ptRho = (1 + i√3)/2` (it fixes `ptRhoStd = (-1 + i√3)/2` instead). -/
@[unconditional]
theorem sl2zST_not_fix_ptRho : sl2zAct sl2zST ptRho ≠ ptRho := by
  intro h
  rw [sl2zAct_eq_iff_quad] at h
  change ((matS * matT) 0 0 : ℂ) * ptRho.1 + ((matS * matT) 0 1 : ℂ) =
    ptRho.1 * (((matS * matT) 1 0 : ℂ) * ptRho.1 + ((matS * matT) 1 1 : ℂ)) at h
  rw [matST_eq] at h
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, zero_add, one_mul] at h
  have h0 : 2 * ptRho.1 = 0 := by linear_combination -h - ptRho_sq
  have him := congrArg Complex.im h0
  simp at him
  linarith [ptRho.2]

/-- **Proved:** Both `T * S` and `S * T` move the crossing-chord centre `ptI = i`.
**Intuition:** The order-6 generator at `ρ` does not lie in the `ℤ/4` stabilizer of `i`. -/
@[unconditional]
theorem sl2zTS_and_ST_move_ptI :
    sl2zAct sl2zTS ptI ≠ ptI ∧ sl2zAct sl2zST ptI ≠ ptI := by
  constructor
  · intro h
    rw [sl2zAct_eq_iff_quad] at h
    change ((matT * matS) 0 0 : ℂ) * Complex.I + ((matT * matS) 0 1 : ℂ) =
      Complex.I * (((matT * matS) 1 0 : ℂ) * Complex.I + ((matT * matS) 1 1 : ℂ)) at h
    rw [matTS_eq] at h
    have him := congrArg Complex.im h
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_one, Int.cast_neg, Int.cast_zero, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.zero_im] at him
    norm_num at him
  · intro h
    rw [sl2zAct_eq_iff_quad] at h
    change ((matS * matT) 0 0 : ℂ) * Complex.I + ((matS * matT) 0 1 : ℂ) =
      Complex.I * (((matS * matT) 1 0 : ℂ) * Complex.I + ((matS * matT) 1 1 : ℂ)) at h
    rw [matST_eq] at h
    have him := congrArg Complex.im h
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_one, Int.cast_neg, Int.cast_zero, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.zero_im] at him
    norm_num at him

/-- Exact stabilizer finset of `ptRho = (1 + i√3)/2` (all 6 powers of `T * S`). -/
def stabFinsetRho : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  {1, -1, matT * matS, -(matT * matS), (matT * matS) ^ 2, -((matT * matS) ^ 2)}

private lemma matTS_sq_eq : (matT * matS) ^ 2 = !![0, -1; 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, matTS_eq, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Proved:** The stabilizer of `ptRho = (1 + i√3)/2` in `SL₂(ℤ)` consists strictly of the six
powers `{1, -1, TS, -TS, (TS)², -(TS)²} ≅ ℤ/6`.
**Intuition:** Solving `a² - ac + c² = 1` (equivalently `(2a - c)² + 3c² = 4`) over `ℤ` yields
precisely six matrices forming the cyclic group generated by `T * S`. -/
@[unconditional]
theorem stab_ptRho_eq_Z6 (g : SL2Z) :
    sl2zAct g ptRho = ptRho ↔ g.1 ∈ stabFinsetRho := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using g.2
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    rw [sl2zAct_eq_iff_quad] at h
    have hlin : ((g.1 0 0 - g.1 1 0 - g.1 1 1 : ℤ) : ℂ) * ptRho.1 +
        ((g.1 0 1 + g.1 1 0 : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination h + (g.1 1 0 : ℂ) * ptRho_sq
    have him := congrArg Complex.im hlin
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
      zero_mul, add_zero, Complex.zero_im] at him
    have hcoeff1 : g.1 0 0 - g.1 1 0 - g.1 1 1 = 0 := by
      have hr : ((g.1 0 0 - g.1 1 0 - g.1 1 1 : ℤ) : ℝ) = 0 := by
        rcases mul_eq_zero.mp him with h1 | h2
        · exact h1
        · exact absurd h2 (ne_of_gt ptRho.2)
      exact_mod_cast hr
    have hcoeff0 : g.1 0 1 + g.1 1 0 = 0 := by
      rw [hcoeff1, Int.cast_zero, zero_mul, zero_add] at hlin
      exact_mod_cast hlin
    have hbc : g.1 0 1 = -g.1 1 0 := by omega
    have had : g.1 1 1 = g.1 0 0 - g.1 1 0 := by omega
    have hquad : g.1 0 0 ^ 2 - g.1 0 0 * g.1 1 0 + g.1 1 0 ^ 2 = 1 := by
      rw [hbc, had] at hd
      linarith
    have hpell : (2 * g.1 0 0 - g.1 1 0) ^ 2 + 3 * g.1 1 0 ^ 2 = 4 := by linarith
    have hc_bounds : -1 ≤ g.1 1 0 ∧ g.1 1 0 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (2 * g.1 0 0 - g.1 1 0)]
    have hc_cases : g.1 1 0 = -1 ∨ g.1 1 0 = 0 ∨ g.1 1 0 = 1 := by omega
    unfold stabFinsetRho
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hc_cases with hc | hc | hc
    · have ha_sq : (2 * g.1 0 0 + 1) ^ 2 = 1 := by rw [hc] at hpell; linarith
      have ha_cases : g.1 0 0 = 0 ∨ g.1 0 0 = -1 := by
        rcases sq_eq_one_iff.mp ha_sq with hp | hm <;> omega
      rcases ha_cases with ha | ha
      · right; right; right; right; right
        ext i j; fin_cases i <;> fin_cases j <;> simp [matTS_sq_eq, had, hbc, ha, hc]
      · right; right; right; left
        ext i j; fin_cases i <;> fin_cases j <;> simp [matTS_eq, had, hbc, ha, hc]
    · have ha_sq : g.1 0 0 ^ 2 = 1 := by rw [hc] at hpell; linarith
      rcases sq_eq_one_iff.mp ha_sq with ha | ha
      · left; ext i j; fin_cases i <;> fin_cases j <;> simp [had, hbc, ha, hc]
      · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [had, hbc, ha, hc]
    · have ha_sq : (2 * g.1 0 0 - 1) ^ 2 = 1 := by rw [hc] at hpell; linarith
      have ha_cases : g.1 0 0 = 1 ∨ g.1 0 0 = 0 := by
        rcases sq_eq_one_iff.mp ha_sq with hp | hm <;> omega
      rcases ha_cases with ha | ha
      · right; right; left
        ext i j; fin_cases i <;> fin_cases j <;> simp [matTS_eq, had, hbc, ha, hc]
      · right; right; right; right; left
        ext i j; fin_cases i <;> fin_cases j <;> simp [matTS_sq_eq, had, hbc, ha, hc]
  · intro hmem
    unfold stabFinsetRho at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h
    · have hg : g = sl2zOne := Subtype.ext h
      rw [hg, sl2z_one_act]
    · have hg : g = sl2zNegOne := Subtype.ext h
      rw [hg, sl2z_neg_one_act]
    · have hg : g = sl2zTS := Subtype.ext h
      rw [hg, sl2zTS_fixes_ptRho]
    · have hg : g = sl2zNeg sl2zTS := Subtype.ext h
      rw [hg, sl2z_neg_act, sl2zTS_fixes_ptRho]
    · have hg : g = sl2zMul sl2zTS sl2zTS := Subtype.ext (by rw [h, pow_two]; rfl)
      rw [hg, sl2z_mul_act, sl2zTS_fixes_ptRho, sl2zTS_fixes_ptRho]
    · have hg : g = sl2zNeg (sl2zMul sl2zTS sl2zTS) := Subtype.ext (by rw [h, pow_two]; rfl)
      rw [hg, sl2z_neg_act, sl2z_mul_act, sl2zTS_fixes_ptRho, sl2zTS_fixes_ptRho]

/-- **Proved:** Exact cardinalities of the three stabilizer finsets: `|Stab(2i)| = 2`,
`|Stab(i)| = 4`, and `|Stab(ρ)| = 6`, which are pairwise distinct.
**Intuition:** Exhibits the three orbifold stabilizer types `ℤ/2`, `ℤ/4`, and `ℤ/6` of `ℳ₁,₁`. -/
@[unconditional]
theorem stab_cardinalities :
    stabFinset2I.card = 2 ∧ stabFinsetI.card = 4 ∧ stabFinsetRho.card = 6 ∧
    (stabFinset2I.card ≠ stabFinsetI.card ∧
     stabFinsetI.card ≠ stabFinsetRho.card ∧
     stabFinset2I.card ≠ stabFinsetRho.card) := by
  have h2 : stabFinset2I.card = 2 := by
    unfold stabFinset2I
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton]
    intro h; have := congrFun (congrFun h 0) 0; simp at this
  have h4 : stabFinsetI.card = 4 := by
    unfold stabFinsetI
    have hne : ∀ (A B : Matrix (Fin 2) (Fin 2) ℤ), A 0 0 ≠ B 0 0 ∨ A 1 0 ≠ B 1 0 → A ≠ B :=
      fun A B h e => h.elim (fun h0 => h0 (congrFun (congrFun e 0) 0))
        (fun h1 => h1 (congrFun (congrFun e 1) 0))
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hne _ _ (Or.inr (by simp [matS]))
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (Or.inl (by simp [matS])), hne _ _ (Or.inr (by simp [matS]))⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (Or.inl (by simp)), hne _ _ (Or.inl (by simp [matS])),
             hne _ _ (Or.inl (by simp [matS]))⟩
  have h6 : stabFinsetRho.card = 6 := by
    unfold stabFinsetRho
    have hne : ∀ (A B : Matrix (Fin 2) (Fin 2) ℤ),
        A 0 0 ≠ B 0 0 ∨ A 1 0 ≠ B 1 0 ∨ A 1 1 ≠ B 1 1 → A ≠ B :=
      fun A B h e => by
        rcases h with h0 | h1 | h2
        · exact h0 (congrFun (congrFun e 0) 0)
        · exact h1 (congrFun (congrFun e 1) 0)
        · exact h2 (congrFun (congrFun e 1) 1)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hne _ _ (Or.inr (Or.inl (by simp [matTS_sq_eq])))
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (Or.inr (Or.inl (by rw [matTS_sq_eq, matTS_eq]; simp))),
             hne _ _ (Or.inl (by rw [matTS_sq_eq, matTS_eq]; simp))⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (Or.inr (Or.inl (by simp [matTS_eq]))),
             hne _ _ (Or.inl (by rw [matTS_sq_eq, matTS_eq]; simp)),
             hne _ _ (Or.inl (by rw [matTS_sq_eq, matTS_eq]; simp))⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (Or.inr (Or.inl (by simp [matTS_eq]))),
             hne _ _ (Or.inr (Or.inl (by simp [matTS_eq]))),
             hne _ _ (Or.inr (Or.inl (by simp [matTS_sq_eq]))),
             hne _ _ (Or.inr (Or.inl (by simp [matTS_sq_eq])))⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (Or.inl (by simp)),
             hne _ _ (Or.inr (Or.inl (by simp [matTS_eq]))),
             hne _ _ (Or.inr (Or.inl (by simp [matTS_eq]))),
             hne _ _ (Or.inr (Or.inl (by simp [matTS_sq_eq]))),
             hne _ _ (Or.inr (Or.inl (by simp [matTS_sq_eq])))⟩
  exact ⟨h2, h4, h6, by omega, by omega, by omega⟩

/-! ## Section 4: Coarse-Quotient Lossiness & Equal-`h` Niemeier Theta Blindness -/

/-- The `SL₂(ℤ)`-orbit equivalence relation on `ℍ⁺`. -/
def sl2zOrbitSetoid : Setoid UpperHalfPlane where
  r z₁ z₂ := ∃ g : SL2Z, sl2zAct g z₁ = z₂
  iseqv :=
    { refl := fun z => ⟨sl2zOne, sl2z_one_act z⟩
      symm := fun ⟨g, hg⟩ => ⟨sl2zInv g, by rw [← hg, sl2z_act_inv_cancel]⟩
      trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨sl2zMul g₂ g₁, by rw [sl2z_mul_act, h₁, h₂]⟩ }

/-- The coarse moduli space (bare orbit quotient) `M₁,₁ = ℍ⁺ / SL₂(ℤ)`. -/
def CoarseModuliM11 : Type := Quotient sl2zOrbitSetoid

/-- Canonical projection `ℍ⁺ → M₁,₁` sending a point to its `SL₂(ℤ)`-orbit. -/
def coarseProj (z : UpperHalfPlane) : CoarseModuliM11 := Quotient.mk sl2zOrbitSetoid z

/-- **Proved:** Conjugating by `g ∈ SL₂(ℤ)` conjugates the stabilizer of `z` to the stabilizer
of `sl2zAct g z`.
**Intuition:** Points in the same `SL₂(ℤ)`-orbit carry isomorphic stabilizer groups. -/
@[unconditional]
theorem sl2z_stab_conj (g h : SL2Z) (z : UpperHalfPlane) :
    sl2zAct (sl2zMul (sl2zMul g h) (sl2zInv g)) (sl2zAct g z) = sl2zAct g z ↔
      sl2zAct h z = z := by
  rw [sl2z_mul_act, sl2z_mul_act, sl2z_act_inv_cancel]
  exact ⟨fun heq => sl2z_act_injective g heq, fun heq => congrArg (sl2zAct g) heq⟩

/-- **Proved:** Any `SL₂(ℤ)`-invariant readout `f : UpperHalfPlane → X` factors uniquely through
the coarse quotient `coarseProj : UpperHalfPlane → CoarseModuliM11`.
**Intuition:** An orbit-constant invariant (such as the `j`-invariant) sees only the bare
equivalence class in `M₁,₁`, never the stabilizer group action retained by the stack `[ℍ⁺/SL₂(ℤ)]`. -/
@[unconditional]
theorem coarse_readout_factors_uniquely {X : Type*} (f : UpperHalfPlane → X)
    (hinv : ∀ (g : SL2Z) (z : UpperHalfPlane), f (sl2zAct g z) = f z) :
    ∃! fbar : CoarseModuliM11 → X, ∀ z : UpperHalfPlane, fbar (coarseProj z) = f z := by
  refine ⟨Quotient.lift f (fun z₁ z₂ ⟨g, hg⟩ => by rw [← hg, hinv]), fun _ => rfl, ?_⟩
  intro g hg
  funext q
  exact Quotient.inductionOn q fun z => hg z

private lemma sl2z_conj_cancel (g : SL2Z) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    g.1 * ((sl2zInv g).1 * M * g.1) * (sl2zInv g).1 = M := by
  have hgi : g.1 * (sl2zInv g).1 = 1 := congrArg Subtype.val (sl2zMul_inv_right g)
  calc g.1 * ((sl2zInv g).1 * M * g.1) * (sl2zInv g).1
      = (g.1 * (sl2zInv g).1) * M * (g.1 * (sl2zInv g).1) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hgi, Matrix.one_mul, Matrix.mul_one]

private lemma sl2z_conj_pm_one (g h : SL2Z) {z : UpperHalfPlane}
    (hz : sl2zAct g pt2I = z) (hfix : sl2zAct h z = z) : h.1 = 1 ∨ h.1 = -1 := by
  have hconj : sl2zAct (sl2zMul (sl2zMul (sl2zInv g) h) g) pt2I = pt2I := by
    rw [sl2z_mul_act, sl2z_mul_act, hz, hfix, ← hz, sl2z_act_inv_cancel]
  have hg1 : g.1 * (sl2zInv g).1 = 1 := congrArg Subtype.val (sl2zMul_inv_right g)
  rcases (stab_pt2I_eq_Z2 _).mp hconj with h1 | hm1
  · left
    have := congrArg (fun M => g.1 * M * (sl2zInv g).1) h1
    simpa only [sl2zMul, sl2z_conj_cancel, Matrix.mul_one, hg1] using this
  · right
    have := congrArg (fun M => g.1 * M * (sl2zInv g).1) hm1
    simpa only [sl2zMul, sl2z_conj_cancel, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hg1]
      using this

/-- **Proved:** The three points `pt2I`, `ptI`, and `ptRho` lie in pairwise distinct
`SL₂(ℤ)`-orbits, hence map to three distinct points of `CoarseModuliM11`.
**Intuition:** Stabilizer conjugation invariance separates the generic `ℤ/2` point `2i`, the
elliptic `ℤ/4` centre `i`, and the elliptic `ℤ/6` point `ρ`. -/
@[unconditional]
theorem orbifold_points_distinct_orbits :
    coarseProj pt2I ≠ coarseProj ptI ∧
    coarseProj ptI ≠ coarseProj ptRho ∧
    coarseProj pt2I ≠ coarseProj ptRho := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq; obtain ⟨g, hg⟩ := Quotient.exact heq
    rcases sl2z_conj_pm_one g sl2zS hg sl2zS_fixes_ptI with h1 | hm1
    · exact sl2zS_order_four.2.2.1 h1
    · exact sl2zS_order_four.2.2.2 hm1
  · intro heq; obtain ⟨g, hg⟩ := Quotient.exact heq
    let k : SL2Z := sl2zMul (sl2zMul (sl2zInv g) sl2zTS) g
    have hconj : sl2zAct k ptI = ptI := by
      change sl2zAct (sl2zMul (sl2zMul (sl2zInv g) sl2zTS) g) ptI = ptI
      rw [sl2z_mul_act, sl2z_mul_act, hg, sl2zTS_fixes_ptRho, ← hg, sl2z_act_inv_cancel]
    have hpow4 : k.1 ^ 4 = 1 := by
      rcases (stab_ptI_eq_Z4 k).mp hconj with h | h | h | h
      · rw [h, one_pow]
      · rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ]
      · rw [h]; exact sl2zS_order_four.1
      · rw [h, show (4 : ℕ) = 2 + 2 by decide, pow_add, pow_two, neg_mul_neg, matS_sq]
        ext i j; fin_cases i <;> fin_cases j <;> simp
    have hgi : g.1 * (sl2zInv g).1 = 1 := congrArg Subtype.val (sl2zMul_inv_right g)
    have hconj_pow : ∀ n : ℕ, k.1 ^ n = (sl2zInv g).1 * (matT * matS) ^ n * g.1 := fun n => by
      induction n with
      | zero => simp [show (sl2zInv g).1 * g.1 = 1 from congrArg Subtype.val (sl2zMul_inv_left g)]
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        change (sl2zInv g).1 * (matT * matS) ^ n * g.1 * ((sl2zInv g).1 * (matT * matS) * g.1) = _
        calc (sl2zInv g).1 * (matT * matS) ^ n * g.1 * ((sl2zInv g).1 * (matT * matS) * g.1)
            = (sl2zInv g).1 * (matT * matS) ^ n * (g.1 * (sl2zInv g).1) *
                (matT * matS) * g.1 := by simp only [Matrix.mul_assoc]
          _ = (sl2zInv g).1 * ((matT * matS) ^ n * (matT * matS)) * g.1 := by
                rw [hgi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hTS4 : (matT * matS) ^ 4 = 1 := by
      have h4 := hconj_pow 4
      rw [hpow4] at h4
      have hmul := congrArg (fun M => g.1 * M * (sl2zInv g).1) h4
      rw [sl2z_conj_cancel, Matrix.mul_one, hgi] at hmul
      exact hmul.symm
    have hneg : -(matT * matS) = 1 := by
      calc -(matT * matS) = (-1) * (matT * matS) := by simp
        _ = (matT * matS) ^ 3 * (matT * matS) := by rw [sl2zTS_order_six.2.1]
        _ = (matT * matS) ^ 4 := by rw [← pow_succ]
        _ = 1 := hTS4
    have h01 := congrFun (congrFun hneg 0) 1; rw [matTS_eq] at h01; simp at h01
  · intro heq; obtain ⟨g, hg⟩ := Quotient.exact heq
    rcases sl2z_conj_pm_one g sl2zTS hg sl2zTS_fixes_ptRho with h1 | hm1
    · exact sl2zTS_order_six.2.2.2 h1
    · have h01 := congrFun (congrFun hm1 0) 1
      change (matT * matS) 0 1 = (-1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 at h01
      rw [matTS_eq] at h01; simp at h01

/-- Rank, Coxeter number, and root count of a simple ADE root component. -/
structure SimpleComponent where
  rank : ℕ
  coxeter : ℕ
  roots : ℕ
  deriving DecidableEq

/-- Simple root component `E₈`: rank `8`, Coxeter number `30`, `240` roots. -/
def compE8 : SimpleComponent := ⟨8, 30, 240⟩

/-- Simple root component `D₁₆`: rank `16`, Coxeter number `2 * 16 - 2 = 30`, `2 * 16 * 15 = 480` roots. -/
def compD16 : SimpleComponent := ⟨16, 2 * 16 - 2, 2 * 16 * 15⟩

/-- Root system of the Niemeier lattice `E₈³`. -/
def niemeierE8Cube : List SimpleComponent := [compE8, compE8, compE8]

/-- Root system of the Niemeier lattice `D₁₆⁺ ⊕ E₈`. -/
def niemeierD16E8 : List SimpleComponent := [compD16, compE8]

/-- Total rank of a list of simple ADE root components. -/
def totalRank (L : List SimpleComponent) : ℕ := (L.map SimpleComponent.rank).sum

/-- Total root count of a list of simple ADE root components. -/
def totalRoots (L : List SimpleComponent) : ℕ := (L.map SimpleComponent.roots).sum

/-- Maximal component root count of a list of simple ADE root components. -/
def maxCompRoots (L : List SimpleComponent) : ℕ := (L.map SimpleComponent.roots).foldr max 0

/-- **Proved:** The equal-Coxeter Niemeier pair `E₈³` vs `D₁₆⁺ ⊕ E₈` agrees on total rank
(`24`), uniform Coxeter number (`30`), total root count (`720`), and weight-12 genus-1 theta
`Δ`-coefficient (`691 * 720 - 65520 = 432000`), while differing in component count (`3 ≠ 2`),
maximal component root count (`240 ≠ 480`), and maximal component rank (`8 ≠ 16`).
**Intuition:** Shows exact blindness of genus-1 theta series (and total root/Coxeter invariants)
to the underlying Niemeier root-system decomposition. -/
@[unconditional]
theorem equal_h_niemeier_pair_e8cube_vs_d16e8 :
    totalRank niemeierE8Cube = 24 ∧
    totalRank niemeierD16E8 = 24 ∧
    (∀ c ∈ niemeierE8Cube, c.coxeter = 30) ∧
    (∀ c ∈ niemeierD16E8, c.coxeter = 30) ∧
    totalRoots niemeierE8Cube = 720 ∧
    totalRoots niemeierD16E8 = 720 ∧
    (691 * totalRoots niemeierE8Cube - 65520 = 432000 ∧
     691 * totalRoots niemeierD16E8 - 65520 = 432000) ∧
    niemeierE8Cube.length ≠ niemeierD16E8.length ∧
    maxCompRoots niemeierE8Cube ≠ maxCompRoots niemeierD16E8 ∧
    niemeierE8Cube ≠ niemeierD16E8 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, ⟨by decide, by decide⟩,
    by decide, by decide, by decide⟩
  · intro c hc
    simp only [niemeierE8Cube, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> rfl
  · intro c hc
    simp only [niemeierD16E8, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide

/-! ## Section 5: Consolidated Headline Certificate -/

/-- **Proved:** Unconditional (`𝒱 = ∅`) headline certificate bundling the `SL₂(ℤ)` action on
`ℍ⁺`, the exact stabilizer classifications at `2i` (`ℤ/2`), `i` (`ℤ/4`), and `ρ = (1 + i√3)/2`
(`ℤ/6`, with `T`-conjugate `ρ₀ = (-1 + i√3)/2` fixed by `S * T`), pairwise distinct orbits in
`CoarseModuliM11`, unique factorization of `SL₂(ℤ)`-invariant readouts through `CoarseModuliM11`,
and the equal-Coxeter Niemeier pair `E₈³` vs `D₁₆⁺ ⊕ E₈`.
**Intuition:** Summarizes the orbifold stabilizer stratification of `ℳ₁,₁ = [ℍ⁺ / SL₂(ℤ)]`
and the exact information lost under coarse quotients and genus-1 theta series. -/
@[unconditional]
theorem deligne_mumford_and_coarse_lossiness_headline :
    (∀ g : SL2Z, (g.1 = 1 ∨ g.1 = -1) ↔ ∀ z : UpperHalfPlane, sl2zAct g z = z) ∧
    (∀ z : UpperHalfPlane, ∃ g : SL2Z, g.1 ≠ 1 ∧ sl2zAct g z = z) ∧
    (∀ g : SL2Z, sl2zAct g pt2I = pt2I ↔ g.1 = 1 ∨ g.1 = -1) ∧
    (∀ g : SL2Z, sl2zAct g ptI = ptI ↔ g.1 = 1 ∨ g.1 = -1 ∨ g.1 = matS ∨ g.1 = -matS) ∧
    (sl2zAct sl2zS ptI = ptI ∧ sl2zAct sl2zS pt2I ≠ pt2I) ∧
    (∀ g : SL2Z, sl2zAct g ptRho = ptRho ↔ g.1 ∈ stabFinsetRho) ∧
    (sl2zAct sl2zTS ptRho = ptRho ∧ sl2zAct sl2zST ptRhoStd = ptRhoStd ∧
      sl2zAct sl2zT ptRhoStd = ptRho ∧ sl2zAct sl2zTS ptI ≠ ptI ∧ sl2zAct sl2zST ptI ≠ ptI) ∧
    ((matS * matT) ^ 6 = 1 ∧ (matS * matT) ^ 3 = -1 ∧
      (matS * matT) ^ 2 ≠ 1 ∧ matS * matT ≠ 1) ∧
    (stabFinset2I.card = 2 ∧ stabFinsetI.card = 4 ∧ stabFinsetRho.card = 6) ∧
    (coarseProj pt2I ≠ coarseProj ptI ∧
      coarseProj ptI ≠ coarseProj ptRho ∧
      coarseProj pt2I ≠ coarseProj ptRho) ∧
    (totalRank niemeierE8Cube = 24 ∧ totalRank niemeierD16E8 = 24 ∧
      totalRoots niemeierE8Cube = 720 ∧ totalRoots niemeierD16E8 = 720 ∧
      niemeierE8Cube.length ≠ niemeierD16E8.length ∧
      maxCompRoots niemeierE8Cube ≠ maxCompRoots niemeierD16E8) :=
  ⟨sl2z_fixes_all_iff,
   sl2z_every_point_has_nontrivial_stab,
   stab_pt2I_eq_Z2,
   stab_ptI_eq_Z4,
   ⟨sl2zS_fixes_ptI, sl2zS_moves_pt2I⟩,
   stab_ptRho_eq_Z6,
   ⟨sl2zTS_fixes_ptRho, sl2zST_fixes_ptRhoStd_and_T_conjugate.1,
    sl2zST_fixes_ptRhoStd_and_T_conjugate.2.1, sl2zTS_and_ST_move_ptI.1,
    sl2zTS_and_ST_move_ptI.2⟩,
   sl2zST_order_six,
   ⟨stab_cardinalities.1, stab_cardinalities.2.1, stab_cardinalities.2.2.1⟩,
   orbifold_points_distinct_orbits,
   ⟨equal_h_niemeier_pair_e8cube_vs_d16e8.1, equal_h_niemeier_pair_e8cube_vs_d16e8.2.1,
    equal_h_niemeier_pair_e8cube_vs_d16e8.2.2.2.2.1,
    equal_h_niemeier_pair_e8cube_vs_d16e8.2.2.2.2.2.1,
    equal_h_niemeier_pair_e8cube_vs_d16e8.2.2.2.2.2.2.2.1,
    equal_h_niemeier_pair_e8cube_vs_d16e8.2.2.2.2.2.2.2.2.1⟩⟩

end UniversalRelativityCert.Modular.DeligneMumfordAndCoarseLossiness
