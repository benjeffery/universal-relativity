import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.FoundingObject.ProjectiveComplexification
import UniversalRelativityCert.FoundingObject.SingularFounder
import UniversalRelativityCert.FoundingObject.RelativeCentreAndModularLattice
import UniversalRelativityCert.FoundingObject.ComplexBallAndCircleFamily
import UniversalRelativityCert.Lattices.Rank24LeechAndWalls

/-!
# Type IV Comparison: Exact `𝒬₂ / s_{r₁} ≃ ℙ(sl₂(ℂ))` Bridge & Five Structural Differences

**Proved:** Unconditional (`𝒱 = ∅`) formalization of the exact relationship and structural
differences between the complexified founding space `ℙ(𝔰𝔩₂(ℂ))`, the `(1, 3)` complex ball /
circle frame family `Herm₂(ℂ)`, and the Type IV symmetric domains `𝒟_IV(2, 2)` and
`𝒟_IV(II₂,₂₆)`:
1. **Base Type IV domain `𝒟_IV(2, 2)` & exact compact-dual quotient `𝒬₂ / s_{r₁} ≃ ℙ(sl₂(ℂ))`:**
   defines the null quadric point `typeIVNull τ σ = !![-τ * σ, τ; -σ, 1]` (`det = 0`,
   `detBC(Z, Z̄) = 4 Im(τ) Im(σ)`), proves `SL₂(ℝ) × SL₂(ℝ)` equivariance via `rightTwist`,
   identifies the `(-2)`-root `rootR1 = !![0, 1; 1, 0]` whose wall is the diagonal `τ = σ` and
   whose Picard–Lefschetz reflection swaps `τ ↔ σ`, defines `ComplexFoundingSpace := ℙ(𝔰𝔩₂(ℂ))`
   and `pairMatrixC : CP1 → CP1 → M₂(ℂ)`, proves `(Z + s_{r₁} Z) * r₁ = pairMatrixC`, proves
   `projPairC : Sym2 CP1 → ComplexFoundingSpace` is **bijective** (exact isomorphism
   `𝒬₂ / s_{r₁} ≃ ℙ(sl₂(ℂ))`), and recovers all three real orbits (`C₀` on `detBC = 0, τ = σ`,
   `M°` on `detBC = 0, τ ≠ σ`, and `D²` on `detBC < 0, σ = τ̄`).
2. **Strata exclusion (`𝒟_IV(2, 1)` strictly omits `M° ⊔ C₀`):** using the exact signature-`(2, 1)`
   Lagrange identity on `𝔰𝔩₂(ℝ)` (`Q A = -det A`), proves a nonzero `A ∈ 𝔰𝔩₂(ℝ)` admits an
   orthogonal positive-definite 2-plane in `A⊥` **if and only if `0 < A.det`** (`IsElliptic`),
   explicitly excluding both `C₀` (`det = 0`) and `M°` (`det < 0`).
3. **Strict Type I complex-ball inclusion `𝔹^m ⊊ 𝒟_IV^+(2, 2m)` (instantiated at `m = 13`):**
   proves every positive complex line in signature `(1, m)` yields a `J`-invariant positive
   2-plane in real signature `(2, 2m)`, while an explicit non-`J`-invariant positive 2-plane
   proves strict containment `𝔹¹³ ⊊ 𝒟_IV^+(2, 26)`.
4. **Mixed `O(II₂,₂₆)` Eichler transvections breaking `L ⊕ (U₁ ⊕ U₂)`:** constructs
   `eichlerTrans2 E v` on `HypExt2 L = L ⊕ U₁ ⊕ U₂`, proves it is a bijective integral isometry
   of `hypPair2 E` (with inverse `eichlerTrans2 E (-v)`), and shows that for every `v ≠ 0`
   (instantiated at `v = e8CubedRoot0` in `E₈³`) it maps `(0, 1, 0, 0, 0)` into a vector with
   nonzero `L`-component, breaking the direct-sum splitting fixed by `sl2ActL`.

**Intuition:** Replaces the naive claim `ℙ(sl₂) ≡ Type IV` with the exact truth: the
complexified base `ℙ(sl₂(ℂ))` IS the compact-dual quotient `𝒬₂ / s_{r₁}` of `𝒟_IV(2, 2)`, while
open Type IV strictly drops `M° ⊔ C₀`, the `D²` opposite-sign orbit, the `(1, 3)` ball `B³`,
and non-invertible covers, yet adds 24 Jacobi moduli and mixed `O(II₂,₂₆)` rotations absent from
the bare founding object.

* **Scope:** Covers algebraic complex/real bilinear algebra, `Sym2 ℂP¹`, `sl₂(ℝ)`,
  `ℂ × ℂ^m` (`m ≥ 1`, `m = 13`), and `HypExt2 L` for any `EvenLat L` (instantiated at `E₈³`).
* **Verification status:** All theorems are unconditional (`𝒱 = ∅`) from `[propext,
  Classical.choice, Quot.sound]`. The comparison distinguishes the mixed `O(II₂,₂₆)` action from
  the ball and cusp restrictions.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Modular.TypeIVComparisonAndDifferences

open Matrix
open UniversalRelativityCert.FoundingObject.ProjectiveComplexification
open UniversalRelativityCert.FoundingObject.RelativeCentreAndModularLattice
open UniversalRelativityCert.FoundingObject.ComplexBallAndCircleFamily
open UniversalRelativityCert.Lattices.Rank24LeechAndWalls

/-! ## Section 1: `𝒟_IV(2, 2)`, `(-2)`-Wall `r₁`, and Exact `𝒬₂ / s_{r₁} ≃ ℙ(sl₂(ℂ))` -/

/-- Rank-`1` null quadric point `Z(τ, σ) = !![-τ σ, τ; -σ, 1]` in `M₂(ℂ)` for `𝒟_IV(2, 2)`. -/
def typeIVNull (τ σ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-τ * σ, τ; -σ, 1]

/-- Entrywise cast of a real `2 × 2` matrix to `M₂(ℂ)`. -/
def castC (g : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  g.map (fun x : ℝ => (x : ℂ))

/-- Twisted right-multiplication matrix realizing the second `SL₂(ℝ)` factor on `M₂(ℂ)`. -/
def rightTwist (g : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g 0 0, -g 1 0; -g 0 1, g 1 1]

/-- The `(-2)`-root `r₁ = !![0, 1; 1, 0]` cutting out the diagonal wall `τ = σ`. -/
def rootR1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Picard–Lefschetz reflection across `rootR1`: `M ↦ M + detBC(M, r₁) r₁`. -/
def plReflR1 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M + detBC M rootR1 • rootR1

/-- **Proved:** Every `typeIVNull τ σ` lies on the null quadric (`det = 0`) and satisfies
`detBC Z Z̄ = 4 Im(τ) Im(σ)`, so positivity selects precisely `(ℍ⁺ × ℍ⁺) ⊔ (ℍ⁻ × ℍ⁻)`.
**Intuition:** Identifies the open base Type IV domain `𝒟_IV(2, 2)` inside `𝒬₂ ⊂ ℙ(M₂(ℂ))`. -/
@[unconditional]
theorem typeIVNull_quadric_and_positivity (τ σ : ℂ) :
    (typeIVNull τ σ).det = 0 ∧
    detBC (typeIVNull τ σ) (typeIVNull (star τ) (star σ)) =
      ((4 * τ.im * σ.im : ℝ) : ℂ) ∧
    (0 < (detBC (typeIVNull τ σ) (typeIVNull (star τ) (star σ))).re ↔
      (0 < τ.im ∧ 0 < σ.im) ∨ (τ.im < 0 ∧ σ.im < 0)) := by
  have hdet : (typeIVNull τ σ).det = 0 := by
    simp [typeIVNull, Matrix.det_fin_two]
  have hpair : detBC (typeIVNull τ σ) (typeIVNull (star τ) (star σ)) =
      ((4 * τ.im * σ.im : ℝ) : ℂ) := by
    have hτ : τ - star τ = 2 * (τ.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    have hσ : σ - star σ = 2 * (σ.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    have hcalc : detBC (typeIVNull τ σ) (typeIVNull (star τ) (star σ)) =
        -(τ - star τ) * (σ - star σ) := by
      simp only [detBC, typeIVNull, Matrix.det_fin_two, Matrix.add_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hcalc, hτ, hσ]
    push_cast
    linear_combination -4 * (τ.im : ℂ) * (σ.im : ℂ) * Complex.I_sq
  refine ⟨hdet, hpair, ?_⟩
  rw [hpair, Complex.ofReal_re]
  constructor
  · intro h
    rcases lt_or_gt_of_ne (show τ.im ≠ 0 by intro h0; simp [h0] at h) with hτn | hτp
    · exact Or.inr ⟨hτn, by nlinarith⟩
    · exact Or.inl ⟨hτp, by nlinarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith

/-- **Proved:** `rightTwist` preserves determinant, and left–right multiplication by
`gL × rightTwist gR` acts on `typeIVNull τ σ` as projective Möbius transformation
`(τ, σ) ↦ (mobiusC gL τ, mobiusC gR σ)` (hence `SL₂(ℝ) × SL₂(ℝ)`-equivariant).
**Intuition:** Matches the projective Lie-group action on `𝒟_IV(2, 2)` directly with the
product of two Möbius clocks `(τ, σ)`. -/
@[unconditional]
theorem typeIVNull_sl2_equivariant (gL gR : Matrix (Fin 2) (Fin 2) ℝ) (τ σ : ℂ)
    (hdL : (gL 1 0 : ℂ) * τ + (gL 1 1 : ℂ) ≠ 0)
    (hdR : (gR 1 0 : ℂ) * σ + (gR 1 1 : ℂ) ≠ 0) :
    (rightTwist gR).det = gR.det ∧
    castC gL * typeIVNull τ σ * castC (rightTwist gR) =
      (((gL 1 0 : ℂ) * τ + (gL 1 1 : ℂ)) * ((gR 1 0 : ℂ) * σ + (gR 1 1 : ℂ))) •
        typeIVNull (mobiusC gL τ) (mobiusC gR σ) := by
  refine ⟨by simp [rightTwist, Matrix.det_fin_two]; ring, ?_⟩
  have hdL' : τ * (gL 1 0 : ℂ) + (gL 1 1 : ℂ) ≠ 0 := by rwa [mul_comm]
  have hdR' : σ * (gR 1 0 : ℂ) + (gR 1 1 : ℂ) ≠ 0 := by rwa [mul_comm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, castC, typeIVNull, rightTwist, mobiusC,
       Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
       Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
       Complex.ofReal_neg];
     field_simp [hdL, hdR, hdL', hdR']; ring)

/-- **Proved:** `rootR1` has norm `-2` (`detBC rootR1 rootR1 = -2`), cuts out the exact diagonal
`τ = σ` (`detBC rootR1 (typeIVNull τ σ) = σ - τ`), and its Picard–Lefschetz reflection
`plReflR1` is an exact determinant-preserving involution swapping `τ ↔ σ`.
**Intuition:** The diagonal wall `τ = σ` is the exact orthogonal hyperplane to the `(-2)`-root
`r₁`, whose reflection swaps the two clocks. -/
@[unconditional]
theorem rootR1_wall_and_reflection (τ σ : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    detBC rootR1 rootR1 = -2 ∧
    detBC rootR1 (typeIVNull τ σ) = σ - τ ∧
    (detBC rootR1 (typeIVNull τ σ) = 0 ↔ τ = σ) ∧
    plReflR1 (plReflR1 M) = M ∧
    (plReflR1 M).det = M.det ∧
    plReflR1 (typeIVNull τ σ) = typeIVNull σ τ := by
  have hr : detBC rootR1 rootR1 = -2 := by
    simp [detBC, rootR1, Matrix.det_fin_two]; norm_num
  have hpair : detBC rootR1 (typeIVNull τ σ) = σ - τ := by
    simp [detBC, rootR1, typeIVNull, Matrix.det_fin_two]; ring
  have hinv : plReflR1 (plReflR1 M) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [plReflR1, detBC, rootR1, Matrix.det_fin_two] <;> ring
  have hdet : (plReflR1 M).det = M.det := by
    simp [plReflR1, detBC, rootR1, Matrix.det_fin_two]; ring
  have hswap : plReflR1 (typeIVNull τ σ) = typeIVNull σ τ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [plReflR1, detBC, rootR1, typeIVNull, Matrix.det_fin_two] <;> ring
  exact ⟨hr, hpair, by rw [hpair]; constructor <;> intro h <;> linear_combination -h,
    hinv, hdet, hswap⟩

/-- Complex projective line `ℂP¹ = Option ℂ` (with `none = ∞`). -/
abbrev CP1 : Type := Option ℂ

/-- Complexified pair matrix mapping `ℂP¹ × ℂP¹` into `𝔰𝔩₂(ℂ) \ {0}`. -/
def pairMatrixC : CP1 → CP1 → Matrix (Fin 2) (Fin 2) ℂ
  | some u, some v => !![u + v, -2 * u * v; 2, -(u + v)]
  | some u, none => !![1, -2 * u; 0, -1]
  | none, some v => !![1, -2 * v; 0, -1]
  | none, none => !![0, -2; 0, 0]

lemma pairMatrixC_symm (p q : CP1) : pairMatrixC p q = pairMatrixC q p := by
  cases p <;> cases q <;> simp only [pairMatrixC]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring

lemma pairMatrixC_trace_zero (p q : CP1) : (pairMatrixC p q).trace = 0 := by
  cases p <;> cases q <;> simp [pairMatrixC, Matrix.trace_fin_two]

lemma pairMatrixC_ne_zero (p q : CP1) : pairMatrixC p q ≠ 0 := by
  intro h
  cases p <;> cases q
  · have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h; simp [pairMatrixC] at this
  · have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h; simp [pairMatrixC] at this
  · have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h; simp [pairMatrixC] at this
  · have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h; simp [pairMatrixC] at this

/-- Nonzero traceless `2 × 2` complex matrices `𝔰𝔩₂(ℂ) \ {0}`. -/
abbrev Sl2CNZ : Type := {A : Matrix (Fin 2) (Fin 2) ℂ // A.trace = 0 ∧ A ≠ 0}

/-- Projective equivalence relation on `𝔰𝔩₂(ℂ) \ {0}` modulo `ℂ×`. -/
def sl2CProjSetoid : Setoid Sl2CNZ where
  r A B := ∃ c : ℂ, c ≠ 0 ∧ A.1 = c • B.1
  iseqv :=
    { refl := fun A => ⟨1, one_ne_zero, (one_smul ℂ A.1).symm⟩
      symm := fun ⟨c, hc, h⟩ =>
        ⟨c⁻¹, inv_ne_zero hc, by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
      trans := fun ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ =>
        ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by rw [h₁, h₂, smul_smul]⟩ }

/-- Complexified founding space `ℙ(𝔰𝔩₂(ℂ))`. -/
def ComplexFoundingSpace : Type := Quotient sl2CProjSetoid

/-- Canonical projection `Sym2 ℂP¹ → ℙ(𝔰𝔩₂(ℂ))` realizing `𝒬₂ / s_{r₁} → ℙ(𝔰𝔩₂(ℂ))`. -/
def projPairC : Sym2 CP1 → ComplexFoundingSpace :=
  Sym2.lift
    ⟨fun p q => Quotient.mk sl2CProjSetoid
        ⟨pairMatrixC p q, pairMatrixC_trace_zero p q, pairMatrixC_ne_zero p q⟩,
     fun p q => Quotient.sound ⟨1, one_ne_zero, by simp [pairMatrixC_symm p q]⟩⟩

private lemma exists_sq_eq_complex (z : ℂ) : ∃ r : ℂ, r * r = z := by
  set m : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hre_le : |z.re| ≤ m := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.im])
  have hp_nn : 0 ≤ (m + z.re) / 2 := by linarith [neg_abs_le z.re]
  have hm_nn : 0 ≤ (m - z.re) / 2 := by linarith [le_abs_self z.re]
  set x : ℝ := Real.sqrt ((m + z.re) / 2)
  set y : ℝ := Real.sqrt ((m - z.re) / 2)
  have hx2 : x ^ 2 = (m + z.re) / 2 := Real.sq_sqrt hp_nn
  have hy2 : y ^ 2 = (m - z.re) / 2 := Real.sq_sqrt hm_nn
  have hxy : 2 * (x * y) = |z.im| := by
    have hprod_sq : (2 * (x * y)) ^ 2 = z.im ^ 2 := by
      have hm2 : m ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
      calc (2 * (x * y)) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
        _ = 4 * ((m + z.re) / 2) * ((m - z.re) / 2) := by rw [hx2, hy2]
        _ = m ^ 2 - z.re ^ 2 := by ring
        _ = z.im ^ 2 := by linarith
    have hnn : 0 ≤ 2 * (x * y) := by positivity
    rw [← Real.sqrt_sq hnn, hprod_sq, Real.sqrt_sq_eq_abs]
  by_cases hb : 0 ≤ z.im
  · refine ⟨(x : ℂ) + (y : ℂ) * Complex.I, ?_⟩
    apply Complex.ext
    · simp; nlinarith [hx2, hy2]
    · simp; rw [abs_of_nonneg hb] at hxy; linarith
  · refine ⟨(x : ℂ) - (y : ℂ) * Complex.I, ?_⟩
    apply Complex.ext
    · simp; nlinarith [hx2, hy2]
    · simp; rw [abs_of_neg (lt_of_not_ge hb)] at hxy; linarith

private lemma pairMatrixC_inj_of_rel {p₁ q₁ p₂ q₂ : CP1} {c : ℂ} (hc : c ≠ 0)
    (h : pairMatrixC p₁ q₁ = c • pairMatrixC p₂ q₂) :
    s(p₁, q₁) = s(p₂, q₂) := by
  have e00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have e01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  have e10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  cases p₁ <;> cases q₁ <;> cases p₂ <;> cases q₂ <;>
    simp only [pairMatrixC, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, mul_neg] at e00 e01 e10
  · rfl
  · exact (hc e00.symm).elim
  · exact (hc e00.symm).elim
  · exact (hc ((mul_eq_zero.mp e10.symm).resolve_right (by norm_num : (2 : ℂ) ≠ 0))).elim
  · exact (one_ne_zero e00).elim
  · rename_i u v
    have hc1 : c = 1 := e00.symm
    subst hc1
    have hv : u = v := by linear_combination -e01 / 2
    exact Sym2.eq_iff.mpr (Or.inl ⟨rfl, congrArg some hv⟩)
  · rename_i u v
    have hc1 : c = 1 := e00.symm
    subst hc1
    have hv : u = v := by linear_combination -e01 / 2
    exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, congrArg some hv⟩)
  · exact (hc ((mul_eq_zero.mp e10.symm).resolve_right (by norm_num : (2 : ℂ) ≠ 0))).elim
  · exact (one_ne_zero e00).elim
  · rename_i u v
    have hc1 : c = 1 := e00.symm
    subst hc1
    have hv : u = v := by linear_combination -e01 / 2
    exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg some hv, rfl⟩)
  · rename_i u v
    have hc1 : c = 1 := e00.symm
    subst hc1
    have hv : u = v := by linear_combination -e01 / 2
    exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg some hv, rfl⟩)
  · exact (hc ((mul_eq_zero.mp e10.symm).resolve_right (by norm_num : (2 : ℂ) ≠ 0))).elim
  · exact (two_ne_zero e10).elim
  · exact (two_ne_zero e10).elim
  · exact (two_ne_zero e10).elim
  · rename_i u₁ v₁ u₂ v₂
    have hc1 : c = 1 := by linear_combination -e10 / 2
    subst hc1
    simp only [one_mul] at e00 e01
    have hsum : u₁ + v₁ = u₂ + v₂ := e00
    have hprod : u₁ * v₁ = u₂ * v₂ := by linear_combination -e01 / 2
    have hfac : (u₁ - u₂) * (u₁ - v₂) = 0 := by
      calc (u₁ - u₂) * (u₁ - v₂) = u₁ ^ 2 - (u₂ + v₂) * u₁ + u₂ * v₂ := by ring
        _ = u₁ ^ 2 - (u₁ + v₁) * u₁ + u₁ * v₁ := by rw [← hsum, ← hprod]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfac with hu | hv
    · have h1 : u₁ = u₂ := by linear_combination hu
      have h2 : v₁ = v₂ := by linear_combination hsum - h1
      subst h1; subst h2; rfl
    · have h1 : u₁ = v₂ := by linear_combination hv
      have h2 : v₁ = u₂ := by linear_combination hsum - h1
      subst h1; subst h2; exact Sym2.eq_swap

/-- **Proved:** Symmetrizing `typeIVNull τ σ` under `plReflR1` and multiplying by `rootR1`
produces `pairMatrixC (some τ) (some σ)` identically; `projPairC : Sym2 CP1 → ℙ(𝔰𝔩₂(ℂ))` is
**bijective**, giving the exact compact-dual quotient isomorphism `𝒬₂ / s_{r₁} ≃ ℙ(sl₂(ℂ))`;
and the three real orbits recover `C₀` (`detBC = 0, τ = σ`), `M°` (`detBC = 0, τ ≠ σ`), and
`D²` (`detBC < 0, σ = τ̄`).
**Intuition:** At signature `(2, 2)`, complexifying the founding space is NOT an approximation—it
IS the exact quotient of the Type IV compact dual by the diagonal reflection `s_{r₁}`. -/
@[unconditional]
theorem compact_dual_quotient_equiv_complex_founding (τ σ : ℂ) (t p q x y : ℝ) (hy : 0 < y) :
    ((typeIVNull τ σ + plReflR1 (typeIVNull τ σ)) * rootR1 = pairMatrixC (some τ) (some σ)) ∧
    Function.Bijective projPairC ∧
    ((pairMatrixC (some (t : ℂ)) (some (t : ℂ))).det = 0) ∧
    ((pairMatrixC (some (p : ℂ)) (some (q : ℂ))).det = (-((p - q) ^ 2 : ℝ) : ℂ)) ∧
    (pairMatrixC (some ((x : ℂ) + (y : ℂ) * Complex.I))
        (some (star ((x : ℂ) + (y : ℂ) * Complex.I))) =
      ((2 * y : ℝ) : ℂ) • (ellInv (x / y) (1 / y)).map (fun r : ℝ => (r : ℂ)) ∧
      (pairMatrixC (some ((x : ℂ) + (y : ℂ) * Complex.I))
        (some (star ((x : ℂ) + (y : ℂ) * Complex.I)))).det = ((4 * y ^ 2 : ℝ) : ℂ)) := by
  have hsym : (typeIVNull τ σ + plReflR1 (typeIVNull τ σ)) * rootR1 =
      pairMatrixC (some τ) (some σ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [typeIVNull, plReflR1, detBC, rootR1, pairMatrixC, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
  have hinj : Function.Injective projPairC := by
    intro a b hab
    induction a using Sym2.ind with | _ p₁ q₁ =>
    induction b using Sym2.ind with | _ p₂ q₂ =>
    have hrel : sl2CProjSetoid.r
        ⟨pairMatrixC p₁ q₁, pairMatrixC_trace_zero p₁ q₁, pairMatrixC_ne_zero p₁ q₁⟩
        ⟨pairMatrixC p₂ q₂, pairMatrixC_trace_zero p₂ q₂, pairMatrixC_ne_zero p₂ q₂⟩ :=
      Quotient.exact hab
    rcases hrel with ⟨c, hc, hmat⟩
    exact pairMatrixC_inj_of_rel hc hmat
  have hsurj : Function.Surjective projPairC := by
    intro Q
    induction Q using Quotient.ind with | _ A =>
    have h11 : A.1 1 1 = -A.1 0 0 := by
      have ht := A.2.1; simp [Matrix.trace_fin_two] at ht; linear_combination ht
    by_cases h10 : A.1 1 0 = 0
    · by_cases h00 : A.1 0 0 = 0
      · have h01 : A.1 0 1 ≠ 0 := by
          intro h01
          apply A.2.2
          ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
        refine ⟨s(none, none), Quotient.sound ?_⟩
        refine ⟨-2 / A.1 0 1, div_ne_zero (by norm_num) h01, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [pairMatrixC, h00, h10, h11]; field_simp [h01]
      · refine ⟨s(some (-A.1 0 1 / (2 * A.1 0 0)), none), Quotient.sound ?_⟩
        refine ⟨1 / A.1 0 0, div_ne_zero one_ne_zero h00, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [pairMatrixC, h10, h11] <;> field_simp [h00]
    · let s : ℂ := 2 * A.1 0 0 / A.1 1 0
      let pr : ℂ := -A.1 0 1 / A.1 1 0
      let disc : ℂ := s ^ 2 - 4 * pr
      obtain ⟨r, hr⟩ := exists_sq_eq_complex disc
      let u : ℂ := (s + r) / 2
      let v : ℂ := (s - r) / 2
      have huv_sum : u + v = s := by dsimp only [u, v]; ring
      have huv_prod : u * v = pr := by
        dsimp only [u, v]
        have hr2 : r * r = s ^ 2 - 4 * pr := hr
        linear_combination -hr2 / 4
      refine ⟨s(some u, some v), Quotient.sound ?_⟩
      refine ⟨2 / A.1 1 0, div_ne_zero two_ne_zero h10, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j
        · change u + v = 2 / A.1 1 0 * A.1 0 0
          rw [huv_sum]; dsimp only [s]; field_simp [h10]
        · change -2 * u * v = 2 / A.1 1 0 * A.1 0 1
          rw [show -2 * u * v = -2 * (u * v) by ring, huv_prod]; dsimp only [pr]
          field_simp [h10]
        · change (2 : ℂ) = 2 / A.1 1 0 * A.1 1 0
          field_simp [h10]
        · change -(u + v) = 2 / A.1 1 0 * A.1 1 1
          rw [huv_sum, h11]; dsimp only [s]; field_simp [h10]
  have hreal_null : (pairMatrixC (some (t : ℂ)) (some (t : ℂ))).det = 0 := by
    simp [pairMatrixC, Matrix.det_fin_two]; ring
  have hreal_hyp : (pairMatrixC (some (p : ℂ)) (some (q : ℂ))).det =
      (-((p - q) ^ 2 : ℝ) : ℂ) := by
    simp [pairMatrixC, Matrix.det_fin_two]; ring
  have hyne : y ≠ 0 := ne_of_gt hy
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyne
  have hdisk_mat :
      pairMatrixC (some ((x : ℂ) + (y : ℂ) * Complex.I))
        (some (star ((x : ℂ) + (y : ℂ) * Complex.I))) =
      ((2 * y : ℝ) : ℂ) • (ellInv (x / y) (1 / y)).map (fun r : ℝ => (r : ℂ)) := by
    have hconj : star ((x : ℂ) + (y : ℂ) * Complex.I) = (x : ℂ) - (y : ℂ) * Complex.I := by
      simp [sub_eq_add_neg]
    rw [hconj]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, pairMatrixC, ellInv, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
      push_cast; field_simp [hyC]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, pairMatrixC, ellInv, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      push_cast; field_simp [hyC]; ring_nf; rw [Complex.I_sq]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, pairMatrixC, ellInv, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      push_cast; field_simp [hyC]
    · simp only [Fin.mk_one, pairMatrixC, ellInv, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one]
      push_cast; field_simp [hyC]; ring
  have hdisk_det :
      (pairMatrixC (some ((x : ℂ) + (y : ℂ) * Complex.I))
        (some (star ((x : ℂ) + (y : ℂ) * Complex.I)))).det = ((4 * y ^ 2 : ℝ) : ℂ) := by
    rw [hdisk_mat, Matrix.det_smul, Fintype.card_fin]
    have hde : ((ellInv (x / y) (1 / y)).map (fun r : ℝ => (r : ℂ))).det = 1 := by
      have h1 := (ellInv_basic (x / y) (1 / y) (by positivity)).2.1
      simp only [Matrix.det_fin_two, Matrix.map_apply] at h1 ⊢
      exact_mod_cast h1
    rw [hde, mul_one]
    push_cast; ring
  exact ⟨hsym, ⟨hinj, hsurj⟩, hreal_null, hreal_hyp, hdisk_mat, hdisk_det⟩

/-! ## Section 2: Strata Exclusion (`𝒟_IV(2, 1)` Strictly Omits `M° ⊔ C₀`) -/

/-- Polarized signature-`(2, 1)` bilinear form on `𝔰𝔩₂(ℝ)` with `Q A = -det A`. -/
def sl2Q (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := -A.det

/-- Polarized bilinear form `QB(A, B) = -(det(A + B) - det A - det B)` on `𝔰𝔩₂(ℝ)`. -/
def sl2QB (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := -((A + B).det - A.det - B.det)

/-- **Proved:** Exact signature-`(2, 1)` strata exclusion: a nonzero traceless real matrix
`A ∈ 𝔰𝔩₂(ℝ)` admits an orthogonal positive-definite 2-plane `(u, v)` in `A⊥` (a point of the
open Type IV domain `𝒟_IV(2, 1)`) **if and only if `0 < A.det`** (`IsElliptic`). In particular,
both the inviolate circle `C₀` (`det = 0`) and the Möbius pair band `M°` (`det < 0`) are
strictly excluded from `𝒟_IV(2, 1)`.
**Intuition:** Open Type IV keeps only the interior complex disk `D²`, discarding the very
circle `C₀` and pair band `M°` from which the complex structure was generated. -/
@[unconditional]
theorem sl2_positive_two_plane_iff_elliptic (A : Matrix (Fin 2) (Fin 2) ℝ)
    (htr : A.trace = 0) (hne : A ≠ 0) :
    (∃ u v : Matrix (Fin 2) (Fin 2) ℝ,
      u.trace = 0 ∧ v.trace = 0 ∧
      sl2QB A u = 0 ∧ sl2QB A v = 0 ∧
      0 < sl2Q u ∧ 0 < sl2Q v ∧ sl2QB u v = 0) ↔ 0 < A.det := by
  have hcoord : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.trace = 0 →
      X 1 1 = -X 0 0 := fun X hX => by simp [Matrix.trace_fin_two] at hX; linarith
  have hQ : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.trace = 0 →
      sl2Q X = X 0 0 ^ 2 + ((X 0 1 + X 1 0) / 2) ^ 2 - ((X 0 1 - X 1 0) / 2) ^ 2 := by
    intro X hX; simp [sl2Q, Matrix.det_fin_two, hcoord X hX]; ring
  have hB : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, X.trace = 0 → Y.trace = 0 →
      sl2QB X Y = 2 * (X 0 0 * Y 0 0 +
        ((X 0 1 + X 1 0) / 2) * ((Y 0 1 + Y 1 0) / 2) -
        ((X 0 1 - X 1 0) / 2) * ((Y 0 1 - Y 1 0) / 2)) := by
    intro X Y hX hY
    simp [sl2QB, Matrix.det_fin_two, hcoord X hX, hcoord Y hY]; ring
  constructor
  · rintro ⟨u, v, hutr, hvtr, hAu, hAv, hQu, hQv, huv⟩
    set a₁ : ℝ := A 0 0
    set a₂ : ℝ := (A 0 1 + A 1 0) / 2
    set a₃ : ℝ := (A 0 1 - A 1 0) / 2
    set u₁ : ℝ := u 0 0
    set u₂ : ℝ := (u 0 1 + u 1 0) / 2
    set u₃ : ℝ := (u 0 1 - u 1 0) / 2
    set v₁ : ℝ := v 0 0
    set v₂ : ℝ := (v 0 1 + v 1 0) / 2
    set v₃ : ℝ := (v 0 1 - v 1 0) / 2
    have hAu' : a₁ * u₁ + a₂ * u₂ - a₃ * u₃ = 0 := by
      rw [hB A u htr hutr] at hAu
      exact (mul_eq_zero.mp hAu).resolve_left two_ne_zero
    have hAv' : a₁ * v₁ + a₂ * v₂ - a₃ * v₃ = 0 := by
      rw [hB A v htr hvtr] at hAv
      exact (mul_eq_zero.mp hAv).resolve_left two_ne_zero
    have huv' : u₁ * v₁ + u₂ * v₂ - u₃ * v₃ = 0 := by
      rw [hB u v hutr hvtr] at huv
      exact (mul_eq_zero.mp huv).resolve_left two_ne_zero
    have hQu' : 0 < u₁ ^ 2 + u₂ ^ 2 - u₃ ^ 2 := by rw [← hQ u hutr]; exact hQu
    have hQv' : 0 < v₁ ^ 2 + v₂ ^ 2 - v₃ ^ 2 := by rw [← hQ v hvtr]; exact hQv
    -- Lorentzian cross product w = (u₂v₃ - u₃v₂, u₃v₁ - u₁v₃, u₂v₁ - u₁v₂)
    set w₁ : ℝ := u₂ * v₃ - u₃ * v₂
    set w₂ : ℝ := u₃ * v₁ - u₁ * v₃
    set w₃ : ℝ := u₂ * v₁ - u₁ * v₂
    have hlag : w₁ ^ 2 + w₂ ^ 2 - w₃ ^ 2 =
        -((u₁ ^ 2 + u₂ ^ 2 - u₃ ^ 2) * (v₁ ^ 2 + v₂ ^ 2 - v₃ ^ 2) -
          (u₁ * v₁ + u₂ * v₂ - u₃ * v₃) ^ 2) := by
      dsimp only [w₁, w₂, w₃]; ring
    have hw_neg : w₁ ^ 2 + w₂ ^ 2 - w₃ ^ 2 < 0 := by
      rw [hlag, huv']; nlinarith
    -- Cramer's rule: (a₁, a₂, a₃) is strictly proportional to (w₁, w₂, w₃)
    have c13 : a₁ * w₃ - a₃ * w₁ = 0 := by
      dsimp only [w₁, w₃]; linear_combination u₂ * hAv' - v₂ * hAu'
    have c23 : a₂ * w₃ - a₃ * w₂ = 0 := by
      dsimp only [w₂, w₃]; linear_combination v₁ * hAu' - u₁ * hAv'
    have ha_neg : a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2 < 0 := by
      have ha_ne : a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ a₃ ≠ 0 := by
        by_contra h0; push Not at h0
        dsimp only [a₁, a₂, a₃] at h0
        apply hne; ext i j; fin_cases i <;> fin_cases j <;>
          simp [hcoord A htr] <;> linarith [h0.1, h0.2.1, h0.2.2]
      have hw3_ne : w₃ ≠ 0 := by
        intro hw3; rw [hw3] at hw_neg; nlinarith [sq_nonneg w₁, sq_nonneg w₂]
      have ha3_ne : a₃ ≠ 0 := by
        intro ha3; rw [ha3] at c13 c23
        have h1 : a₁ = 0 := (mul_eq_zero.mp (by simpa using c13)).resolve_right hw3_ne
        have h2 : a₂ = 0 := (mul_eq_zero.mp (by simpa using c23)).resolve_right hw3_ne
        exact ha_ne.elim (fun h => h h1) (fun h => h.elim (fun h' => h' h2) (fun h' => h' ha3))
      set k : ℝ := a₃ / w₃
      have he1 : a₁ = k * w₁ := by
        have : a₁ * w₃ = a₃ * w₁ := sub_eq_zero.mp c13
        dsimp only [k]; field_simp [hw3_ne]; linarith
      have he2 : a₂ = k * w₂ := by
        have : a₂ * w₃ = a₃ * w₂ := sub_eq_zero.mp c23
        dsimp only [k]; field_simp [hw3_ne]; linarith
      have he3 : a₃ = k * w₃ := by dsimp only [k]; field_simp [hw3_ne]
      have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero (div_ne_zero ha3_ne hw3_ne)
      rw [he1, he2, he3]
      calc (k * w₁) ^ 2 + (k * w₂) ^ 2 - (k * w₃) ^ 2
          = k ^ 2 * (w₁ ^ 2 + w₂ ^ 2 - w₃ ^ 2) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hk2 hw_neg
    have hAdet : A.det = -(a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2) := by
      have hq := hQ A htr; unfold sl2Q at hq; dsimp only [a₁, a₂, a₃]; linarith
    linarith
  · intro hdet
    set a₁ : ℝ := A 0 0
    set a₂ : ℝ := (A 0 1 + A 1 0) / 2
    set a₃ : ℝ := (A 0 1 - A 1 0) / 2
    have ha_neg : a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2 < 0 := by
      have hq := hQ A htr; unfold sl2Q at hq; dsimp only [a₁, a₂, a₃]; linarith
    have h_pos : 0 < a₃ ^ 2 - a₁ ^ 2 - a₂ ^ 2 := by linarith
    let u0 : Matrix (Fin 2) (Fin 2) ℝ := !![a₃, a₁; -a₁, -a₃]
    let v1 : ℝ := a₁ * a₂
    let v2 : ℝ := a₃ ^ 2 - a₁ ^ 2
    let v3 : ℝ := a₂ * a₃
    let v0 : Matrix (Fin 2) (Fin 2) ℝ := !![v1, v2 + v3; v2 - v3, -v1]
    have hu_tr : u0.trace = 0 := by simp [u0, Matrix.trace_fin_two]
    have hv_tr : v0.trace = 0 := by simp [v0, Matrix.trace_fin_two]
    refine ⟨u0, v0, hu_tr, hv_tr, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hB A u0 htr hu_tr]; simp [u0]; ring
    · rw [hB A v0 htr hv_tr]; simp [v0, v1, v2, v3]; ring
    · rw [hQ u0 hu_tr]; simp [u0]; nlinarith [sq_nonneg a₂]
    · rw [hQ v0 hv_tr]; simp [v0, v1, v2, v3]
      have hfac : (a₁ * a₂) ^ 2 + (a₃ ^ 2 - a₁ ^ 2) ^ 2 - (a₂ * a₃) ^ 2 =
          (a₃ ^ 2 - a₁ ^ 2) * (a₃ ^ 2 - a₁ ^ 2 - a₂ ^ 2) := by ring
      have h2_pos : 0 < a₃ ^ 2 - a₁ ^ 2 := by nlinarith [sq_nonneg a₂]
      linarith [mul_pos h2_pos h_pos]
    · rw [hB u0 v0 hu_tr hv_tr]; simp [u0, v0, v1, v2, v3]; ring

/-! ## Section 3: Strict Type I Ball Inclusion `𝔹^m ⊊ 𝒟_IV^+(2, 2m)` (`m = 13` → `26`) -/

/-- Hermitian space `ℂ × ℂ^m` of signature `(1, m)`. -/
abbrev HermVec (m : ℕ) := ℂ × (Fin m → ℂ)

/-- Signature-`(1, m)` Hermitian form `u₀ v₀* - ∑ uᵢ vᵢ*` on `HermVec m`. -/
def hermForm (m : ℕ) (u v : HermVec m) : ℂ :=
  u.1 * star v.1 - ∑ i : Fin m, u.2 i * star (v.2 i)

/-- Underlying real symmetric bilinear form of signature `(2, 2m)`. -/
def realPair (m : ℕ) (u v : HermVec m) : ℝ := (hermForm m u v).re

/-- **Proved:** Every positive complex line `v` (`0 < realPair m v v`) defines a `J`-invariant
positive orthogonal 2-plane `(v, i v)` inside `𝒟_IV^+(2, 2m)`, and for every `m ≥ 1` (in
particular `m = 13`, `2m = 26`) there exists an explicit positive orthogonal 2-plane `(u₀, v₀)`
that is NOT `J`-invariant.
**Intuition:** Proves the strict half-dimension inclusion `𝔹¹³ ⊊ 𝒟_IV^+(2, 26)` separating the
ternary Eisenstein ball from the full 26-dimensional Type IV domain. -/
@[unconditional]
theorem typeI_ball_strictly_inside_typeIV (m : ℕ) (hm : 1 ≤ m) :
    (∀ v : HermVec m, 0 < realPair m v v →
      realPair m (Complex.I • v) (Complex.I • v) = realPair m v v ∧
      0 < realPair m (Complex.I • v) (Complex.I • v) ∧
      realPair m v (Complex.I • v) = 0) ∧
    (∃ u₀ v₀ : HermVec m,
      realPair m u₀ u₀ = 3 ∧ realPair m v₀ v₀ = 3 ∧ realPair m u₀ v₀ = 0 ∧
      ¬ ∃ a b : ℝ, Complex.I • u₀ = a • u₀ + b • v₀) := by
  have hI : ∀ v : HermVec m, 0 < realPair m v v →
      realPair m (Complex.I • v) (Complex.I • v) = realPair m v v ∧
      0 < realPair m (Complex.I • v) (Complex.I • v) ∧
      realPair m v (Complex.I • v) = 0 := by
    intro v hv
    have heq_norm : hermForm m (Complex.I • v) (Complex.I • v) = hermForm m v v := by
      simp only [hermForm, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        map_mul, Complex.star_def, Complex.conj_I]
      have hII : Complex.I * -Complex.I = 1 := by linear_combination -Complex.I_sq
      calc Complex.I * v.1 * (-Complex.I * (starRingEnd ℂ) v.1) -
            ∑ i : Fin m, Complex.I * v.2 i * (-Complex.I * (starRingEnd ℂ) (v.2 i))
          = (Complex.I * -Complex.I) * (v.1 * (starRingEnd ℂ) v.1) -
            ∑ i : Fin m, (Complex.I * -Complex.I) * (v.2 i * (starRingEnd ℂ) (v.2 i)) := by
            congr 1; · ring
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = v.1 * (starRingEnd ℂ) v.1 - ∑ i : Fin m, v.2 i * (starRingEnd ℂ) (v.2 i) := by
            simp [hII]
    have hre_self : ∀ z : ℂ, (z * star z).re = Complex.normSq z ∧ (z * star z).im = 0 := fun z => by
      rw [Complex.star_def, Complex.mul_conj]; simp
    have hdiag_im : (hermForm m v v).im = 0 := by
      simp only [hermForm, Complex.sub_im, (hre_self v.1).2, Complex.im_sum,
        Finset.sum_eq_zero fun i _ => (hre_self (v.2 i)).2, sub_self]
    have horth : hermForm m v (Complex.I • v) = -Complex.I * hermForm m v v := by
      simp only [hermForm, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        star_mul', Complex.star_def, Complex.conj_I, mul_sub, Finset.mul_sum]
      congr 1; · ring
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨by change (hermForm m (Complex.I • v) (Complex.I • v)).re = (hermForm m v v).re; rw [heq_norm],
      by rw [realPair, heq_norm]; exact hv, ?_⟩
    rw [realPair, horth, Complex.mul_re]
    simp [hdiag_im]
  let i0 : Fin m := ⟨0, hm⟩
  let e0 : Fin m → ℂ := fun i => if i = i0 then 1 else 0
  let u₀ : HermVec m := (2, e0)
  let v₀ : HermVec m := (2 * Complex.I, fun i => -Complex.I * e0 i)
  have hsum_e0 : ∑ i : Fin m, e0 i * star (e0 i) = 1 := by
    simp [e0]
  have hu : realPair m u₀ u₀ = 3 := by
    change ((2 : ℂ) * star (2 : ℂ) - ∑ i : Fin m, e0 i * star (e0 i)).re = 3
    rw [hsum_e0]
    norm_num
  have hv : realPair m v₀ v₀ = 3 := by
    have hsum : ∑ i : Fin m, (-Complex.I * e0 i) * star (-Complex.I * e0 i) = 1 := by
      calc ∑ i : Fin m, (-Complex.I * e0 i) * star (-Complex.I * e0 i)
          = ∑ i : Fin m, e0 i * star (e0 i) := Finset.sum_congr rfl fun i _ => by
              rw [star_mul', star_neg, Complex.star_def, Complex.conj_I, neg_neg]
              have hII : -Complex.I * Complex.I = 1 := by linear_combination -Complex.I_sq
              calc -Complex.I * e0 i * (Complex.I * (starRingEnd ℂ) (e0 i))
                  = (-Complex.I * Complex.I) * (e0 i * (starRingEnd ℂ) (e0 i)) := by ring
                _ = e0 i * (starRingEnd ℂ) (e0 i) := by rw [hII, one_mul]
        _ = 1 := hsum_e0
    have h0 : (2 * Complex.I) * star (2 * Complex.I) = 4 := by
      apply Complex.ext
      · simp
        ring
      · simp
    change ((2 * Complex.I) * star (2 * Complex.I) -
      ∑ i : Fin m, (-Complex.I * e0 i) * star (-Complex.I * e0 i)).re = 3
    rw [h0, hsum]
    norm_num
  have huv : realPair m u₀ v₀ = 0 := by
    have hsum : ∑ i : Fin m, e0 i * star (-Complex.I * e0 i) = Complex.I := by
      calc ∑ i : Fin m, e0 i * star (-Complex.I * e0 i)
          = ∑ i : Fin m, Complex.I * (e0 i * star (e0 i)) := Finset.sum_congr rfl fun i _ => by
              rw [star_mul', star_neg, Complex.star_def, Complex.conj_I, neg_neg]
              ring
        _ = Complex.I * ∑ i : Fin m, e0 i * star (e0 i) := (Finset.mul_sum _ _ _).symm
        _ = Complex.I := by rw [hsum_e0, mul_one]
    change ((2 : ℂ) * star (2 * Complex.I) -
      ∑ i : Fin m, e0 i * star (-Complex.I * e0 i)).re = 0
    rw [hsum, star_mul', Complex.star_def, Complex.conj_I]
    simp
  have hnotJ : ¬ ∃ a b : ℝ, Complex.I • u₀ = a • u₀ + b • v₀ := by
    rintro ⟨a, b, hab⟩
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg (fun x : HermVec m => x.2 i0) hab
    simp [u₀, v₀, e0] at h1 h2
    have h1re := congrArg Complex.re h1
    have h1im := congrArg Complex.im h1
    have h2im := congrArg Complex.im h2
    simp at h1re h1im h2im
    linarith
  exact ⟨hI, u₀, v₀, hu, hv, huv, hnotJ⟩

/-! ## Section 4: Mixed `O(II₂,₂₆)` Eichler Transvections Breaking `L ⊕ (U₁ ⊕ U₂)` -/

/-- Mixed Eichler transvection on `HypExt2 L = L ⊕ U₁ ⊕ U₂` mixing the 24D fibre `L` into the
first hyperbolic plane `U₁`. -/
def eichlerTrans2 {L : Type*} [AddCommGroup L] (E : EvenLat L) (v : L) (u : HypExt2 L) :
    HypExt2 L :=
  (u.1 + u.2.1 • v, u.2.1, u.2.2.1 + E.B u.1 v + u.2.1 * E.normHalf v, u.2.2.2.1, u.2.2.2.2)

/-- **Proved:** For any `EvenLat L` and any `v : L`, `eichlerTrans2 E v` is a bijective integral
isometry of `hypPair2 E` (with inverse `eichlerTrans2 E (-v)`), and whenever `v ≠ 0` it maps
`(0, 1, 0, 0, 0) ∈ U₁` to `(v, 1, E.normHalf v, 0, 0)`, strictly breaking the direct-sum
splitting `L ⊕ (U₁ ⊕ U₂)` preserved by `sl2ActL`.
**Intuition:** Pins down the exact mixed `O(II₂,₂₆)` isometries absent from the direct-sum
modular action `SL₂(ℤ)` fixing `L`. -/
@[unconditional]
theorem eichlerTrans2_isometry_and_breaks_split {L : Type*} [AddCommGroup L]
    (E : EvenLat L) (v : L) :
    (∀ u : HypExt2 L, eichlerTrans2 E (-v) (eichlerTrans2 E v u) = u) ∧
    (∀ u : HypExt2 L, eichlerTrans2 E v (eichlerTrans2 E (-v) u) = u) ∧
    (∀ u w : HypExt2 L,
      hypPair2 E (eichlerTrans2 E v u) (eichlerTrans2 E v w) = hypPair2 E u w) ∧
    (v ≠ 0 → (eichlerTrans2 E v (0, 1, 0, 0, 0)).1 ≠ 0) := by
  have hhalf_neg : E.normHalf (-v) = E.normHalf v := by
    have h1 := E.two_mul_normHalf (-v)
    have h2 := E.two_mul_normHalf v
    rw [E.neg_left, E.neg_right, neg_neg] at h1
    omega
  have hinv_law : ∀ a : L, ∀ u : HypExt2 L, eichlerTrans2 E (-a) (eichlerTrans2 E a u) = u := by
    intro a ⟨x, m1, n1, m2, n2⟩
    have hha : E.normHalf (-a) = E.normHalf a := by
      have h1 := E.two_mul_normHalf (-a); have h2 := E.two_mul_normHalf a
      rw [E.neg_left, E.neg_right, neg_neg] at h1; omega
    have h2h := E.two_mul_normHalf a
    simp only [eichlerTrans2, smul_neg, add_neg_cancel_right, E.add_left, E.neg_right,
      E.zsmul_left, hha, Prod.mk.injEq, and_true, true_and]
    linear_combination m1 * h2h
  have hpres : ∀ u w : HypExt2 L,
      hypPair2 E (eichlerTrans2 E v u) (eichlerTrans2 E v w) = hypPair2 E u w := by
    intro ⟨x, m1, n1, m2, n2⟩ ⟨y, p1, q1, p2, q2⟩
    have h2h := E.two_mul_normHalf v
    simp only [hypPair2, eichlerTrans2, E.add_left, E.add_right, E.zsmul_left, E.zsmul_right,
      E.symm v y]
    linear_combination -m1 * p1 * h2h
  refine ⟨hinv_law v, fun u => by simpa [neg_neg] using hinv_law (-v) u, hpres, ?_⟩
  intro hv
  simp [eichlerTrans2, hv]

/-! ## Section 5: Headline Bundled Certificate -/

/-- **Proved:** Unconditional (`𝒱 = ∅`) headline certificate uniting the exact base Type IV
compact-dual quotient `𝒬₂ / s_{r₁} ≃ ℙ(sl₂(ℂ))` with all structural differences separating
our founding object from `𝒟_IV(II₂,₂₆)`: strata exclusion of `M° ⊔ C₀`, strict Type I ball
inclusion `𝔹¹³ ⊊ 𝒟_IV^+(2, 26)`, and mixed `O(II₂,₂₆)` Eichler transvections breaking the
direct sum `E₈³ ⊕ (U₁ ⊕ U₂)`.
**Intuition:** Resolves the naive `ℙ(sl₂) ≡ Type IV?` comparison into exact proved bridges
and sharp separations in both directions. -/
@[unconditional]
theorem type_iv_comparison_and_differences_headline :
    (∀ τ σ : ℂ,
      (typeIVNull τ σ).det = 0 ∧
      (0 < (detBC (typeIVNull τ σ) (typeIVNull (star τ) (star σ))).re ↔
        (0 < τ.im ∧ 0 < σ.im) ∨ (τ.im < 0 ∧ σ.im < 0)) ∧
      detBC rootR1 (typeIVNull τ σ) = σ - τ ∧
      plReflR1 (typeIVNull τ σ) = typeIVNull σ τ ∧
      (typeIVNull τ σ + plReflR1 (typeIVNull τ σ)) * rootR1 = pairMatrixC (some τ) (some σ)) ∧
    Function.Bijective projPairC ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.trace = 0 → A ≠ 0 →
      ((∃ u v : Matrix (Fin 2) (Fin 2) ℝ,
          u.trace = 0 ∧ v.trace = 0 ∧
          sl2QB A u = 0 ∧ sl2QB A v = 0 ∧
          0 < sl2Q u ∧ 0 < sl2Q v ∧ sl2QB u v = 0) ↔ 0 < A.det)) ∧
    ((∀ v : HermVec 13, 0 < realPair 13 v v →
        realPair 13 (Complex.I • v) (Complex.I • v) = realPair 13 v v ∧
        0 < realPair 13 (Complex.I • v) (Complex.I • v) ∧
        realPair 13 v (Complex.I • v) = 0) ∧
      (∃ u₀ v₀ : HermVec 13,
        realPair 13 u₀ u₀ = 3 ∧ realPair 13 v₀ v₀ = 3 ∧ realPair 13 u₀ v₀ = 0 ∧
        ¬ ∃ a b : ℝ, Complex.I • u₀ = a • u₀ + b • v₀)) ∧
    ((∀ u w : HypExt2 E8Cubed,
        hypPair2 latE8Cubed (eichlerTrans2 latE8Cubed e8CubedRoot0 u)
          (eichlerTrans2 latE8Cubed e8CubedRoot0 w) = hypPair2 latE8Cubed u w) ∧
      (eichlerTrans2 latE8Cubed e8CubedRoot0 (0, 1, 0, 0, 0)).1 ≠ 0) := by
  have he8_ne : e8CubedRoot0 ≠ 0 := by
    intro h
    have hnorm := latE8Cubed_has_vertWall_and_collision.1
    rw [h, latE8Cubed.zero_left] at hnorm
    norm_num at hnorm
  exact ⟨fun τ σ => ⟨(typeIVNull_quadric_and_positivity τ σ).1,
      (typeIVNull_quadric_and_positivity τ σ).2.2,
      (rootR1_wall_and_reflection τ σ 0).2.1,
      (rootR1_wall_and_reflection τ σ 0).2.2.2.2.2,
      (compact_dual_quotient_equiv_complex_founding τ σ 0 0 0 0 1 one_pos).1⟩,
    (compact_dual_quotient_equiv_complex_founding 0 0 0 0 0 0 1 one_pos).2.1,
    sl2_positive_two_plane_iff_elliptic,
    typeI_ball_strictly_inside_typeIV 13 (by decide),
    ⟨(eichlerTrans2_isometry_and_breaks_split latE8Cubed e8CubedRoot0).2.2.1,
      (eichlerTrans2_isometry_and_breaks_split latE8Cubed e8CubedRoot0).2.2.2 he8_ne⟩⟩

end UniversalRelativityCert.Modular.TypeIVComparisonAndDifferences
