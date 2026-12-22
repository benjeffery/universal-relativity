import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Principles.FoundingPrinciples
import UniversalRelativityCert.FoundingObject.CircleAndMobiusPairs
import UniversalRelativityCert.FoundingObject.ProjectiveComplexification

/-!
# The Singular Founding Object `ℙ(𝔰𝔩₂(ℝ))` (Joining F0, F2, and Principles II & III)

**Proved:** Unconditional (`𝒱 = ∅`) formalization of the single, mark-free, scale-free
projective founding space `FoundingSpace := ℙ(𝔰𝔩₂(ℝ))` and its exact `PGL₂(ℝ)`-equivariant
identifications with both the circle/Möbius-pair model (`F0`) and the complex upper half-plane
(`F2`):
1. **The Singular Founding Object & Determinant Trichotomy:** defines `Sl2NZ`, the nonzero
   scalar equivalence relation `sl2ProjSetoid`, and `FoundingSpace := Quotient sl2ProjSetoid`.
   Using `det (c • A) = c ^ 2 * det A`, descends `IsNull`, `IsHyperbolic`, and `IsElliptic`
   to `FoundingSpace`, proving exhaustive partition and mutual exclusivity into the subtypes
   `InviolateCircle`, `MobiusInterior`, and `EllipticDisk`.
2. **Full `PGL₂(ℝ)` Symmetry:** equips `FoundingSpace` and all three regimes with a
   `MulAction (GL (Fin 2) ℝ)`, proving that nonzero scalar matrices act trivially
   (`scalar_acts_trivially`) and that every `g : GL (Fin 2) ℝ` preserves all three regimes
   (`smul_preserves_regimes`).
3. **Unification of `F0` and `F2` Möbius Actions:** proves
   `mobiusAct_eq_mobiusP1 : mobiusAct g p = mobiusP1 (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) p`.
4. **Exact Equivariant Bijections `FoundingSpace ↔ F0`:** defines `projPair : Sym2 RP1 →
   FoundingSpace`, proves equivariance, injectivity, and surjectivity onto the non-elliptic
   locus `{x | IsNull x ∨ IsHyperbolic x}`, and constructs `circleEquivRP1 : InviolateCircle ≃ RP1`
   and `mobiusPairEquiv : Sym2 InviolateCircle ≃ {x | IsNull x ∨ IsHyperbolic x}` matching the
   diagonal embedding `diagEmbed InviolateCircle` identically with `IsNull`.
5. **Zero Marks & Zero Scales on `InviolateCircle`:** proves sharp 3-transitivity of
   `GL (Fin 2) ℝ` on `InviolateCircle` and instantiates Principle II's
   `NoDistinguishedOriginOrScale (GL (Fin 2) ℝ) InviolateCircle`.
6. **Exact Equivariant Bijection `FoundingSpace ↔ F2`:** constructs
   `ellipticDiskEquivHPlus : EllipticDisk ≃ UpperHalfPlane`, proving holomorphic Möbius
   equivariance for all `det g.1 > 0` (in particular `SL₂(ℝ)`) and anti-holomorphic sheet
   reversal `z ↦ mobiusC g.1 (star z)` for all `det g.1 < 0` (in particular `det g.1 = -1`).

**Intuition:** Exhibits the inviolate circle `C₀`, the open Möbius band `M°` of unordered pairs,
and the elliptic disk `D² ≅ ℍ⁺` of complex structures as the three invariant determinant strata
of a single mark-free, scale-free projective object `ℙ(𝔰𝔩₂(ℝ))` under `PGL₂(ℝ)`.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.FoundingObject.SingularFounder

open Matrix
open UniversalRelativityCert.Principles.FoundingPrinciples
open UniversalRelativityCert.FoundingObject.CircleAndMobiusPairs
open UniversalRelativityCert.FoundingObject.ProjectiveComplexification

/-! ## Section 1: The Singular Founding Object `FoundingSpace := ℙ(𝔰𝔩₂(ℝ))` -/

/-- Nonzero traceless `2 × 2` real matrices `𝔰𝔩₂(ℝ) \ {0}`. -/
abbrev Sl2NZ : Type :=
  {A : Matrix (Fin 2) (Fin 2) ℝ // Matrix.trace A = 0 ∧ A ≠ 0}

/-- Projective equivalence relation on `𝔰𝔩₂(ℝ) \ {0}` identifying nonzero scalar multiples. -/
def sl2ProjSetoid : Setoid Sl2NZ where
  r A B := ∃ c : ℝ, c ≠ 0 ∧ A.1 = c • B.1
  iseqv :=
    { refl := fun A => ⟨1, one_ne_zero, (one_smul ℝ A.1).symm⟩
      symm := fun ⟨c, hc, h⟩ =>
        ⟨c⁻¹, inv_ne_zero hc, by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
      trans := fun ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ =>
        ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by rw [h₁, h₂, smul_smul]⟩ }

/-- The singular, mark-free, scale-free founding space `ℙ(𝔰𝔩₂(ℝ))`. -/
def FoundingSpace : Type := Quotient sl2ProjSetoid

/-- Canonical projection `𝔰𝔩₂(ℝ) \ {0} → ℙ(𝔰𝔩₂(ℝ))`. -/
def projMk (A : Sl2NZ) : FoundingSpace := Quotient.mk sl2ProjSetoid A

/-- **Proved:** Scaling a `2 × 2` real matrix by `c` multiplies its determinant by `c ^ 2`.
**Intuition:** Every nonzero real rescaling preserves the strict sign of `det`, making the
three regimes well-defined on projective lines `ℙ(𝔰𝔩₂(ℝ))`. -/
@[unconditional]
theorem det_smul_sign (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.det (c • A) = c ^ 2 * Matrix.det A := by
  rw [Matrix.det_smul, Fintype.card_fin]

private theorem det_eq_zero_iff_of_rel {A B : Sl2NZ} (h : sl2ProjSetoid.r A B) :
    Matrix.det A.1 = 0 ↔ Matrix.det B.1 = 0 := by
  rcases h with ⟨c, hc, hAB⟩
  rw [hAB, det_smul_sign]
  exact mul_eq_zero_iff_left (pow_ne_zero 2 hc)

private theorem det_lt_zero_iff_of_rel {A B : Sl2NZ} (h : sl2ProjSetoid.r A B) :
    Matrix.det A.1 < 0 ↔ Matrix.det B.1 < 0 := by
  rcases h with ⟨c, hc, hAB⟩
  rw [hAB, det_smul_sign]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  constructor <;> intro hlt <;> nlinarith

private theorem det_gt_zero_iff_of_rel {A B : Sl2NZ} (h : sl2ProjSetoid.r A B) :
    0 < Matrix.det A.1 ↔ 0 < Matrix.det B.1 := by
  rcases h with ⟨c, hc, hAB⟩
  rw [hAB, det_smul_sign]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  constructor <;> intro hgt <;> nlinarith

/-- The null (diagonal circle) regime `det = 0` on `FoundingSpace`. -/
def IsNull : FoundingSpace → Prop :=
  Quotient.lift (fun A : Sl2NZ => Matrix.det A.1 = 0)
    (fun _ _ h => propext (det_eq_zero_iff_of_rel h))

/-- The hyperbolic (open Möbius pair) regime `det < 0` on `FoundingSpace`. -/
def IsHyperbolic : FoundingSpace → Prop :=
  Quotient.lift (fun A : Sl2NZ => Matrix.det A.1 < 0)
    (fun _ _ h => propext (det_lt_zero_iff_of_rel h))

/-- The elliptic (complex-structure disk) regime `det > 0` on `FoundingSpace`. -/
def IsElliptic : FoundingSpace → Prop :=
  Quotient.lift (fun A : Sl2NZ => 0 < Matrix.det A.1)
    (fun _ _ h => propext (det_gt_zero_iff_of_rel h))

@[simp] theorem isNull_projMk (A : Sl2NZ) : IsNull (projMk A) ↔ Matrix.det A.1 = 0 := Iff.rfl
@[simp] theorem isHyperbolic_projMk (A : Sl2NZ) : IsHyperbolic (projMk A) ↔ Matrix.det A.1 < 0 := Iff.rfl
@[simp] theorem isElliptic_projMk (A : Sl2NZ) : IsElliptic (projMk A) ↔ 0 < Matrix.det A.1 := Iff.rfl

/-- **Proved:** Every point of `FoundingSpace` belongs to at least one of `IsHyperbolic`,
`IsNull`, or `IsElliptic`.
**Intuition:** The founding projective plane splits exhaustively into the Möbius interior,
the inviolate circle, and the elliptic disk. -/
@[unconditional]
theorem foundingSpace_partition (x : FoundingSpace) :
    IsHyperbolic x ∨ IsNull x ∨ IsElliptic x :=
  Quotient.inductionOn x fun A => lt_trichotomy (Matrix.det A.1) 0

/-- **Proved:** The three determinant regimes on `FoundingSpace` are pairwise mutually exclusive.
**Intuition:** No point of `ℙ(𝔰𝔩₂(ℝ))` lies simultaneously in two distinct strata. -/
@[unconditional]
theorem foundingSpace_exclusive (x : FoundingSpace) :
    ¬ (IsHyperbolic x ∧ IsNull x) ∧
    ¬ (IsHyperbolic x ∧ IsElliptic x) ∧
    ¬ (IsNull x ∧ IsElliptic x) :=
  Quotient.inductionOn x fun A => (sl2R_trichotomy A.1).2

/-- The null boundary circle `C₀ = {x ∈ ℙ(𝔰𝔩₂(ℝ)) | det x = 0}`. -/
abbrev InviolateCircle : Type := {x : FoundingSpace // IsNull x}

/-- The open Möbius band `M° = {x ∈ ℙ(𝔰𝔩₂(ℝ)) | det x < 0}`. -/
abbrev MobiusInterior : Type := {x : FoundingSpace // IsHyperbolic x}

/-- The elliptic disk `D² = {x ∈ ℙ(𝔰𝔩₂(ℝ)) | det x > 0}`. -/
abbrev EllipticDisk : Type := {x : FoundingSpace // IsElliptic x}

/-! ## Section 2: Full `PGL₂(ℝ)` Symmetry (Scalar-Invariant, Regime-Preserving) -/

/-- Conjugation action of `GL (Fin 2) ℝ` on `Sl2NZ`. -/
def conjSl2 (g : GL (Fin 2) ℝ) (A : Sl2NZ) : Sl2NZ :=
  ⟨conjMat g A.1, conjMat_preserves_traceless g A.2.1, conjMat_ne_zero g A.2.2⟩

/-- Conjugation action of `GL (Fin 2) ℝ` descended to `FoundingSpace = ℙ(𝔰𝔩₂(ℝ))`. -/
noncomputable instance : MulAction (GL (Fin 2) ℝ) FoundingSpace where
  smul g := Quotient.lift (fun A : Sl2NZ => projMk (conjSl2 g A)) (by
    intro A B ⟨c, hc, hAB⟩
    apply Quotient.sound
    refine ⟨c, hc, ?_⟩
    simp only [conjSl2, conjMat, hAB, Matrix.mul_smul, Matrix.smul_mul])
  one_smul x := Quotient.inductionOn x fun A => by
    change projMk (conjSl2 1 A) = projMk A
    congr 1
    exact Subtype.ext (conjMat_one A.1)
  mul_smul g h x := Quotient.inductionOn x fun A => by
    change projMk (conjSl2 (g * h) A) = projMk (conjSl2 g (conjSl2 h A))
    congr 1
    exact Subtype.ext (conjMat_mul g h A.1)

@[simp]
theorem smul_projMk (g : GL (Fin 2) ℝ) (A : Sl2NZ) :
    g • projMk A = projMk (conjSl2 g A) := rfl

/-- Nonzero scalar matrix `c • I` bundled as an element of `GL (Fin 2) ℝ`. -/
noncomputable def scalarGL (c : ℝ) (hc : c ≠ 0) : GL (Fin 2) ℝ :=
  ⟨c • (1 : Matrix (Fin 2) (Fin 2) ℝ), c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ),
    by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul],
    by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

/-- **Proved:** Every nonzero scalar matrix `c • I ∈ GL₂(ℝ)` acts trivially on `FoundingSpace`.
**Intuition:** The `GL₂(ℝ)` action factors faithfully through the projective group `PGL₂(ℝ)`. -/
@[unconditional]
theorem scalar_acts_trivially (c : ℝ) (hc : c ≠ 0) (x : FoundingSpace) :
    scalarGL c hc • x = x :=
  Quotient.inductionOn x fun A => by
    change projMk (conjSl2 (scalarGL c hc) A) = projMk A
    congr 1
    exact Subtype.ext (conjMat_scalar c hc A.1)

/-- **Proved:** Every `g : GL (Fin 2) ℝ` preserves `IsNull`, `IsHyperbolic`, and `IsElliptic`.
**Intuition:** The entire `PGL₂(ℝ)` group—including orientation-reversing elements—keeps the
circle boundary, Möbius interior, and elliptic disk invariant. -/
@[unconditional]
theorem smul_preserves_regimes (g : GL (Fin 2) ℝ) (x : FoundingSpace) :
    (IsNull (g • x) ↔ IsNull x) ∧
    (IsHyperbolic (g • x) ↔ IsHyperbolic x) ∧
    (IsElliptic (g • x) ↔ IsElliptic x) :=
  Quotient.inductionOn x fun A => by
    change (Matrix.det (conjMat g A.1) = 0 ↔ Matrix.det A.1 = 0) ∧
      (Matrix.det (conjMat g A.1) < 0 ↔ Matrix.det A.1 < 0) ∧
      (0 < Matrix.det (conjMat g A.1) ↔ 0 < Matrix.det A.1)
    rw [conjMat_det]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Induced `GL (Fin 2) ℝ` action on the null boundary `InviolateCircle`. -/
noncomputable instance : MulAction (GL (Fin 2) ℝ) InviolateCircle where
  smul g x := ⟨g • x.1, (smul_preserves_regimes g x.1).1.mpr x.2⟩
  one_smul x := Subtype.ext (one_smul (GL (Fin 2) ℝ) x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

/-- Induced `GL (Fin 2) ℝ` action on the open Möbius band `MobiusInterior`. -/
noncomputable instance : MulAction (GL (Fin 2) ℝ) MobiusInterior where
  smul g x := ⟨g • x.1, (smul_preserves_regimes g x.1).2.1.mpr x.2⟩
  one_smul x := Subtype.ext (one_smul (GL (Fin 2) ℝ) x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

/-- Induced `GL (Fin 2) ℝ` action on the elliptic disk `EllipticDisk`. -/
noncomputable instance : MulAction (GL (Fin 2) ℝ) EllipticDisk where
  smul g x := ⟨g • x.1, (smul_preserves_regimes g x.1).2.2.mpr x.2⟩
  one_smul x := Subtype.ext (one_smul (GL (Fin 2) ℝ) x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

/-! ## Section 3: Join `F0` ↔ `F2` (Unify Möbius Actions) -/

/-- **Proved:** The homogeneous `GL₂(ℝ)` Möbius action `mobiusAct` from `F0` agrees pointwise
with the fractional linear action `mobiusP1` from `F2`.
**Intuition:** Unifies the two coordinate realizations of the `PGL₂(ℝ)` action on `ℝP¹`. -/
@[unconditional]
theorem mobiusAct_eq_mobiusP1 (g : GL (Fin 2) ℝ) (p : RP1) :
    mobiusAct g p = mobiusP1 (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) p := by
  cases p with
  | none =>
    simp only [mobiusAct, mobiusP1, homVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
  | some a =>
    simp only [mobiusAct, mobiusP1, homVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]

/-! ## Section 4: Join `FoundingSpace` ↔ `F0` (Exact `GL₂(ℝ)`-Equivariant Bijections) -/

/-- Projectivized pair map embedding unordered pairs `Sym2 RP1` into `FoundingSpace`. -/
def projPair (u : Sym2 RP1) : FoundingSpace :=
  projMk ⟨pairMatrixSym2 u, pairMatrixSym2_trace_zero u, pairMatrixSym2_ne_zero u⟩

/-- **Proved:** `projPair` is strictly `GL₂(ℝ)`-equivariant with respect to `mobiusAct`.
**Intuition:** Conjugating a pair line in `ℙ(𝔰𝔩₂(ℝ))` moves its two boundary points on `ℝP¹`
by the corresponding Möbius transformation. -/
@[unconditional]
theorem projPair_equivariant (g : GL (Fin 2) ℝ) (p q : RP1) :
    g • projPair s(p, q) = projPair s(mobiusAct g p, mobiusAct g q) := by
  obtain ⟨c, hc, h⟩ := conjMat_pairMatrix_exists_smul g p q
  apply Quotient.sound
  exact ⟨c, hc, by simpa [conjSl2, pairMatrixSym2_mk] using h⟩

/-- Equivariance of `projPair` lifted to arbitrary unordered pairs `u : Sym2 RP1`. -/
@[unconditional]
theorem projPair_equivariant_sym2 (g : GL (Fin 2) ℝ) (u : Sym2 RP1) :
    g • projPair u = projPair (Sym2.map (mobiusAct g) u) :=
  Sym2.ind (fun p q => projPair_equivariant g p q) u

/-- **Proved:** `projPair : Sym2 RP1 → FoundingSpace` is injective.
**Intuition:** Every unordered pair of points on `ℝP¹` uniquely determines its line in `ℙ(𝔰𝔩₂(ℝ))`. -/
@[unconditional]
theorem projPair_injective : Function.Injective projPair := by
  intro u₁ u₂ h
  rcases Quotient.exact h with ⟨c, hc, hmat⟩
  exact pairMatrixSym2_proj_injective hc hmat

/-- **Proved:** Regime characterization on the image of `projPair`: diagonal pairs map to
`IsNull`, distinct pairs map to `IsHyperbolic`, and no pair maps to `IsElliptic`. -/
@[unconditional]
theorem projPair_regime_iff (u : Sym2 RP1) :
    (IsNull (projPair u) ↔ u.IsDiag) ∧
    (IsHyperbolic (projPair u) ↔ ¬ u.IsDiag) ∧
    ¬ IsElliptic (projPair u) :=
  ⟨pairMatrixSym2_det_eq_zero_iff_isDiag u,
   pairMatrixSym2_det_lt_zero_iff_not_isDiag u,
   pairMatrix_not_elliptic u⟩

/-- **Proved:** Every non-elliptic point `x ∈ FoundingSpace` (`IsNull x ∨ IsHyperbolic x`)
lies in the image of `projPair : Sym2 RP1 → FoundingSpace`.
**Intuition:** The closed Möbius band `Sym²(ℝP¹)` exhausts the exact complement of the elliptic
disk inside `ℙ(𝔰𝔩₂(ℝ))`. -/
@[unconditional]
theorem projPair_surjective_nonElliptic (x : FoundingSpace) (hx : IsNull x ∨ IsHyperbolic x) :
    ∃ u : Sym2 RP1, projPair u = x := by
  refine Quotient.inductionOn x (fun A hdet => ?_) hx
  have h11 : A.1 1 1 = -A.1 0 0 := by
    have htr := A.2.1
    simp [Matrix.trace_fin_two] at htr
    linarith
  have hdet_nonpos : Matrix.det A.1 ≤ 0 := by
    rcases hdet with h0 | hlt
    · exact le_of_eq h0
    · exact le_of_lt hlt
  by_cases h10 : A.1 1 0 ≠ 0
  · let s : ℝ := 2 * A.1 0 0 / A.1 1 0
    let p : ℝ := -A.1 0 1 / A.1 1 0
    have hdisc : 0 ≤ s ^ 2 - 4 * p := by
      have heq : s ^ 2 - 4 * p = -4 * Matrix.det A.1 / (A.1 1 0) ^ 2 := by
        simp only [s, p, Matrix.det_fin_two, h11]
        field_simp [h10]
        ring
      rw [heq]
      exact div_nonneg (by linarith) (sq_nonneg _)
    let d : ℝ := Real.sqrt (s ^ 2 - 4 * p)
    have hd_sq : d ^ 2 = s ^ 2 - 4 * p := Real.sq_sqrt hdisc
    let a : ℝ := (s + d) / 2
    let b : ℝ := (s - d) / 2
    refine ⟨s(some a, some b), Quotient.sound ⟨2 / A.1 1 0, div_ne_zero (by norm_num) h10, ?_⟩⟩
    have hsum : a + b = 2 * A.1 0 0 / A.1 1 0 := by
      simp only [a, b, s]; ring
    have hprod : a * b = -A.1 0 1 / A.1 1 0 := by
      have : a * b = (s ^ 2 - d ^ 2) / 4 := by simp only [a, b]; ring
      rw [this, hd_sq]
      simp only [p]; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp [pairMatrixSym2, pairMatrix]
    · change a + b = 2 / A.1 1 0 * A.1 0 0
      rw [hsum]; field_simp [h10]
    · change -2 * a * b = 2 / A.1 1 0 * A.1 0 1
      rw [show -2 * a * b = -2 * (a * b) by ring, hprod]; field_simp [h10]
    · change (2 : ℝ) = 2 / A.1 1 0 * A.1 1 0
      field_simp [h10]
    · change -(a + b) = 2 / A.1 1 0 * A.1 1 1
      rw [h11, hsum]; field_simp [h10]
  · push Not at h10
    by_cases h00 : A.1 0 0 ≠ 0
    · let a : ℝ := -A.1 0 1 / (2 * A.1 0 0)
      refine ⟨s(some a, none), Quotient.sound ⟨1 / A.1 0 0, div_ne_zero one_ne_zero h00, ?_⟩⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        dsimp [pairMatrixSym2, pairMatrix]
      · change (1 : ℝ) = 1 / A.1 0 0 * A.1 0 0
        field_simp [h00]
      · change -2 * a = 1 / A.1 0 0 * A.1 0 1
        simp only [a]; field_simp [h00]
      · change (0 : ℝ) = 1 / A.1 0 0 * A.1 1 0
        rw [h10, mul_zero]
      · change (-1 : ℝ) = 1 / A.1 0 0 * A.1 1 1
        rw [h11]; field_simp [h00]
    · push Not at h00
      have h01 : A.1 0 1 ≠ 0 := by
        intro h01
        apply A.2.2
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
      refine ⟨s(none, none), Quotient.sound ⟨1 / A.1 0 1, div_ne_zero one_ne_zero h01, ?_⟩⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        dsimp [pairMatrixSym2, pairMatrix]
      · change (0 : ℝ) = 1 / A.1 0 1 * A.1 0 0
        rw [h00, mul_zero]
      · change (1 : ℝ) = 1 / A.1 0 1 * A.1 0 1
        field_simp [h01]
      · change (0 : ℝ) = 1 / A.1 0 1 * A.1 1 0
        rw [h10, mul_zero]
      · change (0 : ℝ) = 1 / A.1 0 1 * A.1 1 1
        rw [h11, h00, neg_zero, mul_zero]

private def rp1ToCircle (p : RP1) : InviolateCircle :=
  ⟨projPair s(p, p), (projPair_regime_iff s(p, p)).1.mpr (Sym2.mk_isDiag_iff.mpr rfl)⟩

private theorem rp1ToCircle_bijective : Function.Bijective rp1ToCircle := by
  refine ⟨?_, ?_⟩
  · intro p q hpq
    have hs : s(p, p) = s(q, q) := projPair_injective (congrArg Subtype.val hpq)
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  · intro x
    obtain ⟨u, hu⟩ := projPair_surjective_nonElliptic x.1 (Or.inl x.2)
    have hdiag : u.IsDiag := (projPair_regime_iff u).1.mp (hu.symm ▸ x.2)
    induction u using Sym2.ind with
    | _ p q =>
      have hpq : p = q := Sym2.mk_isDiag_iff.mp hdiag
      subst hpq
      exact ⟨p, Subtype.ext hu⟩

/-- **Proved:** Canonical `GL₂(ℝ)`-equivariant bijection `InviolateCircle ≃ RP1`.
**Intuition:** Identifies the null cone boundary of `ℙ(𝔰𝔩₂(ℝ))` natively with the bare
projective line `ℝP¹`. -/
noncomputable def circleEquivRP1 : InviolateCircle ≃ RP1 :=
  (Equiv.ofBijective rp1ToCircle rp1ToCircle_bijective).symm

@[simp]
theorem circleEquivRP1_symm_val (p : RP1) :
    (circleEquivRP1.symm p).1 = projPair s(p, p) := rfl

/-- **Proved:** `circleEquivRP1` is strictly `GL₂(ℝ)`-equivariant. -/
@[unconditional]
theorem circleEquivRP1_equivariant (g : GL (Fin 2) ℝ) (x : InviolateCircle) :
    circleEquivRP1 (g • x) = mobiusAct g (circleEquivRP1 x) := by
  apply circleEquivRP1.symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  change g • x.1 = projPair s(mobiusAct g (circleEquivRP1 x), mobiusAct g (circleEquivRP1 x))
  rw [← projPair_equivariant, ← circleEquivRP1_symm_val, Equiv.symm_apply_apply]

private def sym2RP1ToNonElliptic (u : Sym2 RP1) :
    {x : FoundingSpace // IsNull x ∨ IsHyperbolic x} :=
  ⟨projPair u, by
    by_cases hd : u.IsDiag
    · exact Or.inl ((projPair_regime_iff u).1.mpr hd)
    · exact Or.inr ((projPair_regime_iff u).2.1.mpr hd)⟩

private theorem sym2RP1ToNonElliptic_bijective : Function.Bijective sym2RP1ToNonElliptic := by
  refine ⟨fun u₁ u₂ h => projPair_injective (congrArg Subtype.val h), fun x => ?_⟩
  obtain ⟨u, hu⟩ := projPair_surjective_nonElliptic x.1 x.2
  exact ⟨u, Subtype.ext hu⟩

private def sym2MapEquiv {α β : Type*} (e : α ≃ β) : Sym2 α ≃ Sym2 β where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv u := Sym2.ind (fun a b => by
    change s(e.symm (e a), e.symm (e b)) = s(a, b)
    simp) u
  right_inv u := Sym2.ind (fun a b => by
    change s(e (e.symm a), e (e.symm b)) = s(a, b)
    simp) u

/-- **Proved:** Exact bijection between unordered pairs of points on `InviolateCircle` and the
non-elliptic locus `{x ∈ FoundingSpace | IsNull x ∨ IsHyperbolic x}`.
**Intuition:** Realizes the closed Möbius band `Sym²(C₀)` intrinsically inside `ℙ(𝔰𝔩₂(ℝ))` as
the union of the null circle and the hyperbolic interior. -/
noncomputable def mobiusPairEquiv :
    Sym2 InviolateCircle ≃ {x : FoundingSpace // IsNull x ∨ IsHyperbolic x} :=
  (sym2MapEquiv circleEquivRP1).trans
    (Equiv.ofBijective sym2RP1ToNonElliptic sym2RP1ToNonElliptic_bijective)

private theorem mobiusPairEquiv_mk_val (x y : InviolateCircle) :
    (mobiusPairEquiv s(x, y)).1 = projPair s(circleEquivRP1 x, circleEquivRP1 y) := rfl

/-- **Proved:** `mobiusPairEquiv` is strictly `GL₂(ℝ)`-equivariant. -/
@[unconditional]
theorem mobiusPairEquiv_equivariant (g : GL (Fin 2) ℝ) (u : Sym2 InviolateCircle) :
    g • (mobiusPairEquiv u).1 = (mobiusPairEquiv (Sym2.map (g • ·) u)).1 := by
  induction u using Sym2.ind with
  | _ x y =>
    change g • (mobiusPairEquiv s(x, y)).1 = (mobiusPairEquiv s(g • x, g • y)).1
    rw [mobiusPairEquiv_mk_val, mobiusPairEquiv_mk_val,
      projPair_equivariant, circleEquivRP1_equivariant, circleEquivRP1_equivariant]

/-- **Proved:** Under `mobiusPairEquiv`, the diagonal `Set.range (diagEmbed InviolateCircle)`
corresponds identically to `IsNull`, and its complement corresponds identically to `IsHyperbolic`.
**Intuition:** Links Principle III's combinatorial diagonal boundary directly to the `det = 0`
null circle inside `ℙ(𝔰𝔩₂(ℝ))`. -/
@[unconditional]
theorem mobiusPairEquiv_diag_iff (u : Sym2 InviolateCircle) :
    (IsNull (mobiusPairEquiv u).1 ↔ u ∈ Set.range (diagEmbed InviolateCircle)) ∧
    (IsHyperbolic (mobiusPairEquiv u).1 ↔ u ∉ Set.range (diagEmbed InviolateCircle)) := by
  induction u using Sym2.ind with
  | _ x y =>
    have hdiag : IsNull (mobiusPairEquiv s(x, y)).1 ↔ s(x, y) ∈ Set.range (diagEmbed InviolateCircle) := by
      rw [mobiusPairEquiv_mk_val, (projPair_regime_iff _).1, Sym2.mk_isDiag_iff,
        circleEquivRP1.injective.eq_iff, distinct_pair_not_on_diag]
    have hhyp : IsHyperbolic (mobiusPairEquiv s(x, y)).1 ↔
        s(x, y) ∉ Set.range (diagEmbed InviolateCircle) := by
      rw [mobiusPairEquiv_mk_val, (projPair_regime_iff _).2.1, Sym2.mk_isDiag_iff,
        circleEquivRP1.injective.eq_iff, distinct_pair_not_on_diag]
    exact ⟨hdiag, hhyp⟩

/-! ## Section 5: Zero Marks & Zero Scales on `InviolateCircle` (Principle II) -/

/-- Build an element of `GL (Fin 2) ℝ` from entries `a, b, c, d` with `a * d - b * c ≠ 0`. -/
noncomputable def glOfEntries (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) : GL (Fin 2) ℝ :=
  ⟨!![a, b; c, d], (a * d - b * c)⁻¹ • !![d, -b; -c, a],
    by ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two]
       · exact (by ring : _ = (a * d - b * c)⁻¹ * (a * d - b * c)).trans (inv_mul_cancel₀ hdet)
       · ring
       · ring
       · exact (by ring : _ = (a * d - b * c)⁻¹ * (a * d - b * c)).trans (inv_mul_cancel₀ hdet),
    by ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two]
       · exact (by ring : _ = (a * d - b * c)⁻¹ * (a * d - b * c)).trans (inv_mul_cancel₀ hdet)
       · ring
       · ring
       · exact (by ring : _ = (a * d - b * c)⁻¹ * (a * d - b * c)).trans (inv_mul_cancel₀ hdet)⟩

private theorem exists_gl_sends_triple_to_std {p1 p2 p3 : RP1}
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    ∃ g : GL (Fin 2) ℝ,
      mobiusAct g p1 = some 0 ∧ mobiusAct g p2 = some 1 ∧ mobiusAct g p3 = none := by
  cases p1 with
  | none =>
    cases p2 with
    | none => exact absurd rfl h12
    | some b =>
      cases p3 with
      | none => exact absurd rfl h13
      | some c =>
        have hbc : b ≠ c := fun h => h23 (congrArg some h)
        have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
        let g := glOfEntries 0 (b - c) 1 (-c) (fun h => hcb (by linarith))
        refine ⟨g, ?_, ?_, ?_⟩
        · rw [mobiusAct_eq_mobiusP1]; simp [g, glOfEntries, mobiusP1]
        · rw [mobiusAct_eq_mobiusP1]
          have hden : 1 * b + -c = b - c := by ring
          simp only [g, glOfEntries, mobiusP1, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, hden, sub_ne_zero.mpr hbc, ↓reduceIte,
            zero_mul, zero_add, div_self (sub_ne_zero.mpr hbc)]
        · rw [mobiusAct_eq_mobiusP1]
          simp [g, glOfEntries, mobiusP1]
  | some a =>
    cases p2 with
    | none =>
      cases p3 with
      | none => exact absurd rfl h23
      | some c =>
        have hac : a ≠ c := fun h => h13 (congrArg some h)
        have hne : a - c ≠ 0 := sub_ne_zero.mpr hac
        let g := glOfEntries 1 (-a) 1 (-c) (fun h => hne (by linarith))
        refine ⟨g, ?_, ?_, ?_⟩
        · rw [mobiusAct_eq_mobiusP1]
          simp only [g, glOfEntries, mobiusP1, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
            show a + -c = a - c by ring, hne, ↓reduceIte, add_neg_cancel, zero_div]
        · rw [mobiusAct_eq_mobiusP1]
          simp [g, glOfEntries, mobiusP1]
        · rw [mobiusAct_eq_mobiusP1]
          simp [g, glOfEntries, mobiusP1]
    | some b =>
      cases p3 with
      | none =>
        have hab : a ≠ b := fun h => h12 (congrArg some h)
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        let g := glOfEntries 1 (-a) 0 (b - a) (fun h => hba (by linarith))
        refine ⟨g, ?_, ?_, ?_⟩
        · rw [mobiusAct_eq_mobiusP1]
          simp [g, glOfEntries, mobiusP1, hba]
        · rw [mobiusAct_eq_mobiusP1]
          simp [g, glOfEntries, mobiusP1, hba, show b + -a = b - a by ring]
        · rw [mobiusAct_eq_mobiusP1]
          simp [g, glOfEntries, mobiusP1]
      | some c =>
        have hab : a ≠ b := fun h => h12 (congrArg some h)
        have hac : a ≠ c := fun h => h13 (congrArg some h)
        have hbc : b ≠ c := fun h => h23 (congrArg some h)
        have h := pgl2_crossMap_sends_triple hab hac hbc
        refine ⟨glOfEntries (b - c) (-a * (b - c)) (b - a) (-c * (b - a)) h.1, ?_, ?_, ?_⟩
        · rw [mobiusAct_eq_mobiusP1]; simpa [glOfEntries] using h.2.1
        · rw [mobiusAct_eq_mobiusP1]; simpa [glOfEntries] using h.2.2.1
        · rw [mobiusAct_eq_mobiusP1]; simpa [glOfEntries] using h.2.2.2.1

private theorem rp1_three_point_fix_trivial {p1 p2 p3 : RP1}
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) (g : GL (Fin 2) ℝ)
    (hf1 : mobiusAct g p1 = p1) (hf2 : mobiusAct g p2 = p2) (hf3 : mobiusAct g p3 = p3) :
    ∀ p : RP1, mobiusAct g p = p := by
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_gl_sends_triple_to_std h12 h13 h23
  let h := k * g * k⁻¹
  have hhk : h * k = k * g := by simp [h]
  have hh0 : mobiusAct h (some 0) = some 0 := by
    rw [← hk1, ← mobiusAct_mul, hhk, mobiusAct_mul, hf1, hk1]
  have hh1 : mobiusAct h (some 1) = some 1 := by
    rw [← hk2, ← mobiusAct_mul, hhk, mobiusAct_mul, hf2, hk2]
  have hhinf : mobiusAct h none = none := by
    rw [← hk3, ← mobiusAct_mul, hhk, mobiusAct_mul, hf3, hk3]
  have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 ≠ 0 := by
    have hd : Matrix.det h.1 ≠ 0 := by
      intro hz
      have h1 : Matrix.det h.1 * Matrix.det h.inv = 1 := by
        rw [← Matrix.det_mul, h.val_inv, Matrix.det_one]
      rw [hz, zero_mul] at h1
      norm_num at h1
    simpa [Matrix.det_fin_two] using hd
  rw [mobiusAct_eq_mobiusP1] at hh0 hh1 hhinf
  have hfix := (pgl2_three_point_stabilizer_trivial hdet hh0 hh1 hhinf).2.2.2.2
  intro p
  have hkp : mobiusAct h (mobiusAct k p) = mobiusAct k p := by
    rw [mobiusAct_eq_mobiusP1]; exact hfix (mobiusAct k p)
  have hkg : mobiusAct k (mobiusAct g p) = mobiusAct k p := by
    have heq : h * k = k * g := by simp [h]
    calc mobiusAct k (mobiusAct g p) = mobiusAct (k * g) p := (mobiusAct_mul k g p).symm
      _ = mobiusAct (h * k) p := by rw [heq]
      _ = mobiusAct h (mobiusAct k p) := mobiusAct_mul h k p
      _ = mobiusAct k p := hkp
  exact mobiusAct_injective k hkg

/-- **Proved:** `GL (Fin 2) ℝ` acts sharply 3-transitively on `InviolateCircle`: any distinct
triple maps to any other distinct triple, and any element fixing three distinct points fixes
every point of `InviolateCircle`.
**Intuition:** Every triple of points on `C₀` is equivalent to every other, leaving no residual
symmetry that could preserve a fourth mark or calibration scale. -/
@[unconditional]
theorem inviolateCircle_sharply_three_transitive :
    (∀ (p₁ p₂ p₃ q₁ q₂ q₃ : InviolateCircle),
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      ∃ g : GL (Fin 2) ℝ, g • p₁ = q₁ ∧ g • p₂ = q₂ ∧ g • p₃ = q₃) ∧
    (∀ (p₁ p₂ p₃ : InviolateCircle) (g : GL (Fin 2) ℝ),
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      g • p₁ = p₁ → g • p₂ = p₂ → g • p₃ = p₃ →
      ∀ x : InviolateCircle, g • x = x) := by
  constructor
  · intro p₁ p₂ p₃ q₁ q₂ q₃ hp12 hp13 hp23 hq12 hq13 hq23
    have hinj := circleEquivRP1.injective
    obtain ⟨g₁, hg11, hg12, hg13⟩ :=
      exists_gl_sends_triple_to_std (hinj.ne hp12) (hinj.ne hp13) (hinj.ne hp23)
    obtain ⟨g₂, hg21, hg22, hg23⟩ :=
      exists_gl_sends_triple_to_std (hinj.ne hq12) (hinj.ne hq13) (hinj.ne hq23)
    refine ⟨g₂⁻¹ * g₁, ?_, ?_, ?_⟩
    · apply hinj; rw [circleEquivRP1_equivariant, mobiusAct_mul, hg11, ← hg21,
        ← mobiusAct_mul, inv_mul_cancel, mobiusAct_one]
    · apply hinj; rw [circleEquivRP1_equivariant, mobiusAct_mul, hg12, ← hg22,
        ← mobiusAct_mul, inv_mul_cancel, mobiusAct_one]
    · apply hinj; rw [circleEquivRP1_equivariant, mobiusAct_mul, hg13, ← hg23,
        ← mobiusAct_mul, inv_mul_cancel, mobiusAct_one]
  · intro p₁ p₂ p₃ g hp12 hp13 hp23 h1 h2 h3 x
    have hinj := circleEquivRP1.injective
    have hf1 : mobiusAct g (circleEquivRP1 p₁) = circleEquivRP1 p₁ := by
      rw [← circleEquivRP1_equivariant, h1]
    have hf2 : mobiusAct g (circleEquivRP1 p₂) = circleEquivRP1 p₂ := by
      rw [← circleEquivRP1_equivariant, h2]
    have hf3 : mobiusAct g (circleEquivRP1 p₃) = circleEquivRP1 p₃ := by
      rw [← circleEquivRP1_equivariant, h3]
    apply hinj
    rw [circleEquivRP1_equivariant]
    exact rp1_three_point_fix_trivial (hinj.ne hp12) (hinj.ne hp13) (hinj.ne hp23) g
      hf1 hf2 hf3 (circleEquivRP1 x)

private theorem rp1_exists_third (p q : RP1) : ∃ r : RP1, r ≠ p ∧ r ≠ q := by
  cases p with
  | none =>
    cases q with
    | none => exact ⟨some 0, by simp, by simp⟩
    | some b => exact ⟨some (b + 1), by simp, fun h => by linarith [Option.some.inj h]⟩
  | some a =>
    cases q with
    | none => exact ⟨some (a + 1), fun h => by linarith [Option.some.inj h], by simp⟩
    | some b => exact ⟨none, by simp, by simp⟩

/-- **Proved:** `GL (Fin 2) ℝ` acting on `InviolateCircle` satisfies Principle II's
`NoDistinguishedOriginOrScale`.
**Intuition:** The null circle of `ℙ(𝔰𝔩₂(ℝ))` carries neither a preferred origin nor an
intrinsic scale fixed by two points. -/
@[unconditional]
theorem inviolateCircle_no_origin_or_scale :
    NoDistinguishedOriginOrScale (GL (Fin 2) ℝ) InviolateCircle where
  two_transitive := by
    intro a b c d hab hcd
    obtain ⟨p3, hp3a, hp3b⟩ := rp1_exists_third (circleEquivRP1 a) (circleEquivRP1 b)
    obtain ⟨q3, hq3c, hq3d⟩ := rp1_exists_third (circleEquivRP1 c) (circleEquivRP1 d)
    let e := circleEquivRP1.symm p3
    let f := circleEquivRP1.symm q3
    have hea : a ≠ e := fun h => hp3a (by simpa [e] using congrArg circleEquivRP1 h.symm)
    have heb : b ≠ e := fun h => hp3b (by simpa [e] using congrArg circleEquivRP1 h.symm)
    have hfc : c ≠ f := fun h => hq3c (by simpa [f] using congrArg circleEquivRP1 h.symm)
    have hfd : d ≠ f := fun h => hq3d (by simpa [f] using congrArg circleEquivRP1 h.symm)
    obtain ⟨g, hga, hgb, _⟩ :=
      inviolateCircle_sharply_three_transitive.1 a b e c d f hab hea heb hcd hfc hfd
    exact ⟨g, hga, hgb⟩
  nontrivial_two_point_stab := by
    intro a b hab
    let c := circleEquivRP1.symm (some 0)
    have hinj := circleEquivRP1.injective
    obtain ⟨r, hra, hrb⟩ := rp1_exists_third (circleEquivRP1 a) (circleEquivRP1 b)
    let e := circleEquivRP1.symm r
    have hea : a ≠ e := fun h => hra (by simpa [e] using congrArg circleEquivRP1 h.symm)
    have heb : b ≠ e := fun h => hrb (by simpa [e] using congrArg circleEquivRP1 h.symm)
    obtain ⟨k, hka, _, hkb⟩ :=
      exists_gl_sends_triple_to_std (hinj.ne hea) (hinj.ne hab) (hinj.ne heb.symm)
    have h2 := pgl2_two_point_stabilizer (2 : ℝ) (by norm_num)
    let d := glOfEntries 2 0 0 1 (by norm_num)
    let g := k⁻¹ * d * k
    have hd0 : mobiusAct d (some 0) = some 0 := by
      rw [mobiusAct_eq_mobiusP1]; simpa [d, glOfEntries] using h2.2.1
    have hdinf : mobiusAct d none = none := by
      rw [mobiusAct_eq_mobiusP1]; simpa [d, glOfEntries] using h2.2.2.1
    have hd1 : mobiusAct d (some 1) ≠ some 1 := by
      rw [mobiusAct_eq_mobiusP1]; simpa [d, glOfEntries] using h2.2.2.2.2 (by norm_num)
    refine ⟨g, ?_, ?_, circleEquivRP1.symm (mobiusAct k⁻¹ (some 1)), ?_⟩
    · apply hinj
      rw [circleEquivRP1_equivariant]
      change mobiusAct (k⁻¹ * d * k) (circleEquivRP1 a) = circleEquivRP1 a
      rw [mul_assoc, mobiusAct_mul, mobiusAct_mul, hka, hd0, ← hka, ← mobiusAct_mul,
        inv_mul_cancel, mobiusAct_one]
    · apply hinj
      rw [circleEquivRP1_equivariant]
      change mobiusAct (k⁻¹ * d * k) (circleEquivRP1 b) = circleEquivRP1 b
      rw [mul_assoc, mobiusAct_mul, mobiusAct_mul, hkb, hdinf, ← hkb, ← mobiusAct_mul,
        inv_mul_cancel, mobiusAct_one]
    · intro hfix
      have hact := congrArg circleEquivRP1 hfix
      rw [circleEquivRP1_equivariant, Equiv.apply_symm_apply] at hact
      have heq : mobiusAct d (some 1) = some 1 := by
        apply mobiusAct_injective k⁻¹
        calc mobiusAct k⁻¹ (mobiusAct d (some 1))
            = mobiusAct k⁻¹ (mobiusAct d (mobiusAct k (mobiusAct k⁻¹ (some 1)))) := by
              rw [← mobiusAct_mul k k⁻¹, mul_inv_cancel, mobiusAct_one]
          _ = mobiusAct (k⁻¹ * d * k) (mobiusAct k⁻¹ (some 1)) := by
              rw [mobiusAct_mul, mobiusAct_mul]
          _ = mobiusAct k⁻¹ (some 1) := hact
      exact hd1 heq

/-! ## Section 6: Join `FoundingSpace` ↔ `F2` (Exact Bijection `EllipticDisk ≃ UpperHalfPlane`) -/

/-- The complex upper half-plane `ℍ⁺ = {z ∈ ℂ | 0 < z.im}`. -/
abbrev UpperHalfPlane : Type := {z : ℂ // 0 < z.im}

private noncomputable def ellInvSl2 (a c : ℝ) (hc : 0 < c) : Sl2NZ :=
  ⟨ellInv a c, (ellInv_basic a c hc).1, by
    intro h0
    have hd := (ellInv_basic a c hc).2.1
    rw [h0, Matrix.det_zero] at hd
    norm_num at hd⟩

private noncomputable def hPlusToElliptic (z : UpperHalfPlane) : EllipticDisk :=
  ⟨projMk (ellInvSl2 (z.1.re / z.1.im) (1 / z.1.im) (div_pos one_pos z.2)), by
    change 0 < (ellInv (z.1.re / z.1.im) (1 / z.1.im)).det
    rw [(ellInv_basic _ _ (div_pos one_pos z.2)).2.1]
    exact one_pos⟩

private theorem hPlusToElliptic_val (z : UpperHalfPlane) :
    (hPlusToElliptic z).1 =
      projMk (ellInvSl2 (z.1.re / z.1.im) (1 / z.1.im) (div_pos one_pos z.2)) := rfl

private theorem zPlus_of_re_im (z : UpperHalfPlane) :
    zPlus (z.1.re / z.1.im) (1 / z.1.im) = z.1 := by
  have hy : z.1.im ≠ 0 := ne_of_gt z.2
  have hyC : (z.1.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  unfold zPlus
  simp only [Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hyC]
  exact Complex.re_add_im z.1

private theorem zPlus_re_im {a c : ℝ} (hc : 0 < c) :
    (zPlus a c).re / (zPlus a c).im = a ∧ 1 / (zPlus a c).im = c := by
  have hcne := ne_of_gt hc
  have hre : (zPlus a c).re = a / c := by
    unfold zPlus
    rw [div_eq_mul_inv, show ((c : ℂ))⁻¹ = ((c⁻¹ : ℝ) : ℂ) by rw [Complex.ofReal_inv]]
    simp [Complex.mul_re]
    ring
  have him : (zPlus a c).im = 1 / c := by
    unfold zPlus
    rw [div_eq_mul_inv, show ((c : ℂ))⁻¹ = ((c⁻¹ : ℝ) : ℂ) by rw [Complex.ofReal_inv]]
    simp [Complex.mul_im]
  rw [hre, him]
  exact ⟨by field_simp [hcne], by field_simp [hcne]⟩

private theorem hPlusToElliptic_bijective : Function.Bijective hPlusToElliptic := by
  refine ⟨?_, ?_⟩
  · intro z₁ z₂ h
    have hproj : projMk (ellInvSl2 (z₁.1.re / z₁.1.im) (1 / z₁.1.im) (div_pos one_pos z₁.2)) =
        projMk (ellInvSl2 (z₂.1.re / z₂.1.im) (1 / z₂.1.im) (div_pos one_pos z₂.2)) :=
      congrArg Subtype.val h
    rcases Quotient.exact hproj with ⟨r, hr, hmat⟩
    have hc₁ : 0 < 1 / z₁.1.im := div_pos one_pos z₁.2
    have hc₂ : 0 < 1 / z₂.1.im := div_pos one_pos z₂.2
    have hdet : (1 : ℝ) = r ^ 2 * 1 := by
      have hd := congrArg Matrix.det hmat
      change (ellInv _ _).det = (r • ellInv _ _).det at hd
      rw [det_smul_sign, (ellInv_basic _ _ hc₁).2.1, (ellInv_basic _ _ hc₂).2.1] at hd
      exact hd
    have h10 : 1 / z₁.1.im = r * (1 / z₂.1.im) := by
      have := congrFun (congrFun hmat 1) 0
      simpa [ellInvSl2, ellInv] using this
    have hr_pos : 0 < r := by nlinarith
    have hr_one : r = 1 := by nlinarith
    rw [hr_one, one_smul] at hmat
    have ha_eq : z₁.1.re / z₁.1.im = z₂.1.re / z₂.1.im := by
      have := congrFun (congrFun hmat 0) 0
      simpa [ellInvSl2, ellInv] using this
    have hc_eq : 1 / z₁.1.im = 1 / z₂.1.im := by
      have := congrFun (congrFun hmat 1) 0
      simpa [ellInvSl2, ellInv] using this
    apply Subtype.ext
    rw [← zPlus_of_re_im z₁, ← zPlus_of_re_im z₂, ha_eq, hc_eq]
  · rintro ⟨x, hx⟩
    refine Quotient.inductionOn x (fun A hpos => ?_) hx
    have hpos' : 0 < Matrix.det A.1 := hpos
    have h11 : A.1 1 1 = -A.1 0 0 := by
      have htr := A.2.1
      simp [Matrix.trace_fin_two] at htr
      linarith
    have h10_ne : A.1 1 0 ≠ 0 := by
      intro h0
      have hd : Matrix.det A.1 = -(A.1 0 0) ^ 2 := by
        simp [Matrix.det_fin_two, h0, h11]; ring
      nlinarith [sq_nonneg (A.1 0 0)]
    let ε : ℝ := if 0 < A.1 1 0 then 1 else -1
    have hε_sq : ε ^ 2 = 1 := by simp only [ε]; split_ifs <;> norm_num
    let s : ℝ := ε / Real.sqrt (Matrix.det A.1)
    have hsq_pos : 0 < Real.sqrt (Matrix.det A.1) := Real.sqrt_pos.mpr hpos'
    have hs_ne : s ≠ 0 := by
      apply div_ne_zero
      · simp only [ε]; split_ifs <;> norm_num
      · exact ne_of_gt hsq_pos
    let B : Matrix (Fin 2) (Fin 2) ℝ := s • A.1
    have hB_tr : B.trace = 0 := by rw [Matrix.trace_smul, A.2.1, smul_zero]
    have hB_det : B.det = 1 := by
      rw [det_smul_sign]
      simp only [s, div_pow, hε_sq, Real.sq_sqrt (le_of_lt hpos')]
      exact div_mul_cancel₀ 1 (ne_of_gt hpos')
    have hB_10 : 0 < B 1 0 := by
      simp only [B, Matrix.smul_apply, smul_eq_mul, s, ε]
      split_ifs with hlt
      · exact mul_pos (div_pos one_pos hsq_pos) hlt
      · have hneg : A.1 1 0 < 0 := lt_of_le_of_ne (not_lt.mp hlt) h10_ne
        have : -1 / Real.sqrt (Matrix.det A.1) < 0 := div_neg_of_neg_of_pos (by norm_num) hsq_pos
        exact mul_pos_of_neg_of_neg this hneg
    have hBell : B = ellInv (B 0 0) (B 1 0) :=
      ellInv_of_traceless_det_one B hB_tr hB_det hB_10
    let z : UpperHalfPlane := ⟨zPlus (B 0 0) (B 1 0), (ellInv_basic (B 0 0) (B 1 0) hB_10).2.2.2.2.1⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    rw [hPlusToElliptic_val]
    rcases zPlus_re_im hB_10 with ⟨hre, him⟩
    apply Quotient.sound
    refine ⟨s, hs_ne, ?_⟩
    change ellInv (z.1.re / z.1.im) (1 / z.1.im) = B
    simp only [z] at hre him ⊢
    rw [hre, him, ← hBell]

/-- **Proved:** Exact bijection `EllipticDisk ≃ UpperHalfPlane` identifying the positive-determinant
stratum of `ℙ(𝔰𝔩₂(ℝ))` with the complex upper half-plane `ℍ⁺`.
**Intuition:** Every projective elliptic line selects a unique complex structure in `ℍ⁺`, linking
the founding object `ℙ(𝔰𝔩₂(ℝ))` directly to node `F2`. -/
noncomputable def ellipticDiskEquivHPlus : EllipticDisk ≃ UpperHalfPlane :=
  (Equiv.ofBijective hPlusToElliptic hPlusToElliptic_bijective).symm

@[simp]
theorem ellipticDiskEquivHPlus_symm_val (z : UpperHalfPlane) :
    (ellipticDiskEquivHPlus.symm z).1 =
      projMk (ellInvSl2 (z.1.re / z.1.im) (1 / z.1.im) (div_pos one_pos z.2)) := rfl

private theorem mobiusC_smul (t : ℝ) (ht : t ≠ 0) (g : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    mobiusC (t • g) z = mobiusC g z := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  unfold mobiusC
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [show (t : ℂ) * (g 0 0 : ℂ) * z + (t : ℂ) * (g 0 1 : ℂ) =
        (t : ℂ) * ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) by ring,
      show (t : ℂ) * (g 1 0 : ℂ) * z + (t : ℂ) * (g 1 1 : ℂ) =
        (t : ℂ) * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) by ring,
      mul_div_mul_left _ _ htC]

private theorem conjMat_eq_scale_conj {t : ℝ} (ht : t ≠ 0) (g : GL (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    conjMat g A = (t • g.1) * A * (t • g.1)⁻¹ := by
  have hdet : Matrix.det g.1 ≠ 0 := by
    intro h0
    have h1 : Matrix.det g.1 * Matrix.det g.inv = 1 := by
      rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
    rw [h0, zero_mul] at h1
    norm_num at h1
  have hginv : g.inv = g.1⁻¹ := (Matrix.inv_eq_right_inv g.val_inv).symm
  have hts_inv : (t • g.1)⁻¹ = t⁻¹ • g.1⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht, one_smul,
      Matrix.mul_nonsing_inv g.1 (by simp [hdet])]
  rw [conjMat, hginv, hts_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- **Proved:** Exact holomorphic equivariance of `ellipticDiskEquivHPlus` under all
orientation-preserving elements `g : GL (Fin 2) ℝ` with `0 < Matrix.det g.1` (including `SL₂(ℝ)`).
**Intuition:** Orientation-preserving projective motions act on `ℍ⁺` by standard Möbius
transformations without switching complex sheets. -/
@[unconditional]
theorem ellipticDiskEquivHPlus_gl2_pos_equivariant (g : GL (Fin 2) ℝ)
    (hg : 0 < Matrix.det g.1) (x : EllipticDisk) :
    (ellipticDiskEquivHPlus (g • x)).1 = mobiusC g.1 (ellipticDiskEquivHPlus x).1 := by
  let z := ellipticDiskEquivHPlus x
  let a := z.1.re / z.1.im
  let c := 1 / z.1.im
  have hc : 0 < c := div_pos one_pos z.2
  let t : ℝ := 1 / Real.sqrt (Matrix.det g.1)
  have hsq : 0 < Real.sqrt (Matrix.det g.1) := Real.sqrt_pos.mpr hg
  have ht : t ≠ 0 := div_ne_zero one_ne_zero (ne_of_gt hsq)
  let g0 := t • g.1
  have hg0_det : g0.det = 1 := by
    rw [det_smul_sign]
    simp only [t, div_pow, one_pow, Real.sq_sqrt (le_of_lt hg)]
    exact div_mul_cancel₀ 1 (ne_of_gt hg)
  have heq := ellInv_sl2_equivariance (a := a) hc g0 hg0_det
  let J' := g0 * ellInv a c * g0⁻¹
  have hJ'_tr : J'.trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul g0 (by simp [hg0_det]), one_mul, (ellInv_basic a c hc).1]
  have hJ'_det : J'.det = 1 := by
    simp [J', Matrix.det_mul, Matrix.det_nonsing_inv, hg0_det, (ellInv_basic a c hc).2.1]
  have hJ'_ell : J' = ellInv (J' 0 0) (J' 1 0) :=
    ellInv_of_traceless_det_one J' hJ'_tr hJ'_det heq.2.1
  let w : UpperHalfPlane := ⟨zPlus (J' 0 0) (J' 1 0), (ellInv_basic _ _ heq.2.1).2.2.2.2.1⟩
  have hw_eq : w.1 = mobiusC g.1 z.1 := by
    have hzof : zOf J' = w.1 := by simp [zOf, zPlus, w]
    rw [← hzof, heq.2.2, zPlus_of_re_im z, mobiusC_smul t ht g.1 z.1]
  have hgx : ellipticDiskEquivHPlus.symm w = g • x := by
    apply Subtype.ext
    rw [ellipticDiskEquivHPlus_symm_val]
    have hx : x = ellipticDiskEquivHPlus.symm z := (Equiv.symm_apply_apply _ x).symm
    rw [hx]
    change projMk (ellInvSl2 (w.1.re / w.1.im) (1 / w.1.im) (div_pos one_pos w.2)) =
      g • projMk (ellInvSl2 a c hc)
    rcases zPlus_re_im heq.2.1 with ⟨hre, him⟩
    apply Quotient.sound
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    change ellInv (w.1.re / w.1.im) (1 / w.1.im) = conjMat g (ellInv a c)
    rw [show w.1 = zPlus (J' 0 0) (J' 1 0) from rfl, hre, him, ← hJ'_ell,
      conjMat_eq_scale_conj ht g (ellInv a c)]
  have hres : ellipticDiskEquivHPlus (g • x) = w := by
    rw [← hgx, Equiv.apply_symm_apply]
  rw [hres, hw_eq]

/-- **Proved:** Exact `SL₂(ℝ)` equivariance of `ellipticDiskEquivHPlus` (`Matrix.det g.1 = 1`). -/
@[unconditional]
theorem ellipticDiskEquivHPlus_sl2_equivariant (g : GL (Fin 2) ℝ)
    (hg : Matrix.det g.1 = 1) (x : EllipticDisk) :
    (ellipticDiskEquivHPlus (g • x)).1 = mobiusC g.1 (ellipticDiskEquivHPlus x).1 :=
  ellipticDiskEquivHPlus_gl2_pos_equivariant g (by rw [hg]; exact one_pos) x

/-- **Proved:** Exact anti-holomorphic sheet reversal of `ellipticDiskEquivHPlus` under all
orientation-reversing elements `g : GL (Fin 2) ℝ` with `Matrix.det g.1 < 0`
(including `det g.1 = -1`).
**Intuition:** Every orientation-reversing projective symmetry exchanges the two conjugate
complex sheets of the elliptic disk, mapping `z ↦ mobiusC g (star z)`. -/
@[unconditional]
theorem ellipticDiskEquivHPlus_gl2_reversal (g : GL (Fin 2) ℝ)
    (hg : Matrix.det g.1 < 0) (x : EllipticDisk) :
    (ellipticDiskEquivHPlus (g • x)).1 = mobiusC g.1 (star (ellipticDiskEquivHPlus x).1) := by
  let z := ellipticDiskEquivHPlus x
  let a := z.1.re / z.1.im
  let c := 1 / z.1.im
  have hc : 0 < c := div_pos one_pos z.2
  let t : ℝ := 1 / Real.sqrt (-Matrix.det g.1)
  have hneg_pos : 0 < -Matrix.det g.1 := by linarith
  have hsq : 0 < Real.sqrt (-Matrix.det g.1) := Real.sqrt_pos.mpr hneg_pos
  have ht : t ≠ 0 := div_ne_zero one_ne_zero (ne_of_gt hsq)
  let g0 := t • g.1
  have hg0_det : g0.det = -1 := by
    rw [det_smul_sign]
    simp only [t, div_pow, one_pow, Real.sq_sqrt (le_of_lt hneg_pos)]
    have hdne : Matrix.det g.1 ≠ 0 := ne_of_lt hg
    field_simp [hdne]
  have hrev := ellInv_gl2_orientation_reversal (a := a) hc g0 hg0_det
  let J' := g0 * ellInv a c * g0⁻¹
  have hJ'_tr : (-J').trace = 0 := by
    rw [Matrix.trace_neg, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul g0 (by simp [hg0_det]), one_mul, (ellInv_basic a c hc).1, neg_zero]
  have hJ'_det : (-J').det = 1 := by
    rw [Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul]
    simp [J', Matrix.det_mul, Matrix.det_nonsing_inv, hg0_det, (ellInv_basic a c hc).2.1]
  have hJ'_ell : -J' = ellInv ((-J') 0 0) ((-J') 1 0) :=
    ellInv_of_traceless_det_one (-J') hJ'_tr hJ'_det hrev.2.1
  let w : UpperHalfPlane := ⟨zPlus ((-J') 0 0) ((-J') 1 0), (ellInv_basic _ _ hrev.2.1).2.2.2.2.1⟩
  have hw_eq : w.1 = mobiusC g.1 (star z.1) := by
    have hzof : zOf (-J') = w.1 := by simp [zOf, zPlus, w]
    rw [← hzof, hrev.2.2, zPlus_of_re_im z, mobiusC_smul t ht g.1 (star z.1)]
  have hgx : ellipticDiskEquivHPlus.symm w = g • x := by
    apply Subtype.ext
    rw [ellipticDiskEquivHPlus_symm_val]
    have hx : x = ellipticDiskEquivHPlus.symm z := (Equiv.symm_apply_apply _ x).symm
    rw [hx]
    change projMk (ellInvSl2 (w.1.re / w.1.im) (1 / w.1.im) (div_pos one_pos w.2)) =
      g • projMk (ellInvSl2 a c hc)
    rcases zPlus_re_im hrev.2.1 with ⟨hre, him⟩
    apply Quotient.sound
    refine ⟨-1, by norm_num, ?_⟩
    rw [neg_one_smul]
    change ellInv (w.1.re / w.1.im) (1 / w.1.im) = -conjMat g (ellInv a c)
    rw [show w.1 = zPlus ((-J') 0 0) ((-J') 1 0) from rfl, hre, him, ← hJ'_ell,
      conjMat_eq_scale_conj ht g (ellInv a c)]
  have hres : ellipticDiskEquivHPlus (g • x) = w := by
    rw [← hgx, Equiv.apply_symm_apply]
  rw [hres, hw_eq]

/-! ## Section 7: Consolidated Headline Certificate -/

/-- **Proved:** Unconditional (`𝒱 = ∅`) headline certificate unifying `FoundingSpace := ℙ(𝔰𝔩₂(ℝ))`
with Node `F0` (`CircleAndMobiusPairs`), Node `F2` (`ProjectiveComplexification`), and
Principles II & III (`FoundingPrinciples`):
1. `FoundingSpace` splits exhaustively and exclusively into `InviolateCircle`, `MobiusInterior`,
   and `EllipticDisk`, invariant under the full scalar-trivial `PGL₂(ℝ)` action.
2. `mobiusAct` agrees identically with `mobiusP1`.
3. `circleEquivRP1 : InviolateCircle ≃ RP1` and
   `mobiusPairEquiv : Sym2 InviolateCircle ≃ {x | IsNull x ∨ IsHyperbolic x}` are strictly
   `GL₂(ℝ)`-equivariant and match `IsNull` with the diagonal `diagEmbed InviolateCircle`.
4. `GL (Fin 2) ℝ` acts sharply 3-transitively on `InviolateCircle`, witnessing
   `NoDistinguishedOriginOrScale (GL (Fin 2) ℝ) InviolateCircle`.
5. `ellipticDiskEquivHPlus : EllipticDisk ≃ UpperHalfPlane` is holomorphic-equivariant for
   `det g.1 > 0` and anti-holomorphic sheet-reversing for `det g.1 < 0`.

**Intuition:** Packages the entire mark-free, scale-free singular founding object and its
exact `PGL₂(ℝ)`-equivariant bridges to the circle/Möbius band and complex upper half-plane in
one kernel-checked statement. -/
@[unconditional]
theorem singular_founder_headline :
    -- 1. Partition & full PGL₂(ℝ) symmetry
    (∀ x : FoundingSpace, IsHyperbolic x ∨ IsNull x ∨ IsElliptic x) ∧
    (∀ (c : ℝ) (hc : c ≠ 0) (x : FoundingSpace), scalarGL c hc • x = x) ∧
    (∀ (g : GL (Fin 2) ℝ) (x : FoundingSpace),
      (IsNull (g • x) ↔ IsNull x) ∧
      (IsHyperbolic (g • x) ↔ IsHyperbolic x) ∧
      (IsElliptic (g • x) ↔ IsElliptic x)) ∧
    -- 2. Unified Möbius actions (F0 ↔ F2)
    (∀ (g : GL (Fin 2) ℝ) (p : RP1),
      mobiusAct g p = mobiusP1 (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) p) ∧
    -- 3. Equivariant bridges FoundingSpace ↔ F0
    (∀ (g : GL (Fin 2) ℝ) (x : InviolateCircle),
      circleEquivRP1 (g • x) = mobiusAct g (circleEquivRP1 x)) ∧
    (∀ (g : GL (Fin 2) ℝ) (u : Sym2 InviolateCircle),
      g • (mobiusPairEquiv u).1 = (mobiusPairEquiv (Sym2.map (g • ·) u)).1) ∧
    (∀ u : Sym2 InviolateCircle,
      IsNull (mobiusPairEquiv u).1 ↔ u ∈ Set.range (diagEmbed InviolateCircle)) ∧
    -- 4. Principle II: zero marks & zero scales on InviolateCircle
    Nonempty (NoDistinguishedOriginOrScale (GL (Fin 2) ℝ) InviolateCircle) ∧
    -- 5. Equivariant bridge FoundingSpace ↔ F2
    (∀ (g : GL (Fin 2) ℝ) (x : EllipticDisk),
      0 < Matrix.det g.1 →
      (ellipticDiskEquivHPlus (g • x)).1 = mobiusC g.1 (ellipticDiskEquivHPlus x).1) ∧
    (∀ (g : GL (Fin 2) ℝ) (x : EllipticDisk),
      Matrix.det g.1 < 0 →
      (ellipticDiskEquivHPlus (g • x)).1 = mobiusC g.1 (star (ellipticDiskEquivHPlus x).1)) :=
  ⟨foundingSpace_partition,
   scalar_acts_trivially,
   smul_preserves_regimes,
   mobiusAct_eq_mobiusP1,
   circleEquivRP1_equivariant,
   mobiusPairEquiv_equivariant,
   fun u => (mobiusPairEquiv_diag_iff u).1,
   ⟨inviolateCircle_no_origin_or_scale⟩,
   fun g x hg => ellipticDiskEquivHPlus_gl2_pos_equivariant g hg x,
   fun g x hg => ellipticDiskEquivHPlus_gl2_reversal g hg x⟩

end UniversalRelativityCert.FoundingObject.SingularFounder
