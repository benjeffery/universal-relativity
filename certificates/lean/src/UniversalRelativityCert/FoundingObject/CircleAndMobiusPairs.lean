import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# Founding Circle `ℝP¹`, Möbius Pairs, and the `𝔰𝔩₂(ℝ)` Trichotomy (Node F0)

**Proved:** Formalizes the founding projective line `RP1 := Option ℝ`, the traceless nonzero
matrix assignment `pairMatrix : RP1 → RP1 → Matrix (Fin 2) (Fin 2) ℝ` lifted to unordered pairs
`pairMatrixSym2 : Sym2 RP1 → Matrix (Fin 2) (Fin 2) ℝ`, its projective injectivity, the
determinant partition (`det < 0` on distinct pairs, `det = 0` on the diagonal circle, and strict
disjointness from `det > 0`), full `GL₂(ℝ)`/`PGL₂(ℝ)` conjugation covariance via the Möbius
action on `RP1` (including orientation-reversing elements with `det g < 0`), the mutually
exclusive `𝔰𝔩₂(ℝ)` determinant trichotomy, and single-crossing incidence of Möbius lines
`lineAt p = {u | p ∈ u}`.

**Intuition:** Models the founding circle `C₀ ≅ ℝP¹`, the open Möbius band `M°` of distinct
unordered pairs, and the disjoint elliptic disk `D²` of complex structures as the three
`PGL₂(ℝ)`-invariant determinant regimes of `𝔰𝔩₂(ℝ)`.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.FoundingObject.CircleAndMobiusPairs

open Matrix

/-! ## 1. Founding Circle `RP1` and Möbius Pair Matrices -/

/-- The real projective line `ℝP¹ = ℝ ∪ {∞}`, with `none` representing `∞` and `some a`
representing `a ∈ ℝ`. -/
abbrev RP1 := Option ℝ

/-- Representative traceless `2 × 2` real matrix attached to a pair of points on `RP1`.
The affine pair `(a, b)` maps to `!![a + b, -2ab; 2, -(a + b)]`; `(a, ∞)` and `(∞, a)` map to
`!![1, -2a; 0, -1]`; and `(∞, ∞)` maps to the nilpotent matrix `!![0, 1; 0, 0]`. -/
def pairMatrix : RP1 → RP1 → Matrix (Fin 2) (Fin 2) ℝ
  | some a, some b => !![a + b, -2 * a * b; 2, -(a + b)]
  | some a, none => !![1, -2 * a; 0, -1]
  | none, some a => !![1, -2 * a; 0, -1]
  | none, none => !![0, 1; 0, 0]

/-- Symmetry of `pairMatrix` in its two `RP1` arguments. -/
theorem pairMatrix_symm (p q : RP1) : pairMatrix p q = pairMatrix q p := by
  cases p with
  | none => cases q <;> rfl
  | some a =>
    cases q with
    | none => rfl
    | some b =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pairMatrix] <;> ring

/-- **Proved:** Lifts `pairMatrix` from ordered pairs to unordered pairs `Sym2 RP1`.

**Intuition:** Assigns each point of the closed Möbius band `M = M° ⊔ C₀` a representative line
in `𝔰𝔩₂(ℝ) \ {0}`. -/
def pairMatrixSym2 : Sym2 RP1 → Matrix (Fin 2) (Fin 2) ℝ :=
  Sym2.lift ⟨pairMatrix, pairMatrix_symm⟩

@[simp]
theorem pairMatrixSym2_mk (p q : RP1) : pairMatrixSym2 s(p, q) = pairMatrix p q := rfl

/-- **Proved:** Every `pairMatrix p q` has zero trace. -/
@[unconditional]
theorem pairMatrix_trace_zero (p q : RP1) : Matrix.trace (pairMatrix p q) = 0 := by
  cases p <;> cases q <;> simp [pairMatrix, Matrix.trace, Matrix.diag]

/-- **Proved:** Every `pairMatrixSym2 u` has zero trace. -/
@[unconditional]
theorem pairMatrixSym2_trace_zero (u : Sym2 RP1) : Matrix.trace (pairMatrixSym2 u) = 0 :=
  Sym2.ind pairMatrix_trace_zero u

/-- **Proved:** Every `pairMatrix p q` is nonzero. -/
@[unconditional]
theorem pairMatrix_ne_zero (p q : RP1) : pairMatrix p q ≠ 0 := by
  intro h
  cases p <;> cases q
  · have h01 := congrFun (congrFun h 0) 1
    norm_num [pairMatrix] at h01
  · have h00 := congrFun (congrFun h 0) 0
    norm_num [pairMatrix] at h00
  · have h00 := congrFun (congrFun h 0) 0
    norm_num [pairMatrix] at h00
  · have h10 := congrFun (congrFun h 1) 0
    norm_num [pairMatrix] at h10

/-- **Proved:** Every `pairMatrixSym2 u` is nonzero. -/
@[unconditional]
theorem pairMatrixSym2_ne_zero (u : Sym2 RP1) : pairMatrixSym2 u ≠ 0 :=
  Sym2.ind pairMatrix_ne_zero u

/-- **Proved:** For finite points `a, b ∈ ℝ`, `det (pairMatrix (some a) (some b)) = -(a - b)^2`. -/
@[unconditional]
theorem pairMatrix_det_formula_fin (a b : ℝ) :
    Matrix.det (pairMatrix (some a) (some b)) = -(a - b) ^ 2 := by
  simp [pairMatrix, Matrix.det_fin_two]
  ring

/-- **Proved:** For any finite point `a ∈ ℝ`, `det (pairMatrix (some a) none) = -1`. -/
@[unconditional]
theorem pairMatrix_det_formula_some_none (a : ℝ) :
    Matrix.det (pairMatrix (some a) none) = -1 := by
  simp [pairMatrix, Matrix.det_fin_two]

/-- **Proved:** For any finite point `a ∈ ℝ`, `det (pairMatrix none (some a)) = -1`. -/
@[unconditional]
theorem pairMatrix_det_formula_none_some (a : ℝ) :
    Matrix.det (pairMatrix none (some a)) = -1 := by
  simp [pairMatrix, Matrix.det_fin_two]

/-- **Proved:** At the point at infinity, `det (pairMatrix none none) = 0`. -/
@[unconditional]
theorem pairMatrix_det_formula_none_none :
    Matrix.det (pairMatrix none none) = 0 := by
  simp [pairMatrix, Matrix.det_fin_two]

/-- **Proved:** Every `pairMatrix p q` has nonpositive determinant. -/
@[unconditional]
theorem pairMatrix_det_nonpos (p q : RP1) : Matrix.det (pairMatrix p q) ≤ 0 := by
  cases p with
  | none =>
    cases q with
    | none => rw [pairMatrix_det_formula_none_none]
    | some b => rw [pairMatrix_det_formula_none_some]; norm_num
  | some a =>
    cases q with
    | none => rw [pairMatrix_det_formula_some_none]; norm_num
    | some b => rw [pairMatrix_det_formula_fin]; nlinarith [sq_nonneg (a - b)]

/-- **Proved:** Every `pairMatrixSym2 u` has nonpositive determinant. -/
@[unconditional]
theorem pairMatrixSym2_det_nonpos (u : Sym2 RP1) : Matrix.det (pairMatrixSym2 u) ≤ 0 :=
  Sym2.ind pairMatrix_det_nonpos u

/-- **Proved:** `det (pairMatrix p q) = 0` holds if and only if `p = q`.

**Intuition:** The zero-determinant cone inside `pairMatrixSym2` coincides precisely with the
inviolate diagonal circle `C₀`. -/
@[unconditional]
theorem pairMatrix_det_eq_zero_iff (p q : RP1) :
    Matrix.det (pairMatrix p q) = 0 ↔ p = q := by
  cases p with
  | none =>
    cases q with
    | none => simp [pairMatrix_det_formula_none_none]
    | some b => simp [pairMatrix_det_formula_none_some]
  | some a =>
    cases q with
    | none => simp [pairMatrix_det_formula_some_none]
    | some b =>
      rw [pairMatrix_det_formula_fin]
      constructor
      · intro h
        have hsq : (a - b) ^ 2 = 0 := by linarith
        have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        exact congrArg some hab
      · intro h
        have hab : a = b := Option.some.inj h
        simp [hab]

/-- **Proved:** `det (pairMatrixSym2 u) = 0` holds if and only if `u` lies on the diagonal
`u.IsDiag`. -/
@[unconditional]
theorem pairMatrixSym2_det_eq_zero_iff_isDiag (u : Sym2 RP1) :
    Matrix.det (pairMatrixSym2 u) = 0 ↔ u.IsDiag := by
  refine Sym2.ind ?_ u
  intro p q
  rw [pairMatrixSym2_mk, pairMatrix_det_eq_zero_iff, Sym2.mk_isDiag_iff]

/-- **Proved:** `det (pairMatrix p q) < 0` holds if and only if `p ≠ q`.

**Intuition:** Distinct unordered pairs populate the open Möbius band `M°` characterized by
`det < 0`. -/
@[unconditional]
theorem pairMatrix_det_lt_zero_iff (p q : RP1) :
    Matrix.det (pairMatrix p q) < 0 ↔ p ≠ q := by
  constructor
  · intro hlt heq
    have h0 : Matrix.det (pairMatrix p q) = 0 := (pairMatrix_det_eq_zero_iff p q).mpr heq
    linarith
  · intro hne
    have hle := pairMatrix_det_nonpos p q
    have hne0 : Matrix.det (pairMatrix p q) ≠ 0 := fun h0 =>
      hne ((pairMatrix_det_eq_zero_iff p q).mp h0)
    exact lt_of_le_of_ne hle hne0

/-- **Proved:** `det (pairMatrixSym2 u) < 0` holds if and only if `u` is off-diagonal (`¬ u.IsDiag`). -/
@[unconditional]
theorem pairMatrixSym2_det_lt_zero_iff_not_isDiag (u : Sym2 RP1) :
    Matrix.det (pairMatrixSym2 u) < 0 ↔ ¬ u.IsDiag := by
  refine Sym2.ind ?_ u
  intro p q
  rw [pairMatrixSym2_mk, pairMatrix_det_lt_zero_iff, Sym2.mk_isDiag_iff]

/-- **Proved:** No unordered pair `u : Sym2 RP1` maps into the positive-determinant locus
`det > 0`.

**Intuition:** The elliptic disk `D²` of complex structures lies strictly disjoint from the
closed Möbius band `M° ⊔ C₀`. -/
@[unconditional]
theorem pairMatrix_not_elliptic (u : Sym2 RP1) : ¬ (0 < Matrix.det (pairMatrixSym2 u)) := by
  intro hpos
  linarith [pairMatrixSym2_det_nonpos u]

/-- **Proved:** `pairMatrix` is projectively injective as a map on unordered pairs: if
`pairMatrix p₁ q₁ = c • pairMatrix p₂ q₂` for some `c ≠ 0`, then `s(p₁, q₁) = s(p₂, q₂)`.

**Intuition:** Distinct unordered pairs determine distinct lines in `ℙ(𝔰𝔩₂(ℝ))`, so the
projectivized embedding separates all points of `M° ⊔ C₀`. -/
@[unconditional]
theorem pairMatrix_proj_injective {p₁ q₁ p₂ q₂ : RP1} {c : ℝ}
    (hc : c ≠ 0) (h : pairMatrix p₁ q₁ = c • pairMatrix p₂ q₂) :
    s(p₁, q₁) = s(p₂, q₂) := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  cases p₁ <;> cases q₁ <;> cases p₂ <;> cases q₂
  · rfl
  · simp [pairMatrix] at h00; exact absurd h00.symm hc
  · simp [pairMatrix] at h00; exact absurd h00.symm hc
  · simp [pairMatrix] at h10; exact absurd h10 hc
  · simp [pairMatrix] at h00
  · rename_i a₁ a₂
    simp [pairMatrix] at h00 h01
    have hc1 : c = 1 := h00.symm
    subst hc1
    have ha : a₁ = a₂ := by linarith
    subst ha
    rfl
  · rename_i a₁ a₂
    simp [pairMatrix] at h00 h01
    have hc1 : c = 1 := h00.symm
    subst hc1
    have ha : a₁ = a₂ := by linarith
    subst ha
    exact Sym2.eq_swap
  · simp [pairMatrix] at h10; exact absurd h10 hc
  · simp [pairMatrix] at h00
  · rename_i a₁ a₂
    simp [pairMatrix] at h00 h01
    have hc1 : c = 1 := h00.symm
    subst hc1
    have ha : a₁ = a₂ := by linarith
    subst ha
    exact Sym2.eq_swap
  · rename_i a₁ a₂
    simp [pairMatrix] at h00 h01
    have hc1 : c = 1 := h00.symm
    subst hc1
    have ha : a₁ = a₂ := by linarith
    subst ha
    rfl
  · simp [pairMatrix] at h10; exact absurd h10 hc
  · simp [pairMatrix] at h10
  · simp [pairMatrix] at h10
  · simp [pairMatrix] at h10
  · rename_i a₁ b₁ a₂ b₂
    simp [pairMatrix] at h00 h01 h10
    have hc1 : c = 1 := by linarith
    subst hc1
    have hsum : a₁ + b₁ = a₂ + b₂ := by linarith
    have hprod : a₁ * b₁ = a₂ * b₂ := by linarith
    have hfact : (a₁ - a₂) * (a₁ - b₂) = 0 := by
      calc (a₁ - a₂) * (a₁ - b₂)
          = a₁ ^ 2 - (a₂ + b₂) * a₁ + a₂ * b₂ := by ring
        _ = a₁ ^ 2 - (a₁ + b₁) * a₁ + a₁ * b₁ := by rw [← hsum, ← hprod]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfact with h1 | h2
    · have ha : a₁ = a₂ := sub_eq_zero.mp h1
      have hb : b₁ = b₂ := by linarith
      rw [ha, hb]
    · have ha : a₁ = b₂ := sub_eq_zero.mp h2
      have hb : b₁ = a₂ := by linarith
      rw [ha, hb]
      exact Sym2.eq_swap

/-- **Proved:** Projective injectivity of `pairMatrixSym2`: equal lines in `ℙ(𝔰𝔩₂(ℝ))` come
from the same unordered pair in `Sym2 RP1`. -/
@[unconditional]
theorem pairMatrixSym2_proj_injective {u₁ u₂ : Sym2 RP1} {c : ℝ}
    (hc : c ≠ 0) (h : pairMatrixSym2 u₁ = c • pairMatrixSym2 u₂) : u₁ = u₂ := by
  induction u₁ using Sym2.ind with
  | _ p₁ q₁ =>
    induction u₂ using Sym2.ind with
    | _ p₂ q₂ =>
      exact pairMatrix_proj_injective hc (by simpa only [pairMatrixSym2_mk] using h)

/-! ## 2. Homogeneous Realization and `GL₂(ℝ)` / `PGL₂(ℝ)` Covariance -/

/-- Homogeneous column vector representing a point of `RP1`: `![a, 1]` for `some a` and
`![1, 0]` for `none`. -/
def homVec : RP1 → Fin 2 → ℝ
  | some a => ![a, 1]
  | none => ![1, 0]

private theorem homVec_ne_zero (p : RP1) : homVec p ≠ 0 := by
  intro h
  cases p
  · have h0 := congrFun h 0
    norm_num [homVec] at h0
  · have h1 := congrFun h 1
    norm_num [homVec] at h1

private theorem eq_of_homVec_eq_smul {p q : RP1} {s : ℝ}
    (hs : s ≠ 0) (h : homVec p = s • homVec q) : p = q := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases p <;> cases q
  · rfl
  · simp [homVec] at h1; exact absurd h1.symm hs
  · simp [homVec] at h1
  · simp [homVec] at h0 h1
    have hs1 : s = 1 := h1.symm
    subst hs1
    exact congrArg some (by linarith)

/-- Bilinear traceless matrix `(u vᵀ + v uᵀ) · !![0, -1; 1, 0]` attached to two homogeneous
vectors `u, v ∈ ℝ²`. -/
def homPairMat (u v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u 0 * v 1 + v 0 * u 1, -2 * u 0 * v 0;
     2 * u 1 * v 1, -(u 0 * v 1 + v 0 * u 1)]

private theorem homPairMat_smul_left (s : ℝ) (u v : Fin 2 → ℝ) :
    homPairMat (s • u) v = s • homPairMat u v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [homPairMat] <;> ring

private theorem homPairMat_smul_right (t : ℝ) (u v : Fin 2 → ℝ) :
    homPairMat u (t • v) = t • homPairMat u v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [homPairMat] <;> ring

/-- Every `homPairMat (homVec p) (homVec q)` equals a nonzero scalar multiple of
`pairMatrix p q` (scalar `1` except at `(none, none)` where the scalar is `-2`). -/
theorem homPairMat_homVec_exists_smul (p q : RP1) :
    ∃ s : ℝ, s ≠ 0 ∧ homPairMat (homVec p) (homVec q) = s • pairMatrix p q := by
  cases p <;> cases q
  · refine ⟨-2, by norm_num, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [homPairMat, homVec, pairMatrix]
  · refine ⟨1, one_ne_zero, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [homPairMat, homVec, pairMatrix]
  · refine ⟨1, one_ne_zero, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [homPairMat, homVec, pairMatrix]
  · refine ⟨1, one_ne_zero, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [homPairMat, homVec, pairMatrix]

/-- Conjugation action of `GL (Fin 2) ℝ` on `2 × 2` real matrices. -/
def conjMat (g : GL (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  g.1 * A * g.inv

@[simp]
theorem conjMat_one (A : Matrix (Fin 2) (Fin 2) ℝ) : conjMat 1 A = A := by
  simp [conjMat]

theorem conjMat_mul (g h : GL (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    conjMat (g * h) A = conjMat g (conjMat h A) := by
  simp [conjMat, Matrix.mul_assoc]

/-- Nonzero scalar matrices act trivially under `conjMat`, so conjugation descends to `PGL₂(ℝ)`. -/
theorem conjMat_scalar (c : ℝ) (hc : c ≠ 0) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    conjMat (⟨c • (1 : Matrix (Fin 2) (Fin 2) ℝ), c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ),
      by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul],
      by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩ : GL (Fin 2) ℝ) A = A := by
  simp only [conjMat, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Proved:** `conjMat g` preserves the trace of every `2 × 2` real matrix. -/
@[unconditional]
theorem conjMat_trace (g : GL (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (conjMat g A) = Matrix.trace A := by
  simp only [conjMat]
  rw [Matrix.trace_mul_comm (g.1 * A) g.inv, ← Matrix.mul_assoc, g.inv_val, Matrix.one_mul]

/-- **Proved:** `conjMat g` preserves the determinant of every `2 × 2` real matrix, for every
`g : GL (Fin 2) ℝ` including orientation-reversing elements with `det g < 0`. -/
@[unconditional]
theorem conjMat_det (g : GL (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.det (conjMat g A) = Matrix.det A := by
  simp only [conjMat, Matrix.det_mul]
  have hdet : Matrix.det g.1 * Matrix.det g.inv = 1 := by
    rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
  calc Matrix.det g.1 * Matrix.det A * Matrix.det g.inv
      = Matrix.det A * (Matrix.det g.1 * Matrix.det g.inv) := by ring
    _ = Matrix.det A := by rw [hdet, mul_one]

/-- **Proved:** `conjMat g` preserves nonvanishing of matrices. -/
@[unconditional]
theorem conjMat_ne_zero (g : GL (Fin 2) ℝ) {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A ≠ 0) :
    conjMat g A ≠ 0 := by
  intro h
  have h0 : A = 0 := by
    calc A = conjMat 1 A := (conjMat_one A).symm
      _ = conjMat (g⁻¹ * g) A := by simp
      _ = conjMat g⁻¹ (conjMat g A) := conjMat_mul g⁻¹ g A
      _ = conjMat g⁻¹ 0 := by rw [h]
      _ = 0 := by simp [conjMat]
  exact hA h0

private theorem gl_det_ne_zero (g : GL (Fin 2) ℝ) : Matrix.det g.1 ≠ 0 := by
  intro h
  have h1 : Matrix.det g.1 * Matrix.det g.inv = 1 := by
    rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
  rw [h, zero_mul] at h1
  norm_num at h1

private theorem gl_inv_eq_det_inv_smul_adj (g : GL (Fin 2) ℝ) :
    g.inv = (Matrix.det g.1)⁻¹ • !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
  have hdet : Matrix.det g.1 ≠ 0 := gl_det_ne_zero g
  have hmul : g.1 * !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] = Matrix.det g.1 • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
  have hleft : g.inv * (g.1 * !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0]) =
      g.inv * (Matrix.det g.1 • 1) := congrArg (g.inv * ·) hmul
  rw [← Matrix.mul_assoc, g.inv_val, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hleft
  calc g.inv = (Matrix.det g.1)⁻¹ • (Matrix.det g.1 • g.inv) := by
        rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]
    _ = (Matrix.det g.1)⁻¹ • !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by rw [← hleft]

/-- Exact `GL₂(ℝ)` equivariance of `homPairMat`:
`conjMat g (homPairMat u v) = (det g)⁻¹ • homPairMat (g u) (g v)`. -/
theorem conjMat_homPairMat (g : GL (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    conjMat g (homPairMat u v) =
      (Matrix.det g.1)⁻¹ • homPairMat (g.1.mulVec u) (g.1.mulVec v) := by
  rw [conjMat, gl_inv_eq_det_inv_smul_adj, Matrix.mul_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [homPairMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Möbius (fractional linear) action of `GL (Fin 2) ℝ` on `RP1`. -/
noncomputable def mobiusAct (g : GL (Fin 2) ℝ) (p : RP1) : RP1 :=
  let v := g.1.mulVec (homVec p)
  if v 1 = 0 then none else some (v 0 / v 1)

private theorem mobiusAct_homVec_exists_smul (g : GL (Fin 2) ℝ) (p : RP1) :
    ∃ s : ℝ, s ≠ 0 ∧ g.1.mulVec (homVec p) = s • homVec (mobiusAct g p) := by
  let v := g.1.mulVec (homVec p)
  have hv_ne : v ≠ 0 := by
    intro h0
    have : homVec p = 0 := by
      calc homVec p = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (homVec p) := by simp
        _ = (g.inv * g.1).mulVec (homVec p) := by rw [g.inv_val]
        _ = g.inv.mulVec v := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    exact homVec_ne_zero p this
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro h0
      apply hv_ne
      ext i
      fin_cases i
      · exact h0
      · exact h1
    refine ⟨v 0, h0, ?_⟩
    have hm : mobiusAct g p = none := by
      change (if v 1 = 0 then none else some (v 0 / v 1)) = none
      exact ite_eq_left h1
    rw [hm]
    ext i
    fin_cases i
    · change v 0 = v 0 * 1
      ring
    · change v 1 = v 0 * 0
      rw [h1, mul_zero]
  · refine ⟨v 1, h1, ?_⟩
    have hm : mobiusAct g p = some (v 0 / v 1) := by
      change (if v 1 = 0 then none else some (v 0 / v 1)) = some (v 0 / v 1)
      exact ite_eq_right h1
    rw [hm]
    ext i
    fin_cases i
    · change v 0 = v 1 * (v 0 / v 1)
      exact (mul_div_cancel₀ (v 0) h1).symm
    · change v 1 = v 1 * 1
      ring

theorem mobiusAct_one (p : RP1) : mobiusAct 1 p = p := by
  obtain ⟨s, hs, h⟩ := mobiusAct_homVec_exists_smul 1 p
  simp only [Units.val_one, Matrix.one_mulVec] at h
  exact (eq_of_homVec_eq_smul hs h).symm

theorem mobiusAct_mul (g h : GL (Fin 2) ℝ) (p : RP1) :
    mobiusAct (g * h) p = mobiusAct g (mobiusAct h p) := by
  obtain ⟨s₁, hs₁, h₁⟩ := mobiusAct_homVec_exists_smul (g * h) p
  obtain ⟨s₂, hs₂, h₂⟩ := mobiusAct_homVec_exists_smul h p
  obtain ⟨s₃, hs₃, h₃⟩ := mobiusAct_homVec_exists_smul g (mobiusAct h p)
  have hcomp : s₁ • homVec (mobiusAct (g * h) p) = (s₂ * s₃) • homVec (mobiusAct g (mobiusAct h p)) := by
    calc s₁ • homVec (mobiusAct (g * h) p)
        = (g * h).1.mulVec (homVec p) := h₁.symm
      _ = g.1.mulVec (h.1.mulVec (homVec p)) := by rw [Units.val_mul, ← Matrix.mulVec_mulVec]
      _ = g.1.mulVec (s₂ • homVec (mobiusAct h p)) := by rw [h₂]
      _ = s₂ • g.1.mulVec (homVec (mobiusAct h p)) := Matrix.mulVec_smul g.1 _ _
      _ = s₂ • (s₃ • homVec (mobiusAct g (mobiusAct h p))) := by rw [h₃]
      _ = (s₂ * s₃) • homVec (mobiusAct g (mobiusAct h p)) := smul_smul _ _ _
  have heq : homVec (mobiusAct (g * h) p) =
      (s₁⁻¹ * (s₂ * s₃)) • homVec (mobiusAct g (mobiusAct h p)) := by
    calc homVec (mobiusAct (g * h) p)
        = s₁⁻¹ • (s₁ • homVec (mobiusAct (g * h) p)) := by
          rw [smul_smul, inv_mul_cancel₀ hs₁, one_smul]
      _ = s₁⁻¹ • ((s₂ * s₃) • homVec (mobiusAct g (mobiusAct h p))) := by rw [hcomp]
      _ = (s₁⁻¹ * (s₂ * s₃)) • homVec (mobiusAct g (mobiusAct h p)) := smul_smul _ _ _
  exact eq_of_homVec_eq_smul (mul_ne_zero (inv_ne_zero hs₁) (mul_ne_zero hs₂ hs₃)) heq

theorem mobiusAct_injective (g : GL (Fin 2) ℝ) : Function.Injective (mobiusAct g) := by
  intro p q hpq
  calc p = mobiusAct 1 p := (mobiusAct_one p).symm
    _ = mobiusAct (g⁻¹ * g) p := by simp
    _ = mobiusAct g⁻¹ (mobiusAct g p) := mobiusAct_mul g⁻¹ g p
    _ = mobiusAct g⁻¹ (mobiusAct g q) := by rw [hpq]
    _ = mobiusAct (g⁻¹ * g) q := (mobiusAct_mul g⁻¹ g q).symm
    _ = mobiusAct 1 q := by simp
    _ = q := mobiusAct_one q

/-- **Proved:** Under conjugation by any `g : GL (Fin 2) ℝ` (including orientation-reversing
elements with `det g < 0`), `pairMatrix p q` transforms into a nonzero scalar multiple of
`pairMatrix (mobiusAct g p) (mobiusAct g q)`.

**Intuition:** The projectivized pair map `M° ⊔ C₀ ↪ ℙ(𝔰𝔩₂(ℝ))` is fully `PGL₂(ℝ)`-equivariant. -/
@[unconditional]
theorem conjMat_pairMatrix_exists_smul (g : GL (Fin 2) ℝ) (p q : RP1) :
    ∃ c : ℝ, c ≠ 0 ∧
      conjMat g (pairMatrix p q) = c • pairMatrix (mobiusAct g p) (mobiusAct g q) := by
  obtain ⟨spq, hspq, hpq⟩ := homPairMat_homVec_exists_smul p q
  obtain ⟨sp, hsp, hp⟩ := mobiusAct_homVec_exists_smul g p
  obtain ⟨sq, hsq, hq⟩ := mobiusAct_homVec_exists_smul g q
  obtain ⟨spq', hspq', hpq'⟩ := homPairMat_homVec_exists_smul (mobiusAct g p) (mobiusAct g q)
  have hdet : Matrix.det g.1 ≠ 0 := gl_det_ne_zero g
  refine ⟨spq⁻¹ * (Matrix.det g.1)⁻¹ * (sp * sq * spq'),
    mul_ne_zero (mul_ne_zero (inv_ne_zero hspq) (inv_ne_zero hdet))
      (mul_ne_zero (mul_ne_zero hsp hsq) hspq'), ?_⟩
  have hp_mat : pairMatrix p q = spq⁻¹ • homPairMat (homVec p) (homVec q) := by
    rw [hpq, smul_smul, inv_mul_cancel₀ hspq, one_smul]
  rw [hp_mat, conjMat, Matrix.mul_smul, Matrix.smul_mul]
  change spq⁻¹ • conjMat g (homPairMat (homVec p) (homVec q)) = _
  rw [conjMat_homPairMat, hp, hq, homPairMat_smul_left, homPairMat_smul_right, hpq']
  simp only [smul_smul]
  congr 1
  ring

/-! ## 3. The `𝔰𝔩₂(ℝ)` Determinant Trichotomy (`M° ⊔ C₀ ⊔ D²`) -/

/-- The traceless Lie algebra `𝔰𝔩₂(ℝ)`. -/
def IsTraceless (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  Matrix.trace A = 0

/-- Open Möbius locus `M°`: traceless matrices with `det A < 0`. -/
def InMobiusInterior (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  IsTraceless A ∧ Matrix.det A < 0

/-- Inviolate diagonal circle cone `C₀`: nonzero traceless matrices with `det A = 0`. -/
def InDiagonalCircle (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  IsTraceless A ∧ A ≠ 0 ∧ Matrix.det A = 0

/-- Elliptic disk cone `D²`: traceless matrices with `det A > 0`. -/
def InEllipticDisk (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  IsTraceless A ∧ 0 < Matrix.det A

/-- **Proved:** Every `2 × 2` real matrix falls into exactly one of the three determinant regimes
`det A < 0`, `det A = 0`, or `0 < det A`.

**Intuition:** Partitions `𝔰𝔩₂(ℝ) \ {0}` into the open Möbius band `M°`, the diagonal circle
`C₀`, and the elliptic disk `D²`. -/
@[unconditional]
theorem sl2R_trichotomy (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.det A < 0 ∨ Matrix.det A = 0 ∨ 0 < Matrix.det A) ∧
      ¬ (Matrix.det A < 0 ∧ Matrix.det A = 0) ∧
      ¬ (Matrix.det A < 0 ∧ 0 < Matrix.det A) ∧
      ¬ (Matrix.det A = 0 ∧ 0 < Matrix.det A) := by
  refine ⟨lt_trichotomy (Matrix.det A) 0, ?_, ?_, ?_⟩ <;> intro h <;> linarith

/-- **Proved:** Conjugation by any `g : GL (Fin 2) ℝ` preserves `IsTraceless`. -/
@[unconditional]
theorem conjMat_preserves_traceless (g : GL (Fin 2) ℝ) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsTraceless A) : IsTraceless (conjMat g A) := by
  rw [IsTraceless, conjMat_trace]
  exact h

/-- **Proved:** Conjugation by any `g : GL (Fin 2) ℝ` preserves `InMobiusInterior` (`M°`). -/
@[unconditional]
theorem conjMat_preserves_mobiusInterior (g : GL (Fin 2) ℝ) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : InMobiusInterior A) : InMobiusInterior (conjMat g A) :=
  ⟨conjMat_preserves_traceless g h.1, by rw [conjMat_det]; exact h.2⟩

/-- **Proved:** Conjugation by any `g : GL (Fin 2) ℝ` preserves `InDiagonalCircle` (`C₀`). -/
@[unconditional]
theorem conjMat_preserves_diagonalCircle (g : GL (Fin 2) ℝ) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : InDiagonalCircle A) : InDiagonalCircle (conjMat g A) :=
  ⟨conjMat_preserves_traceless g h.1, conjMat_ne_zero g h.2.1, by rw [conjMat_det]; exact h.2.2⟩

/-- **Proved:** Conjugation by any `g : GL (Fin 2) ℝ` preserves `InEllipticDisk` (`D²`). -/
@[unconditional]
theorem conjMat_preserves_ellipticDisk (g : GL (Fin 2) ℝ) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : InEllipticDisk A) : InEllipticDisk (conjMat g A) :=
  ⟨conjMat_preserves_traceless g h.1, by rw [conjMat_det]; exact h.2⟩

/-- **Proved:** `pairMatrix p q` lies in `InMobiusInterior` iff `p ≠ q`. -/
@[unconditional]
theorem pairMatrix_mem_mobiusInterior_iff (p q : RP1) :
    InMobiusInterior (pairMatrix p q) ↔ p ≠ q := by
  simp only [InMobiusInterior, IsTraceless, pairMatrix_trace_zero, true_and]
  exact pairMatrix_det_lt_zero_iff p q

/-- **Proved:** `pairMatrix p q` lies in `InDiagonalCircle` iff `p = q`. -/
@[unconditional]
theorem pairMatrix_mem_diagonalCircle_iff (p q : RP1) :
    InDiagonalCircle (pairMatrix p q) ↔ p = q := by
  simp only [InDiagonalCircle, IsTraceless, pairMatrix_trace_zero, pairMatrix_ne_zero,
    ne_eq, not_false_eq_true, true_and]
  exact pairMatrix_det_eq_zero_iff p q

/-- **Proved:** No `pairMatrixSym2 u` lies in `InEllipticDisk`. -/
@[unconditional]
theorem pairMatrixSym2_not_mem_ellipticDisk (u : Sym2 RP1) :
    ¬ InEllipticDisk (pairMatrixSym2 u) := fun h =>
  pairMatrix_not_elliptic u h.2

/-- Standard complex-structure witness `J = !![0, -1; 1, 0]` in the elliptic disk `D²`. -/
def ellipticWitness : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Concrete witness that `InEllipticDisk` is nonempty. -/
theorem ellipticWitness_mem : InEllipticDisk ellipticWitness := by
  refine ⟨?_, ?_⟩
  · simp [IsTraceless, ellipticWitness, Matrix.trace, Matrix.diag]
  · simp [ellipticWitness, Matrix.det_fin_two]

/-- Orientation-reversing reflection in `GL (Fin 2) ℝ` with `det = -1`. -/
def reflGL : GL (Fin 2) ℝ :=
  ⟨!![1, 0; 0, -1], !![1, 0; 0, -1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `reflGL` has negative determinant `-1` yet preserves `InEllipticDisk` while sending
`J ↦ -J`. -/
theorem reflGL_det_and_elliptic_action :
    Matrix.det reflGL.1 = -1 ∧
      conjMat reflGL ellipticWitness = -ellipticWitness ∧
      InEllipticDisk (conjMat reflGL ellipticWitness) := by
  refine ⟨?_, ?_, conjMat_preserves_ellipticDisk reflGL ellipticWitness_mem⟩
  · simp [reflGL, Matrix.det_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conjMat, reflGL, ellipticWitness, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## 4. Möbius Single-Crossing Incidence -/

/-- The Möbius line (pencil of unordered pairs) incident to a point `p ∈ RP1`. -/
def lineAt (p : RP1) : Set (Sym2 RP1) := {u | p ∈ u}

/-- **Proved:** Two distinct points `p ≠ q` on `RP1` determine unique intersection
`lineAt p ∩ lineAt q = {s(p, q)}`.

**Intuition:** Any two distinct fibres on the Möbius band cross transversely at the single
unordered pair `{p, q}`. -/
@[unconditional]
theorem lineAt_inter_eq_singleton {p q : RP1} (hpq : p ≠ q) :
    lineAt p ∩ lineAt q = {s(p, q)} := by
  ext u
  refine Sym2.ind ?_ u
  intro x y
  simp only [Set.mem_inter_iff, lineAt, Set.mem_ofPred_eq, Sym2.mem_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hq⟩
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hpq
  · intro h
    have hmem : ∀ r, r ∈ s(p, q) → r = x ∨ r = y := by
      intro r hr
      rw [← h] at hr
      exact Sym2.mem_iff.mp hr
    exact ⟨hmem p (Sym2.mem_mk_left p q), hmem q (Sym2.mem_mk_right p q)⟩

/-- **Proved:** For distinct `p ≠ q`, the unique crossing pair `s(p, q)` lies in the open
Möbius interior `det < 0`. -/
@[unconditional]
theorem lineAt_inter_mem_mobius_interior {p q : RP1} (hpq : p ≠ q) :
    Matrix.det (pairMatrixSym2 s(p, q)) < 0 := by
  rw [pairMatrixSym2_mk]
  exact (pairMatrix_det_lt_zero_iff p q).mpr hpq

/-- **Proved:** Each Möbius line `lineAt p` touches the diagonal circle `C₀` at `s(p, p)`. -/
@[unconditional]
theorem lineAt_self_touches_diag (p : RP1) :
    s(p, p) ∈ lineAt p ∧ Matrix.det (pairMatrixSym2 s(p, p)) = 0 :=
  ⟨Sym2.mem_mk_left p p, (pairMatrix_det_eq_zero_iff p p).mpr rfl⟩

/-- **Proved:** The Möbius action of `GL (Fin 2) ℝ` preserves incidence lines `lineAt`. -/
@[unconditional]
theorem mobiusAct_preserves_lineAt (g : GL (Fin 2) ℝ) (r p q : RP1) :
    s(p, q) ∈ lineAt r ↔ s(mobiusAct g p, mobiusAct g q) ∈ lineAt (mobiusAct g r) := by
  simp only [lineAt, Set.mem_ofPred_eq, Sym2.mem_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl (mobiusAct_injective g h)
    · exact Or.inr (mobiusAct_injective g h)

/-! ## 5. Headline Node-F0 Certificate -/

/-- **Proved:** Bundles the complete Node-F0 founding-circle and Möbius-pair certificate:
1. `pairMatrixSym2` maps `Sym2 RP1` into traceless nonzero matrices with nonpositive determinant,
   injectively up to nonzero scalar.
2. `det = 0` iff the pair lies on the diagonal `C₀`, `det < 0` iff distinct (`M°`), and `det > 0`
   (`D²`) is strictly disjoint from `Set.range pairMatrixSym2`.
3. `sl2R_trichotomy` partitions `2 × 2` real matrices into three mutually exclusive determinant
   regimes preserved by full `GL₂(ℝ)` conjugation (including orientation-reversing `reflGL` with
   `det = -1`), and `pairMatrix` is projectively `GL₂(ℝ)`-equivariant under `mobiusAct`.
4. Distinct Möbius lines `lineAt p` and `lineAt q` intersect in the unique open-Möbius pair
   `{s(p, q)}`.

**Intuition:** Certifies the bare projective geometry of `(C₀, M°, D²)` and its full `PGL₂(ℝ)`
symmetry prior to choosing any affine chart, complex structure, or orientation. -/
@[unconditional]
theorem circle_and_mobius_pairs_headline :
    (∀ u : Sym2 RP1,
      Matrix.trace (pairMatrixSym2 u) = 0 ∧
      pairMatrixSym2 u ≠ 0 ∧
      Matrix.det (pairMatrixSym2 u) ≤ 0 ∧
      (Matrix.det (pairMatrixSym2 u) = 0 ↔ u.IsDiag) ∧
      (Matrix.det (pairMatrixSym2 u) < 0 ↔ ¬ u.IsDiag) ∧
      ¬ (0 < Matrix.det (pairMatrixSym2 u))) ∧
    (∀ {u₁ u₂ : Sym2 RP1} {c : ℝ},
      c ≠ 0 → pairMatrixSym2 u₁ = c • pairMatrixSym2 u₂ → u₁ = u₂) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      (Matrix.det A < 0 ∨ Matrix.det A = 0 ∨ 0 < Matrix.det A) ∧
      ¬ (Matrix.det A < 0 ∧ Matrix.det A = 0) ∧
      ¬ (Matrix.det A < 0 ∧ 0 < Matrix.det A) ∧
      ¬ (Matrix.det A = 0 ∧ 0 < Matrix.det A)) ∧
    (∀ (g : GL (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.trace (conjMat g A) = Matrix.trace A ∧
      Matrix.det (conjMat g A) = Matrix.det A) ∧
    (∀ (g : GL (Fin 2) ℝ) (p q : RP1),
      ∃ c : ℝ, c ≠ 0 ∧
        conjMat g (pairMatrix p q) = c • pairMatrix (mobiusAct g p) (mobiusAct g q)) ∧
    (InEllipticDisk ellipticWitness ∧ Matrix.det reflGL.1 = -1 ∧
      InEllipticDisk (conjMat reflGL ellipticWitness)) ∧
    (∀ {p q : RP1}, p ≠ q →
      lineAt p ∩ lineAt q = {s(p, q)} ∧
      Matrix.det (pairMatrixSym2 s(p, q)) < 0) := by
  refine ⟨?_, ?_, sl2R_trichotomy, ?_, conjMat_pairMatrix_exists_smul, ?_, ?_⟩
  · intro u
    exact ⟨pairMatrixSym2_trace_zero u, pairMatrixSym2_ne_zero u, pairMatrixSym2_det_nonpos u,
      pairMatrixSym2_det_eq_zero_iff_isDiag u, pairMatrixSym2_det_lt_zero_iff_not_isDiag u,
      pairMatrix_not_elliptic u⟩
  · intro u₁ u₂ c hc h
    exact pairMatrixSym2_proj_injective hc h
  · intro g A
    exact ⟨conjMat_trace g A, conjMat_det g A⟩
  · exact ⟨ellipticWitness_mem, reflGL_det_and_elliptic_action.1,
      reflGL_det_and_elliptic_action.2.2⟩
  · intro p q hpq
    exact ⟨lineAt_inter_eq_singleton hpq, lineAt_inter_mem_mobius_interior hpq⟩

end UniversalRelativityCert.FoundingObject.CircleAndMobiusPairs
