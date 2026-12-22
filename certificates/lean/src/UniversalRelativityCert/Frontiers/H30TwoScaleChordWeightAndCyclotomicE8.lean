import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Lattices.OctonionsAndE8
import UniversalRelativityCert.Frontiers.TrefoilTransverseDefectSobolevHexagonAndE6InE8
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Degree-30 Two-Scale Chord Weight, Seifert Kernel, and Cyclotomic `E₈` Fourier Realisation

**Proved:** Unconditional (`𝒱 = ∅`, `smooth: no`) standalone Lean 4.36.0 certificate establishing
four coupled algebraic and discrete-harmonic results identifying the degree-30 pairing `H₃₀ ≅ E₈`
with a two-scale `(1, 3)` squared-chord weighted Fourier inner product on the `8` primitive
`30`-th roots of unity `U30 = {1, 7, 11, 13, 17, 19, 23, 29}`:
1. **Cyclic `GL₈(ℤ)` basis & exact Toeplitz presentation of `H₃₀ ≅ E₈`
   (`h30_cyclic_toeplitz_and_e8_congruence`):**
   The cyclic Krylov basis `B_cyc` with columns `M30^j *ᵥ stdE0` (`j = 0, …, 7`) is unimodular in
   `GL₈(ℤ)` with explicit integer inverse `B_cyc_inv` and exact determinant `B_cyc.det = -1`.
   The conjugated pairing `H30_cyc := B_cycᵀ * H30 * B_cyc` is symmetric, unimodular
   (`H30_cyc.det = 1`), equals the exact symmetric Toeplitz matrix `toeplitzE8` with first row
   `![2, -1, 0, 0, 0, 1, -1, 0]`, and satisfies `Q_cycᵀ * H30_cyc * Q_cyc = E8Gram` for
   `Q_cyc := B_cyc_inv * P ∈ GL₈(ℤ)`. Moreover, `V30 * (1 - M30) = H30` and
   `V30_cyc + V30_cycᵀ = H30_cyc` for `V30_cyc := B_cycᵀ * V30ᵀ * B_cyc`.
2. **Exact two-scale chord weight `α(ζ)` — additive, multiplicative & cosine identities
   (`two_scale_chord_weight_identities`):**
   For `z30 := Complex.exp (2 * Real.pi * Complex.I / 30)` and `zPrim k := z30 ^ k`, proves
   `z30 ^ 15 = -1`, `z30 ^ 30 = 1`, the cyclotomic relation
   `Φ₃₀(z30) = z30⁸ + z30⁷ - z30⁵ - z30⁴ - z30³ + z30 + 1 = 0`, and `star (z30 ^ k) = (z30 ^ k)⁻¹`.
   For every primitive mode `k ∈ U30`, the two-scale squared-chord weight
   `alphaChord z := (‖1 - z‖² + ‖1 - z³‖²) / 15` is strictly positive, satisfies the
   zero-`cos(2θ)` cosine law `(4 - 2 cos θ - 2 cos(3θ)) / 15`, equals the three-chord product
   `‖1 - z‖ * ‖1 - z⁶‖ * ‖1 - z¹⁰‖ / 15`, and relates to the Seifert chord kernel
   `betaSeifert z := -z⁻¹ * (1 - z⁶) * (1 - z¹⁰) / 15` via
   `(1 - z) * betaSeifert z = alphaChord z` and `betaSeifert z + star (betaSeifert z) = alphaChord z`.
3. **Exact two-scale chord-weighted Fourier Gram matrix equals `H₃₀ ≅ E₈`
   (`chord_weighted_fourier_gram_eq_h30_e8`):**
   Evaluates all Ramanujan sums `∑ k ∈ U30, (zPrim k)^m` algebraically modulo `Φ₃₀(z30) = 0` and
   proves exact entry-by-entry equalities `G_chord i j = (H30_cyc i j : ℂ)` and
   `G_seifert i j = (V30_cyc i j : ℂ)` for all `i j : Fin 8`, together with
   `G_seifert + G_seifertᴴ = G_chord`.
4. **Rigid negative controls (`chord_weight_rigidity_negative_controls`):**
   Separating the two chord scales breaks integrality: the fundamental chord alone sums to
   `6 / 5 ∉ ℤ` over `U30`, the ternary chord alone sums to `4 / 5 ∉ ℤ`, and only their sum cancels
   denominator `15` to reach the `E₈` norm `6 / 5 + 4 / 5 = 2`. The raw unweighted trace gives
   `G_raw 0 0 = 8 ≠ 2`. Finally, `alphaChord (zPrim 11) < alphaChord (zPrim 7)` despite
   `min 7 (30 - 7) = 7 < 11 = min 11 (30 - 11)`, obstructing any monotone function of wrapped
   frequency `|k|₃₀` from reproducing `alphaChord`.

**Intuition:** In the monodromy power basis of `ℤ[ζ₃₀]`, the degree-30 `E₈` pairing `H₃₀` is not a
monotone Sobolev weight but literally the exact two-scale `(1, 3)` squared-chord Fourier metric on
the `8` primitive `30`-th roots of unity, simultaneously factoring as a `3`-chord product whose
Seifert half-kernel recovers `V₃₀` entry by entry.

* **Scope:** Certifies exact `8 × 8` integer matrix congruences, finite Fourier sums on the
  `8` primitive `30`-th roots of unity `U30 ⊂ S¹`, and exact real trigonometric/norm identities
  (with `smooth: no`).
* **Verification status:** Every exported theorem is unconditional (`𝒱 = ∅`) from standard
  Lean kernel foundations. Physical interpretations of the two-scale chord weight, Seifert kernel,
  and cyclotomic `E₈` Fourier pairing remain prospective and require derivation from the founder.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Frontiers.H30TwoScaleChordWeightAndCyclotomicE8

open scoped Matrix BigOperators
open UniversalRelativityCert.Lattices.OctonionsAndE8
open UniversalRelativityCert.Frontiers.TrefoilTransverseDefectSobolevHexagonAndE6InE8

/-! ## Private Fast Matrix Evaluation Helpers -/

private def isMatEq8 (A B : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j => decide (A i j = B i j)

private def isMatMulEq8 (A B C : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j =>
    decide (((((((A i 0 * B 0 j + A i 1 * B 1 j) + A i 2 * B 2 j) + A i 3 * B 3 j) +
      A i 4 * B 4 j) + A i 5 * B 5 j) + A i 6 * B 6 j) + A i 7 * B 7 j = C i j)

private def matMulEval8 (A B : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  ((((((A i 0 * B 0 j + A i 1 * B 1 j) + A i 2 * B 2 j) + A i 3 * B 3 j) +
    A i 4 * B 4 j) + A i 5 * B 5 j) + A i 6 * B 6 j) + A i 7 * B 7 j

private def matMulVecEval8 (A : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) : Fin 8 → ℤ := fun i =>
  ((((((A i 0 * v 0 + A i 1 * v 1) + A i 2 * v 2) + A i 3 * v 3) +
    A i 4 * v 4) + A i 5 * v 5) + A i 6 * v 6) + A i 7 * v 7

private lemma eq8_of_bool {A B : Matrix (Fin 8) (Fin 8) ℤ} (h : isMatEq8 A B = true) : A = B := by
  ext i j
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

private lemma mul_eq8_of_bool {A B C : Matrix (Fin 8) (Fin 8) ℤ} (h : isMatMulEq8 A B C = true) :
    A * B = C := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_eight]
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

private lemma mat_mul_eq_eval8 (A B : Matrix (Fin 8) (Fin 8) ℤ) : A * B = matMulEval8 A B := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_eight]; rfl

private lemma mat_mulVec_eq_eval8 (A : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) :
    A *ᵥ v = matMulVecEval8 A v := by
  ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, matMulVecEval8]

/-! ## Part 1 — Cyclic `GL₈(ℤ)` Basis & Exact Toeplitz Presentation of `H₃₀ ≅ E₈` -/

/-- Standard first coordinate vector `e₀ = ![1, 0, 0, 0, 0, 0, 0, 0]` in `ℤ⁸`. -/
def stdE0 : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0]

/-- Cyclic Krylov basis matrix `B_cyc` whose `j`-th column is `(M30 ^ j.val) *ᵥ stdE0`. -/
def B_cyc : Matrix (Fin 8) (Fin 8) ℤ := fun i j => ((M30 ^ j.val) *ᵥ stdE0) i

/-- Explicit literal matrix equal to `B_cyc` for fast exact arithmetic. -/
private def B_cyc_lit : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, -1, 0, 0, 0, 0, -1, 0],
    ![0, -1, 0, 0, -1, 0, -1, 0],
    ![0, -1, 0, -1, 0, 0, -1, 0],
    ![0, -1, 0, 0, 0, 0, -1, 1],
    ![0, -1, 0, 0, 0, -1, 0, 0],
    ![0, -1, 0, 0, -1, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0, 1]]

/-- Explicit integer inverse `B_cyc_inv ∈ GL₈(ℤ)` of `B_cyc`. -/
def B_cyc_inv : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, -1, 0, 0, 0, 1, -1, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 1, 0, -1, 0, -1, 0, 1],
    ![0, 1, -1, 0, 0, -1, 1, 0],
    ![0, 0, 0, 0, 0, -1, 1, 0],
    ![0, 0, 0, 0, -1, 0, 1, 0],
    ![0, -1, 0, 0, 0, 1, 0, 0],
    ![0, -1, 0, 1, 0, 1, -1, 0]]

/-- Unimodular basis change `Q_cyc := B_cyc_inv * P` transporting `H30_cyc` to `E8Gram`. -/
def Q_cyc : Matrix (Fin 8) (Fin 8) ℤ := B_cyc_inv * P

/-- Cyclic-basis degree-30 pairing `H30_cyc := B_cycᵀ * H30 * B_cyc`. -/
def H30_cyc : Matrix (Fin 8) (Fin 8) ℤ := B_cycᵀ * H30 * B_cyc

/-- Cyclic-basis Seifert pairing `V30_cyc := B_cycᵀ * V30ᵀ * B_cyc`. -/
def V30_cyc : Matrix (Fin 8) (Fin 8) ℤ := B_cycᵀ * V30ᵀ * B_cyc

/-- First row `![2, -1, 0, 0, 0, 1, -1, 0]` of the symmetric Toeplitz presentation of `H₃₀ ≅ E₈`. -/
def toeplitzRow : Fin 8 → ℤ := ![2, -1, 0, 0, 0, 1, -1, 0]

/-- Symmetric `8 × 8` Toeplitz matrix with first row `toeplitzRow`. -/
def toeplitzE8 : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  toeplitzRow ⟨Int.natAbs ((i : ℤ) - (j : ℤ)), by omega⟩

private def V30_cyc_lit : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, 0, 0, 0, 1, 0, 0],
    ![-1, 1, 0, 0, 0, 0, 1, 0],
    ![0, -1, 1, 0, 0, 0, 0, 1],
    ![0, 0, -1, 1, 0, 0, 0, 0],
    ![0, 0, 0, -1, 1, 0, 0, 0],
    ![0, 0, 0, 0, -1, 1, 0, 0],
    ![-1, 0, 0, 0, 0, -1, 1, 0],
    ![0, -1, 0, 0, 0, 0, -1, 1]]

private lemma B_cyc_eq_lit : B_cyc = B_cyc_lit := by
  let v0 : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0]
  let v1 : Fin 8 → ℤ := ![-1, -1, -1, -1, -1, -1, -1, -1]
  let v2 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1]
  let v3 : Fin 8 → ℤ := ![0, 0, -1, 0, 0, 0, 0, 0]
  let v4 : Fin 8 → ℤ := ![0, -1, 0, 0, 0, -1, 0, 0]
  let v5 : Fin 8 → ℤ := ![0, 0, 0, 0, -1, 0, 0, 0]
  let v6 : Fin 8 → ℤ := ![-1, -1, -1, -1, 0, 0, 0, 0]
  let v7 : Fin 8 → ℤ := ![0, 0, 0, 1, 0, 0, 0, 1]
  have h0 : (M30 ^ 0) *ᵥ stdE0 = v0 := by ext i; fin_cases i <;> simp [stdE0, v0]
  have h1 : (M30 ^ 1) *ᵥ stdE0 = v1 := by
    rw [pow_one, mat_mulVec_eq_eval8]; ext i; revert i; decide
  have hstep : ∀ (n : ℕ) (u w : Fin 8 → ℤ),
      (M30 ^ n) *ᵥ stdE0 = u → matMulVecEval8 M30 u = w → (M30 ^ (n + 1)) *ᵥ stdE0 = w := by
    intro n u w hn hw
    rw [pow_succ', ← Matrix.mulVec_mulVec, hn, mat_mulVec_eq_eval8, hw]
  have h2 : (M30 ^ 2) *ᵥ stdE0 = v2 := hstep 1 v1 v2 h1 (by ext i; revert i; decide)
  have h3 : (M30 ^ 3) *ᵥ stdE0 = v3 := hstep 2 v2 v3 h2 (by ext i; revert i; decide)
  have h4 : (M30 ^ 4) *ᵥ stdE0 = v4 := hstep 3 v3 v4 h3 (by ext i; revert i; decide)
  have h5 : (M30 ^ 5) *ᵥ stdE0 = v5 := hstep 4 v4 v5 h4 (by ext i; revert i; decide)
  have h6 : (M30 ^ 6) *ᵥ stdE0 = v6 := hstep 5 v5 v6 h5 (by ext i; revert i; decide)
  have h7 : (M30 ^ 7) *ᵥ stdE0 = v7 := hstep 6 v6 v7 h6 (by ext i; revert i; decide)
  ext i j
  fin_cases j
  · change ((M30 ^ 0) *ᵥ stdE0) i = B_cyc_lit i 0; rw [h0]; revert i; decide
  · change ((M30 ^ 1) *ᵥ stdE0) i = B_cyc_lit i 1; rw [h1]; revert i; decide
  · change ((M30 ^ 2) *ᵥ stdE0) i = B_cyc_lit i 2; rw [h2]; revert i; decide
  · change ((M30 ^ 3) *ᵥ stdE0) i = B_cyc_lit i 3; rw [h3]; revert i; decide
  · change ((M30 ^ 4) *ᵥ stdE0) i = B_cyc_lit i 4; rw [h4]; revert i; decide
  · change ((M30 ^ 5) *ᵥ stdE0) i = B_cyc_lit i 5; rw [h5]; revert i; decide
  · change ((M30 ^ 6) *ᵥ stdE0) i = B_cyc_lit i 6; rw [h6]; revert i; decide
  · change ((M30 ^ 7) *ᵥ stdE0) i = B_cyc_lit i 7; rw [h7]; revert i; decide

private lemma B_cyc_det_neg_one : B_cyc.det = -1 := by
  let R : Matrix (Fin 8) (Fin 8) ℤ :=
    ![![1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0],
      ![1, 1, 1, 0, 0, 0, 0, 0],
      ![-1, 0, 1, 1, 0, 0, 0, 0],
      ![-1, -1, 0, 1, 1, 0, 0, 0],
      ![-1, 1, 0, 1, 0, 1, 0, 0],
      ![0, -1, -1, -1, 1, -1, 1, 0],
      ![0, 0, 0, -1, 1, -1, 1, 1]]
  let L : Matrix (Fin 8) (Fin 8) ℤ :=
    ![![1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, -1, 1, 0, 0, 0, 0],
      ![1, -2, 1, 3, 1, 0, 0, 0],
      ![1, 0, 1, 1, 0, 1, 0, 0],
      ![0, -1, 0, 1, 1, -2, 1, 0],
      ![1, 0, 0, 2, -2, 6, -2, 1]]
  let U : Matrix (Fin 8) (Fin 8) ℤ :=
    ![![1, 0, 1, 1, -1, 1, -1, 0],
      ![0, 1, 0, -1, -1, 0, 0, 0],
      ![0, 0, -1, -1, 0, 0, 0, 0],
      ![0, 0, 0, -1, 0, 0, 0, 1],
      ![0, 0, 0, 0, -1, -2, 1, -3],
      ![0, 0, 0, 0, 0, -1, 1, -1],
      ![0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, -1]]
  have hR : R.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (M := R)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (M := L)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hU : U.det = -1 := by
    rw [Matrix.det_of_isUpperTriangular (M := U)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hfac : B_cyc_lit * R = L * U := by
    rw [mat_mul_eq_eval8 B_cyc_lit R, mat_mul_eq_eval8 L U]
    exact eq8_of_bool (by decide)
  rw [B_cyc_eq_lit]
  have hdet := congrArg Matrix.det hfac
  rw [Matrix.det_mul, Matrix.det_mul, hR, hL, hU] at hdet
  omega

private lemma H30_cyc_eq_toeplitz : H30_cyc = toeplitzE8 := by
  rw [H30_cyc, B_cyc_eq_lit, mat_mul_eq_eval8 B_cyc_litᵀ H30]
  exact mul_eq8_of_bool (by decide)

private lemma V30_cyc_eq_lit : V30_cyc = V30_cyc_lit := by
  rw [V30_cyc, B_cyc_eq_lit, mat_mul_eq_eval8 B_cyc_litᵀ V30ᵀ]
  exact mul_eq8_of_bool (by decide)

/--
**Proved:** The cyclic Krylov basis `B_cyc` (columns `M30^j *ᵥ stdE0`) is unimodular with explicit
inverse `B_cyc_inv` (`B_cyc * B_cyc_inv = 1`, `B_cyc_inv * B_cyc = 1`) and `B_cyc.det = -1`.
In this basis, `H30_cyc = B_cycᵀ * H30 * B_cyc` is symmetric, unimodular (`H30_cyc.det = 1`),
equals the symmetric Toeplitz matrix `toeplitzE8` with first row `![2, -1, 0, 0, 0, 1, -1, 0]`,
and is unimodularly congruent to `E8Gram` via `Q_cyc := B_cyc_inv * P` (`Q_cyc.det = ±1`).
Moreover, `V30 * (1 - M30) = H30` and `V30_cyc + V30_cycᵀ = H30_cyc`.

**Intuition:** Conjugating `H₃₀` into the cyclic monodromy basis `{e₀, M₃₀ e₀, …, M₃₀⁷ e₀}` of
`ℤ[ζ₃₀]` turns `H₃₀ ≅ E₈` into an explicit symmetric Toeplitz Gram matrix paired with its Seifert
splitting `V30_cyc`.
-/
@[unconditional]
theorem h30_cyclic_toeplitz_and_e8_congruence :
    B_cyc * B_cyc_inv = 1 ∧ B_cyc_inv * B_cyc = 1 ∧ B_cyc.det = -1 ∧
    H30_cyc.IsSymm ∧ H30_cyc.det = 1 ∧ H30_cyc = toeplitzE8 ∧
    Q_cycᵀ * H30_cyc * Q_cyc = E8Gram ∧ (Q_cyc.det = 1 ∨ Q_cyc.det = -1) ∧
    V30 * (1 - M30) = H30 ∧ V30_cyc + V30_cycᵀ = H30_cyc := by
  have hBB : B_cyc * B_cyc_inv = 1 := by
    rw [B_cyc_eq_lit]; exact mul_eq8_of_bool (by decide)
  have hB'B : B_cyc_inv * B_cyc = 1 := by
    rw [B_cyc_eq_lit]; exact mul_eq8_of_bool (by decide)
  have hBdet : B_cyc.det = -1 := B_cyc_det_neg_one
  have htoep : H30_cyc = toeplitzE8 := H30_cyc_eq_toeplitz
  have hsymm : H30_cyc.IsSymm := by
    rw [htoep]; exact eq8_of_bool (by decide)
  have hHdet : H30_cyc.det = 1 := by
    rw [H30_cyc, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hBdet,
      H30_isometric_to_E8.2.2.2.2.2.2.2.1]
    ring
  have hQiso : Q_cycᵀ * H30_cyc * Q_cyc = E8Gram := by
    calc Q_cycᵀ * H30_cyc * Q_cyc
        = (Pᵀ * B_cyc_invᵀ) * (B_cycᵀ * H30 * B_cyc) * (B_cyc_inv * P) := by
            simp only [Q_cyc, H30_cyc, Matrix.transpose_mul]
      _ = Pᵀ * (B_cyc * B_cyc_inv)ᵀ * H30 * (B_cyc * B_cyc_inv) * P := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * H30 * P := by
            rw [hBB, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one]
      _ = E8Gram := H30_isometric_to_E8.2.2.2.1
  have hQdet : Q_cyc.det = 1 ∨ Q_cyc.det = -1 := by
    have hBinv_det : B_cyc_inv.det = -1 := by
      have h := congrArg Matrix.det hBB
      rw [Matrix.det_mul, Matrix.det_one, hBdet] at h; omega
    rw [Q_cyc, Matrix.det_mul, hBinv_det]
    rcases H30_isometric_to_E8.2.2.1 with hp | hp <;> simp [hp]
  have hVM : V30 * (1 - M30) = H30 := by
    rw [mul_sub, mul_one, M30, Matrix.mul_neg, sub_neg_eq_add, ← Matrix.mul_assoc,
      V30_det_one_and_inv.2, Matrix.one_mul]
    ext i j; rfl
  have hVsum : V30_cyc + V30_cycᵀ = H30_cyc := by
    rw [V30_cyc_eq_lit, htoep]; exact eq8_of_bool (by decide)
  exact ⟨hBB, hB'B, hBdet, hsymm, hHdet, htoep, hQiso, hQdet, hVM, hVsum⟩

/-! ## Part 2 — Exact Two-Scale Chord Weight `α(ζ)` & Seifert Chord Kernel `β(ζ)` -/

/-- The `8` primitive residues modulo `30`: `U30 = {1, 7, 11, 13, 17, 19, 23, 29}`. -/
def U30 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

/-- Primitive `30`-th root of unity `z30 = exp(2πi / 30)`. -/
noncomputable def z30 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 30)

/-- The `k`-th power `zPrim k = z30 ^ k`. -/
noncomputable def zPrim (k : ℕ) : ℂ := z30 ^ k

/-- Two-scale `(1, 3)` squared-chord weight `alphaChord z := (‖1 - z‖² + ‖1 - z³‖²) / 15`. -/
noncomputable def alphaChord (z : ℂ) : ℝ := (‖1 - z‖ ^ 2 + ‖1 - z ^ 3‖ ^ 2) / 15

/-- Seifert chord kernel `betaSeifert z := -z⁻¹ * (1 - z⁶) * (1 - z¹⁰) / 15`. -/
noncomputable def betaSeifert (z : ℂ) : ℂ := -z⁻¹ * (1 - z ^ 6) * (1 - z ^ 10) / 15

private lemma z30_eq_exp_ofReal :
    z30 = Complex.exp (((2 * Real.pi / 30 : ℝ) : ℂ) * Complex.I) := by
  simp only [z30]; congr 1; push_cast; ring

private lemma z30_pow_eq_exp (k : ℕ) :
    z30 ^ k = Complex.exp (((2 * Real.pi * (k : ℝ) / 30 : ℝ) : ℂ) * Complex.I) := by
  rw [z30_eq_exp_ofReal, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma z30_pow_15 : z30 ^ 15 = -1 := by
  rw [z30_pow_eq_exp]
  rw [show (((2 * Real.pi * ((15 : ℕ) : ℝ) / 30 : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

private lemma z30_pow_30 : z30 ^ 30 = 1 := by
  calc z30 ^ 30 = (z30 ^ 15) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [z30_pow_15]
    _ = 1 := by norm_num

private lemma z30_ne_zero : z30 ≠ 0 := Complex.exp_ne_zero _

private lemma z30_norm : ‖z30‖ = 1 := by
  rw [z30_eq_exp_ofReal]; exact Complex.norm_exp_ofReal_mul_I _

private lemma z30_star : star z30 = z30⁻¹ := by
  rw [z30_eq_exp_ofReal, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]

private lemma z30_star_pow (k : ℕ) : star (z30 ^ k) = (z30 ^ k)⁻¹ := by
  rw [star_pow, z30_star, inv_pow]

private lemma z30_pow_mod30 (n : ℕ) : z30 ^ n = z30 ^ (n % 30) := by
  have hdiv : n = 30 * (n / 30) + n % 30 := (Nat.div_add_mod n 30).symm
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, z30_pow_30, one_pow, one_mul]

private lemma z30_pow_ge15 {n : ℕ} (h : 15 ≤ n) : z30 ^ n = -z30 ^ (n - 15) := by
  have hsplit : n = 15 + (n - 15) := (Nat.add_sub_of_le h).symm
  conv_lhs => rw [hsplit]
  rw [pow_add, z30_pow_15]; ring

private lemma z30_phi30 :
    z30 ^ 8 + z30 ^ 7 - z30 ^ 5 - z30 ^ 4 - z30 ^ 3 + z30 + 1 = 0 := by
  have hfac : (z30 ^ 3 + 1) * (z30 ^ 4 - z30 ^ 3 + z30 ^ 2 - z30 + 1) *
      (z30 ^ 8 + z30 ^ 7 - z30 ^ 5 - z30 ^ 4 - z30 ^ 3 + z30 + 1) = 0 := by
    have h15 : z30 ^ 15 + 1 = 0 := by rw [z30_pow_15]; ring
    linear_combination h15
  have hne3 : z30 ^ 3 + 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    rw [z30_pow_eq_exp, Complex.exp_ofReal_mul_I] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_im, Complex.zero_im,
      mul_zero, mul_one, zero_add, add_zero] at him
    have hang : 2 * Real.pi * ((3 : ℕ) : ℝ) / 30 = Real.pi / 5 := by push_cast; ring
    rw [hang] at him
    have hpos : 0 < Real.sin (Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  have hne10 : z30 ^ 4 - z30 ^ 3 + z30 ^ 2 - z30 + 1 ≠ 0 := by
    intro h
    have h5 : z30 ^ 5 + 1 = 0 := by linear_combination (z30 + 1) * h
    have him := congrArg Complex.im h5
    rw [z30_pow_eq_exp, Complex.exp_ofReal_mul_I] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_im, Complex.zero_im,
      mul_zero, mul_one, zero_add, add_zero] at him
    have hang : 2 * Real.pi * ((5 : ℕ) : ℝ) / 30 = Real.pi / 3 := by push_cast; ring
    rw [hang] at him
    have hpos : 0 < Real.sin (Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hne3 hne10)

private noncomputable def redZ30 (n : ℕ) : ℂ :=
  if n % 30 < 15 then z30 ^ (n % 30) else -z30 ^ (n % 30 - 15)

private lemma z30_pow_eq_redZ30 (n : ℕ) : z30 ^ n = redZ30 n := by
  rw [z30_pow_mod30 n, redZ30]
  split_ifs with h
  · rfl
  · exact z30_pow_ge15 (by omega)

private lemma zPrim_phi30 {k : ℕ} (hk : k ∈ U30) :
    (zPrim k) ^ 8 + (zPrim k) ^ 7 - (zPrim k) ^ 5 - (zPrim k) ^ 4 - (zPrim k) ^ 3 +
      zPrim k + 1 = 0 := by
  have hphi := z30_phi30
  simp only [U30, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [zPrim] using hphi
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30]; simp only [redZ30]; norm_num
    linear_combination (z30 ^ 5 - z30 ^ 4 + z30 ^ 2 - z30 + 1) * hphi
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30]; simp only [redZ30]; norm_num
    linear_combination (-z30 ^ 6 - z30 + 1) * hphi
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30]; simp only [redZ30]; norm_num
    linear_combination (z30 ^ 6 + z30 ^ 3 + 1) * hphi
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30]; simp only [redZ30]; norm_num
    linear_combination (-z30 ^ 6 + z30 ^ 5 - z30 ^ 4 + z30 ^ 2 - 2 * z30 + 1) * hphi
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30]; simp only [redZ30]; norm_num
    linear_combination (z30 ^ 5 + z30 ^ 2 + 1) * hphi
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30]; simp only [redZ30]; norm_num
    linear_combination (z30 ^ 3 - z30 + 1) * hphi
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30]; simp only [redZ30]; norm_num
    linear_combination (-z30 ^ 6 + z30 ^ 5 + z30 ^ 2 - z30 + 1) * hphi

private lemma zPrim_pow_15 {k : ℕ} (hk : k ∈ U30) : (zPrim k) ^ 15 = -1 := by
  have hphi := zPrim_phi30 hk
  linear_combination ((zPrim k) ^ 3 + 1) *
    ((zPrim k) ^ 4 - (zPrim k) ^ 3 + (zPrim k) ^ 2 - zPrim k + 1) * hphi

private lemma zPrim_pow_30 (k : ℕ) : (zPrim k) ^ 30 = 1 := by
  rw [zPrim, ← pow_mul, mul_comm, pow_mul, z30_pow_30, one_pow]

private lemma zPrim_inv_eq {k : ℕ} (hk : k ∈ U30) : (zPrim k)⁻¹ = -(zPrim k) ^ 14 := by
  have hne : zPrim k ≠ 0 := pow_ne_zero k z30_ne_zero
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne, show zPrim k * -(zPrim k) ^ 14 = -(zPrim k) ^ 15 by ring,
    zPrim_pow_15 hk, neg_neg]

private lemma zPrim_ne_one {k : ℕ} (hk : k ∈ U30) : zPrim k ≠ 1 := by
  intro h
  have h15 := zPrim_pow_15 hk
  rw [h, one_pow] at h15
  norm_num at h15

private lemma norm_one_sub_exp_I_sq (θ : ℝ) :
    ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.exp_ofReal_mul_I]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma norm_one_sub_sq_complex {z : ℂ} (hne : z ≠ 0) (hstar : star z = z⁻¹) :
    ((‖1 - z‖ ^ 2 : ℝ) : ℂ) = 2 - z - z⁻¹ := by
  have hsq : ((‖1 - z‖ ^ 2 : ℝ) : ℂ) = (1 - z) * star (1 - z) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  rw [hsq, star_sub, star_one, hstar]
  have hz : z * z⁻¹ = 1 := mul_inv_cancel₀ hne
  linear_combination hz

private lemma alphaChord_ofReal_eq (k : ℕ) :
    ((alphaChord (zPrim k) : ℝ) : ℂ) =
      (4 - zPrim k - (zPrim k) ^ 29 - (zPrim k) ^ 3 - (zPrim k) ^ 27) / 15 := by
  have hne1 : zPrim k ≠ 0 := pow_ne_zero k z30_ne_zero
  have hne3 : (zPrim k) ^ 3 ≠ 0 := pow_ne_zero 3 hne1
  have hst1 : star (zPrim k) = (zPrim k)⁻¹ := z30_star_pow k
  have hst3 : star ((zPrim k) ^ 3) = ((zPrim k) ^ 3)⁻¹ := by
    rw [zPrim, ← pow_mul]; exact z30_star_pow (k * 3)
  have hinv1 : (zPrim k)⁻¹ = (zPrim k) ^ 29 := by
    apply mul_left_cancel₀ hne1
    rw [mul_inv_cancel₀ hne1, show zPrim k * (zPrim k) ^ 29 = (zPrim k) ^ 30 by ring,
      zPrim_pow_30]
  have hinv3 : ((zPrim k) ^ 3)⁻¹ = (zPrim k) ^ 27 := by
    apply mul_left_cancel₀ hne3
    rw [mul_inv_cancel₀ hne3, show (zPrim k) ^ 3 * (zPrim k) ^ 27 = (zPrim k) ^ 30 by ring,
      zPrim_pow_30]
  simp only [alphaChord, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  rw [norm_one_sub_sq_complex hne1 hst1, norm_one_sub_sq_complex hne3 hst3, hinv1, hinv3]
  ring

private lemma alphaChord_eq_one_sub_mul_beta {k : ℕ} (hk : k ∈ U30) :
    (1 - zPrim k) * betaSeifert (zPrim k) = (alphaChord (zPrim k) : ℂ) := by
  set z := zPrim k
  have hphi : z ^ 8 + z ^ 7 - z ^ 5 - z ^ 4 - z ^ 3 + z + 1 = 0 := zPrim_phi30 hk
  have h15 : z ^ 15 = -1 := zPrim_pow_15 hk
  have hinv : z⁻¹ = -z ^ 14 := zPrim_inv_eq hk
  have h29 : z ^ 29 = -z ^ 14 := by
    calc z ^ 29 = z ^ 15 * z ^ 14 := by ring
      _ = -z ^ 14 := by rw [h15]; ring
  have h27 : z ^ 27 = -z ^ 12 := by
    calc z ^ 27 = z ^ 15 * z ^ 12 := by ring
      _ = -z ^ 12 := by rw [h15]; ring
  rw [alphaChord_ofReal_eq k]
  simp only [betaSeifert]
  change (1 - z) * (-z⁻¹ * (1 - z ^ 6) * (1 - z ^ 10) / 15) =
    (4 - z - z ^ 29 - z ^ 3 - z ^ 27) / 15
  rw [hinv, h29, h27]
  have hnum : (1 - z) * (- -z ^ 14 * (1 - z ^ 6) * (1 - z ^ 10)) =
      4 - z - -z ^ 14 - z ^ 3 - -z ^ 12 := by
    linear_combination
      (-z ^ 23 + 2 * z ^ 22 - 2 * z ^ 21 + z ^ 20 - z ^ 18 + 3 * z ^ 17 - 4 * z ^ 16 +
        3 * z ^ 15 - z ^ 14 + z ^ 13 - z ^ 12 + z ^ 10 - z ^ 9 + 2 * z ^ 8 - 5 * z ^ 7 +
        5 * z ^ 6 - 3 * z ^ 5 - z ^ 4 + 2 * z ^ 3 - 5 * z ^ 2 + 5 * z - 4) * hphi
  rw [show (1 - z) * (- -z ^ 14 * (1 - z ^ 6) * (1 - z ^ 10) / 15) =
      (1 - z) * (- -z ^ 14 * (1 - z ^ 6) * (1 - z ^ 10)) / 15 by ring, hnum]

/--
**Proved:**
1. `z30 = exp(2πi / 30)` satisfies `z30 ^ 15 = -1`, `z30 ^ 30 = 1`, the cyclotomic identity
   `z30⁸ + z30⁷ - z30⁵ - z30⁴ - z30³ + z30 + 1 = 0`, and `star (z30 ^ k) = (z30 ^ k)⁻¹` for all `k`.
2. For every primitive residue `k ∈ U30`:
   - `0 < alphaChord (zPrim k)`;
   - `alphaChord (zPrim k) = (4 - 2 cos(2πk/30) - 2 cos(3 · 2πk/30)) / 15` (zero `cos(2θ)` term);
   - `alphaChord (zPrim k) = ‖1 - zPrim k‖ * ‖1 - (zPrim k)⁶‖ * ‖1 - (zPrim k)¹⁰‖ / 15`;
   - `(1 - zPrim k) * betaSeifert (zPrim k) = (alphaChord (zPrim k) : ℂ)`; and
   - `betaSeifert (zPrim k) + star (betaSeifert (zPrim k)) = (alphaChord (zPrim k) : ℂ)`.

**Intuition:** On the `8` primitive `30`-th roots of unity, the additive two-scale squared-chord
weight `(‖1 - z‖² + ‖1 - z³‖²) / 15` coincides identically with a positive three-chord product
`‖1 - z‖ ‖1 - z⁶‖ ‖1 - z¹⁰‖ / 15` and equals `2 Re(betaSeifert z)` for the Seifert half-kernel.
-/
@[unconditional]
theorem two_scale_chord_weight_identities :
    (z30 ^ 15 = -1 ∧ z30 ^ 30 = 1 ∧
      z30 ^ 8 + z30 ^ 7 - z30 ^ 5 - z30 ^ 4 - z30 ^ 3 + z30 + 1 = 0 ∧
      ∀ k : ℕ, star (z30 ^ k) = (z30 ^ k)⁻¹) ∧
    (∀ k ∈ U30,
      0 < alphaChord (zPrim k) ∧
      alphaChord (zPrim k) =
        (4 - 2 * Real.cos (2 * Real.pi * (k : ℝ) / 30) -
          2 * Real.cos (3 * (2 * Real.pi * (k : ℝ) / 30))) / 15 ∧
      alphaChord (zPrim k) =
        ‖1 - zPrim k‖ * ‖1 - (zPrim k) ^ 6‖ * ‖1 - (zPrim k) ^ 10‖ / 15 ∧
      (1 - zPrim k) * betaSeifert (zPrim k) = (alphaChord (zPrim k) : ℂ) ∧
      betaSeifert (zPrim k) + star (betaSeifert (zPrim k)) = (alphaChord (zPrim k) : ℂ)) := by
  refine ⟨⟨z30_pow_15, z30_pow_30, z30_phi30, z30_star_pow⟩, ?_⟩
  intro k hk
  have hpos : 0 < alphaChord (zPrim k) := by
    have h1 : 1 - zPrim k ≠ 0 := sub_ne_zero.mpr (zPrim_ne_one hk).symm
    have hnorm : 0 < ‖1 - zPrim k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
    have hnn : 0 ≤ ‖1 - (zPrim k) ^ 3‖ ^ 2 := sq_nonneg _
    simp only [alphaChord]; linarith
  have hcos : alphaChord (zPrim k) =
      (4 - 2 * Real.cos (2 * Real.pi * (k : ℝ) / 30) -
        2 * Real.cos (3 * (2 * Real.pi * (k : ℝ) / 30))) / 15 := by
    have hz1 : zPrim k = Complex.exp (((2 * Real.pi * (k : ℝ) / 30 : ℝ) : ℂ) * Complex.I) :=
      z30_pow_eq_exp k
    have hz3 : (zPrim k) ^ 3 =
        Complex.exp (((3 * (2 * Real.pi * (k : ℝ) / 30) : ℝ) : ℂ) * Complex.I) := by
      rw [zPrim, ← pow_mul, z30_pow_eq_exp]; congr 1; push_cast; ring
    simp only [alphaChord]
    rw [hz3, hz1, norm_one_sub_exp_I_sq, norm_one_sub_exp_I_sq]
    ring
  have hbeta : (1 - zPrim k) * betaSeifert (zPrim k) = (alphaChord (zPrim k) : ℂ) :=
    alphaChord_eq_one_sub_mul_beta hk
  have hprod : alphaChord (zPrim k) =
      ‖1 - zPrim k‖ * ‖1 - (zPrim k) ^ 6‖ * ‖1 - (zPrim k) ^ 10‖ / 15 := by
    have hnorm_eq := congrArg (fun c : ℂ => ‖c‖) hbeta.symm
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos)] at hnorm_eq
    have hznorm : ‖zPrim k‖ = 1 := by rw [zPrim, norm_pow, z30_norm, one_pow]
    have hinv_norm : ‖-(zPrim k)⁻¹‖ = 1 := by rw [norm_neg, norm_inv, hznorm, inv_one]
    simp only [betaSeifert, norm_mul, norm_div, hinv_norm, one_mul,
      show ‖(15 : ℂ)‖ = 15 by norm_num] at hnorm_eq
    linarith
  have hre : betaSeifert (zPrim k) + star (betaSeifert (zPrim k)) = (alphaChord (zPrim k) : ℂ) := by
    have h1ne : 1 - zPrim k ≠ 0 := sub_ne_zero.mpr (zPrim_ne_one hk).symm
    have hne : zPrim k ≠ 0 := pow_ne_zero k z30_ne_zero
    have hstz : star (zPrim k) = (zPrim k)⁻¹ := z30_star_pow k
    have hst_alpha : star ((alphaChord (zPrim k) : ℝ) : ℂ) = (alphaChord (zPrim k) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hmul : (1 - zPrim k) * (betaSeifert (zPrim k) + star (betaSeifert (zPrim k))) =
        (1 - zPrim k) * (alphaChord (zPrim k) : ℂ) := by
      have hst_beta : star (1 - zPrim k) * star (betaSeifert (zPrim k)) =
          (alphaChord (zPrim k) : ℂ) := by
        rw [← star_mul', hbeta, hst_alpha]
      have hrel : 1 - zPrim k = -zPrim k * star (1 - zPrim k) := by
        rw [star_sub, star_one, hstz]
        have hz : zPrim k * (zPrim k)⁻¹ = 1 := mul_inv_cancel₀ hne
        linear_combination -hz
      calc (1 - zPrim k) * (betaSeifert (zPrim k) + star (betaSeifert (zPrim k)))
          = (1 - zPrim k) * betaSeifert (zPrim k) +
              (1 - zPrim k) * star (betaSeifert (zPrim k)) := by rw [mul_add]
        _ = (1 - zPrim k) * betaSeifert (zPrim k) +
              (-zPrim k * star (1 - zPrim k)) * star (betaSeifert (zPrim k)) := by
                conv_lhs => arg 2; rw [hrel]
        _ = (alphaChord (zPrim k) : ℂ) -
              zPrim k * (star (1 - zPrim k) * star (betaSeifert (zPrim k))) := by
                rw [hbeta]; ring
        _ = (alphaChord (zPrim k) : ℂ) - zPrim k * (alphaChord (zPrim k) : ℂ) := by
                rw [hst_beta]
        _ = (1 - zPrim k) * (alphaChord (zPrim k) : ℂ) := by ring
    exact mul_left_cancel₀ h1ne hmul
  exact ⟨hpos, hcos, hprod, hbeta, hre⟩

/-! ## Part 3 — Exact Two-Scale Chord-Weighted Fourier Gram Matrix Equals `H₃₀ ≅ E₈` -/

/-- Exact integer Ramanujan sum `c₃₀(m) = ∑_{k ∈ U30} ζ₃₀^{m k}` evaluated modulo `30`. -/
private def c30Table : Fin 15 → ℤ := ![8, -1, 1, 2, 1, 4, -2, -1, 1, 2, -4, -1, -2, -1, 1]

private def c30Val (m : ℕ) : ℤ :=
  if h : m % 30 < 15 then c30Table ⟨m % 30, h⟩
  else -c30Table ⟨m % 30 - 15, by omega⟩

private lemma c30Val_sym15 :
    ∀ r : Fin 15, 8 ≤ r.val → c30Val r.val = -c30Val (15 - r.val) := by decide

private lemma c30Val_add15 :
    ∀ r : Fin 30, 15 ≤ r.val → c30Val r.val = -c30Val (r.val - 15) := by decide

private lemma mem_U30_le30 : ∀ k ∈ U30, k ≤ 30 := by decide

private lemma sum_U30_pow_base (r : ℕ) (hr : r < 8) :
    ∑ k ∈ U30, (zPrim k) ^ r = (c30Val r : ℂ) := by
  have hphi := z30_phi30
  have hU : ∀ f : ℕ → ℂ, ∑ k ∈ U30, f k =
      f 1 + f 7 + f 11 + f 13 + f 17 + f 19 + f 23 + f 29 := fun f => by
    simp only [U30]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hU]
  interval_cases r
  · simp [zPrim, c30Val, c30Table]; norm_num
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30, c30Val, c30Table]; simp only [redZ30]; norm_num
    linear_combination (-z30 ^ 6 + 2 * z30 ^ 5 - 2 * z30 ^ 4 + 2 * z30 ^ 3 - z30 ^ 2 + 1) * hphi
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30, c30Val, c30Table]; simp only [redZ30]; norm_num
    linear_combination (z30 ^ 6 - 2 * z30 ^ 5 + 2 * z30 ^ 4 - 2 * z30 ^ 3 + z30 ^ 2 - 1) * hphi
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30, c30Val, c30Table]; simp only [redZ30]; norm_num
    linear_combination (-2 * z30 ^ 4 + 2 * z30 ^ 3 - 2 * z30 ^ 2 + 2 * z30 - 2) * hphi
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30, c30Val, c30Table]; simp only [redZ30]; norm_num
    linear_combination (z30 ^ 6 - 2 * z30 ^ 5 + 2 * z30 ^ 4 - 2 * z30 ^ 3 + z30 ^ 2 - 1) * hphi
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30, c30Val, c30Table]; simp only [redZ30]; norm_num
    linear_combination (-4 * z30 ^ 2 + 4 * z30 - 4) * hphi
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30, c30Val, c30Table]; simp only [redZ30]; norm_num
    linear_combination (2 * z30 ^ 4 - 2 * z30 ^ 3 + 2 * z30 ^ 2 - 2 * z30 + 2) * hphi
  · simp only [zPrim, ← pow_mul]; simp only [z30_pow_eq_redZ30, c30Val, c30Table]; simp only [redZ30]; norm_num
    linear_combination (-z30 ^ 6 + 2 * z30 ^ 5 - 2 * z30 ^ 4 + 2 * z30 ^ 3 - z30 ^ 2 + 1) * hphi

private lemma sum_U30_pow_add15 (m : ℕ) :
    ∑ k ∈ U30, (zPrim k) ^ (m + 15) = -∑ k ∈ U30, (zPrim k) ^ m := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [pow_add, zPrim_pow_15 hk]; ring

private lemma sum_U30_pow_sub30 {m : ℕ} (hm : m ≤ 30) :
    ∑ k ∈ U30, (zPrim k) ^ (30 - m) = ∑ k ∈ U30, (zPrim k) ^ m := by
  have hmem : ∀ k ∈ U30, 30 - k ∈ U30 := by decide
  refine Finset.sum_bij (fun k _ => 30 - k) hmem ?_ ?_ ?_
  · intro a ha b hb hab
    have ha30 : a ≤ 30 := mem_U30_le30 a ha
    have hb30 : b ≤ 30 := mem_U30_le30 b hb
    omega
  · intro b hb
    have hb30 : b ≤ 30 := mem_U30_le30 b hb
    exact ⟨30 - b, hmem b hb, by omega⟩
  · intro k hk
    have hk30 : k ≤ 30 := mem_U30_le30 k hk
    have hne : (zPrim k) ^ m ≠ 0 := pow_ne_zero m (pow_ne_zero k z30_ne_zero)
    apply mul_right_cancel₀ hne
    have hL : (zPrim k) ^ (30 - m) * (zPrim k) ^ m = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hm, zPrim_pow_30]
    have hR : (zPrim (30 - k)) ^ m * (zPrim k) ^ m = 1 := by
      rw [← mul_pow, zPrim, zPrim, ← pow_add, Nat.sub_add_cancel hk30, z30_pow_30, one_pow]
    rw [hL, hR]

private lemma sum_U30_zPrim_pow (m : ℕ) :
    ∑ k ∈ U30, (zPrim k) ^ m = (c30Val m : ℂ) := by
  have hmod : ∑ k ∈ U30, (zPrim k) ^ m = ∑ k ∈ U30, (zPrim k) ^ (m % 30) := by
    apply Finset.sum_congr rfl; intro k _
    have hdiv : m = 30 * (m / 30) + m % 30 := (Nat.div_add_mod m 30).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, zPrim_pow_30, one_pow, one_mul]
  rw [hmod]
  have hc30_mod : c30Val m = c30Val (m % 30) := by
    simp only [c30Val, Nat.mod_mod_of_dvd _ (dvd_refl 30)]
  rw [hc30_mod]
  set r := m % 30
  have hr : r < 30 := Nat.mod_lt m (by norm_num)
  by_cases h15 : r < 15
  · by_cases h8 : r < 8
    · exact sum_U30_pow_base r h8
    · have h15r : 15 - r < 8 := by omega
      have hsym : ∑ k ∈ U30, (zPrim k) ^ r = -∑ k ∈ U30, (zPrim k) ^ (15 - r) := by
        have h1 := sum_U30_pow_sub30 (m := 15 - r) (by omega)
        have h2 : 30 - (15 - r) = r + 15 := by omega
        rw [h2, sum_U30_pow_add15] at h1
        linear_combination -h1
      rw [hsym, sum_U30_pow_base (15 - r) h15r, c30Val_sym15 ⟨r, h15⟩ (show 8 ≤ r by omega)]
      push_cast; ring
  · have hsub : r = (r - 15) + 15 := by omega
    have hr15 : r - 15 < 15 := by omega
    have hstep : ∑ k ∈ U30, (zPrim k) ^ r = -∑ k ∈ U30, (zPrim k) ^ (r - 15) := by
      conv_lhs => rw [hsub]
      exact sum_U30_pow_add15 (r - 15)
    rw [hstep]
    have hlow : ∑ k ∈ U30, (zPrim k) ^ (r - 15) = (c30Val (r - 15) : ℂ) := by
      by_cases h8 : r - 15 < 8
      · exact sum_U30_pow_base (r - 15) h8
      · have h15r : 15 - (r - 15) < 8 := by omega
        have hsym : ∑ k ∈ U30, (zPrim k) ^ (r - 15) =
            -∑ k ∈ U30, (zPrim k) ^ (15 - (r - 15)) := by
          have h1 := sum_U30_pow_sub30 (m := 15 - (r - 15)) (by omega)
          have h2 : 30 - (15 - (r - 15)) = (r - 15) + 15 := by omega
          rw [h2, sum_U30_pow_add15] at h1
          linear_combination -h1
        rw [hsym, sum_U30_pow_base (15 - (r - 15)) h15r,
          c30Val_sym15 ⟨r - 15, hr15⟩ (show 8 ≤ r - 15 by omega)]
        push_cast; ring
    rw [hlow, c30Val_add15 ⟨r, hr⟩ (show 15 ≤ r by omega)]
    push_cast; ring

/-- Two-scale `(1, 3)` chord-weighted Fourier Gram matrix on the `8` primitive modes `U30`. -/
noncomputable def G_chord : Matrix (Fin 8) (Fin 8) ℂ := fun i j =>
  ∑ k ∈ U30, (alphaChord (zPrim k) : ℂ) * (zPrim k) ^ i.val * star ((zPrim k) ^ j.val)

/-- Seifert-weighted Fourier Gram matrix on the `8` primitive modes `U30`. -/
noncomputable def G_seifert : Matrix (Fin 8) (Fin 8) ℂ := fun i j =>
  ∑ k ∈ U30, betaSeifert (zPrim k) * (zPrim k) ^ i.val * star ((zPrim k) ^ j.val)

private lemma zPrim_pow_mul_star_pow (k : ℕ) (i j : Fin 8) :
    (zPrim k) ^ i.val * star ((zPrim k) ^ j.val) = (zPrim k) ^ (i.val + 30 - j.val) := by
  have hne : (zPrim k) ^ j.val ≠ 0 := pow_ne_zero j.val (pow_ne_zero k z30_ne_zero)
  have hst : star ((zPrim k) ^ j.val) = ((zPrim k) ^ j.val)⁻¹ := by
    rw [zPrim, ← pow_mul]; exact z30_star_pow (k * j.val)
  rw [hst]
  apply mul_right_cancel₀ hne
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, ← pow_add,
    show i.val + 30 - j.val + j.val = i.val + 30 by omega, pow_add, zPrim_pow_30, mul_one]

private lemma betaSeifert_expanded {k : ℕ} (hk : k ∈ U30) :
    betaSeifert (zPrim k) =
      (1 + (zPrim k) ^ 5 + (zPrim k) ^ 9 - (zPrim k) ^ 29) / 15 := by
  set z := zPrim k
  have hne : z ≠ 0 := pow_ne_zero k z30_ne_zero
  have hinv : z⁻¹ = z ^ 29 := by
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne, show z * z ^ 29 = z ^ 30 by ring, zPrim_pow_30]
  have h15 : z ^ 15 = -1 := zPrim_pow_15 hk
  have h30 : z ^ 30 = 1 := zPrim_pow_30 k
  simp only [betaSeifert, hinv]
  have hnum : -z ^ 29 * (1 - z ^ 6) * (1 - z ^ 10) = 1 + z ^ 5 + z ^ 9 - z ^ 29 := by
    calc -z ^ 29 * (1 - z ^ 6) * (1 - z ^ 10)
        = -z ^ 29 + z ^ 30 * z ^ 5 + z ^ 30 * z ^ 9 - z ^ 30 * z ^ 15 := by ring
      _ = 1 + z ^ 5 + z ^ 9 - z ^ 29 := by rw [h30, h15]; ring
  rw [hnum]

private lemma c30_chord_match :
    ∀ i j : Fin 8,
      4 * c30Val (i.val + 30 - j.val) - c30Val (i.val + 30 - j.val + 1) -
        c30Val (i.val + 30 - j.val + 29) - c30Val (i.val + 30 - j.val + 3) -
        c30Val (i.val + 30 - j.val + 27) = 15 * toeplitzE8 i j := by decide

private lemma c30_seifert_match :
    ∀ i j : Fin 8,
      c30Val (i.val + 30 - j.val) + c30Val (i.val + 30 - j.val + 5) +
        c30Val (i.val + 30 - j.val + 9) - c30Val (i.val + 30 - j.val + 29) =
        15 * V30_cyc_lit i j := by decide

/--
**Proved:** For all `i j : Fin 8`, the two-scale chord-weighted Fourier Gram matrix `G_chord`
equals `(H30_cyc i j : ℂ)` entry by entry, the Seifert Fourier Gram matrix `G_seifert` equals
`(V30_cyc i j : ℂ)` entry by entry, and `G_seifert + G_seifertᴴ = G_chord`.

**Intuition:** Summing the `(1, 3)` chord weight over the `8` primitive `30`-th roots of unity
reproduces the entire `E₈` lattice pairing `H₃₀` identically, while its Seifert half-kernel
`betaSeifert` reproduces the asymmetric Seifert matrix `V₃₀` with `V₃₀ + V₃₀ᵀ = H₃₀`.
-/
@[unconditional]
theorem chord_weighted_fourier_gram_eq_h30_e8 :
    (∀ i j : Fin 8, G_chord i j = (H30_cyc i j : ℂ)) ∧
    (∀ i j : Fin 8, G_seifert i j = (V30_cyc i j : ℂ)) ∧
    G_seifert + G_seifertᴴ = G_chord := by
  have hchord : ∀ i j : Fin 8, G_chord i j = (H30_cyc i j : ℂ) := by
    intro i j
    set d := i.val + 30 - j.val
    have hsum : G_chord i j =
        ((4 * c30Val d - c30Val (d + 1) - c30Val (d + 29) -
          c30Val (d + 3) - c30Val (d + 27) : ℤ) : ℂ) / 15 := by
      simp only [G_chord]
      have hterm : ∀ k ∈ U30,
          (alphaChord (zPrim k) : ℂ) * (zPrim k) ^ i.val * star ((zPrim k) ^ j.val) =
          (4 * (zPrim k) ^ d - (zPrim k) ^ (d + 1) - (zPrim k) ^ (d + 29) -
            (zPrim k) ^ (d + 3) - (zPrim k) ^ (d + 27)) / 15 := by
        intro k _
        rw [mul_assoc, zPrim_pow_mul_star_pow, alphaChord_ofReal_eq k]
        simp only [pow_add, pow_one]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_U30_zPrim_pow]
      push_cast; ring
    rw [hsum, c30_chord_match i j, H30_cyc_eq_toeplitz]
    push_cast; ring
  have hseif : ∀ i j : Fin 8, G_seifert i j = (V30_cyc i j : ℂ) := by
    intro i j
    set d := i.val + 30 - j.val
    have hsum : G_seifert i j =
        ((c30Val d + c30Val (d + 5) + c30Val (d + 9) - c30Val (d + 29) : ℤ) : ℂ) / 15 := by
      simp only [G_seifert]
      have hterm : ∀ k ∈ U30,
          betaSeifert (zPrim k) * (zPrim k) ^ i.val * star ((zPrim k) ^ j.val) =
          ((zPrim k) ^ d + (zPrim k) ^ (d + 5) + (zPrim k) ^ (d + 9) -
            (zPrim k) ^ (d + 29)) / 15 := by
        intro k hk
        rw [mul_assoc, zPrim_pow_mul_star_pow, betaSeifert_expanded hk]
        simp only [pow_add]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_U30_zPrim_pow]
      push_cast; ring
    rw [hsum, c30_seifert_match i j, V30_cyc_eq_lit]
    push_cast; ring
  have hadd : G_seifert + G_seifertᴴ = G_chord := by
    ext i j
    simp only [Matrix.add_apply, Matrix.conjTranspose_apply, hseif, hchord]
    rw [Complex.star_def, map_intCast]
    have hVsum := h30_cyclic_toeplitz_and_e8_congruence.2.2.2.2.2.2.2.2.2
    have hij := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M i j) hVsum
    simp only [Matrix.add_apply, Matrix.transpose_apply] at hij
    exact_mod_cast hij
  exact ⟨hchord, hseif, hadd⟩

/-! ## Part 4 — Rigid Negative Controls -/

/-- Raw unweighted Fourier Gram matrix `G_raw i j = ∑_{k ∈ U30} z_k^i star(z_k^j)`. -/
noncomputable def G_raw : Matrix (Fin 8) (Fin 8) ℂ := fun i j =>
  ∑ k ∈ U30, (zPrim k) ^ i.val * star ((zPrim k) ^ j.val)

/--
**Proved:**
1. **Single-scale chord failure:** Summing only the fundamental chord weight `‖1 - z‖² / 15` over
   `U30` yields `6 / 5 ∉ ℤ`, and summing only the ternary chord weight `‖1 - z³‖² / 15` yields
   `4 / 5 ∉ ℤ`; only their sum cancels denominator `15` to reach the `E₈` minimal norm
   `6 / 5 + 4 / 5 = 2`.
2. **Raw unweighted control:** Summing weight `1` over `U30` gives `8` (`G_raw 0 0 = 8 ≠ 2`).
3. **Sobolev non-monotonicity separation:** Although `min 7 (30 - 7) = 7 < 11 = min 11 (30 - 11)`,
   the chord weight reverses order: `alphaChord (zPrim 11) < alphaChord (zPrim 7)`, proving no
   monotone function of wrapped frequency `|k|₃₀` can reproduce `alphaChord`.

**Intuition:** Both chord scales `(1, 3)` are simultaneously forced by integrality (neither scale
alone yields an integer diagonal norm), and the weight inversion between `k = 7` and `k = 11`
separates the `E₈` two-scale chord geometry from any monotone Sobolev frequency weight.
-/
@[unconditional]
theorem chord_weight_rigidity_negative_controls :
    (∑ k ∈ U30, (‖1 - zPrim k‖ ^ 2 / 15) = (6 / 5 : ℝ) ∧
      ¬ ∃ n : ℤ, (6 / 5 : ℝ) = (n : ℝ)) ∧
    (∑ k ∈ U30, (‖1 - (zPrim k) ^ 3‖ ^ 2 / 15) = (4 / 5 : ℝ) ∧
      ¬ ∃ n : ℤ, (4 / 5 : ℝ) = (n : ℝ)) ∧
    ((6 / 5 : ℝ) + (4 / 5 : ℝ) = 2) ∧
    (∑ _k ∈ U30, (1 : ℝ) = 8 ∧ G_raw 0 0 = 8 ∧ G_raw 0 0 ≠ (2 : ℂ)) ∧
    (min 7 (30 - 7) < min 11 (30 - 11) ∧ alphaChord (zPrim 11) < alphaChord (zPrim 7)) := by
  have hfund : ∑ k ∈ U30, (‖1 - zPrim k‖ ^ 2 / 15) = (6 / 5 : ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hterm : ∀ k ∈ U30,
        ((‖1 - zPrim k‖ ^ 2 : ℝ) : ℂ) / 15 = (2 - zPrim k - (zPrim k) ^ 29) / 15 := by
      intro k _
      have hne : zPrim k ≠ 0 := pow_ne_zero k z30_ne_zero
      have hinv : (zPrim k)⁻¹ = (zPrim k) ^ 29 := by
        apply mul_left_cancel₀ hne
        rw [mul_inv_cancel₀ hne, show zPrim k * (zPrim k) ^ 29 = (zPrim k) ^ 30 by ring,
          zPrim_pow_30]
      rw [norm_one_sub_sq_complex hne (z30_star_pow k), hinv]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have h1 : ∑ k ∈ U30, zPrim k = (c30Val 1 : ℂ) := by
      simpa using sum_U30_zPrim_pow 1
    have h29 : ∑ k ∈ U30, (zPrim k) ^ 29 = (c30Val 29 : ℂ) := sum_U30_zPrim_pow 29
    have hcard_nat : U30.card = 8 := by decide
    have hcard : (U30.card : ℂ) = 8 := by exact_mod_cast hcard_nat
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, h1, h29]
    norm_num [c30Val, c30Table]
  have hnotZ65 : ¬ ∃ n : ℤ, (6 / 5 : ℝ) = (n : ℝ) := by
    rintro ⟨n, hn⟩
    have h5 : (6 : ℝ) = (5 * n : ℤ) := by push_cast; linarith
    have h5z : (6 : ℤ) = 5 * n := by exact_mod_cast h5
    omega
  have htern : ∑ k ∈ U30, (‖1 - (zPrim k) ^ 3‖ ^ 2 / 15) = (4 / 5 : ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hterm : ∀ k ∈ U30,
        ((‖1 - (zPrim k) ^ 3‖ ^ 2 : ℝ) : ℂ) / 15 =
        (2 - (zPrim k) ^ 3 - (zPrim k) ^ 27) / 15 := by
      intro k _
      have hne1 : zPrim k ≠ 0 := pow_ne_zero k z30_ne_zero
      have hne3 : (zPrim k) ^ 3 ≠ 0 := pow_ne_zero 3 hne1
      have hst3 : star ((zPrim k) ^ 3) = ((zPrim k) ^ 3)⁻¹ := by
        rw [zPrim, ← pow_mul]; exact z30_star_pow (k * 3)
      have hinv3 : ((zPrim k) ^ 3)⁻¹ = (zPrim k) ^ 27 := by
        apply mul_left_cancel₀ hne3
        rw [mul_inv_cancel₀ hne3, show (zPrim k) ^ 3 * (zPrim k) ^ 27 = (zPrim k) ^ 30 by ring,
          zPrim_pow_30]
      rw [norm_one_sub_sq_complex hne3 hst3, hinv3]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have h3 : ∑ k ∈ U30, (zPrim k) ^ 3 = (c30Val 3 : ℂ) := sum_U30_zPrim_pow 3
    have h27 : ∑ k ∈ U30, (zPrim k) ^ 27 = (c30Val 27 : ℂ) := sum_U30_zPrim_pow 27
    have hcard_nat : U30.card = 8 := by decide
    have hcard : (U30.card : ℂ) = 8 := by exact_mod_cast hcard_nat
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, h3, h27]
    norm_num [c30Val, c30Table]
  have hnotZ45 : ¬ ∃ n : ℤ, (4 / 5 : ℝ) = (n : ℝ) := by
    rintro ⟨n, hn⟩
    have h5 : (4 : ℝ) = (5 * n : ℤ) := by push_cast; linarith
    have h5z : (4 : ℤ) = 5 * n := by exact_mod_cast h5
    omega
  have hraw : ∑ _k ∈ U30, (1 : ℝ) = 8 ∧ G_raw 0 0 = 8 ∧ G_raw 0 0 ≠ (2 : ℂ) := by
    have hcard : U30.card = 8 := by decide
    have h1 : ∑ _k ∈ U30, (1 : ℝ) = 8 := by simp [hcard]
    have hG : G_raw 0 0 = 8 := by simp [G_raw, hcard]
    refine ⟨h1, hG, ?_⟩
    rw [hG]; norm_num
  have hnonmono : alphaChord (zPrim 11) < alphaChord (zPrim 7) := by
    have h7 := (two_scale_chord_weight_identities.2 7 (by decide)).2.1
    have h11 := (two_scale_chord_weight_identities.2 11 (by decide)).2.1
    have hpi : 0 < Real.pi := Real.pi_pos
    have hc11 : Real.cos (2 * Real.pi * ((11 : ℕ) : ℝ) / 30) = -Real.cos (4 * Real.pi / 15) := by
      rw [show 2 * Real.pi * ((11 : ℕ) : ℝ) / 30 = Real.pi - 4 * Real.pi / 15 by push_cast; ring,
        Real.cos_pi_sub]
    have hc33 : Real.cos (3 * (2 * Real.pi * ((11 : ℕ) : ℝ) / 30)) = Real.cos (Real.pi / 5) := by
      rw [show 3 * (2 * Real.pi * ((11 : ℕ) : ℝ) / 30) = Real.pi / 5 + 2 * Real.pi by
        push_cast; ring, Real.cos_add_two_pi]
    have hc7 : Real.cos (2 * Real.pi * ((7 : ℕ) : ℝ) / 30) = Real.cos (7 * Real.pi / 15) := by
      congr 1; push_cast; ring
    have hc21 : Real.cos (3 * (2 * Real.pi * ((7 : ℕ) : ℝ) / 30)) =
        -Real.cos (2 * Real.pi / 5) := by
      rw [show 3 * (2 * Real.pi * ((7 : ℕ) : ℝ) / 30) =
          2 * Real.pi - (Real.pi - 2 * Real.pi / 5) by push_cast; ring,
        Real.cos_two_pi_sub, Real.cos_pi_sub]
    have hineq1 : Real.cos (4 * Real.pi / 15) < Real.cos (Real.pi / 5) :=
      Real.strictAntiOn_cos
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hineq2 : Real.cos (7 * Real.pi / 15) < Real.cos (2 * Real.pi / 5) :=
      Real.strictAntiOn_cos
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [h7, h11, hc7, hc21, hc11, hc33]
    linarith
  exact ⟨⟨hfund, hnotZ65⟩, ⟨htern, hnotZ45⟩, by norm_num, hraw, ⟨by decide, hnonmono⟩⟩

/-! ## Part 5 — Master Unconditional Certificate -/

/--
**Proved:** Master unconditional (`𝒱 = ∅`, `smooth: no`) certificate uniting:
1. the unimodular cyclic Krylov basis `B_cyc ∈ GL₈(ℤ)` (`B_cyc.det = -1`), symmetric Toeplitz
   presentation `H30_cyc = toeplitzE8` (`det = 1`), congruence `Q_cycᵀ * H30_cyc * Q_cyc = E8Gram`,
   and Seifert splitting `V30 * (1 - M30) = H30` / `V30_cyc + V30_cycᵀ = H30_cyc`;
2. the cyclotomic identities for `z30 = exp(2πi / 30)` (`z30¹⁵ = -1`, `Φ₃₀(z30) = 0`) and, on
   every `k ∈ U30`, positivity, zero-`cos(2θ)` cosine expansion, three-chord multiplicative
   factorization of `alphaChord`, and Seifert half-kernel identities for `betaSeifert`;
3. the exact entry-by-entry Fourier Gram identifications `G_chord = H30_cyc` and
   `G_seifert = V30_cyc` with `G_seifert + G_seifertᴴ = G_chord`; and
4. the rigid negative controls showing single-scale non-integrality (`6/5, 4/5 ∉ ℤ`), raw-weight
   norm mismatch (`8 ≠ 2`), and Sobolev frequency non-monotonicity
   (`alphaChord (zPrim 11) < alphaChord (zPrim 7)`).

**Intuition:** Single kernel-checked entry point certifying that the degree-30 `E₈` pairing `H₃₀`
and its Seifert factor `V₃₀` are exact two-scale `(1, 3)` chord-weighted Fourier Gram matrices on
the `8` primitive `30`-th roots of unity, strictly distinguished from single-scale and monotone
Sobolev weights.
-/
@[unconditional]
theorem h30_two_scale_chord_weight_and_cyclotomic_e8_master :
    (B_cyc * B_cyc_inv = 1 ∧ B_cyc_inv * B_cyc = 1 ∧ B_cyc.det = -1 ∧
      H30_cyc.IsSymm ∧ H30_cyc.det = 1 ∧ H30_cyc = toeplitzE8 ∧
      Q_cycᵀ * H30_cyc * Q_cyc = E8Gram ∧ (Q_cyc.det = 1 ∨ Q_cyc.det = -1) ∧
      V30 * (1 - M30) = H30 ∧ V30_cyc + V30_cycᵀ = H30_cyc) ∧
    ((z30 ^ 15 = -1 ∧ z30 ^ 30 = 1 ∧
        z30 ^ 8 + z30 ^ 7 - z30 ^ 5 - z30 ^ 4 - z30 ^ 3 + z30 + 1 = 0 ∧
        ∀ k : ℕ, star (z30 ^ k) = (z30 ^ k)⁻¹) ∧
      (∀ k ∈ U30,
        0 < alphaChord (zPrim k) ∧
        alphaChord (zPrim k) =
          (4 - 2 * Real.cos (2 * Real.pi * (k : ℝ) / 30) -
            2 * Real.cos (3 * (2 * Real.pi * (k : ℝ) / 30))) / 15 ∧
        alphaChord (zPrim k) =
          ‖1 - zPrim k‖ * ‖1 - (zPrim k) ^ 6‖ * ‖1 - (zPrim k) ^ 10‖ / 15 ∧
        (1 - zPrim k) * betaSeifert (zPrim k) = (alphaChord (zPrim k) : ℂ) ∧
        betaSeifert (zPrim k) + star (betaSeifert (zPrim k)) = (alphaChord (zPrim k) : ℂ))) ∧
    ((∀ i j : Fin 8, G_chord i j = (H30_cyc i j : ℂ)) ∧
      (∀ i j : Fin 8, G_seifert i j = (V30_cyc i j : ℂ)) ∧
      G_seifert + G_seifertᴴ = G_chord) ∧
    ((∑ k ∈ U30, (‖1 - zPrim k‖ ^ 2 / 15) = (6 / 5 : ℝ) ∧
        ¬ ∃ n : ℤ, (6 / 5 : ℝ) = (n : ℝ)) ∧
      (∑ k ∈ U30, (‖1 - (zPrim k) ^ 3‖ ^ 2 / 15) = (4 / 5 : ℝ) ∧
        ¬ ∃ n : ℤ, (4 / 5 : ℝ) = (n : ℝ)) ∧
      ((6 / 5 : ℝ) + (4 / 5 : ℝ) = 2) ∧
      (∑ _k ∈ U30, (1 : ℝ) = 8 ∧ G_raw 0 0 = 8 ∧ G_raw 0 0 ≠ (2 : ℂ)) ∧
      (min 7 (30 - 7) < min 11 (30 - 11) ∧ alphaChord (zPrim 11) < alphaChord (zPrim 7))) :=
  ⟨h30_cyclic_toeplitz_and_e8_congruence,
   two_scale_chord_weight_identities,
   chord_weighted_fourier_gram_eq_h30_e8,
   chord_weight_rigidity_negative_controls⟩

end UniversalRelativityCert.Frontiers.H30TwoScaleChordWeightAndCyclotomicE8
