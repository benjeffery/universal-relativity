import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
import UniversalRelativityCert.Lattices.OctonionsAndE8
import UniversalRelativityCert.Frontiers.TrefoilTransverseDefectSobolevHexagonAndE6InE8
import UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Three Native Prime Cuts of `H₃₀`, Galois Charge Conjugation in `SO(H₃₀)`, and `ℳ_{0,5}` Unification

**Proved:** Unconditional (`𝒱 = ∅`, `smooth: no`) standalone Lean 4.36.0 certificate establishing
three interlocking algebraic structures on the degree-30 `E₈` pairing `H₃₀` and the 5-punctured
projective line `ℳ_{0,5}`:
1. **All three native coordinate prime cuts of `H₃₀` (`h30_all_three_native_coordinate_prime_cuts`):**
   Defines standard Bourbaki `E7Gram : Matrix (Fin 7) (Fin 7) ℤ` (symmetric, even on `ℤ⁷`,
   `det = 2`, strictly positive definite via rational sum-of-squares completion) and
   `A4Gram : Matrix (Fin 4) (Fin 4) ℤ` (symmetric, even on `ℤ⁴`, `det = 5`, strictly positive
   definite). Directly on native `H₃₀` (without passing through `P` to `E8Gram`), exhibits three
   explicit integer basis matrices whose leading columns are native coordinate vectors:
   - **`p = 2` cut (`span{e₀} ⊥ E₇`):** `B_p2` with column `0` equal to `e₀`,
     `B_p2ᵀ * H30 * B_p2 = blockA1E7`, and `B_p2.det = ±2` (exact index `2`);
   - **`p = 3` cut (`F₀ = span{e₀, e₄} ⊥ E₆`):** `B_p3` with columns `0, 1` equal to `e₀, e₄`,
     `B_p3ᵀ * H30 * B_p3 = blockA2E6`, and `B_p3.det = ±3` (exact index `3`);
   - **`p = 5` cut (`span{e₀, e₁, e₂, e₃} ⊥ A₄`):** `B_p5` with columns `0..3` equal to
     `e₀, e₁, e₂, e₃`, `B_p5ᵀ * H30 * B_p5 = blockA4A4`, and `B_p5.det = ±5` (exact index `5`).
2. **Exact Galois charge conjugation `C29`, `C11` in `SO(H₃₀)` & `w ↦ w⁵` obstruction
   (`h30_galois_charge_conjugation_and_w5_obstruction`):**
   - Exhibits the block-anti-diagonal involution `C29 : Matrix (Fin 8) (Fin 8) ℤ` (`k = 29`
     complex conjugation) satisfying `C29ᵀ * H30 * C29 = H30`, `C29 * C29 = 1`, `C29.det = 1`,
     `C29 * M30 = M30 ^ 29 * C29`, and `C29 * (M30 ^ 5) = (M30 ^ 5) ^ 5 * C29`. Proves `C29`
     preserves the native coordinate fibre `F₀ = span{e₀, e₄}` via
     `C29 * inclFibre 0 = inclFibre 0 * C29_F0` with `C29_F0.det = -1`, and swaps the nontrivial
     `ℤ/3ℤ` glue cosets on the explicit mixed norm-2 root `v_glue = e₅`:
     `(inclFibre 0)ᵀ *ᵥ (H30 *ᵥ v_glue) = ![1, -1]` (coset `(1, 2) mod 3`) while
     `(inclFibre 0)ᵀ *ᵥ (H30 *ᵥ (C29 *ᵥ v_glue)) = ![-1, 1]` (conjugate coset `(2, 1) mod 3`).
   - Exhibits `C11 : Matrix (Fin 8) (Fin 8) ℤ` (`k = 11 ≡ -1 mod 6`, `11 ≡ 1 mod 5`) satisfying
     `C11ᵀ * H30 * C11 = H30`, `C11.det = 1`, `C11 * M30 = M30 ^ 11 * C11`,
     `C11 * (M30 ^ 5) = (M30 ^ 5) ^ 5 * C11`, `C11 * (M30 ^ 6) = (M30 ^ 6) * C11`, and
     `C11 ^ 20 = 1`.
   - Proves the exact non-invertibility obstruction for `w ↦ w⁵`: no invertible complex matrix
     `C ∈ GL₈(ℂ)` satisfies `C * M30 = M30 ^ 5 * C` (since `(M30 ^ 5) ^ 6 = 1` whereas
     `M30 ^ 6 ≠ 1`).
3. **Exact `ℳ_{0,5}` unification of the 5-observer bipyramid & regular pentagon
   (`m05_bipyramid_and_pentagon_unification`):**
   Defines the Möbius cross-ratio normalisation `mobiusCR p1 p2 p3 z` and `mobiusCRInf p1 p2 p3`,
   verifying `mobiusCR p1 p2 p3 p1 = 0` and `mobiusCR p1 p2 p3 p2 = 1` for distinct `p1, p2, p3`.
   Evaluates the two distinguished 5-point configurations on `ℂP¹`:
   - **Bipyramid `{1, ω, ω²; 0, ∞}`:** `mobiusCR 1 ω ω² 0 = lamP` and `mobiusCRInf 1 ω ω² = lamM`,
     so `{x_bip, y_bip} = {lamP, lamM}` with `x_bip * y_bip = 1`, `x_bip + y_bip = 1`, and
     `x_bip² - x_bip + 1 = 0`.
   - **Regular pentagon `{1, ζ₅², ζ₅⁴; ζ₅, ζ₅³}`:** with `zeta5 = exp(2πi / 5)`,
     `mobiusCR 1 (zeta5 ^ 2) (zeta5 ^ 4) zeta5 = (phiInv : ℂ)` and
     `mobiusCR 1 (zeta5 ^ 2) (zeta5 ^ 4) (zeta5 ^ 3) = (phi : ℂ)`, with
     `phiInv * phi = 1`, `phi - phiInv = 1`, and `phi² - phi - 1 = 0`.

**Intuition:** The three primes `2, 3, 5` dividing the degree-30 pairing `H₃₀` cut out the exact
native orthogonal splittings `A₁ ⊕ E₇`, `A₂ ⊕ E₆`, and `A₄ ⊕ A₄` at indices `2, 3, 5`, while the
Galois isometries `C29, C11 ∈ SO(H₃₀)` reverse the `6`-fold trefoil rotation and swap conjugate
`27 ↔ 27̄` glue cosets; simultaneously, the same `ℳ_{0,5}` cross-ratio coordinates unify the
Eisenstein bipyramid (`lamP, lamM`) and the golden regular pentagon (`phiInv, phi`).

* **Scope:** Certifies exact finite-rank integer lattice Gram matrices (`E₇`, `A₄`, `A₁ ⊕ E₇`,
  `A₂ ⊕ E₆`, `A₄ ⊕ A₄`), explicit `8 × 8` integer isometries in `SO(H₃₀)`, complex matrix
  non-conjugacy in `GL₈(ℂ)`, and explicit cross-ratios of finite 5-point configurations on `ℂP¹`
  (`smooth: no`).
* **Verification status:** Every exported theorem is unconditional (`𝒱 = ∅`) from standard
  Lean kernel foundations. Physical interpretations of the three prime cuts (`SU(2) × E₇`,
  `SU(3) × E₆`, `SU(5) × SU(5)`), charge conjugation `27 ↔ 27̄`, and `ℳ_{0,5}` observer
  configurations remain prospective and require derivation from the founder.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Frontiers.H30ThreePrimeCutsGaloisConjugationAndM05Unification

open scoped Matrix BigOperators
open UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
open UniversalRelativityCert.Lattices.OctonionsAndE8
open UniversalRelativityCert.Frontiers.TrefoilTransverseDefectSobolevHexagonAndE6InE8
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor

/-! ## Private `8 × 8` Exact Integer Matrix Evaluators -/

private def isMatEq8 (A B : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j => decide (A i j = B i j)

private def isMatMulEq8 (A B C : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j =>
    decide (((((((A i 0 * B 0 j + A i 1 * B 1 j) + A i 2 * B 2 j) + A i 3 * B 3 j) +
      A i 4 * B 4 j) + A i 5 * B 5 j) + A i 6 * B 6 j) + A i 7 * B 7 j = C i j)

private def matMulEval8 (A B : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  ((((((A i 0 * B 0 j + A i 1 * B 1 j) + A i 2 * B 2 j) + A i 3 * B 3 j) +
    A i 4 * B 4 j) + A i 5 * B 5 j) + A i 6 * B 6 j) + A i 7 * B 7 j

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

private lemma det_pm_of_gram {B G : Matrix (Fin 8) (Fin 8) ℤ} {d : ℤ}
    (hgram : Bᵀ * H30 * B = G) (hGdet : G.det = d ^ 2) :
    B.det = d ∨ B.det = -d := by
  have hHdet : H30.det = 1 := H30_isometric_to_E8.2.2.2.2.2.2.2.1
  have h := congrArg Matrix.det hgram
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hHdet, mul_one, hGdet] at h
  have hsq : B.det ^ 2 = d ^ 2 := by rw [pow_two]; exact h
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-! ## Part 1 — All Three Native Coordinate Prime Cuts of `H₃₀` -/

/-- Standard Bourbaki `E₇` Cartan / Gram matrix on `ℤ⁷`. -/
def E7Gram : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![2, 0, -1, 0, 0, 0, 0],
    ![0, 2, 0, -1, 0, 0, 0],
    ![-1, 0, 2, -1, 0, 0, 0],
    ![0, -1, -1, 2, -1, 0, 0],
    ![0, 0, 0, -1, 2, -1, 0],
    ![0, 0, 0, 0, -1, 2, -1],
    ![0, 0, 0, 0, 0, -1, 2]]

/-- Standard Bourbaki `A₄` Cartan / Gram matrix on `ℤ⁴`. -/
def A4Gram : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![2, -1, 0, 0],
    ![-1, 2, -1, 0],
    ![0, -1, 2, -1],
    ![0, 0, -1, 2]]

/-- Block-diagonal `8 × 8` Gram matrix `A₁ ⊕ E₇` (`det = 4`). -/
def blockA1E7 : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  if i.val = 0 then (if j.val = 0 then 2 else 0)
  else if j.val = 0 then 0
  else E7Gram ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩

/-- Block-diagonal `8 × 8` Gram matrix `A₂ ⊕ E₆` (`det = 9`). -/
def blockA2E6 : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  if hi : i.val < 2 then
    if hj : j.val < 2 then gramA2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
  else
    if hj : j.val < 2 then 0 else E6Gram ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

/-- Block-diagonal `8 × 8` Gram matrix `A₄ ⊕ A₄` (`det = 25`). -/
def blockA4A4 : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  if hi : i.val < 4 then
    if hj : j.val < 4 then A4Gram ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
  else
    if hj : j.val < 4 then 0 else A4Gram ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩

/-- Native `p = 2` cut basis matrix `B_p2` (`col 0 = e₀`, `cols 1..7` span `{e₀}⊥ ∩ ℤ⁸` in
Bourbaki `E₇` basis). -/
def B_p2 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, -1, 0, 0, 0, 1, -1, 0],
    ![0, -2, 1, 0, 0, 1, -1, 0],
    ![0, -2, 0, 0, 1, 0, 0, 0],
    ![0, -1, 0, 1, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 1, -1, 1],
    ![0, -1, 1, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0]]

/-- Native `p = 3` cut basis matrix `B_p3` (`cols 0..1 = e₀, e₄`, `cols 2..7` span `F₀⊥ ∩ ℤ⁸` in
Bourbaki `E₆` basis). -/
def B_p3 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, -1, -1, 1, 0, 0, 0],
    ![0, 0, -1, -2, 2, 0, 0, 0],
    ![0, 0, 0, -2, 1, 0, 1, 0],
    ![0, 0, 0, -1, 0, 1, 0, 0],
    ![0, 1, 0, -1, 1, 0, 0, 0],
    ![0, 0, 1, -1, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 0, 1, 0, 0, 0, 0]]

/-- Native `p = 5` cut basis matrix `B_p5` (`cols 0..3 = e₀, e₁, e₂, e₃`, `cols 4..7` span
`{e₀, e₁, e₂, e₃}⊥ ∩ ℤ⁸` in Bourbaki `A₄` basis). -/
def B_p5 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, 0, 0, 1, -1, 1, 0],
    ![0, 1, 0, 0, 1, 0, 1, 0],
    ![0, 0, 1, 0, 0, 1, 0, 1],
    ![0, 0, 0, 1, 0, 1, -1, 1],
    ![0, 0, 0, 0, 1, 0, 0, 1],
    ![0, 0, 0, 0, 0, 2, -1, 1],
    ![0, 0, 0, 0, -1, 2, -2, 2],
    ![0, 0, 0, 0, 0, 1, -2, 1]]

private lemma E7Gram_quad_eq (x : Fin 7 → ℤ) :
    x ⬝ᵥ E7Gram.mulVec x =
      2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2
        - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_seven, E7Gram,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma E7Gram_quad_sos (x : Fin 7 → ℚ) :
    2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2
        - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6) =
      2 * (x 0 - x 2 / 2) ^ 2 + 2 * (x 1 - x 3 / 2) ^ 2 +
      (3 / 2) * (x 2 - 2 * x 3 / 3) ^ 2 + (5 / 6) * (x 3 - 6 * x 4 / 5) ^ 2 +
      (4 / 5) * (x 4 - 5 * x 5 / 4) ^ 2 + (3 / 4) * (x 5 - 4 * x 6 / 3) ^ 2 +
      (2 / 3) * (x 6) ^ 2 := by ring

private lemma E7Gram_det_two : E7Gram.det = 2 := by
  let L7 : Matrix (Fin 7) (Fin 7) ℤ :=
    ![![60, 0, 0, 0, 0, 0, 0],
      ![0, 60, 0, 0, 0, 0, 0],
      ![-30, 0, 60, 0, 0, 0, 0],
      ![0, -30, -40, 60, 0, 0, 0],
      ![0, 0, 0, -72, 60, 0, 0],
      ![0, 0, 0, 0, -75, 60, 0],
      ![0, 0, 0, 0, 0, -80, 60]]
  let D7 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.diagonal ![120, 120, 90, 50, 48, 45, 40]
  have hL7 : L7.det = 60 ^ 7 := by
    rw [Matrix.det_of_isLowerTriangular (M := L7)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hD7 : D7.det = 2 * 60 ^ 7 := by simp [D7, Matrix.det_diagonal]; decide
  have hfac : L7 * D7 * L7ᵀ = (60 ^ 3 : ℤ) • E7Gram := by
    ext i j; revert i j; decide
  have hdet_eq : (60 ^ 7 * (2 * 60 ^ 7) * 60 ^ 7 : ℤ) = (60 ^ 3) ^ 7 * E7Gram.det := by
    have h := congrArg Matrix.det hfac
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL7, hD7,
      Matrix.det_smul, Fintype.card_fin] at h
    exact h
  omega

private lemma E7Gram_posdef (x : Fin 7 → ℤ) (hx : x ≠ 0) : 0 < x ⬝ᵥ E7Gram.mulVec x := by
  let xq : Fin 7 → ℚ := fun i => (x i : ℚ)
  let S : ℚ := 2 * (xq 0 - xq 2 / 2) ^ 2 + 2 * (xq 1 - xq 3 / 2) ^ 2 +
    (3 / 2) * (xq 2 - 2 * xq 3 / 3) ^ 2 + (5 / 6) * (xq 3 - 6 * xq 4 / 5) ^ 2 +
    (4 / 5) * (xq 4 - 5 * xq 5 / 4) ^ 2 + (3 / 4) * (xq 5 - 4 * xq 6 / 3) ^ 2 +
    (2 / 3) * (xq 6) ^ 2
  have hcast : ((x ⬝ᵥ E7Gram.mulVec x : ℤ) : ℚ) = S := by
    rw [E7Gram_quad_eq]; push_cast; exact E7Gram_quad_sos xq
  have hnn : 0 ≤ S := by dsimp only [S]; positivity
  have hne : S ≠ 0 := fun hz => by
    have s0 := sq_nonneg (xq 0 - xq 2 / 2)
    have s1 := sq_nonneg (xq 1 - xq 3 / 2)
    have s2 := sq_nonneg (xq 2 - 2 * xq 3 / 3)
    have s3 := sq_nonneg (xq 3 - 6 * xq 4 / 5)
    have s4 := sq_nonneg (xq 4 - 5 * xq 5 / 4)
    have s5 := sq_nonneg (xq 5 - 4 * xq 6 / 3)
    have s6 := sq_nonneg (xq 6)
    have z6 : xq 6 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by dsimp only [S] at hz; linarith)
    have z5 : xq 5 = 0 := by
      have := eq_zero_of_pow_eq_zero (n := 2)
        (by dsimp only [S] at hz; linarith : (xq 5 - 4 * xq 6 / 3) ^ 2 = 0)
      linarith
    have z4 : xq 4 = 0 := by
      have := eq_zero_of_pow_eq_zero (n := 2)
        (by dsimp only [S] at hz; linarith : (xq 4 - 5 * xq 5 / 4) ^ 2 = 0)
      linarith
    have z3 : xq 3 = 0 := by
      have := eq_zero_of_pow_eq_zero (n := 2)
        (by dsimp only [S] at hz; linarith : (xq 3 - 6 * xq 4 / 5) ^ 2 = 0)
      linarith
    have z2 : xq 2 = 0 := by
      have := eq_zero_of_pow_eq_zero (n := 2)
        (by dsimp only [S] at hz; linarith : (xq 2 - 2 * xq 3 / 3) ^ 2 = 0)
      linarith
    have z1 : xq 1 = 0 := by
      have := eq_zero_of_pow_eq_zero (n := 2)
        (by dsimp only [S] at hz; linarith : (xq 1 - xq 3 / 2) ^ 2 = 0)
      linarith
    have z0 : xq 0 = 0 := by
      have := eq_zero_of_pow_eq_zero (n := 2)
        (by dsimp only [S] at hz; linarith : (xq 0 - xq 2 / 2) ^ 2 = 0)
      linarith
    exact hx (funext fun i => by fin_cases i <;> exact Int.cast_eq_zero.mp (by assumption))
  exact_mod_cast (by rw [hcast]; exact lt_of_le_of_ne hnn hne.symm :
    (0 : ℚ) < ((x ⬝ᵥ E7Gram.mulVec x : ℤ) : ℚ))

private lemma A4Gram_quad_eq (x : Fin 4 → ℤ) :
    x ⬝ᵥ A4Gram.mulVec x =
      2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - x 0 * x 1 - x 1 * x 2 - x 2 * x 3) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, A4Gram,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma A4Gram_quad_sos (x : Fin 4 → ℚ) :
    2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - x 0 * x 1 - x 1 * x 2 - x 2 * x 3) =
      2 * (x 0 - x 1 / 2) ^ 2 + (3 / 2) * (x 1 - 2 * x 2 / 3) ^ 2 +
      (4 / 3) * (x 2 - 3 * x 3 / 4) ^ 2 + (5 / 4) * (x 3) ^ 2 := by ring

private lemma A4Gram_det_five : A4Gram.det = 5 := by
  let L4 : Matrix (Fin 4) (Fin 4) ℤ :=
    ![![12, 0, 0, 0], ![-6, 12, 0, 0], ![0, -8, 12, 0], ![0, 0, -9, 12]]
  let D4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.diagonal ![24, 18, 16, 15]
  have hL4 : L4.det = 12 ^ 4 := by
    rw [Matrix.det_of_isLowerTriangular (M := L4)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hD4 : D4.det = 5 * 12 ^ 4 := by simp [D4, Matrix.det_diagonal]; decide
  have hfac : L4 * D4 * L4ᵀ = (12 ^ 3 : ℤ) • A4Gram := by
    ext i j; revert i j; decide
  have hdet_eq : (12 ^ 4 * (5 * 12 ^ 4) * 12 ^ 4 : ℤ) = (12 ^ 3) ^ 4 * A4Gram.det := by
    have h := congrArg Matrix.det hfac
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL4, hD4,
      Matrix.det_smul, Fintype.card_fin] at h
    exact h
  omega

private lemma A4Gram_posdef (x : Fin 4 → ℤ) (hx : x ≠ 0) : 0 < x ⬝ᵥ A4Gram.mulVec x := by
  let xq : Fin 4 → ℚ := fun i => (x i : ℚ)
  let S : ℚ := 2 * (xq 0 - xq 1 / 2) ^ 2 + (3 / 2) * (xq 1 - 2 * xq 2 / 3) ^ 2 +
    (4 / 3) * (xq 2 - 3 * xq 3 / 4) ^ 2 + (5 / 4) * (xq 3) ^ 2
  have hcast : ((x ⬝ᵥ A4Gram.mulVec x : ℤ) : ℚ) = S := by
    rw [A4Gram_quad_eq]; push_cast; exact A4Gram_quad_sos xq
  have hnn : 0 ≤ S := by dsimp only [S]; positivity
  have hne : S ≠ 0 := fun hz => by
    have s0 := sq_nonneg (xq 0 - xq 1 / 2)
    have s1 := sq_nonneg (xq 1 - 2 * xq 2 / 3)
    have s2 := sq_nonneg (xq 2 - 3 * xq 3 / 4)
    have s3 := sq_nonneg (xq 3)
    have z3 : xq 3 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by dsimp only [S] at hz; linarith)
    have z2 : xq 2 = 0 := by
      have := eq_zero_of_pow_eq_zero (n := 2)
        (by dsimp only [S] at hz; linarith : (xq 2 - 3 * xq 3 / 4) ^ 2 = 0)
      linarith
    have z1 : xq 1 = 0 := by
      have := eq_zero_of_pow_eq_zero (n := 2)
        (by dsimp only [S] at hz; linarith : (xq 1 - 2 * xq 2 / 3) ^ 2 = 0)
      linarith
    have z0 : xq 0 = 0 := by
      have := eq_zero_of_pow_eq_zero (n := 2)
        (by dsimp only [S] at hz; linarith : (xq 0 - xq 1 / 2) ^ 2 = 0)
      linarith
    exact hx (funext fun i => by fin_cases i <;> exact Int.cast_eq_zero.mp (by assumption))
  exact_mod_cast (by rw [hcast]; exact lt_of_le_of_ne hnn hne.symm :
    (0 : ℚ) < ((x ⬝ᵥ A4Gram.mulVec x : ℤ) : ℚ))

private lemma blockA1E7_det_four : blockA1E7.det = 4 := by
  let L : Matrix (Fin 8) (Fin 8) ℤ :=
    ![![60, 0, 0, 0, 0, 0, 0, 0],
      ![0, 60, 0, 0, 0, 0, 0, 0],
      ![0, 0, 60, 0, 0, 0, 0, 0],
      ![0, -30, 0, 60, 0, 0, 0, 0],
      ![0, 0, -30, -40, 60, 0, 0, 0],
      ![0, 0, 0, 0, -72, 60, 0, 0],
      ![0, 0, 0, 0, 0, -75, 60, 0],
      ![0, 0, 0, 0, 0, 0, -80, 60]]
  let D : Matrix (Fin 8) (Fin 8) ℤ := Matrix.diagonal ![120, 120, 120, 90, 50, 48, 45, 40]
  have hL : L.det = 60 ^ 8 := by
    rw [Matrix.det_of_isLowerTriangular (M := L)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hD : D.det = 4 * 60 ^ 8 := by simp [D, Matrix.det_diagonal]; decide
  have hfac : L * D * Lᵀ = (60 ^ 3 : ℤ) • blockA1E7 := by
    rw [mat_mul_eq_eval8 L D]; exact mul_eq8_of_bool (by decide)
  have hdet_eq : (60 ^ 8 * (4 * 60 ^ 8) * 60 ^ 8 : ℤ) = (60 ^ 3) ^ 8 * blockA1E7.det := by
    have h := congrArg Matrix.det hfac
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL, hD,
      Matrix.det_smul, Fintype.card_fin] at h
    exact h
  omega

private lemma blockA2E6_det_nine : blockA2E6.det = 9 := by
  let L : Matrix (Fin 8) (Fin 8) ℤ :=
    ![![60, 0, 0, 0, 0, 0, 0, 0],
      ![-30, 60, 0, 0, 0, 0, 0, 0],
      ![0, 0, 60, 0, 0, 0, 0, 0],
      ![0, 0, 0, 60, 0, 0, 0, 0],
      ![0, 0, -30, 0, 60, 0, 0, 0],
      ![0, 0, 0, -30, -40, 60, 0, 0],
      ![0, 0, 0, 0, 0, -72, 60, 0],
      ![0, 0, 0, 0, 0, 0, -75, 60]]
  let D : Matrix (Fin 8) (Fin 8) ℤ := Matrix.diagonal ![120, 90, 120, 120, 90, 50, 48, 45]
  have hL : L.det = 60 ^ 8 := by
    rw [Matrix.det_of_isLowerTriangular (M := L)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hD : D.det = 9 * 60 ^ 8 := by simp [D, Matrix.det_diagonal]; decide
  have hfac : L * D * Lᵀ = (60 ^ 3 : ℤ) • blockA2E6 := by
    rw [mat_mul_eq_eval8 L D]; exact mul_eq8_of_bool (by decide)
  have hdet_eq : (60 ^ 8 * (9 * 60 ^ 8) * 60 ^ 8 : ℤ) = (60 ^ 3) ^ 8 * blockA2E6.det := by
    have h := congrArg Matrix.det hfac
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL, hD,
      Matrix.det_smul, Fintype.card_fin] at h
    exact h
  omega

private lemma blockA4A4_det_twentyfive : blockA4A4.det = 25 := by
  let L : Matrix (Fin 8) (Fin 8) ℤ :=
    ![![12, 0, 0, 0, 0, 0, 0, 0],
      ![-6, 12, 0, 0, 0, 0, 0, 0],
      ![0, -8, 12, 0, 0, 0, 0, 0],
      ![0, 0, -9, 12, 0, 0, 0, 0],
      ![0, 0, 0, 0, 12, 0, 0, 0],
      ![0, 0, 0, 0, -6, 12, 0, 0],
      ![0, 0, 0, 0, 0, -8, 12, 0],
      ![0, 0, 0, 0, 0, 0, -9, 12]]
  let D : Matrix (Fin 8) (Fin 8) ℤ := Matrix.diagonal ![24, 18, 16, 15, 24, 18, 16, 15]
  have hL : L.det = 12 ^ 8 := by
    rw [Matrix.det_of_isLowerTriangular (M := L)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hD : D.det = 25 * 12 ^ 8 := by simp [D, Matrix.det_diagonal]; decide
  have hfac : L * D * Lᵀ = (12 ^ 3 : ℤ) • blockA4A4 := by
    rw [mat_mul_eq_eval8 L D]; exact mul_eq8_of_bool (by decide)
  have hdet_eq : (12 ^ 8 * (25 * 12 ^ 8) * 12 ^ 8 : ℤ) = (12 ^ 3) ^ 8 * blockA4A4.det := by
    have h := congrArg Matrix.det hfac
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL, hD,
      Matrix.det_smul, Fintype.card_fin] at h
    exact h
  omega

/--
**Proved:**
1. `E7Gram` is symmetric, has `E7Gram.det = 2`, is even on all of `ℤ⁷`, and is strictly positive
   definite.
2. `A4Gram` is symmetric, has `A4Gram.det = 5`, is even on all of `ℤ⁴`, and is strictly positive
   definite.
3. Directly on native `H₃₀`:
   - `B_p2` has column `0` equal to `e₀`, `B_p2ᵀ * H30 * B_p2 = blockA1E7`, and
     `B_p2.det = 2 ∨ B_p2.det = -2` (exact index `2`);
   - `B_p3` has columns `0, 1` equal to `e₀, e₄` (`inclFibre 0`), `B_p3ᵀ * H30 * B_p3 = blockA2E6`,
     and `B_p3.det = 3 ∨ B_p3.det = -3` (exact index `3`);
   - `B_p5` has columns `0..3` equal to `e₀, e₁, e₂, e₃`, `B_p5ᵀ * H30 * B_p5 = blockA4A4`, and
     `B_p5.det = 5 ∨ B_p5.det = -5` (exact index `5`).

**Intuition:** All three prime divisors `2, 3, 5` of the degree-30 pairing `H₃₀` arise directly
as native coordinate-block orthogonal splittings `A₁ ⊕ E₇`, `A₂ ⊕ E₆`, and `A₄ ⊕ A₄` of exact
indices `2, 3, 5` without any external basis change to `E₈`.
-/
@[unconditional]
theorem h30_all_three_native_coordinate_prime_cuts :
    (E7Gram.IsSymm ∧ E7Gram.det = 2 ∧
      (∀ x : Fin 7 → ℤ, Even (x ⬝ᵥ E7Gram.mulVec x)) ∧
      (∀ x : Fin 7 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ E7Gram.mulVec x)) ∧
    (A4Gram.IsSymm ∧ A4Gram.det = 5 ∧
      (∀ x : Fin 4 → ℤ, Even (x ⬝ᵥ A4Gram.mulVec x)) ∧
      (∀ x : Fin 4 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ A4Gram.mulVec x)) ∧
    ((∀ i : Fin 8, B_p2 i 0 = if i = 0 then 1 else 0) ∧
      B_p2ᵀ * H30 * B_p2 = blockA1E7 ∧ (B_p2.det = 2 ∨ B_p2.det = -2)) ∧
    ((∀ i : Fin 8, B_p3 i 0 = inclFibre 0 i 0 ∧ B_p3 i 1 = inclFibre 0 i 1) ∧
      B_p3ᵀ * H30 * B_p3 = blockA2E6 ∧ (B_p3.det = 3 ∨ B_p3.det = -3)) ∧
    ((∀ (i : Fin 8) (j : Fin 4), B_p5 i ⟨j.val, by omega⟩ = if i.val = j.val then 1 else 0) ∧
      B_p5ᵀ * H30 * B_p5 = blockA4A4 ∧ (B_p5.det = 5 ∨ B_p5.det = -5)) := by
  have hE7 : E7Gram.IsSymm ∧ E7Gram.det = 2 ∧
      (∀ x : Fin 7 → ℤ, Even (x ⬝ᵥ E7Gram.mulVec x)) ∧
      (∀ x : Fin 7 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ E7Gram.mulVec x) :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, E7Gram_det_two,
      fun x => by rw [E7Gram_quad_eq]; exact even_two_mul _, E7Gram_posdef⟩
  have hA4 : A4Gram.IsSymm ∧ A4Gram.det = 5 ∧
      (∀ x : Fin 4 → ℤ, Even (x ⬝ᵥ A4Gram.mulVec x)) ∧
      (∀ x : Fin 4 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ A4Gram.mulVec x) :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, A4Gram_det_five,
      fun x => by rw [A4Gram_quad_eq]; exact even_two_mul _, A4Gram_posdef⟩
  have hp2_col : ∀ i : Fin 8, B_p2 i 0 = if i = 0 then 1 else 0 := by decide
  have hp2_gram : B_p2ᵀ * H30 * B_p2 = blockA1E7 := by
    rw [mat_mul_eq_eval8 B_p2ᵀ H30]; exact mul_eq8_of_bool (by decide)
  have hp2_det : B_p2.det = 2 ∨ B_p2.det = -2 :=
    det_pm_of_gram hp2_gram (by rw [blockA1E7_det_four]; norm_num)
  have hp3_col : ∀ i : Fin 8, B_p3 i 0 = inclFibre 0 i 0 ∧ B_p3 i 1 = inclFibre 0 i 1 := by decide
  have hp3_gram : B_p3ᵀ * H30 * B_p3 = blockA2E6 := by
    rw [mat_mul_eq_eval8 B_p3ᵀ H30]; exact mul_eq8_of_bool (by decide)
  have hp3_det : B_p3.det = 3 ∨ B_p3.det = -3 :=
    det_pm_of_gram hp3_gram (by rw [blockA2E6_det_nine]; norm_num)
  have hp5_col : ∀ (i : Fin 8) (j : Fin 4),
      B_p5 i ⟨j.val, by omega⟩ = if i.val = j.val then 1 else 0 := by decide
  have hp5_gram : B_p5ᵀ * H30 * B_p5 = blockA4A4 := by
    rw [mat_mul_eq_eval8 B_p5ᵀ H30]; exact mul_eq8_of_bool (by decide)
  have hp5_det : B_p5.det = 5 ∨ B_p5.det = -5 :=
    det_pm_of_gram hp5_gram (by rw [blockA4A4_det_twentyfive]; norm_num)
  exact ⟨hE7, hA4, ⟨hp2_col, hp2_gram, hp2_det⟩, ⟨hp3_col, hp3_gram, hp3_det⟩,
    ⟨hp5_col, hp5_gram, hp5_det⟩⟩

/-! ## Part 2 — Exact Galois Charge Conjugation `C29`, `C11` in `SO(H₃₀)` & `w ↦ w⁵` Obstruction -/

/-- Exact `k = 29` Galois charge-conjugation involution in `SO(H₃₀)` preserving `F₀ = span{e₀, e₄}`. -/
def C29 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 0, 0, 1, -1, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 1],
    ![0, 0, 0, 0, 0, -1, 1, 0],
    ![1, -1, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 1, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0, 0]]

/-- Induced orientation-reversing reflection `!![0, 1; 1, 0]` of `C29` on `F₀ = span{e₀, e₄}`. -/
def C29_F0 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- Explicit mixed norm-2 glue root `v_glue = e₅ ∈ ℤ⁸` in `H₃₀`. -/
def v_glue : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0]

/-- Exact `k = 11` Galois isometry in `SO(H₃₀)` (`11 ≡ -1 mod 6`, `11 ≡ 1 mod 5`, order `20`). -/
def C11 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 1, 0, 0, -1, -1, 1, 0],
    ![-1, 1, 1, 0, 0, -2, 0, 1],
    ![-1, 0, 1, 1, 0, -1, -1, 0],
    ![-1, 0, 0, 1, 1, -1, 0, -1],
    ![-1, 0, 1, 0, 0, -1, 0, 0],
    ![-1, -1, 1, 1, 1, -1, -1, 0],
    ![-1, -1, 0, 1, 1, 0, -1, -1],
    ![0, -1, 0, 0, 1, 0, 0, -1]]

private def M30_2 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 0, 0, 0, 1, -1, 0],
    ![0, 0, 0, 0, 0, 1, 0, -1],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, -1, 1, 0, 0],
    ![0, -1, 1, 0, 0, 1, -1, 0],
    ![0, -1, 0, 1, 0, 1, 0, -1],
    ![0, -1, 0, 0, 0, 1, 0, 0],
    ![1, -1, 0, 0, -1, 1, 0, 0]]

private def M30_4 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 0, 1, 0, 0, 0, -1],
    ![-1, 0, 0, 1, 1, 0, 0, -1],
    ![0, -1, 0, 1, 0, 1, 0, -1],
    ![0, 0, -1, 1, 0, 0, 1, -1],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![-1, 0, 0, 1, 0, 0, 0, 0],
    ![0, -1, 0, 1, 0, 0, 0, 0],
    ![0, 0, -1, 1, 0, 0, 0, 0]]

private def M30_5 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![-1, 0, 0, 0, 1, 0, 0, 0],
    ![0, -1, 0, 0, 0, 1, 0, 0],
    ![0, 0, -1, 0, 0, 0, 1, 0],
    ![0, 0, 0, -1, 0, 0, 0, 1]]

private def M30_6 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-1, 1, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 1, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 1, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 1, 0, 0],
    ![0, 0, 0, 0, -1, 0, 1, 0],
    ![0, 0, 0, 0, -1, 0, 0, 1],
    ![0, 0, 0, 0, -1, 0, 0, 0]]

private def M30_11 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 0, 0, -1, 1, 0, 0],
    ![0, 0, 0, 0, -1, 0, 1, 0],
    ![0, 0, 0, 0, -1, 0, 0, 1],
    ![0, 0, 0, 0, -1, 0, 0, 0],
    ![1, -1, 0, 0, -1, 1, 0, 0],
    ![1, 0, -1, 0, -1, 0, 1, 0],
    ![1, 0, 0, -1, -1, 0, 0, 1],
    ![1, 0, 0, 0, -1, 0, 0, 0]]

private def M30_29 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 1, 0, 0, -1],
    ![0, 0, 0, 0, 0, 1, 0, -1],
    ![0, 0, 0, 0, 0, 0, 1, -1],
    ![0, 0, 0, 1, 0, 0, 0, -1],
    ![-1, 0, 0, 1, 1, 0, 0, -1],
    ![0, -1, 0, 1, 0, 1, 0, -1],
    ![0, 0, -1, 1, 0, 0, 1, -1]]

private def C11_2 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 1, -1, 0, 0, 0, 0, 0],
    ![0, 1, 0, -1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, -1, 0],
    ![0, 0, 0, 0, 0, 1, 0, -1],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, -1, 1, 0, 0]]

private def C11_4 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 0, -1, 0, 0, 0, 0],
    ![1, 0, 0, -1, 0, 0, 0, 0],
    ![0, 1, 0, -1, 0, 0, 0, 0],
    ![0, 0, 1, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 1, 0, 0, -1],
    ![0, 0, 0, 0, 0, 1, 0, -1],
    ![0, 0, 0, 0, 0, 0, 1, -1]]

private def C11_5 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, 0, -1, -1, 1, 0, 1],
    ![1, 1, 0, -1, -2, 0, 1, 1],
    ![0, 1, 1, -1, -1, -1, 0, 2],
    ![0, 0, 1, 0, -1, 0, -1, 1],
    ![0, 1, 0, 0, -1, 0, 0, 1],
    ![-1, 1, 1, 0, -1, -1, 0, 1],
    ![-1, 0, 1, 1, 0, -1, -1, 1],
    ![-1, 0, 0, 1, 0, 0, -1, 0]]

private lemma M30_pow_5_eq : M30 ^ 5 = M30_5 := by
  have h2 : M30 * M30 = M30_2 := mul_eq8_of_bool (by decide)
  have h4 : M30_2 * M30_2 = M30_4 := mul_eq8_of_bool (by decide)
  have h5 : M30_4 * M30 = M30_5 := mul_eq8_of_bool (by decide)
  calc M30 ^ 5 = ((M30 * M30) * (M30 * M30)) * M30 := by
        rw [show (5 : ℕ) = (2 + 2) + 1 by norm_num, pow_add, pow_add, pow_two, pow_one]
    _ = M30_5 := by rw [h2, h4, h5]

private lemma M30_pow_6_eq : M30 ^ 6 = M30_6 := by
  have h6 : M30_5 * M30 = M30_6 := mul_eq8_of_bool (by decide)
  rw [pow_succ, M30_pow_5_eq, h6]

private lemma M30_pow_11_eq : M30 ^ 11 = M30_11 := by
  have h11 : M30_5 * M30_6 = M30_11 := mul_eq8_of_bool (by decide)
  rw [show (11 : ℕ) = 5 + 6 by norm_num, pow_add, M30_pow_5_eq, M30_pow_6_eq, h11]

private lemma M30_pow_29_eq : M30 ^ 29 = M30_29 := by
  have h30 : M30 ^ 30 = 1 := e6_oplus_a2_inside_H30_and_degree30_prim.2.2.2.2.2.1.2.2.1
  have hinv : M30 * M30_29 = 1 := mul_eq8_of_bool (by decide)
  calc M30 ^ 29 = M30 ^ 29 * (M30 * M30_29) := by rw [hinv, mul_one]
    _ = (M30 ^ 29 * M30) * M30_29 := by rw [mul_assoc]
    _ = M30 ^ 30 * M30_29 := by rw [← pow_succ]
    _ = M30_29 := by rw [h30, one_mul]

private lemma C29_det_one : C29.det = 1 := by
  let L : Matrix (Fin 8) (Fin 8) ℤ :=
    ![![1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 1, 1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 1, 1, 0],
      ![0, 0, 0, 0, 0, 1, 0, 1]]
  let U : Matrix (Fin 8) (Fin 8) ℤ :=
    ![![1, -1, 0, 0, 0, 0, 0, 0],
      ![0, -1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, -1, 0, 0],
      ![0, 0, 0, 0, 0, -1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1]]
  let σ : Equiv.Perm (Fin 8) :=
    Equiv.swap (0 : Fin 8) 4 * Equiv.swap 1 5 * Equiv.swap 2 7 * Equiv.swap 3 6
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (M := L)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (M := U)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hsign : (Equiv.Perm.sign σ : ℤ) = 1 := by
    simp only [σ, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 8) ≠ 4),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 8) ≠ 5),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 8) ≠ 7),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 8) ≠ 6)]
    decide
  have hfac : (L * U).submatrix σ id = C29 := by
    rw [mat_mul_eq_eval8 L U]; exact eq8_of_bool (by decide)
  rw [← hfac, Matrix.det_permute, hsign, Matrix.det_mul, hL, hU]
  norm_num

private lemma C11_det_one : C11.det = 1 := by
  let L : Matrix (Fin 8) (Fin 8) ℤ :=
    ![![2, 0, 0, 0, 0, 0, 0, 0],
      ![2, 2, 0, 0, 0, 0, 0, 0],
      ![2, 1, 2, 0, 0, 0, 0, 0],
      ![2, 1, 0, 2, 0, 0, 0, 0],
      ![2, 1, 0, -2, 2, 0, 0, 0],
      ![0, -1, 0, 2, 0, 2, 0, 0],
      ![2, 2, 2, -2, 2, 0, 2, 0],
      ![0, 1, 0, -2, 0, 0, 0, 2]]
  let U : Matrix (Fin 8) (Fin 8) ℤ :=
    ![![-2, 2, 2, 0, 0, -4, 0, 2],
      ![0, -4, 0, 2, 2, 2, -2, -2],
      ![0, 0, -2, 1, 1, 1, 1, -3],
      ![0, 0, 0, 1, -1, 1, -1, -1],
      ![0, 0, 0, 0, -2, 2, 0, -2],
      ![0, 0, 0, 0, 0, -2, 2, 0],
      ![0, 0, 0, 0, 0, 0, -2, 2],
      ![0, 0, 0, 0, 0, 0, 0, -2]]
  let σ : Equiv.Perm (Fin 8) :=
    Equiv.swap (0 : Fin 8) 1 * Equiv.swap 0 5 * Equiv.swap 2 3
  have hL : L.det = 256 := by
    rw [Matrix.det_of_isLowerTriangular (M := L)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hU : U.det = -256 := by
    rw [Matrix.det_of_isUpperTriangular (M := U)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hsign : (Equiv.Perm.sign σ : ℤ) = -1 := by
    simp only [σ, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 8) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 8) ≠ 5),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 8) ≠ 3)]
    decide
  have hfac : (L * U).submatrix σ id = (4 : ℤ) • C11 := by
    rw [mat_mul_eq_eval8 L U]; exact eq8_of_bool (by decide)
  have hdet_eq : (65536 : ℤ) = 4 ^ 8 * C11.det := by
    have h := congrArg Matrix.det hfac
    rw [Matrix.det_permute, hsign, Matrix.det_mul, hL, hU,
      Matrix.det_smul, Fintype.card_fin] at h
    simpa using h
  omega

private lemma conj_pow_of_conj {R : Type*} [Monoid R] {c a b : R} (h : c * a = b * c) :
    ∀ n : ℕ, c * a ^ n = b ^ n * c
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ, ← mul_assoc, conj_pow_of_conj h n, mul_assoc, h, ← mul_assoc]

private lemma intCast_map_pow {n : ℕ} (A : Matrix (Fin 8) (Fin 8) ℤ) :
    (A.map (Int.cast : ℤ → ℂ)) ^ n = (A ^ n).map (Int.cast : ℤ → ℂ) := by
  let f : Matrix (Fin 8) (Fin 8) ℤ →+* Matrix (Fin 8) (Fin 8) ℂ :=
    RingHom.mapMatrix (Int.castRingHom ℂ)
  change (f A) ^ n = f (A ^ n)
  exact (map_pow f A n).symm

/--
**Proved:**
1. **`C29` Galois charge conjugation in `SO(H₃₀)`:** `C29ᵀ * H30 * C29 = H30`, `C29 * C29 = 1`,
   `C29.det = 1`, `C29 * M30 = M30 ^ 29 * C29`, and `C29 * (M30 ^ 5) = (M30 ^ 5) ^ 5 * C29`.
2. **Native fibre preservation & `27 ↔ 27̄` coset swap:** `C29 * inclFibre 0 = inclFibre 0 * C29_F0`
   with `C29_F0.det = -1`; the explicit mixed root `v_glue = e₅` has `v_glue ⬝ᵥ H30 *ᵥ v_glue = 2`,
   `F₀`-pairing `(inclFibre 0)ᵀ *ᵥ (H30 *ᵥ v_glue) = ![1, -1]` (coset `(1, 2) mod 3`), and its
   `C29`-conjugate has `F₀`-pairing `(inclFibre 0)ᵀ *ᵥ (H30 *ᵥ (C29 *ᵥ v_glue)) = ![-1, 1]`
   (conjugate coset `(2, 1) mod 3`).
3. **`C11` Galois isometry in `SO(H₃₀)`:** `C11ᵀ * H30 * C11 = H30`, `C11.det = 1`,
   `C11 * M30 = M30 ^ 11 * C11`, `C11 * (M30 ^ 5) = (M30 ^ 5) ^ 5 * C11`,
   `C11 * (M30 ^ 6) = (M30 ^ 6) * C11`, and `C11 ^ 20 = 1`.
4. **Non-invertibility obstruction for `w ↦ w⁵`:** no invertible matrix `C : Matrix (Fin 8) (Fin 8) ℂ`
   satisfies `C * (M30.map Int.cast) = ((M30 ^ 5).map Int.cast) * C`.

**Intuition:** Both `k = 29` and `k = 11` lift to exact special-orthogonal lattice isometries in
`SO(H₃₀)` reversing the 6-fold trefoil rotation `M30⁵` — with `C29` acting as exact `27 ↔ 27̄`
charge conjugation on the native `A₂ ⊕ E₆` glue cosets — whereas the 5-to-1 power map `w ↦ w⁵`
collapses order `30` to order `6` and cannot be implemented by any invertible linear conjugation.
-/
@[unconditional]
theorem h30_galois_charge_conjugation_and_w5_obstruction :
    (C29ᵀ * H30 * C29 = H30 ∧ C29 * C29 = 1 ∧ C29.det = 1 ∧
      C29 * M30 = M30 ^ 29 * C29 ∧ C29 * (M30 ^ 5) = (M30 ^ 5) ^ 5 * C29) ∧
    (C29 * inclFibre 0 = inclFibre 0 * C29_F0 ∧ C29_F0.det = -1 ∧
      v_glue ⬝ᵥ H30 *ᵥ v_glue = 2 ∧
      (inclFibre 0)ᵀ *ᵥ (H30 *ᵥ v_glue) = ![1, -1] ∧
      ((inclFibre 0)ᵀ *ᵥ (H30 *ᵥ v_glue)) 0 % 3 = 1 ∧
      ((inclFibre 0)ᵀ *ᵥ (H30 *ᵥ v_glue)) 1 % 3 = 2 ∧
      (inclFibre 0)ᵀ *ᵥ (H30 *ᵥ (C29 *ᵥ v_glue)) = ![-1, 1] ∧
      ((inclFibre 0)ᵀ *ᵥ (H30 *ᵥ (C29 *ᵥ v_glue))) 0 % 3 = 2 ∧
      ((inclFibre 0)ᵀ *ᵥ (H30 *ᵥ (C29 *ᵥ v_glue))) 1 % 3 = 1) ∧
    (C11ᵀ * H30 * C11 = H30 ∧ C11.det = 1 ∧
      C11 * M30 = M30 ^ 11 * C11 ∧
      C11 * (M30 ^ 5) = (M30 ^ 5) ^ 5 * C11 ∧
      C11 * (M30 ^ 6) = (M30 ^ 6) * C11 ∧
      C11 ^ 20 = 1) ∧
    (¬ ∃ C : Matrix (Fin 8) (Fin 8) ℂ, C.det ≠ 0 ∧
      C * (M30.map (Int.cast : ℤ → ℂ)) = (M30 ^ 5).map (Int.cast : ℤ → ℂ) * C) := by
  have hM30_30 : M30 ^ 30 = 1 := e6_oplus_a2_inside_H30_and_degree30_prim.2.2.2.2.2.1.2.2.1
  have hC29_iso : C29ᵀ * H30 * C29 = H30 := by
    rw [mat_mul_eq_eval8 C29ᵀ H30]; exact mul_eq8_of_bool (by decide)
  have hC29_sq : C29 * C29 = 1 := mul_eq8_of_bool (by decide)
  have hC29_M30 : C29 * M30 = M30 ^ 29 * C29 := by
    rw [M30_pow_29_eq, mat_mul_eq_eval8 C29 M30, mat_mul_eq_eval8 M30_29 C29]
    exact eq8_of_bool (by decide)
  have hC29_R6 : C29 * (M30 ^ 5) = (M30 ^ 5) ^ 5 * C29 := by
    calc C29 * M30 ^ 5 = (M30 ^ 29) ^ 5 * C29 := conj_pow_of_conj hC29_M30 5
      _ = M30 ^ (30 * 4 + 25) * C29 := by rw [← pow_mul]
      _ = ((M30 ^ 30) ^ 4 * M30 ^ 25) * C29 := by rw [pow_add, pow_mul]
      _ = (M30 ^ 5) ^ 5 * C29 := by rw [hM30_30, one_pow, one_mul, ← pow_mul]
  have hC29_F0 : C29 * inclFibre 0 = inclFibre 0 * C29_F0 := by
    ext i j; revert i j; decide
  have hC29_F0_det : C29_F0.det = -1 := by simp [C29_F0, Matrix.det_fin_two]
  have hglue_norm : v_glue ⬝ᵥ H30 *ᵥ v_glue = 2 := by decide
  have hglue_pair : (inclFibre 0)ᵀ *ᵥ (H30 *ᵥ v_glue) = ![1, -1] := by
    ext i; revert i; decide
  have hglue_conj : (inclFibre 0)ᵀ *ᵥ (H30 *ᵥ (C29 *ᵥ v_glue)) = ![-1, 1] := by
    ext i; revert i; decide
  have hC11_iso : C11ᵀ * H30 * C11 = H30 := by
    rw [mat_mul_eq_eval8 C11ᵀ H30]; exact mul_eq8_of_bool (by decide)
  have hC11_M30 : C11 * M30 = M30 ^ 11 * C11 := by
    rw [M30_pow_11_eq, mat_mul_eq_eval8 C11 M30, mat_mul_eq_eval8 M30_11 C11]
    exact eq8_of_bool (by decide)
  have hC11_R6 : C11 * (M30 ^ 5) = (M30 ^ 5) ^ 5 * C11 := by
    calc C11 * M30 ^ 5 = (M30 ^ 11) ^ 5 * C11 := conj_pow_of_conj hC11_M30 5
      _ = M30 ^ (30 + 25) * C11 := by rw [← pow_mul]
      _ = (M30 ^ 30 * M30 ^ 25) * C11 := by rw [pow_add]
      _ = (M30 ^ 5) ^ 5 * C11 := by rw [hM30_30, one_mul, ← pow_mul]
  have hC11_P5 : C11 * (M30 ^ 6) = (M30 ^ 6) * C11 := by
    calc C11 * M30 ^ 6 = (M30 ^ 11) ^ 6 * C11 := conj_pow_of_conj hC11_M30 6
      _ = M30 ^ (30 * 2 + 6) * C11 := by rw [← pow_mul]
      _ = ((M30 ^ 30) ^ 2 * M30 ^ 6) * C11 := by rw [pow_add, pow_mul]
      _ = (M30 ^ 6) * C11 := by rw [hM30_30, one_pow, one_mul]
  have hC11_20 : C11 ^ 20 = 1 := by
    have h2 : C11 * C11 = C11_2 := mul_eq8_of_bool (by decide)
    have h4 : C11_2 * C11_2 = C11_4 := mul_eq8_of_bool (by decide)
    have h5 : C11_4 * C11 = C11_5 := mul_eq8_of_bool (by decide)
    have h10 : C11_5 * C11_5 = -1 := mul_eq8_of_bool (by decide)
    have hC11_5 : C11 ^ 5 = C11_5 := by
      calc C11 ^ 5 = ((C11 * C11) * (C11 * C11)) * C11 := by
            rw [show (5 : ℕ) = (2 + 2) + 1 by norm_num, pow_add, pow_add, pow_two, pow_one]
        _ = C11_5 := by rw [h2, h4, h5]
    have hC11_10 : C11 ^ 10 = -1 := by
      rw [show (10 : ℕ) = 5 + 5 by norm_num, pow_add, hC11_5, h10]
    rw [show (20 : ℕ) = 10 * 2 by norm_num, pow_mul, hC11_10]; norm_num
  have hw5_obs : ¬ ∃ C : Matrix (Fin 8) (Fin 8) ℂ, C.det ≠ 0 ∧
      C * (M30.map (Int.cast : ℤ → ℂ)) = (M30 ^ 5).map (Int.cast : ℤ → ℂ) * C := by
    rintro ⟨C, hdet, hconj⟩
    have hpow6 : C * (M30.map (Int.cast : ℤ → ℂ)) ^ 6 =
        ((M30 ^ 5).map (Int.cast : ℤ → ℂ)) ^ 6 * C := conj_pow_of_conj hconj 6
    have hrhs : ((M30 ^ 5).map (Int.cast : ℤ → ℂ)) ^ 6 = 1 := by
      rw [intCast_map_pow, ← pow_mul, show 5 * 6 = 30 by norm_num, hM30_30]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hrhs, one_mul] at hpow6
    have hunit : IsUnit C :=
      (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hA6 : (M30.map (Int.cast : ℤ → ℂ)) ^ 6 = 1 :=
      hunit.mul_left_cancel (by rw [mul_one]; exact hpow6)
    rw [intCast_map_pow] at hA6
    have h00 := congrFun (congrFun hA6 0) 0
    simp only [Matrix.map_apply, Matrix.one_apply_eq, M30_pow_6_eq] at h00
    change ((-1 : ℤ) : ℂ) = 1 at h00
    norm_num at h00
  exact ⟨⟨hC29_iso, hC29_sq, C29_det_one, hC29_M30, hC29_R6⟩,
    ⟨hC29_F0, hC29_F0_det, hglue_norm, hglue_pair,
      by rw [hglue_pair]; decide, by rw [hglue_pair]; decide,
      hglue_conj, by rw [hglue_conj]; decide, by rw [hglue_conj]; decide⟩,
    ⟨hC11_iso, C11_det_one, hC11_M30, hC11_R6, hC11_P5, hC11_20⟩,
    hw5_obs⟩

/-! ## Part 3 — Exact `ℳ_{0,5}` Unification of the 5-Observer Bipyramid & Regular Pentagon -/

/-- Möbius-normalised cross-ratio sending `(p1, p2, p3) ↦ (0, 1, ∞)`. -/
noncomputable def mobiusCR (p1 p2 p3 z : ℂ) : ℂ :=
  ((z - p1) * (p2 - p3)) / ((z - p3) * (p2 - p1))

/-- Value of `mobiusCR p1 p2 p3` at `z = ∞`: `(p2 - p3) / (p2 - p1)`. -/
noncomputable def mobiusCRInf (p1 p2 p3 : ℂ) : ℂ :=
  (p2 - p3) / (p2 - p1)

/-- Primitive fifth root of unity `ζ₅ = exp(2πi / 5)`. -/
noncomputable def zeta5 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma zeta5_pow_five : zeta5 ^ 5 = 1 := by
  simp only [zeta5, ← Complex.exp_nat_mul]
  rw [show ((5 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_two_pi_mul_I

private lemma zeta5_eq_cos_sin :
    zeta5 = ((Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
  simp only [zeta5]
  rw [show 2 * Real.pi * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I]

private lemma zeta5_pow_four_eq_cos_sin :
    zeta5 ^ 4 = ((Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) -
      ((Real.sin (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
  simp only [zeta5, ← Complex.exp_nat_mul]
  have harg : ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) =
      (2 * Real.pi * Complex.I) + (((-(2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma zeta5_sq_eq_cos_sin :
    zeta5 ^ 2 = ((Real.cos (4 * Real.pi / 5) : ℝ) : ℂ) +
      ((Real.sin (4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
  simp only [zeta5, ← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) = ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.exp_ofReal_mul_I]

private lemma sin_two_pi_div_five_pos : 0 < Real.sin (2 * Real.pi / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma sin_four_pi_div_five_pos : 0 < Real.sin (4 * Real.pi / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma cos_two_pi_div_five_pos : 0 < Real.cos (2 * Real.pi / 5) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma zeta5_ne_zero : zeta5 ≠ 0 := by
  intro h; have := zeta5_pow_five; rw [h] at this; norm_num at this

private lemma zeta5_ne_one : zeta5 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [zeta5_eq_cos_sin] at him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, Complex.one_im] at him
  linarith [sin_two_pi_div_five_pos]

private lemma zeta5_sq_ne_one : zeta5 ^ 2 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [zeta5_sq_eq_cos_sin] at him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, Complex.one_im] at him
  linarith [sin_four_pi_div_five_pos]

private lemma zeta5_sub_pow_four_ne_zero : zeta5 - zeta5 ^ 4 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [zeta5_pow_four_eq_cos_sin, zeta5_eq_cos_sin] at him
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, Complex.zero_im] at him
  linarith [sin_two_pi_div_five_pos]

private lemma zeta5_cyclotomic_sum : 1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4 = 0 := by
  have hfac : (zeta5 - 1) * (1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4) = 0 := by
    calc (zeta5 - 1) * (1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4)
        = zeta5 ^ 5 - 1 := by ring
      _ = 0 := by rw [zeta5_pow_five, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr zeta5_ne_one)

private lemma zeta5_add_pow_four_eq_phiInv : zeta5 + zeta5 ^ 4 = (phiInv : ℂ) := by
  set c : ℝ := 2 * Real.cos (2 * Real.pi / 5)
  have hc_eq : zeta5 + zeta5 ^ 4 = (c : ℂ) := by
    rw [zeta5_pow_four_eq_cos_sin, zeta5_eq_cos_sin]
    simp only [c]; push_cast; ring
  have hc_quad_C : ((c ^ 2 + c - 1 : ℝ) : ℂ) = 0 := by
    have h1 : (c : ℂ) ^ 2 + (c : ℂ) - 1 = 0 := by
      rw [← hc_eq]
      linear_combination zeta5_cyclotomic_sum + (zeta5 ^ 3 + 2) * zeta5_pow_five
    simpa [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one] using h1
  have hc_quad : c ^ 2 + c - 1 = 0 := Complex.ofReal_eq_zero.mp hc_quad_C
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : (c - phiInv) * (c + phi) = 0 := by
    unfold phiInv phi; nlinarith [hsq5, hc_quad]
  have hc_pos : 0 < c := by dsimp only [c]; linarith [cos_two_pi_div_five_pos]
  have hphi_pos : 0 < phi := by
    unfold phi; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  have hc_phiInv : c = phiInv := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · linarith
  rw [hc_eq, hc_phiInv]

/--
**Proved:**
1. **Möbius normalisation:** For pairwise distinct `p1, p2, p3 : ℂ`,
   `mobiusCR p1 p2 p3 p1 = 0` and `mobiusCR p1 p2 p3 p2 = 1`.
2. **5-observer bipyramid `{1, ω, ω²; 0, ∞}`:**
   `mobiusCR 1 omegaC (omegaC ^ 2) 0 = lamP`, `mobiusCRInf 1 omegaC (omegaC ^ 2) = lamM`,
   `({mobiusCR 1 omegaC (omegaC ^ 2) 0, mobiusCRInf 1 omegaC (omegaC ^ 2)} : Set ℂ) = {lamP, lamM}`,
   with `x_bip * y_bip = 1`, `x_bip + y_bip = 1`, and `x_bip² - x_bip + 1 = 0`.
3. **Regular pentagon `{1, ζ₅², ζ₅⁴; ζ₅, ζ₅³}`:**
   `zeta5 ^ 5 = 1`, `zeta5 ≠ 1`,
   `mobiusCR 1 (zeta5 ^ 2) (zeta5 ^ 4) zeta5 = (phiInv : ℂ)`,
   `mobiusCR 1 (zeta5 ^ 2) (zeta5 ^ 4) (zeta5 ^ 3) = (phi : ℂ)`,
   with `phiInv * phi = 1`, `phi - phiInv = 1`, and `phi² - phi - 1 = 0`.

**Intuition:** In the same `ℳ_{0,5}` cross-ratio normalisation `(p1, p2, p3) ↦ (0, 1, ∞)`, the
Eisenstein polar bipyramid produces the conjugate sixth-root pair `{lamP, lamM}` (`λ² - λ + 1 = 0`),
while the regular pentagon produces the reciprocal golden pair `{phiInv, phi}` (`φ² - φ - 1 = 0`).
-/
@[unconditional]
theorem m05_bipyramid_and_pentagon_unification :
    (∀ p1 p2 p3 : ℂ, p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      mobiusCR p1 p2 p3 p1 = 0 ∧ mobiusCR p1 p2 p3 p2 = 1) ∧
    (mobiusCR 1 omegaC (omegaC ^ 2) 0 = lamP ∧
      mobiusCRInf 1 omegaC (omegaC ^ 2) = lamM ∧
      ({mobiusCR 1 omegaC (omegaC ^ 2) 0, mobiusCRInf 1 omegaC (omegaC ^ 2)} : Set ℂ) =
        {lamP, lamM} ∧
      mobiusCR 1 omegaC (omegaC ^ 2) 0 * mobiusCRInf 1 omegaC (omegaC ^ 2) = 1 ∧
      mobiusCR 1 omegaC (omegaC ^ 2) 0 + mobiusCRInf 1 omegaC (omegaC ^ 2) = 1 ∧
      (mobiusCR 1 omegaC (omegaC ^ 2) 0) ^ 2 - mobiusCR 1 omegaC (omegaC ^ 2) 0 + 1 = 0) ∧
    (zeta5 ^ 5 = 1 ∧ zeta5 ≠ 1 ∧
      mobiusCR 1 (zeta5 ^ 2) (zeta5 ^ 4) zeta5 = (phiInv : ℂ) ∧
      mobiusCR 1 (zeta5 ^ 2) (zeta5 ^ 4) (zeta5 ^ 3) = (phi : ℂ) ∧
      phiInv * phi = 1 ∧ phi - phiInv = 1 ∧ phi ^ 2 - phi - 1 = 0) := by
  have hnorm : ∀ p1 p2 p3 : ℂ, p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      mobiusCR p1 p2 p3 p1 = 0 ∧ mobiusCR p1 p2 p3 p2 = 1 := fun p1 p2 p3 h12 _ h23 => by
    constructor
    · simp [mobiusCR]
    · simp only [mobiusCR]
      have hd1 : p2 - p3 ≠ 0 := sub_ne_zero.mpr h23
      have hd2 : p2 - p1 ≠ 0 := sub_ne_zero.mpr h12.symm
      field_simp [hd1, hd2]
  have hw3 : omegaC ^ 3 = 1 := omegaC_identities.2.1
  have hw0 : omegaC ≠ 0 := fun h => by have := hw3; simp [h] at this
  have hw1 : omegaC - 1 ≠ 0 := sub_ne_zero.mpr omegaC_identities.2.2.2.2.2.2.1
  have hw2 : (0 : ℂ) - omegaC ^ 2 ≠ 0 := by
    rw [zero_sub]; exact neg_ne_zero.mpr (pow_ne_zero 2 hw0)
  have hbip_x : mobiusCR 1 omegaC (omegaC ^ 2) 0 = lamP := by
    rw [mobiusCR, lamP_lamM_algebra.1, div_eq_iff (mul_ne_zero hw2 hw1)]
    linear_combination (-omegaC ^ 2 + omegaC) * hw3
  have hbip_y : mobiusCRInf 1 omegaC (omegaC ^ 2) = lamM := by
    rw [mobiusCRInf, lamP_lamM_algebra.2.1, div_eq_iff hw1]; ring
  have hbip_set : ({mobiusCR 1 omegaC (omegaC ^ 2) 0, mobiusCRInf 1 omegaC (omegaC ^ 2)} : Set ℂ) =
      {lamP, lamM} := by rw [hbip_x, hbip_y]
  have hz5 := zeta5_pow_five
  have hden_pent1 : (zeta5 - zeta5 ^ 4) * (zeta5 ^ 2 - 1) ≠ 0 :=
    mul_ne_zero zeta5_sub_pow_four_ne_zero (sub_ne_zero.mpr zeta5_sq_ne_one)
  have hden_pent2 : (zeta5 ^ 3 - zeta5 ^ 4) * (zeta5 ^ 2 - 1) ≠ 0 := by
    have h34 : zeta5 ^ 3 - zeta5 ^ 4 ≠ 0 := by
      have hfac : zeta5 ^ 3 - zeta5 ^ 4 = zeta5 ^ 3 * (1 - zeta5) := by ring
      rw [hfac]
      exact mul_ne_zero (pow_ne_zero 3 zeta5_ne_zero) (sub_ne_zero.mpr zeta5_ne_one.symm)
    exact mul_ne_zero h34 (sub_ne_zero.mpr zeta5_sq_ne_one)
  have hpent1 : mobiusCR 1 (zeta5 ^ 2) (zeta5 ^ 4) zeta5 = (phiInv : ℂ) := by
    rw [mobiusCR, ← zeta5_add_pow_four_eq_phiInv, div_eq_iff hden_pent1]
    linear_combination (zeta5 ^ 5 - zeta5 ^ 3) * hz5
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_sub : phi - phiInv = 1 := by unfold phi phiInv; ring
  have hphi_mul : phiInv * phi = 1 := by unfold phiInv phi; nlinarith [hsq5]
  have hphi_quad : phi ^ 2 - phi - 1 = 0 := by unfold phi; nlinarith [hsq5]
  have hphi_eq_C : (phi : ℂ) = 1 + (phiInv : ℂ) := by
    exact_mod_cast (by linarith [hphi_sub] : phi = 1 + phiInv)
  have hpent2 : mobiusCR 1 (zeta5 ^ 2) (zeta5 ^ 4) (zeta5 ^ 3) = (phi : ℂ) := by
    rw [mobiusCR, hphi_eq_C, ← zeta5_add_pow_four_eq_phiInv, div_eq_iff hden_pent2]
    linear_combination (zeta5 ^ 5 - zeta5 ^ 4 - zeta5 ^ 3 + zeta5 ^ 2) * hz5
  exact ⟨hnorm,
    ⟨hbip_x, hbip_y, hbip_set,
      by rw [hbip_x, hbip_y]; exact lamP_lamM_algebra.2.2.2.2.2.1,
      by rw [hbip_x, hbip_y]; exact lamP_lamM_algebra.2.2.2.2.1,
      by rw [hbip_x]; exact lamP_lamM_algebra.2.2.1⟩,
    ⟨hz5, zeta5_ne_one, hpent1, hpent2, hphi_mul, hphi_sub, hphi_quad⟩⟩

/-! ## Part 4 — Master Unconditional Theorem -/

/--
**Proved:** Master unconditional (`𝒱 = ∅`, `smooth: no`) certificate bundling:
1. All three native coordinate prime cuts of `H₃₀` (`B_p2` for `A₁ ⊕ E₇` at index `2`, `B_p3` for
   `A₂ ⊕ E₆` at index `3`, and `B_p5` for `A₄ ⊕ A₄` at index `5`, together with positive-definite
   even Bourbaki `E7Gram` and `A4Gram`);
2. Exact Galois charge-conjugation isometries `C29, C11 ∈ SO(H₃₀)` (including native `F₀`
   preservation with `det = -1`, explicit `27 ↔ 27̄` glue-coset swap `(1, 2) ↔ (2, 1) mod 3` on
   `v_glue = e₅`, `C11 ^ 20 = 1`, and non-invertibility of `w ↦ w⁵` over `GL₈(ℂ)`); and
3. Exact `ℳ_{0,5}` unification evaluating the 5-observer bipyramid `{1, ω, ω²; 0, ∞}` to
   `{lamP, lamM}` (`λ² - λ + 1 = 0`) and the regular pentagon `{1, ζ₅², ζ₅⁴; ζ₅, ζ₅³}` to
   `{phiInv, phi}` (`φ² - φ - 1 = 0`).

**Intuition:** Single unconditional entry point uniting the three prime cuts (`2, 3, 5`) of `H₃₀`,
Galois charge conjugation in `SO(H₃₀)`, and the `ℳ_{0,5}` bipyramid–pentagon duality.
-/
@[unconditional]
theorem h30_three_prime_cuts_galois_conjugation_and_m05_unification_master :
    ((E7Gram.IsSymm ∧ E7Gram.det = 2 ∧
        (∀ x : Fin 7 → ℤ, Even (x ⬝ᵥ E7Gram.mulVec x)) ∧
        (∀ x : Fin 7 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ E7Gram.mulVec x)) ∧
      (A4Gram.IsSymm ∧ A4Gram.det = 5 ∧
        (∀ x : Fin 4 → ℤ, Even (x ⬝ᵥ A4Gram.mulVec x)) ∧
        (∀ x : Fin 4 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ A4Gram.mulVec x)) ∧
      (B_p2ᵀ * H30 * B_p2 = blockA1E7 ∧ (B_p2.det = 2 ∨ B_p2.det = -2)) ∧
      (B_p3ᵀ * H30 * B_p3 = blockA2E6 ∧ (B_p3.det = 3 ∨ B_p3.det = -3)) ∧
      (B_p5ᵀ * H30 * B_p5 = blockA4A4 ∧ (B_p5.det = 5 ∨ B_p5.det = -5))) ∧
    ((C29ᵀ * H30 * C29 = H30 ∧ C29 * C29 = 1 ∧ C29.det = 1 ∧ C29 * M30 = M30 ^ 29 * C29) ∧
      (C29 * inclFibre 0 = inclFibre 0 * C29_F0 ∧ C29_F0.det = -1 ∧
        v_glue ⬝ᵥ H30 *ᵥ v_glue = 2 ∧
        (inclFibre 0)ᵀ *ᵥ (H30 *ᵥ v_glue) = ![1, -1] ∧
        (inclFibre 0)ᵀ *ᵥ (H30 *ᵥ (C29 *ᵥ v_glue)) = ![-1, 1]) ∧
      (C11ᵀ * H30 * C11 = H30 ∧ C11.det = 1 ∧ C11 * M30 = M30 ^ 11 * C11 ∧
        C11 * (M30 ^ 5) = (M30 ^ 5) ^ 5 * C11 ∧ C11 * (M30 ^ 6) = (M30 ^ 6) * C11 ∧
        C11 ^ 20 = 1) ∧
      (¬ ∃ C : Matrix (Fin 8) (Fin 8) ℂ, C.det ≠ 0 ∧
        C * (M30.map (Int.cast : ℤ → ℂ)) = (M30 ^ 5).map (Int.cast : ℤ → ℂ) * C)) ∧
    ((∀ p1 p2 p3 : ℂ, p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
        mobiusCR p1 p2 p3 p1 = 0 ∧ mobiusCR p1 p2 p3 p2 = 1) ∧
      (mobiusCR 1 omegaC (omegaC ^ 2) 0 = lamP ∧ mobiusCRInf 1 omegaC (omegaC ^ 2) = lamM ∧
        mobiusCR 1 omegaC (omegaC ^ 2) 0 * mobiusCRInf 1 omegaC (omegaC ^ 2) = 1 ∧
        mobiusCR 1 omegaC (omegaC ^ 2) 0 + mobiusCRInf 1 omegaC (omegaC ^ 2) = 1) ∧
      (mobiusCR 1 (zeta5 ^ 2) (zeta5 ^ 4) zeta5 = (phiInv : ℂ) ∧
        mobiusCR 1 (zeta5 ^ 2) (zeta5 ^ 4) (zeta5 ^ 3) = (phi : ℂ) ∧
        phiInv * phi = 1 ∧ phi - phiInv = 1 ∧ phi ^ 2 - phi - 1 = 0)) := by
  have p1 := h30_all_three_native_coordinate_prime_cuts
  have p2 := h30_galois_charge_conjugation_and_w5_obstruction
  have p3 := m05_bipyramid_and_pentagon_unification
  exact ⟨⟨p1.1, p1.2.1, ⟨p1.2.2.1.2.1, p1.2.2.1.2.2⟩,
      ⟨p1.2.2.2.1.2.1, p1.2.2.2.1.2.2⟩, ⟨p1.2.2.2.2.2.1, p1.2.2.2.2.2.2⟩⟩,
    ⟨⟨p2.1.1, p2.1.2.1, p2.1.2.2.1, p2.1.2.2.2.1⟩,
      ⟨p2.2.1.1, p2.2.1.2.1, p2.2.1.2.2.1, p2.2.1.2.2.2.1, p2.2.1.2.2.2.2.2.2.1⟩,
      p2.2.2.1, p2.2.2.2⟩,
    ⟨p3.1, ⟨p3.2.1.1, p3.2.1.2.1, p3.2.1.2.2.2.1, p3.2.1.2.2.2.2.1⟩,
      ⟨p3.2.2.2.2.1, p3.2.2.2.2.2.1, p3.2.2.2.2.2.2.1, p3.2.2.2.2.2.2.2.1,
        p3.2.2.2.2.2.2.2.2⟩⟩⟩

end UniversalRelativityCert.Frontiers.H30ThreePrimeCutsGaloisConjugationAndM05Unification
