import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Physics.E6CubicYukawaAndOrbifoldHierarchy

set_option autoImplicit false

/-!
# `Γ(3) ≅ A₄` `τ = ω + δ` CKM, Seesaw & PMNS Structural Obstructions

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the exact algebraic obstructions
of single-modulus `Γ(3) ≅ A₄` flavour textures around `τ = ω`:
1. **Exact `Γ(3) ≅ A₄` weight-2/4/6 covariance & `M_{A4}`:** Reusing `omega`, `rhoS`, `rhoT`,
   `rhoST`, `e6OfY`, and `yOmega` from `E6CubicYukawaAndOrbifoldHierarchy`, defines the symmetric
   and skew-symmetric `A₄` triplet contractions `yS`, `yA`, the singlet pairing `p1Mat`, the
   triplet–singlet Yukawa `mA4`, the weight-4 singlet `y4Singlet1p` and triplet `y4Triplet`, and
   the weight-6 triplet `y6Triplet3p`. Proves exact symmetry/skewness, `S`- and `T`-covariance
   (`rhoSᵀ * M(rhoS Y) * rhoS = M(Y)`, `rhoTᵀ * M(rhoT Y) * rhoT = M(Y)` for `yS`, `yA`;
   `rhoTᵀ * mA4(rhoT Y) = mA4(Y) * diag(1, ω, ω²)` and `rhoSᵀ * mA4(rhoS Y) = mA4(Y)`), exact
   determinant identities `det (yS Y) = -2 * e6OfY Y` and `det (mA4 Y) = e6OfY Y`, the `yOmega y₁`
   closed forms `y4Singlet1p = (9/4) ω y₁²` and `ST`-eigenvalues `ω` (`y4Triplet`) and `1`
   (`y6Triplet3p`), and sign-flip negative controls breaking `T`- and `S`-covariance.
2. **Exact `yS(ω)` full-rank `(3/2, 3/2, 3)` degeneracy & `mA4(ω)` column orthogonality:**
   Proves that `yS (yOmega y₁) * (yS (yOmega y₁))ᴴ` has exact characteristic polynomial
   `(X - (9/4)|y₁|²)² * (X - 9|y₁|²)` — full rank `3` whenever `y₁ ≠ 0`, with doubly-degenerate
   singular values `(3/2, 3/2, 3)|y₁|` (forcing `r_{Δm²}(ω) = 0`) — and that `mA4 (yOmega y₁)`
   has mutually orthogonal columns of equal squared norm `(9/4)|y₁|²` and determinant
   `(27/8) y₁³ ≠ 0`.
3. **`A₄`-invariant seesaw `g P₁` vs. `T`-breaking `g I₃`:** Proves `rhoTᵀ * p1Mat * rhoT = p1Mat`
   and `rhoSᵀ * p1Mat * rhoS = p1Mat`, whereas `rhoTᵀ * 1 * rhoT ≠ 1` (so `yS + g I₃` breaks
   `T`-covariance for every `g ≠ 0`). Proves exact characteristic polynomials
   `charpoly (p1Mat * yS (yOmega y₁)) = X³ - (27/4) y₁³` and
   `charpoly (yS (yOmega y₁)) = X³ + 3 ω² y₁ X² + (27/4) ω y₁² X + (27/4) y₁³`, exact seesaw
   pole conditions `det (yS (yOmega y₁) + g p1Mat) = -(g³ + (27/4) y₁³)`, and the three exact
   `I₃` pole roots `g = (3/2) ω² y₁` and `g = (3/4)(1 ± i√7) ω² y₁`.
4. **Exact Jarlskog identity sign `+2`, common-phase CP no-go, & `Re τ = -1/2` CP:**
   For ANY `3 × 3` unitary `Uu, Ud` and real diagonal entries `du, dd` with `V = Uuᴴ * Ud`,
   proves the exact sign `+2`:
   `jarlskogInv Hu Hd = 2 * Δu * Δd * (V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)).im`.
   Proves BOTH right-acting shared spurion (`M_q = C_q D`) and left-acting shared spurion
   (`M_q = D C_q`, including `D = diag(ε², ε, 1)`) give `jarlskogInv = 0` under both
   `M_q M_qᴴ` and `M_qᴴ M_q`. Includes the exact `3 × 3` DFT unitary negative control with
   `J_CP = √3 / 18 ≠ 0` and `jarlskogInv Hu Hd = 4√3 / 3 = 2 Δu Δd J_CP`. Proves the general
   CP-symmetry vanishing theorem (`P * H_q * Pᴴ = H_qᵀ` for unitary `P` implies
   `det [Hu, Hd] = 0`, hence `jarlskogInv = 0`) and applies it directly to `Re τ = -1/2`
   (`star (Y i) = (rhoT *ᵥ Y) i`) for real linear combinations `a_q yS + b_q yA`.
5. **Master headline:** `orbifold_tau_omega_ckm_seesaw_pmns_obstructions_headline`.

**Intuition:** Isolates the exact algebraic obstructions of single-modulus `Γ(3) ≅ A₄` flavour
textures around `τ = ω`: full-rank doubly-degenerate `Y_S(ω)`, exact seesaw poles separating
`A₄`-invariant `g P₁` from `T`-breaking `g I₃`, the exact `+2` Jarlskog commutator sign,
universal CP cancellation for both right- and left-acting shared spurions, and exact CP
conservation on the `Re τ = -1/2` line.
-/

namespace UniversalRelativityCert.Physics.OrbifoldTauOmegaCKMSeesawPMNSObstructions

open scoped BigOperators Matrix
open Matrix Polynomial
open UniversalRelativityCert.Physics.E6CubicYukawaAndOrbifoldHierarchy

private lemma omega_pow_four : omega ^ 4 = omega := by
  calc omega ^ 4 = omega ^ 3 * omega := by ring
    _ = omega := by rw [omega_cube, one_mul]

private lemma omega_pow_five : omega ^ 5 = omega ^ 2 := by
  calc omega ^ 5 = omega ^ 3 * omega ^ 2 := by ring
    _ = omega ^ 2 := by rw [omega_cube, one_mul]

private lemma omega_pow_six : omega ^ 6 = 1 := by
  calc omega ^ 6 = (omega ^ 3) ^ 2 := by ring
    _ = 1 := by rw [omega_cube]; norm_num

private lemma omega_pow_seven : omega ^ 7 = omega := by
  calc omega ^ 7 = omega ^ 6 * omega := by ring
    _ = omega := by rw [omega_pow_six, one_mul]

private lemma conj_mul_self (z : ℂ) : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

private lemma conj_omega : starRingEnd ℂ omega = omega ^ 2 := by
  simpa [Complex.star_def] using star_omega

private lemma conj_omega_sq : starRingEnd ℂ (omega ^ 2) = omega := by
  simpa [Complex.star_def] using star_omega_sq

private lemma omega_sq_eq : omega ^ 2 = -1 - omega := by
  linear_combination one_add_omega_add_omega_sq

private lemma normSq_eq_star_mul (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

private lemma matrix_ofReal_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_three]

-- Section 1: Exact `Γ(3) ≅ A₄` Weight-2/4/6 Covariance & `M_{A4}`

-- Exact `A₄`-invariant singlet bilinear pairing `P₁` (`aᵀ P₁ b = a₀ b₀ + a₁ b₂ + a₂ b₁`).
def p1Mat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0

-- Exact `A₄`-covariant symmetric triplet contraction `Y_S(Y)`.
def yS (Y : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 0 => 2 * Y 0 | 0, 1 => -Y 2    | 0, 2 => -Y 1
    | 1, 0 => -Y 2    | 1, 1 => 2 * Y 1 | 1, 2 => -Y 0
    | 2, 0 => -Y 1    | 2, 1 => -Y 0    | 2, 2 => 2 * Y 2

-- Exact `A₄`-covariant skew-symmetric triplet contraction `Y_A(Y)`.
def yA (Y : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 0 => 0    | 0, 1 => Y 2  | 0, 2 => -Y 1
    | 1, 0 => -Y 2 | 1, 1 => 0    | 1, 2 => Y 0
    | 2, 0 => Y 1  | 2, 1 => -Y 0 | 2, 2 => 0

-- Exact Feruglio `A₄` triplet–singlet matrix `M_{A4}(Y)` for `L ~ 3`, `eᶜ ~ (1, 1'', 1')`.
def mA4 (Y : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 0 => Y 0 | 0, 1 => Y 1 | 0, 2 => Y 2
    | 1, 0 => Y 2 | 1, 1 => Y 0 | 1, 2 => Y 1
    | 2, 0 => Y 1 | 2, 1 => Y 2 | 2, 2 => Y 0

-- Weight-4 `A₄` singlet `Y^(4)_{1'}(Y) = Y₂² + 2 Y₀ Y₁` (0-indexed).
def y4Singlet1p (Y : Fin 3 → ℂ) : ℂ := Y 2 ^ 2 + 2 * Y 0 * Y 1

-- Weight-4 `A₄` triplet `Y^(4)_3(Y) = (Y₀² - Y₁ Y₂, Y₂² - Y₀ Y₁, Y₁² - Y₀ Y₂)` (0-indexed).
def y4Triplet (Y : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![Y 0 ^ 2 - Y 1 * Y 2, Y 2 ^ 2 - Y 0 * Y 1, Y 1 ^ 2 - Y 0 * Y 2]

-- Weight-6 `A₄` triplet `Y^(6)_{3'}(Y) = Y^(4)_{1'}(Y) • (Y₂, Y₀, Y₁)` (0-indexed).
def y6Triplet3p (Y : Fin 3 → ℂ) : Fin 3 → ℂ :=
  y4Singlet1p Y • ![Y 2, Y 0, Y 1]

-- Sign-flipped mutant of `yS` (flips `Y 2` to `-Y 2`) used as a `T`-covariance control.
def ySFlipY2 (Y : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 0 => 2 * Y 0 | 0, 1 => Y 2     | 0, 2 => -Y 1
    | 1, 0 => Y 2     | 1, 1 => 2 * Y 1 | 1, 2 => -Y 0
    | 2, 0 => -Y 1    | 2, 1 => -Y 0    | 2, 2 => -(2 * Y 2)

/--
**Proved:** For every `Y : Fin 3 → ℂ`, `yS Y` is symmetric with `det (yS Y) = -2 * e6OfY Y`,
`yA Y` is skew-symmetric with `det (yA Y) = 0`, and `mA4 Y` has `det (mA4 Y) = e6OfY Y`.

**Intuition:** Establishes the exact symmetry types and Eisenstein-`E₆` determinants of the
three fundamental `A₄` Yukawa structures.
-/
@[unconditional]
theorem ys_ya_ma4_symmetry_and_dets (Y : Fin 3 → ℂ) :
    (yS Y)ᵀ = yS Y ∧
    (yS Y).det = -2 * e6OfY Y ∧
    (yA Y)ᵀ = -yA Y ∧
    (yA Y).det = 0 ∧
    (mA4 Y).det = e6OfY Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [yS]
  · rw [Matrix.det_fin_three]; simp [yS, e6OfY]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [yA]
  · rw [Matrix.det_fin_three]; simp [yA]; ring
  · rw [Matrix.det_fin_three]; simp [mA4, e6OfY]; ring

/--
**Proved:** For every `Y : Fin 3 → ℂ`, both `yS` and `yA` satisfy exact `A₄` `T`- and
`S`-covariance (`rhoTᵀ * M(rhoT *ᵥ Y) * rhoT = M(Y)` and `rhoSᵀ * M(rhoS *ᵥ Y) * rhoS = M(Y)`),
and `mA4` satisfies `rhoTᵀ * mA4(rhoT *ᵥ Y) = mA4(Y) * diag(1, ω, ω²)` and
`rhoSᵀ * mA4(rhoS *ᵥ Y) = mA4(Y)`.

**Intuition:** Certifies that `Y_S`, `Y_A`, and `M_{A4}` transform covariantly under the full
finite modular group `Γ(3) ≅ A₄`.
-/
@[unconditional]
theorem a4_covariance_ys_ya_ma4 (Y : Fin 3 → ℂ) :
    rhoTᵀ * yS (rhoT.mulVec Y) * rhoT = yS Y ∧
    rhoSᵀ * yS (rhoS.mulVec Y) * rhoS = yS Y ∧
    rhoTᵀ * yA (rhoT.mulVec Y) * rhoT = yA Y ∧
    rhoSᵀ * yA (rhoS.mulVec Y) * rhoS = yA Y ∧
    rhoTᵀ * mA4 (rhoT.mulVec Y) = mA4 Y * Matrix.diagonal ![1, omega, omega ^ 2] ∧
    rhoSᵀ * mA4 (rhoS.mulVec Y) = mA4 Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoT, yS, Matrix.mul_apply, Matrix.mulVec, Matrix.diagonal_apply, dotProduct] <;>
      ring_nf <;> simp only [omega_pow_six, omega_cube] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoS, yS, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoT, yA, Matrix.mul_apply, Matrix.mulVec, Matrix.diagonal_apply, dotProduct] <;>
      ring_nf <;>
      (repeat rw [omega_cube]) <;>
      ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoS, yA, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoT, mA4, Matrix.mul_apply, Matrix.mulVec, Matrix.diagonal_apply, dotProduct] <;>
      ring_nf <;>
      (repeat (first | rw [omega_pow_four] | rw [omega_cube])) <;>
      ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoS, mA4, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

-- Single-entry sign-flip mutant of `yS` (negates only `(0, 1)` and `(1, 0)`).
def ySFlip01 (Y : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 0 => 2 * Y 0 | 0, 1 => Y 2     | 0, 2 => -Y 1
    | 1, 0 => Y 2     | 1, 1 => 2 * Y 1 | 1, 2 => -Y 0
    | 2, 0 => -Y 1    | 2, 1 => -Y 0    | 2, 2 => 2 * Y 2

/--
**Proved:** Negative control: `ySFlipY2` fails `T`-covariance relative to `yS` whenever
`Y 2 ≠ 0`, and the single-entry sign flip `ySFlip01` breaks `S`-covariance whenever
`2 * Y 0 + 2 * Y 1 - Y 2 ≠ 0` (in particular at `yOmega y₁` for every `y₁ ≠ 0`).

**Intuition:** Confirms `A₄` covariance is sensitive to sign errors in `Y_S`.
-/
@[unconditional]
theorem ys_sign_flip_controls (Y : Fin 3 → ℂ) :
    (Y 2 ≠ 0 → rhoTᵀ * ySFlipY2 (rhoT.mulVec Y) * rhoT ≠ yS Y) ∧
    (2 * Y 0 + 2 * Y 1 - Y 2 ≠ 0 → rhoSᵀ * ySFlip01 (rhoS.mulVec Y) * rhoS ≠ ySFlip01 Y) := by
  refine ⟨fun hY2 h => ?_, fun hsum h => ?_⟩
  · have h01 := congr_fun (congr_fun h 0) 1
    simp [rhoT, ySFlipY2, yS, Matrix.mul_apply, Matrix.mulVec, Matrix.diagonal_apply,
      dotProduct] at h01
    have h01' : omega ^ 3 * Y 2 = -Y 2 := by linear_combination h01
    rw [omega_cube, one_mul] at h01'
    exact hY2 (by linear_combination h01' / 2)
  · have h22 := congr_fun (congr_fun h 2) 2
    have hdiff : (rhoSᵀ * ySFlip01 (rhoS.mulVec Y) * rhoS) 2 2 - ySFlip01 Y 2 2 =
        (16 / 27 : ℂ) * (2 * Y 0 + 2 * Y 1 - Y 2) := by
      simp [rhoS, ySFlip01, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [h22, sub_self] at hdiff
    exact hsum (by linear_combination -(27 / 16 : ℂ) * hdiff)

/--
**Proved:** At the orbifold point `yOmega y₁ = (y₁, ω y₁, -(1/2) ω² y₁)`:
`y4Singlet1p (yOmega y₁) = (9/4) ω y₁²` (nonzero whenever `y₁ ≠ 0`),
`rhoST *ᵥ y4Triplet (yOmega y₁) = ω • y4Triplet (yOmega y₁)`, and
`rhoST *ᵥ y6Triplet3p (yOmega y₁) = y6Triplet3p (yOmega y₁)`.

**Intuition:** Pins down the distinct `ℤ₃` orbifold stabilizer charges `(ω², ω, 1)` carried by
the weight-2, weight-4, and weight-6 modular triplets at `τ = ω`.
-/
@[unconditional]
theorem weight4_weight6_orbifold_identities (y₁ : ℂ) :
    y4Singlet1p (yOmega y₁) = (9 / 4 : ℂ) * omega * y₁ ^ 2 ∧
    (y₁ ≠ 0 → y4Singlet1p (yOmega y₁) ≠ 0) ∧
    rhoST.mulVec (y4Triplet (yOmega y₁)) = omega • y4Triplet (yOmega y₁) ∧
    rhoST.mulVec (y6Triplet3p (yOmega y₁)) = y6Triplet3p (yOmega y₁) := by
  have hs1p : y4Singlet1p (yOmega y₁) = (9 / 4 : ℂ) * omega * y₁ ^ 2 := by
    simp [y4Singlet1p, yOmega]; ring_nf; simp only [omega_pow_four]; ring
  refine ⟨hs1p, fun hy₁ => by
      rw [hs1p]
      exact mul_ne_zero (mul_ne_zero (by norm_num) omega_ne_zero) (pow_ne_zero 2 hy₁), ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [rhoST, rhoS, rhoT, y4Triplet, yOmega, Matrix.mulVec, Matrix.mul_apply,
        Matrix.diagonal_apply, dotProduct, Fin.sum_univ_three] <;>
      ring_nf <;> simp only [omega_pow_five, omega_pow_four, omega_cube, omega_sq_eq] <;>
      ring
  · ext i; fin_cases i <;>
      simp [rhoST, rhoS, rhoT, y6Triplet3p, y4Singlet1p, yOmega, Matrix.mulVec, Matrix.mul_apply,
        Matrix.diagonal_apply, dotProduct, Fin.sum_univ_three] <;>
      ring_nf <;>
      simp only [omega_pow_seven, omega_pow_six, omega_pow_five, omega_pow_four,
        omega_cube, omega_sq_eq] <;>
      ring

-- Section 2: Exact `yS(ω)` Full-Rank `(3/2, 3/2, 3)` Degeneracy & `mA4(ω)` Orthogonality

/--
**Proved:** At `yOmega y₁`, the Gram matrix `yS (yOmega y₁) * (yS (yOmega y₁))ᴴ` has exact
characteristic polynomial `(X - C ((9/4) |y₁|²))² * (X - C (9 |y₁|²))` and determinant
`-(27/4) y₁³` (full rank `3` whenever `y₁ ≠ 0`), so two singular values are strictly equal to
`(3/2)|y₁|` and the third is `3|y₁|`.

**Intuition:** Proves algebraically that minimal Weinberg `M_ν = Y_S(τ)` is full rank `3` yet
doubly degenerate at `τ = ω`, forcing the solar-to-atmospheric ratio `r_{Δm²}(ω) = 0`.
-/
@[unconditional]
theorem ys_omega_gram_charpoly_and_rank (y₁ : ℂ) :
    let s : ℝ := Complex.normSq y₁
    (yS (yOmega y₁) * (yS (yOmega y₁))ᴴ).charpoly =
      (X - C ((9 / 4 : ℝ) * s : ℂ)) ^ 2 * (X - C (9 * s : ℂ)) ∧
    (yS (yOmega y₁)).det = -(27 / 4 : ℂ) * y₁ ^ 3 ∧
    (y₁ ≠ 0 → (yS (yOmega y₁)).det ≠ 0) := by
  dsimp only
  have hdet : (yS (yOmega y₁)).det = -(27 / 4 : ℂ) * y₁ ^ 3 := by
    rw [(ys_ya_ma4_symmetry_and_dets (yOmega y₁)).2.1,
        (e4_e6_orbifold_identities 0 y₁).2.2.2.2.1]; ring
  set t : ℂ := ((1 / 4 : ℝ) * Complex.normSq y₁ : ℂ)
  have hyS_scale : yS (yOmega y₁) = y₁ • yS (yOmega 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [yS, yOmega] <;> ring
  have hG1 : yS (yOmega 1) * (yS (yOmega 1))ᴴ =
      ((1 / 4 : ℂ) • (Matrix.of fun
          | 0, 0 => (21 : ℂ)
          | 0, 1 => 12 * omega
          | 0, 2 => -6 * omega ^ 2
          | 1, 0 => 12 * omega ^ 2
          | 1, 1 => 21
          | 1, 2 => -6 * omega
          | 2, 0 => -6 * omega
          | 2, 1 => -6 * omega ^ 2
          | 2, 2 => 12 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [yS, yOmega, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        conj_omega, conj_omega_sq, map_ofNat] <;>
      ring_nf <;>
      (repeat (first | rw [omega_pow_four] | rw [omega_cube])) <;>
      ring
  have hG : yS (yOmega y₁) * (yS (yOmega y₁))ᴴ =
      t • (Matrix.of fun
          | 0, 0 => (21 : ℂ)
          | 0, 1 => 12 * omega
          | 0, 2 => -6 * omega ^ 2
          | 1, 0 => 12 * omega ^ 2
          | 1, 1 => 21
          | 1, 2 => -6 * omega
          | 2, 0 => -6 * omega
          | 2, 1 => -6 * omega ^ 2
          | 2, 2 => 12 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [hyS_scale, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG1,
        smul_smul, Complex.star_def, Complex.mul_conj]
    congr 1; simp [t]; ring
  refine ⟨?_, hdet, fun hy₁ => by rw [hdet]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hy₁)⟩
  have hr9 : ((9 / 4 : ℝ) * Complex.normSq y₁ : ℂ) = 9 * t := by
    simp [t]; ring
  have hr36 : (9 * Complex.normSq y₁ : ℂ) = 36 * t := by
    simp [t]; ring
  have hw_poly : C omega ^ 3 = (1 : Polynomial ℂ) := by rw [← map_pow, omega_cube, map_one]
  have hw6_poly : C omega ^ 6 = (1 : Polynomial ℂ) := by rw [← map_pow, omega_pow_six, map_one]
  rw [hG, hr9, hr36, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, map_mul, map_neg, map_ofNat, map_pow]
  ring_nf
  simp only [hw6_poly, hw_poly]
  ring

/--
**Proved:** At `yOmega y₁`, `mA4 (yOmega y₁)` has mutually orthogonal columns of equal squared
norm `(9/4) |y₁|²` (`mA4ᴴ * mA4 = (9/4)|y₁|² • 1`) and determinant `(27/8) y₁³` (nonzero
whenever `y₁ ≠ 0`).

**Intuition:** Shows `M_{A4}(ω)` is a scaled unitary matrix, so all charged-lepton/quark mass
hierarchies in the triplet–singlet texture come solely from the three singlet Yukawa couplings
`(α, β, γ)`.
-/
@[unconditional]
theorem ma4_omega_orthogonal_and_det (y₁ : ℂ) :
    (mA4 (yOmega y₁))ᴴ * mA4 (yOmega y₁) =
      (((9 / 4 : ℝ) * Complex.normSq y₁ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
    (mA4 (yOmega y₁)).det = (27 / 8 : ℂ) * y₁ ^ 3 ∧
    (y₁ ≠ 0 → (mA4 (yOmega y₁)).det ≠ 0) := by
  have hdet : (mA4 (yOmega y₁)).det = (27 / 8 : ℂ) * y₁ ^ 3 := by
    rw [(ys_ya_ma4_symmetry_and_dets (yOmega y₁)).2.2.2.2,
        (e4_e6_orbifold_identities 0 y₁).2.2.2.2.1]
  refine ⟨?_, hdet, fun hy₁ => by rw [hdet]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hy₁)⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mA4, yOmega, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      conj_omega, conj_omega_sq, map_ofNat] <;>
    ring_nf <;>
    simp only [omega_pow_four, omega_cube] <;>
    ring_nf <;>
    rw [conj_mul_self]

-- Section 3: `A₄`-Invariant Seesaw `g P₁` vs. `T`-Breaking `g I₃`

/--
**Proved:** The singlet pairing `p1Mat` is strictly `A₄`-invariant under both `T` and `S`
(`rhoTᵀ * p1Mat * rhoT = p1Mat` and `rhoSᵀ * p1Mat * rhoS = p1Mat`), whereas the identity
matrix `1` breaks `T`-covariance (`rhoTᵀ * 1 * rhoT ≠ 1`), so `yS + g • 1` breaks `T`-covariance
for every `g ≠ 0`.

**Intuition:** Separates the valid `A₄`-invariant Majorana mass `g P₁` from the `T`-breaking
`g I₃` ansatz.
-/
@[unconditional]
theorem p1_invariant_vs_id_breaks_T (Y : Fin 3 → ℂ) (g : ℂ) (hg : g ≠ 0) :
    rhoTᵀ * p1Mat * rhoT = p1Mat ∧
    rhoSᵀ * p1Mat * rhoS = p1Mat ∧
    rhoTᵀ * (1 : Matrix (Fin 3) (Fin 3) ℂ) * rhoT ≠ 1 ∧
    rhoTᵀ * (yS (rhoT.mulVec Y) + g • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * rhoT ≠
      yS Y + g • 1 := by
  have hT_p1 : rhoTᵀ * p1Mat * rhoT = p1Mat := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoT, p1Mat, Matrix.mul_apply, Matrix.diagonal_apply] <;>
      ring_nf <;> simp only [omega_cube]
  have hS_p1 : rhoSᵀ * p1Mat * rhoS = p1Mat := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoS, p1Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hT_id : rhoTᵀ * (1 : Matrix (Fin 3) (Fin 3) ℂ) * rhoT ≠ 1 := by
    intro h
    have h11 := congr_fun (congr_fun h 1) 1
    simp [rhoT, Matrix.mul_apply, Matrix.diagonal_apply] at h11
    have hdiff : omega ^ 2 - 1 = 0 := by linear_combination h11
    rw [omega_sq_eq] at hdiff
    have hre := congr_arg Complex.re hdiff
    simp [omega] at hre; norm_num at hre
  have hT_ys_g : rhoTᵀ * (yS (rhoT.mulVec Y) + g • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * rhoT ≠
      yS Y + g • 1 := by
    intro h
    rw [Matrix.mul_add, Matrix.add_mul, (a4_covariance_ys_ya_ma4 Y).1] at h
    have h11 := congr_fun (congr_fun h 1) 1
    simp [rhoT] at h11
    have h0 : g * (omega ^ 2 - 1) = 0 := by linear_combination h11
    rcases mul_eq_zero.mp h0 with hgf | hwf
    · exact hg hgf
    · rw [omega_sq_eq] at hwf
      have hre := congr_arg Complex.re hwf
      simp [omega] at hre; norm_num at hre
  exact ⟨hT_p1, hS_p1, hT_id, hT_ys_g⟩

/--
**Proved:** At `yOmega y₁`:
- `(p1Mat * yS (yOmega y₁)).charpoly = X³ - C ((27/4) y₁³)`;
- `(yS (yOmega y₁) + g • p1Mat).det = -(g³ + (27/4) y₁³)` (vanishing iff `g³ = -(27/4) y₁³`);
- `(yS (yOmega y₁)).charpoly = X³ + 3 ω² y₁ X² + (27/4) ω y₁² X + (27/4) y₁³`;
- `det (yS (yOmega y₁) + g • 1) = 0` at the three exact roots `g = (3/2) ω² y₁` and
  `g = (3/4)(1 ± i√7) ω² y₁`.

**Intuition:** Gives the exact closed-form Type-I seesaw pole loci in the coupling `g` at
`τ = ω` for both `g P₁` and `g I₃`.
-/
@[unconditional]
theorem seesaw_poles_at_omega (y₁ g : ℂ) :
    (p1Mat * yS (yOmega y₁)).charpoly = X ^ 3 - C ((27 / 4 : ℂ) * y₁ ^ 3) ∧
    (yS (yOmega y₁) + g • p1Mat).det = -(g ^ 3 + (27 / 4 : ℂ) * y₁ ^ 3) ∧
    (yS (yOmega y₁)).charpoly =
      X ^ 3 + C (3 * omega ^ 2 * y₁) * X ^ 2 +
        C ((27 / 4 : ℂ) * omega * y₁ ^ 2) * X + C ((27 / 4 : ℂ) * y₁ ^ 3) ∧
    (let s7 : ℂ := (Real.sqrt 7 : ℂ) * Complex.I
     (yS (yOmega y₁) + ((3 / 2 : ℂ) * omega ^ 2 * y₁) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 ∧
     (yS (yOmega y₁) + ((3 / 4 : ℂ) * (1 + s7) * omega ^ 2 * y₁) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 ∧
     (yS (yOmega y₁) + ((3 / 4 : ℂ) * (1 - s7) * omega ^ 2 * y₁) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0) := by
  have hw_poly : C omega ^ 3 = (1 : Polynomial ℂ) := by rw [← map_pow, omega_cube, map_one]
  have hw4_poly : C omega ^ 4 = C omega := by rw [← map_pow, omega_pow_four]
  have hw6_poly : C omega ^ 6 = (1 : Polynomial ℂ) := by rw [← map_pow, omega_pow_six, map_one]
  have hw2_poly : C omega ^ 2 = -1 - C omega := by
    rw [← map_pow, omega_sq_eq]; simp [map_sub, map_neg]
  have hne8 : (8 : Polynomial ℂ) ≠ 0 := by
    rw [show (8 : Polynomial ℂ) = C 8 from (map_ofNat C 8).symm]
    exact C_ne_zero.mpr (by norm_num)
  have h8_half : (8 : Polynomial ℂ) * C (1 / 2 : ℂ) = 4 := by
    rw [show (8 : Polynomial ℂ) = C 8 from (map_ofNat C 8).symm, ← map_mul]
    norm_num; exact map_ofNat C 4
  have h8_qtr : (8 : Polynomial ℂ) * C (1 / 2 : ℂ) ^ 2 = 2 := by
    rw [show (8 : Polynomial ℂ) = C 8 from (map_ofNat C 8).symm, ← map_pow, ← map_mul]
    norm_num; exact map_ofNat C 2
  have h8_eig : (8 : Polynomial ℂ) * C (1 / 2 : ℂ) ^ 3 = 1 := by
    rw [show (8 : Polynomial ℂ) = C 8 from (map_ofNat C 8).symm, ← map_pow, ← map_mul]
    norm_num
  have h8_274 : (8 : Polynomial ℂ) * C (27 / 4 : ℂ) = 54 := by
    rw [show (8 : Polynomial ℂ) = C 8 from (map_ofNat C 8).symm, ← map_mul]
    norm_num; exact map_ofNat C 54
  have hcp_p1 : (p1Mat * yS (yOmega y₁)).charpoly = X ^ 3 - C ((27 / 4 : ℂ) * y₁ ^ 3) := by
    have hdet : (p1Mat * yS (yOmega y₁)).charpoly =
        X ^ 3 + X * C y₁ ^ 2 * (6 * C (1 / 2 : ℂ) - 3) +
          C y₁ ^ 3 * (2 * C (1 / 2 : ℂ) ^ 3 - 6 * C (1 / 2 : ℂ) - 4) := by
      rw [Matrix.charpoly, Matrix.det_fin_three]
      simp [p1Mat, yS, yOmega, Matrix.charmatrix, Matrix.mul_apply,
        Fin.sum_univ_three, Fin.isValue, map_mul, map_neg, map_pow, map_ofNat]
      ring_nf; simp only [hw6_poly, hw_poly]; ring
    rw [hdet, map_mul, map_pow]
    apply mul_left_cancel₀ hne8
    linear_combination
      (6 * X * C y₁ ^ 2 - 6 * C y₁ ^ 3) * h8_half +
      2 * C y₁ ^ 3 * h8_eig +
      C y₁ ^ 3 * h8_274
  have hdet_p1 : (yS (yOmega y₁) + g • p1Mat).det = -(g ^ 3 + (27 / 4 : ℂ) * y₁ ^ 3) := by
    rw [Matrix.det_fin_three]
    simp [p1Mat, yS, yOmega, Fin.isValue]
    ring_nf; simp only [omega_pow_six, omega_cube]
    ring
  have hcp_ys : (yS (yOmega y₁)).charpoly =
      X ^ 3 + C (3 * omega ^ 2 * y₁) * X ^ 2 +
        C ((27 / 4 : ℂ) * omega * y₁ ^ 2) * X + C ((27 / 4 : ℂ) * y₁ ^ 3) := by
    have hdet : (yS (yOmega y₁)).charpoly =
        X ^ 3 - X ^ 2 * C y₁ * (2 + 2 * C omega + 2 * C omega * C (1 / 2 : ℂ) + 2 * C (1 / 2 : ℂ)) +
          X * C y₁ ^ 2 * C omega * (5 + 4 * C (1 / 2 : ℂ) - C (1 / 2 : ℂ) ^ 2) +
          C y₁ ^ 3 * (4 + 6 * C (1 / 2 : ℂ) - 2 * C (1 / 2 : ℂ) ^ 3) := by
      rw [Matrix.charpoly, Matrix.det_fin_three]
      simp [yS, yOmega, Matrix.charmatrix, Fin.isValue,
        map_mul, map_neg, map_pow, map_ofNat]
      ring_nf; simp only [hw6_poly, hw4_poly, hw_poly, hw2_poly]; ring
    rw [hdet]
    simp only [map_mul, map_pow, map_ofNat, hw2_poly]
    apply mul_left_cancel₀ hne8
    linear_combination
      (4 * X * C y₁ ^ 2 * C omega - 2 * X ^ 2 * C y₁ * (C omega + 1) + 6 * C y₁ ^ 3) * h8_half -
      X * C y₁ ^ 2 * C omega * h8_qtr -
      2 * C y₁ ^ 3 * h8_eig -
      (X * C y₁ ^ 2 * C omega + C y₁ ^ 3) * h8_274
  have hdet_id (t : ℂ) : (yS (yOmega y₁) + t • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det =
      t ^ 3 - 3 * omega ^ 2 * y₁ * t ^ 2 + (27 / 4 : ℂ) * omega * y₁ ^ 2 * t -
        (27 / 4 : ℂ) * y₁ ^ 3 := by
    rw [Matrix.det_fin_three]
    simp [yS, yOmega, Fin.isValue]
    ring_nf; simp only [omega_pow_six, omega_pow_four, omega_cube, omega_sq_eq]
    ring
  have hsq7 : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]; norm_num
  have hsq7_3 : (Real.sqrt 7 : ℂ) ^ 3 = 7 * Real.sqrt 7 := by
    rw [pow_succ, hsq7]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  refine ⟨hcp_p1, hdet_p1, hcp_ys, ?_, ?_, ?_⟩
  · rw [hdet_id]; ring_nf; simp only [omega_pow_six, omega_cube]; ring
  · rw [hdet_id]; ring_nf
    simp only [hsq7_3, hsq7, Complex.I_sq, hI3, omega_pow_six, omega_cube]; ring
  · rw [hdet_id]; ring_nf
    simp only [hsq7_3, hsq7, Complex.I_sq, hI3, omega_pow_six, omega_cube]; ring

-- Section 4: Exact Jarlskog Identity Sign `+2`, Common-Phase No-Go, & CP Line

-- Exact unitary conjugation invariance of `det (A * B - B * A)`.
private lemma det_comm_conj_unitary (U A B : Matrix (Fin 3) (Fin 3) ℂ)
    (h1 : Uᴴ * U = 1) :
    ((U * A * Uᴴ) * (U * B * Uᴴ) - (U * B * Uᴴ) * (U * A * Uᴴ)).det = (A * B - B * A).det := by
  have ht (X Y : Matrix (Fin 3) (Fin 3) ℂ) :
      (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
    have : (U * X * Uᴴ) * (U * Y * Uᴴ) = U * X * (Uᴴ * U) * Y * Uᴴ := by
      simp only [Matrix.mul_assoc]
    rw [this, h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [ht A B, ht B A, ← Matrix.sub_mul, ← Matrix.mul_sub,
      Matrix.det_mul, Matrix.det_mul,
      mul_comm (U.det * (A * B - B * A).det) Uᴴ.det,
      ← mul_assoc Uᴴ.det U.det, ← Matrix.det_mul, h1, Matrix.det_one, one_mul]

/--
**Proved:** For ANY `3 × 3` unitary matrices `Uu, Ud` and ANY real diagonal entries
`du, dd : Fin 3 → ℝ`, setting `Hu := Uu * diag(du) * Uuᴴ`, `Hd := Ud * diag(dd) * Udᴴ`,
`V := Uuᴴ * Ud`, `Δu := (du 1 - du 0) * (du 2 - du 0) * (du 2 - du 1)`, and
`Δd := (dd 1 - dd 0) * (dd 2 - dd 0) * (dd 2 - dd 1)`, the exact Jarlskog identity holds with
sign **`+2`**:
`jarlskogInv Hu Hd = 2 * Δu * Δd * (V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)).im`.

**Intuition:** Pins down the exact sign `+2` (not `-2` or `+1`) linking the basis-independent
commutator determinant `Im det [H_u, H_d]` to the rephasing invariant `J_CP`.
-/
@[unconditional]
theorem jarlskog_exact_identity_plus_two
    (Uu Ud : Matrix (Fin 3) (Fin 3) ℂ) (du dd : Fin 3 → ℝ)
    (hu1 : Uuᴴ * Uu = 1) (hu2 : Uu * Uuᴴ = 1)
    (hd1 : Udᴴ * Ud = 1) (hd2 : Ud * Udᴴ = 1) :
    let Du := Matrix.diagonal (fun i => (du i : ℂ))
    let Dd := Matrix.diagonal (fun i => (dd i : ℂ))
    let Hu := Uu * Du * Uuᴴ
    let Hd := Ud * Dd * Udᴴ
    let V := Uuᴴ * Ud
    let Δu := (du 1 - du 0) * (du 2 - du 0) * (du 2 - du 1)
    let Δd := (dd 1 - dd 0) * (dd 2 - dd 0) * (dd 2 - dd 1)
    jarlskogInv Hu Hd = 2 * Δu * Δd * (V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)).im := by
  dsimp only
  set Du : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i => (du i : ℂ))
  set Dd : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i => (dd i : ℂ))
  set V : Matrix (Fin 3) (Fin 3) ℂ := Uuᴴ * Ud
  set A : Matrix (Fin 3) (Fin 3) ℂ := V * Dd * Vᴴ
  have hHd_eq : Ud * Dd * Udᴴ = Uu * A * Uuᴴ := by
    have hV_conj : Vᴴ = Udᴴ * Uu := by
      simp [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Ud * Dd * Udᴴ
        = (Uu * Uuᴴ) * Ud * Dd * (Udᴴ * (Uu * Uuᴴ)) := by
            rw [hu2, Matrix.one_mul, Matrix.mul_one]
      _ = Uu * ((Uuᴴ * Ud) * Dd * (Udᴴ * Uu)) * Uuᴴ := by simp only [Matrix.mul_assoc]
      _ = Uu * A * Uuᴴ := by rw [← hV_conj]
  have hdet_eq : ((Uu * Du * Uuᴴ) * (Ud * Dd * Udᴴ) - (Ud * Dd * Udᴴ) * (Uu * Du * Uuᴴ)).det =
      (Du * A - A * Du).det := by
    rw [hHd_eq, det_comm_conj_unitary Uu Du A hu1]
  have hA_herm : Aᴴ = A := by
    have hDd_h : Ddᴴ = Dd := by
      ext i j; by_cases hij : i = j <;> simp [Dd, Matrix.conjTranspose_apply, hij, eq_comm]
    simp [A, Matrix.conjTranspose_mul, hDd_h, Matrix.mul_assoc]
  have hdet_K : (Du * A - A * Du).det =
      (((du 1 - du 0) * (du 2 - du 0) * (du 2 - du 1) : ℝ) : ℂ) *
        (A 0 1 * A 1 2 * A 2 0 - star (A 0 1 * A 1 2 * A 2 0)) := by
    have hA_ent (i j : Fin 3) : A j i = star (A i j) := by
      have h := congr_fun (congr_fun hA_herm j) i
      rw [Matrix.conjTranspose_apply] at h
      exact h.symm
    have hA10 : A 1 0 = star (A 0 1) := hA_ent 0 1
    have hA21 : A 2 1 = star (A 1 2) := hA_ent 1 2
    have hA02 : A 0 2 = star (A 2 0) := hA_ent 2 0
    rw [Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Du, Matrix.diagonal_apply, Fin.sum_univ_three,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      hA10, hA21, hA02, star_mul, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have hV1 : Vᴴ * V = 1 := by
    have hV_conj : Vᴴ = Udᴴ * Uu := by
      simp [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hV_conj]
    calc (Udᴴ * Uu) * (Uuᴴ * Ud) = Udᴴ * (Uu * Uuᴴ) * Ud := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hu2, Matrix.mul_one, hd1]
  have hV2 : V * Vᴴ = 1 := by
    have hV_conj : Vᴴ = Udᴴ * Uu := by
      simp [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hV_conj]
    calc (Uuᴴ * Ud) * (Udᴴ * Uu) = Uuᴴ * (Ud * Udᴴ) * Uu := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hd2, Matrix.mul_one, hu1]
  -- Eliminate dd 0 from off-diagonal entries of A using V * Vᴴ = 1
  let x : ℂ := ((dd 1 - dd 0 : ℝ) : ℂ)
  let y : ℂ := ((dd 2 - dd 0 : ℝ) : ℂ)
  have hA_off (i j : Fin 3) (hij : i ≠ j) :
      A i j = x * (V i 1 * star (V j 1)) + y * (V i 2 * star (V j 2)) := by
    have hrow : V i 0 * star (V j 0) + V i 1 * star (V j 1) + V i 2 * star (V j 2) = 0 := by
      have h := congr_fun (congr_fun hV2 i) j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Matrix.one_apply_ne hij] using h
    have hAij : A i j = (dd 0 : ℂ) * (V i 0 * star (V j 0)) +
        (dd 1 : ℂ) * (V i 1 * star (V j 1)) + (dd 2 : ℂ) * (V i 2 * star (V j 2)) := by
      simp [A, Dd, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_three]; ring
    rw [hAij]; simp only [x, y, Complex.ofReal_sub]
    linear_combination (dd 0 : ℂ) * hrow
  -- Column unitarity relations for columns 1 and 2 of V
  have hcol1 : star (V 0 1) * V 0 1 + star (V 1 1) * V 1 1 + star (V 2 1) * V 2 1 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] using
      congr_fun (congr_fun hV1 1) 1
  have hcol2 : star (V 0 2) * V 0 2 + star (V 1 2) * V 1 2 + star (V 2 2) * V 2 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] using
      congr_fun (congr_fun hV1 2) 2
  have horth : V 0 1 * star (V 0 2) + V 1 1 * star (V 1 2) + V 2 1 * star (V 2 2) = 0 := by
    have h := congr_fun (congr_fun hV1 2) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, mul_comm] using h
  -- Rewrite A 0 1 * A 1 2 * A 2 0 in terms of p_i = |V i 1|², r_i = |V i 2|², q_i = V i 1 * star (V i 2)
  set q0 : ℂ := V 0 1 * star (V 0 2)
  set q1 : ℂ := V 1 1 * star (V 1 2)
  set q2 : ℂ := V 2 1 * star (V 2 2)
  set p0 : ℂ := star (V 0 1) * V 0 1
  set p1 : ℂ := star (V 1 1) * V 1 1
  set p2 : ℂ := star (V 2 1) * V 2 1
  set r0 : ℂ := star (V 0 2) * V 0 2
  set r1 : ℂ := star (V 1 2) * V 1 2
  set r2 : ℂ := star (V 2 2) * V 2 2
  have hprod : A 0 1 * A 1 2 * A 2 0 =
      x ^ 3 * (p0 * p1 * p2) + y ^ 3 * (r0 * r1 * r2) +
      x ^ 2 * y * (p1 * (q0 * star q2) + p0 * (q2 * star q1) + p2 * (q1 * star q0)) +
      x * y ^ 2 * (r1 * (q2 * star q0) + r0 * (q1 * star q2) + r2 * (q0 * star q1)) := by
    rw [hA_off 0 1 (by decide), hA_off 1 2 (by decide), hA_off 2 0 (by decide)]
    simp only [q0, q1, q2, p0, p1, p2, r0, r1, r2, star_mul, star_star]
    ring
  have hp_re (z : ℂ) : (star z * z).im = 0 := by rw [normSq_eq_star_mul]; simp
  have hq2_eq : q2 = -q0 - q1 := by linear_combination horth
  have h1_im : (q0 * star q2).im = (q1 * star q0).im := by
    rw [hq2_eq, star_sub, star_neg]; simp only [mul_sub, mul_neg, Complex.sub_im, Complex.neg_im]
    have hself : (q0 * star q0).im = 0 := by rw [mul_comm, hp_re]
    have hneg : (q0 * star q1).im = -(q1 * star q0).im := by
      have h : q0 * star q1 = star (q1 * star q0) := by simp [star_mul]
      rw [h]; simp; ring
    linarith
  have h2_im : (q2 * star q1).im = (q1 * star q0).im := by
    rw [hq2_eq]; simp only [sub_mul, neg_mul, Complex.sub_im, Complex.neg_im]
    have hself : (q1 * star q1).im = 0 := by rw [mul_comm, hp_re]
    have hneg : (q0 * star q1).im = -(q1 * star q0).im := by
      have h : q0 * star q1 = star (q1 * star q0) := by simp [star_mul]
      rw [h]; simp; ring
    linarith
  have hq_neg (u v : ℂ) : (u * star v).im = -(v * star u).im := by
    have h : u * star v = star (v * star u) := by simp [star_mul]
    rw [h]; simp; ring
  have him_x2y : (p1 * (q0 * star q2) + p0 * (q2 * star q1) + p2 * (q1 * star q0)).im =
      (q1 * star q0).im := by
    have hpr (z : ℂ) (w : ℂ) : ((star z * z) * w).im = (Complex.normSq z) * w.im := by
      rw [normSq_eq_star_mul]; simp
    have hpsum : Complex.normSq (V 0 1) + Complex.normSq (V 1 1) + Complex.normSq (V 2 1) = 1 := by
      have hre := congr_arg Complex.re hcol1
      simp only [p0, p1, p2, normSq_eq_star_mul, Complex.add_re, Complex.ofReal_re,
        Complex.one_re] at hre ⊢
      exact hre
    simp only [p0, p1, p2, Complex.add_im, hpr, h1_im, h2_im]
    linear_combination (q1 * star q0).im * hpsum
  have him_xy2 : (r1 * (q2 * star q0) + r0 * (q1 * star q2) + r2 * (q0 * star q1)).im =
      -(q1 * star q0).im := by
    have hpr (z : ℂ) (w : ℂ) : ((star z * z) * w).im = (Complex.normSq z) * w.im := by
      rw [normSq_eq_star_mul]; simp
    have hrsum : Complex.normSq (V 0 2) + Complex.normSq (V 1 2) + Complex.normSq (V 2 2) = 1 := by
      have hre := congr_arg Complex.re hcol2
      simp only [r0, r1, r2, normSq_eq_star_mul, Complex.add_re, Complex.ofReal_re,
        Complex.one_re] at hre ⊢
      exact hre
    simp only [r0, r1, r2, Complex.add_im, hpr, hq_neg q2 q0, h1_im, hq_neg q1 q2, h2_im, hq_neg q0 q1]
    linear_combination -(q1 * star q0).im * hrsum
  have hprod_im : (A 0 1 * A 1 2 * A 2 0).im =
      (dd 1 - dd 0) * (dd 2 - dd 0) * (dd 2 - dd 1) *
        (V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)).im := by
    rw [hprod]
    have hJ : (q1 * star q0).im = -(V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)).im := by
      have h : q1 * star q0 = star (V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)) := by
        simp only [q0, q1, star_mul, star_star]; ring
      rw [h]; simp; ring
    have hcast_prod :
        (x ^ 3 * (p0 * p1 * p2) + y ^ 3 * (r0 * r1 * r2) +
          x ^ 2 * y * (p1 * (q0 * star q2) + p0 * (q2 * star q1) + p2 * (q1 * star q0)) +
          x * y ^ 2 * (r1 * (q2 * star q0) + r0 * (q1 * star q2) + r2 * (q0 * star q1))).im =
        (dd 1 - dd 0) ^ 2 * (dd 2 - dd 0) *
          (p1 * (q0 * star q2) + p0 * (q2 * star q1) + p2 * (q1 * star q0)).im +
        (dd 1 - dd 0) * (dd 2 - dd 0) ^ 2 *
          (r1 * (q2 * star q0) + r0 * (q1 * star q2) + r2 * (q0 * star q1)).im := by
      simp only [x, y, p0, p1, p2, r0, r1, r2, normSq_eq_star_mul, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im]
      ring
    rw [hcast_prod, him_x2y, him_xy2, hJ]; ring
  rw [jarlskogInv, hdet_eq, hdet_K]
  simp only [Complex.im_ofReal_mul, Complex.sub_im, Complex.star_def, Complex.conj_im]
  rw [show (V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)).im =
        (V 0 1 * V 1 2 * starRingEnd ℂ (V 0 2) * starRingEnd ℂ (V 1 1)).im from rfl] at hprod_im
  rw [hprod_im]; ring

-- Unitary conjugation invariance of `jarlskogInv`.
private lemma jarlskog_conj_unitary (P A B : Matrix (Fin 3) (Fin 3) ℂ)
    (h1 : Pᴴ * P = 1) :
    jarlskogInv (P * A * Pᴴ) (P * B * Pᴴ) = jarlskogInv A B := by
  simp only [jarlskogInv, det_comm_conj_unitary P A B h1]

/--
**Proved:** Common-phase CP no-go for both right-acting (`M_q = C_q D`) and left-acting
(`M_q = D C_q`, including `D = diag(ε², ε, 1)`) shared spurions: for ALL real `Cu, Cd` and
ALL complex diagonal entries `d : Fin 3 → ℂ`, `jarlskogInv` vanishes identically under both
`M_q * M_qᴴ` and `M_qᴴ * M_q`.

**Intuition:** Neither a right-acting nor a left-acting common diagonal modular spurion can
generate CKM CP violation from real `O(1)` coupling matrices, even for complex `τ = ω + δ`.
-/
@[unconditional]
theorem common_spurion_jarlskog_zero (Cu Cd : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℂ) :
    let D := Matrix.diagonal d
    let MuR := Cu.map Complex.ofReal * D
    let MdR := Cd.map Complex.ofReal * D
    let MuL := D * Cu.map Complex.ofReal
    let MdL := D * Cd.map Complex.ofReal
    jarlskogInv (MuR * MuRᴴ) (MdR * MdRᴴ) = 0 ∧
    jarlskogInv (MuRᴴ * MuR) (MdRᴴ * MdR) = 0 ∧
    jarlskogInv (MuL * MuLᴴ) (MdL * MdLᴴ) = 0 ∧
    jarlskogInv (MuLᴴ * MuL) (MdLᴴ * MdL) = 0 := by
  dsimp only
  have hRight := shared_spurion_jarlskog_zero Cu Cd d
  set D := Matrix.diagonal d
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i => ‖d i‖
  let p : Fin 3 → ℂ := fun i => if d i = 0 then 1 else d i / (‖d i‖ : ℂ)
  let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal p
  have hP_unit (i : Fin 3) : star (p i) * p i = 1 := by
    by_cases hi : d i = 0
    · simp [p, hi]
    · have hrc : (‖d i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi)
      simp only [p, hi, ↓reduceIte]
      have hns : star (d i) * d i = (‖d i‖ : ℂ) ^ 2 := by
        rw [normSq_eq_star_mul, Complex.normSq_eq_norm_sq]; push_cast; rfl
      calc star (d i / (‖d i‖ : ℂ)) * (d i / (‖d i‖ : ℂ))
          = (star (d i) * d i) / ((‖d i‖ : ℂ) ^ 2) := by
              rw [star_div₀, div_mul_div_comm]
              simp only [Complex.star_def, Complex.conj_ofReal, sq]
        _ = 1 := by rw [hns, div_self (pow_ne_zero 2 hrc)]
  have hP1 : Pᴴ * P = 1 := by
    rw [show Pᴴ = Matrix.diagonal (fun i => star (p i)) by
          ext i j; by_cases hij : i = j <;> simp [P, Matrix.conjTranspose_apply, hij, eq_comm],
        Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact hP_unit i
    · simp [Matrix.one_apply_ne hij, hij]
  have hP2 : P * Pᴴ = 1 := by
    rw [show Pᴴ = Matrix.diagonal (fun i => star (p i)) by
          ext i j; by_cases hij : i = j <;> simp [P, Matrix.conjTranspose_apply, hij, eq_comm],
        Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [mul_comm]; exact hP_unit i
    · simp [Matrix.one_apply_ne hij, hij]
  have hRmap : R.map Complex.ofReal = Matrix.diagonal (fun i => (‖d i‖ : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [R, hij]
  have hDP : D = P * R.map Complex.ofReal := by
    rw [hRmap, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [D, Matrix.diagonal_apply_eq]
      by_cases hi : d i = 0
      · simp [p, hi]
      · simp [p, hi, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi))]
    · simp [D, Matrix.diagonal_apply_ne _ hij]
  have hRt : (R.map Complex.ofReal)ᴴ = R.map Complex.ofReal := by
    rw [hRmap]; ext i j; by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]
  have hLeft_MMH : jarlskogInv ((D * Cu.map Complex.ofReal) * (D * Cu.map Complex.ofReal)ᴴ)
      ((D * Cd.map Complex.ofReal) * (D * Cd.map Complex.ofReal)ᴴ) = 0 := by
    have hcast (C : Matrix (Fin 3) (Fin 3) ℝ) :
        (D * C.map Complex.ofReal) * (D * C.map Complex.ofReal)ᴴ =
          P * (R * (C * Cᵀ) * R).map Complex.ofReal * Pᴴ := by
      have hCt : (C.map Complex.ofReal)ᴴ = Cᵀ.map Complex.ofReal := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [hDP, Matrix.conjTranspose_mul, hCt, Matrix.conjTranspose_mul, hRt]
      have hmid :
          R.map Complex.ofReal * C.map Complex.ofReal * Cᵀ.map Complex.ofReal *
            R.map Complex.ofReal = (R * (C * Cᵀ) * R).map Complex.ofReal := by
        rw [matrix_ofReal_mul, matrix_ofReal_mul, matrix_ofReal_mul]
        congr 1; rw [Matrix.mul_assoc R C Cᵀ]
      calc (P * R.map Complex.ofReal * C.map Complex.ofReal) *
              (Cᵀ.map Complex.ofReal * (R.map Complex.ofReal * Pᴴ))
          = P * (R.map Complex.ofReal * C.map Complex.ofReal * Cᵀ.map Complex.ofReal *
              R.map Complex.ofReal) * Pᴴ := by simp only [Matrix.mul_assoc]
        _ = P * (R * (C * Cᵀ) * R).map Complex.ofReal * Pᴴ := by rw [hmid]
    rw [hcast Cu, hcast Cd, jarlskog_conj_unitary P _ _ hP1]
    exact real_symm_jarlskog_zero _ _
      (by simp [R, Matrix.transpose_mul, Matrix.mul_assoc])
      (by simp [R, Matrix.transpose_mul, Matrix.mul_assoc])
  have hLeft_MHM : jarlskogInv ((D * Cu.map Complex.ofReal)ᴴ * (D * Cu.map Complex.ofReal))
      ((D * Cd.map Complex.ofReal)ᴴ * (D * Cd.map Complex.ofReal)) = 0 := by
    let Dr : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i => Complex.normSq (d i)
    have hDD : Dᴴ * D = Dr.map Complex.ofReal := by
      rw [show Dᴴ = Matrix.diagonal (fun i => star (d i)) by
            ext i j; by_cases hij : i = j <;> simp [D, Matrix.conjTranspose_apply, hij, eq_comm],
          Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.map_apply, Dr]
        exact normSq_eq_star_mul (d i)
      · simp [Dr, hij]
    have hcast (C : Matrix (Fin 3) (Fin 3) ℝ) :
        (D * C.map Complex.ofReal)ᴴ * (D * C.map Complex.ofReal) =
          (Cᵀ * Dr * C).map Complex.ofReal := by
      have hCt : (C.map Complex.ofReal)ᴴ = Cᵀ.map Complex.ofReal := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [Matrix.conjTranspose_mul, hCt, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ D, hDD,
          ← Matrix.mul_assoc, matrix_ofReal_mul, matrix_ofReal_mul]
    rw [hcast Cu, hcast Cd]
    exact real_symm_jarlskog_zero _ _
      (by simp [Dr, Matrix.transpose_mul, Matrix.mul_assoc])
      (by simp [Dr, Matrix.transpose_mul, Matrix.mul_assoc])
  exact ⟨hRight.1, hRight.2, hLeft_MMH, hLeft_MHM⟩

-- Exact `3 × 3` unitary DFT matrix `F₃ = (1/√3) (ω^{ij})`.
noncomputable def dft3 : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt 3 : ℂ)⁻¹) • (Matrix.of fun
    | 0, 0 => 1 | 0, 1 => 1         | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => omega     | 1, 2 => omega ^ 2
    | 2, 0 => 1 | 2, 1 => omega ^ 2 | 2, 2 => omega : Matrix (Fin 3) (Fin 3) ℂ)

/--
**Proved:** Negative control: `Uu = 1`, `Ud = dft3`, `du = (0, 1, 2)`, `dd = (0, 1, 3)` is a
unitary pair with `J_CP = √3 / 18 ≠ 0` and
`jarlskogInv Hu Hd = 4 √3 / 3 = 2 * Δu * Δd * J_CP ≠ 0`.

**Intuition:** Confirms the exact `+2` Jarlskog identity and shows genuine distinct-phase
unitaries yield nonzero CP violation, contrasting with the common-phase no-go.
-/
@[unconditional]
theorem jarlskog_dft3_control :
    let Hu := Matrix.diagonal ![(0 : ℂ), 1, 2]
    let Hd := dft3 * Matrix.diagonal ![(0 : ℂ), 1, 3] * dft3ᴴ
    let jcp := (dft3 0 1 * dft3 1 2 * star (dft3 0 2) * star (dft3 1 1)).im
    dft3ᴴ * dft3 = 1 ∧
    dft3 * dft3ᴴ = 1 ∧
    jcp = Real.sqrt 3 / 18 ∧
    jarlskogInv Hu Hd = 4 * Real.sqrt 3 / 3 ∧
    jarlskogInv Hu Hd ≠ 0 := by
  dsimp only
  have hs3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hinv3 : (Real.sqrt 3 : ℂ)⁻¹ ^ 2 = (1 / 3 : ℂ) := by
    rw [inv_pow, hs3_sq]; norm_num
  have h1 : dft3ᴴ * dft3 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dft3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        map_pow, conj_omega] <;>
      ring_nf <;>
      (repeat (first | rw [omega_pow_six] | rw [omega_pow_five] | rw [omega_pow_four] |
        rw [omega_cube] | rw [omega_sq_eq] | rw [hinv3])) <;>
      ring
  have h2 : dft3 * dft3ᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dft3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        map_pow, conj_omega] <;>
      ring_nf <;>
      (repeat (first | rw [omega_pow_six] | rw [omega_pow_five] | rw [omega_pow_four] |
        rw [omega_cube] | rw [omega_sq_eq] | rw [hinv3])) <;>
      ring
  have hjcp : (dft3 0 1 * dft3 1 2 * star (dft3 0 2) * star (dft3 1 1)).im = Real.sqrt 3 / 18 := by
    have hval : dft3 0 1 * dft3 1 2 * star (dft3 0 2) * star (dft3 1 1) = (1 / 9 : ℂ) * omega := by
      simp [dft3]
      have h4 : ((Real.sqrt 3 : ℂ)⁻¹) ^ 4 = (1 / 9 : ℂ) := by
        rw [show ((Real.sqrt 3 : ℂ)⁻¹) ^ 4 = (((Real.sqrt 3 : ℂ)⁻¹) ^ 2) ^ 2 by ring,
            inv_pow, hs3_sq]
        norm_num
      have hval' : (Real.sqrt 3 : ℂ)⁻¹ * ((Real.sqrt 3 : ℂ)⁻¹ * omega ^ 2) *
              (Real.sqrt 3 : ℂ)⁻¹ * ((Real.sqrt 3 : ℂ)⁻¹ * starRingEnd ℂ omega) =
            ((Real.sqrt 3 : ℂ)⁻¹) ^ 4 * (omega ^ 3 * omega) := by
        rw [conj_omega]; ring
      rw [hval', h4, omega_cube, one_mul]; norm_num
    rw [hval]; simp [omega]; ring
  have hJ := jarlskog_exact_identity_plus_two 1 dft3 ![0, 1, 2] ![0, 1, 3]
    (by simp) (by simp) h1 h2
  dsimp only at hJ
  have hdu_eq : Matrix.diagonal (fun i : Fin 3 => (![(0 : ℝ), 1, 2] i : ℂ)) =
      Matrix.diagonal ![(0 : ℂ), 1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hdd_eq : Matrix.diagonal (fun i : Fin 3 => (![(0 : ℝ), 1, 3] i : ℂ)) =
      Matrix.diagonal ![(0 : ℂ), 1, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hj_val : jarlskogInv (Matrix.diagonal ![(0 : ℂ), 1, 2])
      (dft3 * Matrix.diagonal ![(0 : ℂ), 1, 3] * dft3ᴴ) = 4 * Real.sqrt 3 / 3 := by
    rw [hdu_eq, hdd_eq] at hJ
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hJ
    rw [hJ, hjcp]
    norm_num
    ring
  have hne : jarlskogInv (Matrix.diagonal ![(0 : ℂ), 1, 2])
      (dft3 * Matrix.diagonal ![(0 : ℂ), 1, 3] * dft3ᴴ) ≠ 0 := by
    rw [hj_val]; positivity
  exact ⟨h1, h2, hjcp, hj_val, hne⟩

/--
**Proved:** General CP-symmetry vanishing theorem: if `P : Matrix (Fin 3) (Fin 3) ℂ` is
unitary (`Pᴴ * P = 1`, `P * Pᴴ = 1`) and `P * Hu * Pᴴ = Huᵀ`, `P * Hd * Pᴴ = Hdᵀ`, then
`(Hu * Hd - Hd * Hu).det = 0`, and in particular `jarlskogInv Hu Hd = 0`.

**Intuition:** Explains why any CP symmetry relating `H_u, H_d` to their transposes forces
`J_CP = 0` identically (strengthening the statement that `det [H_u, H_d]` is real).
-/
@[unconditional]
theorem cp_symmetry_det_comm_zero (P Hu Hd : Matrix (Fin 3) (Fin 3) ℂ)
    (h1 : Pᴴ * P = 1) (h2 : P * Pᴴ = 1)
    (hu : P * Hu * Pᴴ = Huᵀ) (hd : P * Hd * Pᴴ = Hdᵀ) :
    (Hu * Hd - Hd * Hu).det = 0 ∧ jarlskogInv Hu Hd = 0 := by
  have _ := h2
  have htr : (Hu * Hd - Hd * Hu).det = -(Hu * Hd - Hd * Hu).det := by
    calc (Hu * Hd - Hd * Hu).det
        = ((P * Hu * Pᴴ) * (P * Hd * Pᴴ) - (P * Hd * Pᴴ) * (P * Hu * Pᴴ)).det :=
            (det_comm_conj_unitary P Hu Hd h1).symm
      _ = (Huᵀ * Hdᵀ - Hdᵀ * Huᵀ).det := by rw [hu, hd]
      _ = (-(Hu * Hd - Hd * Hu)ᵀ).det := by
            congr 1; simp [Matrix.transpose_sub, Matrix.transpose_mul]
      _ = (-1 : ℂ) ^ 3 * (Hu * Hd - Hd * Hu)ᵀ.det := by rw [Matrix.det_neg, Fintype.card_fin]
      _ = -(Hu * Hd - Hd * Hu).det := by rw [Matrix.det_transpose]; ring
  have h0 : (Hu * Hd - Hd * Hu).det = 0 := by linear_combination htr / 2
  exact ⟨h0, by rw [jarlskogInv, h0]; simp⟩

/--
**Proved:** On the `Re τ = -1/2` CP-conserving line (algebraically characterized by
`∀ i, star (Y i) = (rhoT.mulVec Y) i`), every real linear combination
`M_q = a_q • yS Y + b_q • yA Y` gives `H_q = M_q * M_qᴴ` satisfying `rhoTᴴ * H_q * rhoT = H_qᵀ`,
hence `jarlskogInv Hu Hd = 0` for all pairs of real linear combinations (including pure `yS`
with `b_q = 0`).

**Intuition:** Proves exact CP conservation on `Re τ = -1/2` directly from `Γ(3)` `T`-covariance,
without requiring `q`-series convergence.
-/
@[unconditional]
theorem cp_line_re_tau_minus_half_jarlskog_zero
    (Y : Fin 3 → ℂ) (hCP : ∀ i : Fin 3, star (Y i) = (rhoT.mulVec Y) i)
    (au bu ad bd : ℝ) :
    let Mu := (au : ℂ) • yS Y + (bu : ℂ) • yA Y
    let Md := (ad : ℂ) • yS Y + (bd : ℂ) • yA Y
    jarlskogInv (Mu * Muᴴ) (Md * Mdᴴ) = 0 := by
  dsimp only
  have hT1 : rhoTᴴ * rhoT = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoT, Matrix.mul_apply, Matrix.diagonal_apply, conj_omega] <;>
      ring_nf <;> simp only [omega_pow_six, omega_cube]
  have hT2 : rhoT * rhoTᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoT, Matrix.mul_apply, Matrix.diagonal_apply, conj_omega] <;>
      ring_nf <;> simp only [omega_pow_six, omega_cube]
  have hTt : rhoTᵀ = rhoT := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [rhoT]
    · simp [rhoT, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hCP' : ∀ i : Fin 3, starRingEnd ℂ (Y i) = (rhoT.mulVec Y) i := hCP
  have hM_conj (a b : ℝ) :
      let M := (a : ℂ) • yS Y + (b : ℂ) • yA Y
      rhoT * M.map star * rhoT = M := by
    dsimp only
    have hyS_s : (yS Y).map star = yS (rhoT.mulVec Y) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [yS, hCP', map_ofNat]
    have hyA_s : (yA Y).map star = yA (rhoT.mulVec Y) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [yA, hCP']
    have hadd : ((a : ℂ) • yS Y + (b : ℂ) • yA Y).map star =
        (a : ℂ) • yS (rhoT.mulVec Y) + (b : ℂ) • yA (rhoT.mulVec Y) := by
      ext i j; simp [← hyS_s, ← hyA_s]
    have hcovS : rhoT * yS (rhoT.mulVec Y) * rhoT = yS Y := by
      simpa [hTt] using (a4_covariance_ys_ya_ma4 Y).1
    have hcovA : rhoT * yA (rhoT.mulVec Y) * rhoT = yA Y := by
      simpa [hTt] using (a4_covariance_ys_ya_ma4 Y).2.2.1
    rw [hadd, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        hcovS, hcovA]
  have hH_cp (a b : ℝ) :
      let M := (a : ℂ) • yS Y + (b : ℂ) • yA Y
      rhoTᴴ * (M * Mᴴ) * rhoT = (M * Mᴴ)ᵀ := by
    dsimp only
    set M := (a : ℂ) • yS Y + (b : ℂ) • yA Y
    have hstar : (M * Mᴴ)ᵀ = M.map star * (M.map star)ᴴ := by
      ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        Fin.sum_univ_three]; ring
    have hMc : M.map star = rhoTᴴ * M * rhoTᴴ := by
      have hm := hM_conj a b
      calc M.map star = (rhoTᴴ * rhoT) * M.map star * (rhoT * rhoTᴴ) := by
            rw [hT1, hT2, Matrix.one_mul, Matrix.mul_one]
        _ = rhoTᴴ * (rhoT * M.map star * rhoT) * rhoTᴴ := by
            simp only [Matrix.mul_assoc]
        _ = rhoTᴴ * M * rhoTᴴ := by rw [hm]
    have hMcH : (M.map star)ᴴ = rhoT * Mᴴ * rhoT := by
      rw [hMc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hstar, hMcH, hMc]
    have hassoc : (rhoTᴴ * M * rhoTᴴ) * (rhoT * Mᴴ * rhoT) =
        rhoTᴴ * M * (rhoTᴴ * rhoT) * Mᴴ * rhoT := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hT1, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  set Mu : Matrix (Fin 3) (Fin 3) ℂ := (au : ℂ) • yS Y + (bu : ℂ) • yA Y
  set Md : Matrix (Fin 3) (Fin 3) ℂ := (ad : ℂ) • yS Y + (bd : ℂ) • yA Y
  have hTT : rhoTᴴᴴ = rhoT := Matrix.conjTranspose_conjTranspose rhoT
  exact (cp_symmetry_det_comm_zero rhoTᴴ (Mu * Muᴴ) (Md * Mdᴴ)
    (by rw [hTT]; exact hT2)
    (by rw [hTT]; exact hT1)
    (by rw [hTT]; exact hH_cp au bu)
    (by rw [hTT]; exact hH_cp ad bd)).2

-- Section 5: Master Headline Theorem

/--
**Proved:** Master unconditional (`𝒱 = ∅`) conjunction packaging:
1. `yS`, `yA`, `mA4` symmetry/skewness, `A₄` `S`/`T`-covariance, `det (yS Y) = -2 e6OfY Y`,
   and `det (mA4 Y) = e6OfY Y`;
2. `yS (yOmega y₁)` full-rank `(3/2, 3/2, 3)` Gram spectrum `(X - (9/4)|y₁|²)²(X - 9|y₁|²)` and
   `mA4 (yOmega y₁)` orthogonal columns with `det = (27/8) y₁³`;
3. `p1Mat` `A₄`-invariance vs. `T`-breaking `1`, and exact seesaw characteristic polynomial
   `charpoly (p1Mat * yS (yOmega y₁)) = X³ - (27/4) y₁³` with pole determinant
   `-(g³ + (27/4) y₁³)`;
4. Exact Jarlskog commutator identity with sign **`+2`**, both right-acting and left-acting
   common-spurion CP no-go theorems, the `dft3` negative control (`jarlskogInv = 4 √3 / 3`),
   and exact `Re τ = -1/2` CP conservation.

**Intuition:** Kernel-verified algebraic backbone of the `Γ(3) ≅ A₄` `τ = ω + δ` quark CKM,
Type-I seesaw, and PMNS structural obstructions.
-/
@[unconditional]
theorem orbifold_tau_omega_ckm_seesaw_pmns_obstructions_headline :
    (∀ Y : Fin 3 → ℂ,
      (yS Y).det = -2 * e6OfY Y ∧
      (mA4 Y).det = e6OfY Y ∧
      rhoTᵀ * yS (rhoT.mulVec Y) * rhoT = yS Y ∧
      rhoSᵀ * yS (rhoS.mulVec Y) * rhoS = yS Y ∧
      rhoTᵀ * yA (rhoT.mulVec Y) * rhoT = yA Y ∧
      rhoSᵀ * yA (rhoS.mulVec Y) * rhoS = yA Y) ∧
    (∀ y₁ : ℂ,
      (yS (yOmega y₁) * (yS (yOmega y₁))ᴴ).charpoly =
        (X - C ((9 / 4 : ℝ) * Complex.normSq y₁ : ℂ)) ^ 2 * (X - C (9 * Complex.normSq y₁ : ℂ)) ∧
      (mA4 (yOmega y₁))ᴴ * mA4 (yOmega y₁) =
        (((9 / 4 : ℝ) * Complex.normSq y₁ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
      (mA4 (yOmega y₁)).det = (27 / 8 : ℂ) * y₁ ^ 3) ∧
    (rhoTᵀ * p1Mat * rhoT = p1Mat ∧
      rhoSᵀ * p1Mat * rhoS = p1Mat ∧
      rhoTᵀ * (1 : Matrix (Fin 3) (Fin 3) ℂ) * rhoT ≠ 1) ∧
    (∀ y₁ g : ℂ,
      (p1Mat * yS (yOmega y₁)).charpoly = X ^ 3 - C ((27 / 4 : ℂ) * y₁ ^ 3) ∧
      (yS (yOmega y₁) + g • p1Mat).det = -(g ^ 3 + (27 / 4 : ℂ) * y₁ ^ 3)) ∧
    (∀ (Uu Ud : Matrix (Fin 3) (Fin 3) ℂ) (du dd : Fin 3 → ℝ),
      Uuᴴ * Uu = 1 → Uu * Uuᴴ = 1 → Udᴴ * Ud = 1 → Ud * Udᴴ = 1 →
      let Du := Matrix.diagonal (fun i => (du i : ℂ))
      let Dd := Matrix.diagonal (fun i => (dd i : ℂ))
      let V := Uuᴴ * Ud
      let Δu := (du 1 - du 0) * (du 2 - du 0) * (du 2 - du 1)
      let Δd := (dd 1 - dd 0) * (dd 2 - dd 0) * (dd 2 - dd 1)
      jarlskogInv (Uu * Du * Uuᴴ) (Ud * Dd * Udᴴ) =
        2 * Δu * Δd * (V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)).im) ∧
    (∀ (Cu Cd : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℂ),
      let D := Matrix.diagonal d
      jarlskogInv ((Cu.map Complex.ofReal * D) * (Cu.map Complex.ofReal * D)ᴴ)
                  ((Cd.map Complex.ofReal * D) * (Cd.map Complex.ofReal * D)ᴴ) = 0 ∧
      jarlskogInv ((D * Cu.map Complex.ofReal) * (D * Cu.map Complex.ofReal)ᴴ)
                  ((D * Cd.map Complex.ofReal) * (D * Cd.map Complex.ofReal)ᴴ) = 0) ∧
    (jarlskogInv (Matrix.diagonal ![(0 : ℂ), 1, 2])
        (dft3 * Matrix.diagonal ![(0 : ℂ), 1, 3] * dft3ᴴ) = 4 * Real.sqrt 3 / 3) ∧
    (∀ (Y : Fin 3 → ℂ), (∀ i : Fin 3, star (Y i) = (rhoT.mulVec Y) i) →
      ∀ (au bu ad bd : ℝ),
        let Mu := (au : ℂ) • yS Y + (bu : ℂ) • yA Y
        let Md := (ad : ℂ) • yS Y + (bd : ℂ) • yA Y
        jarlskogInv (Mu * Muᴴ) (Md * Mdᴴ) = 0) :=
  ⟨fun Y => ⟨(ys_ya_ma4_symmetry_and_dets Y).2.1,
      (ys_ya_ma4_symmetry_and_dets Y).2.2.2.2,
      (a4_covariance_ys_ya_ma4 Y).1,
      (a4_covariance_ys_ya_ma4 Y).2.1,
      (a4_covariance_ys_ya_ma4 Y).2.2.1,
      (a4_covariance_ys_ya_ma4 Y).2.2.2.1⟩,
    fun y₁ => ⟨(ys_omega_gram_charpoly_and_rank y₁).1,
      (ma4_omega_orthogonal_and_det y₁).1,
      (ma4_omega_orthogonal_and_det y₁).2.1⟩,
    ⟨(p1_invariant_vs_id_breaks_T 0 1 one_ne_zero).1,
      (p1_invariant_vs_id_breaks_T 0 1 one_ne_zero).2.1,
      (p1_invariant_vs_id_breaks_T 0 1 one_ne_zero).2.2.1⟩,
    fun y₁ g => ⟨(seesaw_poles_at_omega y₁ g).1, (seesaw_poles_at_omega y₁ g).2.1⟩,
    jarlskog_exact_identity_plus_two,
    fun Cu Cd d => ⟨(common_spurion_jarlskog_zero Cu Cd d).1,
      (common_spurion_jarlskog_zero Cu Cd d).2.2.1⟩,
    jarlskog_dft3_control.2.2.2.1,
    cp_line_re_tau_minus_half_jarlskog_zero⟩

end UniversalRelativityCert.Physics.OrbifoldTauOmegaCKMSeesawPMNSObstructions
