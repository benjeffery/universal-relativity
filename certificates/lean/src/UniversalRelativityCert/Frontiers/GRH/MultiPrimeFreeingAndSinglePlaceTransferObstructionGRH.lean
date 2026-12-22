import UniversalRelativityCert.Meta.Epistemic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Multi-Prime Freeing, Off-Line Weil Negativity, and Single-Place Transfer Obstructions

**Proved:** Establishes an unconditional (`@[unconditional]`, `𝒱 = ∅`) standalone Lean 4 suite
with four algebraic and analytic results:
1. **`5×5` Vandermonde & rational Dirichlet probe matrix on `{4, 6, 8, 9, 10}`:**
   Integer Vandermonde `V_{i,j} = n_j^i` has `det(V) = 11520 ≠ 0` (injective over `ℚ`),
   logarithmic Vandermonde `L_{i,j} = (log n_j)^i` has `det(L) > 0`, and multi-prime probe
   matrix `P` (`{1, χ₃, χ₄, χ₅^{(2)}, Re χ₅^{(4)}}`) has `det(P) = -5 ≠ 0` with explicit
   two-sided rational inverse `P * P⁻¹ = 1` (`rank = 5`), paired with explicit blind-kernel
   negative controls for dropping `n = 10`, `p = 2` alone, `p = 3` alone, mod-`5` alone,
   real-quadratic-only characters (broken by `Re χ₅^{(4)}` with pairing `-5`), the `p = 2`
   power indicator, and the shared contact-shift cone `2(|d₄| + |d₆|) ≤ c`.
2. **On-line `≥ 0` vs. off-line `< 0` Weil detector & rank-2 Hermitian negative eigenvalue:**
   Bochner-positive Gaussian `gaussH c t = exp(-c t²)` (`c > 0`) is strictly positive on-line
   and yields `c = π / (2 |γ δ|) > 0` giving `4 Re gaussH c (γ + iδ) = -4 exp(-c(γ² - δ²)) < 0`
   for every `γ ≠ 0, δ ≠ 0`. Compactly supported tent transform `tentH T t = T² sinc⁴(t T / 2)`
   (`T > 0`) is real and `≥ 0` on-line, with explicit off-line witness `T = 1, γ = π/2, δ = 6 log 2`
   giving `4 Re tentH 1 ⟨γ, δ⟩ < 0`. Rank-2 block `!![a, b; b, a]` has `det = a² - b² < 0`,
   eigenvalue `a - |b| < 0`, and fails `PosSemidef` when `|b| > a ≥ 0` (vs. `|b| ≤ a ⇒ PosSemidef`),
   contrasted with on-line Hermitian pair `u uᴴ + u uᴴ` being `PosSemidef`.
3. **Single-place `ℒ_{r,k}` real geometric spectrum:**
   Derives from the single-place Euler–Lagrange recurrence `T_j(z)` that `blaschkeMatrix k r N` is
   upper-triangular with diagonal `(-r^k)^m` (`k ≥ 1`). Proves `charpoly = ∏ (X - (-r^k)^m)`,
   every complex eigenvalue is purely real (`Im = 0`, zero imaginary frequency `γ = 0`) with
   modulus `|r|^(k m)`, flat-clock limit `r = 0` yields `X^N (X - 1)`, and prime-frequency modes
   `exp(i γ log p)` have nonzero imaginary part `1` at `γ = π / (2 log p)`.
4. **Exact prime-power `A_M` Euler factor (with `1/p`) & squarefree zero-line separation:**
   Proves `∑_{j=0}^e φ(p^j) p^{-j β} = 1 + ((p - 1)/p) ∑_{j=1}^e p^{j(1 - β)}` for all primes `p`,
   exponents `e`, and `β : ℝ` (with `M = 120` negative control: dropping `1/p` yields `4 ≠ 5/2`).
   Classifies all complex zeros of `F_p(s) = 1 + (p - 1) p^{-s}` as `Re(s) = σ_p = log(p-1)/log p`,
   `Im(s) = (2k + 1) π / log p`; proves `σ_2 = 0 < 1/2`, `σ_p > 1/2` for all primes `p ≥ 3`,
   strict monotonicity `σ_p < σ_q < 1`, uniform separation `|σ_p - 1/2| ≥ min (1/2) (σ_3 - 1/2) > 13/100`
   across **all** primes `p`, and pairwise non-coincidence `F_p(σ_q + iγ) ≠ 0` for `p ≠ q`.

**Intuition:** Isolates why multi-prime Dirichlet probes are needed to separate composite Weil
weights, how off-line zeros break Weil positivity via a negative eigenvalue, why single-place
Blaschke operators yield only real geometric modes, and why finite-`M` divisor-totient Euler
factors stay uniformly separated from `Re(s) = 1/2`.

* **Scope:** Covers `{4, 6, 8, 9, 10}`, Gaussian/tent test functions, `2×2` Hermitian
  blocks, finite truncations of single-place Blaschke operators, and prime-power/squarefree
  Euler factors `A_M` / `F_p`.
* **Verification status:** Every theorem is unconditional (`𝒱 = ∅`) over standard Mathlib.
-/

namespace UniversalRelativityCert.Frontiers.GRH.MultiPrimeFreeingAndSinglePlaceTransferObstructionGRH

open BigOperators Finset Matrix Polynomial
open scoped ComplexOrder

-- ## Section 1: `5×5` Vandermonde & Rational Dirichlet Probe Matrix on `{4, 6, 8, 9, 10}`

/-- The five smallest composite indices `{4, 6, 8, 9, 10}`. -/
def nVals : Fin 5 → ℤ := ![4, 6, 8, 9, 10]
/-- Real cast of `{4, 6, 8, 9, 10}`. -/
def nValsR : Fin 5 → ℝ := ![4, 6, 8, 9, 10]
/-- Degenerate tuple obtained by dropping `n = 10` and duplicating `n = 9`. -/
def nValsDrop10 : Fin 5 → ℤ := ![4, 6, 8, 9, 9]
/-- Integer `5×5` Vandermonde matrix `V_{i,j} = n_j^i` on `{4, 6, 8, 9, 10}`. -/
def vandermondeV : Matrix (Fin 5) (Fin 5) ℤ := (Matrix.vandermonde nVals).transpose
/-- Real `5×5` logarithmic Vandermonde matrix `L_{i,j} = (log n_j)^i`. -/
noncomputable def logVandermondeL : Matrix (Fin 5) (Fin 5) ℝ :=
  (Matrix.vandermonde (fun j => Real.log (nValsR j))).transpose

/-- Integer `5×5` multi-prime Dirichlet probe matrix `{1, χ₃, χ₄, χ₅^{(2)}, Re χ₅^{(4)}}`. -/
def probeP : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![ 1,  1,  1,  1,  1],
    ![ 1,  0, -1,  0,  1],
    ![ 0,  0,  0,  1,  0],
    ![ 1,  1, -1,  1,  0],
    ![-1,  1,  0, -1,  0]]

/-- Exact integer numerator matrix `(-5) · P⁻¹` satisfying `probeP * probePInvNum = (-5) • 1`. -/
def probePInvNum : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-1,  1,  6, -2,  3],
    ![-1,  1,  1, -2, -2],
    ![-2,  2,  2,  1,  1],
    ![ 0,  0, -5,  0,  0],
    ![-1, -4, -4,  3, -2]]

/-- Rational lift of `probeP`. -/
def probePQ : Matrix (Fin 5) (Fin 5) ℚ := probeP.map (Int.cast : ℤ → ℚ)
/-- Exact rational inverse `(-1/5) • probePInvNum` of `probePQ`. -/
def probePQInv : Matrix (Fin 5) (Fin 5) ℚ :=
  ((-1 / 5 : ℚ)) • (probePInvNum.map (Int.cast : ℤ → ℚ))

/-- Explicit blind-kernel witnesses for dropping `n = 10`, `p = 2`, `p = 3`, mod-`5`, real-quadratic, and `1_{n=2^k}`. -/
def wDrop10 : Fin 5 → ℤ := ![0, 0, 0, 1, -1]
def wP2 : Fin 5 → ℤ := ![1, -1, 0, 0, 0]
def wP3 : Fin 5 → ℤ := ![0, 1, 0, -1, 0]
def wMod5 : Fin 5 → ℤ := ![1, 0, 0, -1, 0]
def wRealQuad : Fin 5 → ℤ := ![3, -2, 1, 0, -2]
def wP2Ind : Fin 5 → ℤ := ![0, 1, 0, 0, -1]

private theorem vandermondeV_det_eq : vandermondeV.det = 11520 := by
  unfold vandermondeV
  rw [Matrix.det_transpose, Matrix.det_vandermonde]
  decide

/--
**Proved:** Integer Vandermonde `vandermondeV` on `{4, 6, 8, 9, 10}` has `det = 11520 ≠ 0`
(injective over `ℚ`), `logVandermondeL` has `det > 0`, and dropping `n = 10` gives `det = 0`
with nonzero kernel vector `wDrop10`.

**Intuition:** Polynomial moments in `n` or `log n` uniquely separate all five composite weights,
while colliding a single coordinate breaks invertibility.
-/
@[unconditional]
theorem vandermonde_exact_and_log_pos :
    vandermondeV.det = 11520 ∧
    vandermondeV.det ≠ 0 ∧
    Function.Injective (vandermondeV.map (Int.cast : ℤ → ℚ)).mulVec ∧
    0 < logVandermondeL.det ∧
    ((Matrix.vandermonde nValsDrop10).transpose).det = 0 ∧
    wDrop10 ≠ 0 ∧
    ((Matrix.vandermonde nValsDrop10).transpose).mulVec wDrop10 = 0 := by
  have hdetV : vandermondeV.det = 11520 := vandermondeV_det_eq
  have hdetV_ne : vandermondeV.det ≠ 0 := by rw [hdetV]; norm_num
  have hdetQ : (vandermondeV.map (Int.cast : ℤ → ℚ)).det = 11520 := by
    have hmap : vandermondeV.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix vandermondeV := rfl
    rw [hmap, ← RingHom.map_det, hdetV]; norm_num
  have hinjQ : Function.Injective (vandermondeV.map (Int.cast : ℤ → ℚ)).mulVec := by
    set M := vandermondeV.map (Int.cast : ℤ → ℚ)
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (by rw [hdetQ]; norm_num)
    intro x y hxy
    have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
    calc x = (1 : Matrix (Fin 5) (Fin 5) ℚ).mulVec x := (Matrix.one_mulVec x).symm
      _ = (M⁻¹ * M).mulVec x := by rw [hmul]
      _ = M⁻¹.mulVec (M.mulVec x) := (Matrix.mulVec_mulVec x M⁻¹ M).symm
      _ = M⁻¹.mulVec (M.mulVec y) := by rw [hxy]
      _ = (M⁻¹ * M).mulVec y := Matrix.mulVec_mulVec y M⁻¹ M
      _ = y := by rw [hmul, Matrix.one_mulVec]
  have hdrop_det : ((Matrix.vandermonde nValsDrop10).transpose).det = 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    exact Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 5))
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr (by decide : (3 : Fin 5) < 4))
        (by norm_num [nValsDrop10]))
  have hdrop_ne : wDrop10 ≠ 0 := fun h => by
    have := congrFun h 3; norm_num [wDrop10] at this
  have hdrop_ker : ((Matrix.vandermonde nValsDrop10).transpose).mulVec wDrop10 = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Fin.sum_univ_five, nValsDrop10, wDrop10, Pi.zero_apply]
    fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨hdetV, hdetV_ne, hinjQ, ?_, hdrop_det, hdrop_ne, hdrop_ker⟩
  unfold logVandermondeL
  rw [Matrix.det_transpose, Matrix.det_vandermonde]
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hpos : 0 < nValsR i := by fin_cases i <;> norm_num [nValsR]
  have hlt : nValsR i < nValsR j := by
    have hij' : i.val < j.val := hij
    fin_cases i <;> fin_cases j <;> (try (dsimp at hij'; omega)) <;> norm_num [nValsR]
  linarith [Real.log_lt_log hpos hlt]

/--
**Proved:** The exact `5×5` multi-prime Dirichlet probe matrix `probeP` has `det(probeP) = -5`,
two-sided rational inverse `probePQ * probePQInv = 1 = probePQInv * probePQ`, and bijective
action (`rank = 5`).

**Intuition:** Combining `p = 2`, `p = 3`, and complex order-`4` mod-`5` probes uniquely recovers
all five smallest composite Weil weights with denominator dividing `5`.
-/
@[unconditional]
theorem probeP_full_rank_and_inverse :
    probeP.det = -5 ∧
    probePQ.det = -5 ∧
    probePQ.det ≠ 0 ∧
    probePQ * probePQInv = 1 ∧
    probePQInv * probePQ = 1 ∧
    Function.Bijective probePQ.mulVec ∧
    Module.finrank ℚ (LinearMap.range probePQ.mulVecLin) = 5 := by
  have hmulL : probeP * probePInvNum = (-5 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hmulR : probePInvNum * probeP = (-5 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hQmulL : probePQ * probePQInv = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ => (M i j : ℚ)) hmulL
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.mul_apply,
      Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero,
      Int.cast_neg, Int.cast_ofNat] at h
    simp only [probePQ, probePQInv, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, Matrix.one_apply]
    have hpull : ∑ k : Fin 5, (probeP i k : ℚ) * ((-1 / 5 : ℚ) * (probePInvNum k j : ℚ)) =
        (-1 / 5 : ℚ) * ∑ k : Fin 5, (probeP i k : ℚ) * (probePInvNum k j : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull, h]; split_ifs <;> norm_num
  have hQmulR : probePQInv * probePQ = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ => (M i j : ℚ)) hmulR
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.mul_apply,
      Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero,
      Int.cast_neg, Int.cast_ofNat] at h
    simp only [probePQ, probePQInv, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, Matrix.one_apply]
    have hpull : ∑ k : Fin 5, ((-1 / 5 : ℚ) * (probePInvNum i k : ℚ)) * (probeP k j : ℚ) =
        (-1 / 5 : ℚ) * ∑ k : Fin 5, (probePInvNum i k : ℚ) * (probeP k j : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull, h]; split_ifs <;> norm_num
  have hdetP : probeP.det = -5 := by
    rw [Matrix.det_succ_row probeP 2]
    have hsub : ∀ j : Fin 5, j ≠ 3 → probeP 2 j = 0 := by
      intro j hj; fin_cases j <;> simp_all [probeP]
    rw [Finset.sum_eq_single 3 (fun j _ hj => by simp [hsub j hj]) (by simp)]
    have h4 : (probeP.submatrix (Fin.succAbove 2) (Fin.succAbove 3)).det = 5 := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
      decide
    rw [h4]; decide
  have hdetPQ : probePQ.det = -5 := by
    have hmap : probePQ = (Int.castRingHom ℚ).mapMatrix probeP := rfl
    rw [hmap, ← RingHom.map_det, hdetP]; norm_num
  have hbij : Function.Bijective probePQ.mulVec := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨probePQInv.mulVec y, ?_⟩⟩
    · calc x = (1 : Matrix (Fin 5) (Fin 5) ℚ).mulVec x := (Matrix.one_mulVec x).symm
        _ = (probePQInv * probePQ).mulVec x := by rw [hQmulR]
        _ = probePQInv.mulVec (probePQ.mulVec x) := (Matrix.mulVec_mulVec x probePQInv probePQ).symm
        _ = probePQInv.mulVec (probePQ.mulVec y) := by rw [hxy]
        _ = (probePQInv * probePQ).mulVec y := Matrix.mulVec_mulVec y probePQInv probePQ
        _ = y := by rw [hQmulR, Matrix.one_mulVec]
    · calc probePQ.mulVec (probePQInv.mulVec y)
          = (probePQ * probePQInv).mulVec y := Matrix.mulVec_mulVec y probePQ probePQInv
        _ = y := by rw [hQmulL, Matrix.one_mulVec]
  have hrank : Module.finrank ℚ (LinearMap.range probePQ.mulVecLin) = 5 := by
    rw [LinearMap.range_eq_top.mpr hbij.2, finrank_top, Module.finrank_fin_fun]
  exact ⟨hdetP, hdetPQ, by rw [hdetPQ]; norm_num, hQmulL, hQmulR, hbij, hrank⟩

/--
**Proved:** Explicit nonzero blind-kernel negative controls for `p = 2` alone, `p = 3` alone,
the entire mod-`5` group, real-quadratic characters alone (broken by `Re χ₅^{(4)}` with dot
product `-5`), the `p = 2` power indicator, and the shared contact-shift cone `2(|d₄| + |d₆|) ≤ c`.

**Intuition:** Shows no single prime, no single modulus mod `5`, and not even all real quadratic
characters suffice to free the five composite weights; `Re χ₅^{(4)}` is strictly required.
-/
@[unconditional]
theorem probe_blind_kernel_negative_controls :
    (wP2 ≠ 0 ∧ dotProduct (probeP 0) wP2 = 0 ∧ dotProduct (probeP 2) wP2 = 0) ∧
    (wP3 ≠ 0 ∧ dotProduct (probeP 0) wP3 = 0 ∧ dotProduct (probeP 1) wP3 = 0) ∧
    (wMod5 ≠ 0 ∧ dotProduct (probeP 0) wMod5 = 0 ∧ dotProduct (probeP 3) wMod5 = 0 ∧
      dotProduct (probeP 4) wMod5 = 0 ∧ dotProduct (![0, 0, -1, 0, 0] : Fin 5 → ℤ) wMod5 = 0) ∧
    (wRealQuad ≠ 0 ∧ dotProduct (probeP 0) wRealQuad = 0 ∧ dotProduct (probeP 1) wRealQuad = 0 ∧
      dotProduct (probeP 2) wRealQuad = 0 ∧ dotProduct (probeP 3) wRealQuad = 0 ∧
      dotProduct (probeP 4) wRealQuad = -5) ∧
    (wP2Ind ≠ 0 ∧ dotProduct (![1, 0, 1, 0, 0] : Fin 5 → ℤ) wP2Ind = 0) ∧
    (2 * (|(1 / 4 : ℚ)| + |(1 / 4 : ℚ)|) ≤ 1 ∧
      ∀ d4 d6 : ℚ, 2 * (|d4| + |d6|) ≤ 0 → d4 = 0 ∧ d6 = 0) := by
  refine ⟨⟨fun h => by have := congrFun h 0; norm_num [wP2] at this, by decide, by decide⟩,
    ⟨fun h => by have := congrFun h 1; norm_num [wP3] at this, by decide, by decide⟩,
    ⟨fun h => by have := congrFun h 0; norm_num [wMod5] at this, by decide, by decide, by decide, by decide⟩,
    ⟨fun h => by have := congrFun h 0; norm_num [wRealQuad] at this, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨fun h => by have := congrFun h 1; norm_num [wP2Ind] at this, by decide⟩,
    ⟨by norm_num, fun d4 d6 h =>
      ⟨abs_eq_zero.mp (by linarith [abs_nonneg d4, abs_nonneg d6]),
       abs_eq_zero.mp (by linarith [abs_nonneg d4, abs_nonneg d6])⟩⟩⟩

-- ## Section 2: On-Line `≥ 0` vs. Off-Line `< 0` Weil Detector & Rank-2 Hermitian Negative Eigenvalue

/-- Bochner-positive Gaussian Weil test function `h_c(t) = exp(-c t²)`. -/
noncomputable def gaussH (c : ℝ) (t : ℂ) : ℂ := Complex.exp (-(c : ℂ) * t ^ 2)

/-- Compactly supported tent autocorrelation Fourier transform `h_T(t) = T² (sin(t T / 2) / (t T / 2))⁴`. -/
noncomputable def tentH (T : ℝ) (t : ℂ) : ℂ :=
  ((T ^ 2 : ℝ) : ℂ) *
    (if t * ((T / 2 : ℝ) : ℂ) = 0 then 1
     else Complex.sin (t * ((T / 2 : ℝ) : ℂ)) / (t * ((T / 2 : ℝ) : ℂ))) ^ 4

/--
**Proved:** For any `c > 0`, `gaussH c` is strictly positive on every critical-line zero `γ ∈ ℝ`,
obeys the exact off-line symmetric quartet formula `4 exp(-c(γ² - δ²)) cos(2 c γ δ)`, and for
every off-line pair `γ ≠ 0, δ ≠ 0` yields `c = π / (2 |γ δ|) > 0` with
`4 Re gaussH c ⟨γ, δ⟩ = -4 exp(-c(γ² - δ²)) < 0`.

**Intuition:** Every critical-line zero contributes strictly positively under the Gaussian test
function, whereas every off-line zero pair produces a strictly negative Weil evaluation.
-/
@[unconditional]
theorem gauss_weil_online_pos_vs_offline_neg :
    (∀ (c γ : ℝ), 0 < c →
      (gaussH c (γ : ℂ)).re = Real.exp (-c * γ ^ 2) ∧
      0 < (gaussH c (γ : ℂ)).re ∧
      0 < 4 * (gaussH c (γ : ℂ)).re) ∧
    (∀ (c γ δ : ℝ),
      (gaussH c ⟨γ, δ⟩).re = Real.exp (-c * (γ ^ 2 - δ ^ 2)) * Real.cos (2 * c * γ * δ) ∧
      (gaussH c ⟨γ, δ⟩ + gaussH c ⟨γ, -δ⟩ + gaussH c ⟨-γ, δ⟩ + gaussH c ⟨-γ, -δ⟩).re =
        4 * Real.exp (-c * (γ ^ 2 - δ ^ 2)) * Real.cos (2 * c * γ * δ)) ∧
    (∀ (γ δ : ℝ), γ ≠ 0 → δ ≠ 0 →
      let c := Real.pi / (2 * |γ * δ|)
      0 < c ∧
      4 * (gaussH c ⟨γ, δ⟩).re = -4 * Real.exp (-c * (γ ^ 2 - δ ^ 2)) ∧
      4 * (gaussH c ⟨γ, δ⟩).re < 0) := by
  have hre : ∀ (c γ δ : ℝ),
      (gaussH c ⟨γ, δ⟩).re = Real.exp (-c * (γ ^ 2 - δ ^ 2)) * Real.cos (2 * c * γ * δ) := by
    intro c γ δ
    unfold gaussH
    have hexp : (-(c : ℂ) * (⟨γ, δ⟩ : ℂ) ^ 2) = ⟨-c * (γ ^ 2 - δ ^ 2), -2 * c * γ * δ⟩ := by
      apply Complex.ext <;> simp [pow_two]; ring
    rw [hexp, Complex.exp_re]
    rw [show -2 * c * γ * δ = -(2 * c * γ * δ) by ring, Real.cos_neg]
  refine ⟨?_, ?_, ?_⟩
  · intro c γ _hc
    have h1 : (gaussH c (γ : ℂ)).re = Real.exp (-c * γ ^ 2) := by
      rw [show (γ : ℂ) = ⟨γ, 0⟩ by apply Complex.ext <;> simp, hre]; simp
    exact ⟨h1, by rw [h1]; exact Real.exp_pos _, by rw [h1]; positivity⟩
  · intro c γ δ
    refine ⟨hre c γ δ, ?_⟩
    simp only [Complex.add_re, hre]
    rw [show 2 * c * γ * -δ = -(2 * c * γ * δ) by ring,
      show 2 * c * -γ * δ = -(2 * c * γ * δ) by ring,
      show 2 * c * -γ * -δ = 2 * c * γ * δ by ring, Real.cos_neg]
    simp only [neg_sq]
    ring
  · intro γ δ hγ hδ
    have habs : 0 < |γ * δ| := abs_pos.mpr (mul_ne_zero hγ hδ)
    have hc : 0 < Real.pi / (2 * |γ * δ|) := by positivity
    have hcos_neg : Real.cos (2 * (Real.pi / (2 * |γ * δ|)) * γ * δ) = -1 := by
      by_cases hpos : 0 < γ * δ
      · have : 2 * (Real.pi / (2 * |γ * δ|)) * γ * δ = Real.pi := by
          rw [abs_of_pos hpos]; field_simp [hpos.ne']
        rw [this, Real.cos_pi]
      · have hneg : γ * δ < 0 := lt_of_le_of_ne (not_lt.mp hpos) (mul_ne_zero hγ hδ)
        have : 2 * (Real.pi / (2 * |γ * δ|)) * γ * δ = -Real.pi := by
          rw [abs_of_neg hneg]; field_simp [hneg.ne]
        rw [this, Real.cos_neg, Real.cos_pi]
    have hval : 4 * (gaussH (Real.pi / (2 * |γ * δ|)) ⟨γ, δ⟩).re =
        -4 * Real.exp (-(Real.pi / (2 * |γ * δ|)) * (γ ^ 2 - δ ^ 2)) := by
      rw [hre, hcos_neg]; ring
    exact ⟨hc, hval, by rw [hval]; linarith [Real.exp_pos (-(Real.pi / (2 * |γ * δ|)) * (γ ^ 2 - δ ^ 2))]⟩

/--
**Proved:** For any `T > 0`, `tentH T` is real and nonnegative on every critical-line zero `γ ∈ ℝ`,
and at `T = 1`, `γ = π / 2`, `δ = 6 log 2 > 0` yields `4 Re tentH 1 ⟨π / 2, 6 log 2⟩ < 0`.

**Intuition:** Confirms the compactly supported tent detector is nonnegative on-line and strictly
negative on an explicit off-line pair.
-/
@[unconditional]
theorem tent_weil_online_nonneg_and_offline_witness :
    (∀ (T γ : ℝ), 0 < T →
      0 ≤ (tentH T (γ : ℂ)).re ∧ (tentH T (γ : ℂ)).im = 0) ∧
    (0 < (6 * Real.log 2 : ℝ) ∧
      4 * (tentH 1 ⟨Real.pi / 2, 6 * Real.log 2⟩).re < 0) := by
  constructor
  · intro T γ _hT
    unfold tentH
    set x : ℝ := γ * (T / 2)
    have hz : ((γ : ℂ) * ((T / 2 : ℝ) : ℂ)) = (x : ℂ) := by
      dsimp [x]; rw [Complex.ofReal_mul]
    rw [hz]
    by_cases hx : x = 0
    · rw [hx, Complex.ofReal_zero, ite_eq_left rfl, one_pow, mul_one]
      exact ⟨by rw [Complex.ofReal_re]; positivity, Complex.ofReal_im _⟩
    · have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      have hsinc : Complex.sin (x : ℂ) / (x : ℂ) = ((Real.sin x / x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sin, ← Complex.ofReal_div]
      rw [ite_eq_right hxC, hsinc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      exact ⟨by rw [Complex.ofReal_re]; positivity, Complex.ofReal_im _⟩
  · refine ⟨by linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)], ?_⟩
    unfold tentH
    set y : ℝ := 3 * Real.log 2
    set x : ℝ := Real.pi / 4
    have hz_eq : ((⟨Real.pi / 2, 6 * Real.log 2⟩ : ℂ) * (((1 : ℝ) / 2 : ℝ) : ℂ)) = ⟨x, y⟩ := by
      apply Complex.ext <;> simp [x, y] <;> ring
    have hx_pos : 0 < x := by positivity
    have hz_ne : (⟨x, y⟩ : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h; dsimp at this; linarith
    rw [hz_eq, ite_eq_right hz_ne]
    have hexpy : Real.exp y = 8 := by
      have h3 : y = ((3 : ℕ) : ℝ) * Real.log 2 := rfl
      rw [h3, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      norm_num
    have hcosh : Real.cosh y = 65 / 16 := by
      rw [Real.cosh_eq, Real.exp_neg, hexpy]; norm_num
    have hsinh : Real.sinh y = 63 / 16 := by
      rw [Real.sinh_eq, Real.exp_neg, hexpy]; norm_num
    have hsinz : Complex.sin ⟨x, y⟩ = ((Real.sqrt 2 / 32 : ℝ) : ℂ) * ({ re := 65, im := 63 } : ℂ) := by
      rw [show (⟨x, y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I by apply Complex.ext <;> simp,
        Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
        Real.sin_pi_div_four, Real.cos_pi_div_four, hcosh, hsinh]
      apply Complex.ext <;> simp <;> ring
    have hdiv : Complex.sin ⟨x, y⟩ / ⟨x, y⟩ =
        (Complex.sin ⟨x, y⟩ * star ⟨x, y⟩) / ((Complex.normSq ⟨x, y⟩ : ℝ) : ℂ) := by
      have hns : (⟨x, y⟩ : ℂ) * star ⟨x, y⟩ = ((Complex.normSq ⟨x, y⟩ : ℝ) : ℂ) :=
        Complex.mul_conj ⟨x, y⟩
      have hns_ne : ((Complex.normSq ⟨x, y⟩ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hz_ne).ne'
      field_simp [hz_ne, hns_ne]
      rw [← hns]; ring
    rw [hdiv, div_pow, hsinz]
    set denom : ℝ := (Complex.normSq ⟨x, y⟩) ^ 4
    set scale : ℝ := (Real.sqrt 2 / 32) ^ 4
    have hdenom_pos : 0 < denom := pow_pos (Complex.normSq_pos.mpr hz_ne) 4
    have hscale_pos : 0 < scale := by positivity
    set wC : ℂ := { re := 65, im := 63 }
    set zConj : ℂ := star (⟨x, y⟩ : ℂ)
    have hre_div :
        ((((1 : ℝ) ^ 2 : ℝ) : ℂ) *
          ((((Real.sqrt 2 / 32 : ℝ) : ℂ) * wC * zConj) ^ 4 /
            ((Complex.normSq ⟨x, y⟩ : ℝ) : ℂ) ^ 4)).re =
        (scale / denom) * (wC ^ 4 * zConj ^ 4).re := by
      have hpow :
          (((Real.sqrt 2 / 32 : ℝ) : ℂ) * wC * zConj) ^ 4 /
            ((Complex.normSq ⟨x, y⟩ : ℝ) : ℂ) ^ 4 =
          ((scale / denom : ℝ) : ℂ) * (wC ^ 4 * zConj ^ 4) := by
        rw [show ((scale / denom : ℝ) : ℂ) = ((scale : ℂ) / (denom : ℂ)) by rw [Complex.ofReal_div]]
        dsimp [scale, denom]; push_cast; ring
      rw [hpow, one_pow, Complex.ofReal_one, one_mul, Complex.re_ofReal_mul]
    rw [hre_div]
    have hA : (wC ^ 4).re = -67010564 := by
      dsimp [wC]; simp [pow_succ, Complex.mul_re, Complex.mul_im]; norm_num
    have hB : (wC ^ 4).im = 4193280 := by
      dsimp [wC]; simp [pow_succ, Complex.mul_re, Complex.mul_im]; norm_num
    have hC : (zConj ^ 4).re = x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4 := by
      dsimp [zConj]; simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
    have hD : (zConj ^ 4).im = 4 * x * y * (y ^ 2 - x ^ 2) := by
      dsimp [zConj]; simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
    have hx_ub : x < 79 / 100 := by dsimp [x]; linarith [Real.pi_lt_d2]
    have hy_lb : (207 / 100 : ℝ) < y := by dsimp [y]; linarith [Real.log_two_gt_d9]
    have hC_pos : 0 < x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4 := by
      have : 6 * x ^ 2 < y ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x ^ 2), sq_pos_of_pos (show 0 < y by linarith)]
    have hD_pos : 0 < 4 * x * y * (y ^ 2 - x ^ 2) := by
      have : x ^ 2 < y ^ 2 := by nlinarith
      nlinarith [mul_pos hx_pos (show 0 < y by linarith)]
    have hprod_neg : (wC ^ 4 * zConj ^ 4).re < 0 := by
      rw [Complex.mul_re, hA, hB, hC, hD]; nlinarith
    nlinarith [div_pos hscale_pos hdenom_pos]

/-- Symmetric real rank-2 coupling matrix `!![a, b; b, a]`. -/
def rank2Sym (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![a, b], ![b, a]]

/--
**Proved:** `rank2Sym a b` is Hermitian with `det = a² - b²`. For `|b| > a ≥ 0`, it has
`det < 0`, explicit nonzero eigenvector with eigenvalue `a - |b| < 0`, and fails `PosSemidef`.
Conversely, for `|b| ≤ a`, `det ≥ 0` and `rank2Sym a b` is `PosSemidef`.

**Intuition:** Off-line coupling dominance `|b| > a` forces a strictly negative eigenvalue in the
rank-2 Weil–Gram block.
-/
@[unconditional]
theorem rank2_hermitian_negative_eigenvalue (a b : ℝ) :
    (rank2Sym a b).IsHermitian ∧
    (rank2Sym a b).det = a ^ 2 - b ^ 2 ∧
    (0 ≤ a → a < |b| →
      (rank2Sym a b).det < 0 ∧
      a - |b| < 0 ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (rank2Sym a b).mulVec v = (a - |b|) • v ∧
        dotProduct v ((rank2Sym a b).mulVec v) < 0) ∧
      ¬ (rank2Sym a b).PosSemidef) ∧
    (|b| ≤ a → 0 ≤ (rank2Sym a b).det ∧ (rank2Sym a b).PosSemidef) := by
  have hherm : (rank2Sym a b).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    change star (rank2Sym a b j i) = rank2Sym a b i j
    fin_cases i <;> fin_cases j <;> simp [rank2Sym]
  have hdet : (rank2Sym a b).det = a ^ 2 - b ^ 2 := by
    rw [Matrix.det_fin_two]; simp [rank2Sym]; ring
  refine ⟨hherm, hdet, ?_, ?_⟩
  · intro ha hab
    have hdet_neg : (rank2Sym a b).det < 0 := by
      rw [hdet]; have : a ^ 2 < |b| ^ 2 := by nlinarith
      rw [sq_abs] at this; linarith
    let v : Fin 2 → ℝ := ![1, if 0 ≤ b then -1 else 1]
    have hv_ne : v ≠ 0 := fun h => by have := congrFun h 0; norm_num [v] at this
    have heig : (rank2Sym a b).mulVec v = (a - |b|) • v := by
      ext i
      by_cases hb : 0 ≤ b
      · fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rank2Sym, v, hb,
          abs_of_nonneg hb] <;> ring
      · fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rank2Sym, v, hb,
          abs_of_neg (lt_of_not_ge hb)]; ring
    have hquad : dotProduct v ((rank2Sym a b).mulVec v) < 0 := by
      rw [heig, dotProduct_smul, smul_eq_mul]
      have hvv : dotProduct v v = 2 := by
        by_cases hb : 0 ≤ b <;> norm_num [dotProduct, Fin.sum_univ_two, v, hb]
      rw [hvv]; linarith
    have hnotpsd : ¬ (rank2Sym a b).PosSemidef := fun hpsd => by
      have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
      simp only [star_trivial] at hnn; linarith
    exact ⟨hdet_neg, by linarith, ⟨v, hv_ne, heig, hquad⟩, hnotpsd⟩
  · intro hab
    have hdet_nn : 0 ≤ (rank2Sym a b).det := by
      rw [hdet]; have : |b| ^ 2 ≤ a ^ 2 := by nlinarith [abs_nonneg b]
      rw [sq_abs] at this; linarith
    refine ⟨hdet_nn, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun x => ?_⟩⟩
    have hq : dotProduct (star x) ((rank2Sym a b).mulVec x) =
        a * (x 0) ^ 2 + 2 * b * x 0 * x 1 + a * (x 1) ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rank2Sym]; ring
    rw [hq]
    nlinarith [abs_le.mp hab, sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1)]

/--
**Proved:** On-line Hermitian pair block `M(u, u) = u uᴴ + u uᴴ` is `PosSemidef` for every
`u : Fin n → ℂ` (`xᴴ M(u, u) x = 2 ‖⟨u, x⟩‖² ≥ 0`).

**Intuition:** Contrasts the always-PSD on-line self-paired block with the indefinite off-line
rank-2 block.
-/
@[unconditional]
theorem hermitian_pair_online_psd {n : ℕ} (u : Fin n → ℂ) :
    (Matrix.of fun i j => u i * star (u j) + u i * star (u j)).PosSemidef := by
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => u i * star (u j) + u i * star (u j)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; simp [Matrix.conjTranspose_apply, mul_comm], fun x => ?_⟩
  set s : ℂ := ∑ j : Fin n, star (u j) * x j
  have hq : dotProduct (star x) (M.mulVec x) = ((2 * Complex.normSq s : ℝ) : ℂ) := by
    have h1 : dotProduct (star x) (M.mulVec x) = 2 * (star s * s) := by
      calc dotProduct (star x) (M.mulVec x)
          = ∑ i : Fin n, ∑ j : Fin n, (2 : ℂ) * ((star (x i) * u i) * (star (u j) * x j)) := by
            simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = 2 * ∑ i : Fin n, ∑ j : Fin n, (star (x i) * u i) * (star (u j) * x j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 2 * ((∑ i : Fin n, star (x i) * u i) * (∑ j : Fin n, star (u j) * x j)) := by
            congr 1; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 2 * (star s * s) := by
            congr 1; congr 1
            rw [show star s = ∑ i : Fin n, star (star (u i) * x i) from star_sum _ _]
            exact Finset.sum_congr rfl fun i _ => by rw [star_mul', star_star, mul_comm]
    have hns : star s * s = (Complex.normSq s : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    rw [h1, hns]; push_cast; ring
  have hnn : (0 : ℝ) ≤ 2 * Complex.normSq s := mul_nonneg (by norm_num) (Complex.normSq_nonneg s)
  rw [hq]
  exact Complex.zero_le_real.mpr hnn

-- ## Section 3: Single-Place `ℒ_{r,k}` Real Geometric Spectrum

/-- Exact single-place Euler–Lagrange recurrence polynomials `T_j(z) = z S_j(z)` indexed by `n = j + 1`. -/
noncomputable def blaschkeT (k : ℕ) (hk : 1 ≤ k) (q : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 =>
    if n < k then 0
    else if n = k then Polynomial.X
    else
      Polynomial.C (-q) * Polynomial.X * blaschkeT k hk q n
        + Polynomial.C q * blaschkeT k hk q (n - k + 1)
        + Polynomial.X * blaschkeT k hk q (n - k)
termination_by n => n
decreasing_by all_goals omega

/-- Degree bound helper for `blaschkeT`. -/
def blaschkeDegBound (k n : ℕ) : ℕ := if n ≤ k then 0 else n - k

/--
**Proved:** For every `k ≥ 1`, `q : ℝ`, and `n : ℕ`, `blaschkeT k hk q n` has all coefficients
above `blaschkeDegBound k n` equal to `0`, and `blaschkeT k hk q (k + 1 + t)` has coefficient
`(-q)^t` at `z^(t + 1)`.

**Intuition:** Derives directly from the Euler–Lagrange recurrence that `ℒ_{r,k}` is
upper-triangular with diagonal `(-r^k)^m`.
-/
@[unconditional]
theorem blaschkeT_deg_and_top (k : ℕ) (hk : 1 ≤ k) (q : ℝ) :
    ∀ n : ℕ,
      (∀ d : ℕ, blaschkeDegBound k n < d → (blaschkeT k hk q n).coeff d = 0) ∧
      (∀ t : ℕ, n = k + 1 + t → (blaschkeT k hk q n).coeff (t + 1) = (-q) ^ t) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨fun d hd => ?_, fun t ht => by omega⟩
      have hd0 : d ≠ 0 := by simp [blaschkeDegBound] at hd; omega
      rw [blaschkeT.eq_def]; simp [Polynomial.coeff_one, hd0]
    | succ m =>
      rw [blaschkeT.eq_def]
      by_cases hlt : m < k
      · simp only [hlt, ite_true]
        exact ⟨fun _ _ => Polynomial.coeff_zero _, fun _ ht => by omega⟩
      · by_cases heq : m = k
        · subst heq
          simp only [lt_irrefl, ite_false, ite_true]
          refine ⟨fun d hd => ?_, fun t ht => ?_⟩
          · have hd1 : d ≠ 1 := by simp [blaschkeDegBound] at hd; omega
            rw [Polynomial.coeff_X]; simp [hd1.symm]
          · have ht0 : t = 0 := by omega
            subst ht0; simp [Polynomial.coeff_X_one]
        · simp only [hlt, heq, ite_false]
          set t : ℕ := m - k
          have hm_eq : m = k + t := by omega
          have h1 := ih m (by omega)
          have h2 := ih (t + 1) (by omega)
          have h3 := ih t (by omega)
          have hcoeff : ∀ d : ℕ,
              (Polynomial.C (-q) * Polynomial.X * blaschkeT k hk q m
                + Polynomial.C q * blaschkeT k hk q (t + 1)
                + Polynomial.X * blaschkeT k hk q t).coeff d =
              (-q) * (if d = 0 then 0 else (blaschkeT k hk q m).coeff (d - 1)) +
              q * (blaschkeT k hk q (t + 1)).coeff d +
              (if d = 0 then 0 else (blaschkeT k hk q t).coeff (d - 1)) := by
            intro d
            rw [Polynomial.coeff_add, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
              Polynomial.coeff_C_mul]
            cases d with
            | zero => simp
            | succ d' => simp [Polynomial.coeff_X_mul]
          refine ⟨fun d hd => ?_, fun t' ht' => ?_⟩
          · have hd_gt : t + 1 < d := by unfold blaschkeDegBound at hd; split_ifs at hd <;> omega
            have hd0 : d ≠ 0 := by omega
            rw [hcoeff d, ite_eq_right hd0, ite_eq_right hd0]
            have c1 : (blaschkeT k hk q m).coeff (d - 1) = 0 :=
              h1.1 (d - 1) (by unfold blaschkeDegBound; split_ifs <;> omega)
            have c2 : (blaschkeT k hk q (t + 1)).coeff d = 0 :=
              h2.1 d (by unfold blaschkeDegBound; split_ifs <;> omega)
            have c3 : (blaschkeT k hk q t).coeff (d - 1) = 0 :=
              h3.1 (d - 1) (by unfold blaschkeDegBound; split_ifs <;> omega)
            simp [c1, c2, c3]
          · have htt : t' = t := by omega
            subst htt
            obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
            rw [hcoeff (t + 1), ite_eq_right (Nat.succ_ne_zero t), ite_eq_right (Nat.succ_ne_zero t)]
            simp only [Nat.add_sub_cancel]
            have c1 : (blaschkeT k hk q m).coeff t = (-q) ^ s := by
              rw [hs]; exact h1.2 s (by omega)
            have c2 : (blaschkeT k hk q (t + 1)).coeff (t + 1) = 0 :=
              h2.1 (t + 1) (by unfold blaschkeDegBound; split_ifs <;> omega)
            have c3 : (blaschkeT k hk q t).coeff t = 0 :=
              h3.1 t (by unfold blaschkeDegBound; split_ifs <;> omega)
            rw [c1, c2, c3, hs, pow_succ']; ring

/-- Induced `(N + 1) × (N + 1)` matrix of the single-place Blaschke transfer operator `ℒ_{r,k}`. -/
noncomputable def blaschkeMatrix (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  let q := r ^ k
  fun i j =>
    (blaschkeT k hk q (j : ℕ) - Polynomial.C q * blaschkeT k hk q (k + (j : ℕ))).coeff (i : ℕ)

/--
**Proved:** `blaschkeMatrix k hk r N` is upper-triangular with exact diagonal `(-(r ^ k)) ^ m`.

**Intuition:** Links the single-place Euler–Lagrange recurrence directly to the real geometric spectrum.
-/
@[unconditional]
theorem blaschkeMatrix_upper_and_diag {k N : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    (blaschkeMatrix k hk r N).BlockTriangular id ∧
    (∀ m : Fin (N + 1), blaschkeMatrix k hk r N m m = (-(r ^ k)) ^ (m : ℕ)) := by
  set q := r ^ k
  have hT := blaschkeT_deg_and_top k hk q
  constructor
  · intro i j hij
    have hlt : (j : ℕ) < (i : ℕ) := hij
    dsimp only [blaschkeMatrix]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have c1 : (blaschkeT k hk q (j : ℕ)).coeff (i : ℕ) = 0 :=
      (hT (j : ℕ)).1 (i : ℕ) (by unfold blaschkeDegBound; split_ifs <;> omega)
    have c2 : (blaschkeT k hk q (k + (j : ℕ))).coeff (i : ℕ) = 0 :=
      (hT (k + (j : ℕ))).1 (i : ℕ) (by unfold blaschkeDegBound; split_ifs <;> omega)
    rw [c1, c2, mul_zero, sub_zero]
  · intro m
    dsimp only [blaschkeMatrix]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases hm : (m : ℕ) with
    | zero =>
      have c1 : (blaschkeT k hk q 0).coeff 0 = 1 := by rw [blaschkeT.eq_def]; simp
      have c2 : (blaschkeT k hk q k).coeff 0 = 0 := by
        cases k with
        | zero => omega
        | succ k' =>
          have : blaschkeT (k' + 1) hk q (k' + 1) = 0 := by
            rw [blaschkeT.eq_def]; simp
          rw [this, Polynomial.coeff_zero]
      change (blaschkeT k hk q 0).coeff 0 - q * (blaschkeT k hk q k).coeff 0 = 1
      rw [c1, c2]; ring
    | succ t =>
      have c1 : (blaschkeT k hk q (t + 1)).coeff (t + 1) = 0 :=
        (hT (t + 1)).1 (t + 1) (by unfold blaschkeDegBound; split_ifs <;> omega)
      have c2 : (blaschkeT k hk q (k + (t + 1))).coeff (t + 1) = (-q) ^ t :=
        (hT (k + (t + 1))).2 t (by omega)
      rw [c1, c2, pow_succ']; ring

/--
**Proved:** Any upper-triangular `(N + 1) × (N + 1)` real matrix `M` with diagonal `(-r^k)^m`
(`k ≥ 1`) has `charpoly = ∏ m, (X - C ((-r^k)^m))`, every complex eigenvalue is purely real
(`Im = 0`, zero imaginary frequency) with modulus `|r|^(k m)`, flat-clock `r = 0` yields
`X^N (X - 1)`, and prime-frequency modes `exp(i γ log p)` have `Im = 1 ≠ 0` at `γ = π / (2 log p)`.

**Intuition:** Shows a single-place Blaschke operator cannot generate oscillatory prime frequencies.
-/
@[unconditional]
theorem single_place_blaschke_real_geometric_spectrum
    {k N : ℕ} (hk : 1 ≤ k) (r : ℝ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hupper : M.BlockTriangular id)
    (hdiag : ∀ m : Fin (N + 1), M m m = (-(r ^ k)) ^ (m : ℕ)) :
    M.charpoly = ∏ m : Fin (N + 1), (X - C ((-(r ^ k)) ^ (m : ℕ))) ∧
    (∀ μ : ℂ, (M.map (Complex.ofReal : ℝ → ℂ)).charpoly.eval μ = 0 →
      ∃ m : Fin (N + 1),
        μ = (((-(r ^ k)) ^ (m : ℕ) : ℝ) : ℂ) ∧
        μ.im = 0 ∧
        ‖μ‖ = |r| ^ (k * (m : ℕ))) ∧
    (r = 0 → M.charpoly = X ^ N * (X - 1)) ∧
    (∀ p : ℕ, p.Prime →
      let γ := Real.pi / (2 * Real.log (p : ℝ))
      0 < Real.log (p : ℝ) ∧ γ ≠ 0 ∧
      (Complex.exp (Complex.I * (γ : ℂ) * (Real.log (p : ℝ) : ℂ))).im = 1 ∧
      Real.cos (γ * Real.log (p : ℝ)) = 0) := by
  have hcpR : M.charpoly = ∏ m : Fin (N + 1), (X - C ((-(r ^ k)) ^ (m : ℕ))) := by
    rw [Matrix.charpoly_of_isUpperTriangular M hupper]
    exact Finset.prod_congr rfl fun m _ => by rw [hdiag m]
  have hupperC : (M.map (Complex.ofReal : ℝ → ℂ)).BlockTriangular id := fun _ _ hij => by
    simp [Matrix.map_apply, hupper hij]
  have hcpC : (M.map (Complex.ofReal : ℝ → ℂ)).charpoly =
      ∏ m : Fin (N + 1), (X - C (((-(r ^ k)) ^ (m : ℕ) : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_of_isUpperTriangular _ hupperC]
    exact Finset.prod_congr rfl fun m _ => by simp [Matrix.map_apply, hdiag m]
  refine ⟨hcpR, ?_, ?_, ?_⟩
  · intro μ hμ
    rw [hcpC, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hμ
    obtain ⟨m, _, hm⟩ := hμ
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hm
    refine ⟨m, hm, by rw [hm, Complex.ofReal_im], ?_⟩
    rw [hm, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_pow, ← pow_mul]
  · intro hr; subst hr
    rw [hcpR, Fin.prod_univ_succ, Fin.val_zero, pow_zero, map_one]
    have hrest : ∏ j : Fin N, (X - C ((-(0 ^ k : ℝ)) ^ ((j.succ : Fin (N + 1)) : ℕ))) = X ^ N := by
      calc ∏ j : Fin N, (X - C ((-(0 ^ k : ℝ)) ^ ((j.succ : Fin (N + 1)) : ℕ)))
          = ∏ _j : Fin N, X := Finset.prod_congr rfl fun j _ => by
            rw [zero_pow (by omega), neg_zero, Fin.val_succ, zero_pow (Nat.succ_ne_zero _),
              map_zero, sub_zero]
        _ = X ^ N := by simp
    rw [hrest, mul_comm]
  · intro p hp
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hγ : Real.pi / (2 * Real.log (p : ℝ)) ≠ 0 :=
      div_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero hlogp.ne')
    have harg : (Real.pi / (2 * Real.log (p : ℝ))) * Real.log (p : ℝ) = Real.pi / 2 := by
      field_simp [hlogp.ne']
    have him : (Complex.exp (Complex.I * ((Real.pi / (2 * Real.log (p : ℝ)) : ℝ) : ℂ) *
        (Real.log (p : ℝ) : ℂ))).im = 1 := by
      rw [show Complex.I * ((Real.pi / (2 * Real.log (p : ℝ)) : ℝ) : ℂ) * (Real.log (p : ℝ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by rw [← harg]; push_cast; ring, Complex.exp_mul_I]
      simp
    exact ⟨hlogp, hγ, him, by rw [harg, Real.cos_pi_div_two]⟩

-- ## Section 4: Exact Prime-Power `A_M` Euler Factor (with `1/p`) & Squarefree Zero-Line Separation

/-- Exact squarefree local Euler factor `F_p(s) = 1 + (p - 1) p^{-s}`. -/
noncomputable def squarefreeEulerFactor (p : ℕ) (s : ℂ) : ℂ :=
  1 + ((p - 1 : ℕ) : ℂ) * (p : ℂ) ^ (-s)

/-- Exact zero-line abscissa `σ_p = log(p - 1) / log p` of `F_p`. -/
noncomputable def sigmaP (p : ℕ) : ℝ :=
  Real.log ((p : ℝ) - 1) / Real.log (p : ℝ)

/--
**Proved:** For every prime `p`, exponent `e : ℕ`, and `β : ℝ`,
`∑_{j=0}^e φ(p^j) p^{-j β} = 1 + ((p - 1) / p) ∑_{j=1}^e p^{j (1 - β)}`.

**Intuition:** Captures the essential `1/p` factor from `φ(p^j) = (p - 1) p^{j-1}` in `A_M(β)`.
-/
@[unconditional]
theorem prime_power_AM_euler_factor (p : ℕ) (hp : p.Prime) (e : ℕ) (β : ℝ) :
    ∑ j ∈ Finset.range (e + 1), (Nat.totient (p ^ j) : ℝ) * (p : ℝ) ^ (-(j : ℝ) * β) =
      1 + (((p : ℝ) - 1) / (p : ℝ)) *
        ∑ j ∈ Finset.Icc 1 e, (p : ℝ) ^ ((j : ℝ) * (1 - β)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), mul_add]
    have hterm : (Nat.totient (p ^ (k + 1)) : ℝ) * (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * β) =
        (((p : ℝ) - 1) / (p : ℝ)) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 - β)) := by
      have htot : (Nat.totient (p ^ (k + 1)) : ℝ) = (p : ℝ) ^ k * ((p : ℝ) - 1) := by
        rw [Nat.totient_prime_pow hp (Nat.succ_pos k), Nat.succ_sub_one,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
      have hpk : (p : ℝ) ^ k = (p : ℝ) ^ ((k + 1 : ℕ) : ℝ) / (p : ℝ) := by
        rw [← Real.rpow_natCast (p : ℝ) k, Nat.cast_add, Nat.cast_one, Real.rpow_add hp_pos,
          Real.rpow_one]
        field_simp [hp_pos.ne']
      rw [htot, hpk]
      calc (p : ℝ) ^ ((k + 1 : ℕ) : ℝ) / (p : ℝ) * ((p : ℝ) - 1) * (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * β)
          = ((p : ℝ) - 1) / (p : ℝ) * ((p : ℝ) ^ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * β)) := by ring
        _ = ((p : ℝ) - 1) / (p : ℝ) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 - β)) := by
          rw [← Real.rpow_add hp_pos]; congr 2; ring
    linarith

/-- Negative control for `M = 120` (`p = 2, e = 3, β = 1`): dropping `1/p` yields `4 ≠ 5/2`. -/
theorem prime_power_AM_missing_inv_p_control :
    (∑ j ∈ Finset.range 4, (Nat.totient (2 ^ j) : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * 1) = 5 / 2) ∧
    (1 + ((2 : ℝ) - 1) * ∑ j ∈ (Finset.Icc 1 3 : Finset ℕ), (2 : ℝ) ^ ((j : ℝ) * (1 - 1)) = 4) ∧
    (5 / 2 : ℝ) ≠ 4 := by
  have hicc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  refine ⟨?_, ?_, by norm_num⟩
  · have h := prime_power_AM_euler_factor 2 Nat.prime_two 3 1
    simp only [Nat.cast_ofNat] at h
    rw [show (Finset.range 4 : Finset ℕ) = Finset.range (3 + 1) from rfl, h, hicc]; norm_num
  · rw [hicc]; norm_num

/--
**Proved:** For every prime `p` and `s : ℂ`, `squarefreeEulerFactor p s = 0` iff
`s.re = sigmaP p = log(p - 1) / log p` and `s.im = (2k + 1) π / log p` for some `k : ℤ`.

**Intuition:** Gives the exact complete zero locus of every squarefree local Euler factor of `A_M`.
-/
@[unconditional]
theorem squarefree_euler_zero_iff (p : ℕ) (hp : p.Prime) (s : ℂ) :
    squarefreeEulerFactor p s = 0 ↔
      s.re = sigmaP p ∧ ∃ k : ℤ, s.im = (2 * (k : ℝ) + 1) * Real.pi / Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith [show (1 : ℝ) < (p : ℝ) by exact_mod_cast hp.one_lt]
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogp_ne : Real.log (p : ℝ) ≠ 0 := hlogp_pos.ne'
  have hcpow : (p : ℂ) ^ (-s) = Complex.exp (-(s * (Real.log (p : ℝ) : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne_zero),
      show Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hp_pos.le]]
    congr 1; ring
  have hcast : ((p - 1 : ℕ) : ℂ) = (((p : ℝ) - 1 : ℝ) : ℂ) := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
  unfold squarefreeEulerFactor
  rw [hcpow, hcast]
  constructor
  · intro h
    have hmul : (((p : ℝ) - 1 : ℝ) : ℂ) * Complex.exp (-(s * (Real.log (p : ℝ) : ℂ))) = -1 := by
      linear_combination h
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hmul
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp1_pos,
      Complex.norm_exp, norm_neg, norm_one] at hnorm
    rw [show (-(s * (Real.log (p : ℝ) : ℂ))).re = -s.re * Real.log (p : ℝ) by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]; ring] at hnorm
    have hexp_eq : Real.exp (-s.re * Real.log (p : ℝ)) = ((p : ℝ) - 1)⁻¹ := by
      field_simp [hp1_pos.ne'] at hnorm ⊢; linarith
    have hsre : s.re = sigmaP p := by
      have hlog := congrArg Real.log hexp_eq
      rw [Real.log_exp, Real.log_inv] at hlog
      unfold sigmaP; field_simp [hlogp_ne] at hlog ⊢; linarith
    have hexp_split : Complex.exp (-(s * (Real.log (p : ℝ) : ℂ))) =
        ((((p : ℝ) - 1)⁻¹ : ℝ) : ℂ) * Complex.exp ((-(s.im * Real.log (p : ℝ)) : ℝ) * Complex.I) := by
      rw [show -(s * (Real.log (p : ℝ) : ℂ)) =
        ((-s.re * Real.log (p : ℝ) : ℝ) : ℂ) + (-(s.im * Real.log (p : ℝ)) : ℝ) * Complex.I by
          apply Complex.ext
          · simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
            ring
          · simp only [Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add], Complex.exp_add, ← Complex.ofReal_exp, hexp_eq]
    rw [hexp_split, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hp1_pos.ne',
      Complex.ofReal_one, one_mul] at hmul
    have hcos_im := congrArg Complex.re hmul
    rw [Complex.exp_mul_I] at hcos_im
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, Complex.neg_re, Complex.one_re, Complex.cos_ofReal_re,
      Complex.sin_ofReal_im, sub_zero, add_zero] at hcos_im
    rw [Real.cos_eq_neg_one_iff] at hcos_im
    obtain ⟨m, hm⟩ := hcos_im
    refine ⟨hsre, -(m + 1), ?_⟩
    push_cast; field_simp [hlogp_ne]; linarith
  · rintro ⟨hsre, k, hsim⟩
    have harg : -(s * (Real.log (p : ℝ) : ℂ)) =
        ((-Real.log ((p : ℝ) - 1) : ℝ) : ℂ) + ((-(2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
          hsre, sigmaP]
        field_simp [hlogp_ne]
      · simp only [Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
          zero_add, hsim]
        field_simp [hlogp_ne]
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hp1_pos]
    have hosc : Complex.exp (((-(2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcos : Real.cos (-(2 * (k : ℝ) + 1) * Real.pi) = -1 := by
        rw [show -(2 * (k : ℝ) + 1) * Real.pi = -((2 * (k : ℝ) + 1) * Real.pi) by ring, Real.cos_neg,
          show (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℤ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.cos_pi]
      have hsin : Real.sin (-(2 * (k : ℝ) + 1) * Real.pi) = 0 := by
        rw [show -(2 * (k : ℝ) + 1) * Real.pi = -((2 * (k : ℝ) + 1) * Real.pi) by ring, Real.sin_neg,
          show (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℤ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.sin_pi, neg_zero]
      rw [hcos, hsin]; simp
    rw [hosc, mul_neg_one, mul_neg, ← Complex.ofReal_mul, mul_inv_cancel₀ hp1_pos.ne']
    norm_num

/--
**Proved:** Across **all** primes `p`: `sigmaP 2 = 0 < 1/2`, for `p ≥ 3` we have `(p - 1)² > p`
and `1/2 < sigmaP p`, `sigmaP` is strictly increasing on `[2, ∞)` and bounded above by `1`,
`|sigmaP p - 1/2| ≥ min (1/2) (sigmaP 3 - 1/2) > 13/100` (from exact `3^63 < 2^100`), and
distinct primes have disjoint zero lines `F_p(σ_q + iγ) ≠ 0`.

**Intuition:** Every squarefree finite-`M` Euler factor stays uniformly separated from the
critical line `Re(s) = 1/2` by more than `0.13`, with mutually disjoint zero lines.
-/
@[unconditional]
theorem squarefree_zero_line_uniform_separation :
    sigmaP 2 = 0 ∧
    (∀ p : ℕ, p.Prime → 3 ≤ p → ((p : ℝ) - 1) ^ 2 > (p : ℝ) ∧ 1 / 2 < sigmaP p) ∧
    (∀ p q : ℕ, 2 ≤ p → p < q → sigmaP p < sigmaP q ∧ sigmaP q < 1) ∧
    (13 / 100 : ℝ) < min (1 / 2 : ℝ) (sigmaP 3 - 1 / 2) ∧
    (∀ p : ℕ, p.Prime →
      min (1 / 2 : ℝ) (sigmaP 3 - 1 / 2) ≤ |sigmaP p - 1 / 2| ∧
      (13 / 100 : ℝ) < |sigmaP p - 1 / 2|) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ γ : ℝ,
      squarefreeEulerFactor p ⟨sigmaP q, γ⟩ ≠ 0) := by
  have hs2 : sigmaP 2 = 0 := by unfold sigmaP; norm_num
  have hge3 : ∀ p : ℕ, p.Prime → 3 ≤ p → ((p : ℝ) - 1) ^ 2 > (p : ℝ) ∧ 1 / 2 < sigmaP p := by
    intro p _ hp3
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hsq : ((p : ℝ) - 1) ^ 2 > (p : ℝ) := by nlinarith
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hlog := Real.log_lt_log (by linarith : (0 : ℝ) < p) hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    exact ⟨hsq, by unfold sigmaP; rw [lt_div_iff₀ hlogp]; linarith⟩
  have hmono : ∀ p q : ℕ, 2 ≤ p → p < q → sigmaP p < sigmaP q ∧ sigmaP q < 1 := by
    intro p q hp hpq
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hltR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
    have hrew : ∀ n : ℕ, 2 ≤ n → sigmaP n = 1 - Real.log ((n : ℝ) / ((n : ℝ) - 1)) / Real.log (n : ℝ) := by
      intro n hn
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      unfold sigmaP; rw [Real.log_div (by linarith) (by linarith)]; field_simp [hln]; ring
    have hq_ge2 : 2 ≤ q := by omega
    have hrat_lt : (q : ℝ) / ((q : ℝ) - 1) < (p : ℝ) / ((p : ℝ) - 1) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hlog_rat_pos : 0 < Real.log ((q : ℝ) / ((q : ℝ) - 1)) :=
      Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
    have hlog_rat_lt : Real.log ((q : ℝ) / ((q : ℝ) - 1)) < Real.log ((p : ℝ) / ((p : ℝ) - 1)) :=
      Real.log_lt_log (div_pos (by linarith) (by linarith)) hrat_lt
    have hfrac_lt : Real.log ((q : ℝ) / ((q : ℝ) - 1)) / Real.log (q : ℝ) <
        Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log (p : ℝ) :=
      calc Real.log ((q : ℝ) / ((q : ℝ) - 1)) / Real.log (q : ℝ)
          < Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log (q : ℝ) :=
            div_lt_div_of_pos_right hlog_rat_lt hlogq
        _ < Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log (p : ℝ) :=
            div_lt_div_of_pos_left (lt_trans hlog_rat_pos hlog_rat_lt) hlogp
              (Real.log_lt_log (by linarith) hltR)
    exact ⟨by rw [hrew p hp, hrew q hq_ge2]; linarith,
           by rw [hrew q hq_ge2]; linarith [div_pos hlog_rat_pos hlogq]⟩
  have hsig3_lb : (13 / 100 : ℝ) < sigmaP 3 - 1 / 2 := by
    have h1 : (3 : ℝ) ^ 21 < (122 / 100 : ℝ) * (2 : ℝ) ^ 33 := by norm_num
    have h3 : (122 / 100 : ℝ) ^ 3 < 2 := by norm_num
    have hl1 := Real.log_lt_log (by norm_num : (0 : ℝ) < (3 : ℝ) ^ 21) h1
    have hl3 := Real.log_lt_log (by norm_num : (0 : ℝ) < (122 / 100 : ℝ) ^ 3) h3
    rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hl1
    rw [Real.log_pow] at hl3
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have hcomb : 63 * Real.log (3 : ℝ) < 100 * Real.log (2 : ℝ) := by
      norm_num at hl1 hl3; linarith
    have hdiv : (63 / 100 : ℝ) < Real.log 2 / Real.log 3 := by
      rw [div_lt_div_iff₀ (by norm_num) hlog3]; linarith
    unfold sigmaP; norm_num; linarith
  have hmin_gt : (13 / 100 : ℝ) < min (1 / 2 : ℝ) (sigmaP 3 - 1 / 2) :=
    lt_min (by norm_num) hsig3_lb
  have hsep : ∀ p : ℕ, p.Prime →
      min (1 / 2 : ℝ) (sigmaP 3 - 1 / 2) ≤ |sigmaP p - 1 / 2| ∧
      (13 / 100 : ℝ) < |sigmaP p - 1 / 2| := by
    intro p hp
    have hle : min (1 / 2 : ℝ) (sigmaP 3 - 1 / 2) ≤ |sigmaP p - 1 / 2| := by
      by_cases h2 : p = 2
      · subst h2; rw [hs2]; norm_num
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have h3le : sigmaP 3 ≤ sigmaP p :=
          (eq_or_lt_of_le hp3).elim (fun h => h ▸ le_rfl) (fun h => (hmono 3 p (by omega) h).1.le)
        rw [abs_of_pos (by linarith [(hge3 p hp hp3).2])]
        exact le_trans (min_le_right _ _) (by linarith)
    exact ⟨hle, lt_of_lt_of_le hmin_gt hle⟩
  have hnoncoinc : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ γ : ℝ,
      squarefreeEulerFactor p ⟨sigmaP q, γ⟩ ≠ 0 := fun p q hp hq hne γ hz => by
    have hsre : sigmaP q = sigmaP p := ((squarefree_euler_zero_iff p hp _).mp hz).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(hmono p q hp.two_le hlt).1]
    · linarith [(hmono q p hq.two_le hgt).1]
  exact ⟨hs2, hge3, hmono, hmin_gt, hsep, hnoncoinc⟩

-- ## Section 5: Master Theorem

/--
**Proved:** Packages all four unconditional (`@[unconditional]`, `𝒱 = ∅`) pillars under the
strict GRH firewall: (1) `5×5` Vandermonde (`det = 11520`), log-Vandermonde positivity,
multi-prime probe matrix (`det = -5`, exact inverse, `rank = 5`), and blind-kernel controls;
(2) Gaussian/tent Weil positivity vs. off-line negativity, rank-2 Hermitian indefiniteness, and
on-line pair PSD; (3) single-place Blaschke upper-triangularity, diagonal `(-r^k)^m`,
purely real geometric spectrum (`Im = 0`), flat-clock limit, and prime-frequency contrast; and
(4) exact prime-power `A_M` Euler factor (with `1/p` and `M = 120` control) and uniform squarefree
zero-line separation `|σ_p - 1/2| > 13/100` across all primes.

**Intuition:** Exports the complete kernel-checked multi-prime freeing, off-line Weil detector,
and single-place transfer-operator obstruction suite.
-/
@[unconditional]
theorem grh_multiprime_freeing_and_single_place_transfer_obstruction_master :
    (vandermondeV.det = 11520 ∧ vandermondeV.det ≠ 0 ∧
      Function.Injective (vandermondeV.map (Int.cast : ℤ → ℚ)).mulVec ∧
      0 < logVandermondeL.det ∧
      ((Matrix.vandermonde nValsDrop10).transpose).det = 0 ∧
      wDrop10 ≠ 0 ∧ ((Matrix.vandermonde nValsDrop10).transpose).mulVec wDrop10 = 0) ∧
    (probeP.det = -5 ∧ probePQ.det = -5 ∧ probePQ.det ≠ 0 ∧
      probePQ * probePQInv = 1 ∧ probePQInv * probePQ = 1 ∧
      Function.Bijective probePQ.mulVec ∧
      Module.finrank ℚ (LinearMap.range probePQ.mulVecLin) = 5) ∧
    ((wP2 ≠ 0 ∧ dotProduct (probeP 0) wP2 = 0 ∧ dotProduct (probeP 2) wP2 = 0) ∧
      (wP3 ≠ 0 ∧ dotProduct (probeP 0) wP3 = 0 ∧ dotProduct (probeP 1) wP3 = 0) ∧
      (wMod5 ≠ 0 ∧ dotProduct (probeP 0) wMod5 = 0 ∧ dotProduct (probeP 3) wMod5 = 0 ∧
        dotProduct (probeP 4) wMod5 = 0 ∧ dotProduct (![0, 0, -1, 0, 0] : Fin 5 → ℤ) wMod5 = 0) ∧
      (wRealQuad ≠ 0 ∧ dotProduct (probeP 0) wRealQuad = 0 ∧ dotProduct (probeP 1) wRealQuad = 0 ∧
        dotProduct (probeP 2) wRealQuad = 0 ∧ dotProduct (probeP 3) wRealQuad = 0 ∧
        dotProduct (probeP 4) wRealQuad = -5) ∧
      (wP2Ind ≠ 0 ∧ dotProduct (![1, 0, 1, 0, 0] : Fin 5 → ℤ) wP2Ind = 0) ∧
      (2 * (|(1 / 4 : ℚ)| + |(1 / 4 : ℚ)|) ≤ 1 ∧
        ∀ d4 d6 : ℚ, 2 * (|d4| + |d6|) ≤ 0 → d4 = 0 ∧ d6 = 0)) ∧
    ((∀ (c γ : ℝ), 0 < c → (gaussH c (γ : ℂ)).re = Real.exp (-c * γ ^ 2) ∧
        0 < (gaussH c (γ : ℂ)).re ∧ 0 < 4 * (gaussH c (γ : ℂ)).re) ∧
      (∀ (γ δ : ℝ), γ ≠ 0 → δ ≠ 0 →
        let c := Real.pi / (2 * |γ * δ|)
        0 < c ∧ 4 * (gaussH c ⟨γ, δ⟩).re = -4 * Real.exp (-c * (γ ^ 2 - δ ^ 2)) ∧
        4 * (gaussH c ⟨γ, δ⟩).re < 0)) ∧
    ((∀ (T γ : ℝ), 0 < T → 0 ≤ (tentH T (γ : ℂ)).re ∧ (tentH T (γ : ℂ)).im = 0) ∧
      (0 < (6 * Real.log 2 : ℝ) ∧ 4 * (tentH 1 ⟨Real.pi / 2, 6 * Real.log 2⟩).re < 0)) ∧
    (∀ a b : ℝ, (rank2Sym a b).IsHermitian ∧ (rank2Sym a b).det = a ^ 2 - b ^ 2 ∧
      (0 ≤ a → a < |b| → (rank2Sym a b).det < 0 ∧ a - |b| < 0 ∧
        (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (rank2Sym a b).mulVec v = (a - |b|) • v ∧
          dotProduct v ((rank2Sym a b).mulVec v) < 0) ∧ ¬ (rank2Sym a b).PosSemidef) ∧
      (|b| ≤ a → 0 ≤ (rank2Sym a b).det ∧ (rank2Sym a b).PosSemidef)) ∧
    (∀ {k N : ℕ} (hk : 1 ≤ k) (r : ℝ),
      (blaschkeMatrix k hk r N).BlockTriangular id ∧
      (∀ m : Fin (N + 1), blaschkeMatrix k hk r N m m = (-(r ^ k)) ^ (m : ℕ)) ∧
      (blaschkeMatrix k hk r N).charpoly = ∏ m : Fin (N + 1), (X - C ((-(r ^ k)) ^ (m : ℕ))) ∧
      (∀ μ : ℂ, ((blaschkeMatrix k hk r N).map (Complex.ofReal : ℝ → ℂ)).charpoly.eval μ = 0 →
        ∃ m : Fin (N + 1), μ = (((-(r ^ k)) ^ (m : ℕ) : ℝ) : ℂ) ∧ μ.im = 0 ∧ ‖μ‖ = |r| ^ (k * (m : ℕ))) ∧
      (r = 0 → (blaschkeMatrix k hk r N).charpoly = X ^ N * (X - 1))) ∧
    (∀ p : ℕ, p.Prime → ∀ e : ℕ, ∀ β : ℝ,
      ∑ j ∈ Finset.range (e + 1), (Nat.totient (p ^ j) : ℝ) * (p : ℝ) ^ (-(j : ℝ) * β) =
        1 + (((p : ℝ) - 1) / (p : ℝ)) * ∑ j ∈ Finset.Icc 1 e, (p : ℝ) ^ ((j : ℝ) * (1 - β))) ∧
    (sigmaP 2 = 0 ∧
      (∀ p : ℕ, p.Prime → 3 ≤ p → ((p : ℝ) - 1) ^ 2 > (p : ℝ) ∧ 1 / 2 < sigmaP p) ∧
      (∀ p q : ℕ, 2 ≤ p → p < q → sigmaP p < sigmaP q ∧ sigmaP q < 1) ∧
      (13 / 100 : ℝ) < min (1 / 2 : ℝ) (sigmaP 3 - 1 / 2) ∧
      (∀ p : ℕ, p.Prime →
        min (1 / 2 : ℝ) (sigmaP 3 - 1 / 2) ≤ |sigmaP p - 1 / 2| ∧
        (13 / 100 : ℝ) < |sigmaP p - 1 / 2|) ∧
      (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ γ : ℝ,
        squarefreeEulerFactor p ⟨sigmaP q, γ⟩ ≠ 0)) := by
  refine ⟨vandermonde_exact_and_log_pos, probeP_full_rank_and_inverse,
    probe_blind_kernel_negative_controls,
    ⟨gauss_weil_online_pos_vs_offline_neg.1, gauss_weil_online_pos_vs_offline_neg.2.2⟩,
    tent_weil_online_nonneg_and_offline_witness, rank2_hermitian_negative_eigenvalue,
    fun {k N} hk r => ?_, prime_power_AM_euler_factor, squarefree_zero_line_uniform_separation⟩
  obtain ⟨hup, hdg⟩ := blaschkeMatrix_upper_and_diag (N := N) hk r
  obtain ⟨hcp, heig, hflat, _⟩ := single_place_blaschke_real_geometric_spectrum hk r
    (blaschkeMatrix k hk r N) hup hdg
  exact ⟨hup, hdg, hcp, heig, hflat⟩

end UniversalRelativityCert.Frontiers.GRH.MultiPrimeFreeingAndSinglePlaceTransferObstructionGRH
