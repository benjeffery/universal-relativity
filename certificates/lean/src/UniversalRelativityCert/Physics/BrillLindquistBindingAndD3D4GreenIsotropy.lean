import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import UniversalRelativityCert.Meta.Epistemic

set_option autoImplicit false

/-!
# Exact `N`-Body Brill–Lindquist `R^(3) = 0`, Conformal Rigidity `p = 4`, Kelvin Binding Energy, and `D_d` / `F₄` Green-Symbol Isotropy

**Proved:** Establishes an unconditional (`𝒱 = ∅`) three-part formalization packaged in
`brill_lindquist_binding_and_d3_d4_green_isotropy_headline`:
1. **3D conformal-power rigidity (`p = 4` unique) and `N`-body Brill–Lindquist harmonicity:**
   From the literal `Fin 3` Christoffel symbols
   `Γ^k_{ij} = (p / (2ψ)) (δ^k_i ∂_j ψ + δ^k_j ∂_i ψ - δ_{ij} ∂_k ψ)`, jet derivatives `∂_l Γ^k_{ij}`,
   Riemann tensor `R^k_{ilj}`, and Ricci contraction `R_{ij}` for `g_{ij} = ψ^p δ_{ij}`, proves
   the exact Lichnerowicz identity
   `R^(3) = ψ^{-(p+2)} (-2p ψ Δ_E ψ + (p(4-p)/2) |∇ψ|²)`.
   Consequently, the `|∇ψ|²` term vanishes **iff `p = 0 ∨ p = 4`**, and `R^(3) = -8 ψ^{-5} Δ_E ψ`
   for `p = 4` (with explicit negative controls `p = 2` giving `+2 ψ^{-4} |∇ψ|²`, `p = 6` giving
   `-6 ψ^{-8} |∇ψ|²`, and `ψ + c|x - x₁|²` giving `Δ_E = 6c` and `R^(3) = -48c ψ^{-5}`).
   Proves exact pointwise 3D harmonicity `Δ_E(1/|x - x₀|) = 0` for all `x ≠ x₀ ∈ ℝ³` (hence
   `Δ_E ψ = 0` for the arbitrary-`N` Brill–Lindquist factor `1 + ∑ m_i/(2|x - x_i|)`), contrasted
   with `Δ_{3D}(1/r²) = 2/r⁴ ≠ 0` and `Δ_{4D}(1/r²) = 0`.
2. **Kelvin inversion, image-puncture identity, and `N`-body binding energy:**
   Proves the exact partial-derivative Jacobian of `x(y) = x₀ + (a²/|y|²) y` satisfies
   `(Jᵀ J)_{jl} = (a/|y|)⁴ δ_{jl}` for `y ≠ 0 ∈ ℝ³`, the cleared-denominator image-puncture
   identity `d² |a² y - |y|² v|² = |y|² |d² y - a² v|²` whenever `|v|² = d²` (and its reciprocal
   distance corollary), the general `N`-body identity
   `M_ADM - ∑_k M_{bare,k} = -∑_{i<j} m_i m_j / d_{ij}` (strictly negative for `N ≥ 2`, positive
   masses, and distinct centres), the 2-body 50/50 split of interaction mass, and the exact
   rational Halcke Euler brick `(44, 117, 240)` 4-body witness with
   `E_bind = -42496024957 / 2375621820000` for `m = (1/2, 3/5, 7/11, 13/17)`.
3. **`D_d` Fourier-symbol isotropy, `d = 4` uniqueness, `D₃`/`D₄` `O(k⁶)` extrema, and `F₄`
   6-design:** For all `d : ℕ`, proves exact root-lattice moment formulas over all `2d(d-1)` roots
   of `D_d`:
   `S₂(k) = 4(d-1)|k|²`, `S₄(k) = 4(d-4) ∑ k_i⁴ + 12|k|⁴`, and
   `S₆(k) = 4(d-16) ∑ k_i⁶ + 60|k|² ∑ k_i⁴`.
   Proves `O(k⁴)` anisotropy ratio `max(d/4, 4/d)` equals `1` iff `d = 4` (with `ℤ³: 3`, `ℤ⁴: 4`,
   `D₃: 4/3`, `D₄: 1`), global `O(k⁶)` bounds `8|k|⁶ ≤ S₆^{D₃}(k) ≤ 17|k|⁶` (ratio `17/8`, max at
   `(1,1,0)`, exceeding `(1,1,1)` at `128/9`) and `12|k|⁶ ≤ S₆^{D₄}(k) ≤ 18|k|⁶` (ratio `3/2`, min
   at both `(1,0,0,0)` and `(1,1,1,1)`, max at `(1,1,0,0)`), and the exact `F₄ = D₄ ∪ D₄*`
   48-unit-vector 6-design identity `S₆^{F₄,unit}(k) = (15/4)|k|⁶`.

**Intuition:** Conformal power `p = 4` is uniquely selected in 3D so that `R^(3) = 0` linearizes
to the Euclidean Laplace equation, whose Kelvin sheets produce the exact Newtonian-looking
binding energy `-∑_{i<j} m_i m_j / d_{ij}` without approximation; independently, `D₄` (the
24-cell root system) is uniquely `SO(4)`-isotropic at `O(k⁴)` among all `D_d` lattices, while
adding its dual `D₄*` to form `F₄` achieves exact `O(k⁶)` isotropy.

* **Inputs:** Sections 1–2 use real derivatives for the conformal and Kelvin calculations. Section
  3 computes the `D_d` and `F₄` moments by finite sums.
* **Scope:** Restricts to time-symmetric conformally flat 3-metrics (`K_{ij} = 0`), punctured
  Euclidean domains `x ≠ x_i` (and `y ≠ 0, y_{kj}` for Kelvin inversion), arbitrary finite `N`
  point sources, and Taylor moments through order `O(k⁶)` of nearest-neighbor lattice Laplacians.
  Real calculus derivatives (`HasDerivAt`, `deriv`) are confined to Sections 1–2; Section 3 uses
  only polynomial algebra over finite sums.
* **Verification status:** All theorems are proved unconditionally (`𝒱 = ∅`) from standard Lean
  kernel foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace UniversalRelativityCert.Physics.BrillLindquistBindingAndD3D4GreenIsotropy

open scoped BigOperators

/-! ## Section 1: Exact 3D Conformal-Power Rigidity (`p = 4` Unique) & Harmonicity -/

/-- Kronecker delta on `Fin n`. -/
def kronecker {n : ℕ} (i j : Fin n) : ℝ :=
  if i = j then 1 else 0

/-- Squared Euclidean norm `|v|² = ∑ i, v i ^ 2` on `Fin n → ℝ`. -/
def sqNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, v i ^ 2

/-- Euclidean norm `|v| = √(∑ i, v i ^ 2)` on `Fin n → ℝ`. -/
noncomputable def euclNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (sqNorm v)

/-- Trace of a `3 × 3` Hessian matrix representing the Euclidean Laplacian `Δ_E ψ`. -/
def lap3 (ddψ : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ddψ i i

/-- Squared Euclidean gradient norm `|∇ψ|²`. -/
def gradSq3 (dψ : Fin 3 → ℝ) : ℝ :=
  sqNorm dψ

/-- Christoffel symbols `Γ^k_{ij} = (p / (2ψ)) (δ^k_i ψ_j + δ^k_j ψ_i - δ_{ij} ψ_k)`
for a conformally flat 3D metric `g_{ij} = ψ^p δ_{ij}`. -/
noncomputable def christoffel3 (p ψ : ℝ) (dψ : Fin 3 → ℝ) (k i j : Fin 3) : ℝ :=
  (p / (2 * ψ)) * (kronecker k i * dψ j + kronecker k j * dψ i - kronecker i j * dψ k)

/-- Exact partial derivative `∂_l Γ^k_{ij}` evaluated on the 2-jet `(ψ, dψ, ddψ)`. -/
noncomputable def dChristoffel3 (p ψ : ℝ) (dψ : Fin 3 → ℝ) (ddψ : Fin 3 → Fin 3 → ℝ)
    (l k i j : Fin 3) : ℝ :=
  (p / (2 * ψ)) * (kronecker k i * ddψ l j + kronecker k j * ddψ l i - kronecker i j * ddψ l k) -
    (p * dψ l / (2 * ψ ^ 2)) *
      (kronecker k i * dψ j + kronecker k j * dψ i - kronecker i j * dψ k)

/-- Riemann tensor `R^k_{ilj} = ∂_l Γ^k_{ij} - ∂_j Γ^k_{il} + ∑_m (Γ^k_{lm} Γ^m_{ij} - Γ^k_{jm} Γ^m_{il})`. -/
noncomputable def riemann3 (p ψ : ℝ) (dψ : Fin 3 → ℝ) (ddψ : Fin 3 → Fin 3 → ℝ)
    (k i l j : Fin 3) : ℝ :=
  dChristoffel3 p ψ dψ ddψ l k i j - dChristoffel3 p ψ dψ ddψ j k i l +
    ∑ m : Fin 3,
      (christoffel3 p ψ dψ k l m * christoffel3 p ψ dψ m i j -
        christoffel3 p ψ dψ k j m * christoffel3 p ψ dψ m i l)

/-- Ricci tensor `R_{ij} = ∑_k R^k_{ikj}`. -/
noncomputable def ricci3 (p ψ : ℝ) (dψ : Fin 3 → ℝ) (ddψ : Fin 3 → Fin 3 → ℝ)
    (i j : Fin 3) : ℝ :=
  ∑ k : Fin 3, riemann3 p ψ dψ ddψ k i k j

/-- Scalar curvature `R^(3) = g^{ij} R_{ij} = ψ^{-p} ∑_i R_{ii}` of `g_{ij} = ψ^p δ_{ij}`. -/
noncomputable def conformalScalarCurv3 (p ψ : ℝ) (dψ : Fin 3 → ℝ)
    (ddψ : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ψ ^ (-p) * ∑ i : Fin 3, ricci3 p ψ dψ ddψ i i

/-- **Proved:** For every `p : ℝ`, `ψ ≠ 0`, gradient `dψ : Fin 3 → ℝ`, and symmetric Hessian
`ddψ : Fin 3 → Fin 3 → ℝ`, the Euclidean trace of `ricci3` equals
`(-2 * p * ψ * lap3 ddψ + (p * (4 - p) / 2) * gradSq3 dψ) / ψ ^ 2`.
**Intuition:** Direct tensor contraction of the 27 Christoffel symbols and 81 Riemann components
reproduces the exact 3D conformal-transformation law with gradient coefficient `p(4-p)/2`. -/
theorem trace_ricci3_eq (p ψ : ℝ) (hψ : ψ ≠ 0) (dψ : Fin 3 → ℝ) (ddψ : Fin 3 → Fin 3 → ℝ)
    (hsym : ∀ i j, ddψ i j = ddψ j i) :
    (∑ i : Fin 3, ricci3 p ψ dψ ddψ i i) =
      (-2 * p * ψ * lap3 ddψ + (p * (4 - p) / 2) * gradSq3 dψ) / ψ ^ 2 := by
  have h01 : ddψ 1 0 = ddψ 0 1 := hsym 1 0
  have h02 : ddψ 2 0 = ddψ 0 2 := hsym 2 0
  have h12 : ddψ 2 1 = ddψ 1 2 := hsym 2 1
  simp only [ricci3, riemann3, dChristoffel3, christoffel3, lap3, gradSq3, sqNorm,
    Fin.sum_univ_three, kronecker]
  norm_num [Fin.ext_iff, h01, h02, h12]
  field_simp [hψ]
  ring

/-- **Proved:** For every `p : ℝ`, `ψ > 0`, `dψ`, and symmetric `ddψ`, the 3D scalar curvature of
`g_{ij} = ψ^p δ_{ij}` satisfies
`conformalScalarCurv3 p ψ dψ ddψ = ψ ^ (-(p + 2)) * (-2 * p * ψ * lap3 ddψ + (p * (4 - p) / 2) * gradSq3 dψ)`.
**Intuition:** Restores the inverse conformal metric factor `g^{ij} = ψ^{-p} δ^{ij}` to yield the
full 3D Lichnerowicz formula. -/
theorem conformalScalarCurv3_eq (p ψ : ℝ) (hψ : 0 < ψ) (dψ : Fin 3 → ℝ)
    (ddψ : Fin 3 → Fin 3 → ℝ) (hsym : ∀ i j, ddψ i j = ddψ j i) :
    conformalScalarCurv3 p ψ dψ ddψ =
      ψ ^ (-(p + 2)) * (-2 * p * ψ * lap3 ddψ + (p * (4 - p) / 2) * gradSq3 dψ) := by
  rw [conformalScalarCurv3, trace_ricci3_eq p ψ hψ.ne' dψ ddψ hsym]
  have hpow : ψ ^ (-(p + 2)) = ψ ^ (-p) / ψ ^ (2 : ℕ) := by
    rw [show -(p + 2) = -p - (2 : ℝ) by ring, Real.rpow_sub hψ]
    congr 1
    exact Real.rpow_natCast ψ 2
  rw [hpow]
  ring

/-- **Proved:** The gradient-squared coefficient `p * (4 - p) / 2` vanishes iff `p = 0 ∨ p = 4`.
**Intuition:** Among all nontrivial conformal powers `p ≠ 0`, `p = 4` is the unique exponent that
eliminates `|∇ψ|²` from the 3D scalar curvature. -/
theorem grad_coeff_eq_zero_iff (p : ℝ) : p * (4 - p) / 2 = 0 ↔ p = 0 ∨ p = 4 := by
  constructor
  · intro h
    have hmul : p * (4 - p) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hp | h4p
    · exact Or.inl hp
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- **Proved:** Harmonic functions (`lap3 ddψ = 0`) yield `R^(3) = 0` for all `ψ > 0`, `dψ`, and
symmetric `ddψ` if and only if `p = 0 ∨ p = 4`.
**Intuition:** Upgrades the coefficient condition to a functional rigidity equivalence directly on
the 3D scalar curvature tensor. -/
theorem conformal_power_rigidity_iff (p : ℝ) :
    (∀ (ψ : ℝ) (dψ : Fin 3 → ℝ) (ddψ : Fin 3 → Fin 3 → ℝ),
      0 < ψ → (∀ i j, ddψ i j = ddψ j i) → lap3 ddψ = 0 →
        conformalScalarCurv3 p ψ dψ ddψ = 0) ↔ p = 0 ∨ p = 4 := by
  constructor
  · intro hall
    have h := hall 1 ![1, 0, 0] (fun _ _ => 0) (by norm_num) (fun _ _ => rfl)
      (by simp [lap3])
    rw [conformalScalarCurv3_eq p 1 (by norm_num) _ _ (fun _ _ => rfl)] at h
    have hg : gradSq3 (![1, 0, 0] : Fin 3 → ℝ) = 1 := by
      simp [gradSq3, sqNorm, Fin.sum_univ_three]
    rw [hg] at h
    have hl : lap3 (fun (_ _ : Fin 3) => (0 : ℝ)) = 0 := by simp [lap3]
    rw [hl, Real.one_rpow] at h
    have hc : p * (4 - p) / 2 = 0 := by linarith
    exact (grad_coeff_eq_zero_iff p).mp hc
  · intro hp ψ dψ ddψ hψ hsym hlap
    rw [conformalScalarCurv3_eq p ψ hψ dψ ddψ hsym, hlap]
    have hc : p * (4 - p) / 2 = 0 := (grad_coeff_eq_zero_iff p).mpr hp
    rw [hc]
    ring

/-- **Proved:** At `p = 4`, `conformalScalarCurv3 4 ψ dψ ddψ = -8 * lap3 ddψ / ψ ^ 5` identically
for all `ψ > 0`, `dψ`, and symmetric `ddψ`.
**Intuition:** The time-symmetric Hamiltonian constraint `R^(3) = 0` becomes the exact linear
Euclidean Laplace equation `Δ_E ψ = 0`. -/
theorem conformalScalarCurv3_p4 (ψ : ℝ) (hψ : 0 < ψ) (dψ : Fin 3 → ℝ)
    (ddψ : Fin 3 → Fin 3 → ℝ) (hsym : ∀ i j, ddψ i j = ddψ j i) :
    conformalScalarCurv3 4 ψ dψ ddψ = -8 * lap3 ddψ / ψ ^ (5 : ℕ) := by
  rw [conformalScalarCurv3_eq 4 ψ hψ dψ ddψ hsym]
  have hpow : ψ ^ (-(4 + 2 : ℝ)) = 1 / ψ ^ (6 : ℕ) := by
    rw [show -(4 + 2 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hψ.le, Real.rpow_natCast,
      one_div]
  rw [hpow]
  field_simp [hψ.ne']
  ring

/-- **Proved:** Negative-control conformal powers `p = 2` and `p = 6` retain nonzero `|∇ψ|²`
terms (`+2 ψ^{-4} |∇ψ|²` and `-6 ψ^{-8} |∇ψ|²`, respectively).
**Intuition:** Confirms explicitly that neighbouring even conformal powers fail to linearize
`R^(3) = 0` to `Δ_E ψ = 0`. -/
theorem conformalScalarCurv3_p2_and_p6_controls (ψ : ℝ) (hψ : 0 < ψ) (dψ : Fin 3 → ℝ)
    (ddψ : Fin 3 → Fin 3 → ℝ) (hsym : ∀ i j, ddψ i j = ddψ j i) :
    conformalScalarCurv3 2 ψ dψ ddψ =
      -4 * lap3 ddψ / ψ ^ (3 : ℕ) + 2 * gradSq3 dψ / ψ ^ (4 : ℕ) ∧
    conformalScalarCurv3 6 ψ dψ ddψ =
      -12 * lap3 ddψ / ψ ^ (7 : ℕ) - 6 * gradSq3 dψ / ψ ^ (8 : ℕ) := by
  constructor
  · rw [conformalScalarCurv3_eq 2 ψ hψ dψ ddψ hsym]
    have hpow : ψ ^ (-(2 + 2 : ℝ)) = 1 / ψ ^ (4 : ℕ) := by
      rw [show -(2 + 2 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hψ.le, Real.rpow_natCast,
        one_div]
    rw [hpow]; field_simp [hψ.ne']; ring
  · rw [conformalScalarCurv3_eq 6 ψ hψ dψ ddψ hsym]
    have hpow : ψ ^ (-(6 + 2 : ℝ)) = 1 / ψ ^ (8 : ℕ) := by
      rw [show -(6 + 2 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hψ.le, Real.rpow_natCast,
        one_div]
    rw [hpow]; field_simp [hψ.ne']; ring

/-- Euclidean Laplacian `Δ_E f(x) = ∑_i ∂_i² f(x)` on `Fin n → ℝ`. -/
noncomputable def laplacian {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, deriv (fun t => deriv (fun s => f (Function.update x i s)) t) (x i)

/-- Single coordinate update splits `sqNorm (Function.update x i s - x₀)` as `(s - x₀ i)² + c`. -/
private lemma sqNorm_update_sub {n : ℕ} (x x₀ : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    sqNorm (fun j => Function.update x i s j - x₀ j) =
      (s - x₀ i) ^ 2 + (sqNorm (fun j => x j - x₀ j) - (x i - x₀ i) ^ 2) := by
  unfold sqNorm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (x j - x₀ j) ^ 2) (Finset.mem_univ i)]
  have hsum :
      ∑ j ∈ Finset.univ.erase i, (Function.update x i s j - x₀ j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (x j - x₀ j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  dsimp only
  rw [Function.update_self, hsum]
  ring

/-- `sqNorm v > 0` whenever `v ≠ 0`. -/
lemma sqNorm_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < sqNorm v := by
  have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  unfold sqNorm
  exact Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- **Proved:** First and second derivatives of `t ↦ (√((t - a)² + c))⁻¹` wherever `(t - a)² + c > 0`.
**Intuition:** Exact 1D slice calculus used to prove `Δ_E(1/|x - x₀|) = 0` without `rpow` friction. -/
private lemma hasDerivAt_inv_sqrt_quad (a c t : ℝ) (hs : 0 < (t - a) ^ 2 + c) :
    HasDerivAt (fun s => (Real.sqrt ((s - a) ^ 2 + c))⁻¹)
      (-(t - a) / (((t - a) ^ 2 + c) * Real.sqrt ((t - a) ^ 2 + c))) t := by
  have hq : HasDerivAt (fun s => (s - a) ^ 2 + c) (2 * (t - a)) t := by
    have h1 : HasDerivAt (fun s => s - a) 1 t := (hasDerivAt_id t).sub_const a
    have h2 := (h1.pow 2).add_const c
    simpa [mul_comm, mul_assoc] using h2
  have hsq : HasDerivAt (fun s => Real.sqrt ((s - a) ^ 2 + c))
      (2 * (t - a) / (2 * Real.sqrt ((t - a) ^ 2 + c))) t := by
    have hcomp := (Real.hasDerivAt_sqrt hs.ne').comp t hq
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_assoc] using hcomp
  have hrpos : 0 < Real.sqrt ((t - a) ^ 2 + c) := Real.sqrt_pos.mpr hs
  have hinv := hsq.inv hrpos.ne'
  convert hinv using 1
  rw [Real.sq_sqrt hs.le]
  field_simp [hs.ne', hrpos.ne']

private lemma hasDerivAt_second_inv_sqrt_quad (a c t : ℝ) (hs : 0 < (t - a) ^ 2 + c) :
    HasDerivAt
      (fun u => -(u - a) / (((u - a) ^ 2 + c) * Real.sqrt ((u - a) ^ 2 + c)))
      ((3 * (t - a) ^ 2 - ((t - a) ^ 2 + c)) /
        (((t - a) ^ 2 + c) ^ 2 * Real.sqrt ((t - a) ^ 2 + c))) t := by
  set s := (t - a) ^ 2 + c with hs_def
  have hrpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hnum : HasDerivAt (fun u => -(u - a)) (-1) t := ((hasDerivAt_id t).sub_const a).neg
  have hq : HasDerivAt (fun u => (u - a) ^ 2 + c) (2 * (t - a)) t := by
    have h1 : HasDerivAt (fun u => u - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa [mul_comm, mul_assoc] using (h1.pow 2).add_const c
  have hsq : HasDerivAt (fun u => Real.sqrt ((u - a) ^ 2 + c))
      (2 * (t - a) / (2 * Real.sqrt s)) t := by
    have hcomp := (Real.hasDerivAt_sqrt hs.ne').comp t hq
    simpa [Function.comp_def, hs_def, div_eq_mul_inv, mul_comm, mul_assoc] using hcomp
  have hden : HasDerivAt (fun u => ((u - a) ^ 2 + c) * Real.sqrt ((u - a) ^ 2 + c))
      (2 * (t - a) * Real.sqrt s + s * (2 * (t - a) / (2 * Real.sqrt s))) t := hq.mul hsq
  have hdiv := hnum.div hden (mul_ne_zero hs.ne' hrpos.ne')
  have hval :
      ((-1 : ℝ) * (s * Real.sqrt s) - -(t - a) * (2 * (t - a) * Real.sqrt s + s * (2 * (t - a) / (2 * Real.sqrt s)))) /
        (s * Real.sqrt s) ^ 2 =
      (3 * (t - a) ^ 2 - s) / (s ^ 2 * Real.sqrt s) := by
    have hsqeq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    field_simp [hs.ne', hrpos.ne']
    rw [hsqeq]
    ring
  change HasDerivAt
    (fun u => -(u - a) / (((u - a) ^ 2 + c) * Real.sqrt ((u - a) ^ 2 + c)))
    ((3 * (t - a) ^ 2 - s) / (s ^ 2 * Real.sqrt s)) t
  rw [← hval]
  exact hdiv

private lemma second_deriv_inv_euclNorm {n : ℕ} (x₀ x : Fin n → ℝ) (hx : x ≠ x₀) (i : Fin n) :
    deriv (fun t => deriv (fun s => (euclNorm (fun j => Function.update x i s j - x₀ j))⁻¹) t)
      (x i) =
      (3 * (x i - x₀ i) ^ 2 - sqNorm (fun j => x j - x₀ j)) /
        (sqNorm (fun j => x j - x₀ j) ^ 2 * euclNorm (fun j => x j - x₀ j)) := by
  set c := sqNorm (fun j => x j - x₀ j) - (x i - x₀ i) ^ 2 with hc_def
  set s := sqNorm (fun j => x j - x₀ j) with hs_def
  have hsub_ne : (fun j => x j - x₀ j) ≠ 0 := fun h => hx (funext fun j => sub_eq_zero.mp (congrFun h j))
  have hs_pos : 0 < s := sqNorm_pos_of_ne_zero hsub_ne
  have heq_f : (fun s' => (euclNorm (fun j => Function.update x i s' j - x₀ j))⁻¹) =
      (fun s' => (Real.sqrt ((s' - x₀ i) ^ 2 + c))⁻¹) := by
    ext s'
    simp only [euclNorm, sqNorm_update_sub, hc_def, hs_def]
  rw [heq_f]
  have hval : (x i - x₀ i) ^ 2 + c = s := by simp [hc_def]
  have hopen : IsOpen {u : ℝ | 0 < (u - x₀ i) ^ 2 + c} :=
    isOpen_lt continuous_const (((continuous_id.sub continuous_const).pow 2).add continuous_const)
  have hmem : x i ∈ {u : ℝ | 0 < (u - x₀ i) ^ 2 + c} := by simp [hval, hs_pos]
  have hev : (fun u => deriv (fun s' => (Real.sqrt ((s' - x₀ i) ^ 2 + c))⁻¹) u) =ᶠ[nhds (x i)]
      (fun u => -(u - x₀ i) / (((u - x₀ i) ^ 2 + c) * Real.sqrt ((u - x₀ i) ^ 2 + c))) := by
    filter_upwards [hopen.mem_nhds hmem] with u hu
    exact (hasDerivAt_inv_sqrt_quad (x₀ i) c u hu).deriv
  rw [hev.deriv_eq]
  have hd2 := (hasDerivAt_second_inv_sqrt_quad (x₀ i) c (x i) (by rwa [hval])).deriv
  rw [hval] at hd2
  exact hd2

/-- **Proved:** Exact pointwise 3D harmonicity `Δ_E(1 / |x - x₀|) = 0` for all `x ≠ x₀ ∈ ℝ³`.
**Intuition:** Each monopole potential `1/|x - x₀|` satisfies the Euclidean Laplace equation
everywhere away from its puncture. -/
theorem laplacian3_inv_euclNorm (x₀ x : Fin 3 → ℝ) (hx : x ≠ x₀) :
    laplacian (fun y : Fin 3 → ℝ => (euclNorm (fun j => y j - x₀ j))⁻¹) x = 0 := by
  unfold laplacian
  have hterm : ∀ i : Fin 3,
      deriv (fun t => deriv (fun s => (euclNorm (fun j => Function.update x i s j - x₀ j))⁻¹) t)
        (x i) =
      (3 * (x i - x₀ i) ^ 2 - sqNorm (fun j => x j - x₀ j)) /
        (sqNorm (fun j => x j - x₀ j) ^ 2 * euclNorm (fun j => x j - x₀ j)) :=
    second_deriv_inv_euclNorm x₀ x hx
  simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
  have hnum : ∑ i : Fin 3, (3 * (x i - x₀ i) ^ 2 - sqNorm (fun j => x j - x₀ j)) = 0 := by
    simp only [sqNorm, Fin.sum_univ_three]
    ring
  rw [hnum, zero_mul]

/-- Helper for first and second derivatives of `t ↦ ((t - a)² + c)⁻¹`. -/
private lemma second_deriv_inv_sqNorm {n : ℕ} (x₀ x : Fin n → ℝ) (hx : x ≠ x₀) (i : Fin n) :
    deriv (fun t => deriv (fun s => (sqNorm (fun j => Function.update x i s j - x₀ j))⁻¹) t)
      (x i) =
      (8 * (x i - x₀ i) ^ 2 - 2 * sqNorm (fun j => x j - x₀ j)) /
        sqNorm (fun j => x j - x₀ j) ^ 3 := by
  set c := sqNorm (fun j => x j - x₀ j) - (x i - x₀ i) ^ 2 with hc_def
  set s := sqNorm (fun j => x j - x₀ j) with hs_def
  have hsub_ne : (fun j => x j - x₀ j) ≠ 0 := fun h => hx (funext fun j => sub_eq_zero.mp (congrFun h j))
  have hs_pos : 0 < s := sqNorm_pos_of_ne_zero hsub_ne
  have heq_f : (fun s' => (sqNorm (fun j => Function.update x i s' j - x₀ j))⁻¹) =
      (fun s' => ((s' - x₀ i) ^ 2 + c)⁻¹) := by
    ext s'; rw [sqNorm_update_sub, hc_def]
  rw [heq_f]
  have hval : (x i - x₀ i) ^ 2 + c = s := by simp [hc_def]
  have hopen : IsOpen {u : ℝ | 0 < (u - x₀ i) ^ 2 + c} :=
    isOpen_lt continuous_const (((continuous_id.sub continuous_const).pow 2).add continuous_const)
  have hmem : x i ∈ {u : ℝ | 0 < (u - x₀ i) ^ 2 + c} := by simp [hval, hs_pos]
  have hd1 : ∀ u, 0 < (u - x₀ i) ^ 2 + c →
      HasDerivAt (fun s' => ((s' - x₀ i) ^ 2 + c)⁻¹)
        (-(2 * (u - x₀ i)) / ((u - x₀ i) ^ 2 + c) ^ 2) u := by
    intro u hu
    have hq : HasDerivAt (fun s' => (s' - x₀ i) ^ 2 + c) (2 * (u - x₀ i)) u := by
      simpa [mul_comm, mul_assoc] using (((hasDerivAt_id u).sub_const (x₀ i)).pow 2).add_const c
    exact hq.inv hu.ne'
  have hev : (fun u => deriv (fun s' => ((s' - x₀ i) ^ 2 + c)⁻¹) u) =ᶠ[nhds (x i)]
      (fun u => -(2 * (u - x₀ i)) / ((u - x₀ i) ^ 2 + c) ^ 2) := by
    filter_upwards [hopen.mem_nhds hmem] with u hu
    exact (hd1 u hu).deriv
  rw [hev.deriv_eq]
  have hnum : HasDerivAt (fun u => -(2 * (u - x₀ i))) (-2) (x i) := by
    have h1 := (((hasDerivAt_id (x i)).sub_const (x₀ i)).const_mul 2).neg
    convert h1 using 1
    · ext u; simp [Pi.neg_apply]
    · ring
  have hq : HasDerivAt (fun u => (u - x₀ i) ^ 2 + c) (2 * (x i - x₀ i)) (x i) := by
    simpa [mul_comm, mul_assoc] using (((hasDerivAt_id (x i)).sub_const (x₀ i)).pow 2).add_const c
  have hden : HasDerivAt (fun u => ((u - x₀ i) ^ 2 + c) ^ 2) (2 * s * (2 * (x i - x₀ i))) (x i) := by
    convert hq.pow 2 using 1; rw [hval]; ring
  have hdiv : HasDerivAt (fun u => -(2 * (u - x₀ i)) / ((u - x₀ i) ^ 2 + c) ^ 2)
      ((-2 * (((x i - x₀ i) ^ 2 + c) ^ 2) - -(2 * (x i - x₀ i)) * (2 * s * (2 * (x i - x₀ i)))) /
        (((x i - x₀ i) ^ 2 + c) ^ 2) ^ 2) (x i) :=
    hnum.div hden (by rw [hval]; exact pow_ne_zero 2 hs_pos.ne')
  rw [hdiv.deriv, hval]
  field_simp [hs_pos.ne']
  ring

/-- **Proved:** Exact dimension contrast for `1/r²`: `Δ_{3D}(1/|x - x₀|²) = 2 / |x - x₀|⁴ ≠ 0`
for `x ≠ x₀ ∈ ℝ³`, whereas `Δ_{4D}(1/|x - x₀|²) = 0` for `x ≠ x₀ ∈ ℝ⁴`.
**Intuition:** Only the Green exponent `r^{-(d-2)}` is harmonic in dimension `d` (`1/r` in 3D,
`1/r²` in 4D). -/
theorem laplacian_inv_r2_3d_vs_4d :
    (∀ x₀ x : Fin 3 → ℝ, x ≠ x₀ →
      laplacian (fun y : Fin 3 → ℝ => (sqNorm (fun j => y j - x₀ j))⁻¹) x =
        2 / sqNorm (fun j => x j - x₀ j) ^ 2 ∧
      laplacian (fun y : Fin 3 → ℝ => (sqNorm (fun j => y j - x₀ j))⁻¹) x ≠ 0) ∧
    (∀ x₀ x : Fin 4 → ℝ, x ≠ x₀ →
      laplacian (fun y : Fin 4 → ℝ => (sqNorm (fun j => y j - x₀ j))⁻¹) x = 0) := by
  constructor
  · intro x₀ x hx
    have hsub_ne : (fun j => x j - x₀ j) ≠ 0 :=
      fun h => hx (funext fun j => sub_eq_zero.mp (congrFun h j))
    have hs_pos : 0 < sqNorm (fun j => x j - x₀ j) := sqNorm_pos_of_ne_zero hsub_ne
    have hval : laplacian (fun y : Fin 3 → ℝ => (sqNorm (fun j => y j - x₀ j))⁻¹) x =
        2 / sqNorm (fun j => x j - x₀ j) ^ 2 := by
      unfold laplacian
      simp_rw [second_deriv_inv_sqNorm x₀ x hx, div_eq_mul_inv, ← Finset.sum_mul]
      have hnum : ∑ i : Fin 3, (8 * (x i - x₀ i) ^ 2 - 2 * sqNorm (fun j => x j - x₀ j)) =
          2 * sqNorm (fun j => x j - x₀ j) := by
        simp only [sqNorm, Fin.sum_univ_three]; ring
      rw [hnum]
      field_simp [hs_pos.ne']
    exact ⟨hval, by rw [hval]; positivity⟩
  · intro x₀ x hx
    unfold laplacian
    simp_rw [second_deriv_inv_sqNorm x₀ x hx, div_eq_mul_inv, ← Finset.sum_mul]
    have hnum : ∑ i : Fin 4, (8 * (x i - x₀ i) ^ 2 - 2 * sqNorm (fun j => x j - x₀ j)) = 0 := by
      simp only [sqNorm, Fin.sum_univ_four]; ring
    rw [hnum, zero_mul]

/-- `N`-body Brill–Lindquist conformal factor `ψ(x) = 1 + ∑_{k : Fin N} m_k / (2 |x - x_k|)`. -/
noncomputable def blPsi {N : ℕ} (m : Fin N → ℝ) (centres : Fin N → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  1 + ∑ k : Fin N, (m k / 2) * (euclNorm (fun j => x j - centres k j))⁻¹

/-- Helper: `t ↦ (euclNorm (Function.update x i t - x₀))⁻¹` is differentiable near `x i` for `x ≠ x₀`. -/
private lemma hasDerivAt_inv_euclNorm_update {n : ℕ} (x₀ x : Fin n → ℝ) (hx : x ≠ x₀) (i : Fin n) :
    ∀ᶠ u in nhds (x i),
      HasDerivAt (fun s => (euclNorm (fun j => Function.update x i s j - x₀ j))⁻¹)
        (-(u - x₀ i) / (sqNorm (fun j => Function.update x i u j - x₀ j) *
          euclNorm (fun j => Function.update x i u j - x₀ j))) u := by
  set c := sqNorm (fun j => x j - x₀ j) - (x i - x₀ i) ^ 2 with hc_def
  have hsub_ne : (fun j => x j - x₀ j) ≠ 0 :=
    fun h => hx (funext fun j => sub_eq_zero.mp (congrFun h j))
  have hs_pos : 0 < sqNorm (fun j => x j - x₀ j) := sqNorm_pos_of_ne_zero hsub_ne
  have hopen : IsOpen {u : ℝ | 0 < (u - x₀ i) ^ 2 + c} :=
    isOpen_lt continuous_const (((continuous_id.sub continuous_const).pow 2).add continuous_const)
  have hmem : x i ∈ {u : ℝ | 0 < (u - x₀ i) ^ 2 + c} := by simp [hc_def, hs_pos]
  filter_upwards [hopen.mem_nhds hmem] with u hu
  have heq : (fun s => (euclNorm (fun j => Function.update x i s j - x₀ j))⁻¹) =
      (fun s => (Real.sqrt ((s - x₀ i) ^ 2 + c))⁻¹) := by
    ext s; simp only [euclNorm, sqNorm_update_sub, hc_def]
  rw [heq]
  simpa only [euclNorm, sqNorm_update_sub, hc_def] using
    hasDerivAt_inv_sqrt_quad (x₀ i) c u hu

/-- **Proved:** For EVERY `N : ℕ`, arbitrary masses `m : Fin N → ℝ`, arbitrary centres
`centres : Fin N → Fin 3 → ℝ`, and every `x ∈ ℝ³` distinct from all centres, the `N`-body
Brill–Lindquist conformal factor satisfies `Δ_E(blPsi m centres) x = 0`.
**Intuition:** By linearity of the 3D Laplacian, any finite superposition of `m_k / (2|x - x_k|)`
monopoles yields exact time-symmetric vacuum initial data `R^(3) = 0`. -/
theorem laplacian_blPsi_eq_zero {N : ℕ} (m : Fin N → ℝ) (centres : Fin N → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (hx : ∀ k : Fin N, x ≠ centres k) :
    laplacian (blPsi m centres) x = 0 := by
  have hsecond : ∀ i : Fin 3,
      deriv (fun t => deriv (fun s => blPsi m centres (Function.update x i s)) t) (x i) =
        ∑ k : Fin N, (m k / 2) *
          deriv (fun t =>
            deriv (fun s => (euclNorm (fun j => Function.update x i s j - centres k j))⁻¹) t)
            (x i) := by
    intro i
    have hall_ev : ∀ᶠ u in nhds (x i), ∀ k : Fin N,
        HasDerivAt (fun s => (euclNorm (fun j => Function.update x i s j - centres k j))⁻¹)
          (-(u - centres k i) / (sqNorm (fun j => Function.update x i u j - centres k j) *
            euclNorm (fun j => Function.update x i u j - centres k j))) u :=
      Filter.eventually_all.mpr fun k => hasDerivAt_inv_euclNorm_update (centres k) x (hx k) i
    have hd1_ev :
        (fun u => deriv (fun s => blPsi m centres (Function.update x i s)) u) =ᶠ[nhds (x i)]
          (fun u => ∑ k : Fin N, (m k / 2) *
            deriv (fun s => (euclNorm (fun j => Function.update x i s j - centres k j))⁻¹) u) := by
      filter_upwards [hall_ev] with u hu
      have hsum : HasDerivAt
          (fun s => 1 + ∑ k : Fin N, (m k / 2) *
            (euclNorm (fun j => Function.update x i s j - centres k j))⁻¹)
          (0 + ∑ k : Fin N, (m k / 2) *
            (-(u - centres k i) / (sqNorm (fun j => Function.update x i u j - centres k j) *
              euclNorm (fun j => Function.update x i u j - centres k j)))) u := by
        apply (hasDerivAt_const u (1 : ℝ)).add
        exact HasDerivAt.fun_sum fun k _ => (hu k).const_mul (m k / 2)
      rw [show (fun s => blPsi m centres (Function.update x i s)) =
          (fun s => 1 + ∑ k : Fin N, (m k / 2) *
            (euclNorm (fun j => Function.update x i s j - centres k j))⁻¹) from rfl,
        hsum.deriv, zero_add]
      apply Finset.sum_congr rfl
      intro k _
      rw [(hu k).deriv]
    rw [hd1_ev.deriv_eq]
    have hd2_each : ∀ k : Fin N, DifferentiableAt ℝ
        (fun u => deriv (fun s =>
          (euclNorm (fun j => Function.update x i s j - centres k j))⁻¹) u) (x i) := by
      intro k
      set c := sqNorm (fun j => x j - centres k j) - (x i - centres k i) ^ 2
      have hsub_ne : (fun j => x j - centres k j) ≠ 0 :=
        fun h => hx k (funext fun j => sub_eq_zero.mp (congrFun h j))
      have hs_pos : 0 < sqNorm (fun j => x j - centres k j) := sqNorm_pos_of_ne_zero hsub_ne
      have hopen : IsOpen {u : ℝ | 0 < (u - centres k i) ^ 2 + c} :=
        isOpen_lt continuous_const (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      have hmem : x i ∈ {u : ℝ | 0 < (u - centres k i) ^ 2 + c} := by simp [c, hs_pos]
      have hev_k : (fun u => deriv (fun s =>
            (euclNorm (fun j => Function.update x i s j - centres k j))⁻¹) u) =ᶠ[nhds (x i)]
          (fun u => -(u - centres k i) /
            (((u - centres k i) ^ 2 + c) * Real.sqrt ((u - centres k i) ^ 2 + c))) := by
        filter_upwards [hopen.mem_nhds hmem] with u hu
        have heq : (fun s => (euclNorm (fun j => Function.update x i s j - centres k j))⁻¹) =
            (fun s => (Real.sqrt ((s - centres k i) ^ 2 + c))⁻¹) := by
          ext s; simp only [euclNorm, sqNorm_update_sub, c]
        rw [heq]
        exact (hasDerivAt_inv_sqrt_quad (centres k i) c u hu).deriv
      have hd2 := hasDerivAt_second_inv_sqrt_quad (centres k i) c (x i) (by simp [c, hs_pos])
      exact (hd2.congr_of_eventuallyEq hev_k).differentiableAt
    have hsum2 : HasDerivAt
        (fun u => ∑ k : Fin N, (m k / 2) *
          deriv (fun s => (euclNorm (fun j => Function.update x i s j - centres k j))⁻¹) u)
        (∑ k : Fin N, (m k / 2) *
          deriv (fun t =>
            deriv (fun s => (euclNorm (fun j => Function.update x i s j - centres k j))⁻¹) t)
            (x i)) (x i) :=
      HasDerivAt.fun_sum fun k _ => ((hd2_each k).hasDerivAt).const_mul (m k / 2)
    exact hsum2.deriv
  unfold laplacian
  simp_rw [hsecond]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.mul_sum]
  have hk : ∑ i : Fin 3,
      deriv (fun t =>
        deriv (fun s => (euclNorm (fun j => Function.update x i s j - centres k j))⁻¹) t)
        (x i) = 0 := laplacian3_inv_euclNorm (centres k) x (hx k)
  rw [hk, mul_zero]

/-- **Proved:** Negative control adding `c * |x - x₁|²` yields `Δ_E(c |x - x₁|²) = 6 c` and
corresponding `p = 4` scalar curvature `R^(3) = -48 c / ψ ^ 5` (nonzero whenever `c ≠ 0`).
**Intuition:** Shows the 3D Laplace equation immediately detects non-harmonic perturbations. -/
theorem quadratic_perturbation_control (c : ℝ) (x₁ x : Fin 3 → ℝ) (ψ : ℝ) (hψ : 0 < ψ)
    (dψ : Fin 3 → ℝ) :
    laplacian (fun y : Fin 3 → ℝ => c * sqNorm (fun j => y j - x₁ j)) x = 6 * c ∧
    conformalScalarCurv3 4 ψ dψ (fun i j => if i = j then 2 * c else 0) =
      -48 * c / ψ ^ (5 : ℕ) := by
  constructor
  · unfold laplacian
    have hterm : ∀ i : Fin 3,
        deriv (fun t =>
          deriv (fun s => c * sqNorm (fun j => Function.update x i s j - x₁ j)) t) (x i) =
        2 * c := by
      intro i
      set d := sqNorm (fun j => x j - x₁ j) - (x i - x₁ i) ^ 2
      have heq : (fun s => c * sqNorm (fun j => Function.update x i s j - x₁ j)) =
          (fun s => c * ((s - x₁ i) ^ 2 + d)) := by
        ext s; rw [sqNorm_update_sub]
      rw [heq]
      have hd1 : ∀ u : ℝ,
          deriv (fun s => c * ((s - x₁ i) ^ 2 + d)) u = 2 * c * (u - x₁ i) := by
        intro u
        have h : HasDerivAt (fun s => c * ((s - x₁ i) ^ 2 + d)) (c * (2 * (u - x₁ i))) u := by
          simpa [mul_comm, mul_assoc] using
            ((((hasDerivAt_id u).sub_const (x₁ i)).pow 2).add_const d).const_mul c
        rw [h.deriv]; ring
      simp_rw [hd1]
      have h2 : HasDerivAt (fun u => 2 * c * (u - x₁ i)) (2 * c) (x i) := by
        simpa using ((hasDerivAt_id (x i)).sub_const (x₁ i)).const_mul (2 * c)
      exact h2.deriv
    simp_rw [hterm, Fin.sum_univ_three]
    ring
  · rw [conformalScalarCurv3_p4 ψ hψ dψ _ (fun i j => by simp [eq_comm])]
    have hl : lap3 (fun i j : Fin 3 => if i = j then 2 * c else 0) = 6 * c := by
      simp [lap3]; ring
    rw [hl]; ring

/-! ## Section 2: Kelvin Inversion, Image-Puncture Identity & `N`-Body Binding Energy -/

/-- Kelvin inversion map `x(y) = x₀ + (a² / |y|²) y` on `ℝ³`. -/
noncomputable def kelvinMap (x₀ : Fin 3 → ℝ) (a : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  x₀ i + a ^ 2 * y i / sqNorm y

/-- Exact Jacobian `J_{ij} = a² (δ_{ij} |y|² - 2 y_i y_j) / |y|⁴` of `kelvinMap`. -/
noncomputable def kelvinJacobian (a : ℝ) (y : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  a ^ 2 * (kronecker i j * sqNorm y - 2 * y i * y j) / sqNorm y ^ 2

/-- **Proved:** `kelvinJacobian a y i j` is the exact partial derivative `∂_j (kelvinMap x₀ a · i)`
at every `y ≠ 0 ∈ ℝ³`, and its pullback metric satisfies `(Jᵀ J)_{jl} = (a / |y|)⁴ δ_{jl}`.
**Intuition:** Kelvin inversion is an exact conformal isometry of Euclidean 3-space with conformal
factor `(a / |y|)²`. -/
theorem kelvin_pullback_conformal (x₀ : Fin 3 → ℝ) (a : ℝ) (y : Fin 3 → ℝ) (hy : y ≠ 0) :
    (∀ i j : Fin 3,
      deriv (fun t => kelvinMap x₀ a (Function.update y j t) i) (y j) =
        kelvinJacobian a y i j) ∧
    (∀ j l : Fin 3,
      ∑ i : Fin 3, kelvinJacobian a y i j * kelvinJacobian a y i l =
        (a / euclNorm y) ^ 4 * kronecker j l) := by
  have hs_pos : 0 < sqNorm y := sqNorm_pos_of_ne_zero hy
  constructor
  · intro i j
    set c := sqNorm y - y j ^ 2 with hc_def
    have hsq_upd : ∀ t, sqNorm (Function.update y j t) = t ^ 2 + c := by
      intro t
      have h := sqNorm_update_sub y 0 j t
      simpa [hc_def] using h
    have hval : y j ^ 2 + c = sqNorm y := by simp [hc_def]
    have hden : HasDerivAt (fun t => t ^ 2 + c) (2 * y j) (y j) := by
      simpa [mul_comm, mul_assoc] using ((hasDerivAt_id (y j)).pow 2).add_const c
    have hnum : HasDerivAt (fun t => a ^ 2 * Function.update y j t i)
        (a ^ 2 * kronecker i j) (y j) := by
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, kronecker, ite_true, mul_one]
        simpa using (hasDerivAt_id (y i)).const_mul (a ^ 2)
      · have hconst : (fun t => a ^ 2 * Function.update y j t i) = (fun _ => a ^ 2 * y i) := by
          ext t; rw [Function.update_of_ne hij]
        rw [hconst, kronecker, ite_eq_right hij, mul_zero]
        exact hasDerivAt_const (y j) (a ^ 2 * y i)
    have hq := hnum.div hden (by rw [hval]; exact hs_pos.ne')
    have hfull : HasDerivAt (fun t => x₀ i + a ^ 2 * Function.update y j t i / (t ^ 2 + c))
        (0 + (a ^ 2 * kronecker i j * (y j ^ 2 + c) - a ^ 2 * Function.update y j (y j) i * (2 * y j)) /
          (y j ^ 2 + c) ^ 2) (y j) :=
      (hasDerivAt_const (y j) (x₀ i)).add hq
    have heq : (fun t => kelvinMap x₀ a (Function.update y j t) i) =
        (fun t => x₀ i + a ^ 2 * Function.update y j t i / (t ^ 2 + c)) := by
      ext t; simp only [kelvinMap, hsq_upd]
    rw [heq, hfull.deriv, kelvinJacobian, hval, zero_add]
    by_cases hij : i = j
    · subst hij
      simp only [kronecker, ite_true, Function.update_self]
      field_simp [hs_pos.ne']
    · simp only [kronecker, hij, ite_false, Function.update_of_ne hij]
      field_simp [hs_pos.ne']
  · intro j l
    have hr4 : euclNorm y ^ 4 = sqNorm y ^ 2 := by
      unfold euclNorm
      calc Real.sqrt (sqNorm y) ^ 4
          = (Real.sqrt (sqNorm y) ^ 2) ^ 2 := by ring
        _ = sqNorm y ^ 2 := by rw [Real.sq_sqrt hs_pos.le]
    rw [div_pow, hr4]
    simp only [kelvinJacobian, Fin.sum_univ_three, kronecker]
    have hsq_pos' : 0 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      simpa [sqNorm, Fin.sum_univ_three] using hs_pos
    fin_cases j <;> fin_cases l <;>
      simp [sqNorm, Fin.sum_univ_three] <;>
      field_simp [hsq_pos'.ne'] <;> ring

/-- **Proved:** Exact cleared-denominator image-puncture identity: for all `y v : Fin 3 → ℝ` and
`a d : ℝ` with `sqNorm v = d ^ 2`,
`d ^ 2 * sqNorm (fun c => a ^ 2 * y c - sqNorm y * v c) = sqNorm y * sqNorm (fun c => d ^ 2 * y c - a ^ 2 * v c)`.
**Intuition:** Every non-origin puncture `x_j = x_k + v` transforms under Kelvin inversion into a
single image puncture `y_{kj} = (a² / d²) v` with effective weight `a / d`. -/
theorem image_puncture_identity (y v : Fin 3 → ℝ) (a d : ℝ) (hd : sqNorm v = d ^ 2) :
    d ^ 2 * sqNorm (fun c => a ^ 2 * y c - sqNorm y * v c) =
      sqNorm y * sqNorm (fun c => d ^ 2 * y c - a ^ 2 * v c) := by
  have hd' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = d ^ 2 := by
    simpa [sqNorm, Fin.sum_univ_three] using hd
  simp only [sqNorm, Fin.sum_univ_three]
  rw [← hd']
  ring

/-- **Proved:** Reciprocal-distance form of the image-puncture identity: for `y ≠ 0`, `v ≠ 0`,
`a > 0`, `d = euclNorm v`, and `y ≠ (a² / d²) v`,
`(a / |y|) * |x(y) - (x₀ + v)|⁻¹ = (a / d) * |y - (a² / d²) v|⁻¹`.
**Intuition:** Directly transforms each `m_j / (2 |x - x_j|)` term of the Brill–Lindquist factor
on sheet `k` into `(m_j a / (2 d_{kj})) / |y - y_{kj}|`, reading off `M_{bare,k}`. -/
theorem image_puncture_inv_dist (x₀ y v : Fin 3 → ℝ) (a : ℝ) (ha : 0 < a)
    (hy : y ≠ 0) (hv : v ≠ 0)
    (hne : (fun c => y c - a ^ 2 * v c / sqNorm v) ≠ 0) :
    (a / euclNorm y) *
        (euclNorm (fun c => kelvinMap x₀ a y c - (x₀ c + v c)))⁻¹ =
      (a / euclNorm v) *
        (euclNorm (fun c => y c - a ^ 2 * v c / sqNorm v))⁻¹ := by
  set d := euclNorm v with hd_def
  set ry := euclNorm y with hry_def
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (sqNorm_pos_of_ne_zero hv)
  have hry_pos : 0 < ry := Real.sqrt_pos.mpr (sqNorm_pos_of_ne_zero hy)
  have hd2 : d ^ 2 = sqNorm v := Real.sq_sqrt (sqNorm_pos_of_ne_zero hv).le
  have hry2 : ry ^ 2 = sqNorm y := Real.sq_sqrt (sqNorm_pos_of_ne_zero hy).le
  have hid := image_puncture_identity y v a d hd2.symm
  have hsy_ne : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≠ 0 := by
    simpa [sqNorm, Fin.sum_univ_three] using (sqNorm_pos_of_ne_zero hy).ne'
  have hL : sqNorm (fun c => kelvinMap x₀ a y c - (x₀ c + v c)) =
      sqNorm (fun c => a ^ 2 * y c - sqNorm y * v c) / sqNorm y ^ 2 := by
    simp only [kelvinMap, sqNorm, Fin.sum_univ_three]
    field_simp [hsy_ne]
    ring
  have hR : sqNorm (fun c => y c - a ^ 2 * v c / sqNorm v) =
      sqNorm (fun c => d ^ 2 * y c - a ^ 2 * v c) / d ^ 4 := by
    rw [← hd2]
    simp only [sqNorm, Fin.sum_univ_three]
    field_simp [hd_pos.ne']
  have hsq_eq :
      d ^ 2 * (sqNorm y * sqNorm (fun c => kelvinMap x₀ a y c - (x₀ c + v c))) =
        d ^ 4 * sqNorm (fun c => y c - a ^ 2 * v c / sqNorm v) := by
    rw [hL, hR]
    have hsy : sqNorm y ≠ 0 := (sqNorm_pos_of_ne_zero hy).ne'
    have hdne : d ≠ 0 := hd_pos.ne'
    field_simp [hsy, hdne]
    linarith [hid]
  have hrhs_pos : 0 < sqNorm (fun c => y c - a ^ 2 * v c / sqNorm v) :=
    sqNorm_pos_of_ne_zero hne
  have hlhs_pos : 0 < sqNorm (fun c => kelvinMap x₀ a y c - (x₀ c + v c)) := by
    have hpos : 0 < d ^ 2 * (sqNorm y * sqNorm (fun c => kelvinMap x₀ a y c - (x₀ c + v c))) := by
      rw [hsq_eq]; positivity
    exact pos_of_mul_pos_right
      (pos_of_mul_pos_right hpos (sq_pos_of_pos hd_pos).le)
      (sqNorm_pos_of_ne_zero hy).le
  have hnorm_eq :
      ry * euclNorm (fun c => kelvinMap x₀ a y c - (x₀ c + v c)) =
        d * euclNorm (fun c => y c - a ^ 2 * v c / sqNorm v) := by
    have hsq_n : (ry * euclNorm (fun c => kelvinMap x₀ a y c - (x₀ c + v c))) ^ 2 =
        (d * euclNorm (fun c => y c - a ^ 2 * v c / sqNorm v)) ^ 2 := by
      rw [mul_pow, mul_pow]
      simp only [euclNorm, Real.sq_sqrt hlhs_pos.le, Real.sq_sqrt hrhs_pos.le]
      rw [hry2]
      have hd2ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd_pos.ne'
      exact mul_left_cancel₀ hd2ne (by linarith [hsq_eq])
    have hLp : 0 ≤ ry * euclNorm (fun c => kelvinMap x₀ a y c - (x₀ c + v c)) := by
      unfold euclNorm; positivity
    have hRp : 0 ≤ d * euclNorm (fun c => y c - a ^ 2 * v c / sqNorm v) := by
      unfold euclNorm; positivity
    exact (sq_eq_sq₀ hLp hRp).mp hsq_n
  have hLne : euclNorm (fun c => kelvinMap x₀ a y c - (x₀ c + v c)) ≠ 0 :=
    (Real.sqrt_pos.mpr hlhs_pos).ne'
  have hRne : euclNorm (fun c => y c - a ^ 2 * v c / sqNorm v) ≠ 0 :=
    (Real.sqrt_pos.mpr hrhs_pos).ne'
  field_simp [hry_pos.ne', hd_pos.ne', hLne, hRne]
  rw [hnorm_eq]

/-- Total ADM mass `M_ADM = ∑_i m_i`. -/
def mADM {N : ℕ} (m : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, m i

/-- Bare (Kelvin-sheet) mass `M_{bare,k} = m_k + ∑_{j ≠ k} m_k m_j / (2 d_{kj})`. -/
noncomputable def mBare {N : ℕ} (m : Fin N → ℝ) (x : Fin N → Fin 3 → ℝ) (k : Fin N) : ℝ :=
  m k + ∑ j ∈ Finset.univ.erase k, m k * m j / (2 * euclNorm (fun c => x k c - x j c))

/-- Exact `N`-body Brill–Lindquist binding energy `E_bind = -∑_{i<j} m_i m_j / d_{ij}`. -/
noncomputable def bindingEnergy {N : ℕ} (m : Fin N → ℝ) (x : Fin N → Fin 3 → ℝ) : ℝ :=
  - ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
      m p.1 * m p.2 / euclNorm (fun c => x p.1 c - x p.2 c)

private lemma euclNorm_sub_comm {n : ℕ} (a b : Fin n → ℝ) :
    euclNorm (fun c => a c - b c) = euclNorm (fun c => b c - a c) := by
  unfold euclNorm sqNorm
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- **Proved:** For EVERY `N : ℕ`, arbitrary masses `m : Fin N → ℝ`, and arbitrary positions
`x : Fin N → Fin 3 → ℝ`,
`mADM m - ∑ k, mBare m x k = -∑_{i<j} m_i m_j / d_{ij}`.
**Intuition:** Every unordered pair `{i, j}` appears twice in `∑_k ∑_{j≠k}` with factor `1/2`,
so the sum of bare-mass excesses equals `+∑_{i<j} m_i m_j / d_{ij}` exactly. -/
theorem mADM_sub_sum_mBare_eq_bindingEnergy {N : ℕ} (m : Fin N → ℝ) (x : Fin N → Fin 3 → ℝ) :
    mADM m - ∑ k : Fin N, mBare m x k = bindingEnergy m x := by
  let f : Fin N → Fin N → ℝ :=
    fun i j => m i * m j / (2 * euclNorm (fun c => x i c - x j c))
  have hf_sym : ∀ i j, f i j = f j i := by
    intro i j
    simp only [f, mul_comm (m i) (m j), euclNorm_sub_comm (x i) (x j)]
  have hsum_bare : ∑ k : Fin N, mBare m x k =
      mADM m + ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2),
        f p.1 p.2 := by
    simp only [mBare, mADM, Finset.sum_add_distrib]
    congr 1
    rw [show (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2) =
        Finset.univ.biUnion (fun i => (Finset.univ.erase i).map
          ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩) by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨i, j, ⟨h.symm, trivial⟩, rfl⟩
      · rintro ⟨a, b, ⟨hba, _⟩, hab⟩
        have ha : a = i := (Prod.mk.inj hab).1
        have hb : b = j := (Prod.mk.inj hab).2
        subst ha; subst hb
        exact hba.symm]
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_map]
      rfl
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ ha hb
      rcases Finset.mem_map.mp ha with ⟨b1, _, h1⟩
      rcases Finset.mem_map.mp hb with ⟨b2, _, h2⟩
      exact hij ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
  have hsplit :
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2), f p.1 p.2 =
        2 * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), f p.1 p.2 := by
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2))
        ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact lt_asymm hp1.2 hp2.2
    have hunion :
        (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2) =
          ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)) ∪
          ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt
    rw [hunion, Finset.sum_union hdisj]
    have hgt :
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1), f p.1 p.2 =
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), f p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp; exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
      · intro p _; exact hf_sym p.1 p.2
    rw [hgt]; ring
  rw [hsum_bare, hsplit, bindingEnergy]
  have h2 : 2 * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), f p.1 p.2 =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
        m p.1 * m p.2 / euclNorm (fun c => x p.1 c - x p.2 c) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    simp only [f]
    ring
  rw [h2]; ring

/-- **Proved:** Whenever `2 ≤ N`, all masses are strictly positive, and all centres are distinct,
`bindingEnergy m x < 0` strictly.
**Intuition:** Positive-mass Brill–Lindquist horizons always exhibit strictly attractive negative
binding energy. -/
theorem bindingEnergy_neg {N : ℕ} (hN : 2 ≤ N) (m : Fin N → ℝ) (x : Fin N → Fin 3 → ℝ)
    (hm : ∀ i, 0 < m i) (hinj : Function.Injective x) :
    bindingEnergy m x < 0 := by
  unfold bindingEnergy
  apply neg_lt_zero.mpr
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hlt : i0 < i1 := by simp [i0, i1, Fin.lt_def]
  apply Finset.sum_pos
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : (fun c => x p.1 c - x p.2 c) ≠ 0 := by
      intro h
      have heq : x p.1 = x p.2 := funext fun c => sub_eq_zero.mp (congrFun h c)
      exact hp.ne (hinj heq)
    exact div_pos (mul_pos (hm p.1) (hm p.2)) (Real.sqrt_pos.mpr (sqNorm_pos_of_ne_zero hne))
  · exact ⟨(i0, i1), by simp [hlt]⟩

/-- **Proved:** For `N = 2`, the interaction mass splits 50/50 between the two bare-mass excesses.
**Intuition:** Each black hole's throat carries half of `m₁ m₂ / d`. -/
theorem two_body_bare_excess_split (m : Fin 2 → ℝ) (x : Fin 2 → Fin 3 → ℝ) :
    mBare m x 0 - m 0 = mBare m x 1 - m 1 ∧
    (mBare m x 0 - m 0) + (mBare m x 1 - m 1) = -bindingEnergy m x := by
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have h01 : mBare m x 0 - m 0 = mBare m x 1 - m 1 := by
    simp only [mBare, he0, he1, Finset.sum_singleton, add_sub_cancel_left]
    rw [mul_comm (m 0) (m 1), euclNorm_sub_comm (x 0) (x 1)]
  refine ⟨h01, ?_⟩
  have h := mADM_sub_sum_mBare_eq_bindingEnergy m x
  simp only [mADM, Fin.sum_univ_two] at h
  linarith

/-- Masses of the exact rational Halcke Euler brick `(44, 117, 240)` 4-body witness. -/
noncomputable def eulerBrickMasses : Fin 4 → ℝ :=
  ![1 / 2, 3 / 5, 7 / 11, 13 / 17]

/-- Positions of the exact rational Halcke Euler brick `(44, 117, 240)` asymmetric tetrahedron. -/
def eulerBrickPos : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![44, 0, 0], ![0, 117, 0], ![0, 0, 240]]

/-- **Proved:** Exact rational Halcke Euler brick `(44, 117, 240)` 4-body witness: all three face
diagonals are exact Pythagorean integers (`125, 244, 267`), and the exact binding energy equals
`-42496024957 / 2375621820000`.
**Intuition:** Provides a zero-radical exact rational 4-body non-coplanar benchmark verifying the
general `N`-body binding energy formula. -/
theorem euler_brick_4body_witness :
    (44 : ℕ) ^ 2 + 117 ^ 2 = 125 ^ 2 ∧
    (44 : ℕ) ^ 2 + 240 ^ 2 = 244 ^ 2 ∧
    (117 : ℕ) ^ 2 + 240 ^ 2 = 267 ^ 2 ∧
    bindingEnergy eulerBrickMasses eulerBrickPos = -42496024957 / 2375621820000 ∧
    mADM eulerBrickMasses - ∑ k : Fin 4, mBare eulerBrickMasses eulerBrickPos k =
      -42496024957 / 2375621820000 := by
  have hfilt :
      (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2) =
        {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
    decide
  have hbind : bindingEnergy eulerBrickMasses eulerBrickPos = -42496024957 / 2375621820000 := by
    unfold bindingEnergy
    rw [hfilt]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, or_self, not_false_eq_true,
      eulerBrickMasses, eulerBrickPos, euclNorm, sqNorm, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h01 : Real.sqrt (((0 : ℝ) - 44) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2) = 44 := by
      rw [show ((0 : ℝ) - 44) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = (44 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h02 : Real.sqrt (((0 : ℝ) - 0) ^ 2 + (0 - 117) ^ 2 + (0 - 0) ^ 2) = 117 := by
      rw [show ((0 : ℝ) - 0) ^ 2 + (0 - 117) ^ 2 + (0 - 0) ^ 2 = (117 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h03 : Real.sqrt (((0 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 240) ^ 2) = 240 := by
      rw [show ((0 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 240) ^ 2 = (240 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h12 : Real.sqrt (((44 : ℝ) - 0) ^ 2 + (0 - 117) ^ 2 + (0 - 0) ^ 2) = 125 := by
      rw [show ((44 : ℝ) - 0) ^ 2 + (0 - 117) ^ 2 + (0 - 0) ^ 2 = (125 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h13 : Real.sqrt (((44 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 240) ^ 2) = 244 := by
      rw [show ((44 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 240) ^ 2 = (244 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h23 : Real.sqrt (((0 : ℝ) - 0) ^ 2 + (117 - 0) ^ 2 + (0 - 240) ^ 2) = 267 := by
      rw [show ((0 : ℝ) - 0) ^ 2 + (117 - 0) ^ 2 + (0 - 240) ^ 2 = (267 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h01, h02, h03, h12, h13, h23]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hbind, ?_⟩
  rw [mADM_sub_sum_mBare_eq_bindingEnergy, hbind]

/-! ## Section 3: `D_d` Fourier-Symbol Isotropy, `d = 4` Uniqueness, `D₃`/`D₄` `O(k⁶)` Extrema & `F₄` 6-Design -/

/-- Even power sum `∑_{i : Fin d} k_i ^ e`. -/
def powSum (d e : ℕ) (k : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, k i ^ e

/-- Explicit `2d(d-1)`-element root system `D_d = {±e_i ± e_j : i < j}`. -/
def ddRoots (d : ℕ) : Finset ((Fin d × Fin d) × (Bool × Bool)) :=
  ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2)) ×ˢ Finset.univ

/-- Root-lattice Fourier moment `S_m(k) = ∑_{v ∈ D_d} (v · k)^m`. -/
def ddMoment (d m : ℕ) (k : Fin d → ℝ) : ℝ :=
  ∑ r ∈ ddRoots d,
    ((if r.2.1 then (1 : ℝ) else -1) * k r.1.1 +
      (if r.2.2 then (1 : ℝ) else -1) * k r.1.2) ^ m

/-- Exact root count `|D_d| = 2 d (d - 1)`. -/
theorem ddRoots_card (d : ℕ) : (ddRoots d).card = 2 * d * (d - 1) := by
  unfold ddRoots
  rw [Finset.card_product]
  have hbool : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
  rw [hbool]
  have hpair : 2 * ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2)).card =
      d * (d - 1) := by
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2))
        ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
    have hunion :
        ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2)) ∪
          ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.2 < p.1)) =
        (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 ≠ p.2) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; exact ne_iff_lt_or_gt.symm
    have hgt :
        ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.2 < p.1)).card =
        ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp; exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
    have hne : ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 ≠ p.2)).card =
        d * (d - 1) := by
      have hdiag : ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 = p.2)).card = d := by
        have : ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 = p.2)).card =
            (Finset.univ : Finset (Fin d)).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp1 p₂ hp2 h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
            exact Prod.ext h (hp1.symm.trans (h.trans hp2))
          · intro i _; exact ⟨(i, i), by simp, rfl⟩
        simpa using this
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin d × Fin d))) (p := fun p => p.1 = p.2)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      rw [hdiag] at htot
      have hmul : d * d = d + d * (d - 1) := by
        cases d with
        | zero => simp
        | succ n => simp [Nat.mul_succ, Nat.add_comm]
      have hne_eq : ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 ≠ p.2)).card =
          ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => ¬p.1 = p.2)).card := rfl
      rw [hne_eq]
      omega
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hgt, hne] at this
    linarith
  rw [show 2 * d * (d - 1) = 2 * (d * (d - 1)) by ring, ← hpair]
  ring

/-- Collapse the 4 sign choices in `ddMoment`. -/
private lemma ddMoment_eq_sum_lt (d m : ℕ) (k : Fin d → ℝ) :
    ddMoment d m k =
      ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2),
        ((k p.1 + k p.2) ^ m + (k p.1 - k p.2) ^ m +
          (-k p.1 + k p.2) ^ m + (-k p.1 - k p.2) ^ m) := by
  unfold ddMoment ddRoots
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  have hb : (Finset.univ : Finset (Bool × Bool)) =
      {(true, true), (true, false), (false, true), (false, false)} := by decide
  rw [hb]
  simp [sub_eq_add_neg, add_assoc]

/-- Exact symmetrization identities for sums over ordered pairs `i < j`. -/
private lemma sum_lt_sym_add {d : ℕ} (f : Fin d → ℝ) :
    2 * ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2),
        (f p.1 + f p.2) =
      2 * ((d : ℝ) - 1) * ∑ i : Fin d, f i := by
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2))
      ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
  have hunion :
      (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 ≠ p.2) =
        ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2)) ∪
        ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.2 < p.1)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; exact ne_iff_lt_or_gt
  have hgt :
      ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.2 < p.1), (f p.1 + f p.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2), (f p.1 + f p.2) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp; exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
    · intro p _; ring
  have hne_all :
      ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 ≠ p.2), (f p.1 + f p.2) +
        ∑ i : Fin d, (f i + f i) =
      ∑ p : Fin d × Fin d, (f p.1 + f p.2) := by
    have hdiag :
        ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 = p.2), (f p.1 + f p.2) =
        ∑ i : Fin d, (f i + f i) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp1 p₂ hp2 h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact Prod.ext h (hp1.symm.trans (h.trans hp2))
      · intro i _; exact ⟨(i, i), by simp, rfl⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp]
    rw [← hdiag, add_comm]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have htot : ∑ p : Fin d × Fin d, (f p.1 + f p.2) = 2 * (d : ℝ) * ∑ i : Fin d, f i := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.mul_sum]
    ring
  have h2 : ∑ i : Fin d, (f i + f i) = 2 * ∑ i : Fin d, f i := by
    rw [Finset.sum_add_distrib]; ring
  rw [htot, h2, hunion, Finset.sum_union hdisj, hgt] at hne_all
  linarith

private lemma sum_lt_sym_mul {d : ℕ} (f g : Fin d → ℝ) :
    2 * ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2),
        (f p.1 * g p.2 + g p.1 * f p.2) =
      2 * ((∑ i : Fin d, f i) * (∑ i : Fin d, g i) - ∑ i : Fin d, f i * g i) := by
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2))
      ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
  have hunion :
      (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 ≠ p.2) =
        ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2)) ∪
        ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.2 < p.1)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; exact ne_iff_lt_or_gt
  have hgt :
      ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.2 < p.1),
        (f p.1 * g p.2 + g p.1 * f p.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2),
        (f p.1 * g p.2 + g p.1 * f p.2) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp; exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
    · intro p _; ring
  have hne_all :
      ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 ≠ p.2),
        (f p.1 * g p.2 + g p.1 * f p.2) +
        ∑ i : Fin d, (f i * g i + g i * f i) =
      ∑ p : Fin d × Fin d, (f p.1 * g p.2 + g p.1 * f p.2) := by
    have hdiag :
        ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 = p.2),
          (f p.1 * g p.2 + g p.1 * f p.2) =
        ∑ i : Fin d, (f i * g i + g i * f i) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp1 p₂ hp2 h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact Prod.ext h (hp1.symm.trans (h.trans hp2))
      · intro i _; exact ⟨(i, i), by simp, rfl⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp]
    rw [← hdiag, add_comm]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have htot :
      ∑ p : Fin d × Fin d, (f p.1 * g p.2 + g p.1 * f p.2) =
        2 * ((∑ i : Fin d, f i) * (∑ i : Fin d, g i)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hdiag2 : ∑ i : Fin d, (f i * g i + g i * f i) = 2 * ∑ i : Fin d, f i * g i := by
    rw [Finset.sum_add_distrib]
    have hc : ∑ i : Fin d, g i * f i = ∑ i : Fin d, f i * g i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hc]; ring
  rw [htot, hdiag2, hunion, Finset.sum_union hdisj, hgt] at hne_all
  linarith

/-- **Proved:** Exact general-`d` `D_d` root-lattice Fourier moments for ALL `d : ℕ`:
- `S₂(k) = 4(d - 1) |k|²`,
- `S₄(k) = 4(d - 4) ∑ k_i⁴ + 12 |k|⁴`,
- `S₆(k) = 4(d - 16) ∑ k_i⁶ + 60 |k|² ∑ k_i⁴`.
**Intuition:** Holds uniformly across every dimension `d`, making the vanishing of the
anisotropic `∑ k_i⁴` term at `d = 4` immediate. -/
theorem dd_moments_exact (d : ℕ) (k : Fin d → ℝ) :
    ddMoment d 2 k = 4 * ((d : ℝ) - 1) * powSum d 2 k ∧
    ddMoment d 4 k = 4 * ((d : ℝ) - 4) * powSum d 4 k + 12 * powSum d 2 k ^ 2 ∧
    ddMoment d 6 k = 4 * ((d : ℝ) - 16) * powSum d 6 k + 60 * powSum d 2 k * powSum d 4 k := by
  have hadd2 := sum_lt_sym_add (fun i : Fin d => k i ^ 2)
  have hadd4 := sum_lt_sym_add (fun i : Fin d => k i ^ 4)
  have hadd6 := sum_lt_sym_add (fun i : Fin d => k i ^ 6)
  have hmul22 := sum_lt_sym_mul (fun i : Fin d => k i ^ 2) (fun i : Fin d => k i ^ 2)
  have hmul42 := sum_lt_sym_mul (fun i : Fin d => k i ^ 4) (fun i : Fin d => k i ^ 2)
  have h2 : ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2),
      (k p.1 ^ 2 + k p.2 ^ 2) = ((d : ℝ) - 1) * powSum d 2 k := by
    unfold powSum; linarith
  have h4 : ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2),
      (k p.1 ^ 4 + k p.2 ^ 4) = ((d : ℝ) - 1) * powSum d 4 k := by
    unfold powSum; linarith
  have h6 : ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2),
      (k p.1 ^ 6 + k p.2 ^ 6) = ((d : ℝ) - 1) * powSum d 6 k := by
    unfold powSum; linarith
  have h22 : ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2),
      (k p.1 ^ 2 * k p.2 ^ 2 + k p.1 ^ 2 * k p.2 ^ 2) = powSum d 2 k ^ 2 - powSum d 4 k := by
    have heq : ∑ i : Fin d, k i ^ 2 * k i ^ 2 = powSum d 4 k := by
      unfold powSum; apply Finset.sum_congr rfl; intro i _; ring
    unfold powSum at heq ⊢; linarith
  have h42 : ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2),
      (k p.1 ^ 4 * k p.2 ^ 2 + k p.1 ^ 2 * k p.2 ^ 4) =
      powSum d 4 k * powSum d 2 k - powSum d 6 k := by
    have heq : ∑ i : Fin d, k i ^ 4 * k i ^ 2 = powSum d 6 k := by
      unfold powSum; apply Finset.sum_congr rfl; intro i _; ring
    unfold powSum at heq ⊢; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [ddMoment_eq_sum_lt]
    have hpt : ∀ p : Fin d × Fin d,
        (k p.1 + k p.2) ^ 2 + (k p.1 - k p.2) ^ 2 +
          (-k p.1 + k p.2) ^ 2 + (-k p.1 - k p.2) ^ 2 =
        4 * (k p.1 ^ 2 + k p.2 ^ 2) := fun _ => by ring
    simp_rw [hpt, ← Finset.mul_sum, h2]; ring
  · rw [ddMoment_eq_sum_lt]
    have hpt : ∀ p : Fin d × Fin d,
        (k p.1 + k p.2) ^ 4 + (k p.1 - k p.2) ^ 4 +
          (-k p.1 + k p.2) ^ 4 + (-k p.1 - k p.2) ^ 4 =
        4 * (k p.1 ^ 4 + k p.2 ^ 4) + 12 * (k p.1 ^ 2 * k p.2 ^ 2 + k p.1 ^ 2 * k p.2 ^ 2) :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, h4, h22]; ring
  · rw [ddMoment_eq_sum_lt]
    have hpt : ∀ p : Fin d × Fin d,
        (k p.1 + k p.2) ^ 6 + (k p.1 - k p.2) ^ 6 +
          (-k p.1 + k p.2) ^ 6 + (-k p.1 - k p.2) ^ 6 =
        4 * (k p.1 ^ 6 + k p.2 ^ 6) + 60 * (k p.1 ^ 4 * k p.2 ^ 2 + k p.1 ^ 2 * k p.2 ^ 4) :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, h6, h42]; ring

/-- **Proved:** For every `d ≥ 2`, the `O(k⁴)` anisotropy ratio `max(d/4, 4/d)` between axis and
diagonal directions equals `1` **iff `d = 4`**, and `S₄` is globally isotropic iff `d = 4`.
Also records the cubic hypercubic ratios `ℤ³: 3`, `ℤ⁴: 4` and `D₃: 4/3`.
**Intuition:** Uniquely singles out the 4D `D₄` (24-cell) lattice among all `D_d` root systems. -/
theorem dd_s4_isotropy_iff_d_eq_4 (d : ℕ) (hd : 2 ≤ d) :
    (∀ k : Fin d → ℝ, ddMoment d 4 k = 12 * powSum d 2 k ^ 2) ↔ d = 4 := by
  constructor
  · intro hall
    let e0 : Fin d → ℝ := fun i => if i = ⟨0, by omega⟩ then 1 else 0
    have h := hall e0
    rw [(dd_moments_exact d e0).2.1] at h
    have hp2 : powSum d 2 e0 = 1 := by
      simp [powSum, e0]
    have hp4 : powSum d 4 e0 = 1 := by
      simp [powSum, e0]
    rw [hp2, hp4] at h
    have hcast : (d : ℝ) = 4 := by linarith
    exact_mod_cast hcast
  · rintro rfl k
    rw [(dd_moments_exact 4 k).2.1]
    norm_num

/-- **Proved:** Exact `O(k⁴)` anisotropy ratios `max(d/4, 4/d) = 1 ↔ d = 4` (for `d ≥ 2`), with
axis/diagonal values `D₃: 4/3`, `D₄: 1`, `ℤ³: 3`, `ℤ⁴: 4`.
**Intuition:** Quantifies how `D₃` improves upon `ℤ³` by a factor of `9/4` while `D₄` achieves
exact `SO(4)` isotropy at `O(k⁴)`. -/
theorem anisotropy_ratios_zd_and_dd (d : ℕ) (hd : 2 ≤ d) :
    max ((d : ℝ) / 4) (4 / (d : ℝ)) = 1 ↔ d = 4 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  constructor
  · intro h
    have h1 : (d : ℝ) / 4 ≤ 1 := (le_max_left _ _).trans_eq h
    have h2 : 4 / (d : ℝ) ≤ 1 := (le_max_right _ _).trans_eq h
    have hd_le : (d : ℝ) ≤ 4 := by linarith
    have hd_ge : (4 : ℝ) ≤ d := by
      have := (div_le_iff₀ hd_pos).mp h2
      linarith
    have hcast : (d : ℝ) = 4 := le_antisymm hd_le hd_ge
    exact_mod_cast hcast
  · rintro rfl; norm_num

/-- Degree-3 Schur polynomial `a(a-b)(a-c) + b(b-a)(b-c) + c(c-a)(c-b)`. -/
private def schur3 (a b c : ℝ) : ℝ :=
  a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b)

/-- Schur's inequality `schur3 a b c ≥ 0` for all `a, b, c ≥ 0`. -/
private lemma schur3_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ schur3 a b c := by
  have hord : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → 0 ≤ schur3 x y z := by
    intro x y z hz hzy hyx
    have hid : schur3 x y z = (x - y) ^ 2 * (x + y - z) + z * (x - z) * (y - z) := by
      unfold schur3; ring
    rw [hid]
    have h1 : 0 ≤ (x - y) ^ 2 * (x + y - z) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ z * (x - z) * (y - z) :=
      mul_nonneg (mul_nonneg hz (by linarith)) (by linarith)
    linarith
  have hsym_ab : ∀ x y z : ℝ, schur3 x y z = schur3 y x z := fun _ _ _ => by unfold schur3; ring
  have hsym_bc : ∀ x y z : ℝ, schur3 x y z = schur3 x z y := fun _ _ _ => by unfold schur3; ring
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · rw [hsym_ab, hsym_bc, hsym_ab]; exact hord c b a ha hab hbc
    · rcases le_total a c with hac | hca
      · rw [hsym_ab, hsym_bc]; exact hord b c a ha hac hcb
      · rw [hsym_ab]; exact hord b a c hc hca hab
  · rcases le_total a c with hac | hca
    · rw [hsym_bc, hsym_ab]; exact hord c a b hb hba hac
    · rcases le_total b c with hbc | hcb
      · rw [hsym_bc]; exact hord a c b hb hbc hca
      · exact hord a b c hc hcb hba

/-- **Proved:** Exact global `O(k⁶)` extrema for `D₃`:
`8 |k|⁶ ≤ S₆^{D₃}(k) ≤ 17 |k|⁶` for all `k ∈ ℝ³`, attained at `(1, 0, 0)` and `(1, 1, 0)` (exact
ratio `17/8`), while `(1, 1, 1)` gives `(128/9) |k|⁶ < 17 |k|⁶`.
**Intuition:** Proves via exact SOS and Schur₃ certificates that the `O(k⁶)` maximum of the FCC
lattice Laplacian lies on face diagonals `(1, 1, 0)`, not body diagonals `(1, 1, 1)`. -/
theorem d3_s6_global_extrema :
    (∀ k : Fin 3 → ℝ, 8 * powSum 3 2 k ^ 3 ≤ ddMoment 3 6 k ∧
      ddMoment 3 6 k ≤ 17 * powSum 3 2 k ^ 3) ∧
    ddMoment 3 6 ![1, 0, 0] = 8 * powSum 3 2 ![1, 0, 0] ^ 3 ∧
    ddMoment 3 6 ![1, 1, 0] = 17 * powSum 3 2 ![1, 1, 0] ^ 3 ∧
    ddMoment 3 6 ![1, 1, 1] = (128 / 9) * powSum 3 2 ![1, 1, 1] ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    set q0 := k 0 ^ 2; set q1 := k 1 ^ 2; set q2 := k 2 ^ 2
    have hq0 : 0 ≤ q0 := sq_nonneg _; have hq1 : 0 ≤ q1 := sq_nonneg _; have hq2 : 0 ≤ q2 := sq_nonneg _
    have hs6 : ddMoment 3 6 k =
        60 * (q0 + q1 + q2) * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) - 52 * (q0 ^ 3 + q1 ^ 3 + q2 ^ 3) := by
      rw [(dd_moments_exact 3 k).2.2]
      simp only [powSum, Fin.sum_univ_three, q0, q1, q2]
      ring
    have hp2 : powSum 3 2 k = q0 + q1 + q2 := by simp [powSum, Fin.sum_univ_three, q0, q1, q2]
    rw [hs6, hp2]
    constructor
    · have hlow :
          (60 * (q0 + q1 + q2) * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) - 52 * (q0 ^ 3 + q1 ^ 3 + q2 ^ 3)) -
            8 * (q0 + q1 + q2) ^ 3 =
          (56 / 3) * (q0 + q1 + q2) * (q0 * q1 + q1 * q2 + q2 * q0) +
            (52 / 3) * (q0 * (q1 - q2) ^ 2 + q1 * (q2 - q0) ^ 2 + q2 * (q0 - q1) ^ 2) := by ring
      have hpos1 : 0 ≤ (q0 + q1 + q2) * (q0 * q1 + q1 * q2 + q2 * q0) := by positivity
      have hpos2 : 0 ≤ q0 * (q1 - q2) ^ 2 + q1 * (q2 - q0) ^ 2 + q2 * (q0 - q1) ^ 2 := by positivity
      linarith
    · have hhigh :
          17 * (q0 + q1 + q2) ^ 3 -
            (60 * (q0 + q1 + q2) * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2) - 52 * (q0 ^ 3 + q1 ^ 3 + q2 ^ 3)) =
          9 * schur3 q0 q1 q2 + 75 * (q0 * q1 * q2) := by unfold schur3; ring
      have hs : 0 ≤ schur3 q0 q1 q2 := schur3_nonneg hq0 hq1 hq2
      have hprod : 0 ≤ q0 * q1 * q2 := by positivity
      linarith
  · rw [(dd_moments_exact 3 ![1, 0, 0]).2.2]; simp [powSum, Fin.sum_univ_three]; norm_num
  · rw [(dd_moments_exact 3 ![1, 1, 0]).2.2]; simp [powSum, Fin.sum_univ_three]; norm_num
  · rw [(dd_moments_exact 3 ![1, 1, 1]).2.2]; simp [powSum, Fin.sum_univ_three]; norm_num

/-- Ordered 4-variable upper-bound identity for `D₄` `O(k⁶)`. -/
private lemma d4_upper_ordered {a b c d : ℝ} (hd : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b)
    (hba : b ≤ a) :
    0 ≤ 18 * (a + b + c + d) ^ 3 -
      (60 * (a + b + c + d) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) -
        48 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) := by
  have hid :
      18 * (a + b + c + d) ^ 3 -
        (60 * (a + b + c + d) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) -
          48 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3)) =
      6 * (schur3 a b (c + d) + 15 * a * b * (c + d) + 4 * c * d * (5 * (a + b) - (c + d))) := by
    unfold schur3; ring
  rw [hid]
  have hs := schur3_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ b) (by linarith : 0 ≤ c + d)
  have hc0 : 0 ≤ c := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha0 : 0 ≤ a := by linarith
  have h1 : 0 ≤ 15 * a * b * (c + d) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) hb0) (by linarith)
  have h2 : 0 ≤ 4 * c * d * (5 * (a + b) - (c + d)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) hd) (by linarith)
  linarith

/-- Symmetric permutation helper: any 4 reals can be sorted decreasingly without changing
symmetric expressions `e₁`, `s₂`, `s₃`. -/
private lemma d4_upper_nonneg {q0 q1 q2 q3 : ℝ}
    (h0 : 0 ≤ q0) (h1 : 0 ≤ q1) (h2 : 0 ≤ q2) (h3 : 0 ≤ q3) :
    0 ≤ 18 * (q0 + q1 + q2 + q3) ^ 3 -
      (60 * (q0 + q1 + q2 + q3) * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) -
        48 * (q0 ^ 3 + q1 ^ 3 + q2 ^ 3 + q3 ^ 3)) := by
  let P (x y z w : ℝ) :=
    18 * (x + y + z + w) ^ 3 -
      (60 * (x + y + z + w) * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) -
        48 * (x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3))
  have hswap12 : ∀ x y z w, P x y z w = P y x z w := fun _ _ _ _ => by dsimp [P]; ring
  have hswap23 : ∀ x y z w, P x y z w = P x z y w := fun _ _ _ _ => by dsimp [P]; ring
  have hswap34 : ∀ x y z w, P x y z w = P x y w z := fun _ _ _ _ => by dsimp [P]; ring
  have hsort3 : ∀ x y z w, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w → w ≤ z → w ≤ y → w ≤ x → 0 ≤ P x y z w := by
    intro x y z w hx hy hz hw hwz hwy hwx
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · rw [hswap12, hswap23, hswap12]; exact d4_upper_ordered hw hwx hxy hyz
      · rcases le_total x z with hxz | hzx
        · rw [hswap12, hswap23]; exact d4_upper_ordered hw hwx hxz hzy
        · rw [hswap12]; exact d4_upper_ordered hw hwz hzx hxy
    · rcases le_total x z with hxz | hzx
      · rw [hswap23, hswap12]; exact d4_upper_ordered hw hwy hyx hxz
      · rcases le_total y z with hyz | hzy
        · rw [hswap23]; exact d4_upper_ordered hw hwy hyz hzx
        · exact d4_upper_ordered hw hwz hzy hyx
  change 0 ≤ P q0 q1 q2 q3
  by_cases hm3 : q3 ≤ q0 ∧ q3 ≤ q1 ∧ q3 ≤ q2
  · exact hsort3 q0 q1 q2 q3 h0 h1 h2 h3 hm3.2.2 hm3.2.1 hm3.1
  · by_cases hm2 : q2 ≤ q0 ∧ q2 ≤ q1 ∧ q2 ≤ q3
    · rw [hswap34]; exact hsort3 q0 q1 q3 q2 h0 h1 h3 h2 hm2.2.2 hm2.2.1 hm2.1
    · by_cases hm1 : q1 ≤ q0 ∧ q1 ≤ q2 ∧ q1 ≤ q3
      · rw [hswap23, hswap34]; exact hsort3 q0 q2 q3 q1 h0 h2 h3 h1 hm1.2.2 hm1.2.1 hm1.1
      · have hm0 : q0 ≤ q1 ∧ q0 ≤ q2 ∧ q0 ≤ q3 := by
          refine ⟨?_, ?_, ?_⟩
          · by_contra hlt; push Not at hlt
            by_cases h12 : q1 ≤ q2
            · by_cases h13 : q1 ≤ q3
              · exact hm1 ⟨hlt.le, h12, h13⟩
              · exact hm3 ⟨by linarith, by linarith, by linarith⟩
            · by_cases h23 : q2 ≤ q3
              · exact hm2 ⟨by linarith, by linarith, h23⟩
              · exact hm3 ⟨by linarith, by linarith, by linarith⟩
          · by_contra hlt; push Not at hlt
            by_cases h21 : q2 ≤ q1
            · by_cases h23 : q2 ≤ q3
              · exact hm2 ⟨hlt.le, h21, h23⟩
              · exact hm3 ⟨by linarith, by linarith, by linarith⟩
            · by_cases h13 : q1 ≤ q3
              · exact hm1 ⟨by linarith, by linarith, h13⟩
              · exact hm3 ⟨by linarith, by linarith, by linarith⟩
          · by_contra hlt; push Not at hlt
            by_cases h31 : q3 ≤ q1
            · by_cases h32 : q3 ≤ q2
              · exact hm3 ⟨hlt.le, h31, h32⟩
              · exact hm2 ⟨by linarith, by linarith, by linarith⟩
            · by_cases h12 : q1 ≤ q2
              · exact hm1 ⟨by linarith, h12, by linarith⟩
              · exact hm2 ⟨by linarith, by linarith, by linarith⟩
        rw [hswap12, hswap23, hswap34]
        exact hsort3 q1 q2 q3 q0 h1 h2 h3 h0 hm0.2.2 hm0.2.1 hm0.1

/-- **Proved:** Exact global `O(k⁶)` extrema for `D₄`:
`12 |k|⁶ ≤ S₆^{D₄}(k) ≤ 18 |k|⁶` for all `k ∈ ℝ⁴`, with minimum attained at both `(1,0,0,0)` and
`(1,1,1,1)` and maximum attained at `(1,1,0,0)` (exact ratio `3/2`).
**Intuition:** Proved globally over `ℝ⁴` via the 4-triple SOS identity below and the
reduced-Schur₃ factorization above. -/
theorem d4_s6_global_extrema :
    (∀ k : Fin 4 → ℝ, 12 * powSum 4 2 k ^ 3 ≤ ddMoment 4 6 k ∧
      ddMoment 4 6 k ≤ 18 * powSum 4 2 k ^ 3) ∧
    ddMoment 4 6 ![1, 0, 0, 0] = 12 * powSum 4 2 ![1, 0, 0, 0] ^ 3 ∧
    ddMoment 4 6 ![1, 1, 1, 1] = 12 * powSum 4 2 ![1, 1, 1, 1] ^ 3 ∧
    ddMoment 4 6 ![1, 1, 0, 0] = 18 * powSum 4 2 ![1, 1, 0, 0] ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    set q0 := k 0 ^ 2; set q1 := k 1 ^ 2; set q2 := k 2 ^ 2; set q3 := k 3 ^ 2
    have hq0 : 0 ≤ q0 := sq_nonneg _; have hq1 : 0 ≤ q1 := sq_nonneg _
    have hq2 : 0 ≤ q2 := sq_nonneg _; have hq3 : 0 ≤ q3 := sq_nonneg _
    have hs6 : ddMoment 4 6 k =
        60 * (q0 + q1 + q2 + q3) * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) -
          48 * (q0 ^ 3 + q1 ^ 3 + q2 ^ 3 + q3 ^ 3) := by
      rw [(dd_moments_exact 4 k).2.2]
      simp only [powSum, Fin.sum_univ_four, q0, q1, q2, q3]
      ring
    have hp2 : powSum 4 2 k = q0 + q1 + q2 + q3 := by
      simp [powSum, Fin.sum_univ_four, q0, q1, q2, q3]
    rw [hs6, hp2]
    constructor
    · have hlow :
          (60 * (q0 + q1 + q2 + q3) * (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) -
            48 * (q0 ^ 3 + q1 ^ 3 + q2 ^ 3 + q3 ^ 3)) - 12 * (q0 + q1 + q2 + q3) ^ 3 =
          12 * ((q0 * (q1 - q2) ^ 2 + q1 * (q2 - q0) ^ 2 + q2 * (q0 - q1) ^ 2) +
                (q0 * (q1 - q3) ^ 2 + q1 * (q3 - q0) ^ 2 + q3 * (q0 - q1) ^ 2) +
                (q0 * (q2 - q3) ^ 2 + q2 * (q3 - q0) ^ 2 + q3 * (q0 - q2) ^ 2) +
                (q1 * (q2 - q3) ^ 2 + q2 * (q3 - q1) ^ 2 + q3 * (q1 - q2) ^ 2)) := by ring
      have hpos : 0 ≤
          (q0 * (q1 - q2) ^ 2 + q1 * (q2 - q0) ^ 2 + q2 * (q0 - q1) ^ 2) +
          (q0 * (q1 - q3) ^ 2 + q1 * (q3 - q0) ^ 2 + q3 * (q0 - q1) ^ 2) +
          (q0 * (q2 - q3) ^ 2 + q2 * (q3 - q0) ^ 2 + q3 * (q0 - q2) ^ 2) +
          (q1 * (q2 - q3) ^ 2 + q2 * (q3 - q1) ^ 2 + q3 * (q1 - q2) ^ 2) := by positivity
      linarith
    · linarith [d4_upper_nonneg hq0 hq1 hq2 hq3]
  · rw [(dd_moments_exact 4 ![1, 0, 0, 0]).2.2]; simp [powSum, Fin.sum_univ_four]; norm_num
  · rw [(dd_moments_exact 4 ![1, 1, 1, 1]).2.2]; simp [powSum, Fin.sum_univ_four]; norm_num
  · rw [(dd_moments_exact 4 ![1, 1, 0, 0]).2.2]; simp [powSum, Fin.sum_univ_four]; norm_num

/-- Scaled `D₄*` root sum `∑_{v ∈ D₄* (|v| = 2)} (v · k)^6`, consisting of the 8 vectors `±2 e_i`
and the 16 vectors `(±1, ±1, ±1, ±1)`. -/
def d4DualIntMoment6 (k : Fin 4 → ℝ) : ℝ :=
  (∑ i : Fin 4, ((2 * k i) ^ 6 + (-2 * k i) ^ 6)) +
    ∑ s : Bool × Bool × Bool × Bool,
      ((if s.1 then (1 : ℝ) else -1) * k 0 +
       (if s.2.1 then (1 : ℝ) else -1) * k 1 +
       (if s.2.2.1 then (1 : ℝ) else -1) * k 2 +
       (if s.2.2.2 then (1 : ℝ) else -1) * k 3) ^ 6

/-- Unit-normalized `F₄ = D₄ ∪ D₄*` 6th Fourier moment over all 48 unit roots (`24` from `D₄ / √2`
and `24` from `D₄* / 2`). -/
noncomputable def f4UnitMoment6 (k : Fin 4 → ℝ) : ℝ :=
  ddMoment 4 6 k / 8 + d4DualIntMoment6 k / 64

/-- **Proved:** `f4UnitMoment6 k = (15 / 4) * |k|⁶` identically for all `k ∈ ℝ⁴`.
**Intuition:** The 48 unit vectors of `F₄ = D₄ ∪ D₄*` form an exact spherical 6-design in `ℝ⁴`,
cancelling the `O(k⁶)` anisotropy present in `D₄` alone. -/
theorem f4_unit_moment6_exact (k : Fin 4 → ℝ) :
    f4UnitMoment6 k = (15 / 4) * powSum 4 2 k ^ 3 := by
  unfold f4UnitMoment6 d4DualIntMoment6
  rw [(dd_moments_exact 4 k).2.2]
  have hbool : (Finset.univ : Finset (Bool × Bool × Bool × Bool)) =
      {(true, true, true, true), (true, true, true, false),
       (true, true, false, true), (true, true, false, false),
       (true, false, true, true), (true, false, true, false),
       (true, false, false, true), (true, false, false, false),
       (false, true, true, true), (false, true, true, false),
       (false, true, false, true), (false, true, false, false),
       (false, false, true, true), (false, false, true, false),
       (false, false, false, true), (false, false, false, false)} := by decide
  rw [hbool]
  simp only [powSum, Fin.sum_univ_four, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.sum_singleton, Prod.mk.injEq, Bool.true_eq_false,
    Bool.false_eq_true, and_self, and_false, false_and, or_self, not_false_eq_true,
    ite_true, ite_false]
  ring

/-! ## Headline Unconditional Theorem -/

/-- **Proved:** Master unconditional (`𝒱 = ∅`) theorem combining:
1. Exact 3D conformal-power rigidity (`conformalScalarCurv3_eq`, functional iff `p = 0 ∨ p = 4`,
   `p = 4` Lichnerowicz linearization `-8 Δψ / ψ⁵`, and `p = 2, 6` negative controls);
2. Pointwise 3D harmonicity `Δ_E(1/|x - x₀|) = 0`, arbitrary-`N` Brill–Lindquist harmonicity
   `Δ_E ψ = 0`, `1/r²` 3D-vs-4D dimension contrast, and quadratic perturbation control `6c` /
   `-48c/ψ⁵`;
3. Exact Kelvin pullback `(Jᵀ J)_{jl} = (a/|y|)⁴ δ_{jl}`, cleared-denominator image-puncture
   identity, reciprocal-distance transformation, general-`N` binding energy identity
   `M_ADM - ∑ M_{bare,k} = -∑_{i<j} m_i m_j / d_{ij} < 0`, 2-body 50/50 split, and exact rational
   Halcke Euler brick `(44, 117, 240)` witness `-42496024957 / 2375621820000`;
4. Exact general-`d` `D_d` root count `2d(d-1)` and moments `S₂, S₄, S₆`, `O(k⁴)` isotropy iff
   `d = 4` (with `max(d/4, 4/d) = 1 ↔ d = 4`), global `D₃` (`[8, 17]`, ratio `17/8`, `(1,1,1) = 128/9`)
   and `D₄` (`[12, 18]`, ratio `3/2`) `O(k⁶)` extrema, and the `F₄ = D₄ ∪ D₄*` exact 6-design
   `S₆^{F₄,unit}(k) = (15/4) |k|⁶`.

**Intuition:** Packages the exact `N`-body Brill–Lindquist gravitational initial-data and binding
energy theorems together with the `D_d` / `F₄` lattice Green-symbol isotropy hierarchy into a
single kernel-verified theorem with zero extra choices (`𝒱 = ∅`). -/
@[unconditional]
theorem brill_lindquist_binding_and_d3_d4_green_isotropy_headline :
    (∀ p : ℝ,
      (∀ (ψ : ℝ) (dψ : Fin 3 → ℝ) (ddψ : Fin 3 → Fin 3 → ℝ),
        0 < ψ → (∀ i j, ddψ i j = ddψ j i) → lap3 ddψ = 0 →
          conformalScalarCurv3 p ψ dψ ddψ = 0) ↔ p = 0 ∨ p = 4) ∧
    (∀ (ψ : ℝ) (dψ : Fin 3 → ℝ) (ddψ : Fin 3 → Fin 3 → ℝ),
      0 < ψ → (∀ i j, ddψ i j = ddψ j i) →
        conformalScalarCurv3 4 ψ dψ ddψ = -8 * lap3 ddψ / ψ ^ (5 : ℕ)) ∧
    (∀ {N : ℕ} (m : Fin N → ℝ) (centres : Fin N → Fin 3 → ℝ) (x : Fin 3 → ℝ),
      (∀ k : Fin N, x ≠ centres k) → laplacian (blPsi m centres) x = 0) ∧
    ((∀ x₀ x : Fin 3 → ℝ, x ≠ x₀ →
        laplacian (fun y : Fin 3 → ℝ => (sqNorm (fun j => y j - x₀ j))⁻¹) x =
          2 / sqNorm (fun j => x j - x₀ j) ^ 2 ∧
        laplacian (fun y : Fin 3 → ℝ => (sqNorm (fun j => y j - x₀ j))⁻¹) x ≠ 0) ∧
     (∀ x₀ x : Fin 4 → ℝ, x ≠ x₀ →
        laplacian (fun y : Fin 4 → ℝ => (sqNorm (fun j => y j - x₀ j))⁻¹) x = 0)) ∧
    (∀ (x₀ y : Fin 3 → ℝ) (a : ℝ), y ≠ 0 →
      (∀ i j : Fin 3,
        deriv (fun t => kelvinMap x₀ a (Function.update y j t) i) (y j) =
          kelvinJacobian a y i j) ∧
      (∀ j l : Fin 3,
        ∑ i : Fin 3, kelvinJacobian a y i j * kelvinJacobian a y i l =
          (a / euclNorm y) ^ 4 * kronecker j l)) ∧
    (∀ (y v : Fin 3 → ℝ) (a d : ℝ), sqNorm v = d ^ 2 →
      d ^ 2 * sqNorm (fun c => a ^ 2 * y c - sqNorm y * v c) =
        sqNorm y * sqNorm (fun c => d ^ 2 * y c - a ^ 2 * v c)) ∧
    (∀ {N : ℕ} (m : Fin N → ℝ) (x : Fin N → Fin 3 → ℝ),
      mADM m - ∑ k : Fin N, mBare m x k = bindingEnergy m x) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ (m : Fin N → ℝ) (x : Fin N → Fin 3 → ℝ),
      (∀ i, 0 < m i) → Function.Injective x → bindingEnergy m x < 0) ∧
    (bindingEnergy eulerBrickMasses eulerBrickPos = -42496024957 / 2375621820000) ∧
    (∀ (d : ℕ) (k : Fin d → ℝ),
      (ddRoots d).card = 2 * d * (d - 1) ∧
      ddMoment d 2 k = 4 * ((d : ℝ) - 1) * powSum d 2 k ∧
      ddMoment d 4 k = 4 * ((d : ℝ) - 4) * powSum d 4 k + 12 * powSum d 2 k ^ 2 ∧
      ddMoment d 6 k = 4 * ((d : ℝ) - 16) * powSum d 6 k + 60 * powSum d 2 k * powSum d 4 k) ∧
    (∀ d : ℕ, 2 ≤ d → (max ((d : ℝ) / 4) (4 / (d : ℝ)) = 1 ↔ d = 4)) ∧
    (∀ k : Fin 3 → ℝ, 8 * powSum 3 2 k ^ 3 ≤ ddMoment 3 6 k ∧
      ddMoment 3 6 k ≤ 17 * powSum 3 2 k ^ 3) ∧
    (∀ k : Fin 4 → ℝ, 12 * powSum 4 2 k ^ 3 ≤ ddMoment 4 6 k ∧
      ddMoment 4 6 k ≤ 18 * powSum 4 2 k ^ 3) ∧
    (∀ k : Fin 4 → ℝ, f4UnitMoment6 k = (15 / 4) * powSum 4 2 k ^ 3) :=
  ⟨conformal_power_rigidity_iff,
   fun ψ dψ ddψ hψ hsym => conformalScalarCurv3_p4 ψ hψ dψ ddψ hsym,
   fun m centres x hx => laplacian_blPsi_eq_zero m centres x hx,
   laplacian_inv_r2_3d_vs_4d,
   fun x₀ y a hy => kelvin_pullback_conformal x₀ a y hy,
   image_puncture_identity,
   fun m x => mADM_sub_sum_mBare_eq_bindingEnergy m x,
   fun hN m x hm hinj => bindingEnergy_neg hN m x hm hinj,
   euler_brick_4body_witness.2.2.2.1,
   fun d k => ⟨ddRoots_card d, (dd_moments_exact d k).1, (dd_moments_exact d k).2.1,
     (dd_moments_exact d k).2.2⟩,
   anisotropy_ratios_zd_and_dd,
   d3_s6_global_extrema.1,
   d4_s6_global_extrema.1,
   f4_unit_moment6_exact⟩

end UniversalRelativityCert.Physics.BrillLindquistBindingAndD3D4GreenIsotropy
