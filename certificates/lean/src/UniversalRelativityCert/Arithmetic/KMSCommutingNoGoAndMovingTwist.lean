import UniversalRelativityCert.Meta.Epistemic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

/-!
# Extremal KMS Commuting-Register No-Go, Chained Suppression, and Moving-Twist Transport

**Proved:** Establishes three strictly unconditional (`𝒱 = ∅`) structural theorems:
1. **Extremal KMS commuting-register no-go:** On any complex `⋆`-algebra `A` with an
   `α`-invariant `⋆`-subalgebra `A₀`, a normalised positive `KMS_β` functional `Φ`
   (`φ(a b) = φ(b α(a))`) extremal on `A₀`, and `X` fixed by `α` with self-adjoint square roots
   `X = Y²`, `1 - X = Z²` commuting with `A₀`, proves `ψ_X(a) = Φ(a X)` and `ψ_{1-X}(a) = Φ(a(1-X))`
   are positive `KMS_β` functionals summing to `Φ|_{A₀}`, forcing `∀ a ∈ A₀, Φ(a X) = Φ(X) Φ(a)`.
   Instantiates finite `M_n(ℂ)` Gibbs extremality (uniqueness up to scalar), `M₃(ℂ) ⊗ M₂(ℂ)`
   commuting-register witness (`I₃ ⊗ R`), and the non-extremal `β`-KMS violation counterexample
   `(1/2)(ρ_β ⊗ |0⟩⟨0| + ρ_{2β} ⊗ |1⟩⟨1|)` for every `β > 0`.
2. **`m`-step chained lift `1/m` suppression vs. unchained parallel control:** Proves the exact
   noncommutative telescoping identity for `m`-fold products, the uniform `1/m` budget bound
   `e ≤ B / m`, the strict Bernoulli/exponential sandwich `1 - e^{-B} < 1 - (1 - B/m)^m ≤ B`
   (strict upper bound for `m ≥ 2`, `0 < B < m`), the unchained parallel `Θ(1)` negative control,
   and an exact Pythagorean `SO(2, ℚ)` telescoping witness.
3. **Fixed-ring trivial-time obstruction vs. moving-twist transport:** For `r ≥ 2`, `d ≥ 1`,
   `N = (r² - 1) d ≥ 3`, proves `λ^d = λ^{r² d} ↔ λ^N = 1` (`λ ≠ 0`), the exact discreteness gap
   `‖e^{2πi/N} - 1‖ = 2 sin(π/N) > 0`, and connectedness rigidity (`f : ℝ → ℂ` continuous, `f 0 = 1`,
   `∀ t, f(t)^N = 1` ⇒ `∀ t, f t = 1`), contrasted with the `r = 1` negative control, the continuous
   moving-twist family `t ↦ e^{i ω t}` (`ω = 2π/3`) with group law and `[r]*`-intertwining, and
   exact arbitrary-rank `ZMod p` Heisenberg–Weil twist-shift conjugation `W_θ T_a W_{-θ} = ζ^{θ·a} T_a`.

**Intuition:** Commuting registers and fixed gradings constrain the dynamics. Couplings, chains and
moving twists can restore variation. The algebraic arguments use rings and `⋆`-algebras, with
examples in `M₃(ℂ) ⊗ M₂(ℂ)` and `SO(2, ℚ)`. Real Gibbs weights enter Part 1 and continuous `ℝ → ℂ`
curves enter Part 3.
-/

namespace UniversalRelativityCert.Arithmetic.KMSCommutingNoGoAndMovingTwist

open scoped BigOperators Kronecker Matrix
open Matrix Polynomial

/-! ## Part 1: Extremal KMS Commuting-Register No-Go -/

section Wall3KMS

/-- Positivity of a complex linear functional on a subalgebra `A₀`. -/
def IsPositiveOn {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (A₀ : Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ a ∈ A₀, 0 ≤ (φ (star a * a)).re ∧ (φ (star a * a)).im = 0

/-- Algebraic `KMS_β` relation on `A₀` with modular shift `α`: `φ(a * b) = φ(b * α a)`. -/
def SatisfiesKMSOn {A : Type*} [Ring A] [Algebra ℂ A]
    (A₀ : Subalgebra ℂ A) (α : A → A) (φ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ a ∈ A₀, ∀ b ∈ A₀, φ (a * b) = φ (b * α a)

/-- Right-weighted linear functional `ψ_X(a) := Φ(a * X)`. -/
def weightedFunctional {A : Type*} [Ring A] [Algebra ℂ A]
    (Φ : A →ₗ[ℂ] ℂ) (X : A) : A →ₗ[ℂ] ℂ where
  toFun a := Φ (a * X)
  map_add' a b := by rw [add_mul, map_add]
  map_smul' c a := by simp

/--
**Proved:** The weighted functionals `ψ_X` and `ψ_{1-X}` sum identically to `Φ`.

**Intuition:** Splitting the identity as `X + (1 - X)` decomposes `Φ` into complementary branches.
-/
@[unconditional]
theorem weightedFunctional_add {A : Type*} [Ring A] [Algebra ℂ A]
    (Φ : A →ₗ[ℂ] ℂ) (X : A) :
    weightedFunctional Φ X + weightedFunctional Φ (1 - X) = Φ := by
  ext a
  change Φ (a * X) + Φ (a * (1 - X)) = Φ a
  rw [← map_add, ← mul_add, add_sub_cancel, mul_one]

/-- Positivity of `ψ_X(a) = Φ(a * X)` on `A₀` whenever `X = Y * Y` for self-adjoint `Y`
commuting with `A₀`. -/
@[unconditional]
theorem weightedFunctional_isPositiveOn {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {A₀ : Subalgebra ℂ A} {Φ : A →ₗ[ℂ] ℂ} {X Y : A}
    (hΦpos : ∀ c : A, 0 ≤ (Φ (star c * c)).re ∧ (Φ (star c * c)).im = 0)
    (hX : X = Y * Y) (hYsa : star Y = Y) (hYcomm : ∀ a ∈ A₀, Commute a Y) :
    IsPositiveOn A₀ (weightedFunctional Φ X) := by
  intro a ha
  have heq : star a * a * X = star (Y * a) * (Y * a) := by
    rw [hX, star_mul, hYsa]
    have hca : a * Y = Y * a := hYcomm a ha
    calc
      star a * a * (Y * Y) = star a * (a * Y) * Y := by simp [mul_assoc]
      _ = star a * (Y * a) * Y := by rw [hca]
      _ = star a * Y * (a * Y) := by simp [mul_assoc]
      _ = star a * Y * (Y * a) := by rw [hca]
  change 0 ≤ (Φ (star a * a * X)).re ∧ (Φ (star a * a * X)).im = 0
  rw [heq]; exact hΦpos (Y * a)

/-- If `Φ` satisfies `KMS_β` on `A` and `X` commutes with `α`-invariant `A₀`, then `ψ_X`
satisfies the same `KMS_β` condition on `A₀`. -/
@[unconditional]
theorem weightedFunctional_kms {A : Type*} [Ring A] [Algebra ℂ A]
    {A₀ : Subalgebra ℂ A} {α : A → A} {Φ : A →ₗ[ℂ] ℂ} {X : A}
    (hΦkms : ∀ u v : A, Φ (u * v) = Φ (v * α u))
    (hα_inv : ∀ a ∈ A₀, α a ∈ A₀) (hXcomm : ∀ a ∈ A₀, Commute a X) :
    SatisfiesKMSOn A₀ α (weightedFunctional Φ X) := by
  intro a ha b hb
  change Φ (a * b * X) = Φ (b * α a * X)
  have hcomm : X * α a = α a * X := (hXcomm (α a) (hα_inv a ha)).symm
  calc
    Φ (a * b * X) = Φ (a * (b * X)) := by rw [mul_assoc]
    _ = Φ ((b * X) * α a) := hΦkms a (b * X)
    _ = Φ (b * (X * α a)) := by rw [mul_assoc]
    _ = Φ (b * (α a * X)) := by rw [hcomm]
    _ = Φ (b * α a * X) := by rw [mul_assoc]

/-- Left and right register weightings coincide when `α X = X`. -/
@[unconditional]
theorem weightedFunctional_symm_of_fixed {A : Type*} [Ring A] [Algebra ℂ A]
    {α : A → A} {Φ : A →ₗ[ℂ] ℂ} {X : A}
    (hΦkms : ∀ u v : A, Φ (u * v) = Φ (v * α u)) (hαX : α X = X) (a : A) :
    Φ (X * a) = Φ (a * X) := by
  rw [hΦkms X a, hαX]

/--
**Proved:** Extremal KMS commuting-register no-go. Under `0 ≤ X ≤ 1` witnessed by
self-adjoint square roots `X = Y²`, `1 - X = Z²` commuting with an `α`-invariant subalgebra `A₀`,
if `Φ` is a normalised positive `KMS_β` functional extremal on `A₀`, then `ψ_X` and `ψ_{1-X}` are
positive `KMS_β` functionals summing to `Φ|_{A₀}`, forcing `∀ a ∈ A₀, Φ(a * X) = Φ(X) * Φ(a)`
(zero connected correlation) and `Φ(X) ∈ [0, 1]`.

**Intuition:** Any commuting bounded register splits an extremal KMS state into two KMS branches
that must be scalar multiples of the state itself, ruling out connected correlations.
-/
@[unconditional]
theorem extremal_kms_commuting_nogo {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {A₀ : Subalgebra ℂ A} {α : A → A} {Φ : A →ₗ[ℂ] ℂ} {X Y Z : A}
    (hΦnorm : Φ 1 = 1)
    (hΦpos : ∀ c : A, 0 ≤ (Φ (star c * c)).re ∧ (Φ (star c * c)).im = 0)
    (hΦkms : ∀ u v : A, Φ (u * v) = Φ (v * α u))
    (hα_inv : ∀ a ∈ A₀, α a ∈ A₀) (hαX : α X = X)
    (hXcomm : ∀ a ∈ A₀, Commute a X)
    (hX : X = Y * Y) (hYsa : star Y = Y) (hYcomm : ∀ a ∈ A₀, Commute a Y)
    (h1X : 1 - X = Z * Z) (hZsa : star Z = Z) (hZcomm : ∀ a ∈ A₀, Commute a Z)
    (hext : ∀ ψ : A →ₗ[ℂ] ℂ,
      IsPositiveOn A₀ ψ → IsPositiveOn A₀ (Φ - ψ) → SatisfiesKMSOn A₀ α ψ →
      ∃ c : ℂ, ∀ a ∈ A₀, ψ a = c * Φ a) :
    IsPositiveOn A₀ (weightedFunctional Φ X) ∧
    IsPositiveOn A₀ (weightedFunctional Φ (1 - X)) ∧
    SatisfiesKMSOn A₀ α (weightedFunctional Φ X) ∧
    SatisfiesKMSOn A₀ α (weightedFunctional Φ (1 - X)) ∧
    (∀ a ∈ A₀, weightedFunctional Φ X a + weightedFunctional Φ (1 - X) a = Φ a) ∧
    (∀ a ∈ A₀, Φ (X * a) = Φ (a * X)) ∧
    (∀ a ∈ A₀, Φ (a * X) = Φ X * Φ a) ∧
    (∀ a ∈ A₀, Φ (a * X) - Φ a * Φ X = 0) ∧
    (0 ≤ (Φ X).re ∧ (Φ X).re ≤ 1 ∧ (Φ X).im = 0) := by
  have hposX := weightedFunctional_isPositiveOn hΦpos hX hYsa hYcomm
  have hpos1X := weightedFunctional_isPositiveOn hΦpos h1X hZsa hZcomm
  have hsum := weightedFunctional_add Φ X
  have hsub_eq : Φ - weightedFunctional Φ X = weightedFunctional Φ (1 - X) := by
    ext a; change Φ a - Φ (a * X) = Φ (a * (1 - X)); rw [mul_sub, mul_one, map_sub]
  have h1Xcomm : ∀ a ∈ A₀, Commute a (1 - X) := fun a ha =>
    (Commute.one_right a).sub_right (hXcomm a ha)
  have hkmsX := weightedFunctional_kms hΦkms hα_inv hXcomm
  have hkms1X := weightedFunctional_kms hΦkms hα_inv h1Xcomm
  have hdom : IsPositiveOn A₀ (Φ - weightedFunctional Φ X) := by rw [hsub_eq]; exact hpos1X
  obtain ⟨c, hc⟩ := hext (weightedFunctional Φ X) hposX hdom hkmsX
  have hc_val : c = Φ X := by
    have h1 := hc 1 A₀.one_mem; simp [weightedFunctional, hΦnorm] at h1; exact h1.symm
  have hfac : ∀ a ∈ A₀, Φ (a * X) = Φ X * Φ a := fun a ha => by
    simpa [weightedFunctional, hc_val] using hc a ha
  have hXlo : 0 ≤ (Φ X).re ∧ (Φ X).im = 0 := by simpa [weightedFunctional] using hposX 1 A₀.one_mem
  have hXhi : (Φ X).re ≤ 1 := by
    have hre : 0 ≤ (Φ (1 - X)).re := by simpa [weightedFunctional] using (hpos1X 1 A₀.one_mem).1
    rw [map_sub, hΦnorm, Complex.sub_re, Complex.one_re] at hre; linarith
  exact ⟨hposX, hpos1X, hkmsX, hkms1X,
    fun a _ => congrArg (fun f : A →ₗ[ℂ] ℂ => f a) hsum,
    fun a _ => weightedFunctional_symm_of_fixed hΦkms hαX a,
    hfac, fun a ha => by rw [hfac a ha, mul_comm, sub_self], ⟨hXlo.1, hXhi, hXlo.2⟩⟩

/-- Elementary matrix unit `E_{ij}` in `Matrix (Fin n) (Fin n) ℂ`. -/
def matUnit {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r s => if r = i ∧ s = j then 1 else 0

lemma matUnit_mul_apply {n : ℕ} (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) (r s : Fin n) :
    (M * matUnit i j) r s = if s = j then M r i else 0 := by
  by_cases hs : s = j <;> simp [Matrix.mul_apply, matUnit, hs]

lemma mul_matUnit_trace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    Matrix.trace (M * matUnit i j) = M j i := by
  simp [Matrix.trace, Matrix.diag, matUnit_mul_apply]

/-- Linear functional `a ↦ tr(ρ * a)` on finite complex matrices over any index type `ι`. -/
def traceState {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] ℂ where
  toFun a := Matrix.trace (ρ * a)
  map_add' a b := by rw [mul_add, Matrix.trace_add]
  map_smul' c a := by simp

/-- Finite Gibbs modular shift `α(a) := ρ * a * ρinv`. -/
def gibbsShift {n : ℕ} (ρ ρinv a : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ρ * a * ρinv

/--
**Proved:** For any `ρ, ρinv ∈ M_n(ℂ)` with `ρinv * ρ = 1`, `traceState ρ` satisfies the exact
algebraic KMS condition `φ(a b) = φ(b (ρ a ρinv))`.

**Intuition:** Cyclicity of the trace moves `ρ` past `a` and `b`, generating `σ_{iβ}(a) = e^{-βH} a e^{βH}`.
-/
@[unconditional]
theorem gibbs_traceState_kms {n : ℕ} (ρ ρinv : Matrix (Fin n) (Fin n) ℂ)
    (hρL : ρinv * ρ = 1) (a b : Matrix (Fin n) (Fin n) ℂ) :
    traceState ρ (a * b) = traceState ρ (b * gibbsShift ρ ρinv a) := by
  change Matrix.trace (ρ * (a * b)) = Matrix.trace (ρ * (b * (ρ * a * ρinv)))
  calc
    Matrix.trace (ρ * (a * b))
        = Matrix.trace ((a * b) * ρ) := Matrix.trace_mul_comm ρ (a * b)
    _ = Matrix.trace (b * (ρ * a)) := by
        rw [Matrix.mul_assoc a b ρ, Matrix.trace_mul_comm a (b * ρ), ← Matrix.mul_assoc]
    _ = Matrix.trace ((ρinv * ρ) * b * ρ * a) := by rw [hρL, Matrix.one_mul, Matrix.mul_assoc]
    _ = Matrix.trace (ρinv * (ρ * b * ρ * a)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace ((ρ * b * ρ * a) * ρinv) := Matrix.trace_mul_comm ρinv _
    _ = Matrix.trace (ρ * (b * (ρ * a * ρinv))) := by simp [Matrix.mul_assoc]

/--
**Proved:** Extremality (uniqueness up to scalar) of finite Gibbs KMS states: for any invertible
`ρ ∈ M_n(ℂ)` (`n ≥ 1`, inverse `ρinv`), every linear functional `ψ : M_n(ℂ) →ₗ[ℂ] ℂ` satisfying
`ψ(a b) = ψ(b (ρ a ρinv))` is a scalar multiple `c • traceState ρ`.

**Intuition:** On the simple matrix algebra `M_n(ℂ)`, the KMS condition forces `ρinv * σ` into
the trivial centre `ℂ · I`.
-/
@[unconditional]
theorem gibbs_traceState_extremal {n : ℕ} (hn : 0 < n) (ρ ρinv : Matrix (Fin n) (Fin n) ℂ)
    (hρL : ρinv * ρ = 1) (hρR : ρ * ρinv = 1)
    (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ)
    (hkms : ∀ a b, ψ (a * b) = ψ (b * gibbsShift ρ ρinv a)) :
    ∃ c : ℂ, ∀ a, ψ a = c * traceState ρ a := by
  let σ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ψ (matUnit j i)
  have hrepr : ∀ M : Matrix (Fin n) (Fin n) ℂ, ψ M = Matrix.trace (σ * M) := by
    intro M
    have hM : M = ∑ i : Fin n, ∑ j : Fin n, M i j • matUnit i j := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit, Matrix.of_apply]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro c _ hc; simp [hc.symm]
        · simp
      · intro x _ hx; exact Finset.sum_eq_zero fun c _ => by simp [hx.symm]
      · simp
    conv_lhs => rw [hM]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.diag, Matrix.mul_apply, σ, mul_comm]
  have hcomm_mat : ∀ a : Matrix (Fin n) (Fin n) ℂ, (ρinv * σ) * a = a * (ρinv * σ) := by
    intro a
    have hmat : σ * a = gibbsShift ρ ρinv a * σ := by
      ext r s
      have h := hkms a (matUnit s r)
      rw [hrepr, hrepr] at h
      have hL : Matrix.trace (σ * (a * matUnit s r)) = (σ * a) r s := by
        rw [← Matrix.mul_assoc, mul_matUnit_trace]
      have hR : Matrix.trace (σ * (matUnit s r * gibbsShift ρ ρinv a)) =
          (gibbsShift ρ ρinv a * σ) r s := by
        have hassoc : Matrix.trace (σ * (matUnit s r * gibbsShift ρ ρinv a)) =
            Matrix.trace ((gibbsShift ρ ρinv a * σ) * matUnit s r) := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
        rw [hassoc, mul_matUnit_trace]
      rwa [hL, hR] at h
    have hmul : ρinv * (σ * a) = ρinv * (gibbsShift ρ ρinv a * σ) := congrArg (ρinv * ·) hmat
    have hsimp : ρinv * (gibbsShift ρ ρinv a * σ) = a * (ρinv * σ) := by
      change ρinv * (ρ * a * ρinv * σ) = a * (ρinv * σ)
      calc
        ρinv * (ρ * a * ρinv * σ) = (ρinv * ρ) * a * (ρinv * σ) := by simp [Matrix.mul_assoc]
        _ = a * (ρinv * σ) := by rw [hρL, Matrix.one_mul]
    rwa [← Matrix.mul_assoc, hsimp] at hmul
  let C : Matrix (Fin n) (Fin n) ℂ := ρinv * σ
  let i0 : Fin n := ⟨0, hn⟩
  set c0 : ℂ := C i0 i0 with hc0
  refine ⟨c0, fun a => ?_⟩
  have hCdiag : ∀ i j : Fin n, C i j = if i = j then c0 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      have h := congrFun (congrFun (hcomm_mat (matUnit i0 i)) i0) i
      have hL : (C * matUnit i0 i) i0 i = c0 := by simp [matUnit_mul_apply, hc0]
      have hR : (matUnit i0 i * C) i0 i = C i i := by simp [Matrix.mul_apply, matUnit]
      exact (by rwa [hL, hR] at h : c0 = C i i).symm
    · simp only [hij, ite_false]
      have h := congrFun (congrFun (hcomm_mat (matUnit j j)) i) j
      have hL : (C * matUnit j j) i j = C i j := by simp [matUnit_mul_apply]
      have hR : (matUnit j j * C) i j = 0 := by simp [Matrix.mul_apply, matUnit, hij]
      rwa [hL, hR] at h
  have hCeq : C = c0 • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hCdiag]; split_ifs <;> simp
  have hσeq : σ = c0 • ρ := by
    calc
      σ = (ρ * ρinv) * σ := by rw [hρR, Matrix.one_mul]
      _ = ρ * C := by simp [C, Matrix.mul_assoc]
      _ = ρ * (c0 • (1 : Matrix (Fin n) (Fin n) ℂ)) := by rw [hCeq]
      _ = c0 • ρ := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [hrepr a, hσeq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; rfl

/-- Concrete `M₃(ℂ)` Hamiltonian levels `H = diag(0, 1, 3)`. -/
def waveAVHamiltonian : Fin 3 → ℝ := ![0, 1, 3]

/-- Gibbs partition function `Z(β) = ∑_{i=0}^{2} e^{-β H_i}`. -/
noncomputable def waveAVPartition (β : ℝ) : ℝ :=
  ∑ i : Fin 3, Real.exp (-β * waveAVHamiltonian i)

/-- Diagonal Gibbs density matrix `ρ_β = diag(e^{-β H_i} / Z(β))` on `M₃(ℂ)`. -/
noncomputable def waveAVGibbs (β : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i => ((Real.exp (-β * waveAVHamiltonian i) / waveAVPartition β : ℝ) : ℂ)

/-- Explicit inverse of `waveAVGibbs β`. -/
noncomputable def waveAVGibbsInv (β : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i => ((waveAVPartition β / Real.exp (-β * waveAVHamiltonian i) : ℝ) : ℂ)

/-- Non-diagonal register state `τ = [[3/5, 1/5], [1/5, 2/5]]` on `M₂(ℂ)`. -/
noncomputable def waveAVRegState : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(3 / 5 : ℂ), (1 / 5 : ℂ); (1 / 5 : ℂ), (2 / 5 : ℂ)]

/-- Commuting register observable `R = [[1/2, 1/4], [1/4, 1/2]]` on `M₂(ℂ)`. -/
noncomputable def waveAVRegObs : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), (1 / 4 : ℂ); (1 / 4 : ℂ), (1 / 2 : ℂ)]

lemma waveAVGibbs_inv_left (β : ℝ) : waveAVGibbsInv β * waveAVGibbs β = 1 := by
  have hZ : 0 < waveAVPartition β :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  simp only [waveAVGibbsInv, waveAVGibbs, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i
  rw [← Complex.ofReal_mul]
  have h1 : waveAVPartition β / Real.exp (-β * waveAVHamiltonian i) *
      (Real.exp (-β * waveAVHamiltonian i) / waveAVPartition β) = 1 := by
    field_simp [ne_of_gt hZ, ne_of_gt (Real.exp_pos _)]
  rw [h1, Complex.ofReal_one]

/--
**Proved:** Finite `M₃(ℂ) ⊗ M₂(ℂ)` Gibbs commuting-register witness: for every `β : ℝ`, `ρ_β` and
`τ` have trace `1`, `X = I₃ ⊗ R` commutes with all `a ⊗ I₂`, and the product KMS state
`tr((ρ_β ⊗ τ) ·)` has identically zero connected correlation
`Φ((a ⊗ I₂) X) - Φ(a ⊗ I₂) Φ(X) = 0`.

**Intuition:** Concrete realisation of the commuting-register factorisation on `M₃(ℂ) ⊗ M₂(ℂ)`.
-/
@[unconditional]
theorem waveAV_wall3_gibbs_witness (β : ℝ) :
    let Φ := traceState (waveAVGibbs β ⊗ₖ waveAVRegState)
    let X := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ waveAVRegObs
    Matrix.trace (waveAVGibbs β) = 1 ∧
    Matrix.trace waveAVRegState = 1 ∧
    (∀ a : Matrix (Fin 3) (Fin 3) ℂ,
      Commute (a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) X) ∧
    (∀ a : Matrix (Fin 3) (Fin 3) ℂ,
      Φ ((a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * X) =
      Φ X * Φ (a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
    (∀ a : Matrix (Fin 3) (Fin 3) ℂ,
      Φ ((a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * X) -
      Φ (a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Φ X = 0) := by
  have hZpos : 0 < waveAVPartition β :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have htrρ : Matrix.trace (waveAVGibbs β) = 1 := by
    simp only [waveAVGibbs, Matrix.trace_diagonal, ← Complex.ofReal_sum]
    have hsum : (∑ i : Fin 3, Real.exp (-β * waveAVHamiltonian i) / waveAVPartition β) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      change waveAVPartition β * (waveAVPartition β)⁻¹ = 1
      exact mul_inv_cancel₀ (ne_of_gt hZpos)
    rw [hsum, Complex.ofReal_one]
  have htrτ : Matrix.trace waveAVRegState = 1 := by
    simp [waveAVRegState, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
  have hcomm : ∀ a : Matrix (Fin 3) (Fin 3) ℂ,
      Commute (a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
        ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ waveAVRegObs) := fun a => by
    change (a ⊗ₖ 1) * (1 ⊗ₖ waveAVRegObs) = (1 ⊗ₖ waveAVRegObs) * (a ⊗ₖ 1)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hfac : ∀ a : Matrix (Fin 3) (Fin 3) ℂ,
      traceState (waveAVGibbs β ⊗ₖ waveAVRegState)
        ((a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ waveAVRegObs)) =
      traceState (waveAVGibbs β ⊗ₖ waveAVRegState)
        ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ waveAVRegObs) *
      traceState (waveAVGibbs β ⊗ₖ waveAVRegState)
        (a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := fun a => by
    simp only [traceState, LinearMap.coe_mk, AddHom.coe_mk,
      ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, htrρ, htrτ, mul_one, one_mul]
    rw [mul_comm]
  exact ⟨htrρ, htrτ, hcomm, hfac, fun a => by rw [hfac a, mul_comm, sub_self]⟩

/--
**Proved:** Non-extremal `β`-KMS violation counterexample on `M₃(ℂ) ⊗ M₂(ℂ)`: for every `β > 0`,
`Φ_ent = (1/2)(ρ_β ⊗ |0⟩⟨0| + ρ_{2β} ⊗ |1⟩⟨1|)` violates the uncoupled `β`-KMS condition when
conditioned on `I₃ ⊗ |1⟩⟨1|` at `(E₀₁, E₁₀)`.

**Intuition:** Dropping extremality lets the register select between temperatures `β` and `2β`,
breaking the single-temperature `β`-KMS relation on the system algebra.
-/
@[unconditional]
theorem waveAV_nonextremal_kms_violation {β : ℝ} (hβ : 0 < β) :
    let P₀ : Matrix (Fin 2) (Fin 2) ℂ := matUnit 0 0
    let P₁ : Matrix (Fin 2) (Fin 2) ℂ := matUnit 1 1
    let Φ_ent := traceState ((1 / 2 : ℂ) • (waveAVGibbs β ⊗ₖ P₀ + waveAVGibbs (2 * β) ⊗ₖ P₁))
    let a : Matrix (Fin 3) (Fin 3) ℂ := matUnit 0 1
    let b : Matrix (Fin 3) (Fin 3) ℂ := matUnit 1 0
    let σa : Matrix (Fin 3) (Fin 3) ℂ := gibbsShift (waveAVGibbs β) (waveAVGibbsInv β) a
    let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let I₃ : Matrix (Fin 3) (Fin 3) ℂ := 1
    Φ_ent (((a ⊗ₖ I₂) * (b ⊗ₖ I₂)) * (I₃ ⊗ₖ P₁)) ≠
    Φ_ent (((b ⊗ₖ I₂) * (σa ⊗ₖ I₂)) * (I₃ ⊗ₖ P₁)) := by
  intro P₀ P₁ Φ_ent a b σa I₂ I₃
  have hZβ : 0 < waveAVPartition β :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ2β : 0 < waveAVPartition (2 * β) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hP01 : P₀ * P₁ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, P₁, matUnit, Matrix.mul_apply]
  have hP11 : P₁ * P₁ = P₁ := by ext i j; fin_cases i <;> fin_cases j <;> simp [P₁, matUnit, Matrix.mul_apply]
  have htrP1 : Matrix.trace P₁ = 1 := by simp [P₁, matUnit, Matrix.trace, Matrix.diag]
  have heval : ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
      Φ_ent ((M ⊗ₖ I₂) * (I₃ ⊗ₖ P₁)) = (1 / 2 : ℂ) * Matrix.trace (waveAVGibbs (2 * β) * M) := by
    intro M
    have hMP : (M ⊗ₖ I₂) * (I₃ ⊗ₖ P₁) = M ⊗ₖ P₁ := by
      rw [← Matrix.mul_kronecker_mul]; simp [I₂, I₃]
    simp only [Φ_ent, traceState, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, add_mul, Matrix.trace_add, hMP]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP01, hP11]
    simp [Matrix.trace_kronecker, htrP1]
  rw [show (a ⊗ₖ I₂) * (b ⊗ₖ I₂) = (a * b) ⊗ₖ I₂ by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      show (b ⊗ₖ I₂) * (σa ⊗ₖ I₂) = (b * σa) ⊗ₖ I₂ by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      heval (a * b), heval (b * σa)]
  have hL : Matrix.trace (waveAVGibbs (2 * β) * (a * b)) =
      ((Real.exp (0 : ℝ) / waveAVPartition (2 * β) : ℝ) : ℂ) := by
    simp [waveAVGibbs, waveAVHamiltonian, a, b, matUnit, Matrix.trace, Matrix.diag,
      Fin.sum_univ_three, Matrix.mul_apply]
  have hR : Matrix.trace (waveAVGibbs (2 * β) * (b * σa)) =
      ((Real.exp (-β) / waveAVPartition (2 * β) : ℝ) : ℂ) := by
    simp only [σa, gibbsShift, waveAVGibbs, waveAVGibbsInv, waveAVHamiltonian, a, b, matUnit,
      Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.of_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, and_self, and_false, false_and, Fin.reduceEq,
      mul_zero, Real.exp_zero, neg_mul, mul_one, zero_mul, one_mul, add_zero, zero_add]
    push_cast
    have hZβ_ne : (waveAVPartition β : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hZβ
    have hmβ_ne : Complex.exp (-(β : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hsplit : Complex.exp (-(2 * (β : ℂ))) = Complex.exp (-(β : ℂ)) * Complex.exp (-(β : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hsplit]
    field_simp [hZβ_ne, hmβ_ne]
  rw [hL, hR]
  intro heq
  have hreal : Real.exp (0 : ℝ) / waveAVPartition (2 * β) =
      Real.exp (-β) / waveAVPartition (2 * β) :=
    Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) heq)
  linarith [Real.exp_injective ((div_left_inj₀ (ne_of_gt hZ2β)).mp hreal)]

end Wall3KMS

/-! ## Part 2: `m`-Step Chained Lift `1/m` Suppression vs. Unchained Parallel Control -/

section ChainedSuppression

/-- Left-composed ordered product `L (m-1) * ⋯ * L 0` in any monoid `M`. -/
def chainProd {M : Type*} [Monoid M] : ℕ → (ℕ → M) → M
  | 0, _ => 1
  | m + 1, L => L m * chainProd m L

/-- Suffix product `L (m-1) * ⋯ * L (j+1)` starting above index `j`. -/
def chainSuffix {M : Type*} [Monoid M] (m j : ℕ) (L : ℕ → M) : M :=
  chainProd (m - (j + 1)) (fun k => L (j + 1 + k))

lemma chainSuffix_succ {M : Type*} [Monoid M] {m j : ℕ} (hj : j < m) (L : ℕ → M) :
    chainSuffix (m + 1) j L = L m * chainSuffix m j L := by
  unfold chainSuffix
  rw [show m + 1 - (j + 1) = (m - (j + 1)) + 1 by omega, chainProd]
  congr 2; omega

/--
**Proved:** Exact noncommutative telescoping identity for `m`-fold products in any ring `M`.

**Intuition:** Each step defect `Lt j - L j` propagates forward through the perturbed suffix and
backward through the unperturbed prefix.
-/
@[unconditional]
theorem chainProd_sub_eq_telescope {M : Type*} [Ring M] (m : ℕ) (L Lt : ℕ → M) :
    chainProd m Lt - chainProd m L =
      ∑ j ∈ Finset.range m, chainSuffix m j Lt * (Lt j - L j) * chainProd j L := by
  induction m with
  | zero => simp [chainProd]
  | succ m ih =>
    rw [Finset.sum_range_succ, chainProd, chainProd]
    have hsplit : Lt m * chainProd m Lt - L m * chainProd m L =
        Lt m * (chainProd m Lt - chainProd m L) + (Lt m - L m) * chainProd m L := by noncomm_ring
    rw [hsplit, ih, Finset.mul_sum,
      show chainSuffix (m + 1) m Lt * (Lt m - L m) * chainProd m L =
        (Lt m - L m) * chainProd m L by simp [chainSuffix, chainProd]]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [chainSuffix_succ (Finset.mem_range.mp hj) Lt, mul_assoc, mul_assoc, mul_assoc]

/--
**Proved:** Uniform chained error-budget bound: if `m ≥ 1` step errors equal `e` and sum to `≤ B`,
then `m * e ≤ B` and `e ≤ B / m`.

**Intuition:** Chaining `m` lifts under one cumulative budget forces per-step error down as `1/m`.
-/
@[unconditional]
theorem chained_uniform_budget_bound {m : ℕ} (hm : 1 ≤ m) {err : ℕ → ℝ} {e B : ℝ}
    (hunif : ∀ j ∈ Finset.range m, err j = e) (hsum : ∑ j ∈ Finset.range m, err j ≤ B) :
    (m : ℝ) * e ≤ B ∧ e ≤ B / m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hme : (m : ℝ) * e ≤ B := by
    have hs : ∑ j ∈ Finset.range m, err j = (m : ℝ) * e := by
      rw [Finset.sum_congr rfl hunif, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  exact ⟨hme, (le_div_iff₀ hmpos).mpr (by linarith)⟩

/--
**Proved:** Bernoulli/exponential sandwich for `m`-step chained contraction error: for `1 ≤ m`
and `0 < B < m`, `1 - e^{-B} < 1 - (1 - B/m)^m ≤ B`, strictly `< B` for every `m ≥ 2`.

**Intuition:** Compounding `m` steps each shrunk by `B/m` stays strictly below `B` (`m ≥ 2`) and
approaches `1 - e^{-B}` from above.
-/
@[unconditional]
theorem chained_bernoulli_exp_sandwich {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hBpos : 0 < B)
    (hBlt : B < m) :
    1 - Real.exp (-B) < 1 - (1 - B / m) ^ m ∧
    1 - (1 - B / m) ^ m ≤ B ∧
    (2 ≤ m → 1 - (1 - B / m) ^ m < B) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hxpos : 0 < B / m := div_pos hBpos hmpos
  have h1x_pos : 0 < 1 - B / m := by linarith [(div_lt_one hmpos).mpr hBlt]
  have hexp_lt : (1 - B / m) ^ m < Real.exp (-B) := by
    have hstep : 1 - B / m < Real.exp (-(B / m)) := by
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hxpos))]
    calc
      (1 - B / m) ^ m < (Real.exp (-(B / m))) ^ m :=
        pow_lt_pow_left₀ hstep (le_of_lt h1x_pos) (by omega : m ≠ 0)
      _ = Real.exp ((m : ℝ) * (-(B / m))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-B) := by field_simp [ne_of_gt hmpos]
  have hbern : ∀ k : ℕ, 1 - (k : ℝ) * (B / m) ≤ (1 - B / m) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast; rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih (le_of_lt h1x_pos), sq_nonneg (B / m),
        Nat.cast_nonneg (α := ℝ) k]
  have hbern_strict : ∀ k : ℕ, 2 ≤ k → 1 - (k : ℝ) * (B / m) < (1 - B / m) ^ k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => push_cast; nlinarith [sq_pos_of_pos hxpos]
    | succ k hk ih =>
      push_cast; rw [pow_succ]
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      nlinarith [mul_lt_mul_of_pos_right ih h1x_pos, sq_pos_of_pos hxpos]
  have hmul : (m : ℝ) * (B / m) = B := by field_simp [ne_of_gt hmpos]
  exact ⟨by linarith, by linarith [hbern m], fun hm2 => by linarith [hbern_strict m hm2]⟩

/--
**Proved:** Unchained parallel negative control: `m ≥ 1` independent copies each with error `B > 0`
have average `B` (ratio `1`), total `m B > B` for `m ≥ 2`, and separation ratio `m` vs. `B / m`.

**Intuition:** Without sequential chaining, errors stay `Θ(1)` per copy with zero `1/m` suppression.
-/
@[unconditional]
theorem unchained_parallel_negative_control {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hBpos : 0 < B) :
    let parAvg := (∑ _j ∈ Finset.range m, B) / m
    let parSum := ∑ _j ∈ Finset.range m, B
    parAvg = B ∧ parAvg / B = 1 ∧ (2 ≤ m → B < parSum) ∧ parAvg / (B / m) = (m : ℝ) := by
  intro parAvg parSum
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsum : parSum = (m : ℝ) * B := by simp [parSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have havg : parAvg = B := by change parSum / m = B; rw [hsum]; field_simp [ne_of_gt hmpos]
  refine ⟨havg, by rw [havg, div_self (ne_of_gt hBpos)], fun hm2 => ?_, by
    rw [havg]; field_simp [ne_of_gt hmpos, ne_of_gt hBpos]⟩
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [hsum]; nlinarith

/-- Exact rational Pythagorean rotation `R(t) ∈ SO(2, ℚ)`. -/
def pythagRot (t : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(1 - t ^ 2) / (1 + t ^ 2), -(2 * t) / (1 + t ^ 2);
     (2 * t) / (1 + t ^ 2), (1 - t ^ 2) / (1 + t ^ 2)]

/-- Every `pythagRot t` lies in `SO(2, ℚ)`: `R(t)ᵀ R(t) = 1` and `det R(t) = 1`. -/
@[unconditional]
theorem pythagRot_mem_SO2 (t : ℚ) :
    (pythagRot t)ᵀ * pythagRot t = 1 ∧ (pythagRot t).det = 1 := by
  have hd : (1 : ℚ) + t ^ 2 ≠ 0 := by positivity
  refine ⟨?_, by simp [pythagRot, Matrix.det_fin_two]; field_simp [hd]; ring⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pythagRot, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hd] <;> ring

/--
**Proved:** Exact Pythagorean `SO(2, ℚ)` telescoping witness:
for `L j := pythagRot (1 / (j + 2))` and `Lt j := (1 - B/m) • L j`, every `L j ∈ SO(2, ℚ)`,
`chainProd m L - chainProd m Lt = (1 - (1 - B/m)^m) • chainProd m L`, and the direct difference
equals the exact `m`-term telescoping sum.

**Intuition:** Exact-arithmetic rotation chain witnessing `1/m` contraction scaling with zero rounding.
-/
@[unconditional]
theorem pythagorean_so2_telescoping_witness (m : ℕ) (B : ℚ) :
    let L : ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun j => pythagRot (1 / ((j : ℚ) + 2))
    let Lt : ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun j => (1 - B / (m : ℚ)) • L j
    (∀ j, (L j)ᵀ * L j = 1 ∧ (L j).det = 1) ∧
    chainProd m Lt = (1 - B / (m : ℚ)) ^ m • chainProd m L ∧
    chainProd m L - chainProd m Lt = (1 - (1 - B / (m : ℚ)) ^ m) • chainProd m L ∧
    chainProd m Lt - chainProd m L =
      ∑ j ∈ Finset.range m, chainSuffix m j Lt * (Lt j - L j) * chainProd j L := by
  intro L Lt
  have hpow : ∀ k : ℕ, chainProd k Lt = (1 - B / (m : ℚ)) ^ k • chainProd k L := fun k => by
    induction k with
    | zero => simp [chainProd]
    | succ k ih =>
      simp only [chainProd, Lt, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [pow_succ, mul_comm ((1 - B / (m : ℚ)) ^ k)]
  exact ⟨fun _ => pythagRot_mem_SO2 _, hpow m, by rw [hpow m, sub_smul, one_smul],
    chainProd_sub_eq_telescope m L Lt⟩

end ChainedSuppression

/-! ## Part 3: Fixed-Ring Trivial-Time Obstruction vs. Moving-Twist Transport -/

section Wall5MovingTwist

/--
**Proved:** Fixed-ring degree-scaling law: for `r ≥ 2`, `d ≥ 1`, `N = (r² - 1) d`, we have `N ≥ 3`,
`λ^{r² d} - λ^d = λ^d (λ^N - 1)`, and for every `λ ≠ 0`, `λ^d = λ^{r² d} ↔ λ^N = 1`.

**Intuition:** Degree-`r²` compatibility on a fixed graded ring traps any nonzero scalar weight in `μ_N`.
-/
@[unconditional]
theorem wall5_fixed_ring_root_equation {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    let N := (r ^ 2 - 1) * d
    3 ≤ N ∧
    (∀ lam : ℂ, lam ^ (r ^ 2 * d) - lam ^ d = lam ^ d * (lam ^ N - 1)) ∧
    (∀ lam : ℂ, lam ≠ 0 → (lam ^ d = lam ^ (r ^ 2 * d) ↔ lam ^ N = 1)) := by
  intro N
  have hr2 : 4 ≤ r ^ 2 := by nlinarith
  have hN3 : 3 ≤ N := calc
    3 = 3 * 1 := by omega
    _ ≤ (r ^ 2 - 1) * d := Nat.mul_le_mul (by omega) hd
  have hexp : d + N = r ^ 2 * d := calc
    d + (r ^ 2 - 1) * d = 1 * d + (r ^ 2 - 1) * d := by rw [one_mul]
    _ = (1 + (r ^ 2 - 1)) * d := (add_mul 1 (r ^ 2 - 1) d).symm
    _ = r ^ 2 * d := by rw [show 1 + (r ^ 2 - 1) = r ^ 2 by omega]
  have hpoly : ∀ lam : ℂ, lam ^ (r ^ 2 * d) - lam ^ d = lam ^ d * (lam ^ N - 1) := fun lam => by
    rw [← hexp, pow_add]; ring
  refine ⟨hN3, hpoly, fun lam hlam => ?_⟩
  have hld : lam ^ d ≠ 0 := pow_ne_zero d hlam
  exact ⟨fun heq => sub_eq_zero.mp ((mul_eq_zero.mp (by rw [← hpoly lam, heq, sub_self])).resolve_left hld),
    fun h1 => (sub_eq_zero.mp (by rw [hpoly lam, h1, sub_self, mul_zero])).symm⟩

/--
**Proved:** Discreteness gap of `μ_N`: for `N ≥ 2`, `‖e^{2πi/N} - 1‖ = 2 sin(π/N) > 0`.

**Intuition:** Every nontrivial `N`-th root of unity sits at a strictly positive chord distance from `1`.
-/
@[unconditional]
theorem root_of_unity_discreteness_gap {N : ℕ} (hN : 2 ≤ N) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) - 1‖ = 2 * Real.sin (Real.pi / (N : ℝ)) ∧
    0 < 2 * Real.sin (Real.pi / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set θ : ℝ := Real.pi / (N : ℝ)
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hNpos)
      (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < N)))
  have harg : (2 * Real.pi * Complex.I / (N : ℂ)) = (2 * θ : ℝ) * Complex.I := by
    simp only [θ]; push_cast; ring
  have hident : Complex.exp ((2 * θ : ℝ) * Complex.I) - 1 =
      Complex.exp ((θ : ℝ) * Complex.I) * ((2 * Real.sin θ : ℝ) * Complex.I) := by
    have hsub : Complex.exp ((θ : ℝ) * Complex.I) - Complex.exp (-(θ : ℝ) * Complex.I) =
        2 * Real.sin θ * Complex.I := by
      rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    calc
      Complex.exp ((2 * θ : ℝ) * Complex.I) - 1
          = Complex.exp ((θ : ℝ) * Complex.I) *
              (Complex.exp ((θ : ℝ) * Complex.I) - Complex.exp (-(θ : ℝ) * Complex.I)) := by
            rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
              show (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              show (θ : ℂ) * Complex.I + (-(θ : ℂ) * Complex.I) = 0 by ring, Complex.exp_zero]
      _ = Complex.exp ((θ : ℝ) * Complex.I) * ((2 * Real.sin θ : ℝ) * Complex.I) := by
            rw [hsub]; push_cast; rfl
  exact ⟨by rw [harg, hident, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)],
    by linarith⟩

/--
**Proved:** Connectedness rigidity: any continuous `f : ℝ → ℂ` with `f 0 = 1` and
`∀ t, f t ^ N = 1` (`N ≥ 1`) satisfies `∀ t, f t = 1`.

**Intuition:** Connectedness of `ℝ` and discreteness of `μ_N` forbid any continuous escape from `1`.
-/
@[unconditional]
theorem wall5_continuous_root_rigidity {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℂ}
    (hf : Continuous f) (h0 : f 0 = 1) (hpow : ∀ t : ℝ, f t ^ N = 1) :
    ∀ t : ℝ, f t = 1 := by
  let S : Set ℝ := {t : ℝ | f t = 1}
  let U : Set ℂ := {z : ℂ | z ^ N = 1 ∧ z ≠ 1}
  have hU_fin : U.Finite := by
    let P : ℂ[X] := X ^ N - 1
    have hPne : P ≠ 0 := fun hz => by
      have hv := congrArg (Polynomial.eval (0 : ℂ)) hz
      simp [P, zero_pow (by omega : N ≠ 0)] at hv
    refine P.roots.toFinset.finite_toSet.subset fun z hz => ?_
    simp [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot, P, hz.1]
  have hS_open : IsOpen S := by
    rw [← isClosed_compl_iff]
    have hSc : Sᶜ = f ⁻¹' U := by
      ext t; simp only [S, U, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      exact ⟨fun hne => ⟨hpow t, hne⟩, fun h => h.2⟩
    rw [hSc]; exact hU_fin.isClosed.preimage hf
  have huniv : S = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_eq hf continuous_const, hS_open⟩ ⟨0, h0⟩
  intro t; exact (huniv ▸ Set.mem_univ t : t ∈ S)

/--
**Proved:** Fixed-ring negative control at `r = 1`: `(1² - 1) d = 0` and `λ^d = λ^{1² d}` holds for
every `λ : ℂ`.

**Intuition:** Without degree multiplication (`r ≥ 2`), the fixed-ring equation degenerates.
-/
@[unconditional]
theorem wall5_r1_negative_control (d : ℕ) (lam : ℂ) :
    (1 ^ 2 - 1) * d = 0 ∧ lam ^ d = lam ^ (1 ^ 2 * d) := by simp

/-- Continuous moving-twist phase curve `t ↦ e^{i ω t}` on `ℂ`. -/
noncomputable def movingTwist (ω t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))

/--
**Proved:** Moving-twist restoration: `movingTwist ω` is continuous, unit-norm, maps `0 ↦ 1`,
satisfies `f(s + t) = f s * f t` and `(f t)^r = movingTwist (r ω) t`. At `ω = 2π/3 ≠ 0`, `t = 1/4`,
both `movingTwist ω (1/4) ≠ 1` and `(movingTwist ω (1/4))^3 ≠ 1`.

**Intuition:** Allowing the twist line `L_{θ_t}` to move restores continuous, unitary, `[r]*`-intertwining
phase transport escaping the fixed-ring root obstruction.
-/
@[unconditional]
theorem movingTwist_restoration :
    let ω : ℝ := 2 * Real.pi / 3
    Continuous (movingTwist ω) ∧ ω ≠ 0 ∧ movingTwist ω 0 = 1 ∧
    (∀ t : ℝ, ‖movingTwist ω t‖ = 1) ∧
    (∀ s t : ℝ, movingTwist ω (s + t) = movingTwist ω s * movingTwist ω t) ∧
    (∀ (r : ℕ) (t : ℝ), (movingTwist ω t) ^ r = movingTwist ((r : ℝ) * ω) t) ∧
    movingTwist ω (1 / 4 : ℝ) ≠ 1 ∧ (movingTwist ω (1 / 4 : ℝ)) ^ 3 ≠ 1 := by
  intro ω
  have hinter : ∀ (r : ℕ) (t : ℝ), (movingTwist ω t) ^ r = movingTwist ((r : ℝ) * ω) t := fun r t => by
    simp only [movingTwist, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hcube : (movingTwist ω (1 / 4 : ℝ)) ^ 3 = Complex.I := by
    rw [hinter 3 (1 / 4 : ℝ), movingTwist, show Complex.I * ((((3 : ℕ) : ℝ) * ω : ℝ) : ℂ) *
        ((1 / 4 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by simp only [ω]; push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hcube_ne : (movingTwist ω (1 / 4 : ℝ)) ^ 3 ≠ 1 := fun h => by
    have := congrArg Complex.im (hcube.symm.trans h); simp at this
  exact ⟨by unfold movingTwist; fun_prop, by positivity, by simp [movingTwist],
    fun t => by
      rw [movingTwist, show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I],
    fun s t => by simp only [movingTwist, ← Complex.exp_add]; congr 1; push_cast; ring,
    hinter, fun h => hcube_ne (by rw [h, one_pow]), hcube_ne⟩

/-- Discrete cyclotomic character `x ↦ ζ ^ x.val` on `ZMod p`. -/
def zmodChar {p : ℕ} (ζ : ℂ) (x : ZMod p) : ℂ := ζ ^ x.val

/-- Multiplicativity of `zmodChar` whenever `ζ ^ p = 1` (`p ≥ 1`). -/
@[unconditional]
theorem zmodChar_add {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : ζ ^ p = 1) (x y : ZMod p) :
    zmodChar ζ (x + y) = zmodChar ζ x * zmodChar ζ y := by
  unfold zmodChar
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (x.val + y.val) p, pow_add, pow_mul, hζ, one_pow, one_mul]

/-- Arbitrary-rank dot product on `Fin n → ZMod p`. -/
def zmodDot {n p : ℕ} (θ a : Fin n → ZMod p) : ZMod p := ∑ i : Fin n, θ i * a i

/-- Discrete Weyl translation `(T_a f)(x) = f(x - a)` on `(Fin n → ZMod p) → ℂ`. -/
def weylShift {n p : ℕ} (a : Fin n → ZMod p) : Module.End ℂ ((Fin n → ZMod p) → ℂ) where
  toFun f x := f (x - a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Discrete Weyl modulation `(W_θ f)(x) = ζ^{θ·x} f(x)` on `(Fin n → ZMod p) → ℂ`. -/
def weylTwist {n p : ℕ} (ζ : ℂ) (θ : Fin n → ZMod p) : Module.End ℂ ((Fin n → ZMod p) → ℂ) where
  toFun f x := zmodChar ζ (zmodDot θ x) * f x
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]

/--
**Proved:** Exact arbitrary-rank Heisenberg–Weil twist-shift conjugation over `ZMod p`: for any
`p ≥ 1`, `ζ ^ p = 1`, and `θ, a : Fin n → ZMod p`, `W_θ * W_{-θ} = 1` and
`W_θ * T_a * W_{-θ} = ζ^{θ·a} • T_a`.

**Intuition:** Shifting the twist parameter `θ` conjugates `T_a` by the exact cyclotomic phase
`ζ^{θ·a}`, connecting moving twists back to the discrete Heisenberg–Weil algebra.
-/
@[unconditional]
theorem weyl_twist_shift_conjugation {n p : ℕ} [NeZero p] {ζ : ℂ} (hζ : ζ ^ p = 1)
    (θ a : Fin n → ZMod p) :
    weylTwist ζ θ * weylTwist ζ (-θ) = 1 ∧
    weylTwist ζ θ * weylShift a * weylTwist ζ (-θ) =
      zmodChar ζ (zmodDot θ a) • weylShift a := by
  have hdot_neg : ∀ x : Fin n → ZMod p, zmodDot (-θ) x = -zmodDot θ x := fun x => by
    simp [zmodDot, Finset.sum_neg_distrib]
  have hdot_sub : ∀ x y : Fin n → ZMod p, zmodDot θ (x - y) = zmodDot θ x - zmodDot θ y := fun x y => by
    simp [zmodDot, mul_sub, Finset.sum_sub_distrib]
  refine ⟨LinearMap.ext fun f => funext fun x => ?_, LinearMap.ext fun f => funext fun x => ?_⟩
  · change zmodChar ζ (zmodDot θ x) * (zmodChar ζ (zmodDot (-θ) x) * f x) = f x
    rw [← mul_assoc, ← zmodChar_add hζ, hdot_neg x, add_neg_cancel,
      show zmodChar ζ (0 : ZMod p) = 1 by simp [zmodChar], one_mul]
  · change zmodChar ζ (zmodDot θ x) * (zmodChar ζ (zmodDot (-θ) (x - a)) * f (x - a)) =
      zmodChar ζ (zmodDot θ a) * f (x - a)
    rw [← mul_assoc, ← zmodChar_add hζ, hdot_neg (x - a), hdot_sub x a,
      show zmodDot θ x + -(zmodDot θ x - zmodDot θ a) = zmodDot θ a by abel]

end Wall5MovingTwist

/-! ## Headline Theorem -/

/--
**Proved:** Headline bundle of all three unconditional structural pillars:
commuting-register KMS factorisation (`M₃(ℂ) ⊗ M₂(ℂ)` Gibbs witness and non-extremal `β`-KMS
violation), `m`-step chained `1/m` suppression (Bernoulli/exponential sandwich, parallel `Θ(1)`
control, and `SO(2, ℚ)` witness), and fixed-ring obstruction (`N = (r² - 1) d ≥ 3`, discreteness
gap, connectedness rigidity, `r = 1` control) vs. moving-twist restoration and `ZMod p` Weyl
twist-shift conjugation.

**Intuition:** Unifies the commuting-register no-go, chained error suppression, and moving-twist
restoration mechanisms in one strictly unconditional (`𝒱 = ∅`) certificate module.
-/
@[unconditional]
theorem kms_commuting_nogo_and_moving_twist_headline :
    (∀ β : ℝ,
      Matrix.trace (waveAVGibbs β) = 1 ∧
      (∀ a : Matrix (Fin 3) (Fin 3) ℂ,
        traceState (waveAVGibbs β ⊗ₖ waveAVRegState)
          ((a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ waveAVRegObs)) -
        traceState (waveAVGibbs β ⊗ₖ waveAVRegState)
          (a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        traceState (waveAVGibbs β ⊗ₖ waveAVRegState)
          ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ waveAVRegObs) = 0)) ∧
    (∀ β : ℝ, 0 < β →
      traceState ((1 / 2 : ℂ) • (waveAVGibbs β ⊗ₖ matUnit 0 0 +
          waveAVGibbs (2 * β) ⊗ₖ matUnit 1 1))
        (((matUnit 0 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (matUnit 1 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) *
          ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ matUnit 1 1)) ≠
      traceState ((1 / 2 : ℂ) • (waveAVGibbs β ⊗ₖ matUnit 0 0 +
          waveAVGibbs (2 * β) ⊗ₖ matUnit 1 1))
        (((matUnit 1 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (gibbsShift (waveAVGibbs β) (waveAVGibbsInv β) (matUnit 0 1) ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℂ))) *
          ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ matUnit 1 1))) ∧
    (∀ (m : ℕ) (B : ℝ), 1 ≤ m → 0 < B → B < m →
      1 - Real.exp (-B) < 1 - (1 - B / m) ^ m ∧
      1 - (1 - B / m) ^ m ≤ B ∧
      (2 ≤ m → 1 - (1 - B / m) ^ m < B) ∧
      ((∑ _j ∈ Finset.range m, B) / m) / B = 1 ∧
      ((∑ _j ∈ Finset.range m, B) / m) / (B / m) = (m : ℝ)) ∧
    (∀ (m : ℕ) (B : ℚ),
      let L : ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun j => pythagRot (1 / ((j : ℚ) + 2))
      let Lt : ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun j => (1 - B / (m : ℚ)) • L j
      chainProd m L - chainProd m Lt = (1 - (1 - B / (m : ℚ)) ^ m) • chainProd m L ∧
      chainProd m Lt - chainProd m L =
        ∑ j ∈ Finset.range m, chainSuffix m j Lt * (Lt j - L j) * chainProd j L) ∧
    (∀ (r d : ℕ), 2 ≤ r → 1 ≤ d →
      let N : ℕ := (r ^ 2 - 1) * d
      3 ≤ N ∧ 0 < 2 * Real.sin (Real.pi / (N : ℝ)) ∧
      (∀ f : ℝ → ℂ, Continuous f → f 0 = 1 → (∀ t, f t ^ d = f t ^ (r ^ 2 * d)) →
        (∀ t, f t ≠ 0) → ∀ t, f t = 1)) ∧
    (∀ (d : ℕ) (lam : ℂ), (1 ^ 2 - 1) * d = 0 ∧ lam ^ d = lam ^ (1 ^ 2 * d)) ∧
    (movingTwist (2 * Real.pi / 3) (1 / 4 : ℝ) ≠ 1 ∧
      (movingTwist (2 * Real.pi / 3) (1 / 4 : ℝ)) ^ 3 ≠ 1) ∧
    (∀ (n p : ℕ) [NeZero p] (ζ : ℂ), ζ ^ p = 1 →
      ∀ (θ a : Fin n → ZMod p),
        weylTwist ζ θ * weylShift a * weylTwist ζ (-θ) =
          zmodChar ζ (zmodDot θ a) • weylShift a) := by
  refine ⟨fun β => let h := waveAV_wall3_gibbs_witness β; ⟨h.1, h.2.2.2.2⟩,
    fun _ hβ => waveAV_nonextremal_kms_violation hβ,
    fun _ _ hm hB hBlt =>
      let hs := chained_bernoulli_exp_sandwich hm hB hBlt
      let hp := unchained_parallel_negative_control hm hB
      ⟨hs.1, hs.2.1, hs.2.2, hp.2.1, hp.2.2.2⟩,
    fun m B => let hw := pythagorean_so2_telescoping_witness m B; ⟨hw.2.2.1, hw.2.2.2⟩,
    fun r d hr hd => by
      have hlaw := wall5_fixed_ring_root_equation hr hd
      have hN2 : 2 ≤ (r ^ 2 - 1) * d := le_trans (by norm_num : 2 ≤ 3) hlaw.1
      have hgap := root_of_unity_discreteness_gap hN2
      refine ⟨hlaw.1, hgap.2, ?_⟩
      intro f hf h0 heq hne
      exact wall5_continuous_root_rigidity (by omega : 1 ≤ (r ^ 2 - 1) * d) hf h0
        (fun t => (hlaw.2.2 (f t) (hne t)).mp (heq t)),
    wall5_r1_negative_control,
    let hm := movingTwist_restoration; ⟨hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩,
    fun _ _ _ _ hζ θ a => (weyl_twist_shift_conjugation hζ θ a).2⟩

end UniversalRelativityCert.Arithmetic.KMSCommutingNoGoAndMovingTwist
