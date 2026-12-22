import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

set_option autoImplicit false

/-!
# Arbitrary-Rank Discrete Heisenberg–Weil Seesaw, Level-`pn` Scaling, and Connected KMS Correlation

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalisation of three finite discrete algebraic
results:
1. **Arbitrary-rank `(k, r)` discrete Heisenberg–Weil seesaw (`∀ odd prime p, ∀ k, r ≥ 1`):**
   On `V = (Fin k → Fin r → ZMod p) → ℂ`, defines the Weyl shift `T`, phase `W`, and symmetric
   Heisenberg operator `D A B := χ(2⁻¹ ⟨B, A⟩) • (T A ∘ₗ W B)` using `ζ_p = exp(2πi/p)`. Proves
   exact Weyl commutation `W B ∘ₗ T A = χ(⟨B, A⟩) • (T A ∘ₗ W B)`, group laws, unitarity
   (inverses and inner-product preservation), exact Hilbert–Schmidt orthogonality
   `opTrace (T A ∘ₗ W B) = if A = 0 ∧ B = 0 then p^(k*r) else 0`, adjoint `D A B† = D (-A) (-B)`,
   exact Heisenberg cocycle `D A₁ B₁ ∘ₗ D A₂ B₂ = χ(2⁻¹ (⟨B₁, A₂⟩ - ⟨A₁, B₂⟩)) • D (A₁ + A₂) (B₁ + B₂)`,
   quantifier-uniform seesaw duality (`c = 1` across all twists and columns), and negative controls
   showing non-constant column rescaling breaks uniformity.
2. **Exact level-`pn` commutator scaling & `p⁻⁴` residual-plane overlap:**
   Proves `(p * n : ℚ) * E (p⁻¹ • x) (p⁻¹ • y) = (n : ℚ) * E x y / p` for any `ℚ`-bilinear
   pairing `E` (specialised to the 4-coordinate alternating symplectic pairing), verifies that the
   `p`-torsion commutator exponent `n` vanishes identically mod `p` when `p ∣ n` (level `p²`) and
   is non-trivial when `¬ p ∣ n`, defines deck projectors `P_a, Q_b` on `(ZMod p × ZMod p) → ℂ`,
   proves `P_a ∘ₗ Q_b ∘ₗ P_a = p⁻² • P_a`, tensor-square overlap `P₄ a ∘ₗ Q₄ b ∘ₗ P₄ a = p⁻⁴ • P₄ a`
   (`1/81` at `p = 3`, `1/625` at `p = 5`), Gram determinant `1 - p⁻⁴ > 0` (`80/81`, `624/625`),
   and the intertwiner obstruction `RT = p⁻⁴ * RT → RT = 0`.
3. **Explicit non-zero connected KMS correlation beyond commuting registers:**
   For the `p = 3` Weyl witness (`ρ = diag(1/2, 1/3, 1/6)`, `a = T₁ᴴ * W₁`, `X = T₁`), proves
   `trace ρ = 1`, `[X, a] ≠ 0`, `Φ a = 0`, `Φ X = 0`, and
   `Φ (a * X) - Φ a * Φ X = -1/6 + (1/6) * ζ_3 ≠ 0`, contrasted directly with the exact
   vanishing connected correlation for commuting registers on product states.

**Intuition:** Extending the discrete Weyl seesaw uniformly to arbitrary `(k, r)` ranks keeps the
duality scalar locked at `c = 1`, quantifies the residual non-commuting overlap across level-`pn`
descent projectors as `p⁻⁴`, and shows how non-commuting seesaw coupling generates non-zero
connected KMS correlations prohibited in commuting-register product states.

* **Scope:** Finite prime/level algebraic structures over `ZMod p`, `ℚ`, and `ℂ` (plus finite
  `3 × 3` and Kronecker product matrix algebras).
* **Verification status:** Every theorem is unconditional (`𝒱 = ∅`) from standard Lean
  kernel axioms; physical interpretations remain prospective and require derivation from the
  founding datum.
-/

namespace UniversalRelativityCert.Physics.ArbitraryRankDiscreteSeesawAndKMS

open scoped BigOperators Matrix Kronecker

/-!
## Section 1: Primitive `p`-th Root of Unity and Additive Character
-/

/-- The canonical `p`-th root of unity `ζ_p = exp(2πi / p)` in `ℂ`.
-/
noncomputable def zeta (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

/-- The additive character `χ_p(a) = ζ_p^(a.val)` on `ZMod p`.
-/
noncomputable def chi (p : ℕ) (a : ZMod p) : ℂ := (zeta p) ^ a.val

lemma zeta_pow_self {p : ℕ} (hp : p ≠ 0) : (zeta p) ^ p = 1 := by
  unfold zeta; rw [← Complex.exp_nat_mul]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h : (p : ℂ) * (2 * ↑Real.pi * Complex.I / (p : ℂ)) = 2 * ↑Real.pi * Complex.I := by
    field_simp [hpC]
  rw [h, Complex.exp_two_pi_mul_I]

lemma zeta_pow_mod {p : ℕ} (hp : p ≠ 0) (n : ℕ) : (zeta p) ^ (n % p) = (zeta p) ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, zeta_pow_self hp, one_pow, one_mul]

lemma chi_zero (p : ℕ) : chi p 0 = 1 := by unfold chi; simp

lemma chi_add {p : ℕ} (hp : p ≠ 0) (a b : ZMod p) : chi p (a + b) = chi p a * chi p b := by
  unfold chi
  have : NeZero p := ⟨hp⟩
  rw [ZMod.val_add a b, zeta_pow_mod hp, pow_add]

lemma chi_neg_mul {p : ℕ} (hp : p ≠ 0) (a : ZMod p) : chi p (-a) * chi p a = 1 := by
  rw [← chi_add hp, neg_add_cancel, chi_zero]

lemma chi_mul_neg {p : ℕ} (hp : p ≠ 0) (a : ZMod p) : chi p a * chi p (-a) = 1 := by
  rw [mul_comm, chi_neg_mul hp]

lemma chi_neg {p : ℕ} (hp : p ≠ 0) (a : ZMod p) : chi p (-a) = (chi p a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (chi_neg_mul hp a)

lemma star_zeta (p : ℕ) : star (zeta p) = (zeta p)⁻¹ := by
  unfold zeta; rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1; simp [Complex.conj_I, map_ofNat]; ring

lemma star_chi {p : ℕ} (hp : p ≠ 0) (a : ZMod p) : star (chi p a) = chi p (-a) := by
  rw [chi, star_pow, star_zeta, inv_pow, ← chi, ← chi_neg hp]

lemma chi_ne_one {p : ℕ} (hp : 2 ≤ p) {a : ZMod p} (ha : a ≠ 0) : chi p a ≠ 1 := by
  have : NeZero p := ⟨by omega⟩
  have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
  have hlt : a.val < p := ZMod.val_lt a
  unfold chi zeta; rw [← Complex.exp_nat_mul]
  intro h; rcases Complex.exp_eq_one_iff.mp h with ⟨m, hm⟩
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have h1 : (a.val : ℂ) = (p : ℂ) * (m : ℂ) := by
    have hmul : ((a.val : ℂ) / (p : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hm
    exact (div_eq_iff hpC).mp (mul_right_cancel₀ h2piI hmul) |> fun heq => by rwa [mul_comm] at heq
  have hvalZ : (a.val : ℤ) = (p : ℤ) * m := by exact_mod_cast h1
  have hltZ : (a.val : ℤ) < (p : ℤ) := by exact_mod_cast hlt
  have hposZ : (0 : ℤ) < (a.val : ℤ) := by exact_mod_cast hpos
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  have hm_pos : 0 < m := by nlinarith
  nlinarith

lemma chi_sum_eq {p : ℕ} (hp : 2 ≤ p) (a : ZMod p) :
    haveI : NeZero p := ⟨by omega⟩
    ∑ x : ZMod p, chi p (a * x) = if a = 0 then (p : ℂ) else 0 := by
  have : NeZero p := ⟨by omega⟩
  split_ifs with ha
  · simp [ha, chi_zero, ZMod.card p]
  · set S : ℂ := ∑ x : ZMod p, chi p (a * x)
    have hshift : S = chi p a * S := by
      have h1 : S = ∑ x : ZMod p, chi p (a * (x + 1)) := by
        simpa [S] using (Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
          (fun x => chi p (a * x))).symm
      conv_lhs => rw [h1]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_add, mul_one, chi_add (by omega), mul_comm]
    exact (mul_eq_zero.mp (by linear_combination hshift : (1 - chi p a) * S = 0)).resolve_left
      (sub_ne_zero.mpr (chi_ne_one hp ha).symm)

lemma zeta3_cyclotomic : (1 : ℂ) + zeta 3 + (zeta 3) ^ 2 = 0 := by
  have h := chi_sum_eq (p := 3) (by norm_num) (1 : ZMod 3)
  simp only [one_mul, one_ne_zero, ↓reduceIte] at h
  have hfin : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h0 : (0 : ZMod 3).val = 0 := by decide
  have h1 : (1 : ZMod 3).val = 1 := by decide
  have h2 : (2 : ZMod 3).val = 2 := by decide
  rw [hfin, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  simp only [chi, h0, h1, h2, pow_zero, pow_one] at h
  linear_combination h

/-!
## Section 2: Arbitrary-Rank `(k, r)` Discrete Heisenberg–Weil Seesaw
-/

/-- Configuration index space `M_{k × r}(ℤ/pℤ)`.
-/
abbrev MatIdx (p k r : ℕ) := Fin k → Fin r → ZMod p

/-- Hilbert space `ℓ²(M_{k × r}(ℤ/pℤ))` represented as `ℂ`-valued functions.
-/
abbrev WeylVec (p k r : ℕ) := MatIdx p k r → ℂ

/-- Frobenius pairing `⟨A, B⟩ = ∑ i j, A i j * B i j` on `M_{k × r}(ℤ/pℤ)`.
-/
def frob {p k r : ℕ} (A B : MatIdx p k r) : ZMod p := ∑ i : Fin k, ∑ j : Fin r, A i j * B i j

lemma frob_symm {p k r : ℕ} (A B : MatIdx p k r) : frob A B = frob B A := by
  unfold frob; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma frob_add_left {p k r : ℕ} (A₁ A₂ B : MatIdx p k r) :
    frob (A₁ + A₂) B = frob A₁ B + frob A₂ B := by
  unfold frob; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma frob_add_right {p k r : ℕ} (A B₁ B₂ : MatIdx p k r) :
    frob A (B₁ + B₂) = frob A B₁ + frob A B₂ := by
  rw [frob_symm, frob_add_left, frob_symm B₁ A, frob_symm B₂ A]

lemma frob_sub_right {p k r : ℕ} (A B₁ B₂ : MatIdx p k r) :
    frob A (B₁ - B₂) = frob A B₁ - frob A B₂ := by
  unfold frob; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma frob_neg_left {p k r : ℕ} (A B : MatIdx p k r) : frob (-A) B = -frob A B := by
  unfold frob; simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma frob_neg_right {p k r : ℕ} (A B : MatIdx p k r) : frob A (-B) = -frob A B := by
  rw [frob_symm, frob_neg_left, frob_symm]

lemma frob_zero_left {p k r : ℕ} (B : MatIdx p k r) : frob 0 B = 0 := by unfold frob; simp
lemma frob_zero_right {p k r : ℕ} (A : MatIdx p k r) : frob A 0 = 0 := by unfold frob; simp

/-- Hermitian inner product `⟨f, g⟩ = ∑ x, conj(f x) * g x` on `WeylVec p k r`.
-/
def innerVec {p k r : ℕ} [NeZero p] (f g : WeylVec p k r) : ℂ :=
  ∑ x : MatIdx p k r, star (f x) * g x

/-- Standard basis delta function `δ_x` on `MatIdx p k r`.
-/
def deltaVec {p k r : ℕ} (x : MatIdx p k r) : WeylVec p k r := fun y => if y = x then 1 else 0

/-- Matrix trace `∑ x, (L δ_x) x` of a linear operator on `WeylVec p k r`.
-/
def opTrace {p k r : ℕ} [NeZero p] (L : WeylVec p k r →ₗ[ℂ] WeylVec p k r) : ℂ :=
  ∑ x : MatIdx p k r, L (deltaVec x) x

/-- Weyl shift operator `(T A f) x = f (x - A)` on `WeylVec p k r`.
-/
def weylT {p k r : ℕ} (A : MatIdx p k r) : WeylVec p k r →ₗ[ℂ] WeylVec p k r where
  toFun f x := f (x - A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Weyl phase operator `(W B f) x = χ_p(⟨B, x⟩) * f x` on `WeylVec p k r`.
-/
noncomputable def weylW {p k r : ℕ} (B : MatIdx p k r) : WeylVec p k r →ₗ[ℂ] WeylVec p k r where
  toFun f x := chi p (frob B x) * f x
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]

/-- Symmetric Heisenberg operator `D(A, B) = χ_p(2⁻¹ ⟨B, A⟩) • (T A ∘ₗ W B)` for odd prime `p`.
-/
noncomputable def weylD {p k r : ℕ} (A B : MatIdx p k r) :
    WeylVec p k r →ₗ[ℂ] WeylVec p k r :=
  chi p ((2 : ZMod p)⁻¹ * frob B A) • (weylT A ∘ₗ weylW B)

lemma weylT_comp {p k r : ℕ} (A₁ A₂ : MatIdx p k r) : weylT A₁ ∘ₗ weylT A₂ = weylT (A₁ + A₂) := by
  ext f x; simp [weylT, sub_sub]

lemma weylT_zero {p k r : ℕ} : weylT (p := p) (k := k) (r := r) 0 = LinearMap.id := by
  ext f x; simp [weylT]

lemma weylW_comp {p k r : ℕ} (hp : p ≠ 0) (B₁ B₂ : MatIdx p k r) :
    weylW B₁ ∘ₗ weylW B₂ = weylW (B₁ + B₂) := by
  ext f x; simp only [LinearMap.comp_apply, weylW, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc, ← chi_add hp, ← frob_add_left]

lemma weylW_zero {p k r : ℕ} : weylW (p := p) (k := k) (r := r) 0 = LinearMap.id := by
  ext f x; simp [weylW, frob_zero_left, chi_zero]

/-- **Proved:** Exact arbitrary-rank `(k, r)` Weyl commutation law
`W B ∘ₗ T A = χ_p(⟨B, A⟩) • (T A ∘ₗ W B)` for all `p ≠ 0` and all `k, r : ℕ`.
**Intuition:** Shifting the matrix argument by `A` shifts the Fourier phase by the exact
Frobenius pairing `⟨B, A⟩`.
-/
@[unconditional]
theorem weyl_comm {p k r : ℕ} (hp : p ≠ 0) (A B : MatIdx p k r) :
    weylW B ∘ₗ weylT A = chi p (frob B A) • (weylT A ∘ₗ weylW B) := by
  ext f x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    weylW, weylT, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc, ← chi_add hp, frob_sub_right, add_sub_cancel]

/-- **Proved:** Exact inverse/unitarity laws for `T A` and `W B` (both inverse identities and
Hermitian inner-product preservation / adjoint formulas `T A† = T (-A)`, `W B† = W (-B)`).
**Intuition:** Translations and pointwise roots-of-unity phases act as exact unitary symmetries
on `ℓ²(M_{k × r}(ℤ/pℤ))`.
-/
@[unconditional]
theorem weyl_unitary_and_adjoint {p k r : ℕ} (hp : p ≠ 0) [NeZero p]
    (A B : MatIdx p k r) (f g : WeylVec p k r) :
    weylT (-A) ∘ₗ weylT A = LinearMap.id ∧ weylT A ∘ₗ weylT (-A) = LinearMap.id ∧
    weylW (-B) ∘ₗ weylW B = LinearMap.id ∧ weylW B ∘ₗ weylW (-B) = LinearMap.id ∧
    innerVec (weylT A f) (weylT A g) = innerVec f g ∧
    innerVec (weylW B f) (weylW B g) = innerVec f g ∧
    innerVec (weylT A f) g = innerVec f (weylT (-A) g) ∧
    innerVec (weylW B f) g = innerVec f (weylW (-B) g) := by
  refine ⟨by rw [weylT_comp, neg_add_cancel, weylT_zero],
          by rw [weylT_comp, add_neg_cancel, weylT_zero],
          by rw [weylW_comp hp, neg_add_cancel, weylW_zero],
          by rw [weylW_comp hp, add_neg_cancel, weylW_zero], ?_, ?_, ?_, ?_⟩
  · unfold innerVec; simpa [weylT] using Equiv.sum_comp (Equiv.subRight A) (fun x => star (f x) * g x)
  · unfold innerVec; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [weylW, LinearMap.coe_mk, AddHom.coe_mk, star_mul', star_chi hp]
    calc chi p (-frob B x) * star (f x) * (chi p (frob B x) * g x)
        = (chi p (-frob B x) * chi p (frob B x)) * (star (f x) * g x) := by ring
      _ = star (f x) * g x := by rw [chi_neg_mul hp, one_mul]
  · unfold innerVec
    simpa [weylT, sub_neg_eq_add] using Equiv.sum_comp (Equiv.subRight A) (fun x => star (f x) * g (x + A))
  · unfold innerVec; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [weylW, LinearMap.coe_mk, AddHom.coe_mk, star_mul', star_chi hp, frob_neg_left]; ring

/-- **Proved:** Exact trace of `T A ∘ₗ W B` vanishes whenever `(A, B) ≠ (0, 0)` and equals
`p^(k * r)` when `(A, B) = (0, 0)`, for all `p ≥ 2` and all `k, r : ℕ`.
**Intuition:** Non-zero shifts have zero diagonal entries and non-zero phase frequencies sum to
zero by character orthogonality, so the `p^(2kr)` Weyl operators form an orthogonal basis.
-/
@[unconditional]
theorem weyl_trace_eq {p k r : ℕ} (hp : 2 ≤ p) [NeZero p] (A B : MatIdx p k r) :
    opTrace (weylT A ∘ₗ weylW B) = if A = 0 ∧ B = 0 then (p : ℂ) ^ (k * r) else 0 := by
  unfold opTrace
  simp only [LinearMap.comp_apply, weylT, weylW, LinearMap.coe_mk, AddHom.coe_mk, deltaVec]
  by_cases hA : A = 0
  · subst hA; simp only [sub_zero, ↓reduceIte, mul_one, true_and]
    by_cases hB : B = 0
    · subst hB
      simp [frob_zero_left, chi_zero, Fintype.card_pi, ZMod.card p, Finset.prod_const,
        Fintype.card_fin, ← pow_mul, mul_comm]
    · simp only [hB, ↓reduceIte]
      have ⟨i₀, j₀, hij⟩ : ∃ (i : Fin k) (j : Fin r), B i j ≠ 0 := by
        by_contra h; push Not at h; exact hB (funext fun i => funext fun j => h i j)
      let E : MatIdx p k r := fun i j => if i = i₀ ∧ j = j₀ then 1 else 0
      have hfrobE : frob B E = B i₀ j₀ := by
        unfold frob E; simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      set S : ℂ := ∑ x : MatIdx p k r, chi p (frob B x)
      have hshift : S = chi p (B i₀ j₀) * S := by
        have h1 : S = ∑ x : MatIdx p k r, chi p (frob B (x + E)) := by
          simpa [S] using (Equiv.sum_comp (Equiv.addRight E) (fun x => chi p (frob B x))).symm
        conv_lhs => rw [h1]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [frob_add_right, hfrobE, chi_add (by omega), mul_comm]
      exact (mul_eq_zero.mp (by linear_combination hshift : (1 - chi p (B i₀ j₀)) * S = 0)).resolve_left
        (sub_ne_zero.mpr (chi_ne_one hp hij).symm)
  · simp only [hA, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun x _ => by simp [show x - A ≠ x from fun h => hA (sub_eq_self.mp h)]

/-- **Proved:** Exact Hilbert–Schmidt orthogonality of the discrete Weyl basis:
`tr((T A₁ ∘ₗ W B₁)† ∘ₗ (T A₂ ∘ₗ W B₂)) = p^(k * r)` if `(A₁, B₁) = (A₂, B₂)`, else `0`.
**Intuition:** The Weyl operators are pairwise orthogonal under the Hilbert–Schmidt pairing
across every rank pair `(k, r)`.
-/
@[unconditional]
theorem weyl_hilbert_schmidt_ortho {p k r : ℕ} (hp : 2 ≤ p) [NeZero p]
    (A₁ B₁ A₂ B₂ : MatIdx p k r) :
    opTrace ((weylW (-B₁) ∘ₗ weylT (-A₁)) ∘ₗ (weylT A₂ ∘ₗ weylW B₂)) =
      if A₁ = A₂ ∧ B₁ = B₂ then (p : ℂ) ^ (k * r) else 0 := by
  have hcomp : (weylW (-B₁) ∘ₗ weylT (-A₁)) ∘ₗ (weylT A₂ ∘ₗ weylW B₂) =
      chi p (frob (-B₁) (-A₁ + A₂)) • (weylT (-A₁ + A₂) ∘ₗ weylW (-B₁ + B₂)) := by
    calc (weylW (-B₁) ∘ₗ weylT (-A₁)) ∘ₗ (weylT A₂ ∘ₗ weylW B₂)
        = (weylW (-B₁) ∘ₗ (weylT (-A₁) ∘ₗ weylT A₂)) ∘ₗ weylW B₂ := by ext f x; rfl
      _ = (weylW (-B₁) ∘ₗ weylT (-A₁ + A₂)) ∘ₗ weylW B₂ := by rw [weylT_comp]
      _ = (chi p (frob (-B₁) (-A₁ + A₂)) • (weylT (-A₁ + A₂) ∘ₗ weylW (-B₁))) ∘ₗ weylW B₂ := by
            rw [weyl_comm (by omega)]
      _ = chi p (frob (-B₁) (-A₁ + A₂)) • (weylT (-A₁ + A₂) ∘ₗ (weylW (-B₁) ∘ₗ weylW B₂)) := by
            ext f x; simp [LinearMap.comp_apply, LinearMap.smul_apply]
      _ = chi p (frob (-B₁) (-A₁ + A₂)) • (weylT (-A₁ + A₂) ∘ₗ weylW (-B₁ + B₂)) := by
            rw [weylW_comp (by omega)]
  have htr_smul : ∀ (c : ℂ) (L : WeylVec p k r →ₗ[ℂ] WeylVec p k r),
      opTrace (c • L) = c * opTrace L := fun c L => by unfold opTrace; simp [Finset.mul_sum]
  rw [hcomp, htr_smul, weyl_trace_eq hp]
  by_cases h : A₁ = A₂ ∧ B₁ = B₂
  · rcases h with ⟨rfl, rfl⟩; simp [frob_zero_right, chi_zero]
  · have h' : ¬(-A₁ + A₂ = 0 ∧ -B₁ + B₂ = 0) := fun ⟨hA, hB⟩ =>
      h ⟨neg_add_eq_zero.mp hA, neg_add_eq_zero.mp hB⟩
    simp [h, h']

lemma zmod_two_mul_inv {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  refine mul_inv_cancel₀ fun h => hodd ?_
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h)

/-- **Proved:** Exact Hermitian adjoint `D(A, B)† = D(-A, -B)` of the symmetric Heisenberg operator
for every odd prime `p` and all ranks `k, r : ℕ`.
**Intuition:** The half-pairing phase `χ_p(2⁻¹ ⟨B, A⟩)` symmetrises the Weyl basis so taking the
adjoint simply negates the phase-space displacement `(A, B) ↦ (-A, -B)`.
-/
@[unconditional]
theorem weylD_adjoint {p k r : ℕ} (hp : p.Prime) (hodd : p ≠ 2) [NeZero p]
    (A B : MatIdx p k r) (f g : WeylVec p k r) :
    innerVec (weylD A B f) g = innerVec f (weylD (-A) (-B) g) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have h2inv := zmod_two_mul_inv hp hodd
  have hphase : -(2 : ZMod p)⁻¹ * frob B A + frob B A = (2 : ZMod p)⁻¹ * frob (-B) (-A) := by
    rw [frob_neg_left, frob_neg_right, neg_neg]; linear_combination -frob B A * h2inv
  have hsmulL : ∀ (c : ℂ) (u v : WeylVec p k r), innerVec (c • u) v = star c * innerVec u v :=
    fun _ _ _ => by unfold innerVec; simp [Finset.mul_sum, mul_assoc]
  have hsmulR : ∀ (c : ℂ) (u v : WeylVec p k r), innerVec u (c • v) = c * innerVec u v :=
    fun _ _ _ => by unfold innerVec; simp [Finset.mul_sum, mul_left_comm]
  calc innerVec (weylD A B f) g
      = star (chi p ((2 : ZMod p)⁻¹ * frob B A)) * innerVec (weylT A (weylW B f)) g := by
          simpa [weylD] using hsmulL _ (weylT A (weylW B f)) g
    _ = chi p (-((2 : ZMod p)⁻¹ * frob B A)) * innerVec (weylW B f) (weylT (-A) g) := by
          rw [star_chi hp0, (weyl_unitary_and_adjoint hp0 A B (weylW B f) g).2.2.2.2.2.2.1]
    _ = chi p (-((2 : ZMod p)⁻¹ * frob B A)) * innerVec f ((weylW (-B) ∘ₗ weylT (-A)) g) := by
          rw [(weyl_unitary_and_adjoint hp0 A B f (weylT (-A) g)).2.2.2.2.2.2.2]; rfl
    _ = chi p (-((2 : ZMod p)⁻¹ * frob B A)) *
          innerVec f (chi p (frob (-B) (-A)) • (weylT (-A) ∘ₗ weylW (-B)) g) := by
          rw [weyl_comm hp0 (-A) (-B)]; rfl
    _ = (chi p (-(2 : ZMod p)⁻¹ * frob B A) * chi p (frob B A)) *
          innerVec f ((weylT (-A) ∘ₗ weylW (-B)) g) := by
          rw [hsmulR, frob_neg_left, frob_neg_right, neg_neg, ← mul_assoc, neg_mul]
    _ = chi p ((2 : ZMod p)⁻¹ * frob (-B) (-A)) *
          innerVec f ((weylT (-A) ∘ₗ weylW (-B)) g) := by rw [← chi_add hp0, hphase]
    _ = innerVec f (weylD (-A) (-B) g) := by rw [← hsmulR]; rfl

/-- **Proved:** Exact Heisenberg–Weil projective cocycle
`D(A₁, B₁) ∘ₗ D(A₂, B₂) = χ_p(2⁻¹ (⟨B₁, A₂⟩ - ⟨A₁, B₂⟩)) • D(A₁ + A₂, B₁ + B₂)`
for every odd prime `p` and all ranks `k, r : ℕ`.
**Intuition:** Composition of symmetric Weyl operators multiplies by the exact symplectic
2-cocycle of the phase space `M_{k × r}(ℤ/pℤ) × M_{k × r}(ℤ/pℤ)`.
-/
@[unconditional]
theorem weylD_cocycle {p k r : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (A₁ B₁ A₂ B₂ : MatIdx p k r) :
    weylD A₁ B₁ ∘ₗ weylD A₂ B₂ =
      chi p ((2 : ZMod p)⁻¹ * (frob B₁ A₂ - frob A₁ B₂)) • weylD (A₁ + A₂) (B₁ + B₂) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have h2inv := zmod_two_mul_inv hp hodd
  have hexp :
      (2 : ZMod p)⁻¹ * frob B₁ A₁ + (2 : ZMod p)⁻¹ * frob B₂ A₂ + frob B₁ A₂ =
      (2 : ZMod p)⁻¹ * (frob B₁ A₂ - frob A₁ B₂) + (2 : ZMod p)⁻¹ * frob (B₁ + B₂) (A₁ + A₂) := by
    rw [frob_add_left, frob_add_right, frob_add_right, frob_symm B₂ A₁]
    have hdiff : (2 : ZMod p)⁻¹ * (frob B₁ A₂ - frob A₁ B₂) +
        (2 : ZMod p)⁻¹ * (frob B₁ A₂ + frob A₁ B₂) = frob B₁ A₂ := by
      calc (2 : ZMod p)⁻¹ * (frob B₁ A₂ - frob A₁ B₂) + (2 : ZMod p)⁻¹ * (frob B₁ A₂ + frob A₁ B₂)
          = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * frob B₁ A₂ := by ring
        _ = frob B₁ A₂ := by rw [h2inv, one_mul]
    linear_combination -hdiff
  ext f x
  simp only [weylD, LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    weylT, weylW, LinearMap.coe_mk, AddHom.coe_mk]
  have hf : frob B₁ (x - A₁) = frob B₁ A₂ + frob B₁ (x - A₁ - A₂) := by
    rw [← frob_add_right]; congr 1; abel
  calc chi p ((2 : ZMod p)⁻¹ * frob B₁ A₁) * (chi p (frob B₁ (x - A₁)) *
        (chi p ((2 : ZMod p)⁻¹ * frob B₂ A₂) * (chi p (frob B₂ (x - A₁ - A₂)) * f (x - A₁ - A₂))))
      = (chi p ((2 : ZMod p)⁻¹ * frob B₁ A₁) * chi p ((2 : ZMod p)⁻¹ * frob B₂ A₂) *
          chi p (frob B₁ A₂) * chi p (frob B₁ (x - A₁ - A₂)) *
          chi p (frob B₂ (x - A₁ - A₂))) * f (x - A₁ - A₂) := by rw [hf, chi_add hp0]; ring
    _ = (chi p ((2 : ZMod p)⁻¹ * frob B₁ A₁ + (2 : ZMod p)⁻¹ * frob B₂ A₂ + frob B₁ A₂) *
          chi p (frob (B₁ + B₂) (x - (A₁ + A₂)))) * f (x - (A₁ + A₂)) := by
        rw [chi_add hp0, chi_add hp0, frob_add_left, chi_add hp0, sub_sub]; ring
    _ = chi p ((2 : ZMod p)⁻¹ * (frob B₁ A₂ - frob A₁ B₂)) *
          (chi p ((2 : ZMod p)⁻¹ * frob (B₁ + B₂) (A₁ + A₂)) *
            (chi p (frob (B₁ + B₂) (x - (A₁ + A₂))) * f (x - (A₁ + A₂)))) := by
        rw [hexp, chi_add hp0]; ring

/-- Discrete bilinear theta-kernel exponent `xᵀ θ y` for `θ ∈ M_{k × r}(ℤ/pℤ)`.
-/
def thetaBilin {p k r : ℕ} (θ : MatIdx p k r) (x : Fin k → ZMod p) (y : Fin r → ZMod p) : ZMod p :=
  ∑ i : Fin k, ∑ j : Fin r, x i * θ i j * y j

/-- Forward discrete theta lift `Θ_{k → r}^θ f₁ (y) = ∑ x, χ_p(xᵀ θ y) f₁(x)`.
-/
noncomputable def thetaLiftKR (p : ℕ) {k r : ℕ} [NeZero p]
    (θ : MatIdx p k r) (f₁ : (Fin k → ZMod p) → ℂ) (y : Fin r → ZMod p) : ℂ :=
  ∑ x : Fin k → ZMod p, chi p (thetaBilin θ x y) * f₁ x

/-- Reverse discrete theta lift `Θ_{r → k}^θ f₂ (x) = ∑ y, χ_p(-xᵀ θ y) f₂(y)`.
-/
noncomputable def thetaLiftRK (p : ℕ) {k r : ℕ} [NeZero p]
    (θ : MatIdx p k r) (f₂ : (Fin r → ZMod p) → ℂ) (x : Fin k → ZMod p) : ℂ :=
  ∑ y : Fin r → ZMod p, chi p (-(thetaBilin θ x y)) * f₂ y

/-- **Proved:** Quantifier-uniform discrete seesaw duality: the single scalar `c = 1` satisfies
`⟨Θ_{k → r}^θ f₁, f₂⟩_r = c * ⟨f₁, Θ_{r → k}^θ f₂⟩_k` uniformly across ALL twists `θ` and ALL
test functions `f₁, f₂` (and hence all columns `e_y`).
**Intuition:** Reversing the finite summation order turns the forward twist kernel into its exact
adjoint reverse kernel with no column- or twist-dependent normalisation factor.
-/
@[unconditional]
theorem seesaw_uniform_scalar_one {p k r : ℕ} (hp : p ≠ 0) [NeZero p] :
    ∃ c : ℂ, c = 1 ∧
      ∀ (θ : MatIdx p k r) (f₁ : (Fin k → ZMod p) → ℂ) (f₂ : (Fin r → ZMod p) → ℂ),
        (∑ y : Fin r → ZMod p, star (thetaLiftKR p θ f₁ y) * f₂ y) =
          c * (∑ x : Fin k → ZMod p, star (f₁ x) * thetaLiftRK p θ f₂ x) := by
  refine ⟨1, rfl, fun θ f₁ f₂ => ?_⟩
  rw [one_mul]; unfold thetaLiftKR thetaLiftRK
  have hlhs : ∀ y : Fin r → ZMod p,
      star (∑ x : Fin k → ZMod p, chi p (thetaBilin θ x y) * f₁ x) * f₂ y =
      ∑ x : Fin k → ZMod p, star (f₁ x) * (chi p (-(thetaBilin θ x y)) * f₂ y) := fun y => by
    rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_mul', star_chi hp]; ring
  simp_rw [hlhs, Finset.mul_sum]; exact Finset.sum_comm

/-- **Proved:** Negative control for seesaw uniformity: any column rescaling `d : Fin r → ℂ`
taking two distinct values fails to match any single uniform scalar `c`, and directly breaks the
uniform seesaw pairing on `f₁ = δ₀` and the standard basis columns `e_j`.
**Intuition:** A single common seesaw constant cannot absorb column-dependent rescalings.
-/
@[unconditional]
theorem seesaw_nonuniform_rescaling_control {p k r : ℕ} [NeZero p]
    (d : Fin r → ℂ) (hnonconst : ∃ j₁ j₂ : Fin r, d j₁ ≠ d j₂) :
    (∀ c : ℂ, ∃ j : Fin r, c ≠ d j) ∧
    (∀ (θ : MatIdx p k r) (c : ℂ), ∃ j : Fin r,
      let f₁ : (Fin k → ZMod p) → ℂ := fun x => if x = 0 then 1 else 0
      let e_j : (Fin r → ZMod p) → ℂ := fun z => if z = (fun i => if i = j then 1 else 0) then 1 else 0
      (d j * ∑ z : Fin r → ZMod p, star (thetaLiftKR p θ f₁ z) * e_j z) ≠
        c * (∑ x : Fin k → ZMod p, star (f₁ x) * thetaLiftRK p θ e_j x)) := by
  have h1 : ∀ c : ℂ, ∃ j : Fin r, c ≠ d j := by
    rcases hnonconst with ⟨j₁, j₂, hne⟩; intro c
    by_cases h : c = d j₁
    · exact ⟨j₂, by rwa [h]⟩
    · exact ⟨j₁, h⟩
  refine ⟨h1, fun θ c => ?_⟩
  rcases h1 c with ⟨j, hcj⟩; refine ⟨j, ?_⟩
  have hbilin0 : ∀ y : Fin r → ZMod p, thetaBilin θ 0 y = 0 := fun y => by unfold thetaBilin; simp
  simp only [thetaLiftKR, thetaLiftRK, hbilin0, chi_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, star_one]
  have hsum0 : (∑ x : Fin k → ZMod p,
      star (if x = 0 then (1 : ℂ) else 0) * chi p (-thetaBilin θ x fun i => if i = j then 1 else 0)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [hbilin0, chi_zero]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [hsum0, mul_one]; exact hcj.symm

/-!
## Section 3: Exact Level-`pn` Commutator Scaling and `p⁻⁴` Residual-Plane Overlap
-/

/-- Standard alternating symplectic pairing `E(x, y) = x₀ y₂ + x₁ y₃ - x₂ y₀ - x₃ y₁` on `ℚ⁴`.
-/
def sympE (x y : Fin 4 → ℚ) : ℚ := x 0 * y 2 + x 1 * y 3 - x 2 * y 0 - x 3 * y 1

lemma sympE_alt (x : Fin 4 → ℚ) : sympE x x = 0 := by unfold sympE; ring

/-- **Proved:** Exact level-`pn` bilinear scaling
`(p * n : ℚ) * E (p⁻¹ • x) (p⁻¹ • y) = (n : ℚ) * E x y / p` for any `ℚ`-bilinear pairing `E`
and any non-zero `p : ℕ`.
**Intuition:** Refining a lattice by factor `p` multiplies the symplectic form on `p`-torsion
vectors by `p⁻²`, leaving a net factor `n / p` at level `pn`.
-/
@[unconditional]
theorem level_pn_commutator_scaling {M : Type*} [AddCommGroup M] [Module ℚ M]
    (E : M →ₗ[ℚ] M →ₗ[ℚ] ℚ) {p n : ℕ} (hp : p ≠ 0) (x y : M) :
    ((p * n : ℕ) : ℚ) * E ((p : ℚ)⁻¹ • x) ((p : ℚ)⁻¹ • y) = (n : ℚ) * E x y / (p : ℚ) := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Nat.cast_mul]; field_simp [hpQ]

/-- **Proved:** Specialisation of level-`pn` scaling to the 4-coordinate symplectic pairing `sympE`.
**Intuition:** On the 4-dimensional residual symplectic space, the level-`pn` commutator phase
exponent scales identically as `n * sympE x y / p`.
-/
@[unconditional]
theorem level_pn_sympE_scaling {p n : ℕ} (hp : p ≠ 0) (x y : Fin 4 → ℚ) :
    ((p * n : ℕ) : ℚ) * sympE ((p : ℚ)⁻¹ • x) ((p : ℚ)⁻¹ • y) = (n : ℚ) * sympE x y / (p : ℚ) := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  unfold sympE; simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]; field_simp [hpQ]

/-- **Proved:** At level `pn`, the `p`-torsion commutator exponent in `ZMod (p * n)` is
`n`-weighted (`p * (n * e) = 0`), and its reduced phase `χ_p(n * e)` vanishes identically
(`= 1`) whenever `p ∣ n` (in particular at level `p²`), whereas `χ_p(n) ≠ 1` whenever `¬ p ∣ n`.
**Intuition:** Descending from level `pn` kills non-commutativity precisely when `p ∣ n`.
-/
@[unconditional]
theorem level_pn_torsion_phase_dichotomy {p n : ℕ} (hp : 2 ≤ p) :
    (∀ e : ZMod (p * n), (p : ZMod (p * n)) * ((n : ZMod (p * n)) * e) = 0) ∧
    (p ∣ n → ∀ e : ZMod p, chi p ((n : ZMod p) * e) = 1) ∧
    (¬ p ∣ n → chi p (n : ZMod p) ≠ 1) := by
  refine ⟨fun e => ?_, fun hdvd e => ?_, fun hndvd => ?_⟩
  · rw [← mul_assoc, ← Nat.cast_mul, ZMod.natCast_self, zero_mul]
  · simp [(ZMod.natCast_eq_zero_iff n p).mpr hdvd, chi_zero]
  · exact chi_ne_one hp (fun h => hndvd ((ZMod.natCast_eq_zero_iff n p).mp h))

/-- Generic rank-1 position projector `(projPos a f) x = δ_{x, a} f(a)` on `ℓ²(α)`.
-/
def projPos {α : Type*} [DecidableEq α] (a : α) : (α → ℂ) →ₗ[ℂ] (α → ℂ) where
  toFun f x := if x = a then f a else 0
  map_add' f g := by funext x; by_cases h : x = a <;> simp [h]
  map_smul' c f := by funext x; by_cases h : x = a <;> simp [h]

/-- Generic rank-1 Fourier momentum projector on `ℓ²(α)` for a pairing `pair : α → α → ZMod p`.
-/
noncomputable def projMom {α : Type*} [Fintype α] {p : ℕ} (pair : α → α → ZMod p) (b : α) :
    (α → ℂ) →ₗ[ℂ] (α → ℂ) where
  toFun f x := (Fintype.card α : ℂ)⁻¹ * chi p (pair b x) * ∑ y : α, chi p (-(pair b y)) * f y
  map_add' f g := by ext x; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : ∑ y : α, chi p (-(pair b y)) * (c * f y) = c * ∑ y : α, chi p (-(pair b y)) * f y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h]; ring

lemma projPos_projMom_projPos {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ} (hp : p ≠ 0)
    (pair : α → α → ZMod p) (a b : α) :
    projPos a ∘ₗ projPos a = projPos a ∧
    projMom pair b ∘ₗ projMom pair b = projMom pair b ∧
    projPos a ∘ₗ projMom pair b ∘ₗ projPos a = (Fintype.card α : ℂ)⁻¹ • projPos a := by
  have hcard : (Fintype.card α : ℂ) ≠ 0 := by
    have : Nonempty α := ⟨a⟩
    exact_mod_cast Fintype.card_ne_zero (α := α)
  refine ⟨LinearMap.ext fun f => funext fun x => by simp [projPos],
          LinearMap.ext fun f => funext fun x => ?_,
          LinearMap.ext fun f => funext fun x => ?_⟩
  · simp only [LinearMap.comp_apply, projMom, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : ∑ y : α, chi p (-(pair b y)) *
        ((Fintype.card α : ℂ)⁻¹ * chi p (pair b y) * ∑ z : α, chi p (-(pair b z)) * f z) =
        ∑ z : α, chi p (-(pair b z)) * f z := by
      calc _ = ∑ y : α, (Fintype.card α : ℂ)⁻¹ * ((chi p (-(pair b y)) * chi p (pair b y)) *
                ∑ z : α, chi p (-(pair b z)) * f z) := Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ _y : α, (Fintype.card α : ℂ)⁻¹ * ∑ z : α, chi p (-(pair b z)) * f z :=
              Finset.sum_congr rfl fun _ _ => by rw [chi_neg_mul hp, one_mul]
        _ = (Fintype.card α : ℂ) * ((Fintype.card α : ℂ)⁻¹ * ∑ z : α, chi p (-(pair b z)) * f z) := by simp
        _ = _ := by field_simp [hcard]
    rw [hsum]
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      projPos, projMom, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hx
    · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc (Fintype.card α : ℂ)⁻¹ * chi p (pair b a) * (chi p (-(pair b a)) * f a)
          = (Fintype.card α : ℂ)⁻¹ * (chi p (pair b a) * chi p (-(pair b a))) * f a := by ring
        _ = (Fintype.card α : ℂ)⁻¹ * f a := by rw [chi_mul_neg hp, mul_one]
    · simp

/-- Residual plane `ℤ/pℤ × ℤ/pℤ`.
-/
abbrev ResPlane (p : ℕ) := ZMod p × ZMod p

/-- Dot product on the 2-index residual plane `ℤ/pℤ × ℤ/pℤ`.
-/
def pair2 {p : ℕ} (b x : ResPlane p) : ZMod p := b.1 * x.1 + b.2 * x.2

/-- Deck position projector `P_a` on `ℓ²(ℤ/pℤ × ℤ/pℤ)`.
-/
abbrev projP {p : ℕ} (a : ResPlane p) := projPos a

/-- Deck momentum projector `Q_b` on `ℓ²(ℤ/pℤ × ℤ/pℤ)`.
-/
noncomputable abbrev projQ {p : ℕ} [NeZero p] (b : ResPlane p) := projMom (pair2 (p := p)) b

/-- Tensor-square residual position projector `P₄` on `ℓ²((ℤ/pℤ)² × (ℤ/pℤ)²)`.
-/
abbrev projP4 {p : ℕ} (a : ResPlane p × ResPlane p) := projPos a

/-- Tensor-square residual momentum projector `Q₄` on `ℓ²((ℤ/pℤ)² × (ℤ/pℤ)²)`.
-/
noncomputable abbrev projQ4 {p : ℕ} [NeZero p] (b : ResPlane p × ResPlane p) :=
  projMom (fun (u v : ResPlane p × ResPlane p) => pair2 u.1 v.1 + pair2 u.2 v.2) b

/-- **Proved:** Idempotence and exact `p⁻²` sandwich overlap `P_a ∘ₗ Q_b ∘ₗ P_a = p⁻² • P_a`
on the 2-index residual plane `ℓ²(ℤ/pℤ × ℤ/pℤ)` for every `p ≠ 0`.
**Intuition:** Position and momentum rank-1 deck projectors on `ℤ/pℤ × ℤ/pℤ` have uniform
overlap `p⁻²`, independent of `a` and `b`.
-/
@[unconditional]
theorem residual_plane_pqp {p : ℕ} (hp : p ≠ 0) [NeZero p] (a b : ResPlane p) :
    projP a ∘ₗ projP a = projP a ∧
    projQ b ∘ₗ projQ b = projQ b ∧
    projP a ∘ₗ projQ b ∘ₗ projP a = ((p : ℂ) ^ 2)⁻¹ • projP a := by
  have hcard : (Fintype.card (ResPlane p) : ℂ) = (p : ℂ) ^ 2 := by
    simp [ResPlane, Fintype.card_prod, ZMod.card p, sq]
  have h := projPos_projMom_projPos hp (pair2 (p := p)) a b
  rw [hcard] at h
  exact h

/-- **Proved:** Exact `p⁻⁴` tensor-square residual overlap `P₄ ∘ₗ Q₄ ∘ₗ P₄ = p⁻⁴ • P₄`,
positive Gram determinant `1 - p⁻⁴ > 0`, concrete values at `p = 3` (`1/81`, `80/81`) and `p = 5`
(`1/625`, `624/625`), and the intertwiner vanishing obstruction `RT = p⁻⁴ * RT → RT = 0`.
**Intuition:** The strictly positive Gram determinant `1 - p⁻⁴` rules out any non-zero intertwiner
surviving the residual `p⁴`-sector descent projection.
-/
@[unconditional]
theorem residual_tensor_square_overlap_and_gram {p : ℕ} (hp : 2 ≤ p) [NeZero p]
    (a b : ResPlane p × ResPlane p) :
    projP4 a ∘ₗ projQ4 b ∘ₗ projP4 a = ((p : ℂ) ^ 4)⁻¹ • projP4 a ∧
    Matrix.det !![(1 : ℚ), ((p : ℚ) ^ 2)⁻¹; ((p : ℚ) ^ 2)⁻¹, 1] = 1 - ((p : ℚ) ^ 4)⁻¹ ∧
    0 < 1 - ((p : ℚ) ^ 4)⁻¹ ∧
    ((3 : ℚ) ^ 4)⁻¹ = 1 / 81 ∧ 1 - ((3 : ℚ) ^ 4)⁻¹ = 80 / 81 ∧
    ((5 : ℚ) ^ 4)⁻¹ = 1 / 625 ∧ 1 - ((5 : ℚ) ^ 4)⁻¹ = 624 / 625 ∧
    (∀ rt : ℂ, rt = ((p : ℂ) ^ 4)⁻¹ * rt → rt = 0) := by
  have hp0 : p ≠ 0 := by omega
  have hpQ : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (show 1 < p by omega)
  have hgram_pos : 0 < 1 - ((p : ℚ) ^ 4)⁻¹ := by
    linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ hpQ (by norm_num) : (1 : ℚ) < (p : ℚ) ^ 4)]
  have hgramC_ne : (1 : ℂ) - ((p : ℂ) ^ 4)⁻¹ ≠ 0 := fun hC =>
    ne_of_gt hgram_pos (by exact_mod_cast (show ((1 - ((p : ℚ) ^ 4)⁻¹ : ℚ) : ℂ) = 0 by simpa using hC))
  have hcard : (Fintype.card (ResPlane p × ResPlane p) : ℂ) = (p : ℂ) ^ 4 := by
    simp [ResPlane, Fintype.card_prod, ZMod.card p]; ring
  refine ⟨?_, ?_, hgram_pos, by norm_num, by norm_num, by norm_num, by norm_num, fun rt hrt => ?_⟩
  · have h := (projPos_projMom_projPos hp0 (fun (u v : ResPlane p × ResPlane p) => pair2 u.1 v.1 + pair2 u.2 v.2) a b).2.2
    rw [hcard] at h
    exact h
  · rw [Matrix.det_fin_two_of]; field_simp [show (p : ℚ) ≠ 0 by exact_mod_cast hp0]
  · exact (mul_eq_zero.mp (by linear_combination hrt : (1 - ((p : ℂ) ^ 4)⁻¹) * rt = 0)).resolve_left hgramC_ne

/-!
## Section 4: Explicit `p = 3` Non-Zero Connected KMS Correlation Beyond Commuting Registers
-/

/-- The `3 × 3` Weyl shift matrix `T₁` on `Fin 3` (`(T₁)_{i,j} = 1` iff `i = j + 1 mod 3`).
-/
def matT1 : Matrix (Fin 3) (Fin 3) ℂ := fun i j => if i = j + 1 then 1 else 0

/-- The `3 × 3` Weyl phase matrix `W₁ = diag(1, ζ_3, ζ_3²)` on `Fin 3`.
-/
noncomputable def matW1 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i => (zeta 3) ^ i.val

/-- The observable `a = T₁ᴴ * W₁` for the `p = 3` Weyl witness.
-/
noncomputable def obsA : Matrix (Fin 3) (Fin 3) ℂ := matT1ᴴ * matW1

/-- The rational diagonal density matrix `ρ = diag(1/2, 1/3, 1/6)`.
-/
noncomputable def stateRho : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(1 / 2 : ℂ), (1 / 3 : ℂ), (1 / 6 : ℂ)]

/-- The state expectation `Φ(M) = tr(ρ M)`.
-/
noncomputable def phiState (M : Matrix (Fin 3) (Fin 3) ℂ) : ℂ := Matrix.trace (stateRho * M)

/-- **Proved:** Exact `p = 3` Weyl witness beyond commuting registers: `ρ = diag(1/2, 1/3, 1/6)` has
unit trace, `[T₁, a] ≠ 0`, both one-point functions vanish (`Φ a = 0`, `Φ T₁ = 0`), and the
connected correlation equals `-1/6 + (1/6) * ζ_3 ≠ 0`.
**Intuition:** Non-commuting Heisenberg–Weil coupling breaks the commuting-register factorisation
and produces an exact non-zero connected correlation.
-/
@[unconditional]
theorem weyl_p3_nonzero_connected_kms :
    Matrix.trace stateRho = 1 ∧
    matT1 * obsA ≠ obsA * matT1 ∧
    phiState obsA = 0 ∧
    phiState matT1 = 0 ∧
    phiState (obsA * matT1) - phiState obsA * phiState matT1 = -(1 / 6 : ℂ) + (1 / 6 : ℂ) * zeta 3 ∧
    phiState (obsA * matT1) - phiState obsA * phiState matT1 ≠ 0 := by
  have htr : Matrix.trace stateRho = 1 := by
    simp [stateRho, Matrix.trace, Fin.sum_univ_three]; norm_num
  have hphiA : phiState obsA = 0 := by
    simp [phiState, stateRho, obsA, matT1, matW1, Matrix.trace, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
  have hphiX : phiState matT1 = 0 := by
    simp [phiState, stateRho, matT1, Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
  have hzeta3_ne1 : zeta 3 ≠ 1 := by
    have h := chi_ne_one (p := 3) (by norm_num) (a := (1 : ZMod 3)) (by decide)
    have hval1 : (1 : ZMod 3).val = 1 := by decide
    simpa [chi, hval1] using h
  have hnoncomm : matT1 * obsA ≠ obsA * matT1 := fun h => by
    have h00 := congr_arg (fun M => M 0 0) h
    simp [obsA, matT1, matW1, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_three] at h00
    exact hzeta3_ne1 h00.symm
  have hphiAX : phiState (obsA * matT1) = -(1 / 6 : ℂ) + (1 / 6 : ℂ) * zeta 3 := by
    have hz2 : (zeta 3) ^ 2 = -1 - zeta 3 := by linear_combination zeta3_cyclotomic
    have hval : phiState (obsA * matT1) =
        (1 / 2 : ℂ) * zeta 3 + (1 / 3 : ℂ) * (zeta 3) ^ 2 + (1 / 6 : ℂ) := by
      simp [phiState, stateRho, obsA, matT1, matW1, Matrix.trace, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
    rw [hval, hz2]; ring
  have hcorr_eq : phiState (obsA * matT1) - phiState obsA * phiState matT1 =
      -(1 / 6 : ℂ) + (1 / 6 : ℂ) * zeta 3 := by rw [hphiAX, hphiA, hphiX]; ring
  have hcorr_ne : -(1 / 6 : ℂ) + (1 / 6 : ℂ) * zeta 3 ≠ 0 := fun h =>
    hzeta3_ne1 (by linear_combination 6 * h)
  exact ⟨htr, hnoncomm, hphiA, hphiX, hcorr_eq, hcorr_eq ▸ hcorr_ne⟩

/-- **Proved:** Commuting-register contrast: on any product state `ρ_A ⊗ₖ ρ_C` with
unit-trace factors (`tr(ρ_A) = 1`, `tr(ρ_C) = 1`), the register operator `1 ⊗ₖ R` commutes with
every system observable `A ⊗ₖ 1` and its connected correlation vanishes identically.
**Intuition:** Without non-commuting coupling between system and register, product states
force zero connected correlation for every observable pair.
-/
@[unconditional]
theorem wall3_commuting_register_zero_corr {dA dC : ℕ}
    (ρA A : Matrix (Fin dA) (Fin dA) ℂ) (ρC R : Matrix (Fin dC) (Fin dC) ℂ)
    (hρA : Matrix.trace ρA = 1) (hρC : Matrix.trace ρC = 1) :
    let Aext := A ⊗ₖ (1 : Matrix (Fin dC) (Fin dC) ℂ)
    let Xcomm := (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ R
    let Φ := fun M : Matrix (Fin dA × Fin dC) (Fin dA × Fin dC) ℂ => Matrix.trace ((ρA ⊗ₖ ρC) * M)
    Xcomm * Aext = Aext * Xcomm ∧
    Φ (Aext * Xcomm) - Φ Aext * Φ Xcomm = 0 := by
  have htr_kron : ∀ (M N : Matrix (Fin dA) (Fin dA) ℂ) (P Q : Matrix (Fin dC) (Fin dC) ℂ),
      Matrix.trace ((M ⊗ₖ P) * (N ⊗ₖ Q)) = Matrix.trace (M * N) * Matrix.trace (P * Q) :=
    fun _ _ _ _ => by rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  intro Aext Xcomm Φ
  have hcomm : Xcomm * Aext = Aext * Xcomm := by
    change ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ R) * (A ⊗ₖ (1 : Matrix (Fin dC) (Fin dC) ℂ)) =
           (A ⊗ₖ (1 : Matrix (Fin dC) (Fin dC) ℂ)) * ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ R)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
  have hAX : Aext * Xcomm = A ⊗ₖ R := by
    change (A ⊗ₖ (1 : Matrix (Fin dC) (Fin dC) ℂ)) * ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ R) = A ⊗ₖ R
    rw [← Matrix.mul_kronecker_mul]; simp
  refine ⟨hcomm, ?_⟩
  simp only [Φ, hAX]
  rw [htr_kron ρA A ρC R, htr_kron ρA A ρC 1, htr_kron ρA 1 ρC R]
  simp only [hρA, hρC, mul_one, one_mul, sub_self]

/-!
## Section 5: Headline Theorem
-/

/-- **Proved:** Headline theorem packaging the unconditional arbitrary-rank `(k, r)` discrete
Heisenberg–Weil seesaw (`c = 1`), level-`pn` commutator scaling and `p⁻⁴` residual-plane overlap
with positive Gram determinant, and explicit `p = 3` non-zero connected KMS correlation bypassing
exact commuting-register vanishing.
**Intuition:** Unifies all three discrete structural theorems into a single smoothness-free,
variation-free (`𝒱 = ∅`) Lean 4 statement.
-/
@[unconditional]
theorem arbitrary_rank_discrete_seesaw_and_kms_headline
    {p k r n : ℕ} (hp : p.Prime) (hodd : p ≠ 2) [NeZero p]
    (A₁ B₁ A₂ B₂ : MatIdx p k r) (a b : ResPlane p × ResPlane p) (x y : Fin 4 → ℚ) :
    (weylW B₁ ∘ₗ weylT A₁ = chi p (frob B₁ A₁) • (weylT A₁ ∘ₗ weylW B₁)) ∧
    (opTrace ((weylW (-B₁) ∘ₗ weylT (-A₁)) ∘ₗ (weylT A₂ ∘ₗ weylW B₂)) =
      if A₁ = A₂ ∧ B₁ = B₂ then (p : ℂ) ^ (k * r) else 0) ∧
    (∀ f g : WeylVec p k r, innerVec (weylD A₁ B₁ f) g = innerVec f (weylD (-A₁) (-B₁) g)) ∧
    (weylD A₁ B₁ ∘ₗ weylD A₂ B₂ =
      chi p ((2 : ZMod p)⁻¹ * (frob B₁ A₂ - frob A₁ B₂)) • weylD (A₁ + A₂) (B₁ + B₂)) ∧
    (∃ c : ℂ, c = 1 ∧
      ∀ (θ : MatIdx p k r) (f₁ : (Fin k → ZMod p) → ℂ) (f₂ : (Fin r → ZMod p) → ℂ),
        (∑ v : Fin r → ZMod p, star (thetaLiftKR p θ f₁ v) * f₂ v) =
          c * (∑ u : Fin k → ZMod p, star (f₁ u) * thetaLiftRK p θ f₂ u)) ∧
    (((p * n : ℕ) : ℚ) * sympE ((p : ℚ)⁻¹ • x) ((p : ℚ)⁻¹ • y) =
      (n : ℚ) * sympE x y / (p : ℚ)) ∧
    (p ∣ n → ∀ e : ZMod p, chi p ((n : ZMod p) * e) = 1) ∧
    (projP4 a ∘ₗ projQ4 b ∘ₗ projP4 a = ((p : ℂ) ^ 4)⁻¹ • projP4 a) ∧
    (0 < 1 - ((p : ℚ) ^ 4)⁻¹) ∧
    (phiState (obsA * matT1) - phiState obsA * phiState matT1 = -(1 / 6 : ℂ) + (1 / 6 : ℂ) * zeta 3 ∧
      phiState (obsA * matT1) - phiState obsA * phiState matT1 ≠ 0) :=
  ⟨weyl_comm hp.ne_zero A₁ B₁,
   weyl_hilbert_schmidt_ortho hp.two_le A₁ B₁ A₂ B₂,
   weylD_adjoint hp hodd A₁ B₁,
   weylD_cocycle hp hodd A₁ B₁ A₂ B₂,
   seesaw_uniform_scalar_one hp.ne_zero,
   level_pn_sympE_scaling hp.ne_zero x y,
   (level_pn_torsion_phase_dichotomy hp.two_le).2.1,
   (residual_tensor_square_overlap_and_gram hp.two_le a b).1,
   (residual_tensor_square_overlap_and_gram hp.two_le a b).2.2.1,
   (weyl_p3_nonzero_connected_kms).2.2.2.2⟩

end UniversalRelativityCert.Physics.ArbitraryRankDiscreteSeesawAndKMS
