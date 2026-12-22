import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# Native Return Knots, `B₃` Reduced Burau, `T(2, 11)` Seifert Module, and Twelve `M/4M` Gluings

**Proved:** Unconditional (`𝒱 = ∅`) formalization of the native return-knot algebra, the
`T(2, 11)` integral Alexander module and Seifert form, the Alexander quandle primes, and the
exact distinguishability of all twelve marked gluing states in `M/4M ≃ (ZMod 4)[t]/(Φ₂₂(t))`:
1. **Odd torus-knot family `T(2, 2m + 1)`:** Defines the alternating Alexander polynomial
   `alexPoly m = ∑_{j=0}^{2m} (-1)^j X^j ∈ ℤ[X]` and proves `(X + 1) * alexPoly m = X^(2m+1) + 1`,
   exact evaluations at `1, -1, -2, 2`, and specializations to `T(2, 3)` (`X² - X + 1`),
   `T(2, 5)` (`X⁴ - X³ + X² - X + 1`), and `T(2, 11)` (`Φ₂₂`).
2. **Hyperbolic/ribbon knots (`4₁`, `9₄₆`, `6₁`) and `B₃` reduced Burau:** Computes Alexander
   polynomials from explicit `2 × 2` Seifert matrices, proving `4₁` gives `X² - 3X + 1` (det `5`,
   discriminant `5`), while the distinct Seifert matrices of `9₄₆` and `6₁` yield the exact same
   polynomial `2X² - 5X + 2 = (2X - 1)(X - 2)` (det `9`, discriminant `9`, roots `{2, 2⁻¹}` over
   every field of characteristic `≠ 2`). Proves the `B₃` reduced Burau braid relation
   `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` over any commutative ring `R`, central full twist `(σ₁ σ₂)³ = t³ I`,
   explicit inverses for units `t : Rˣ`, and the figure-eight closure determinant
   `det(I - (σ₁ σ₂⁻¹)²) = -t⁻² (t² + t + 1) (t² - 3t + 1)`.
3. **`T(2, 11)` integral Alexander module, Seifert form, and quandle primes:** Defines the exact
   `10 × 10` companion matrix `T` of `Φ₂₂`, the Cartan matrix `A₁₀`, and the upper-bidiagonal
   Seifert matrix `V`, proving `V + Vᵀ = A₁₀`, `V T = Vᵀ`, `V` is unimodular over `ℤ` with
   explicit upper-triangular inverse `V⁻¹`, `V⁻¹ (X V - Vᵀ) = X I - T`, `T¹¹ = -I`, `Φ₂₂(T) = 0`,
   and `det(V - Vᵀ) = 1` (via the general skew-bidiagonal determinant lemma
   `det(skewBidiag n) = if Even n then 1 else 0`). Proves the 11-crossing two-strand linear
   Alexander quandle identity `M_a¹¹ - I = Φ₂₂(a) [[-1, 1], [a, -a]]`, evaluates
   `Φ₂₂(-1) = 11`, `Φ₂₂(-2) = 2047 = 23 * 89`, `Φ₂₂(2) = 683`, and verifies primality of
   `11, 23, 89, 683`.
4. **Twelve distinguishable marked gluings in `M/4M`:** Models `M/4M` as the quotient ring
   `GlueRing := (ZMod 4)[X] / (Φ₂₂(X))`, bridges it to the `T`-action on `Fin 10 → ZMod 4` via
   the signed cyclic basis `b_k = T^k d₀ = (-1)^k d_k`, certifies the three exact gluing units
   `u = R(1 - t - t⁸)`, `v = t⁻² R(2 - t)`, and `w = t⁻² R(-2 - t) u⁻¹` (with explicit
   denominator inverses in `GlueRing`), proves `u⁶ = v² = uvw = 1` and `uv = vu`, and proves via a
   kernel-verified strictly-sorted `264`-element key witness that all `264 = 22 × 6 × 2` products
   `t^i u^j v^k` are pairwise distinct in `GlueRing`. Consequently, all `12` marked states
   `(j, k) ∈ Fin 6 × Fin 2` remain pairwise inequivalent even modulo the full `22`-element phase
   orbit `{t^i}`, with no root census.

**Intuition:** Pairs the native Alexander polynomials and `B₃` Burau structure of low-complexity
return knots with the integral `T(2, 11)` Seifert module from the order-22 cycle, demonstrating
that the relative gluing in `M/4M` separates all twelve marked states independently of ambient
root counts.

* **Inputs:** Finite integer matrices, polynomials over `ℤ` and `ZMod 4`, and modular arithmetic.
* **Scope:** Identifying the explicit Seifert matrices and braid words with topological knots
  in `S³` uses classical knot theory. The algebraic, determinantal, quandle, and `M/4M` gluing identities are proved unconditionally.
* **Verification status:** Every exported headline theorem is tagged `@[unconditional]`
  (`𝒱 = ∅`) and depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Knots.NativeReturnKnotsAndGlue

open scoped Matrix BigOperators
open Polynomial

/-! ## Section 1: Odd Torus-Knot Family `T(2, 2m + 1)` Alexander Polynomials -/

/-- Alternating Alexander polynomial of the odd torus knot `T(2, 2m + 1)`:
`∑_{j=0}^{2m} (-1)^j X^j ∈ ℤ[X]`. -/
noncomputable def alexPoly (m : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ j • Polynomial.X ^ j

/-- Explicit `22`-nd cyclotomic polynomial `Φ₂₂(X) = ∑_{j=0}^{10} (-1)^j X^j ∈ ℤ[X]`. -/
noncomputable def phi22 : Polynomial ℤ := alexPoly 5

/-- **Proved:** For all `m : ℕ`, `(X + 1) * alexPoly m = X ^ (2 * m + 1) + 1` in `ℤ[X]`.
**Intuition:** Telescopes the alternating sum defining the `T(2, 2m + 1)` Alexander polynomial. -/
@[unconditional]
theorem alexPoly_mul_X_add_one (m : ℕ) :
    (Polynomial.X + 1) * alexPoly m = Polynomial.X ^ (2 * m + 1) + 1 := by
  induction m with
  | zero =>
    simp [alexPoly]
  | succ m ih =>
    have hsplit : alexPoly (m + 1) =
        alexPoly m - Polynomial.X ^ (2 * m + 1) + Polynomial.X ^ (2 * m + 2) := by
      unfold alexPoly
      have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
      have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
        rw [pow_add, pow_mul]; norm_num
      have heven : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
        have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [this, pow_mul]; norm_num
      rw [hodd, heven]
      simp [sub_eq_add_neg]
    rw [hsplit, mul_add, mul_sub, ih]
    ring

/-- **Proved:** For all `m : ℕ`, `(alexPoly m).eval 1 = 1`.
**Intuition:** Standard unit normalization for a single-component knot Alexander polynomial. -/
@[unconditional]
theorem alexPoly_eval_one (m : ℕ) : (alexPoly m).eval 1 = 1 := by
  have h := congrArg (Polynomial.eval (1 : ℤ)) (alexPoly_mul_X_add_one m)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_pow, one_pow] at h
  omega

/-- **Proved:** For all `m : ℕ`, `(alexPoly m).eval (-1) = 2 * m + 1`.
**Intuition:** Gives the exact knot determinant `|Δ(-1)| = 2m + 1` for every `T(2, 2m + 1)`. -/
@[unconditional]
theorem alexPoly_eval_neg_one (m : ℕ) : (alexPoly m).eval (-1) = (2 * m + 1 : ℤ) := by
  unfold alexPoly
  change Polynomial.evalRingHom (-1 : ℤ)
    (∑ j ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ j • Polynomial.X ^ j) = _
  rw [map_sum]
  have hterm : ∀ j : ℕ,
      Polynomial.evalRingHom (-1 : ℤ) ((-1 : ℤ) ^ j • Polynomial.X ^ j) = 1 := by
    intro j
    simp only [zsmul_eq_mul, map_mul, map_intCast, map_pow, coe_evalRingHom, eval_X,
      Int.cast_id]
    rw [← mul_pow]
    norm_num
  simp_rw [hterm]
  simp

/-- **Proved:** For all `m : ℕ`, `(alexPoly m).eval (-2) = 2 ^ (2 * m + 1) - 1`.
**Intuition:** Evaluating at `t = -2` recovers the exact Mersenne number `M_{2m+1}`. -/
@[unconditional]
theorem alexPoly_eval_neg_two (m : ℕ) :
    (alexPoly m).eval (-2) = (2 : ℤ) ^ (2 * m + 1) - 1 := by
  have h := congrArg (Polynomial.eval (-2 : ℤ)) (alexPoly_mul_X_add_one m)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_pow] at h
  have hpow : (-2 : ℤ) ^ (2 * m + 1) = -((2 : ℤ) ^ (2 * m + 1)) := by
    rw [show (-2 : ℤ) = -1 * 2 by norm_num, mul_pow, pow_add, pow_mul]
    norm_num
  rw [hpow] at h
  linarith

/-- **Proved:** For all `m : ℕ`, `3 * (alexPoly m).eval 2 = 2 ^ (2 * m + 1) + 1`.
**Intuition:** Evaluating at `t = 2` yields the exact Wagstaff numerator `(2^{2m+1} + 1)/3`. -/
@[unconditional]
theorem alexPoly_eval_two_mul_three (m : ℕ) :
    3 * (alexPoly m).eval 2 = (2 : ℤ) ^ (2 * m + 1) + 1 := by
  have h := congrArg (Polynomial.eval (2 : ℤ)) (alexPoly_mul_X_add_one m)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_pow] at h
  linarith

/-- **Proved:** Explicit expansions of `T(2, 3)` (`X² - X + 1`), `T(2, 5)`
(`X⁴ - X³ + X² - X + 1`), and `T(2, 11)` (`Φ₂₂`).
**Intuition:** Records the native low-twist torus knots and the distinguished `T(2, 11)` cycle. -/
@[unconditional]
theorem alexPoly_trefoil_cinquefoil_torus211 :
    alexPoly 1 = X ^ 2 - X + 1 ∧
    alexPoly 2 = X ^ 4 - X ^ 3 + X ^ 2 - X + 1 ∧
    phi22 = 1 - X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6 - X ^ 7 + X ^ 8 - X ^ 9 + X ^ 10 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold alexPoly
    simp [Finset.sum_range_succ]; ring
  · unfold alexPoly
    simp [Finset.sum_range_succ]; ring
  · unfold phi22 alexPoly
    simp [Finset.sum_range_succ]; ring

/-! ## Section 2: Hyperbolic/Ribbon Knots (`4₁`, `9₄₆`, `6₁`) and `B₃` Reduced Burau -/

/-- Normalized Alexander polynomial extracted from a `2 × 2` Seifert matrix `V`:
`-(X • V - Vᵀ).det ∈ ℤ[X]`. -/
noncomputable def alexFromSeifert (V : Matrix (Fin 2) (Fin 2) ℤ) : Polynomial ℤ :=
  -((Polynomial.X : Polynomial ℤ) • V.map (Polynomial.C : ℤ →+* Polynomial ℤ) -
      Vᵀ.map (Polynomial.C : ℤ →+* Polynomial ℤ)).det

/-- Explicit `2 × 2` Seifert matrix for the figure-eight knot `4₁`. -/
def seifert41 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, -1]

/-- Explicit `2 × 2` Seifert matrix for the stevedore knot `6₁`. -/
def seifert61 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, -2]

/-- Explicit `2 × 2` Seifert matrix for the pretzel/ribbon knot `9₄₆ = P(3, -3, 3)`. -/
def seifert946 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 2, 0]

/-- Alexander polynomial of the figure-eight knot `4₁`: `X² - 3X + 1`. -/
noncomputable def alex41 : Polynomial ℤ := Polynomial.X ^ 2 - 3 * Polynomial.X + 1

/-- Common Alexander polynomial of `9₄₆` and `6₁`: `2X² - 5X + 2`. -/
noncomputable def alex946And61 : Polynomial ℤ := 2 * Polynomial.X ^ 2 - 5 * Polynomial.X + 2

/-- **Proved:** `alexFromSeifert seifert41 = X² - 3X + 1`, with `det(V - Vᵀ) = 1`,
`alex41.eval (-1) = 5`, and quadratic discriminant `(-3)² - 4·1·1 = 5`.
**Intuition:** Algebraic signature of the amphichiral hyperbolic figure-eight knot `4₁`. -/
@[unconditional]
theorem figure_eight_alexander_and_seifert :
    alexFromSeifert seifert41 = alex41 ∧
    (seifert41 - seifert41ᵀ).det = 1 ∧
    alex41.eval (-1) = 5 ∧
    ((-3 : ℤ) ^ 2 - 4 * 1 * 1 = 5) := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · unfold alexFromSeifert seifert41 alex41
    simp [Matrix.det_fin_two]
    ring
  · decide
  · simp [alex41]

/-- **Proved:** `9₄₆` and `6₁` arise from distinct genus-1 Seifert matrices (with
`(seifert946 0 1) = 1` vs `(seifert61 0 1) = 0`) yet share the exact same Alexander polynomial
`2X² - 5X + 2 = (2X - 1)(X - 2)`, determinant `9`, and discriminant `(-5)² - 4·2·2 = 9 = 3²`.
**Intuition:** The Alexander polynomial cannot separate `9₄₆` from `6₁`, although their
Alexander presentation matrices already differ structurally (anti-diagonal vs unit entry). -/
@[unconditional]
theorem knots_946_and_61_share_alexander_poly :
    alexFromSeifert seifert946 = alex946And61 ∧
    alexFromSeifert seifert61 = alex946And61 ∧
    alexFromSeifert seifert946 = alexFromSeifert seifert61 ∧
    seifert946 ≠ seifert61 ∧
    alex946And61 = (2 * Polynomial.X - 1) * (Polynomial.X - 2) ∧
    (seifert946 - seifert946ᵀ).det = 1 ∧
    (seifert61 - seifert61ᵀ).det = 1 ∧
    alex946And61.eval (-1) = 9 ∧
    ((-5 : ℤ) ^ 2 - 4 * 2 * 2 = 3 ^ 2) := by
  have h946 : alexFromSeifert seifert946 = alex946And61 := by
    unfold alexFromSeifert seifert946 alex946And61
    simp [Matrix.det_fin_two]
    ring
  have h61 : alexFromSeifert seifert61 = alex946And61 := by
    unfold alexFromSeifert seifert61 alex946And61
    simp [Matrix.det_fin_two]
    ring
  have hne : seifert946 ≠ seifert61 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [seifert946, seifert61] at h01
  have hfac : alex946And61 = (2 * Polynomial.X - 1) * (Polynomial.X - 2) := by
    unfold alex946And61; ring
  refine ⟨h946, h61, h946.trans h61.symm, hne, hfac, ?_, ?_, ?_, by norm_num⟩
  · decide
  · decide
  · simp [alex946And61]

/-- **Proved:** Over any field `K` with `(2 : K) ≠ 0`, `a : K` is a root of
`2X² - 5X + 2` if and only if `a = 2 ∨ a = 2⁻¹`. In particular, for every odd prime `q`,
the exact roots in `ZMod q` are `{2, 2⁻¹}`.
**Intuition:** Splitting discriminant `9 = 3²` forces the Alexander roots of `9₄₆` and `6₁`
to lie in every odd prime field as the reciprocal pair `{2, 2⁻¹}`. -/
@[unconditional]
theorem alex946_and_61_roots_field {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a : K) :
    (2 * a ^ 2 - 5 * a + 2 = 0) ↔ (a = 2 ∨ a = (2 : K)⁻¹) := by
  have hfac : 2 * a ^ 2 - 5 * a + 2 = (2 * a - 1) * (a - 2) := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (h | h)
    · right
      have h1 : 2 * a = 1 := sub_eq_zero.mp h
      field_simp [h2]
      rwa [mul_comm]
    · left; exact sub_eq_zero.mp h
  · rintro (rfl | rfl)
    · right; ring
    · left; field_simp [h2]; ring

/-- **Proved:** Specialization of `alex946_and_61_roots_field` to any odd prime field `ZMod q`.
**Intuition:** Exact mod-`q` root set `{2, 2⁻¹}` shared by both `9₄₆` and `6₁`. -/
@[unconditional]
theorem alex946_and_61_roots_zmod {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) (a : ZMod q) :
    (2 * a ^ 2 - 5 * a + 2 = 0) ↔ (a = 2 ∨ a = (2 : ZMod q)⁻¹) := by
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hp : q.Prime := Fact.out
    rcases Nat.prime_two.eq_one_or_self_of_dvd q hdvd with h1 | h2'
    · exact hp.ne_one h1
    · exact hq h2'
  exact alex946_and_61_roots_field h2 a

/-- Reduced Burau generator `σ₁(t) = [[-t, 1], [0, 1]]` of the 3-strand braid group `B₃`. -/
def burauSigma1 {R : Type*} [CommRing R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  !![-t, 1; 0, 1]

/-- Reduced Burau generator `σ₂(t) = [[1, 0], [t, -t]]` of the 3-strand braid group `B₃`. -/
def burauSigma2 {R : Type*} [CommRing R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; t, -t]

/-- Inverse reduced Burau generator `σ₁(t)⁻¹` for a unit `t : Rˣ`. -/
def burauSigma1Inv {R : Type*} [CommRing R] (t : Rˣ) : Matrix (Fin 2) (Fin 2) R :=
  !![-(↑t⁻¹ : R), (↑t⁻¹ : R); 0, 1]

/-- Inverse reduced Burau generator `σ₂(t)⁻¹` for a unit `t : Rˣ`. -/
def burauSigma2Inv {R : Type*} [CommRing R] (t : Rˣ) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 1, -(↑t⁻¹ : R)]

/-- **Proved:** Over every commutative ring `R` and parameter `t : R`, the reduced Burau matrices
satisfy the `B₃` braid relation `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` and the full-twist identity
`(σ₁ σ₂)³ = t³ • 1`.
**Intuition:** Establishes a genuine `B₃` representation with central full twist `Δ² = (σ₁ σ₂)³`
acting by scalar multiplication by `t³`. -/
@[unconditional]
theorem burau_b3_braid_and_full_twist {R : Type*} [CommRing R] (t : R) :
    burauSigma1 t * burauSigma2 t * burauSigma1 t =
      burauSigma2 t * burauSigma1 t * burauSigma2 t ∧
    (burauSigma1 t * burauSigma2 t) ^ 3 = t ^ 3 • (1 : Matrix (Fin 2) (Fin 2) R) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [burauSigma1, burauSigma2, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [pow_succ, pow_succ, pow_one]
    have hp : burauSigma1 t * burauSigma2 t = !![0, -t; t, -t] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [burauSigma1, burauSigma2, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hp]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Proved:** For any unit `t : Rˣ`, `burauSigma1Inv t` and `burauSigma2Inv t` are exact
two-sided inverses of `burauSigma1 (t : R)` and `burauSigma2 (t : R)`, and the figure-eight
braid closure `(σ₁ σ₂⁻¹)²` satisfies
`det(1 - (σ₁ σ₂⁻¹)²) = -(t⁻¹)² * (t² + t + 1) * (t² - 3t + 1)`.
**Intuition:** Recovers the Burau factorization into the trivial-strand factor `1 + t + t²` and
the figure-eight Alexander polynomial `t² - 3t + 1`. -/
@[unconditional]
theorem burau_b3_inverses_and_figure_eight {R : Type*} [CommRing R] (t : Rˣ) :
    burauSigma1 (t : R) * burauSigma1Inv t = 1 ∧
    burauSigma1Inv t * burauSigma1 (t : R) = 1 ∧
    burauSigma2 (t : R) * burauSigma2Inv t = 1 ∧
    burauSigma2Inv t * burauSigma2 (t : R) = 1 ∧
    ((1 : Matrix (Fin 2) (Fin 2) R) - (burauSigma1 (t : R) * burauSigma2Inv t) ^ 2).det =
      -((↑t⁻¹ : R) ^ 2) * ((t : R) ^ 2 + (t : R) + 1) * ((t : R) ^ 2 - 3 * (t : R) + 1) := by
  have hmul : (t : R) * (↑t⁻¹ : R) = 1 := Units.mul_inv t
  have hmul' : (↑t⁻¹ : R) * (t : R) = 1 := Units.inv_mul t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [burauSigma1, burauSigma1Inv, Matrix.mul_apply, Fin.sum_univ_two, hmul]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [burauSigma1, burauSigma1Inv, Matrix.mul_apply, Fin.sum_univ_two, hmul']
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [burauSigma2, burauSigma2Inv, Matrix.mul_apply, Fin.sum_univ_two, hmul]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [burauSigma2, burauSigma2Inv, Matrix.mul_apply, Fin.sum_univ_two, hmul']
  · have hw : burauSigma1 (t : R) * burauSigma2Inv t =
        !![1 - (t : R), -(↑t⁻¹ : R); 1, -(↑t⁻¹ : R)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [burauSigma1, burauSigma2Inv, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hw, sq]
    have hw2 : (!![1 - (t : R), -(↑t⁻¹ : R); 1, -(↑t⁻¹ : R)] : Matrix (Fin 2) (Fin 2) R) *
        !![1 - (t : R), -(↑t⁻¹ : R); 1, -(↑t⁻¹ : R)] =
        !![(1 - (t : R)) ^ 2 - (↑t⁻¹ : R), -(↑t⁻¹ : R) * (1 - (t : R)) + (↑t⁻¹ : R) ^ 2;
           1 - (t : R) - (↑t⁻¹ : R), -(↑t⁻¹ : R) + (↑t⁻¹ : R) ^ 2] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
    rw [hw2, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, zero_sub]
    have hsq : (t : R) ^ 2 * (↑t⁻¹ : R) ^ 2 = 1 := by
      calc (t : R) ^ 2 * (↑t⁻¹ : R) ^ 2 = ((t : R) * (↑t⁻¹ : R)) ^ 2 := by ring
        _ = 1 := by rw [hmul]; ring
    have h3 : (t : R) ^ 3 * (↑t⁻¹ : R) ^ 2 = (t : R) := by
      calc (t : R) ^ 3 * (↑t⁻¹ : R) ^ 2 = (t : R) * ((t : R) ^ 2 * (↑t⁻¹ : R) ^ 2) := by ring
        _ = (t : R) := by rw [hsq, mul_one]
    have h4 : (t : R) ^ 4 * (↑t⁻¹ : R) ^ 2 = (t : R) ^ 2 := by
      calc (t : R) ^ 4 * (↑t⁻¹ : R) ^ 2 = (t : R) ^ 2 * ((t : R) ^ 2 * (↑t⁻¹ : R) ^ 2) := by ring
        _ = (t : R) ^ 2 := by rw [hsq, mul_one]
    have h21 : (t : R) ^ 2 * (↑t⁻¹ : R) = (t : R) := by
      calc (t : R) ^ 2 * (↑t⁻¹ : R) = (t : R) * ((t : R) * (↑t⁻¹ : R)) := by ring
        _ = (t : R) := by rw [hmul, mul_one]
    have h12 : (t : R) * (↑t⁻¹ : R) ^ 2 = (↑t⁻¹ : R) := by
      calc (t : R) * (↑t⁻¹ : R) ^ 2 = ((t : R) * (↑t⁻¹ : R)) * (↑t⁻¹ : R) := by ring
        _ = (↑t⁻¹ : R) := by rw [hmul, one_mul]
    calc
      (1 - ((1 - (t : R)) ^ 2 - (↑t⁻¹ : R))) * (1 - (-(↑t⁻¹ : R) + (↑t⁻¹ : R) ^ 2)) -
          (-(-(↑t⁻¹ : R) * (1 - (t : R)) + (↑t⁻¹ : R) ^ 2)) * (-(1 - (t : R) - (↑t⁻¹ : R)))
          = -(t : R) ^ 2 + 2 * (t : R) + 1 + 2 * (↑t⁻¹ : R) - (↑t⁻¹ : R) ^ 2 -
              (2 * (t : R) * (↑t⁻¹ : R) - 2) := by
            ring_nf
            rw [hsq, hmul]
            ring
      _ = -(t : R) ^ 2 + 2 * (t : R) + 1 + 2 * (↑t⁻¹ : R) - (↑t⁻¹ : R) ^ 2 := by
            rw [mul_assoc, hmul]; ring
      _ = -((↑t⁻¹ : R) ^ 2) * ((t : R) ^ 2 + (t : R) + 1) * ((t : R) ^ 2 - 3 * (t : R) + 1) := by
            ring_nf
            rw [h4, h3, hsq, h12]
            ring

/-! ## Section 3: `T(2, 11)` Integral Alexander Module, Seifert Form, and Quandle Primes -/

/-- Exact `10 × 10` companion matrix `T = C|_M` in the basis `d_i = e_i - e_{i+1}` (`0 ≤ i < 10`):
`T d_i = -d_{i+1}` for `i < 9`, `T d_9 = ∑_{i=0}^9 d_i`. -/
def companionT211 : Matrix (Fin 10) (Fin 10) ℤ :=
  fun i j =>
    if j.val = 9 then 1
    else if i.val = j.val + 1 then -1
    else 0

/-- The `A₁₀` Cartan matrix over `ℤ`. -/
def cartanA10 : Matrix (Fin 10) (Fin 10) ℤ :=
  fun i j =>
    if i.val = j.val then 2
    else if j.val = i.val + 1 ∨ i.val = j.val + 1 then -1
    else 0

/-- Upper-bidiagonal Seifert matrix `V` of `T(2, 11)` (`V_{ii} = 1`, `V_{i,i+1} = -1`). -/
def seifertV211 : Matrix (Fin 10) (Fin 10) ℤ :=
  fun i j =>
    if i.val = j.val then 1
    else if j.val = i.val + 1 then -1
    else 0

/-- Explicit integral inverse `V⁻¹` (upper triangular with all `1`s on and above the diagonal). -/
def seifertV211Inv : Matrix (Fin 10) (Fin 10) ℤ :=
  fun i j => if i.val ≤ j.val then 1 else 0

/-- General `n × n` skew-symmetric tridiagonal matrix with `-1` on the superdiagonal and `+1` on
the subdiagonal (`skewBidiag 10 = seifertV211 - seifertV211ᵀ`). -/
def skewBidiag (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    if j.val = i.val + 1 then -1
    else if i.val = j.val + 1 then 1
    else 0

/-- **Proved:** For every `n : ℕ`, `det (skewBidiag n) = if Even n then 1 else 0`.
**Intuition:** Double cofactor expansion along row `0` and column `0` drops the size by `2`
without changing the determinant. -/
@[unconditional]
theorem det_skewBidiag : ∀ n : ℕ, (skewBidiag n).det = if Even n then 1 else 0
  | 0 => by simp
  | 1 => by
    simp [skewBidiag]
  | n + 2 => by
    rw [Matrix.det_succ_row_zero]
    have hsum :
        (∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) * skewBidiag (n + 2) 0 j *
          ((skewBidiag (n + 2)).submatrix Fin.succ j.succAbove).det) =
        ((skewBidiag (n + 2)).submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove).det := by
      have hsingle : ∀ j : Fin (n + 2), j ≠ (1 : Fin (n + 2)) →
          (-1 : ℤ) ^ (j : ℕ) * skewBidiag (n + 2) 0 j *
            ((skewBidiag (n + 2)).submatrix Fin.succ j.succAbove).det = 0 := by
        intro j hj
        have hval : j.val ≠ 1 := by
          intro hv; apply hj; ext; exact hv
        have hz : skewBidiag (n + 2) 0 j = 0 := by
          unfold skewBidiag
          simp [hval]
        simp [hz]
      rw [Finset.sum_eq_single (1 : Fin (n + 2)) (fun j _ hj => hsingle j hj)
        (fun h => absurd (Finset.mem_univ _) h)]
      have h1val : ((1 : Fin (n + 2)) : ℕ) = 1 := rfl
      have hs : skewBidiag (n + 2) 0 1 = -1 := by unfold skewBidiag; simp
      rw [h1val, hs]
      simp
    rw [hsum]
    set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      (skewBidiag (n + 2)).submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove
    rw [Matrix.det_succ_column_zero]
    have hcol :
        (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) * M i 0 *
          (M.submatrix i.succAbove Fin.succ).det) =
        (M.submatrix (0 : Fin (n + 1)).succAbove Fin.succ).det := by
      have hsingle : ∀ i : Fin (n + 1), i ≠ 0 →
          (-1 : ℤ) ^ (i : ℕ) * M i 0 * (M.submatrix i.succAbove Fin.succ).det = 0 := by
        intro i hi
        have hval : i.val ≠ 0 := by intro hv; apply hi; ext; exact hv
        have hz : M i 0 = 0 := by
          show skewBidiag (n + 2) i.succ ((Fin.succ (0 : Fin (n + 1))).succAbove 0) = 0
          have h0 : (Fin.succ (0 : Fin (n + 1))).succAbove 0 = 0 := by
            simp [Fin.succAbove]
          rw [h0]
          unfold skewBidiag
          simp [hi]
        simp [hz]
      rw [Finset.sum_eq_single (0 : Fin (n + 1)) (fun i _ hi => hsingle i hi)
        (fun h => absurd (Finset.mem_univ _) h)]
      have hm00 : M 0 0 = 1 := by
        show skewBidiag (n + 2) 1 ((Fin.succ (0 : Fin (n + 1))).succAbove 0) = 1
        have h0 : (Fin.succ (0 : Fin (n + 1))).succAbove 0 = 0 := by
          simp [Fin.succAbove]
        rw [h0]
        unfold skewBidiag
        simp
      rw [hm00]
      simp
    rw [hcol]
    have hsub : M.submatrix (0 : Fin (n + 1)).succAbove Fin.succ = skewBidiag n := by
      ext i j
      show skewBidiag (n + 2) ((Fin.succAbove 0 i).succ)
        ((Fin.succ (0 : Fin (n + 1))).succAbove j.succ) = skewBidiag n i j
      have hi : (Fin.succAbove 0 i).succ = i.succ.succ := by
        simp [Fin.succAbove]
      have hj : (Fin.succ (0 : Fin (n + 1))).succAbove j.succ = j.succ.succ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]
      rw [hi, hj]
      unfold skewBidiag
      simp
    rw [hsub, det_skewBidiag n]
    have hev : Even (n + 2) ↔ Even n := by
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    simp [hev]

/-- **Proved:** `V + Vᵀ = A₁₀`, `V * T = Vᵀ`, `V * V⁻¹ = V⁻¹ * V = 1`, `det(V - Vᵀ) = 1`,
and the Alexander presentation identity `V⁻¹ (X • V - Vᵀ) = X • 1 - T`.
**Intuition:** Forces the `T(2, 11)` Seifert pairing on the signed cycle lattice `M`, with
unimodular `V` converting the Alexander matrix directly to the characteristic matrix `X I - T`. -/
@[unconditional]
theorem torus211_seifert_and_alexander_module :
    seifertV211 + seifertV211ᵀ = cartanA10 ∧
    seifertV211 * companionT211 = seifertV211ᵀ ∧
    seifertV211 * seifertV211Inv = 1 ∧
    seifertV211Inv * seifertV211 = 1 ∧
    (seifertV211 - seifertV211ᵀ).det = 1 ∧
    seifertV211Inv.map (Polynomial.C : ℤ →+* Polynomial ℤ) *
      ((Polynomial.X : Polynomial ℤ) • seifertV211.map (Polynomial.C : ℤ →+* Polynomial ℤ) -
        seifertV211ᵀ.map (Polynomial.C : ℤ →+* Polynomial ℤ)) =
      (Polynomial.X : Polynomial ℤ) • (1 : Matrix (Fin 10) (Fin 10) (Polynomial ℤ)) -
        companionT211.map (Polynomial.C : ℤ →+* Polynomial ℤ) := by
  have hsym : seifertV211 + seifertV211ᵀ = cartanA10 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hmono : seifertV211 * companionT211 = seifertV211ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hinvR : seifertV211 * seifertV211Inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hinvL : seifertV211Inv * seifertV211 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hskew : seifertV211 - seifertV211ᵀ = skewBidiag 10 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hdet : (seifertV211 - seifertV211ᵀ).det = 1 := by
    rw [hskew, det_skewBidiag 10]
    norm_num
  have hpres : seifertV211Inv.map (Polynomial.C : ℤ →+* Polynomial ℤ) *
      ((Polynomial.X : Polynomial ℤ) • seifertV211.map (Polynomial.C : ℤ →+* Polynomial ℤ) -
        seifertV211ᵀ.map (Polynomial.C : ℤ →+* Polynomial ℤ)) =
      (Polynomial.X : Polynomial ℤ) • (1 : Matrix (Fin 10) (Fin 10) (Polynomial ℤ)) -
        companionT211.map (Polynomial.C : ℤ →+* Polynomial ℤ) := by
    rw [← hmono]
    have hVmap : seifertV211Inv.map (Polynomial.C : ℤ →+* Polynomial ℤ) *
        seifertV211.map (Polynomial.C : ℤ →+* Polynomial ℤ) = 1 := by
      rw [← Matrix.map_mul, hinvL]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hVTmap : (seifertV211 * companionT211).map (Polynomial.C : ℤ →+* Polynomial ℤ) =
        seifertV211.map (Polynomial.C : ℤ →+* Polynomial ℤ) *
        companionT211.map (Polynomial.C : ℤ →+* Polynomial ℤ) := by
      rw [Matrix.map_mul]
    rw [hVTmap, mul_sub, Matrix.mul_smul, hVmap, ← Matrix.mul_assoc, hVmap, Matrix.one_mul]
  exact ⟨hsym, hmono, hinvR, hinvL, hdet, hpres⟩

/-- **Proved:** The companion matrix `T` satisfies `T¹¹ = -1`, `T²² = 1`, and
`∑_{k=0}^{10} (-1)^k T^k = 0`.
**Intuition:** Confirms `T` realizes the exact order-22 monodromy of `ℤ[t, t⁻¹]/(Φ₂₂(t))`. -/
@[unconditional]
theorem companionT211_order_22_and_phi22 :
    companionT211 ^ 11 = -1 ∧
    companionT211 ^ 22 = 1 ∧
    (∑ k ∈ Finset.range 11, (-1 : ℤ) ^ k • companionT211 ^ k) = 0 := by
  have hphi : (∑ k ∈ Finset.range 11, (-1 : ℤ) ^ k • companionT211 ^ k) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hmul : (companionT211 + 1) * (∑ k ∈ Finset.range 11, (-1 : ℤ) ^ k • companionT211 ^ k) =
      companionT211 ^ 11 + 1 := by
    rw [Finset.mul_sum]
    have hstep : ∀ k : ℕ,
        (companionT211 + 1) * ((-1 : ℤ) ^ k • companionT211 ^ k) =
        (-1 : ℤ) ^ k • companionT211 ^ (k + 1) + (-1 : ℤ) ^ k • companionT211 ^ k := by
      intro k
      rw [add_mul, one_mul, Matrix.mul_smul, ← pow_succ']
    simp_rw [hstep, Finset.sum_add_distrib]
    have htele : ∀ m : ℕ,
        (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k • companionT211 ^ (k + 1)) +
        (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k • companionT211 ^ k) =
        (-1 : ℤ) ^ m • companionT211 ^ (m + 1) + 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ (fun k => (-1 : ℤ) ^ k • companionT211 ^ (k + 1)) (m + 1),
            Finset.sum_range_succ (fun k => (-1 : ℤ) ^ k • companionT211 ^ k) (m + 1)]
        have hadd : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by
          rw [pow_succ]; ring
        have hcancel :
            (-1 : ℤ) ^ m • companionT211 ^ (m + 1) +
            (-1 : ℤ) ^ (m + 1) • companionT211 ^ (m + 1) = 0 := by
          rw [hadd, neg_smul, add_neg_cancel]
        calc
          (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k • companionT211 ^ (k + 1) +
              (-1 : ℤ) ^ (m + 1) • companionT211 ^ (m + 1 + 1)) +
            (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k • companionT211 ^ k +
              (-1 : ℤ) ^ (m + 1) • companionT211 ^ (m + 1))
              = ((∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k • companionT211 ^ (k + 1)) +
                  (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k • companionT211 ^ k)) +
                (-1 : ℤ) ^ (m + 1) • companionT211 ^ (m + 1 + 1) +
                (-1 : ℤ) ^ (m + 1) • companionT211 ^ (m + 1) := by abel
          _ = ((-1 : ℤ) ^ m • companionT211 ^ (m + 1) + 1) +
                (-1 : ℤ) ^ (m + 1) • companionT211 ^ (m + 1 + 1) +
                (-1 : ℤ) ^ (m + 1) • companionT211 ^ (m + 1) := by rw [ih]
          _ = (-1 : ℤ) ^ (m + 1) • companionT211 ^ (m + 1 + 1) + 1 +
                ((-1 : ℤ) ^ m • companionT211 ^ (m + 1) +
                  (-1 : ℤ) ^ (m + 1) • companionT211 ^ (m + 1)) := by abel
          _ = (-1 : ℤ) ^ (m + 1) • companionT211 ^ (m + 1 + 1) + 1 := by
                rw [hcancel, add_zero]
    rw [htele 10]
    norm_num
  have h11 : companionT211 ^ 11 = -1 := by
    rw [hphi, mul_zero] at hmul
    exact eq_neg_of_add_eq_zero_left hmul.symm
  have h22 : companionT211 ^ 22 = 1 := by
    calc companionT211 ^ 22 = (companionT211 ^ 11) ^ 2 := by rw [← pow_mul]
      _ = (-1) ^ 2 := by rw [h11]
      _ = 1 := by simp
  exact ⟨h11, h22, hphi⟩

/-- Two-strand linear Alexander quandle crossing operator `B_a(x, y) = (y, a x + (1 - a) y)`. -/
def quandleStep {R : Type*} [CommRing R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; a, 1 - a]

/-- Evaluation of `Φ₂₂` at `a` in any commutative ring `R`. -/
def phi22Eval {R : Type*} [CommRing R] (a : R) : R :=
  1 - a + a ^ 2 - a ^ 3 + a ^ 4 - a ^ 5 + a ^ 6 - a ^ 7 + a ^ 8 - a ^ 9 + a ^ 10

/-- **Proved:** Over any commutative ring `R`, `(quandleStep a)¹¹ - 1 = Φ₂₂(a) • [[-1, 1], [a, -a]]`.
**Intuition:** Closing the 11-crossing two-strand braid admits nonconstant linear Alexander
colourings over a prime field `𝔽_q` precisely when `q ∣ Φ₂₂(a)`. -/
@[unconditional]
theorem quandle_step_pow_eleven {R : Type*} [CommRing R] (a : R) :
    (quandleStep a) ^ 11 - 1 = phi22Eval a • !![(-1 : R), 1; a, -a] := by
  have hgeom : ∀ k : ℕ, 1 - a * (∑ j ∈ Finset.range k, (-a) ^ j) =
      ∑ j ∈ Finset.range (k + 1), (-a) ^ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [← ihk]; ring
  have hpow : ∀ n : ℕ, n ≥ 1 →
      (quandleStep a) ^ n =
      !![a * (∑ j ∈ Finset.range (n - 1), (-a) ^ j),
         ∑ j ∈ Finset.range n, (-a) ^ j;
         a * (∑ j ∈ Finset.range n, (-a) ^ j),
         1 - a * (∑ j ∈ Finset.range n, (-a) ^ j)] := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        rw [pow_one]
        ext i j; fin_cases i <;> fin_cases j <;> simp [quandleStep]
      | succ m =>
        rw [pow_succ, ih (by omega)]
        have hm : m + 1 - 1 = m := by omega
        have hm2 : m + 1 + 1 - 1 = m + 1 := by omega
        rw [hm, hm2]
        have hg := hgeom m
        have hg1 := hgeom (m + 1)
        ext i j
        fin_cases i <;> fin_cases j
        · simp [quandleStep, Matrix.mul_apply, Fin.sum_univ_two]
          exact mul_comm _ _
        · simp [quandleStep, Matrix.mul_apply, Fin.sum_univ_two]
          rw [show m + 1 + 1 = (m + 1) + 1 from rfl, ← hg1]
          linear_combination -hg
        · simp [quandleStep, Matrix.mul_apply, Fin.sum_univ_two]
          linear_combination a * hg1
        · simp [quandleStep, Matrix.mul_apply, Fin.sum_univ_two]
          linear_combination -a * hg1
  rw [hpow 11 (by omega)]
  have hsum10 : a * ∑ j ∈ Finset.range 10, (-a) ^ j = 1 - phi22Eval a := by
    unfold phi22Eval
    simp [Finset.sum_range_succ]; ring
  have hsum11 : ∑ j ∈ Finset.range 11, (-a) ^ j = phi22Eval a := by
    unfold phi22Eval
    simp [Finset.sum_range_succ]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hsum10, hsum11] <;> exact mul_comm _ _

/-- **Proved:** Exact evaluations `Φ₂₂(-1) = 11`, `Φ₂₂(-2) = 2047 = 23 * 89`, `Φ₂₂(2) = 683`,
and primality of `11, 23, 89, 683`.
**Intuition:** Pinpoints the exact Fox prime `11` and the signed doubling quandle primes
`(23, 89)` and `683` of `T(2, 11)`. -/
@[unconditional]
theorem torus211_quandle_evaluations_and_primes :
    phi22.eval (-1) = 11 ∧
    phi22.eval (-2) = 2047 ∧
    phi22.eval (-2) = 23 * 89 ∧
    phi22.eval 2 = 683 ∧
    Nat.Prime 11 ∧ Nat.Prime 23 ∧ Nat.Prime 89 ∧ Nat.Prime 683 := by
  have hn1 : phi22.eval (-1) = 11 := by
    simpa [phi22] using alexPoly_eval_neg_one 5
  have hn2 : phi22.eval (-2) = 2047 := by
    have h := alexPoly_eval_neg_two 5
    norm_num at h
    exact h
  have hp2 : phi22.eval 2 = 683 := by
    have h := alexPoly_eval_two_mul_three 5
    norm_num at h
    change 3 * phi22.eval 2 = 2049 at h
    omega
  refine ⟨hn1, hn2, by omega, hp2, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-! ## Section 4: Twelve Distinguishable Marked Gluings in `M/4M ≃ (ZMod 4)[t]/(Φ₂₂(t))` -/

/-- The `22`-nd cyclotomic polynomial reduced modulo `4`: `Φ₂₂(X) ∈ (ZMod 4)[X]`. -/
noncomputable def phi22Mod4 : Polynomial (ZMod 4) :=
  1 - X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6 - X ^ 7 + X ^ 8 - X ^ 9 + X ^ 10

/-- The quotient ring `M/4M ≃ (ZMod 4)[X] / (Φ₂₂(X))`. -/
abbrev GlueRing : Type := Polynomial (ZMod 4) ⧸ Ideal.span {phi22Mod4}

/-- Canonical quotient homomorphism `(ZMod 4)[X] →+* GlueRing`. -/
noncomputable def mk4 : Polynomial (ZMod 4) →+* GlueRing :=
  Ideal.Quotient.mk (Ideal.span {phi22Mod4})

/-- Distinguished monodromy generator `t = [X] ∈ GlueRing`. -/
noncomputable def tR4 : GlueRing := mk4 Polynomial.X

/-- Inverse monodromy generator `t⁻¹ = t²¹ ∈ GlueRing`. -/
noncomputable def tR4Inv : GlueRing := tR4 ^ 21

/-- **Proved:** `phi22Mod4` is monic of degree `10` over `ZMod 4`.
**Intuition:** Guarantees the `10` residue coordinates `0..9` form a free `ℤ/4`-basis of
`M/4M`. -/
@[unconditional]
theorem phi22Mod4_monic_and_natDegree :
    phi22Mod4.Monic ∧ phi22Mod4.natDegree = 10 := by
  have hdeg_lt :
      (1 - X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6 - X ^ 7 + X ^ 8 - X ^ 9 :
        Polynomial (ZMod 4)).natDegree < 10 := by
    compute_degree!
  have hsplit : phi22Mod4 = Polynomial.X ^ 10 +
      (1 - X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6 - X ^ 7 + X ^ 8 - X ^ 9) := by
    unfold phi22Mod4; ring
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have hdeg : phi22Mod4.natDegree = 10 := by
    rw [hsplit, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 10
    · rw [Polynomial.natDegree_X_pow 10]; exact hdeg_lt
  have hmon : phi22Mod4.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hsplit, Polynomial.coeff_add,
      Polynomial.coeff_X_pow_self, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, add_zero]
  exact ⟨hmon, hdeg⟩

/-- Fast 10-coefficient polynomial representation modulo `4` for kernel-verified `M/4M` arithmetic. -/
@[ext]
structure Raw4 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  deriving DecidableEq, Repr

/-- Normalization predicate: every coefficient lies in `{0, 1, 2, 3}`. -/
def Raw4.isNorm (a : Raw4) : Prop :=
  a.c0 < 4 ∧ a.c1 < 4 ∧ a.c2 < 4 ∧ a.c3 < 4 ∧ a.c4 < 4 ∧
  a.c5 < 4 ∧ a.c6 < 4 ∧ a.c7 < 4 ∧ a.c8 < 4 ∧ a.c9 < 4

/-- Bit-packed `20`-bit natural key for fast strict-order distinctness verification. -/
def Raw4.pack (a : Raw4) : ℕ :=
  a.c0 + 4 * (a.c1 + 4 * (a.c2 + 4 * (a.c3 + 4 * (a.c4 +
    4 * (a.c5 + 4 * (a.c6 + 4 * (a.c7 + 4 * (a.c8 + 4 * a.c9))))))))

/-- Multiplicative identity `1` in `Raw4`. -/
def Raw4.one : Raw4 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Monodromy generator `t` in `Raw4`. -/
def Raw4.tGen : Raw4 := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Multiplication by `t` modulo `(4, Φ₂₂(t))`, using `t¹⁰ ≡ 3 + t + 3t² + ... + t⁹ (mod 4)`. -/
def Raw4.mulT (a : Raw4) : Raw4 :=
  ⟨(3 * a.c9) % 4,
   (a.c0 + a.c9) % 4,
   (a.c1 + 3 * a.c9) % 4,
   (a.c2 + a.c9) % 4,
   (a.c3 + 3 * a.c9) % 4,
   (a.c4 + a.c9) % 4,
   (a.c5 + 3 * a.c9) % 4,
   (a.c6 + a.c9) % 4,
   (a.c7 + 3 * a.c9) % 4,
   (a.c8 + a.c9) % 4⟩

/-- Fast flat multiplication `a * b` in `Raw4` using `t¹¹ ≡ 3 (mod 4)` and `t¹⁰ ≡ 3 + t + 3t² + ... + t⁹ (mod 4)`. -/
def Raw4.mul (a b : Raw4) : Raw4 :=
  let s0 := a.c0 * b.c0
  let s1 := a.c0 * b.c1 + a.c1 * b.c0
  let s2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let s3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let s4 := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let s5 := a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0
  let s6 := a.c0 * b.c6 + a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1 + a.c6 * b.c0
  let s7 := a.c0 * b.c7 + a.c1 * b.c6 + a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2 + a.c6 * b.c1 + a.c7 * b.c0
  let s8 := a.c0 * b.c8 + a.c1 * b.c7 + a.c2 * b.c6 + a.c3 * b.c5 + a.c4 * b.c4 + a.c5 * b.c3 + a.c6 * b.c2 + a.c7 * b.c1 + a.c8 * b.c0
  let s9 := a.c0 * b.c9 + a.c1 * b.c8 + a.c2 * b.c7 + a.c3 * b.c6 + a.c4 * b.c5 + a.c5 * b.c4 + a.c6 * b.c3 + a.c7 * b.c2 + a.c8 * b.c1 + a.c9 * b.c0
  let s10 := a.c1 * b.c9 + a.c2 * b.c8 + a.c3 * b.c7 + a.c4 * b.c6 + a.c5 * b.c5 + a.c6 * b.c4 + a.c7 * b.c3 + a.c8 * b.c2 + a.c9 * b.c1
  let s11 := a.c2 * b.c9 + a.c3 * b.c8 + a.c4 * b.c7 + a.c5 * b.c6 + a.c6 * b.c5 + a.c7 * b.c4 + a.c8 * b.c3 + a.c9 * b.c2
  let s12 := a.c3 * b.c9 + a.c4 * b.c8 + a.c5 * b.c7 + a.c6 * b.c6 + a.c7 * b.c5 + a.c8 * b.c4 + a.c9 * b.c3
  let s13 := a.c4 * b.c9 + a.c5 * b.c8 + a.c6 * b.c7 + a.c7 * b.c6 + a.c8 * b.c5 + a.c9 * b.c4
  let s14 := a.c5 * b.c9 + a.c6 * b.c8 + a.c7 * b.c7 + a.c8 * b.c6 + a.c9 * b.c5
  let s15 := a.c6 * b.c9 + a.c7 * b.c8 + a.c8 * b.c7 + a.c9 * b.c6
  let s16 := a.c7 * b.c9 + a.c8 * b.c8 + a.c9 * b.c7
  let s17 := a.c8 * b.c9 + a.c9 * b.c8
  let s18 := a.c9 * b.c9
  ⟨(s0 + 3 * s11 + 3 * s10) % 4,
   (s1 + 3 * s12 + s10) % 4,
   (s2 + 3 * s13 + 3 * s10) % 4,
   (s3 + 3 * s14 + s10) % 4,
   (s4 + 3 * s15 + 3 * s10) % 4,
   (s5 + 3 * s16 + s10) % 4,
   (s6 + 3 * s17 + 3 * s10) % 4,
   (s7 + 3 * s18 + s10) % 4,
   (s8 + 3 * s10) % 4,
   (s9 + s10) % 4⟩

/-- Natural power `a ^ n` in `Raw4`. -/
def Raw4.pow (a : Raw4) : ℕ → Raw4
  | 0 => Raw4.one
  | n + 1 => a.mul (a.pow n)

/-- Embedding of `Raw4` as a degree-`< 10` polynomial in `(ZMod 4)[X]`. -/
noncomputable def Raw4.toPoly (a : Raw4) : Polynomial (ZMod 4) :=
  C (a.c0 : ZMod 4) +
  C (a.c1 : ZMod 4) * X +
  C (a.c2 : ZMod 4) * X ^ 2 +
  C (a.c3 : ZMod 4) * X ^ 3 +
  C (a.c4 : ZMod 4) * X ^ 4 +
  C (a.c5 : ZMod 4) * X ^ 5 +
  C (a.c6 : ZMod 4) * X ^ 6 +
  C (a.c7 : ZMod 4) * X ^ 7 +
  C (a.c8 : ZMod 4) * X ^ 8 +
  C (a.c9 : ZMod 4) * X ^ 9

/-- Projection of `Raw4` into the quotient ring `GlueRing`. -/
noncomputable def Raw4.toR4 (a : Raw4) : GlueRing := mk4 a.toPoly

/-- Vector representation `Fin 10 → ZMod 4` of `Raw4` in the cyclic basis `b_k = T^k d₀ = (-1)^k d_k`. -/
def Raw4.toVec4 (a : Raw4) : Fin 10 → ZMod 4
  | ⟨0, _⟩ => (a.c0 : ZMod 4)
  | ⟨1, _⟩ => (a.c1 : ZMod 4)
  | ⟨2, _⟩ => (a.c2 : ZMod 4)
  | ⟨3, _⟩ => (a.c3 : ZMod 4)
  | ⟨4, _⟩ => (a.c4 : ZMod 4)
  | ⟨5, _⟩ => (a.c5 : ZMod 4)
  | ⟨6, _⟩ => (a.c6 : ZMod 4)
  | ⟨7, _⟩ => (a.c7 : ZMod 4)
  | ⟨8, _⟩ => (a.c8 : ZMod 4)
  | ⟨9, _⟩ => (a.c9 : ZMod 4)

/-- Change of basis from the cyclic basis `b_k = (-1)^k d_k` to the difference basis `d_k`. -/
def signBasisToDiff (v : Fin 10 → ZMod 4) : Fin 10 → ZMod 4 :=
  fun k => ((-1 : ZMod 4) ^ k.val) * v k

/-- **Proved:** `Raw4.mulT` intertwines `signBasisToDiff` with the exact mod-4 reduction of the
`T(2, 11)` companion matrix `companionT211`.
**Intuition:** Confirms `Raw4` computes the actual monodromy action of `C` on `M/4M`. -/
@[unconditional]
theorem raw4_mulT_matches_companionT211 (a : Raw4) :
    signBasisToDiff a.mulT.toVec4 =
      (companionT211.map (Int.castRingHom (ZMod 4))) *ᵥ signBasisToDiff a.toVec4 := by
  ext i
  have hcast : ∀ x : ℕ, ((x % 4 : ℕ) : ZMod 4) = (x : ZMod 4) := fun x => by
    simp [ZMod.natCast_mod]
  have h3 : (3 : ZMod 4) = -1 := by decide
  fin_cases i <;>
    (simp [signBasisToDiff, Raw4.mulT, Raw4.toVec4, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, companionT211, hcast]
     first | (rw [h3]; ring) | ring)

private theorem raw4_isNorm_mul (a b : Raw4) : (a.mul b).isNorm := by
  unfold Raw4.isNorm Raw4.mul
  dsimp only
  refine ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
          Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
          Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
          Nat.mod_lt _ (by omega)⟩

private theorem mk4_phi22_eq_zero : mk4 phi22Mod4 = 0 := by
  unfold mk4
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))

private theorem tR4_pow_ten :
    tR4 ^ 10 = -1 + tR4 - tR4 ^ 2 + tR4 ^ 3 - tR4 ^ 4 +
      tR4 ^ 5 - tR4 ^ 6 + tR4 ^ 7 - tR4 ^ 8 + tR4 ^ 9 := by
  have h := mk4_phi22_eq_zero
  unfold phi22Mod4 at h
  change mk4 (1 - Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4 -
    Polynomial.X ^ 5 + Polynomial.X ^ 6 - Polynomial.X ^ 7 + Polynomial.X ^ 8 -
    Polynomial.X ^ 9 + Polynomial.X ^ 10) = 0 at h
  simp only [map_add, map_sub, map_one, map_pow] at h
  change 1 - tR4 + tR4 ^ 2 - tR4 ^ 3 + tR4 ^ 4 - tR4 ^ 5 +
    tR4 ^ 6 - tR4 ^ 7 + tR4 ^ 8 - tR4 ^ 9 + tR4 ^ 10 = 0 at h
  linear_combination h

private theorem tR4_pow_eleven : tR4 ^ 11 = -1 := by
  have h := tR4_pow_ten
  linear_combination tR4 * h + h

private theorem four_eq_zero_glue : ((4 : ℕ) : GlueRing) = 0 := by
  have h4z : ((4 : ℕ) : ZMod 4) = 0 := by decide
  have h4p : ((4 : ℕ) : Polynomial (ZMod 4)) = 0 := by
    rw [← map_natCast (Polynomial.C : ZMod 4 →+* Polynomial (ZMod 4)) 4, h4z, map_zero]
  rw [← map_natCast mk4 4, h4p, map_zero]

private theorem three_eq_neg_one_glue : ((3 : ℕ) : GlueRing) = -1 := by
  have h := four_eq_zero_glue
  push_cast at h
  linear_combination h

private theorem mk4_C_natCast (n : ℕ) : mk4 (Polynomial.C (n : ZMod 4)) = (n : GlueRing) := by
  rw [map_natCast, map_natCast]

private theorem toR4_eq_sum (a : Raw4) :
    a.toR4 =
      (a.c0 : GlueRing) +
      (a.c1 : GlueRing) * tR4 +
      (a.c2 : GlueRing) * tR4 ^ 2 +
      (a.c3 : GlueRing) * tR4 ^ 3 +
      (a.c4 : GlueRing) * tR4 ^ 4 +
      (a.c5 : GlueRing) * tR4 ^ 5 +
      (a.c6 : GlueRing) * tR4 ^ 6 +
      (a.c7 : GlueRing) * tR4 ^ 7 +
      (a.c8 : GlueRing) * tR4 ^ 8 +
      (a.c9 : GlueRing) * tR4 ^ 9 := by
  unfold Raw4.toR4 Raw4.toPoly tR4
  simp only [map_add, map_mul, map_pow, mk4_C_natCast]

private theorem glue_natCast_mod (n : ℕ) : ((n % 4 : ℕ) : GlueRing) = (n : GlueRing) := by
  have h4 := four_eq_zero_glue
  have hdiv := Nat.div_add_mod n 4
  have hcast : ((4 * (n / 4) + n % 4 : ℕ) : GlueRing) = (n : GlueRing) := by rw [hdiv]
  rw [Nat.cast_add, Nat.cast_mul, h4, zero_mul, zero_add] at hcast
  exact hcast

private theorem toR4_mulT (a : Raw4) : a.mulT.toR4 = tR4 * a.toR4 := by
  rw [toR4_eq_sum a.mulT, toR4_eq_sum a]
  unfold Raw4.mulT
  dsimp only
  simp only [glue_natCast_mod, Nat.cast_add, Nat.cast_mul, three_eq_neg_one_glue]
  ring_nf
  rw [tR4_pow_ten]
  ring

private theorem fold_phi22_glue (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 s12 s13 s14 s15 s16 s17 s18 : GlueRing) :
    (s0 + (-1) * s11 + (-1) * s10) +
    (s1 + (-1) * s12 + s10) * tR4 +
    (s2 + (-1) * s13 + (-1) * s10) * tR4 ^ 2 +
    (s3 + (-1) * s14 + s10) * tR4 ^ 3 +
    (s4 + (-1) * s15 + (-1) * s10) * tR4 ^ 4 +
    (s5 + (-1) * s16 + s10) * tR4 ^ 5 +
    (s6 + (-1) * s17 + (-1) * s10) * tR4 ^ 6 +
    (s7 + (-1) * s18 + s10) * tR4 ^ 7 +
    (s8 + (-1) * s10) * tR4 ^ 8 +
    (s9 + s10) * tR4 ^ 9 =
    s0 + s1 * tR4 + s2 * tR4 ^ 2 + s3 * tR4 ^ 3 + s4 * tR4 ^ 4 +
    s5 * tR4 ^ 5 + s6 * tR4 ^ 6 + s7 * tR4 ^ 7 + s8 * tR4 ^ 8 + s9 * tR4 ^ 9 +
    s10 * tR4 ^ 10 + s11 * tR4 ^ 11 + s12 * tR4 ^ 12 + s13 * tR4 ^ 13 +
    s14 * tR4 ^ 14 + s15 * tR4 ^ 15 + s16 * tR4 ^ 16 + s17 * tR4 ^ 17 + s18 * tR4 ^ 18 := by
  linear_combination
    -s10 * tR4_pow_ten - s11 * tR4_pow_eleven -
    s12 * tR4 * tR4_pow_eleven - s13 * tR4 ^ 2 * tR4_pow_eleven -
    s14 * tR4 ^ 3 * tR4_pow_eleven - s15 * tR4 ^ 4 * tR4_pow_eleven -
    s16 * tR4 ^ 5 * tR4_pow_eleven - s17 * tR4 ^ 6 * tR4_pow_eleven -
    s18 * tR4 ^ 7 * tR4_pow_eleven

private theorem toR4_mul (a b : Raw4) : (a.mul b).toR4 = a.toR4 * b.toR4 := by
  rw [toR4_eq_sum (a.mul b), toR4_eq_sum a, toR4_eq_sum b]
  unfold Raw4.mul
  dsimp only
  simp only [glue_natCast_mod, Nat.cast_add, Nat.cast_mul, three_eq_neg_one_glue]
  rw [fold_phi22_glue]
  ring

private theorem toR4_one : Raw4.one.toR4 = 1 := by
  rw [toR4_eq_sum]; simp [Raw4.one]

private theorem toR4_tGen : Raw4.tGen.toR4 = tR4 := by
  rw [toR4_eq_sum]; simp [Raw4.tGen]

private theorem toR4_pow (a : Raw4) : ∀ n : ℕ, (a.pow n).toR4 = a.toR4 ^ n
  | 0 => by simp [Raw4.pow, toR4_one]
  | n + 1 => by rw [Raw4.pow, toR4_mul, toR4_pow a n, pow_succ']

private theorem toPoly_coeff (a : Raw4) (k : ℕ) :
    a.toPoly.coeff k =
      match k with
      | 0 => (a.c0 : ZMod 4)
      | 1 => (a.c1 : ZMod 4)
      | 2 => (a.c2 : ZMod 4)
      | 3 => (a.c3 : ZMod 4)
      | 4 => (a.c4 : ZMod 4)
      | 5 => (a.c5 : ZMod 4)
      | 6 => (a.c6 : ZMod 4)
      | 7 => (a.c7 : ZMod 4)
      | 8 => (a.c8 : ZMod 4)
      | 9 => (a.c9 : ZMod 4)
      | _ => 0 := by
  unfold Raw4.toPoly
  match k with
  | 0 => simp [Polynomial.coeff_X_pow]
  | 1 => simp [Polynomial.coeff_X_pow]
  | 2 => simp [Polynomial.coeff_X_pow]
  | 3 => simp [Polynomial.coeff_X_pow]
  | 4 => simp [Polynomial.coeff_X_pow]
  | 5 => simp [Polynomial.coeff_X_pow]
  | 6 => simp [Polynomial.coeff_X_pow]
  | 7 => simp [Polynomial.coeff_X_pow]
  | 8 => simp [Polynomial.coeff_X_pow]
  | 9 => simp [Polynomial.coeff_X_pow]
  | n + 10 =>
    simp

private theorem zmod4_val_eq_of_lt {x y : ℕ} (hx : x < 4) (hy : y < 4)
    (h : (x : ZMod 4) = (y : ZMod 4)) : x = y := by
  have h1 := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
  exact h1

/-- **Proved:** `Raw4.toR4` is injective on normalized `Raw4` elements.
**Intuition:** `Φ₂₂` is monic of degree `10`, so no nonzero polynomial of degree `< 10` lies in
`(Φ₂₂)` even over the non-domain `ZMod 4`. -/
@[unconditional]
theorem toR4_injective_of_isNorm {a b : Raw4} (ha : a.isNorm) (hb : b.isNorm)
    (h : a.toR4 = b.toR4) : a = b := by
  have hmem : a.toPoly - b.toPoly ∈ Ideal.span {phi22Mod4} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    exact sub_eq_zero.mpr h
  rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
  have hzero : a.toPoly - b.toPoly = 0 := by
    by_contra hne
    have hqne : q ≠ 0 := by
      intro hz; apply hne; rw [hq, hz, mul_zero]
    have hdeg_phi := phi22Mod4_monic_and_natDegree
    have hdeg_mul : (phi22Mod4 * q).natDegree = 10 + q.natDegree := by
      rw [hdeg_phi.1.natDegree_mul' hqne, hdeg_phi.2]
    have hdeg_ge : 10 ≤ (a.toPoly - b.toPoly).natDegree := by
      rw [hq, hdeg_mul]; omega
    have hdeg_lt : (a.toPoly - b.toPoly).natDegree < 10 := by
      apply (Polynomial.natDegree_lt_iff_degree_lt hne).mpr
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.coeff_sub, toPoly_coeff, toPoly_coeff]
      match m, hm with
      | n + 10, _ => simp
    omega
  have heq : a.toPoly = b.toPoly := sub_eq_zero.mp hzero
  have hcoeff : ∀ k : ℕ, a.toPoly.coeff k = b.toPoly.coeff k := fun k => congrArg (·.coeff k) heq
  rcases ha with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  ext
  · exact zmod4_val_eq_of_lt a0 b0 (by simpa [toPoly_coeff] using hcoeff 0)
  · exact zmod4_val_eq_of_lt a1 b1 (by simpa [toPoly_coeff] using hcoeff 1)
  · exact zmod4_val_eq_of_lt a2 b2 (by simpa [toPoly_coeff] using hcoeff 2)
  · exact zmod4_val_eq_of_lt a3 b3 (by simpa [toPoly_coeff] using hcoeff 3)
  · exact zmod4_val_eq_of_lt a4 b4 (by simpa [toPoly_coeff] using hcoeff 4)
  · exact zmod4_val_eq_of_lt a5 b5 (by simpa [toPoly_coeff] using hcoeff 5)
  · exact zmod4_val_eq_of_lt a6 b6 (by simpa [toPoly_coeff] using hcoeff 6)
  · exact zmod4_val_eq_of_lt a7 b7 (by simpa [toPoly_coeff] using hcoeff 7)
  · exact zmod4_val_eq_of_lt a8 b8 (by simpa [toPoly_coeff] using hcoeff 8)
  · exact zmod4_val_eq_of_lt a9 b9 (by simpa [toPoly_coeff] using hcoeff 9)

/-! ### Exact `T(2, 11)` Gluing Units `u, v, w` in `GlueRing` -/

/-- Exact representative of `u = R(1 - t - t⁸)` in `Raw4`. -/
def uRaw : Raw4 := ⟨1, 1, 2, 3, 3, 1, 2, 2, 0, 3⟩

/-- Exact representative of `v = t⁻² R(2 - t)` in `Raw4`. -/
def vRaw : Raw4 := ⟨3, 0, 2, 2, 2, 2, 2, 2, 2, 2⟩

/-- Exact representative of `w = t⁻² R(-2 - t) u⁻¹` in `Raw4`. -/
def wRaw : Raw4 := ⟨2, 1, 0, 3, 1, 1, 0, 2, 2, 3⟩

/-- Denominator `f_u(t⁻¹) = 1 - t⁻¹ - t⁻⁸` modulo `(4, Φ₂₂)`. -/
def fuInvDenomRaw : Raw4 := ⟨0, 1, 3, 2, 3, 1, 3, 1, 3, 1⟩

/-- Explicit inverse of `f_u(t⁻¹)` in `Raw4`. -/
def fuDenomInvRaw : Raw4 := ⟨1, 3, 1, 1, 2, 1, 2, 3, 1, 2⟩

/-- Explicit inverse of `f_v(t⁻¹) = 2 - t⁻¹` (and `f_w(t⁻¹) = -2 - t⁻¹`) in `Raw4`: `3t + 2t²`. -/
def fvDenomInvRaw : Raw4 := ⟨0, 3, 2, 0, 0, 0, 0, 0, 0, 0⟩

/-- Precomputed exact powers `u^j` for `j = 0..5` in `Raw4`. -/
def u2Raw : Raw4 := ⟨2, 3, 0, 3, 1, 3, 0, 0, 0, 3⟩
def u3Raw : Raw4 := ⟨1, 0, 0, 2, 2, 2, 2, 2, 2, 0⟩
def u4Raw : Raw4 := ⟨1, 1, 0, 1, 3, 1, 0, 0, 0, 1⟩
def u5Raw : Raw4 := ⟨2, 3, 2, 3, 3, 1, 0, 0, 2, 1⟩

/-- Gluing unit `u = R(1 - t - t⁸)` in `GlueRing`. -/
noncomputable def uR4 : GlueRing := uRaw.toR4

/-- Gluing unit `v = t⁻² R(2 - t)` in `GlueRing`. -/
noncomputable def vR4 : GlueRing := vRaw.toR4

/-- Gluing unit `w = t⁻² R(-2 - t) u⁻¹` in `GlueRing`. -/
noncomputable def wR4 : GlueRing := wRaw.toR4

/-- **Proved:** `tR4 ^ 11 = -1`, `tR4 ^ 22 = 1`, and `tR4 * tR4Inv = 1` in `GlueRing`.
**Intuition:** Preserves the exact order-22 monodromy phase orbit modulo `4`. -/
@[unconditional]
theorem tR4_order_22 :
    tR4 ^ 11 = -1 ∧ tR4 ^ 22 = 1 ∧ tR4 * tR4Inv = 1 := by
  have h11 : tR4 ^ 11 = -1 := tR4_pow_eleven
  have h22 : tR4 ^ 22 = 1 := by
    calc tR4 ^ 22 = (tR4 ^ 11) ^ 2 := by rw [← pow_mul]
      _ = (-1) ^ 2 := by rw [h11]
      _ = 1 := by ring
  have hinv : tR4 * tR4Inv = 1 := by
    unfold tR4Inv; rw [← pow_succ', h22]
  exact ⟨h11, h22, hinv⟩

/-- **Proved:** Direct ratio certification of `u, v, w` against their defining Laurent ratios
`R(f) = f(t) / f(t⁻¹)` in `GlueRing` (with explicit unit witnesses for all three denominators),
together with `u⁶ = 1`, `v² = 1`, `u * v * w = 1`, and `u * v = v * u`.
**Intuition:** Certifies directly in `(ZMod 4)[t]/(Φ₂₂(t))` that `u, v, w` are the exact prime
gluing units at `(23, 683, 89)` and generate the abelian quotient of order at most `12`. -/
@[unconditional]
theorem gluing_units_certified_and_relations :
    (fuDenomInvRaw.toR4 * (1 - tR4Inv - tR4Inv ^ 8) = 1 ∧
      (1 - tR4Inv - tR4Inv ^ 8) * uR4 = 1 - tR4 - tR4 ^ 8) ∧
    (fvDenomInvRaw.toR4 * (2 - tR4Inv) = 1 ∧
      (2 - tR4Inv) * vR4 = tR4Inv ^ 2 * (2 - tR4)) ∧
    (fvDenomInvRaw.toR4 * (-2 - tR4Inv) = 1 ∧
      (-2 - tR4Inv) * (uR4 * wR4) = tR4Inv ^ 2 * (-2 - tR4)) ∧
    uR4 ^ 6 = 1 ∧ vR4 ^ 2 = 1 ∧ uR4 * vR4 * wR4 = 1 ∧ uR4 * vR4 = vR4 * uR4 := by
  have ht22 : tR4 ^ 22 = 1 := tR4_order_22.2.1
  have h11 : tR4 ^ 11 = -1 := tR4_order_22.1
  have htinv1 : tR4Inv = 1 - tR4 + tR4 ^ 2 - tR4 ^ 3 + tR4 ^ 4 -
      tR4 ^ 5 + tR4 ^ 6 - tR4 ^ 7 + tR4 ^ 8 - tR4 ^ 9 := by
    have hmul : tR4 * (1 - tR4 + tR4 ^ 2 - tR4 ^ 3 + tR4 ^ 4 -
        tR4 ^ 5 + tR4 ^ 6 - tR4 ^ 7 + tR4 ^ 8 - tR4 ^ 9) = 1 := by
      linear_combination -tR4_pow_ten
    calc tR4Inv = tR4Inv * (tR4 * (1 - tR4 + tR4 ^ 2 - tR4 ^ 3 + tR4 ^ 4 -
          tR4 ^ 5 + tR4 ^ 6 - tR4 ^ 7 + tR4 ^ 8 - tR4 ^ 9)) := by rw [hmul, mul_one]
      _ = (tR4 * tR4Inv) * (1 - tR4 + tR4 ^ 2 - tR4 ^ 3 + tR4 ^ 4 -
          tR4 ^ 5 + tR4 ^ 6 - tR4 ^ 7 + tR4 ^ 8 - tR4 ^ 9) := by ring
      _ = 1 - tR4 + tR4 ^ 2 - tR4 ^ 3 + tR4 ^ 4 -
          tR4 ^ 5 + tR4 ^ 6 - tR4 ^ 7 + tR4 ^ 8 - tR4 ^ 9 := by rw [tR4_order_22.2.2, one_mul]
  have hfu_eq : (1 - tR4Inv - tR4Inv ^ 8) = fuInvDenomRaw.toR4 := by
    have ht13 : tR4Inv ^ 8 = -(tR4 ^ 3) := by
      unfold tR4Inv
      rw [← pow_mul]
      have : 21 * 8 = 22 * 7 + 14 := by omega
      rw [this, pow_add, pow_mul, ht22, one_pow, one_mul]
      have : (14 : ℕ) = 11 + 3 := by omega
      rw [this, pow_add, h11]; ring
    have h3 : (3 : GlueRing) = -1 := by simpa using three_eq_neg_one_glue
    rw [ht13, htinv1, toR4_eq_sum fuInvDenomRaw]
    unfold fuInvDenomRaw
    dsimp only
    simp only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, h3]
    ring
  have hfu_inv : fuDenomInvRaw.toR4 * (1 - tR4Inv - tR4Inv ^ 8) = 1 := by
    rw [hfu_eq, ← toR4_mul]
    have h : fuDenomInvRaw.mul fuInvDenomRaw = Raw4.one := by rfl
    rw [h, toR4_one]
  have hfu_rat : (1 - tR4Inv - tR4Inv ^ 8) * uR4 = 1 - tR4 - tR4 ^ 8 := by
    rw [hfu_eq, uR4, ← toR4_mul]
    have h : fuInvDenomRaw.mul uRaw = ⟨1, 3, 0, 0, 0, 0, 0, 0, 3, 0⟩ := by rfl
    rw [h, toR4_eq_sum]
    dsimp only
    simp only [three_eq_neg_one_glue, Nat.cast_one, Nat.cast_zero]
    ring
  have hfv_raw : (2 - tR4Inv) = (⟨1, 1, 3, 1, 3, 1, 3, 1, 3, 1⟩ : Raw4).toR4 := by
    rw [htinv1, toR4_eq_sum]
    dsimp only
    simp only [three_eq_neg_one_glue, Nat.cast_one]
    ring
  have hfv_inv : fvDenomInvRaw.toR4 * (2 - tR4Inv) = 1 := by
    rw [hfv_raw, ← toR4_mul]
    have h : fvDenomInvRaw.mul ⟨1, 1, 3, 1, 3, 1, 3, 1, 3, 1⟩ = Raw4.one := by rfl
    rw [h, toR4_one]
  have h2eq : (-2 : GlueRing) = 2 := by
    have h4 := four_eq_zero_glue
    push_cast at h4
    linear_combination -h4
  have hfw_inv : fvDenomInvRaw.toR4 * (-2 - tR4Inv) = 1 := by
    rw [h2eq]; exact hfv_inv
  have htinv2_raw : tR4Inv ^ 2 = (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 3⟩ : Raw4).toR4 := by
    have ht20 : tR4Inv ^ 2 = -(tR4 ^ 9) := by
      unfold tR4Inv
      rw [← pow_mul]
      have : 21 * 2 = 22 + 20 := by omega
      rw [this, pow_add, ht22, one_mul]
      have : (20 : ℕ) = 11 + 9 := by omega
      rw [this, pow_add, h11]; ring
    rw [ht20, toR4_eq_sum]
    dsimp only
    simp only [three_eq_neg_one_glue, Nat.cast_zero]
    ring
  have hfv_rat : (2 - tR4Inv) * vR4 = tR4Inv ^ 2 * (2 - tR4) := by
    rw [hfv_raw, vR4, ← toR4_mul, htinv2_raw]
    have hL : (⟨1, 1, 3, 1, 3, 1, 3, 1, 3, 1⟩ : Raw4).mul vRaw =
        ⟨3, 1, 3, 1, 3, 1, 3, 1, 3, 3⟩ := by rfl
    have hR : (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 3⟩ : Raw4).mul ⟨2, 3, 0, 0, 0, 0, 0, 0, 0, 0⟩ =
        ⟨3, 1, 3, 1, 3, 1, 3, 1, 3, 3⟩ := by rfl
    have h2m : (2 - tR4) = (⟨2, 3, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Raw4).toR4 := by
      have h3 : (3 : GlueRing) = -1 := by simpa using three_eq_neg_one_glue
      rw [toR4_eq_sum]; dsimp only
      simp only [Nat.cast_zero, Nat.cast_ofNat, h3]; ring
    rw [h2m, ← toR4_mul, hL, hR]
  have huw_eq_v : uR4 * wR4 = vR4 := by
    unfold uR4 wR4 vR4
    rw [← toR4_mul]
    have h : uRaw.mul wRaw = vRaw := by rfl
    rw [h]
  have hfw_rat : (-2 - tR4Inv) * (uR4 * wR4) = tR4Inv ^ 2 * (-2 - tR4) := by
    rw [h2eq, huw_eq_v]; exact hfv_rat
  have hu6 : uR4 ^ 6 = 1 := by
    have h2 : uRaw.mul uRaw = u2Raw := by rfl
    have h3 : uRaw.mul u2Raw = u3Raw := by rfl
    have h6 : u3Raw.mul u3Raw = Raw4.one := by rfl
    have hr2 : uR4 ^ 2 = u2Raw.toR4 := by rw [sq, uR4, ← toR4_mul, h2]
    have hr3 : uR4 ^ 3 = u3Raw.toR4 := by
      calc uR4 ^ 3 = uR4 * uR4 ^ 2 := by ring
        _ = uRaw.toR4 * u2Raw.toR4 := by rw [hr2, uR4]
        _ = (uRaw.mul u2Raw).toR4 := (toR4_mul _ _).symm
        _ = u3Raw.toR4 := by rw [h3]
    calc uR4 ^ 6 = (uR4 ^ 3) * (uR4 ^ 3) := by ring
      _ = u3Raw.toR4 * u3Raw.toR4 := by rw [hr3]
      _ = (u3Raw.mul u3Raw).toR4 := (toR4_mul _ _).symm
      _ = 1 := by rw [h6, toR4_one]
  have hv2 : vR4 ^ 2 = 1 := by
    rw [sq, vR4, ← toR4_mul]
    have h : vRaw.mul vRaw = Raw4.one := by rfl
    rw [h, toR4_one]
  have huvw : uR4 * vR4 * wR4 = 1 := by
    calc uR4 * vR4 * wR4 = (uR4 * wR4) * vR4 := by ring
      _ = vR4 * vR4 := by rw [huw_eq_v]
      _ = vR4 ^ 2 := by ring
      _ = 1 := hv2
  have huv : uR4 * vR4 = vR4 * uR4 := mul_comm uR4 vR4
  exact ⟨⟨hfu_inv, hfu_rat⟩, ⟨hfv_inv, hfv_rat⟩, ⟨hfw_inv, hfw_rat⟩, hu6, hv2, huvw, huv⟩

/-! ### Fast Kernel Certificate: All `264 = 22 × 6 × 2` Marked Orbit Elements Are Distinct -/

/-- Exact recursive `t^i` table in `Raw4` (`0 ≤ i < 22`), using `mulT` directly. -/
def tPow4 : ℕ → Raw4
  | 0 => Raw4.one
  | n + 1 => (tPow4 n).mulT

/-- Precomputed `u^j` table in `Raw4` (`0 ≤ j < 6`). -/
def uPow4 : ℕ → Raw4
  | 0 => Raw4.one
  | 1 => uRaw
  | 2 => u2Raw
  | 3 => u3Raw
  | 4 => u4Raw
  | _ => u5Raw

/-- Exact `v^k` table in `Raw4` (`0 ≤ k < 2`). -/
def vPow4 : ℕ → Raw4
  | 0 => Raw4.one
  | _ => vRaw

/-- Raw state vector `t^i * u^j * v^k` indexed by `idx = i * 12 + j * 2 + k ∈ [0, 264)`. -/
def stateRaw (idx : ℕ) : Raw4 :=
  (tPow4 (idx / 12)).mul ((uPow4 ((idx % 12) / 2)).mul (vPow4 (idx % 2)))

/-- Packed `20`-bit natural key of the `idx`-th orbit vector. -/
def stateKey (idx : ℕ) : ℕ := (stateRaw idx).pack

private theorem toR4_tPow4 : ∀ i : ℕ, (tPow4 i).toR4 = tR4 ^ i
  | 0 => by simp [tPow4, toR4_one]
  | i + 1 => by rw [tPow4, toR4_mulT, toR4_tPow4 i, pow_succ']

private theorem toR4_uPow4 (j : Fin 6) : (uPow4 j.val).toR4 = uR4 ^ j.val := by
  have h2 : uRaw.mul uRaw = u2Raw := by rfl
  have h3 : uRaw.mul u2Raw = u3Raw := by rfl
  have h4 : uRaw.mul u3Raw = u4Raw := by rfl
  have h5 : uRaw.mul u4Raw = u5Raw := by rfl
  have hr2 : u2Raw.toR4 = uR4 ^ 2 := by rw [← h2, toR4_mul, sq, uR4]
  have hr3 : u3Raw.toR4 = uR4 ^ 3 := by rw [← h3, toR4_mul, hr2, uR4]; ring
  have hr4 : u4Raw.toR4 = uR4 ^ 4 := by rw [← h4, toR4_mul, hr3, uR4]; ring
  have hr5 : u5Raw.toR4 = uR4 ^ 5 := by rw [← h5, toR4_mul, hr4, uR4]; ring
  rcases j with ⟨jv, hjv⟩
  match jv, hjv with
  | 0, _ => simp [uPow4, toR4_one]
  | 1, _ => simp [uPow4, uR4]
  | 2, _ => exact hr2
  | 3, _ => exact hr3
  | 4, _ => exact hr4
  | 5, _ => exact hr5

private theorem stateRaw_isNorm (idx : ℕ) : (stateRaw idx).isNorm :=
  raw4_isNorm_mul _ _

private theorem stateRaw_toR4 (i : Fin 22) (j : Fin 6) (k : Fin 2) :
    (stateRaw (i.val * 12 + j.val * 2 + k.val)).toR4 =
      tR4 ^ i.val * uR4 ^ j.val * vR4 ^ k.val := by
  have hi : (i.val * 12 + j.val * 2 + k.val) / 12 = i.val := by omega
  have hj : ((i.val * 12 + j.val * 2 + k.val) % 12) / 2 = j.val := by omega
  have hk : (i.val * 12 + j.val * 2 + k.val) % 2 = k.val := by omega
  unfold stateRaw
  rw [hi, hj, hk, toR4_mul, toR4_mul, toR4_tPow4, toR4_uPow4 j]
  have hv : (vPow4 k.val).toR4 = vR4 ^ k.val := by
    rcases k with ⟨kv, hkv⟩
    match kv, hkv with
    | 0, _ => simp [vPow4, toR4_one]
    | 1, _ => simp [vPow4, vR4]
  rw [hv]
  ring

/-- Boolean check that a list of natural keys is strictly increasing. -/
def isStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlySorted (b :: rest)

private theorem pairwise_lt_of_isStrictlySorted :
    ∀ l : List ℕ, isStrictlySorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail := pairwise_lt_of_isStrictlySorted (b :: rest) h.2
    refine List.Pairwise.cons ?_ htail
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons htail hrest)

private theorem pairwise_lt_append {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hlast : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → a < b) :
    (l₁ ++ l₂).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨h₁, h₂, fun x hx y hy => ?_⟩
  cases hL : l₁.getLast? with
  | none =>
    have := List.getLast?_eq_none_iff.mp hL
    subst this; simp at hx
  | some a =>
    cases hH : l₂.head? with
    | none =>
      have := List.head?_eq_none_iff.mp hH
      subst this; simp at hy
    | some b =>
      have hxb : x ≤ a := by
        have hmem : a ∈ l₁ := List.mem_of_getLast? hL
        have hsplit := List.dropLast_append_getLast (List.ne_nil_of_mem hmem)
        have heq : l₁.getLast (List.ne_nil_of_mem hmem) = a := by
          rw [List.getLast?_eq_some_getLast (List.ne_nil_of_mem hmem)] at hL
          exact Option.some.inj hL
        have hpa : (l₁.dropLast ++ [a]).Pairwise (· < ·) := by
          rw [← heq, hsplit]; exact h₁
        rw [List.pairwise_append] at hpa
        by_cases hxa : x = a
        · exact le_of_eq hxa
        · have hxd : x ∈ l₁.dropLast := by
            have hx'' : x ∈ l₁.dropLast ++ [a] := by
              rw [← heq, hsplit]; exact hx
            rcases List.mem_append.mp hx'' with h' | h'
            · exact h'
            · simp at h'; exact absurd h' hxa
          exact le_of_lt (hpa.2.2 x hxd a (by simp))
      have hby : b ≤ y := by
        have hne : l₂ ≠ [] := by intro he; simp [he] at hH
        have hhb : l₂.head hne = b := by
          rw [List.head?_eq_some_head hne] at hH; exact Option.some.inj hH
        have hcons : b :: l₂.tail = l₂ := by rw [← hhb, List.cons_head_tail]
        rw [← hcons] at hy h₂
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · exact le_of_lt (List.rel_of_pairwise_cons h₂ hy')
      exact lt_of_le_of_lt hxb (lt_of_lt_of_le (hlast a b hL hH) hby)

/-- Eleven `24`-element chunks partitioning `0..263` in strictly increasing `stateKey` order.
Splitting keeps kernel recursion depth `< 50` (far below the default limit). -/
def idxChunk0 : List ℕ := [0, 132, 12, 144, 24, 13, 145, 156, 36, 25, 157, 168, 48, 163, 31, 37, 162, 30, 169, 180, 60, 175, 43, 49]
def idxChunk1 : List ℕ := [174, 42, 181, 192, 72, 187, 55, 61, 186, 54, 193, 204, 84, 68, 196, 32, 160, 199, 67, 73, 198, 66, 205, 216]
def idxChunk2 : List ℕ := [64, 200, 28, 164, 96, 102, 80, 208, 207, 215, 44, 172, 170, 46, 211, 79, 194, 27, 167, 85, 202, 210, 6, 138]
def idxChunk3 : List ℕ := [78, 62, 217, 70, 159, 35, 228, 234, 76, 212, 38, 178, 40, 176, 75, 83, 108, 8, 136, 114, 94, 122, 247, 5]
def idxChunk4 : List ℕ := [106, 241, 134, 92, 233, 225, 220, 261, 245, 237, 112, 104, 17, 153, 57, 185, 259, 230, 99, 251, 118, 154, 59, 253]
def idxChunk5 : List ℕ := [183, 146, 10, 86, 107, 219, 9, 232, 89, 128, 135, 143, 255, 227, 20, 148, 56, 184, 120, 182, 15, 126, 23, 58]
def idxChunk6 : List ℕ := [139, 7, 223, 201, 33, 161, 65, 91, 69, 197, 29, 165, 263, 209, 248, 206, 130, 111, 177, 41, 39, 179, 97, 103]
def idxChunk7 : List ℕ := [125, 81, 214, 242, 256, 117, 63, 71, 222, 166, 26, 18, 150, 19, 151, 133, 1, 203, 195, 34, 158, 90, 131, 243]
def idxChunk8 : List ℕ := [262, 74, 116, 77, 229, 213, 257, 235, 249, 124, 82, 110, 171, 47, 173, 45, 240, 4, 140, 246, 88, 129, 115, 137]
def idxChunk9 : List ℕ := [224, 101, 93, 2, 109, 238, 254, 226, 147, 50, 155, 190, 258, 16, 152, 52, 188, 252, 142, 100, 141, 218, 87, 239]
def idxChunk10 : List ℕ := [95, 123, 11, 3, 260, 221, 236, 244, 105, 113, 22, 191, 14, 51, 121, 231, 250, 119, 98, 127, 149, 21, 53, 189]

/-- Permutation witness ordering all `264` state indices `0..263` by strictly increasing
`20`-bit packed key. -/
def sortedStateIdxs : List ℕ :=
  idxChunk0 ++ idxChunk1 ++ idxChunk2 ++ idxChunk3 ++ idxChunk4 ++
  idxChunk5 ++ idxChunk6 ++ idxChunk7 ++ idxChunk8 ++ idxChunk9 ++ idxChunk10

private theorem sortedStateKeys_pairwise :
    (sortedStateIdxs.map stateKey).Pairwise (· < ·) := by
  have hc0 : (idxChunk0.map stateKey).Pairwise (· < ·) :=
    pairwise_lt_of_isStrictlySorted _ (by rfl)
  have hc1 : (idxChunk1.map stateKey).Pairwise (· < ·) :=
    pairwise_lt_of_isStrictlySorted _ (by rfl)
  have hc2 : (idxChunk2.map stateKey).Pairwise (· < ·) :=
    pairwise_lt_of_isStrictlySorted _ (by rfl)
  have hc3 : (idxChunk3.map stateKey).Pairwise (· < ·) :=
    pairwise_lt_of_isStrictlySorted _ (by rfl)
  have hc4 : (idxChunk4.map stateKey).Pairwise (· < ·) :=
    pairwise_lt_of_isStrictlySorted _ (by rfl)
  have hc5 : (idxChunk5.map stateKey).Pairwise (· < ·) :=
    pairwise_lt_of_isStrictlySorted _ (by rfl)
  have hc6 : (idxChunk6.map stateKey).Pairwise (· < ·) :=
    pairwise_lt_of_isStrictlySorted _ (by rfl)
  have hc7 : (idxChunk7.map stateKey).Pairwise (· < ·) :=
    pairwise_lt_of_isStrictlySorted _ (by rfl)
  have hc8 : (idxChunk8.map stateKey).Pairwise (· < ·) :=
    pairwise_lt_of_isStrictlySorted _ (by rfl)
  have hc9 : (idxChunk9.map stateKey).Pairwise (· < ·) :=
    pairwise_lt_of_isStrictlySorted _ (by rfl)
  have hc10 : (idxChunk10.map stateKey).Pairwise (· < ·) :=
    pairwise_lt_of_isStrictlySorted _ (by rfl)
  have hb01 : stateKey 49 < stateKey 174 := by decide
  have hb12 : stateKey 216 < stateKey 64 := by decide
  have hb23 : stateKey 138 < stateKey 78 := by decide
  have hb34 : stateKey 5 < stateKey 106 := by decide
  have hb45 : stateKey 253 < stateKey 183 := by decide
  have hb56 : stateKey 58 < stateKey 139 := by decide
  have hb67 : stateKey 103 < stateKey 125 := by decide
  have hb78 : stateKey 243 < stateKey 262 := by decide
  have hb89 : stateKey 137 < stateKey 224 := by decide
  have hb910 : stateKey 239 < stateKey 95 := by decide
  have hjoin : ∀ (l₁ l₂ : List ℕ) (a b : ℕ),
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      l₁.getLast? = some a → l₂.head? = some b → a < b →
      (l₁ ++ l₂).Pairwise (· < ·) := fun _ _ _ _ h1 h2 hl hh hlt =>
    pairwise_lt_append h1 h2 (fun x y hx hy => by
      rw [hl] at hx; rw [hh] at hy
      cases hx; cases hy; exact hlt)
  unfold sortedStateIdxs
  simp only [List.map_append]
  have p01 := hjoin _ _ _ _ hc0 hc1 rfl rfl hb01
  have p02 := hjoin _ _ _ _ p01 hc2 rfl rfl hb12
  have p03 := hjoin _ _ _ _ p02 hc3 rfl rfl hb23
  have p04 := hjoin _ _ _ _ p03 hc4 rfl rfl hb34
  have p05 := hjoin _ _ _ _ p04 hc5 rfl rfl hb45
  have p06 := hjoin _ _ _ _ p05 hc6 rfl rfl hb56
  have p07 := hjoin _ _ _ _ p06 hc7 rfl rfl hb67
  have p08 := hjoin _ _ _ _ p07 hc8 rfl rfl hb78
  have p09 := hjoin _ _ _ _ p08 hc9 rfl rfl hb89
  exact hjoin _ _ _ _ p09 hc10 rfl rfl hb910

private theorem sortedStateIdxs_len : sortedStateIdxs.length = 264 := by
  unfold sortedStateIdxs
  simp only [List.length_append]
  have : idxChunk0.length = 24 := rfl
  have : idxChunk1.length = 24 := rfl
  have : idxChunk2.length = 24 := rfl
  have : idxChunk3.length = 24 := rfl
  have : idxChunk4.length = 24 := rfl
  have : idxChunk5.length = 24 := rfl
  have : idxChunk6.length = 24 := rfl
  have : idxChunk7.length = 24 := rfl
  have : idxChunk8.length = 24 := rfl
  have : idxChunk9.length = 24 := rfl
  have : idxChunk10.length = 24 := rfl
  omega

private theorem sortedStateIdxs_lt : sortedStateIdxs.all (fun n => decide (n < 264)) = true := by
  unfold sortedStateIdxs
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by rfl, by rfl⟩, by rfl⟩, by rfl⟩, by rfl⟩, by rfl⟩, by rfl⟩, by rfl⟩,
    by rfl⟩, by rfl⟩, by rfl⟩

private theorem eq_of_map_pairwise_lt {α : Type*} {f : α → ℕ} :
    ∀ {l : List α}, (l.map f).Pairwise (· < ·) →
      ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, hp, a, b, ha, hb, hfab => by
    simp only [List.map_cons, List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | hax
    · rcases List.mem_cons.mp hb with rfl | hbx
      · rfl
      · have hlt : f a < f b := hp.1 (f b) (List.mem_map_of_mem hbx)
        omega
    · rcases List.mem_cons.mp hb with rfl | hbx
      · have hlt : f b < f a := hp.1 (f a) (List.mem_map_of_mem hax)
        omega
      · exact eq_of_map_pairwise_lt hp.2 hax hbx hfab

private theorem stateKey_injective {n₁ n₂ : ℕ} (h₁ : n₁ < 264) (h₂ : n₂ < 264)
    (heq : stateKey n₁ = stateKey n₂) : n₁ = n₂ := by
  have hp : (sortedStateIdxs.map stateKey).Pairwise (· < ·) := sortedStateKeys_pairwise
  have hnodup_map : (sortedStateIdxs.map stateKey).Nodup :=
    hp.imp ne_of_lt
  have hnodup : sortedStateIdxs.Nodup := List.Nodup.of_map stateKey hnodup_map
  have hsub : sortedStateIdxs.toFinset ⊆ Finset.range 264 := by
    intro x hx
    have hxmem : x ∈ sortedStateIdxs := List.mem_toFinset.mp hx
    have hall := List.all_eq_true.mp sortedStateIdxs_lt x hxmem
    exact Finset.mem_range.mpr (decide_eq_true_eq.mp hall)
  have hcard : sortedStateIdxs.toFinset.card = (Finset.range 264).card := by
    rw [List.toFinset_card_of_nodup hnodup, sortedStateIdxs_len, Finset.card_range]
  have hfinset : sortedStateIdxs.toFinset = Finset.range 264 :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hm1 : n₁ ∈ sortedStateIdxs :=
    List.mem_toFinset.mp (hfinset.symm ▸ Finset.mem_range.mpr h₁)
  have hm2 : n₂ ∈ sortedStateIdxs :=
    List.mem_toFinset.mp (hfinset.symm ▸ Finset.mem_range.mpr h₂)
  exact eq_of_map_pairwise_lt hp hm1 hm2 heq

/-- **Proved:** All `264 = 22 × 6 × 2` products `t^i u^j v^k` (`i : Fin 22`, `j : Fin 6`,
`k : Fin 2`) are pairwise distinct in `GlueRing = (ZMod 4)[X] / (Φ₂₂(X))`.
**Intuition:** Verified directly via a strictly increasing `20`-bit packed key witness with zero
root census and zero unverified computation. -/
@[unconditional]
theorem gluing_states_264_distinct
    (i₁ i₂ : Fin 22) (j₁ j₂ : Fin 6) (k₁ k₂ : Fin 2)
    (h : tR4 ^ i₁.val * uR4 ^ j₁.val * vR4 ^ k₁.val =
      tR4 ^ i₂.val * uR4 ^ j₂.val * vR4 ^ k₂.val) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  set n₁ := i₁.val * 12 + j₁.val * 2 + k₁.val
  set n₂ := i₂.val * 12 + j₂.val * 2 + k₂.val
  have hn₁ : n₁ < 264 := by omega
  have hn₂ : n₂ < 264 := by omega
  have hR : (stateRaw n₁).toR4 = (stateRaw n₂).toR4 := by
    rw [stateRaw_toR4 i₁ j₁ k₁, stateRaw_toR4 i₂ j₂ k₂]
    exact h
  have hraw : stateRaw n₁ = stateRaw n₂ :=
    toR4_injective_of_isNorm (stateRaw_isNorm n₁) (stateRaw_isNorm n₂) hR
  have hkey : stateKey n₁ = stateKey n₂ := by
    unfold stateKey; rw [hraw]
  have hn : n₁ = n₂ := stateKey_injective hn₁ hn₂ hkey
  refine ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

/-- **Proved:** All `12` marked gluing states `(j, k) : Fin 6 × Fin 2` remain pairwise
inequivalent in `M/4M` even modulo the full `22`-element phase orbit `{t^i | i : Fin 22}`.
**Intuition:** The relative gluing action of `(23, 89, 683)` separates all twelve states without
relying on any ambient root census. -/
@[unconditional]
theorem twelve_gluings_distinct_mod_phase_orbit
    (j₁ j₂ : Fin 6) (k₁ k₂ : Fin 2)
    (h : ∃ i₁ i₂ : Fin 22,
      tR4 ^ i₁.val * uR4 ^ j₁.val * vR4 ^ k₁.val =
      tR4 ^ i₂.val * uR4 ^ j₂.val * vR4 ^ k₂.val) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  rcases h with ⟨i₁, i₂, heq⟩
  exact (gluing_states_264_distinct i₁ i₂ j₁ j₂ k₁ k₂ heq).2

/-! ## Section 5: Master Headline Theorem -/

/-- **Proved:** Unconditional (`𝒱 = ∅`) synthesis theorem bundling:
1. the odd torus-knot Alexander identity `(X + 1) * alexPoly m = X^(2m+1) + 1` and explicit
   `T(2, 3)`, `T(2, 5)`, `T(2, 11)` polynomials;
2. the `4₁`, `9₄₆`, and `6₁` Seifert/Alexander polynomials (proving `9₄₆` and `6₁` share
   `2X² - 5X + 2` from distinct Seifert matrices) and the `B₃` reduced Burau braid relation and
   central full twist;
3. the exact `T(2, 11)` integral Seifert relations (`V + Vᵀ = A₁₀`, `V T = Vᵀ`, `det(V - Vᵀ) = 1`,
   `T¹¹ = -1`, `Φ₂₂(T) = 0`), the 11-crossing linear Alexander quandle identity, and the quandle
   primes `(11, 23, 89, 683)`; and
4. direct certification of the `M/4M` gluing units `(u, v, w)` (`u⁶ = v² = uvw = 1`) and pairwise
   distinctness of all `264 = 22 × 6 × 2` phase-orbit vectors `t^i u^j v^k`, separating all `12`
   marked states modulo `{t^i}` without any root census.
**Intuition:** Establishes the complete algebraic bridge from the native return knots through the
`T(2, 11)` Seifert module to the twelve distinguishable marked gluings in `M/4M`. -/
@[unconditional]
theorem native_return_knots_and_glue_headline :
    (∀ m : ℕ, (Polynomial.X + 1) * alexPoly m = Polynomial.X ^ (2 * m + 1) + 1) ∧
    (alexFromSeifert seifert41 = alex41 ∧
      alexFromSeifert seifert946 = alexFromSeifert seifert61 ∧
      seifert946 ≠ seifert61) ∧
    (∀ (R : Type*) [CommRing R] (t : R),
      burauSigma1 t * burauSigma2 t * burauSigma1 t =
        burauSigma2 t * burauSigma1 t * burauSigma2 t ∧
      (burauSigma1 t * burauSigma2 t) ^ 3 = t ^ 3 • (1 : Matrix (Fin 2) (Fin 2) R)) ∧
    (seifertV211 + seifertV211ᵀ = cartanA10 ∧
      seifertV211 * companionT211 = seifertV211ᵀ ∧
      (seifertV211 - seifertV211ᵀ).det = 1 ∧
      companionT211 ^ 11 = -1 ∧
      phi22.eval (-1) = 11 ∧ phi22.eval (-2) = 23 * 89 ∧ phi22.eval 2 = 683 ∧
      Nat.Prime 11 ∧ Nat.Prime 23 ∧ Nat.Prime 89 ∧ Nat.Prime 683) ∧
    (uR4 ^ 6 = 1 ∧ vR4 ^ 2 = 1 ∧ uR4 * vR4 * wR4 = 1 ∧
      ∀ (i₁ i₂ : Fin 22) (j₁ j₂ : Fin 6) (k₁ k₂ : Fin 2),
        tR4 ^ i₁.val * uR4 ^ j₁.val * vR4 ^ k₁.val =
          tR4 ^ i₂.val * uR4 ^ j₂.val * vR4 ^ k₂.val →
        i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂) := by
  have hS := torus211_seifert_and_alexander_module
  have hC := companionT211_order_22_and_phi22
  have hQ := torus211_quandle_evaluations_and_primes
  have hG := gluing_units_certified_and_relations
  refine ⟨alexPoly_mul_X_add_one,
    ⟨figure_eight_alexander_and_seifert.1,
      knots_946_and_61_share_alexander_poly.2.2.1,
      knots_946_and_61_share_alexander_poly.2.2.2.1⟩,
    fun _ _ t => burau_b3_braid_and_full_twist t,
    ⟨hS.1, hS.2.1, hS.2.2.2.2.1, hC.1,
      hQ.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.2.2.2.1, hQ.2.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2⟩,
    ⟨hG.2.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2.1, gluing_states_264_distinct⟩⟩

end UniversalRelativityCert.Knots.NativeReturnKnotsAndGlue
