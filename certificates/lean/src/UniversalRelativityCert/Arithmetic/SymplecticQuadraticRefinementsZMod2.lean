import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

set_option autoImplicit false

/-!
# Symplectic Quadratic Refinements on `ZMod 2 × ZMod 2`

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the complete classification
of integer-valued quadratic refinements of the standard symplectic pairing
`ω((r₁, s₁), (r₂, s₂)) = r₁ * s₂ + s₁ * r₂` on `ZMod 2 × ZMod 2`. Proves that `ω` is
alternating, symmetric, `ZMod 2`-bilinear, and nondegenerate; that every map
`q : ZMod 2 × ZMod 2 → ℤ` satisfying `q (0, 0) = 1` and
`q (a + b) = q a * q b * sgn2 (ω a b)` equals exactly one of four pairwise distinct
refinements: three even (`∑ q = 2`, `Arf = 0`), namely `qEvenRS (r, s) = (-1)^{r s}`,
`qEvenS (r, s) = (-1)^{s + r s}`, and `qWrapR (r, s) = (-1)^{r + r s}`, and one unique
odd (`∑ q = -2`, `Arf = 1`), namely `qOdd (r, s) = (-1)^{r + s + r s}`. Evaluates the
wrap-sign contrast between `qOdd` (which equals `-1` on `(1, 0)`, `(1, 1)`, and `(0, 1)`,
cancelling `-1` on `(1, 0)` and `(1, 1)`) and `qWrapR` (which equals `-1` on `(1, 0)` and
`(3, 0)` and `+1` on `(0, 1)`, `(0, 3)`, and `(1, 1)`, leaving `(-1) * qWrapR (1, 1) = -1`).
Proves that no linear sign character `linChar2 a b` satisfies `IsQuadRef`, that
`Nat.gcd 2 3 = 1`, and that over any commutative ring `R` with `(2 : R) ≠ 0`, no
`μ₃`-valued function obeys the symplectic quadratic cocycle.

**Intuition:** Isolates the exact `3`-even / `1`-odd Arf classification of spin structures
on `𝔽₂²`, separating the unique `Arf = 1` odd form `r + s + r s` from the `Arf = 0`
real-wrap form `r + r s`, and showing that the nontrivial symplectic sign obstructs both
linear `μ₂` and cubic `μ₃` characters whenever `2 ≠ 0`.

* **Inputs:** The symplectic space is `ZMod 2 × ZMod 2`.
* **Scope:** Covers finite symplectic pairings on `ZMod 2 × ZMod 2`, integer-valued
  refinements, Gauss sums, Arf invariants, and `μ₃`-valued obstructions over commutative
  rings with `(2 : R) ≠ 0`.
* **Verification status:** Every exported theorem in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations. The results retain the family of spin structures.
-/

namespace UniversalRelativityCert.Arithmetic.SymplecticQuadraticRefinementsZMod2

open scoped BigOperators

/--
Sign character `sgn2 : ZMod 2 → ℤ` mapping `0 ↦ 1` and `1 ↦ -1`.
-/
def sgn2 (x : ZMod 2) : ℤ :=
  if x = 0 then 1 else -1

/--
Standard symplectic pairing `ω((r₁, s₁), (r₂, s₂)) = r₁ s₂ + s₁ r₂` on `ZMod 2 × ZMod 2`.
-/
def omega2 (a b : ZMod 2 × ZMod 2) : ZMod 2 :=
  a.1 * b.2 + a.2 * b.1

/--
Quadratic-refinement cocycle condition on `ZMod 2 × ZMod 2` with values in `ℤ`.
-/
def IsQuadRef (q : ZMod 2 × ZMod 2 → ℤ) : Prop :=
  q (0, 0) = 1 ∧ ∀ a b : ZMod 2 × ZMod 2, q (a + b) = q a * q b * sgn2 (omega2 a b)

/--
Even refinement `qEvenRS (r, s) = (-1)^{r s}` (`Arf = 0`, `∑ = 2`).
-/
def qEvenRS (p : ZMod 2 × ZMod 2) : ℤ :=
  sgn2 (p.1 * p.2)

/--
Even refinement `qEvenS (r, s) = (-1)^{s + r s}` (`Arf = 0`, `∑ = 2`).
-/
def qEvenS (p : ZMod 2 × ZMod 2) : ℤ :=
  sgn2 (p.2 + p.1 * p.2)

/--
Even refinement `qWrapR (r, s) = (-1)^{r + r s}` (`Arf = 0`, `∑ = 2`), real-wrap sign
taking `-1` on `(1, 0)` and `+1` on `(0, 1)` and `(1, 1)`.
-/
def qWrapR (p : ZMod 2 × ZMod 2) : ℤ :=
  sgn2 (p.1 + p.1 * p.2)

/--
The unique odd refinement `qOdd (r, s) = (-1)^{r + s + r s}` (`Arf = 1`, `∑ = -2`).
-/
def qOdd (p : ZMod 2 × ZMod 2) : ℤ :=
  sgn2 (p.1 + p.2 + p.1 * p.2)

/--
Gauss sum `∑_{a ∈ 𝔽₂²} q(a)` distinguishing even (`+2`) from odd (`-2`) refinements.
-/
def quadGaussSum (q : ZMod 2 × ZMod 2 → ℤ) : ℤ :=
  ∑ a : ZMod 2 × ZMod 2, q a

/--
Arf invariant in `ZMod 2`: `0` when `quadGaussSum q = 2`, `1` when `quadGaussSum q = -2`.
-/
def arfInvariant (q : ZMod 2 × ZMod 2 → ℤ) : ZMod 2 :=
  if quadGaussSum q = 2 then 0 else 1

/--
Linear sign character `χ_{a, b}(r, s) = (-1)^{a r + b s}` on `ZMod 2 × ZMod 2`.
-/
def linChar2 (a b : ZMod 2) (p : ZMod 2 × ZMod 2) : ℤ :=
  sgn2 (a * p.1 + b * p.2)

private lemma sgn2_add (x y : ZMod 2) : sgn2 (x + y) = sgn2 x * sgn2 y := by
  decide +revert

private lemma sgn2_eq_one_or_neg_one (x : ZMod 2) : sgn2 x = 1 ∨ sgn2 x = -1 := by
  decide +revert

private lemma omega2_props :
    (∀ a : ZMod 2 × ZMod 2, omega2 a a = 0) ∧
    (∀ a b : ZMod 2 × ZMod 2, omega2 a b = omega2 b a) ∧
    (∀ a b c : ZMod 2 × ZMod 2, omega2 (a + b) c = omega2 a c + omega2 b c) ∧
    (∀ a : ZMod 2 × ZMod 2, (∀ b : ZMod 2 × ZMod 2, omega2 a b = 0) → a = (0, 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a; decide +revert
  · intro a b; decide +revert
  · intro a b c; decide +revert
  · intro a h
    rcases a with ⟨r, s⟩
    have hr : r = 0 := by
      have := h (0, 1)
      simp [omega2] at this
      exact this
    have hs : s = 0 := by
      have := h (1, 0)
      simp [omega2] at this
      exact this
    exact Prod.ext hr hs

/--
**Proved:** The pairing `omega2` on `ZMod 2 × ZMod 2` is alternating, symmetric, additive
and `ZMod 2`-homogeneous in both arguments, and nondegenerate in both arguments.

**Intuition:** Verifies that `omega2` defines a genuine nondegenerate symplectic form on
the two-dimensional vector space `𝔽₂²`.
-/
@[unconditional]
theorem omega2_bilinear_and_nondegenerate :
    (∀ a : ZMod 2 × ZMod 2, omega2 a a = 0) ∧
    (∀ a b : ZMod 2 × ZMod 2, omega2 a b = omega2 b a) ∧
    (∀ a b c : ZMod 2 × ZMod 2, omega2 (a + b) c = omega2 a c + omega2 b c) ∧
    (∀ a b c : ZMod 2 × ZMod 2, omega2 a (b + c) = omega2 a b + omega2 a c) ∧
    (∀ (k : ZMod 2) (a b : ZMod 2 × ZMod 2), omega2 (k • a) b = k * omega2 a b) ∧
    (∀ (k : ZMod 2) (a b : ZMod 2 × ZMod 2), omega2 a (k • b) = k * omega2 a b) ∧
    (∀ a : ZMod 2 × ZMod 2, (∀ b : ZMod 2 × ZMod 2, omega2 a b = 0) → a = (0, 0)) ∧
    (∀ b : ZMod 2 × ZMod 2, (∀ a : ZMod 2 × ZMod 2, omega2 a b = 0) → b = (0, 0)) := by
  have hp := omega2_props
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, ?_, ?_, hp.2.2.2, ?_⟩
  · intro a b c
    rw [hp.2.1 a (b + c), hp.2.2.1 b c a, hp.2.1 b a, hp.2.1 c a]
  · intro k a b; decide +revert
  · intro k a b; decide +revert
  · intro b hb
    exact hp.2.2.2 b fun a => by rw [hp.2.1 b a]; exact hb a

/--
**Proved:** The pairing `omega2` is alternating, symmetric, additive in the first slot,
and nondegenerate. The four explicit maps `qEvenRS`, `qEvenS`, `qWrapR`, and `qOdd` are
pairwise distinct quadratic refinements of `omega2`, and every
`q : ZMod 2 × ZMod 2 → ℤ` satisfying `IsQuadRef q` equals one of these four. Exactly
three (`qEvenRS`, `qEvenS`, `qWrapR`) are even with `quadGaussSum = 2` and
`arfInvariant = 0`, and exactly one (`qOdd`) is odd with `quadGaussSum = -2` and
`arfInvariant = 1`.

**Intuition:** Gives the complete `3`-even / `1`-odd Arf classification of spin structures
on `𝔽₂²`, distinguishing the unique `Arf = 1` odd form `r + s + r s` from the three
`Arf = 0` even forms (including `r + r s`).
-/
@[unconditional]
theorem quad_refinements_classification_zmod2sq :
    ((∀ a, omega2 a a = 0) ∧
      (∀ a b, omega2 a b = omega2 b a) ∧
      (∀ a b c, omega2 (a + b) c = omega2 a c + omega2 b c) ∧
      (∀ a, (∀ b, omega2 a b = 0) → a = (0, 0))) ∧
    (IsQuadRef qEvenRS ∧ IsQuadRef qEvenS ∧ IsQuadRef qWrapR ∧ IsQuadRef qOdd) ∧
    (qEvenRS ≠ qEvenS ∧ qEvenRS ≠ qWrapR ∧ qEvenRS ≠ qOdd ∧
      qEvenS ≠ qWrapR ∧ qEvenS ≠ qOdd ∧ qWrapR ≠ qOdd) ∧
    (∀ q : ZMod 2 × ZMod 2 → ℤ, IsQuadRef q →
      q = qEvenRS ∨ q = qEvenS ∨ q = qWrapR ∨ q = qOdd) ∧
    (quadGaussSum qEvenRS = 2 ∧ arfInvariant qEvenRS = 0 ∧
      quadGaussSum qEvenS = 2 ∧ arfInvariant qEvenS = 0 ∧
      quadGaussSum qWrapR = 2 ∧ arfInvariant qWrapR = 0 ∧
      quadGaussSum qOdd = -2 ∧ arfInvariant qOdd = 1) := by
  have hQ1 : IsQuadRef qEvenRS := ⟨by decide, by intro a b; decide +revert⟩
  have hQ2 : IsQuadRef qEvenS := ⟨by decide, by intro a b; decide +revert⟩
  have hQ3 : IsQuadRef qWrapR := ⟨by decide, by intro a b; decide +revert⟩
  have hQ4 : IsQuadRef qOdd := ⟨by decide, by intro a b; decide +revert⟩
  have hDist : qEvenRS ≠ qEvenS ∧ qEvenRS ≠ qWrapR ∧ qEvenRS ≠ qOdd ∧
      qEvenS ≠ qWrapR ∧ qEvenS ≠ qOdd ∧ qWrapR ≠ qOdd := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrFun h (0, 1); simp [qEvenRS, qEvenS, sgn2] at this
    · intro h; have := congrFun h (1, 0); simp [qEvenRS, qWrapR, sgn2] at this
    · intro h; have := congrFun h (1, 0); simp [qEvenRS, qOdd, sgn2] at this
    · intro h; have := congrFun h (1, 0); simp [qEvenS, qWrapR, sgn2] at this
    · intro h; have := congrFun h (1, 0); simp [qEvenS, qOdd, sgn2] at this
    · intro h; have := congrFun h (0, 1); simp [qWrapR, qOdd, sgn2] at this
  have hClass : ∀ q : ZMod 2 × ZMod 2 → ℤ, IsQuadRef q →
      q = qEvenRS ∨ q = qEvenS ∨ q = qWrapR ∨ q = qOdd := by
    intro q ⟨h0, hadd⟩
    have hsq1 : q (1, 0) * q (1, 0) = 1 := by
      have h := hadd (1, 0) (1, 0)
      have hsum : ((1, 0) : ZMod 2 × ZMod 2) + (1, 0) = (0, 0) := by decide
      rw [hsum, h0] at h
      have hw : sgn2 (omega2 (1, 0) (1, 0)) = 1 := by decide
      rw [hw, mul_one] at h
      exact h.symm
    have hsq2 : q (0, 1) * q (0, 1) = 1 := by
      have h := hadd (0, 1) (0, 1)
      have hsum : ((0, 1) : ZMod 2 × ZMod 2) + (0, 1) = (0, 0) := by decide
      rw [hsum, h0] at h
      have hw : sgn2 (omega2 (0, 1) (0, 1)) = 1 := by decide
      rw [hw, mul_one] at h
      exact h.symm
    have h11 : q (1, 1) = -(q (1, 0) * q (0, 1)) := by
      have h := hadd (1, 0) (0, 1)
      have hsum : ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (1, 1) := by decide
      rw [hsum] at h
      have hw : sgn2 (omega2 (1, 0) (0, 1)) = -1 := by decide
      rw [hw] at h
      linarith
    have hpm1 : q (1, 0) = 1 ∨ q (1, 0) = -1 := mul_self_eq_one_iff.mp hsq1
    have hpm2 : q (0, 1) = 1 ∨ q (0, 1) = -1 := mul_self_eq_one_iff.mp hsq2
    have hEqOn : ∀ (f : ZMod 2 × ZMod 2 → ℤ),
        q (0, 0) = f (0, 0) → q (0, 1) = f (0, 1) →
        q (1, 0) = f (1, 0) → q (1, 1) = f (1, 1) →
        q = f := by
      intro f hf00 hf01 hf10 hf11
      funext ⟨r, s⟩
      have hr : r = 0 ∨ r = 1 := by decide +revert
      have hs : s = 0 ∨ s = 1 := by decide +revert
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
      · exact hf00
      · exact hf01
      · exact hf10
      · exact hf11
    rcases hpm1 with h1 | h1 <;> rcases hpm2 with h2 | h2
    · left
      exact hEqOn qEvenRS (by rw [h0]; decide) (by rw [h2]; decide) (by rw [h1]; decide)
        (by rw [h11, h1, h2]; decide)
    · right; left
      exact hEqOn qEvenS (by rw [h0]; decide) (by rw [h2]; decide) (by rw [h1]; decide)
        (by rw [h11, h1, h2]; decide)
    · right; right; left
      exact hEqOn qWrapR (by rw [h0]; decide) (by rw [h2]; decide) (by rw [h1]; decide)
        (by rw [h11, h1, h2]; decide)
    · right; right; right
      exact hEqOn qOdd (by rw [h0]; decide) (by rw [h2]; decide) (by rw [h1]; decide)
        (by rw [h11, h1, h2]; decide)
  have hSums : quadGaussSum qEvenRS = 2 ∧ arfInvariant qEvenRS = 0 ∧
      quadGaussSum qEvenS = 2 ∧ arfInvariant qEvenS = 0 ∧
      quadGaussSum qWrapR = 2 ∧ arfInvariant qWrapR = 0 ∧
      quadGaussSum qOdd = -2 ∧ arfInvariant qOdd = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  exact ⟨omega2_props, ⟨hQ1, hQ2, hQ3, hQ4⟩, hDist, hClass, hSums⟩

/--
**Proved:** On the subset `{(1, 0), (1, 1)}`, the unique odd refinement `qOdd` satisfies
`qOdd a = -1` and `(-1) * qOdd a = 1`, and also `qOdd (0, 1) = -1`. By contrast, the
even real-wrap refinement `qWrapR (r, s) = (-1)^{r + r s}` satisfies `qWrapR (1, 0) = -1`
and `qWrapR (3, 0) = -1` while `qWrapR (0, 1) = qWrapR (0, 3) = qWrapR (1, 1) = 1`, and
`(-1) * qWrapR (1, 1) = -1 ≠ 1`.

**Intuition:** Separates the odd `Arf = 1` sign cancelling `-1` on every nonzero element
of `𝔽₂²` from the even `Arf = 0` real-wrap sign `(-1)^{r + r s}` acting as `-1` only on
the `(1, 0)` coset.
-/
@[unconditional]
theorem qodd_and_qwrapr_real_wrap_cancellation :
    (qOdd (1, 0) = -1 ∧ qOdd (1, 1) = -1 ∧ qOdd (0, 1) = -1 ∧
      (-1 : ℤ) * qOdd (1, 0) = 1 ∧ (-1 : ℤ) * qOdd (1, 1) = 1) ∧
    (qWrapR (1, 0) = -1 ∧ qWrapR ((3 : ZMod 2), (0 : ZMod 2)) = -1 ∧
      qWrapR (0, 1) = 1 ∧ qWrapR ((0 : ZMod 2), (3 : ZMod 2)) = 1 ∧
      qWrapR (1, 1) = 1 ∧ (-1 : ℤ) * qWrapR (1, 1) = -1) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/--
**Proved:** No linear sign character `linChar2 a b` satisfies `IsQuadRef`. Moreover,
`Nat.gcd 2 3 = 1`, and over any commutative ring `R` with `(2 : R) ≠ 0`, no function
`f : ZMod 2 × ZMod 2 → R` satisfying `∀ x, f x ^ 3 = 1` obeys the symplectic quadratic
cocycle `f (a + b) = f a * f b * (if omega2 a b = 0 then 1 else -1)`.

**Intuition:** The symplectic sign `(-1)^{ω((1,0),(0,1))} = -1` obstructs every additive
character and every `μ₃`-valued multiplier whenever characteristic is different from `2`.
-/
@[unconditional]
theorem no_linear_or_cubic_character_satisfies_cocycle :
    (∀ a b : ZMod 2, ¬ IsQuadRef (linChar2 a b)) ∧
    Nat.gcd 2 3 = 1 ∧
    (∀ (R : Type*) [CommRing R], (2 : R) ≠ 0 →
      ∀ f : ZMod 2 × ZMod 2 → R,
        (∀ x, f x ^ 3 = 1) →
        ¬ (∀ a b : ZMod 2 × ZMod 2,
          f (a + b) = f a * f b * (if omega2 a b = 0 then (1 : R) else -1))) := by
  refine ⟨?_, by decide, ?_⟩
  · intro a b ⟨_, hadd⟩
    have h := hadd (1, 0) (0, 1)
    have hsum : ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (1, 1) := by decide
    have hw : sgn2 (omega2 (1, 0) (0, 1)) = -1 := by decide
    rw [hsum, hw] at h
    have hlin : linChar2 a b (1, 1) = linChar2 a b (1, 0) * linChar2 a b (0, 1) := by
      simp [linChar2, sgn2_add]
    have hprod : linChar2 a b (1, 0) * linChar2 a b (0, 1) ≠ 0 := by
      have h1 : linChar2 a b (1, 0) = 1 ∨ linChar2 a b (1, 0) = -1 :=
        sgn2_eq_one_or_neg_one (a * 1 + b * 0)
      have h2 : linChar2 a b (0, 1) = 1 ∨ linChar2 a b (0, 1) = -1 :=
        sgn2_eq_one_or_neg_one (a * 0 + b * 1)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
    rw [hlin] at h
    have : linChar2 a b (1, 0) * linChar2 a b (0, 1) * 2 = 0 := by linarith
    exact hprod (by linarith)
  · intro R _ h2 f hcube hcoc
    have h := hcoc (1, 0) (0, 1)
    have hsum : ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (1, 1) := by decide
    have hw : omega2 (1, 0) (0, 1) ≠ 0 := by decide
    rw [hsum, show (if omega2 (1, 0) (0, 1) = 0 then (1 : R) else -1) = -1 by simp [hw]] at h
    have h3 : f (1, 1) ^ 3 = (f (1, 0) * f (0, 1) * (-1 : R)) ^ 3 := congrArg (· ^ 3) h
    have hrhs : (f (1, 0) * f (0, 1) * (-1 : R)) ^ 3 =
        -(f (1, 0) ^ 3 * f (0, 1) ^ 3) := by ring
    rw [hrhs, hcube (1, 1), hcube (1, 0), hcube (0, 1)] at h3
    have hzero : (2 : R) = 0 := by
      have := congrArg (fun x : R => x + 1) h3
      simpa [one_add_one_eq_two] using this
    exact h2 hzero

/--
**Proved:** Unconditional (`𝒱 = ∅`) headline theorem combining the symplectic bilinear
and nondegeneracy laws for `omega2`, the complete `3`-even / `1`-odd classification of
all four quadratic refinements on `ZMod 2 × ZMod 2` with their Gauss sums and Arf
invariants, the explicit real-wrap sign contrast between `qOdd` and `qWrapR`, and the
no-go theorems ruling out linear `μ₂` and cubic `μ₃` characters whenever `(2 : R) ≠ 0`.

**Intuition:** Packages the entire finite `𝔽₂²` spin-structure classification and its
character obstructions into a single self-contained kernel-verified statement.
-/
@[unconditional]
theorem symplectic_quadratic_refinements_zmod2_headline :
    ((∀ a, omega2 a a = 0) ∧
      (∀ a b, omega2 a b = omega2 b a) ∧
      (∀ a b c, omega2 (a + b) c = omega2 a c + omega2 b c) ∧
      (∀ a b c, omega2 a (b + c) = omega2 a b + omega2 a c) ∧
      (∀ a, (∀ b, omega2 a b = 0) → a = (0, 0))) ∧
    (IsQuadRef qEvenRS ∧ IsQuadRef qEvenS ∧ IsQuadRef qWrapR ∧ IsQuadRef qOdd) ∧
    (qEvenRS ≠ qEvenS ∧ qEvenRS ≠ qWrapR ∧ qEvenRS ≠ qOdd ∧
      qEvenS ≠ qWrapR ∧ qEvenS ≠ qOdd ∧ qWrapR ≠ qOdd) ∧
    (∀ q : ZMod 2 × ZMod 2 → ℤ, IsQuadRef q →
      q = qEvenRS ∨ q = qEvenS ∨ q = qWrapR ∨ q = qOdd) ∧
    (quadGaussSum qEvenRS = 2 ∧ arfInvariant qEvenRS = 0 ∧
      quadGaussSum qEvenS = 2 ∧ arfInvariant qEvenS = 0 ∧
      quadGaussSum qWrapR = 2 ∧ arfInvariant qWrapR = 0 ∧
      quadGaussSum qOdd = -2 ∧ arfInvariant qOdd = 1) ∧
    (qOdd (1, 0) = -1 ∧ qOdd (1, 1) = -1 ∧ qOdd (0, 1) = -1 ∧
      (-1 : ℤ) * qOdd (1, 0) = 1 ∧ (-1 : ℤ) * qOdd (1, 1) = 1 ∧
      qWrapR (1, 0) = -1 ∧ qWrapR ((3 : ZMod 2), (0 : ZMod 2)) = -1 ∧
      qWrapR (0, 1) = 1 ∧ qWrapR ((0 : ZMod 2), (3 : ZMod 2)) = 1 ∧
      qWrapR (1, 1) = 1 ∧ (-1 : ℤ) * qWrapR (1, 1) = -1) ∧
    (∀ a b : ZMod 2, ¬ IsQuadRef (linChar2 a b)) ∧
    Nat.gcd 2 3 = 1 ∧
    (∀ (R : Type*) [CommRing R], (2 : R) ≠ 0 →
      ∀ f : ZMod 2 × ZMod 2 → R,
        (∀ x, f x ^ 3 = 1) →
        ¬ (∀ a b : ZMod 2 × ZMod 2,
          f (a + b) = f a * f b * (if omega2 a b = 0 then (1 : R) else -1))) := by
  have hB := omega2_bilinear_and_nondegenerate
  have hQ := quad_refinements_classification_zmod2sq
  have hW := qodd_and_qwrapr_real_wrap_cancellation
  have hN := no_linear_or_cubic_character_satisfies_cocycle
  exact ⟨⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.2.2.1⟩,
    hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2,
    ⟨hW.1.1, hW.1.2.1, hW.1.2.2.1, hW.1.2.2.2.1, hW.1.2.2.2.2,
      hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1, hW.2.2.2.2.2.2⟩,
    hN.1, hN.2.1, hN.2.2⟩

end UniversalRelativityCert.Arithmetic.SymplecticQuadraticRefinementsZMod2
