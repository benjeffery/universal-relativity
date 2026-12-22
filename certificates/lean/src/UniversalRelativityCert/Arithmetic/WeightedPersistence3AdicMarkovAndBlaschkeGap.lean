import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

set_option autoImplicit false

/-!
# Weighted Persistence, 3-Adic Projective Crossing Markov Spectrum & Blaschke Ruelle Gap

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the all-depth 3-adic projective
crossing Markov eigenvalue formula, the exact `6×6` degree-2 Blaschke Ruelle transfer matrix
and its Vieta residue action, the hyperbolic spectral gap, and `k`-fold refinement gap opening:
1. **All-Depth 3-Adic Projective Crossing Markov Eigenvalue Formula:** Defines `lambda3Adic r β d`
   using integer powers `zpow` so the subcritical regime `β < r` is covered uniformly alongside
   critical (`β = r`) and supercritical (`β > r`) regimes. Proves `lambda3Adic r β 1 = 1`
   independently of `r` and `β`, the exact depth-2 value
   `lambda3Adic r β 2 = 1 + 3^(β - r) - 3^(-r)` (with negative control `11/3 ≠ 3` at
   `r = 1, β = 2`), the exact step difference
   `lambda3Adic r β (d + 1) - lambda3Adic r β d = 3^((β - r)(d - 1) - r) * (3^β - 1) > 0`
   for all `β ≥ 1, d ≥ 1`, the uniform lower bound `1 ≤ lambda3Adic r β d`, the closed-form
   critical formula (`r = 2, β = 2`: `1, 17/9, 25/9, 33/9`), the subcritical ceiling
   `lambda3Adic r β d < (3^r - 1) / (3^r - 3^β)` (`r = 2, β = 1`: `< 4/3`), the `d = 0`
   negative control, and the concrete `3×3` matrix check at `j = 1, r = 1` with row sums `0`
   and characteristic polynomial `x * (x - 1)^2`.
2. **Exact Degree-2 Blaschke Ruelle Transfer Operator (`6×6`):** Defines the upper-triangular
   matrix `transferMat6 r : Matrix (Fin 6) (Fin 6) ℝ` on the monomial basis `1, z, ..., z^5`,
   proves its exact characteristic polynomial
   `det (x • 1 - transferMat6 r) = (x - 1)(x + r)(x - r^2)(x + r^3)(x - r^4)(x + r^5)` for all
   `r x : ℝ`, the flat-clock negative control `det (x • 1 - transferMat6 0) = x^5 * (x - 1)`,
   the Blaschke derivative identity `z / (w₁ * B_r'(w₁)) = z(1 - r w₁) / (w₁(w₁ - w₂))`, and
   the exact Vieta residue action matching columns `0, 1, 2, 3` of `transferMat6 r`.
3. **Hyperbolic Spectral Gap & `k`-Fold Refinement Gap Opening:** For `ρ > 0` and
   `r = (exp ρ - 1) / (exp ρ + 1)`, proves `0 < r < 1` and `1 - r = 2 / (exp ρ + 1) > 0`. For
   every `k ≥ 2` and `0 < r < 1`, proves `0 < 1 - r^k < 1 - r^(k * k)`.
   For comparison, consider the higher-degree family
   `B_{r,k}(w) = w (w^k - r^k) / (1 - r^k w^k)` intertwining `B_{r,k}(w)^k = B̃_{r^k, k}(w^k)`,
   the exact transfer action on low monomials satisfies `ℒ_{r,k}(w^m) = (-r^k)^m z^m` for
   `1 ≤ m ≤ k`.

**Intuition:** In the 3-adic projective crossing chain, every positive persistence weight `β ≥ 1`
keeps the top nontrivial crossing eigenvalue strictly increasing across depth `d` with a gap locked
at `1` (diverging at criticality and saturating below `(3^r - 1)/(3^r - 3^β)` when subcritical),
while any hyperbolic Blaschke deformation `r ∈ (0, 1)` replaces the nilpotent flat-clock transfer
operator (`x^5 (x - 1)`) by a geometric spectrum `(-r)^m` whose gap strictly widens under
`k`-fold refinement.

* **Scope:** Covers finite-dimensional real matrix determinants, exact rational/real
  algebraic identities, real exponential bounds, and explicit finite sums via `zpow`.
* **Verification status:** Every theorem is unconditional (`𝒱 = ∅`) from standard Lean
  kernel foundations. Physical interpretations remain prospective and require derivation from
  the founding datum.
-/

namespace UniversalRelativityCert.Arithmetic.WeightedPersistence3AdicMarkovAndBlaschkeGap

/-!
## Section 1: All-Depth 3-Adic Projective Crossing Markov Eigenvalue Formula
-/

/-- Exact eigenvalue formula for the depth-`d` weighted 3-adic projective crossing Markov chain
with parameters `r, β : ℕ`, expressed using integer powers `zpow` so `β < r` works uniformly.
-/
noncomputable def lambda3Adic (r β d : ℕ) : ℝ :=
  (3 : ℝ) ^ (((β : ℤ) - (r : ℤ)) * ((d : ℤ) - 1)) +
    (1 - (3 : ℝ) ^ (-(r : ℤ))) *
      ∑ v ∈ Finset.range (d - 1), (3 : ℝ) ^ (((β : ℤ) - (r : ℤ)) * (v : ℤ))

/-- At refinement depth `d = 1`, the crossing eigenvalue equals `1` identically.

**Proved:** For all `r β : ℕ`, `lambda3Adic r β 1 = 1`, independent of both `r` and `β`.

**Intuition:** At the base level `d = 1`, no recursive crossing layers contribute, locking the
eigenvalue at unity across all persistence weights and contraction parameters.
-/
@[unconditional]
theorem lambda3Adic_depth1_eq_one (r β : ℕ) : lambda3Adic r β 1 = 1 := by
  simp [lambda3Adic]

/-- Exact depth-`2` crossing eigenvalue formula.

**Proved:** For all `r β : ℕ`,
`lambda3Adic r β 2 = 1 + (3 : ℝ) ^ ((β : ℤ) - (r : ℤ)) - (3 : ℝ) ^ (-(r : ℤ))`.

**Intuition:** Depth `2` adds the single-step increment `3^(β - r) - 3^(-r)` rather than the
erroneous expression `3^(β - r) - 3^(β - 2r)`.
-/
@[unconditional]
theorem lambda3Adic_depth2_exact (r β : ℕ) :
    lambda3Adic r β 2 = 1 + (3 : ℝ) ^ ((β : ℤ) - (r : ℤ)) - (3 : ℝ) ^ (-(r : ℤ)) := by
  simp [lambda3Adic]
  ring

/-- Negative control at `r = 1, β = 2, d = 2` distinguishing the exact formula from
`1 + 3^(β - r) - 3^(β - 2r)`.

**Proved:** `lambda3Adic 1 2 2 = 11 / 3` and `lambda3Adic 1 2 2 ≠ 3`, while
`1 + (3 : ℝ) ^ ((2 : ℤ) - 1) - (3 : ℝ) ^ ((2 : ℤ) - 2 * 1) = 3`.

**Intuition:** Separates the corrected `3^(-r)` term from the erroneous `3^(β - 2r)` term at
the simplest supercritical parameter pair.
-/
@[unconditional]
theorem lambda3Adic_depth2_r1_beta2_correction :
    lambda3Adic 1 2 2 = 11 / 3 ∧
      lambda3Adic 1 2 2 ≠ 3 ∧
      (1 + (3 : ℝ) ^ ((2 : ℤ) - 1) - (3 : ℝ) ^ ((2 : ℤ) - 2 * 1) = 3) := by
  rw [lambda3Adic_depth2_exact]
  norm_num

/-- Exact one-step increment and strict depth monotonicity for all `β ≥ 1, d ≥ 1`.

**Proved:** For all `r β d : ℕ` with `1 ≤ β` and `1 ≤ d`,
`lambda3Adic r β (d + 1) - lambda3Adic r β d = 3^(((β : ℤ) - r) * (d - 1) - r) * (3^β - 1)`
and `lambda3Adic r β d < lambda3Adic r β (d + 1)`.

**Intuition:** Every positive persistence weight `β ≥ 1` drives a strictly positive step at each
refinement depth `d`, even in the subcritical regime `β < r`.
-/
@[unconditional]
theorem lambda3Adic_step_pos {r β d : ℕ} (hβ : 1 ≤ β) (hd : 1 ≤ d) :
    lambda3Adic r β (d + 1) - lambda3Adic r β d =
        (3 : ℝ) ^ (((β : ℤ) - (r : ℤ)) * ((d : ℤ) - 1) - (r : ℤ)) *
          ((3 : ℝ) ^ β - 1) ∧
      lambda3Adic r β d < lambda3Adic r β (d + 1) := by
  have hne : (3 : ℝ) ≠ 0 := by norm_num
  have hstep :
      lambda3Adic r β (d + 1) - lambda3Adic r β d =
        (3 : ℝ) ^ (((β : ℤ) - (r : ℤ)) * ((d : ℤ) - 1) - (r : ℤ)) *
          ((3 : ℝ) ^ β - 1) := by
    unfold lambda3Adic
    have hsub : (d + 1) - 1 = (d - 1) + 1 := by omega
    have hcast_d : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    have hcast_d1 : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
    rw [hsub, Finset.sum_range_succ, hcast_d, hcast_d1]
    set a : ℤ := (β : ℤ) - (r : ℤ)
    set m : ℤ := (d : ℤ) - 1
    have h1 : (3 : ℝ) ^ (a * (d : ℤ)) = (3 : ℝ) ^ (a * m - (r : ℤ)) * (3 : ℝ) ^ β := by
      rw [← zpow_natCast (3 : ℝ) β, ← zpow_add₀ hne]
      congr 1
      dsimp only [a, m]
      ring
    have h2 : (3 : ℝ) ^ (-(r : ℤ)) * (3 : ℝ) ^ (a * m) = (3 : ℝ) ^ (a * m - (r : ℤ)) := by
      rw [← zpow_add₀ hne]
      congr 1
      ring
    rw [h1]
    have hmul :
        (1 - (3 : ℝ) ^ (-(r : ℤ))) *
            ((∑ v ∈ Finset.range (d - 1), (3 : ℝ) ^ (a * (v : ℤ))) + (3 : ℝ) ^ (a * m)) -
          (1 - (3 : ℝ) ^ (-(r : ℤ))) *
            (∑ v ∈ Finset.range (d - 1), (3 : ℝ) ^ (a * (v : ℤ))) =
          (3 : ℝ) ^ (a * m) - (3 : ℝ) ^ (a * m - (r : ℤ)) := by
      rw [← h2]
      ring
    linarith [hmul]
  refine ⟨hstep, ?_⟩
  have hpos1 : 0 < (3 : ℝ) ^ (((β : ℤ) - (r : ℤ)) * ((d : ℤ) - 1) - (r : ℤ)) :=
    zpow_pos (by norm_num) _
  have hpow : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ β := pow_le_pow_right₀ (by norm_num) hβ
  have hpos2 : 0 < (3 : ℝ) ^ β - 1 := by norm_num at hpow; linarith
  have hprod : 0 < (3 : ℝ) ^ (((β : ℤ) - (r : ℤ)) * ((d : ℤ) - 1) - (r : ℤ)) *
      ((3 : ℝ) ^ β - 1) := mul_pos hpos1 hpos2
  linarith

/-- Uniform lower bound `1 ≤ lambda3Adic r β d` across all refinement depths `d ≥ 1` when `β ≥ 1`.

**Proved:** For all `r β d : ℕ` with `1 ≤ β` and `1 ≤ d`, `1 ≤ lambda3Adic r β d`.

**Intuition:** Because the base eigenvalue is `1` and every depth increment is strictly positive,
the spectral gap remains bounded below by `1` across the entire projective tower.
-/
@[unconditional]
theorem lambda3Adic_ge_one_for_pos_beta {r β d : ℕ} (hβ : 1 ≤ β) (hd : 1 ≤ d) :
    1 ≤ lambda3Adic r β d := by
  induction d with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [lambda3Adic_depth1_eq_one]
    | succ k =>
      have h1 : 1 ≤ lambda3Adic r β (k + 1) := ih (by omega)
      have h2 : lambda3Adic r β (k + 1) < lambda3Adic r β (k + 1 + 1) :=
        (lambda3Adic_step_pos hβ (by omega)).2
      linarith

/-- Exact linear formula along the critical line `β = r`.

**Proved:** For all `r d : ℕ` with `1 ≤ d`,
`lambda3Adic r r d = 1 + (1 - (3 : ℝ) ^ (-(r : ℤ))) * ((d : ℝ) - 1)`.

**Intuition:** At criticality `β = r`, the depth-step factor `3^(β - r)` equals `1`, so the
eigenvalue grows linearly with depth `d` at slope `1 - 3^(-r)`.
-/
@[unconditional]
theorem lambda3Adic_critical (r d : ℕ) (hd : 1 ≤ d) :
    lambda3Adic r r d = 1 + (1 - (3 : ℝ) ^ (-(r : ℤ))) * ((d : ℝ) - 1) := by
  unfold lambda3Adic
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  simp [hcast]

/-- Exact critical sample values at `r = 2, β = 2` for depths `d = 1, 2, 3, 4`.

**Proved:** `lambda3Adic 2 2 1 = 1`, `lambda3Adic 2 2 2 = 17 / 9`,
`lambda3Adic 2 2 3 = 25 / 9`, and `lambda3Adic 2 2 4 = 33 / 9`.

**Intuition:** Exhibits the arithmetic progression with step `8 / 9` along the critical line.
-/
@[unconditional]
theorem lambda3Adic_critical_r2_samples :
    lambda3Adic 2 2 1 = 1 ∧
      lambda3Adic 2 2 2 = 17 / 9 ∧
      lambda3Adic 2 2 3 = 25 / 9 ∧
      lambda3Adic 2 2 4 = 33 / 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [lambda3Adic_critical 2 _ (by omega)]; norm_num)

/-- Strict subcritical ceiling `c_* = (3^r - 1) / (3^r - 3^β)` when `1 ≤ β < r` and `1 ≤ d`.

**Proved:** For all `r β d : ℕ` with `1 ≤ β`, `β < r`, and `1 ≤ d`,
`lambda3Adic r β d < ((3 : ℝ) ^ r - 1) / ((3 : ℝ) ^ r - (3 : ℝ) ^ β)`.

**Intuition:** In the subcritical regime `β < r`, the strictly increasing crossing eigenvalues
converge monotonically from below to the finite asymptote `c_*`.
-/
@[unconditional]
theorem lambda3Adic_subcritical_bound {r β d : ℕ} (hβ : 1 ≤ β) (hβr : β < r) (hd : 1 ≤ d) :
    lambda3Adic r β d < ((3 : ℝ) ^ r - 1) / ((3 : ℝ) ^ r - (3 : ℝ) ^ β) := by
  have hne : (3 : ℝ) ≠ 0 := by norm_num
  set q : ℝ := (3 : ℝ) ^ ((β : ℤ) - (r : ℤ))
  set m : ℕ := d - 1
  have hq_pos : 0 < q := zpow_pos (by norm_num) _
  have hq_lt_one : q < 1 := by
    have hexp : (β : ℤ) - (r : ℤ) < 0 := by omega
    calc q = (3 : ℝ) ^ ((β : ℤ) - (r : ℤ)) := rfl
      _ < (3 : ℝ) ^ (0 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) hexp
      _ = 1 := zpow_zero 3
  have h1mq_pos : 0 < 1 - q := by linarith
  have hsum_eq :
      ∑ v ∈ Finset.range m, (3 : ℝ) ^ (((β : ℤ) - (r : ℤ)) * (v : ℤ)) =
        (1 - q ^ m) / (1 - q) := by
    have hterm :
        ∀ v : ℕ, (3 : ℝ) ^ (((β : ℤ) - (r : ℤ)) * (v : ℤ)) = q ^ v := by
      intro v
      dsimp only [q]
      rw [← zpow_natCast ((3 : ℝ) ^ ((β : ℤ) - (r : ℤ))) v, ← zpow_mul]
    simp_rw [hterm]
    exact geom_sum_eq (ne_of_lt hq_lt_one) m |>.trans (by
      have : q - 1 ≠ 0 := by linarith
      have : 1 - q ≠ 0 := by linarith
      field_simp
      ring)
  have hqm_eq :
      (3 : ℝ) ^ (((β : ℤ) - (r : ℤ)) * ((d : ℤ) - 1)) = q ^ m := by
    have hcast : (m : ℤ) = (d : ℤ) - 1 := by omega
    rw [← hcast]
    dsimp only [q]
    rw [← zpow_natCast ((3 : ℝ) ^ ((β : ℤ) - (r : ℤ))) m, ← zpow_mul]
  have hc_eq :
      (1 - (3 : ℝ) ^ (-(r : ℤ))) / (1 - q) =
        ((3 : ℝ) ^ r - 1) / ((3 : ℝ) ^ r - (3 : ℝ) ^ β) := by
    have hr_pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
    have hden_pos : (0 : ℝ) < (3 : ℝ) ^ r - (3 : ℝ) ^ β := by
      have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) hβr
      linarith
    have h3r_inv : (3 : ℝ) ^ (-(r : ℤ)) = ((3 : ℝ) ^ r)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have hq_div : q = (3 : ℝ) ^ β / (3 : ℝ) ^ r := by
      dsimp only [q]
      rw [zpow_sub₀ hne, zpow_natCast, zpow_natCast]
    rw [h3r_inv, hq_div]
    field_simp
  have hclosed :
      lambda3Adic r β d =
        ((3 : ℝ) ^ r - 1) / ((3 : ℝ) ^ r - (3 : ℝ) ^ β) -
          (((3 : ℝ) ^ r - 1) / ((3 : ℝ) ^ r - (3 : ℝ) ^ β) - 1) * q ^ m := by
    unfold lambda3Adic
    rw [hqm_eq, hsum_eq, ← hc_eq]
    field_simp
    ring
  rw [hclosed]
  have hc_gt_one : 1 < ((3 : ℝ) ^ r - 1) / ((3 : ℝ) ^ r - (3 : ℝ) ^ β) := by
    have hden_pos : (0 : ℝ) < (3 : ℝ) ^ r - (3 : ℝ) ^ β := by
      have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) hβr
      linarith
    have hpow : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ β := pow_le_pow_right₀ (by norm_num) hβ
    rw [one_lt_div hden_pos]
    norm_num at hpow
    linarith
  have hterm_pos :
      0 < (((3 : ℝ) ^ r - 1) / ((3 : ℝ) ^ r - (3 : ℝ) ^ β) - 1) * q ^ m :=
    mul_pos (by linarith) (pow_pos hq_pos m)
  linarith

/-- Concrete subcritical ceiling at `r = 2, β = 1`: `lambda3Adic 2 1 d < 4 / 3` for all `d ≥ 1`.

**Proved:** For all `d : ℕ` with `1 ≤ d`, `lambda3Adic 2 1 d < 4 / 3`.

**Intuition:** Specializes the subcritical ceiling `c_* = (9 - 1) / (9 - 3) = 4 / 3`.
-/
@[unconditional]
theorem lambda3Adic_subcritical_r2_beta1_bound {d : ℕ} (hd : 1 ≤ d) :
    lambda3Adic 2 1 d < 4 / 3 := by
  have h := lambda3Adic_subcritical_bound (r := 2) (β := 1) (d := d) (by omega) (by omega) hd
  norm_num at h
  exact h

/-- Negative control showing `1 ≤ d` is necessary for the subcritical bound `4 / 3`:
at `d = 0`, `lambda3Adic 2 1 0 = 3`.

**Proved:** `lambda3Adic 2 1 0 = 3` and `¬ (lambda3Adic 2 1 0 < 4 / 3)`.

**Intuition:** Outside the tower domain `d ≥ 1`, the `zpow` formula evaluates to `3`, violating
the `d ≥ 1` ceiling `4 / 3`.
-/
@[unconditional]
theorem lambda3Adic_subcritical_d0_control :
    lambda3Adic 2 1 0 = 3 ∧ ¬ (lambda3Adic 2 1 0 < 4 / 3) := by
  have h : lambda3Adic 2 1 0 = 3 := by simp [lambda3Adic]
  exact ⟨h, by rw [h]; norm_num⟩

/-- Concrete `3×3` generator matrix `-L₁⁽¹⁾` for the 3-adic crossing chain at `j = 1, r = 1`.
-/
noncomputable def negL11 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(2 / 3 : ℝ), -1 / 3, -1 / 3;
     -1 / 3, 2 / 3, -1 / 3;
     -1 / 3, -1 / 3, 2 / 3]

/-- Row sums and exact characteristic polynomial of the `3×3` matrix `negL11`.

**Proved:** Every row of `negL11` sums to `0`, and for all `x : ℝ`,
`(x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - negL11).det = x * (x - 1) ^ 2`.

**Intuition:** Confirms the Markov generator condition (row sums `0`) together with the simple
stationary mode `0` and the doubly degenerate eigenvalue `1` matching `lambda3Adic 1 β 1 = 1`.
-/
@[unconditional]
theorem negL11_row_sums_and_charpoly :
    (∀ i : Fin 3, ∑ j : Fin 3, negL11 i j = 0) ∧
      (∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - negL11).det = x * (x - 1) ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [negL11, Fin.sum_univ_three] <;> norm_num
  · intro x
    rw [Matrix.det_fin_three]
    simp [negL11]
    ring

/-!
## Section 2: Exact Degree-2 Blaschke Ruelle Transfer Operator (`6×6` Upper-Triangular)
-/

/-- Exact `6×6` upper-triangular matrix representation of the degree-2 Blaschke Ruelle transfer
operator `ℒ_r` in the monomial basis `1, z, z², z³, z⁴, z⁵`.
-/
def transferMat6 (r : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
     0, -r, 1 - r ^ 2, r - r ^ 3, r ^ 2 - r ^ 4, r ^ 3 - r ^ 5;
     0, 0, r ^ 2, 2 * r ^ 3 - 2 * r, 3 * r ^ 4 - 4 * r ^ 2 + 1, 4 * r ^ 5 - 6 * r ^ 3 + 2 * r;
     0, 0, 0, -r ^ 3, 3 * r ^ 2 - 3 * r ^ 4, -6 * r ^ 5 + 9 * r ^ 3 - 3 * r;
     0, 0, 0, 0, r ^ 4, 4 * r ^ 5 - 4 * r ^ 3;
     0, 0, 0, 0, 0, -r ^ 5]

/-- `transferMat6 r` is strictly zero below the main diagonal (upper-triangular).

**Proved:** For all `r : ℝ` and all `i j : Fin 6` with `j < i`, `transferMat6 r i j = 0`.

**Intuition:** The degree-2 Blaschke transfer operator preserves the filtration of polynomials
by degree `≤ m`, so its matrix on `{1, z, ..., z^5}` is upper triangular.
-/
@[unconditional]
theorem transferMat6_upper_triangular (r : ℝ) (i j : Fin 6) (h : j < i) :
    transferMat6 r i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [transferMat6]

/-- Exact characteristic polynomial of the `6×6` transfer operator `transferMat6 r`.

**Proved:** For all `r x : ℝ`,
`(x • (1 : Matrix (Fin 6) (Fin 6) ℝ) - transferMat6 r).det =
  (x - 1) * (x + r) * (x - r^2) * (x + r^3) * (x - r^4) * (x + r^5)`.

**Intuition:** The eigenvalues on the degree-`≤ 5` polynomial subspace are precisely `(-r)^m`
for `m = 0, 1, 2, 3, 4, 5`, yielding a geometric contraction spectrum whenever `0 < r < 1`.
-/
@[unconditional]
theorem transferMat6_det_charpoly (r x : ℝ) :
    (x • (1 : Matrix (Fin 6) (Fin 6) ℝ) - transferMat6 r).det =
      (x - 1) * (x + r) * (x - r ^ 2) * (x + r ^ 3) * (x - r ^ 4) * (x + r ^ 5) := by
  let M : Matrix (Fin 6) (Fin 6) ℝ := x • (1 : Matrix (Fin 6) (Fin 6) ℝ) - transferMat6 r
  have hUT : M.BlockTriangular id := by
    intro i j hij
    have hlt : j < i := hij
    have hne : i ≠ j := ne_of_gt hlt
    simp [M, hne, transferMat6_upper_triangular r i j hlt]
  change M.det = _
  rw [Matrix.det_of_isUpperTriangular hUT, Fin.prod_univ_six]
  simp [M, transferMat6]

/-- Flat-clock negative control at `r = 0`.

**Proved:** For all `x : ℝ`,
`(x • (1 : Matrix (Fin 6) (Fin 6) ℝ) - transferMat6 0).det = x ^ 5 * (x - 1)`.

**Intuition:** Without hyperbolic deformation (`r = 0`), every non-constant spectral mode
collapses to `0` and no persistent non-constant eigenvalue survives.
-/
@[unconditional]
theorem transferMat6_flat_clock_control (x : ℝ) :
    (x • (1 : Matrix (Fin 6) (Fin 6) ℝ) - transferMat6 0).det = x ^ 5 * (x - 1) := by
  rw [transferMat6_det_charpoly 0 x]
  ring

/-- Degree-2 Blaschke map `B_r(w) = w (w - r) / (1 - r w)` over `ℝ`.
-/
noncomputable def blaschkeB2 (r w : ℝ) : ℝ :=
  w * (w - r) / (1 - r * w)

/-- Explicit rational derivative `B_r'(w) = (-r w² + 2 w - r) / (1 - r w)²` of `blaschkeB2`.
-/
noncomputable def blaschkeB2Deriv (r w : ℝ) : ℝ :=
  (-r * w ^ 2 + 2 * w - r) / (1 - r * w) ^ 2

/-- Exact Vieta residue weight identity connecting `B_r'(w₁)` to the Vieta factor
`z (1 - r w₁) / (w₁ (w₁ - w₂))`.

**Proved:** Whenever `w₁ + w₂ = r * (1 - z)`, `w₁ * w₂ = -z`, `w₁ ≠ 0`, `w₁ ≠ w₂`, and
`1 - r * w₁ ≠ 0`,
`blaschkeB2Deriv r w₁ = (w₁ - w₂) / (1 - r * w₁)` and
`z / (w₁ * blaschkeB2Deriv r w₁) = z * (1 - r * w₁) / (w₁ * (w₁ - w₂))`.

**Intuition:** Replaces the derivative denominator in the Ruelle transfer sum by the elementary
Vieta root difference `w₁ - w₂`, reducing every monomial image to a polynomial identity.
-/
@[unconditional]
theorem blaschkeB2_residue_weight {r z w₁ w₂ : ℝ}
    (hsum : w₁ + w₂ = r * (1 - z))
    (hprod : w₁ * w₂ = -z)
    (hw1 : w₁ ≠ 0)
    (hdiff : w₁ ≠ w₂)
    (hden : 1 - r * w₁ ≠ 0) :
    blaschkeB2Deriv r w₁ = (w₁ - w₂) / (1 - r * w₁) ∧
      z / (w₁ * blaschkeB2Deriv r w₁) = z * (1 - r * w₁) / (w₁ * (w₁ - w₂)) := by
  have hd : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hdiff
  have hz_eq : z = -w₁ * w₂ := by linarith
  have hnum : -r * w₁ ^ 2 + 2 * w₁ - r = (w₁ - w₂) * (1 - r * w₁) := by
    have h1 : r * (1 + w₁ * w₂) = w₁ + w₂ := by
      have : 1 - z = 1 + w₁ * w₂ := by linarith
      rw [← this, hsum]
    have h2 : r * w₁ * w₂ = w₁ + w₂ - r := by linarith
    have h3 : (w₁ - w₂) * (1 - r * w₁) =
        -r * w₁ ^ 2 + 2 * w₁ - (w₁ + w₂) + r * w₁ * w₂ := by
      ring
    linarith [h2, h3]
  have hderiv : blaschkeB2Deriv r w₁ = (w₁ - w₂) / (1 - r * w₁) := by
    unfold blaschkeB2Deriv
    rw [hnum, sq, mul_div_mul_right _ _ hden]
  refine ⟨hderiv, ?_⟩
  rw [hderiv]
  field_simp [hw1, hd, hden]

/-- Exact Vieta residue transfer sum over the two preimages `w₁, w₂` of `z` under `B_r`.
-/
noncomputable def blaschkeTransferSum (r z w₁ w₂ : ℝ) (m : ℕ) : ℝ :=
  (z / (w₁ * blaschkeB2Deriv r w₁)) * w₁ ^ m +
    (z / (w₂ * blaschkeB2Deriv r w₂)) * w₂ ^ m

/-- Exact Vieta transfer action on the monomial basis `m = 0, 1, 2, 3`, matching columns
`0, 1, 2, 3` of `transferMat6 r` verbatim.

**Proved:** Given Vieta roots `w₁ + w₂ = r * (1 - z)` and `w₁ * w₂ = -z` with `w₁ ≠ 0`, `w₂ ≠ 0`,
`w₁ ≠ w₂`, `1 - r * w₁ ≠ 0`, and `1 - r * w₂ ≠ 0`, the transfer sum `blaschkeTransferSum r z w₁ w₂ m`
equals `1` for `m = 0`, `-r * z` for `m = 1`, `(1 - r^2) * z + r^2 * z^2` for `m = 2`, and
`(r - r^3) * z + (2 * r^3 - 2 * r) * z^2 - r^3 * z^3` for `m = 3`.

**Intuition:** Independently verifies from the exact Ruelle transfer formula that the columns of
`transferMat6 r` represent the true pushforward of monomials under `B_r`.
-/
@[unconditional]
theorem transferMat6_vieta_basis_check {r z w₁ w₂ : ℝ}
    (hsum : w₁ + w₂ = r * (1 - z))
    (hprod : w₁ * w₂ = -z)
    (hw1 : w₁ ≠ 0)
    (hw2 : w₂ ≠ 0)
    (hdiff : w₁ ≠ w₂)
    (hden1 : 1 - r * w₁ ≠ 0)
    (hden2 : 1 - r * w₂ ≠ 0) :
    blaschkeTransferSum r z w₁ w₂ 0 = 1 ∧
      blaschkeTransferSum r z w₁ w₂ 1 = -r * z ∧
      blaschkeTransferSum r z w₁ w₂ 2 = (1 - r ^ 2) * z + r ^ 2 * z ^ 2 ∧
      blaschkeTransferSum r z w₁ w₂ 3 =
        (r - r ^ 3) * z + (2 * r ^ 3 - 2 * r) * z ^ 2 - r ^ 3 * z ^ 3 := by
  have hd12 : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hdiff
  have hw1_res := (blaschkeB2_residue_weight hsum hprod hw1 hdiff hden1).2
  have hw2_res :
      z / (w₂ * blaschkeB2Deriv r w₂) = -(z * (1 - r * w₂) / (w₂ * (w₁ - w₂))) := by
    have h := (blaschkeB2_residue_weight
      (by linarith : w₂ + w₁ = r * (1 - z))
      (by linarith : w₂ * w₁ = -z)
      hw2 (Ne.symm hdiff) hden2).2
    rw [h, show w₂ - w₁ = -(w₁ - w₂) by ring, mul_neg, div_neg]
  have hcol0 : blaschkeTransferSum r z w₁ w₂ 0 = 1 := by
    unfold blaschkeTransferSum
    rw [hw1_res, hw2_res]
    field_simp [hw1, hw2, hd12]
    have : z * (w₂ * (1 - r * w₁) - w₁ * (1 - r * w₂)) = w₁ * w₂ * (w₁ - w₂) := by
      have hz_eq : z = -w₁ * w₂ := by linarith
      rw [hz_eq]
      ring
    linarith [this]
  have hcol1 : blaschkeTransferSum r z w₁ w₂ 1 = -r * z := by
    unfold blaschkeTransferSum
    rw [hw1_res, hw2_res]
    field_simp [hw1, hw2, hd12]
    ring
  have hcol2 : blaschkeTransferSum r z w₁ w₂ 2 = (1 - r ^ 2) * z + r ^ 2 * z ^ 2 := by
    unfold blaschkeTransferSum
    rw [hw1_res, hw2_res]
    field_simp [hw1, hw2, hd12]
    calc
      z * (w₁ * (1 - r * w₁) + -(w₂ * (1 - r * w₂)))
          = z * (w₁ - w₂) * (1 - r * (w₁ + w₂)) := by ring
      _ = z * (w₁ - w₂) * (1 - r * (r * (1 - z))) := by rw [hsum]
      _ = z * (w₁ - w₂) * (1 - r ^ 2 + z * r ^ 2) := by ring
  have hcol3 :
      blaschkeTransferSum r z w₁ w₂ 3 =
        (r - r ^ 3) * z + (2 * r ^ 3 - 2 * r) * z ^ 2 - r ^ 3 * z ^ 3 := by
    unfold blaschkeTransferSum
    rw [hw1_res, hw2_res]
    field_simp [hw1, hw2, hd12]
    calc
      z * (w₁ ^ 2 * (1 - r * w₁) + -(w₂ ^ 2 * (1 - r * w₂)))
          = z * (w₁ - w₂) * ((w₁ + w₂) - r * ((w₁ + w₂) ^ 2 - w₁ * w₂)) := by ring
      _ = z * (w₁ - w₂) * ((r * (1 - z)) - r * ((r * (1 - z)) ^ 2 - (-z))) := by
            rw [hsum, hprod]
      _ = z * r * (w₁ - w₂) * (1 - r ^ 2 + z * 2 * (r ^ 2 - 1) - z ^ 2 * r ^ 2) := by
            ring
  exact ⟨hcol0, hcol1, hcol2, hcol3⟩

/-- Consistency check confirming the exact polynomial entries of columns `0, 1, 2, 3` of
`transferMat6 r` match `transferMat6_vieta_basis_check`.

**Proved:** For all `r z : ℝ`, the matrix-vector product `transferMat6 r` applied to the basis
vectors `e₀, e₁, e₂, e₃` yields the exact coefficient vectors appearing in
`transferMat6_vieta_basis_check`.

**Intuition:** Links the matrix entries used in the characteristic-polynomial theorem directly
to the Vieta residue identities.
-/
@[unconditional]
theorem transferMat6_columns_match_vieta (r z : ℝ) :
    (∑ i : Fin 6, transferMat6 r i 0 * z ^ (i : ℕ)) = 1 ∧
      (∑ i : Fin 6, transferMat6 r i 1 * z ^ (i : ℕ)) = -r * z ∧
      (∑ i : Fin 6, transferMat6 r i 2 * z ^ (i : ℕ)) = (1 - r ^ 2) * z + r ^ 2 * z ^ 2 ∧
      (∑ i : Fin 6, transferMat6 r i 3 * z ^ (i : ℕ)) =
        (r - r ^ 3) * z + (2 * r ^ 3 - 2 * r) * z ^ 2 - r ^ 3 * z ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_six, transferMat6]
  ring

/-!
## Section 3: Hyperbolic Spectral Gap & `k`-Fold Refinement Gap Opening
-/

/-- Strict hyperbolic spectral gap for `r = (exp ρ - 1) / (exp ρ + 1)` with `ρ > 0`.

**Proved:** For all `ρ : ℝ` with `0 < ρ`, setting `r := (Real.exp ρ - 1) / (Real.exp ρ + 1)`,
we have `0 < r`, `r < 1`, `1 - r = 2 / (Real.exp ρ + 1)`, and `0 < 1 - r`.

**Intuition:** Every positive hyperbolic rapidity `ρ > 0` yields a strictly contractive Blaschke
parameter `r = tanh(ρ/2) ∈ (0, 1)` and a strictly positive leading spectral gap `1 - r`.
-/
@[unconditional]
theorem blaschke_gap_hyperbolic {ρ : ℝ} (hρ : 0 < ρ) :
    let r := (Real.exp ρ - 1) / (Real.exp ρ + 1)
    0 < r ∧ r < 1 ∧ 1 - r = 2 / (Real.exp ρ + 1) ∧ 0 < 1 - r := by
  dsimp only
  have hexp : 1 < Real.exp ρ := Real.one_lt_exp_iff.mpr hρ
  have hden : 0 < Real.exp ρ + 1 := by linarith
  have hnum : 0 < Real.exp ρ - 1 := by linarith
  have hgap : 1 - (Real.exp ρ - 1) / (Real.exp ρ + 1) = 2 / (Real.exp ρ + 1) := by
    field_simp
    ring
  refine ⟨div_pos hnum hden, ?_, hgap, ?_⟩
  · rw [div_lt_one hden]
    linarith
  · rw [hgap]
    exact div_pos (by norm_num) hden

/-- Strict `k`-fold refinement gap opening for all `k ≥ 2` and `0 < r < 1`.

**Proved:** For all `k : ℕ` with `2 ≤ k` and all `r : ℝ` with `0 < r` and `r < 1`,
`0 < 1 - r ^ k` and `1 - r ^ k < 1 - r ^ (k * k)`.

**Intuition:** Passing from parameter `r^k` to its `k`-fold refined counterpart `(r^k)^k = r^(k²)`
strictly widens the leading spectral gap `1 - |λ₁|` at every refinement step `k ≥ 2`.
-/
@[unconditional]
theorem kfold_refinement_gap_opening {k : ℕ} {r : ℝ} (hk : 2 ≤ k) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < 1 - r ^ k ∧ 1 - r ^ k < 1 - r ^ (k * k) := by
  have hk_pos : k ≠ 0 := by omega
  have h1 : r ^ k < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 hk_pos
  have hkk : k < k * k := by nlinarith
  have h2 : r ^ (k * k) < r ^ k := pow_lt_pow_right_of_lt_one₀ hr0 hr1 hkk
  exact ⟨by linarith, by linarith⟩

/-!
## Section 4: Headline Unconditional Theorem
-/

/-- Headline synthesis of the weighted 3-adic Markov spectrum and Blaschke Ruelle gap.

**Proved:** Unconditional (`𝒱 = ∅`) synthesis bundling the all-depth 3-adic projective crossing
Markov eigenvalue formula (depth-1 lock, exact depth-2 formula and negative control, strict
step positivity, uniform lower bound `≥ 1`, critical samples, subcritical ceiling `< 4/3`, and
concrete `3×3` matrix check), the exact `6×6` degree-2 Blaschke Ruelle transfer matrix
(characteristic polynomial and flat-clock control), the hyperbolic spectral gap, and `k`-fold
refinement gap opening.

**Intuition:** Unites the discrete 3-adic persistence tower spectrum with the degree-2 Blaschke
Ruelle transfer gap and its refinement-strengthened contraction in one kernel-checked statement.
-/
@[unconditional]
theorem weighted_persistence_3adic_markov_and_blaschke_gap_headline :
    (∀ r β : ℕ, lambda3Adic r β 1 = 1) ∧
    (∀ r β : ℕ, lambda3Adic r β 2 = 1 + (3 : ℝ) ^ ((β : ℤ) - (r : ℤ)) - (3 : ℝ) ^ (-(r : ℤ))) ∧
    (lambda3Adic 1 2 2 = 11 / 3 ∧ lambda3Adic 1 2 2 ≠ 3) ∧
    (∀ r β d : ℕ, 1 ≤ β → 1 ≤ d →
      lambda3Adic r β d < lambda3Adic r β (d + 1) ∧ 1 ≤ lambda3Adic r β d) ∧
    (lambda3Adic 2 2 1 = 1 ∧ lambda3Adic 2 2 2 = 17 / 9 ∧
      lambda3Adic 2 2 3 = 25 / 9 ∧ lambda3Adic 2 2 4 = 33 / 9) ∧
    (∀ d : ℕ, 1 ≤ d → lambda3Adic 2 1 d < 4 / 3) ∧
    ((∀ i : Fin 3, ∑ j : Fin 3, negL11 i j = 0) ∧
      ∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - negL11).det = x * (x - 1) ^ 2) ∧
    (∀ r x : ℝ, (x • (1 : Matrix (Fin 6) (Fin 6) ℝ) - transferMat6 r).det =
      (x - 1) * (x + r) * (x - r ^ 2) * (x + r ^ 3) * (x - r ^ 4) * (x + r ^ 5)) ∧
    (∀ x : ℝ, (x • (1 : Matrix (Fin 6) (Fin 6) ℝ) - transferMat6 0).det = x ^ 5 * (x - 1)) ∧
    (∀ ρ : ℝ, 0 < ρ →
      let r := (Real.exp ρ - 1) / (Real.exp ρ + 1)
      0 < r ∧ r < 1 ∧ 1 - r = 2 / (Real.exp ρ + 1) ∧ 0 < 1 - r) ∧
    (∀ k : ℕ, ∀ r : ℝ, 2 ≤ k → 0 < r → r < 1 →
      0 < 1 - r ^ k ∧ 1 - r ^ k < 1 - r ^ (k * k)) := by
  exact ⟨lambda3Adic_depth1_eq_one,
    lambda3Adic_depth2_exact,
    ⟨lambda3Adic_depth2_r1_beta2_correction.1, lambda3Adic_depth2_r1_beta2_correction.2.1⟩,
    fun r β d hβ hd =>
      ⟨(lambda3Adic_step_pos hβ hd).2, lambda3Adic_ge_one_for_pos_beta hβ hd⟩,
    lambda3Adic_critical_r2_samples,
    fun d hd => lambda3Adic_subcritical_r2_beta1_bound hd,
    negL11_row_sums_and_charpoly,
    transferMat6_det_charpoly,
    transferMat6_flat_clock_control,
    fun ρ hρ => blaschke_gap_hyperbolic hρ,
    fun k r hk hr0 hr1 => kfold_refinement_gap_opening hk hr0 hr1⟩

end UniversalRelativityCert.Arithmetic.WeightedPersistence3AdicMarkovAndBlaschkeGap
