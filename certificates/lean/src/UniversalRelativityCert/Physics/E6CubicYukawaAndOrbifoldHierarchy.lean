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
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

set_option autoImplicit false

/-!
# `E₆` `27³` Cubic Yukawa Selection & Orbifold-Point `τ = ω + δ` Hierarchy

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the exact algebraic core of
`E₆` `27³` cubic Yukawa selection and the orbifold-point `τ = ω + δ` hierarchy mechanism:
1. **`E₆` `27³` cubic selection:** Under `SO(10) × U(1)_ψ`, `27 = 16₁ ⊕ 10_{-2} ⊕ 1₄` has
   dimension `27`, `tr(Q_ψ) = 0`, `tr(Q_ψ²) = 72`, `tr(Q_ψ³) = 0`, zero mixed `SO(10)² U(1)_ψ`
   anomaly, and exactly `2` allowed (`16·16·10`, `10·10·1`) and `8` forbidden unordered cubic
   triples (out of `10`). Under `SU(5) × U(1)_χ × U(1)_ψ`, verifies `tr(Q_χ) = tr(Q_ψ) =
   tr(Q_χ Q_ψ) = 0`, `tr(Q_χ²) = 120`, `tr(Q_χ²) / tr(Q_ψ²) = 5/3`, and classifies all `56`
   unordered cubic triples into exactly `4` allowed (`10·10·5`, `10·5̄·5̄`, `5̄·1_{ν^c}·5`,
   `5·5̄·1_S`) and `52` forbidden, with all four `1·1·1` singlet triples forbidden.
2. **General skew-symmetric `ε_{ijk}` Yukawa no-go:** Over any commutative ring `R`,
   `skewMat a b c` satisfies `Aᵀ = -A`, `det A = 0`, `A *ᵥ ![c, -b, a] = 0`, and
   `charpoly(A) = X * (X² + C (a² + b² + c²))`. Over any commutative `StarRing` (and explicitly
   over `ℂ`), `Aᴴ * A = s • 1 - vecMulVec w (star w)` and `charpoly(Aᴴ * A) = X * (X - C s)²`
   with `s = |a|² + |b|² + |c|²`, forcing singular values `(σ, σ, 0)` for all complex phases.
   Contrasted with `diagonal ![2, 3, 6]`, which has squared singular values `(4, 9, 36)`.
3. **`Γ(3) ≅ A₄` `ST`-eigenbasis algebra & orbifold hierarchy scaling:** With `ω = ⟨-1/2, √3/2⟩`,
   proves the `A₄` presentation `S² = T³ = (ST)³ = 1`, unitary diagonalization
   `Uᴴ * rhoST * U = diag(ω², ω, 1)`, eigenvector ratios `Y₁ = ω Y₀`, `Y₂ = -(1/2) ω² Y₀`
   (0-indexed for `(Y₁, Y₂, Y₃)`), exact covariance `Y₁'² + 2 Y₀' Y₂' = ω (Y₁² + 2 Y₀ Y₂)`
   (hence iff vanishing), the Cayley-disk coefficient relation `a₂ = -a₁² / (2 a₀)` in `ℂ⟦X⟧`,
   the `E₄` eigenbasis formula `E₄(U Y') = Y₂'² + 2 Y₀' Y₁'`, the orbifold identities `E₄ = 0`
   and `E₆ = (27/8) Y₀³` at the `rhoST`-eigenvector, the exact `(1, |c₁|²|δ|², |c₂|²|δ|⁴)` Gram
   spectrum of `diag(1, c₁ δ, c₂ δ²)`, and the explicit bracket `1 / (c₂ δ²) > 10⁵` at
   `c₁ = 3/2, c₂ = 11/10, δ = 3/1000` with `√3 / 2 + 3 / 1000 < 1`.
4. **Jarlskog CP invariant theorems:** Defines `jarlskogInv Hu Hd := Im(det(Hu * Hd - Hd * Hu))`.
   Proves that Hermitian commutators have purely imaginary determinant, that any real symmetric
   pair gives `J_inv = 0`, that shared-spurion Yukawas `M_q = C_q * D` give `J_inv = 0` for ALL
   real `C_u, C_d` and ALL complex diagonal `D` under BOTH `H_q = M_q * M_qᴴ` and
   `H_q = M_qᴴ * M_q` (via exact polar factorization `D = |D| * P`), that real `A₄` triplet
   couplings give `J_inv = 0`, and exhibits a constrained complex `A₄` triplet witness
   `(1, 1 + i, -i)` (satisfying `y₁² + 2 y₀ y₂ = 0`) with `du = (1, 2, 5)`, `dd = (3, 1, 7)`
   giving `J_inv = -109549440 ≠ 0`.
5. **Master headline:** `e6_cubic_yukawa_and_orbifold_hierarchy_headline`.

**Intuition:** Isolates the exact algebraic mechanisms selecting the `E₆` `27³` Yukawa
couplings, forbidding non-degenerate masses from purely skew `ε_{ijk}` contractions, forcing
the `1 : |δ| : |δ|²` hierarchy around `τ = ω`, and distinguishing factorized CP cancellation
from genuine modular-triplet CP violation.

* **Inputs:** The proofs use algebra over `ℤ`, `ℚ`, `ℝ`, `ℂ`, `ℂ⟦X⟧` and general commutative rings
  with or without involution.
* **Scope:** Covers the exact algebraic selection, skew no-go, `Γ(3)` `ST`-eigenbasis
  constraint, `1 : |δ| : |δ|²` hierarchy scaling, and Jarlskog CP theorems unconditionally.
  For shared-spurion `M_qᴴ M_q`, unitary conjugation
  uses the polar factor `P` (not `D` itself) when `|d_i| ≠ 1`; this module proves the exact
  vanishing `J_inv = 0` unconditionally via `D = |D| * P`.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from standard
  Lean kernel foundations. The model specifies the `E₆` cubic `27³`, level `Γ(3)`, a small
  displacement `|δ| ≈ 3 × 10⁻³` and CP-breaking phases.
-/

namespace UniversalRelativityCert.Physics.E6CubicYukawaAndOrbifoldHierarchy

open scoped BigOperators Matrix
open Matrix Polynomial

/-!
## Section 1: `E₆` `27³` Cubic Selection (`SO(10) × U(1)_ψ` & `SU(5) × U(1)_χ × U(1)_ψ`)
-/

-- Irrep record for `27 = 16₁ ⊕ 10_{-2} ⊕ 1₄` under `SO(10) × U(1)_ψ`.
structure SO10Piece where
  dim : ℤ
  qPsi : ℤ
  dynkinT : ℤ

-- The three `SO(10) × U(1)_ψ` pieces of the `E₆` fundamental `27`.
def so10Pieces : Fin 3 → SO10Piece
  | 0 => ⟨16, 1, 2⟩
  | 1 => ⟨10, -2, 1⟩
  | 2 => ⟨1, 4, 0⟩

-- Unordered cubic triples `(i, j, k)` with `i ≤ j ≤ k` from `Fin 3`.
def so10CubicTriples : Finset (Fin 3 × Fin 3 × Fin 3) :=
  Finset.univ.filter fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2

-- `U(1)_ψ` neutrality test for a cubic triple in `27³`.
def so10Allowed (t : Fin 3 × Fin 3 × Fin 3) : Bool :=
  (so10Pieces t.1).qPsi + (so10Pieces t.2.1).qPsi + (so10Pieces t.2.2).qPsi == 0

/--
**Proved:** For `27 = 16₁ ⊕ 10_{-2} ⊕ 1₄`, `∑ dim = 27`, `tr(Q_ψ) = 0`, `tr(Q_ψ²) = 72`,
`tr(Q_ψ³) = 0`, and the mixed `SO(10)² U(1)_ψ` anomaly `∑ T_i Q_ψ = 0`.

**Intuition:** Confirms exact `U(1)_ψ` tracelessness and anomaly cancellation on a single `27`.
-/
@[unconditional]
theorem so10_dim_and_anomalies :
    (∑ i : Fin 3, (so10Pieces i).dim) = 27 ∧
    (∑ i : Fin 3, (so10Pieces i).dim * (so10Pieces i).qPsi) = 0 ∧
    (∑ i : Fin 3, (so10Pieces i).dim * (so10Pieces i).qPsi ^ 2) = 72 ∧
    (∑ i : Fin 3, (so10Pieces i).dim * (so10Pieces i).qPsi ^ 3) = 0 ∧
    (∑ i : Fin 3, (so10Pieces i).dynkinT * (so10Pieces i).qPsi) = 0 := by decide

/--
**Proved:** Replacing the singlet `1₄` charge `+4` by `+3` makes
`16 * 1 + 10 * (-2) + 1 * 3 ≠ 0`.

**Intuition:** Negative control confirming that `tr(Q_ψ) = 0` rigidly fixes the singlet charge.
-/
@[unconditional]
theorem so10_qpsi_shift_control : (16 : ℤ) * 1 + 10 * (-2) + 1 * 3 ≠ 0 := by norm_num

/--
**Proved:** Among all `10` unordered cubic triples of `{16₁, 10_{-2}, 1₄}`, exactly `2` are
`U(1)_ψ`-neutral—`(0, 0, 1)` (`16·16·10`) and `(1, 1, 2)` (`10·10·1`)—and `8` are forbidden.

**Intuition:** Selects only the fermion Yukawa `16·16·10` and Higgs-singlet coupling `10·10·1`.
-/
@[unconditional]
theorem so10_cubic_classification :
    so10CubicTriples.card = 10 ∧
    (so10CubicTriples.filter fun t => so10Allowed t = true).card = 2 ∧
    (so10CubicTriples.filter fun t => so10Allowed t = false).card = 8 ∧
    (so10CubicTriples.filter fun t => so10Allowed t = true) = {(0, 0, 1), (1, 1, 2)} := by decide

-- Irrep record for `27` decomposed under `SU(5) × U(1)_χ × U(1)_ψ`.
structure SU5Piece where
  dim : ℤ
  nality : ℤ
  qChi : ℤ
  qPsi : ℤ

-- Six `SU(5) × U(1)_χ × U(1)_ψ` irreps inside `27`:
-- `0 = 10_(16)`, `1 = 5̄_(16)`, `2 = 1_{ν^c}`, `3 = 5_(10)`, `4 = 5̄_(10)`, `5 = 1_S`.
def su5Pieces : Fin 6 → SU5Piece
  | 0 => ⟨10, 2, -1, 1⟩ | 1 => ⟨5, 4, 3, 1⟩ | 2 => ⟨1, 0, -5, 1⟩
  | 3 => ⟨5, 1, 2, -2⟩ | 4 => ⟨5, 4, -2, -2⟩ | 5 => ⟨1, 0, 0, 4⟩

-- Ordered list of all `56` unordered cubic triples `(i, j, k)` with `i ≤ j ≤ k` in `Fin 6`.
def su5CubicList : List (Fin 6 × Fin 6 × Fin 6) :=
  (List.finRange 6).flatMap fun i =>
    (List.finRange 6).flatMap fun j =>
      (List.finRange 6).filterMap fun k =>
        if i ≤ j ∧ j ≤ k then some (i, j, k) else none

-- Unordered cubic triples `(i, j, k)` with `i ≤ j ≤ k` from `Fin 6` as a `Finset`.
def su5CubicTriples : Finset (Fin 6 × Fin 6 × Fin 6) := su5CubicList.toFinset

-- `SU(5)` `ℤ₅`-center plus `U(1)_χ × U(1)_ψ` neutrality test for a cubic triple.
def su5Allowed (t : Fin 6 × Fin 6 × Fin 6) : Bool :=
  (((su5Pieces t.1).nality + (su5Pieces t.2.1).nality + (su5Pieces t.2.2).nality) % 5 == 0) &&
  ((su5Pieces t.1).qChi + (su5Pieces t.2.1).qChi + (su5Pieces t.2.2).qChi == 0) &&
  ((su5Pieces t.1).qPsi + (su5Pieces t.2.1).qPsi + (su5Pieces t.2.2).qPsi == 0)

-- Exact completeness: `su5CubicTriples` contains precisely all `(i, j, k)` with `i ≤ j ≤ k`.
lemma mem_su5CubicTriples (t : Fin 6 × Fin 6 × Fin 6) :
    t ∈ su5CubicTriples ↔ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 := by
  simp only [su5CubicTriples, List.mem_toFinset, su5CubicList, List.mem_flatMap,
    List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, k, h⟩
    split_ifs at h with hle
    · simp only [Option.some.injEq] at h; subst h; exact hle
  · intro hle
    exact ⟨t.1, t.2.1, t.2.2, by simp [hle]⟩

/--
**Proved:** Under `SU(5) × U(1)_χ × U(1)_ψ`, the `27` satisfies `∑ dim = 27`,
`tr(Q_χ) = tr(Q_ψ) = tr(Q_χ Q_ψ) = 0`, `tr(Q_χ²) = 120`, `tr(Q_ψ²) = 72`, and
`tr(Q_χ²) / tr(Q_ψ²) = 5/3`.

**Intuition:** Establishes orthogonality and canonical GUT normalization ratio `5/3` between
`U(1)_χ` and `U(1)_ψ`.
-/
@[unconditional]
theorem su5_dim_traces_and_norm_ratio :
    (∑ i : Fin 6, (su5Pieces i).dim) = 27 ∧
    (∑ i : Fin 6, (su5Pieces i).dim * (su5Pieces i).qChi) = 0 ∧
    (∑ i : Fin 6, (su5Pieces i).dim * (su5Pieces i).qPsi) = 0 ∧
    (∑ i : Fin 6, (su5Pieces i).dim * (su5Pieces i).qChi * (su5Pieces i).qPsi) = 0 ∧
    (∑ i : Fin 6, (su5Pieces i).dim * (su5Pieces i).qChi ^ 2) = 120 ∧
    (∑ i : Fin 6, (su5Pieces i).dim * (su5Pieces i).qPsi ^ 2) = 72 ∧
    ((120 : ℚ) / 72 = 5 / 3) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩

/--
**Proved:** Among all `56` unordered cubic triples of the six `SU(5) × U(1)_χ × U(1)_ψ`
pieces of `27`, exactly `4` are allowed—`{(0,0,3), (0,1,4), (1,2,3), (3,4,5)}`, corresponding
to `10·10·5`, `10·5̄·5̄`, `5̄·1_{ν^c}·5`, and `5·5̄·1_S`—and `52` are forbidden. All four singlet
triples `1·1·1` (indices in `{2, 5}`) are forbidden.

**Intuition:** Shows `27³` supplies Dirac Yukawas and `5·5̄·1_S` while forbidding all
renormalizable singlet cubic self-couplings and Majorana mass terms.
-/
@[unconditional]
theorem su5_cubic_classification :
    su5CubicTriples.card = 56 ∧
    (su5CubicTriples.filter fun t => su5Allowed t = true).card = 4 ∧
    (su5CubicTriples.filter fun t => su5Allowed t = false).card = 52 ∧
    (su5CubicTriples.filter fun t => su5Allowed t = true) =
      {(0, 0, 3), (0, 1, 4), (1, 2, 3), (3, 4, 5)} ∧
    (∀ t ∈ su5CubicTriples,
      (t.1 = 2 ∨ t.1 = 5) → (t.2.1 = 2 ∨ t.2.1 = 5) → (t.2.2 = 2 ∨ t.2.2 = 5) →
      su5Allowed t = false) := by
  have hnodup : su5CubicList.Nodup := by decide
  have hcard : su5CubicTriples.card = 56 := by
    rw [su5CubicTriples, List.toFinset_card_of_nodup hnodup]; decide
  have hfilt : su5CubicList.filter su5Allowed = [(0, 0, 3), (0, 1, 4), (1, 2, 3), (3, 4, 5)] := by
    decide
  have hset : (su5CubicTriples.filter fun t => su5Allowed t = true) =
      {(0, 0, 3), (0, 1, 4), (1, 2, 3), (3, 4, 5)} := by
    ext t
    simp only [su5CubicTriples, Finset.mem_filter, List.mem_toFinset, ← List.mem_filter, hfilt,
      List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
  have htrue : (su5CubicTriples.filter fun t => su5Allowed t = true).card = 4 := by
    rw [hset]; decide
  have hfalse : (su5CubicTriples.filter fun t => su5Allowed t = false).card = 52 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := su5CubicTriples)
      (p := fun t => su5Allowed t = true)
    have hneg : (su5CubicTriples.filter fun t => ¬ su5Allowed t = true) =
        su5CubicTriples.filter fun t => su5Allowed t = false := by
      ext t; simp
    rw [hneg, htrue, hcard] at hsum; omega
  have hsing : ∀ t ∈ su5CubicTriples,
      (t.1 = 2 ∨ t.1 = 5) → (t.2.1 = 2 ∨ t.2.1 = 5) → (t.2.2 = 2 ∨ t.2.2 = 5) →
      su5Allowed t = false := by
    rintro ⟨a, b, c⟩ _ ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide
  exact ⟨hcard, htrue, hfalse, hset, hsing⟩

/-!
## Section 2: General Complex Skew-Symmetric `ε_{ijk}` Yukawa No-Go
-/

-- Generic `3 × 3` skew-symmetric matrix parameterized by `(a, b, c)`.
def skewMat {R : Type*} [Ring R] (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun
    | 0, 0 => 0 | 0, 1 => a | 0, 2 => b
    | 1, 0 => -a | 1, 1 => 0 | 1, 2 => c
    | 2, 0 => -b | 2, 1 => -c | 2, 2 => 0

-- Canonical null vector `w = (c, -b, a)` of `skewMat a b c`.
def skewNullVec {R : Type*} [Ring R] (a b c : R) : Fin 3 → R
  | 0 => c | 1 => -b | 2 => a

/--
**Proved:** Over any commutative ring `R`, `skewMat a b c` is skew-symmetric (`Aᵀ = -A`),
singular (`det A = 0`), annihilates `w = (c, -b, a)`, and has characteristic polynomial
`X * (X² + C (a² + b² + c²))`.

**Intuition:** Every antisymmetric `ε_{ijk}` flavour contraction has a forced massless mode
and a degenerate pair of opposite eigenvalues.
-/
@[unconditional]
theorem skewMat_algebraic_nogo {R : Type*} [CommRing R] (a b c : R) :
    (skewMat a b c)ᵀ = -skewMat a b c ∧
    (skewMat a b c).det = 0 ∧
    (skewMat a b c).mulVec (skewNullVec a b c) = 0 ∧
    (skewMat a b c).charpoly = X * (X ^ 2 + C (a ^ 2 + b ^ 2 + c ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [skewMat]
  · rw [Matrix.det_fin_three]; simp [skewMat]; ring
  · ext i; fin_cases i <;>
      simp [skewMat, skewNullVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.charmatrix, skewMat, Fin.isValue, map_add, map_pow, map_neg]; ring

/--
**Proved:** Over any commutative ring `R` with `StarRing R`, with
`s := star a * a + star b * b + star c * c` and `w := skewNullVec a b c`, the Gram matrix
satisfies `Aᴴ * A = s • 1 - vecMulVec w (star w)` and has characteristic polynomial
`X * (X - C s)²`.

**Intuition:** Arbitrary complex phases cannot lift the rank-2 degeneracy of an antisymmetric
`3 × 3` Yukawa matrix: its singular-value spectrum is unconditionally `(σ, σ, 0)`.
-/
@[unconditional]
theorem skewMat_conjTranspose_mul_and_charpoly {R : Type*} [CommRing R] [StarRing R] (a b c : R) :
    let s := star a * a + star b * b + star c * c
    let w := skewNullVec a b c
    (skewMat a b c)ᴴ * skewMat a b c =
      s • (1 : Matrix (Fin 3) (Fin 3) R) - Matrix.vecMulVec w (star w) ∧
    ((skewMat a b c)ᴴ * skewMat a b c).charpoly = X * (X - C s) ^ 2 := by
  dsimp only
  let G : Matrix (Fin 3) (Fin 3) R := Matrix.of fun
    | 0, 0 => star a * a + star b * b | 0, 1 => c * star b | 0, 2 => -(c * star a)
    | 1, 0 => b * star c | 1, 1 => star a * a + star c * c | 1, 2 => b * star a
    | 2, 0 => -(a * star c) | 2, 1 => a * star b | 2, 2 => star b * b + star c * c
  have hG : (skewMat a b c)ᴴ * skewMat a b c = G := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      skewMat, G, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.isValue] <;>
      simp only [star_zero, star_neg, mul_zero, zero_mul, neg_mul, mul_neg, neg_neg,
        add_zero, zero_add] <;>
      ring
  have hgram :
      (skewMat a b c)ᴴ * skewMat a b c =
        (star a * a + star b * b + star c * c) • (1 : Matrix (Fin 3) (Fin 3) R) -
          Matrix.vecMulVec (skewNullVec a b c) (star (skewNullVec a b c)) := by
    rw [hG]; ext i j
    simp only [G, skewNullVec, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  refine ⟨hgram, ?_⟩
  rw [hG, Matrix.charpoly, Matrix.det_fin_three]
  have hent (i j : Fin 3) : (Matrix.charmatrix G) i j =
      if i = j then X - C (G i j) else -C (G i j) := by
    by_cases hij : i = j <;> simp [hij, Matrix.charmatrix]
  simp only [hent, Fin.isValue, Fin.reduceEq, ↓reduceIte, G, Matrix.of_apply,
    map_add, map_mul, map_neg]
  ring

/--
**Proved:** Over `ℂ`, for any `(a, b, c) ∈ ℂ³`, setting
`s := Complex.normSq a + Complex.normSq b + Complex.normSq c`, the Gram matrix of
`skewMat a b c` has characteristic polynomial `X * (X - C (s : ℂ))²`, and `0 < s` whenever
`(a, b, c) ≠ (0, 0, 0)`.

**Intuition:** Any nonzero complex `3 × 3` skew Yukawa matrix has strictly one zero singular
value and two equal strictly positive singular values.
-/
@[unconditional]
theorem skewMat_complex_spectrum (a b c : ℂ) :
    let s : ℝ := Complex.normSq a + Complex.normSq b + Complex.normSq c
    ((skewMat a b c)ᴴ * skewMat a b c).charpoly = X * (X - C (s : ℂ)) ^ 2 ∧
    ((a, b, c) ≠ (0, 0, 0) → 0 < s) := by
  dsimp only
  have hnorm (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  refine ⟨by rw [(skewMat_conjTranspose_mul_and_charpoly a b c).2, hnorm, hnorm, hnorm]
             simp only [Complex.ofReal_add], ?_⟩
  intro hne
  by_contra hle; push Not at hle
  have ha0 := Complex.normSq_nonneg a
  have hb0 := Complex.normSq_nonneg b
  have hc0 := Complex.normSq_nonneg c
  exact hne (by
    simp [Complex.normSq_eq_zero.mp (by linarith : Complex.normSq a = 0),
          Complex.normSq_eq_zero.mp (by linarith : Complex.normSq b = 0),
          Complex.normSq_eq_zero.mp (by linarith : Complex.normSq c = 0)])

-- Non-degenerate symmetric control matrix `diag(2, 3, 6)`.
def symControl : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(2 : ℂ), 3, 6]

/--
**Proved:** Specializing `skewMat` to `(2, 3, 6)` yields Gram characteristic polynomial
`X * (X - 49)²` (singular values `(7, 7, 0)`), whereas `symControl = diag(2, 3, 6)` yields
`(X - 4) * (X - 9) * (X - 36)` with three distinct squared singular values `(4, 9, 36)`.

**Intuition:** Negative control separating antisymmetric rank-2 degeneracy from a generic
non-degenerate symmetric Yukawa texture.
-/
@[unconditional]
theorem skewMat_236_vs_sym_control :
    ((skewMat (2 : ℂ) 3 6)ᴴ * skewMat (2 : ℂ) 3 6).charpoly = X * (X - C (49 : ℂ)) ^ 2 ∧
    (symControlᴴ * symControl).charpoly =
      (X - C (4 : ℂ)) * (X - C (9 : ℂ)) * (X - C (36 : ℂ)) ∧
    ((4 : ℝ) ≠ 9 ∧ (4 : ℝ) ≠ 36 ∧ (9 : ℝ) ≠ 36) := by
  refine ⟨?_, ?_, by norm_num⟩
  · have h := (skewMat_conjTranspose_mul_and_charpoly (2 : ℂ) 3 6).2
    rw [h]
    have h49 : star (2 : ℂ) * 2 + star (3 : ℂ) * 3 + star (6 : ℂ) * 6 = (49 : ℂ) := by
      simp; norm_num
    rw [h49]
  · rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [symControl, Matrix.charmatrix, Fin.isValue, map_ofNat]; ring

/-!
## Section 3: Exact `Γ(3) ≅ A₄` `ST`-Eigenbasis Algebra & Orbifold Hierarchy Scaling
-/

-- The primitive cube root of unity `ω = -1/2 + i √3 / 2`.
noncomputable def omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma omega_sq : omega ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  rw [sq]; apply Complex.ext
  · simp [omega, Complex.mul_re]; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp [omega, Complex.mul_im]; ring

lemma one_add_omega_add_omega_sq : 1 + omega + omega ^ 2 = 0 := by
  rw [omega_sq]; apply Complex.ext
  · simp [omega]; norm_num
  · simp [omega]

lemma omega_cube : omega ^ 3 = 1 := by
  have h : omega ^ 3 - 1 = (omega - 1) * (1 + omega + omega ^ 2) := by ring
  rw [one_add_omega_add_omega_sq, mul_zero] at h; exact sub_eq_zero.mp h

private lemma omega_pow_four : omega ^ 4 = omega := by
  calc omega ^ 4 = omega ^ 3 * omega := by ring
    _ = omega := by rw [omega_cube, one_mul]

private lemma omega_pow_five : omega ^ 5 = omega ^ 2 := by
  calc omega ^ 5 = omega ^ 3 * omega ^ 2 := by ring
    _ = omega ^ 2 := by rw [omega_cube, one_mul]

private lemma omega_pow_six : omega ^ 6 = 1 := by
  calc omega ^ 6 = (omega ^ 3) ^ 2 := by ring
    _ = 1 := by rw [omega_cube]; norm_num

lemma star_omega : star omega = omega ^ 2 := by
  rw [omega_sq]; apply Complex.ext <;> simp [omega]

lemma star_omega_sq : star (omega ^ 2) = omega := by rw [← star_omega, star_star]

private lemma conj_omega : starRingEnd ℂ omega = omega ^ 2 := by
  simpa [Complex.star_def] using star_omega

private lemma conj_omega_sq : starRingEnd ℂ (omega ^ 2) = omega := by
  simpa [Complex.star_def] using star_omega_sq

lemma omega_ne_zero : omega ≠ 0 := fun h => by
  have : omega.re = 0 := by simp [h]
  simp [omega] at this

-- Standard `A₄` triplet representation of `S`.
noncomputable def rhoS : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = j then (-1 / 3 : ℂ) else (2 / 3 : ℂ)

-- Standard `A₄` triplet representation of `T`.
noncomputable def rhoT : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, omega, omega ^ 2]

-- Standard `A₄` triplet representation of `ST`.
noncomputable def rhoST : Matrix (Fin 3) (Fin 3) ℂ := rhoS * rhoT

-- Exact unitary matrix diagonalizing `rhoST`: columns `(2/3)(1, ω, -ω²/2)`,
-- `(2/3)(1, -ω/2, ω²)`, `(2/3)(-1/2, ω, ω²)`.
noncomputable def uST : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun
    | 0, 0 => 2 / 3 | 0, 1 => 2 / 3 | 0, 2 => -1 / 3
    | 1, 0 => (2 / 3) * omega | 1, 1 => (-1 / 3) * omega | 1, 2 => (2 / 3) * omega
    | 2, 0 => (-1 / 3) * omega ^ 2 | 2, 1 => (2 / 3) * omega ^ 2 | 2, 2 => (2 / 3) * omega ^ 2

/--
**Proved:** The triplet matrices satisfy the `A₄` presentation `rhoS² = 1`, `rhoT³ = 1`,
`rhoST³ = 1`.

**Intuition:** Verifies the exact finite modular group `Γ(3) ≅ A₄` triplet action on `ℂ³`.
-/
@[unconditional]
theorem a4_presentation : rhoS ^ 2 = 1 ∧ rhoT ^ 3 = 1 ∧ rhoST ^ 3 = 1 := by
  have hS : rhoS ^ 2 = 1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoS, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hT : rhoT ^ 3 = 1 := by
    rw [pow_succ, pow_succ, pow_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoT, Matrix.mul_apply, Matrix.diagonal_apply]
    · calc omega * omega * omega = omega ^ 3 := by ring
        _ = 1 := omega_cube
    · rw [show omega ^ 2 * omega ^ 2 * omega ^ 2 = omega ^ 6 by ring, omega_pow_six]
  have hw2 : omega ^ 2 = -1 - omega := by linear_combination one_add_omega_add_omega_sq
  have hST : rhoST ^ 3 = 1 := by
    rw [pow_succ, pow_succ, pow_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoST, rhoS, rhoT, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three] <;>
      ring_nf <;>
      simp only [omega_pow_six, omega_pow_five, omega_pow_four, omega_cube, hw2] <;>
      ring
  exact ⟨hS, hT, hST⟩

/--
**Proved:** The matrix `uST` is unitary (`uSTᴴ * uST = 1`, `uST * uSTᴴ = 1`) and diagonalizes
`rhoST` as `uSTᴴ * rhoST * uST = diag(ω², ω, 1)`.

**Intuition:** Separates the modular-triplet components into distinct `ℤ₃` eigenspaces under
the orbifold stabilizer `ST` fixing `τ = ω`.
-/
@[unconditional]
theorem uST_unitary_and_diag_rhoST :
    uSTᴴ * uST = 1 ∧ uST * uSTᴴ = 1 ∧
    uSTᴴ * rhoST * uST = Matrix.diagonal ![omega ^ 2, omega, 1] := by
  have hw2 : omega ^ 2 = -1 - omega := by linear_combination one_add_omega_add_omega_sq
  have h1 : uSTᴴ * uST = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [uST, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        conj_omega, conj_omega_sq, map_ofNat] <;>
      ring_nf <;> simp only [omega_cube] <;> ring
  have h2 : uST * uSTᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [uST, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        conj_omega, conj_omega_sq, map_ofNat] <;>
      ring_nf <;> simp only [omega_cube]
  have hmul : rhoST * uST = uST * Matrix.diagonal ![omega ^ 2, omega, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rhoST, rhoS, rhoT, uST, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three] <;>
      ring_nf <;> simp only [omega_pow_four, omega_cube, hw2] <;> ring
  refine ⟨h1, h2, ?_⟩
  calc uSTᴴ * rhoST * uST
      = uSTᴴ * (uST * Matrix.diagonal ![omega ^ 2, omega, 1]) := by rw [Matrix.mul_assoc, hmul]
    _ = Matrix.diagonal ![omega ^ 2, omega, 1] := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/--
**Proved:** Any `Y : Fin 3 → ℂ` with `rhoST *ᵥ Y = ω² • Y` satisfies `Y 1 = ω * Y 0` and
`Y 2 = -(1 / 2) * ω² * Y 0` (0-indexed for `(Y₁, Y₂, Y₃)`).

**Intuition:** Pins down the exact `τ = ω` alignment `Y(ω) = Y₁(ω)(1, ω, -ω²/2)` purely from
`ST`-equivariance.
-/
@[unconditional]
theorem rhoST_eigenvector_omega_sq (Y : Fin 3 → ℂ) (hY : rhoST.mulVec Y = omega ^ 2 • Y) :
    Y 1 = omega * Y 0 ∧ Y 2 = -(1 / 2 : ℂ) * omega ^ 2 * Y 0 := by
  have hw0 := one_add_omega_add_omega_sq
  have hw_inv : omega * omega ^ 2 = 1 := by rw [← pow_succ', omega_cube]
  have hrow0 := congr_fun hY 0
  have hrow1 := congr_fun hY 1
  simp [rhoST, rhoS, rhoT, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
    dotProduct, Fin.sum_univ_three] at hrow0 hrow1
  have eq0 : (-1 / 3 : ℂ) * Y 0 + (2 / 3) * omega * Y 1 + (2 / 3) * omega ^ 2 * Y 2 =
      omega ^ 2 * Y 0 := by linear_combination hrow0
  have eq1 : (2 / 3 : ℂ) * Y 0 - (1 / 3) * omega * Y 1 + (2 / 3) * omega ^ 2 * Y 2 =
      omega ^ 2 * Y 1 := by linear_combination hrow1
  have hY1 : Y 1 = omega * Y 0 := by
    have hlin : (omega + omega ^ 2) * Y 1 = (1 + omega ^ 2) * Y 0 := by
      linear_combination -(eq1 - eq0)
    rw [show omega + omega ^ 2 = -1 by linear_combination hw0,
        show 1 + omega ^ 2 = -omega by linear_combination hw0] at hlin
    linear_combination -hlin
  have heq2 : (2 / 3 : ℂ) * omega ^ 2 * Y 2 = (-1 / 3 : ℂ) * omega * Y 0 := by
    rw [hY1] at eq0; linear_combination eq0 + (1 / 3 : ℂ) * Y 0 * hw0
  refine ⟨hY1, ?_⟩
  calc Y 2 = (omega * omega ^ 2) * Y 2 := by rw [hw_inv, one_mul]
    _ = (3 / 2 : ℂ) * omega * ((2 / 3 : ℂ) * omega ^ 2 * Y 2) := by ring
    _ = (3 / 2 : ℂ) * omega * ((-1 / 3 : ℂ) * omega * Y 0) := by rw [heq2]
    _ = -(1 / 2 : ℂ) * omega ^ 2 * Y 0 := by ring

/--
**Proved:** For `Y' := uSTᴴ *ᵥ Y`, the nonlinear `Γ(3)` quadratic satisfies
`Y' 1 ^ 2 + 2 * Y' 0 * Y' 2 = ω * (Y 1 ^ 2 + 2 * Y 0 * Y 2)`, so it vanishes in the standard
basis if and only if it vanishes in the `ST`-eigenbasis.

**Intuition:** Preserves the exact nonlinear Feruglio relation across the change to the
hierarchical `O(1), O(δ), O(δ²)` eigenmodes.
-/
@[unconditional]
theorem nonlinear_constraint_eigenbasis_equiv (Y : Fin 3 → ℂ) :
    let Y' := uSTᴴ.mulVec Y
    Y' 1 ^ 2 + 2 * Y' 0 * Y' 2 = omega * (Y 1 ^ 2 + 2 * Y 0 * Y 2) ∧
    (Y 1 ^ 2 + 2 * Y 0 * Y 2 = 0 ↔ Y' 1 ^ 2 + 2 * Y' 0 * Y' 2 = 0) := by
  dsimp only
  have hid : (uSTᴴ.mulVec Y) 1 ^ 2 + 2 * (uSTᴴ.mulVec Y) 0 * (uSTᴴ.mulVec Y) 2 =
      omega * (Y 1 ^ 2 + 2 * Y 0 * Y 2) := by
    have hw2 : omega ^ 2 = -1 - omega := by linear_combination one_add_omega_add_omega_sq
    simp [uST, Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, Fin.sum_univ_three,
      conj_omega, conj_omega_sq, map_ofNat]
    ring_nf; simp only [omega_pow_four]
  exact ⟨hid, by rw [hid, mul_eq_zero]; simp [omega_ne_zero]⟩

/--
**Proved:** In `ℂ⟦X⟧`, if `y₀ = C a₀ + X * r₀`, `y₁ = C a₁ * X + X² * r₁`, and
`y₂ = C a₂ * X² + X³ * r₂` satisfy `y₁² + 2 y₀ y₂ = 0`, then `a₁² + 2 a₀ a₂ = 0`. Whenever
`a₀ ≠ 0`, `a₂ = -a₁² / (2 a₀)`, and `a₁ ≠ 0` forces `a₂ ≠ 0`.

**Intuition:** A nonzero `O(u)` mode along the Cayley disk `u = (τ-ω)/(τ-ω²)` unconditionally
forces a nonzero `O(u²)` mode via the nonlinear `Γ(3)` constraint.
-/
@[unconditional]
theorem cayley_disk_a2_relation (a₀ a₁ a₂ : ℂ) (r₀ r₁ r₂ : PowerSeries ℂ)
    (h : (PowerSeries.C a₁ * PowerSeries.X + PowerSeries.X ^ 2 * r₁) ^ 2 +
         2 * (PowerSeries.C a₀ + PowerSeries.X * r₀) *
             (PowerSeries.C a₂ * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 * r₂) = 0) :
    (a₁ ^ 2 + 2 * a₀ * a₂ = 0) ∧
    (a₀ ≠ 0 → a₂ = -a₁ ^ 2 / (2 * a₀)) ∧
    (a₀ ≠ 0 → a₁ ≠ 0 → a₂ ≠ 0) := by
  have hrel : a₁ ^ 2 + 2 * a₀ * a₂ = 0 := by
    have hcoeff := congr_arg (PowerSeries.coeff 2) h
    have hfactor :
        (PowerSeries.C a₁ * PowerSeries.X + PowerSeries.X ^ 2 * r₁) ^ 2 +
          2 * (PowerSeries.C a₀ + PowerSeries.X * r₀) *
              (PowerSeries.C a₂ * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 * r₂) =
        PowerSeries.C (a₁ ^ 2 + 2 * a₀ * a₂) * PowerSeries.X ^ 2 +
          PowerSeries.X ^ 3 * (2 * PowerSeries.C a₁ * r₁ + PowerSeries.X * r₁ ^ 2 +
            2 * PowerSeries.C a₀ * r₂ + 2 * PowerSeries.C a₂ * r₀ +
            2 * PowerSeries.X * r₀ * r₂) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    rw [hfactor, map_add, map_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow_mul'] at hcoeff
    simpa using hcoeff
  refine ⟨hrel, fun ha₀ => by
    field_simp [mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ha₀]; linear_combination hrel,
    fun _ ha₁ ha₂ => ha₁ ((pow_eq_zero_iff (n := 2) (by norm_num)).mp
      (by rw [ha₂] at hrel; linear_combination hrel))⟩

-- Eisenstein `E₄` polynomial built from the `Γ(3)` modular triplet.
def e4OfY (Y : Fin 3 → ℂ) : ℂ := Y 0 ^ 2 + 2 * Y 1 * Y 2

-- Eisenstein `E₆` polynomial built from the `Γ(3)` modular triplet.
def e6OfY (Y : Fin 3 → ℂ) : ℂ := Y 0 ^ 3 + Y 1 ^ 3 + Y 2 ^ 3 - 3 * Y 0 * Y 1 * Y 2

-- The `τ = ω` aligned `rhoST`-eigenvector `(y₁, ω y₁, -(1/2) ω² y₁)`.
noncomputable def yOmega (y₁ : ℂ) : Fin 3 → ℂ
  | 0 => y₁ | 1 => omega * y₁ | 2 => -(1 / 2 : ℂ) * omega ^ 2 * y₁

/--
**Proved:** In the `ST`-eigenbasis, `e4OfY (uST *ᵥ Y') = Y' 2 ^ 2 + 2 * Y' 0 * Y' 1`. On
`yOmega y₁`, `rhoST *ᵥ yOmega y₁ = ω² • yOmega y₁`, the nonlinear constraint and `e4OfY` vanish,
and `e6OfY = (27 / 8) * y₁³` (nonzero whenever `y₁ ≠ 0`).

**Intuition:** Explains algebraically why `E₄(ω) = 0`, `E₄(ω + δ) = O(δ)`, and
`E₆(ω) = (27/8) Y₁(ω)³ ≠ 0`.
-/
@[unconditional]
theorem e4_e6_orbifold_identities (Y' : Fin 3 → ℂ) (y₁ : ℂ) :
    e4OfY (uST.mulVec Y') = Y' 2 ^ 2 + 2 * Y' 0 * Y' 1 ∧
    rhoST.mulVec (yOmega y₁) = omega ^ 2 • yOmega y₁ ∧
    yOmega y₁ 1 ^ 2 + 2 * yOmega y₁ 0 * yOmega y₁ 2 = 0 ∧
    e4OfY (yOmega y₁) = 0 ∧
    e6OfY (yOmega y₁) = (27 / 8 : ℂ) * y₁ ^ 3 ∧
    (y₁ ≠ 0 → e6OfY (yOmega y₁) ≠ 0) := by
  have hw2 : omega ^ 2 = -1 - omega := by linear_combination one_add_omega_add_omega_sq
  have h6 : e6OfY (yOmega y₁) = (27 / 8 : ℂ) * y₁ ^ 3 := by
    simp [e6OfY, yOmega]; ring_nf; simp only [omega_pow_six, omega_cube]; ring
  refine ⟨?_, ?_, ?_, ?_, h6, fun hy₁ => by rw [h6]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hy₁)⟩
  · simp [e4OfY, uST, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring_nf; simp only [omega_cube]; ring
  · ext i; fin_cases i <;>
      simp [rhoST, rhoS, rhoT, yOmega, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
        dotProduct, Fin.sum_univ_three] <;>
      ring_nf <;> simp only [omega_pow_four, omega_cube, hw2] <;> ring
  · simp [yOmega]; ring_nf
  · simp [e4OfY, yOmega]; ring_nf; simp only [omega_cube]; ring

-- Leading diagonal orbifold hierarchy model `diag(1, c₁ δ, c₂ δ²)`.
def mDiag (c₁ c₂ δ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, c₁ * δ, c₂ * δ ^ 2]

/--
**Proved:** The Gram matrix of `mDiag c₁ c₂ δ` is `diag(1, |c₁|²|δ|², |c₂|²|δ|⁴)` with the
corresponding factored characteristic polynomial. At `c₁ = 3/2, c₂ = 11/10, δ = 3/1000`,
`1 / (c₂ δ²) > 10⁵` while `√3 / 2 + 3 / 1000 < 1`.

**Intuition:** Shows how a `10⁵` mass hierarchy emerges from `|δ| ~ 3 × 10⁻³` right at
`Im(τ) < 1`.
-/
@[unconditional]
theorem orbifold_hierarchy_scaling_and_witness (c₁ c₂ δ : ℂ) :
    let s₁ : ℝ := Complex.normSq c₁ * Complex.normSq δ
    let s₂ : ℝ := Complex.normSq c₂ * Complex.normSq δ ^ 2
    (mDiag c₁ c₂ δ)ᴴ * mDiag c₁ c₂ δ = Matrix.diagonal ![1, (s₁ : ℂ), (s₂ : ℂ)] ∧
    ((mDiag c₁ c₂ δ)ᴴ * mDiag c₁ c₂ δ).charpoly =
      (X - C (1 : ℂ)) * (X - C (s₁ : ℂ)) * (X - C (s₂ : ℂ)) ∧
    ((1 : ℝ) / ((11 / 10) * (3 / 1000) ^ 2) > 10 ^ 5 ∧ Real.sqrt 3 / 2 + 3 / 1000 < 1) := by
  dsimp only
  have hnorm (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hgram : (mDiag c₁ c₂ δ)ᴴ * mDiag c₁ c₂ δ =
      Matrix.diagonal ![1, ((Complex.normSq c₁ * Complex.normSq δ : ℝ) : ℂ),
        ((Complex.normSq c₂ * Complex.normSq δ ^ 2 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mDiag, Matrix.mul_apply, Matrix.diagonal_apply]
    · calc star c₁ * star δ * (c₁ * δ) = (star c₁ * c₁) * (star δ * δ) := by ring
        _ = (Complex.normSq c₁ : ℂ) * (Complex.normSq δ : ℂ) := by rw [hnorm, hnorm]
    · calc star c₂ * star δ ^ 2 * (c₂ * δ ^ 2)
          = (star c₂ * c₂) * ((star δ * δ) * (star δ * δ)) := by ring
        _ = (Complex.normSq c₂ : ℂ) * (Complex.normSq δ : ℂ) ^ 2 := by rw [hnorm, hnorm]; ring
  refine ⟨hgram, ?_, by norm_num, ?_⟩
  · rw [hgram, Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.charmatrix, Fin.isValue]
  · have hlt := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < (997 / 500) ^ 2)
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 997 / 500)] at hlt; linarith

/-!
## Section 4: Exact Jarlskog CP Invariant Theorems
-/

-- The Jarlskog determinant commutator invariant `Im(det([Hu, Hd]))`.
def jarlskogInv (Hu Hd : Matrix (Fin 3) (Fin 3) ℂ) : ℝ := ((Hu * Hd - Hd * Hu).det).im

private lemma matrix_ofReal_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma jarlskog_conj_unitary (P A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hPmul : Pᴴ * P = 1) (hPP : P * Pᴴ = 1) :
    jarlskogInv (Pᴴ * A * P) (Pᴴ * B * P) = jarlskogInv A B := by
  have ht (X Y : Matrix (Fin 3) (Fin 3) ℂ) :
      (Pᴴ * X * P) * (Pᴴ * Y * P) = Pᴴ * (X * Y) * P := by
    calc (Pᴴ * X * P) * (Pᴴ * Y * P)
        = (Pᴴ * X) * ((P * Pᴴ) * (Y * P)) := by simp only [Matrix.mul_assoc]
      _ = Pᴴ * (X * Y) * P := by simp only [hPP, Matrix.one_mul, Matrix.mul_assoc]
  have hcomm :
      (Pᴴ * A * P) * (Pᴴ * B * P) - (Pᴴ * B * P) * (Pᴴ * A * P) =
      Pᴴ * (A * B - B * A) * P := by
    rw [ht, ht, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hdetP : Pᴴ.det * P.det = 1 := by
    have h := congr_arg Matrix.det hPmul
    rwa [Matrix.det_mul, Matrix.det_one] at h
  simp only [jarlskogInv, hcomm, Matrix.det_mul]
  exact congrArg Complex.im (by linear_combination (A * B - B * A).det * hdetP)

private lemma real_gram_polar_conj (C R : Matrix (Fin 3) (Fin 3) ℝ) (P : Matrix (Fin 3) (Fin 3) ℂ)
    (hR : (R.map Complex.ofReal)ᴴ = R.map Complex.ofReal) :
    (C.map Complex.ofReal * (R.map Complex.ofReal * P))ᴴ *
      (C.map Complex.ofReal * (R.map Complex.ofReal * P)) =
    Pᴴ * (R * (Cᵀ * C) * R).map Complex.ofReal * P := by
  have hCt : (C.map Complex.ofReal)ᴴ = Cᵀ.map Complex.ofReal := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR, hCt]
  have hmid :
      R.map Complex.ofReal * Cᵀ.map Complex.ofReal * C.map Complex.ofReal *
        R.map Complex.ofReal = (R * (Cᵀ * C) * R).map Complex.ofReal := by
    rw [matrix_ofReal_mul, matrix_ofReal_mul, matrix_ofReal_mul]
    exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M.map Complex.ofReal)
      (by rw [Matrix.mul_assoc R Cᵀ C])
  calc (Pᴴ * R.map Complex.ofReal) * Cᵀ.map Complex.ofReal *
          (C.map Complex.ofReal * (R.map Complex.ofReal * P))
      = Pᴴ * (R.map Complex.ofReal * Cᵀ.map Complex.ofReal * C.map Complex.ofReal *
          R.map Complex.ofReal) * P := by
          let Rc := R.map Complex.ofReal
          let Cc := C.map Complex.ofReal
          let Ct := Cᵀ.map Complex.ofReal
          change ((Pᴴ * Rc) * Ct) * (Cc * (Rc * P)) = Pᴴ * (Rc * Ct * Cc * Rc) * P
          rw [Matrix.mul_assoc Pᴴ Rc Ct,
              ← Matrix.mul_assoc (Pᴴ * (Rc * Ct)) Cc (Rc * P),
              Matrix.mul_assoc Pᴴ (Rc * Ct) Cc,
              ← Matrix.mul_assoc (Pᴴ * (Rc * Ct * Cc)) Rc P,
              Matrix.mul_assoc Pᴴ (Rc * Ct * Cc) Rc]
    _ = Pᴴ * (R * (Cᵀ * C) * R).map Complex.ofReal * P := by rw [hmid]

-- Any `3 × 3` skew-symmetric matrix over a commutative ring without 2-torsion has zero det.
lemma skew3_det_zero {R : Type*} [CommRing R] (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    (K : Matrix (Fin 3) (Fin 3) R) (hK : Kᵀ = -K) : K.det = 0 := by
  apply h2
  have hd : K.det = -K.det := by
    calc K.det = Kᵀ.det := (Matrix.det_transpose K).symm
      _ = (-K).det := by rw [hK]
      _ = (-1 : R) ^ 3 * K.det := by rw [Matrix.det_neg, Fintype.card_fin]
      _ = -K.det := by ring
  linear_combination hd

/--
**Proved:** For any `3 × 3` Hermitian pair `Hu, Hd`, `Re(det([Hu, Hd])) = 0`.

**Intuition:** Shows `jarlskogInv` captures the entire complex determinant of the commutator.
-/
@[unconditional]
theorem jarlskog_comm_det_re_zero (Hu Hd : Matrix (Fin 3) (Fin 3) ℂ)
    (hu : Huᴴ = Hu) (hd : Hdᴴ = Hd) : ((Hu * Hd - Hd * Hu).det).re = 0 := by
  set K := Hu * Hd - Hd * Hu
  have hstar : star K.det = -K.det := by
    have hK : Kᴴ = -K := by simp [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hu, hd]
    calc star K.det = Kᴴ.det := (Matrix.det_conjTranspose K).symm
      _ = (-K).det := by rw [hK]
      _ = (-1 : ℂ) ^ 3 * K.det := by rw [Matrix.det_neg, Fintype.card_fin]
      _ = -K.det := by ring
  have hre := congr_arg Complex.re hstar
  simp at hre; linarith

/--
**Proved:** For any real symmetric `3 × 3` matrices `Hu, Hd`, `jarlskogInv = 0`.

**Intuition:** The commutator of two real symmetric matrices is real skew-symmetric of odd
dimension `3`, hence singular.
-/
@[unconditional]
theorem real_symm_jarlskog_zero (Hu Hd : Matrix (Fin 3) (Fin 3) ℝ)
    (hu : Huᵀ = Hu) (hd : Hdᵀ = Hd) :
    jarlskogInv (Hu.map Complex.ofReal) (Hd.map Complex.ofReal) = 0 := by
  set Kr := Hu * Hd - Hd * Hu
  have hdet_r : Kr.det = 0 := skew3_det_zero (fun _ hx => by linarith) Kr
    (by simp [Kr, Matrix.transpose_sub, Matrix.transpose_mul, hu, hd])
  have hmap : Hu.map Complex.ofReal * Hd.map Complex.ofReal -
      Hd.map Complex.ofReal * Hu.map Complex.ofReal = Kr.map Complex.ofReal := by
    rw [matrix_ofReal_mul, matrix_ofReal_mul]; ext i j; simp [Kr]
  rw [jarlskogInv, hmap, show (Kr.map Complex.ofReal).det = (Kr.det : ℂ) from
    (RingHom.map_det Complex.ofRealHom Kr).symm, hdet_r]; simp

/--
**Proved:** For ANY real matrices `Cu, Cd : Matrix (Fin 3) (Fin 3) ℝ` and ANY complex diagonal
spurion `D = diag(d₀, d₁, d₂)`, setting `M_q := C_q.map ofReal * D`, `jarlskogInv` vanishes
identically under both `H_q = M_q * M_qᴴ` and `H_q = M_qᴴ * M_q`.

**Intuition:** A common diagonal spurion cannot generate CP violation from real coefficient
matrices, even at complex `τ = ω + δ`; the `M_qᴴ M_q` case holds unconditionally via polar
factorization `D = |D| * P`.
-/
@[unconditional]
theorem shared_spurion_jarlskog_zero (Cu Cd : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℂ) :
    let D := Matrix.diagonal d
    let Mu := Cu.map Complex.ofReal * D
    let Md := Cd.map Complex.ofReal * D
    jarlskogInv (Mu * Muᴴ) (Md * Mdᴴ) = 0 ∧ jarlskogInv (Muᴴ * Mu) (Mdᴴ * Md) = 0 := by
  dsimp only
  set D := Matrix.diagonal d
  have hMMH : jarlskogInv ((Cu.map Complex.ofReal * D) * (Cu.map Complex.ofReal * D)ᴴ)
      ((Cd.map Complex.ofReal * D) * (Cd.map Complex.ofReal * D)ᴴ) = 0 := by
    let Dr := Matrix.diagonal fun i => Complex.normSq (d i)
    have hD : D * Dᴴ = Dr.map Complex.ofReal := by
      rw [show Dᴴ = Matrix.diagonal (fun i => star (d i)) by
            ext i j; by_cases hij : i = j <;> simp [D, Matrix.conjTranspose_apply,
              hij, eq_comm],
          Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.map_apply, Dr]
        exact Complex.mul_conj (d i)
      · simp [Dr, hij]
    have hcast (C : Matrix (Fin 3) (Fin 3) ℝ) :
        (C.map Complex.ofReal * D) * (C.map Complex.ofReal * D)ᴴ = (C * Dr * Cᵀ).map Complex.ofReal := by
      have hCt : (C.map Complex.ofReal)ᴴ = Cᵀ.map Complex.ofReal := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [Matrix.conjTranspose_mul, hCt, Matrix.mul_assoc, ← Matrix.mul_assoc D Dᴴ, hD,
          ← Matrix.mul_assoc, matrix_ofReal_mul, matrix_ofReal_mul]
    rw [hcast Cu, hcast Cd]
    exact real_symm_jarlskog_zero _ _ (by simp [Dr, Matrix.transpose_mul, Matrix.mul_assoc])
      (by simp [Dr, Matrix.transpose_mul, Matrix.mul_assoc])
  have hMHM : jarlskogInv ((Cu.map Complex.ofReal * D)ᴴ * (Cu.map Complex.ofReal * D))
      ((Cd.map Complex.ofReal * D)ᴴ * (Cd.map Complex.ofReal * D)) = 0 := by
    let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun i => ‖d i‖
    let p : Fin 3 → ℂ := fun i => if d i = 0 then 1 else d i / (‖d i‖ : ℂ)
    let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal p
    have hP_unit (i : Fin 3) : star (p i) * p i = 1 := by
      by_cases hi : d i = 0
      · simp [p, hi]
      · have hrc : (‖d i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi)
        simp only [p, hi, ↓reduceIte]
        have hns : star (d i) * d i = (‖d i‖ : ℂ) ^ 2 := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        calc star (d i / (‖d i‖ : ℂ)) * (d i / (‖d i‖ : ℂ))
            = (star (d i) * d i) / ((‖d i‖ : ℂ) ^ 2) := by
                rw [star_div₀, div_mul_div_comm]
                simp only [Complex.star_def, Complex.conj_ofReal, sq]
          _ = 1 := by rw [hns, div_self (pow_ne_zero 2 hrc)]
    have hRmap : R.map Complex.ofReal = Matrix.diagonal (fun i => (‖d i‖ : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [R, hij]
    have hDP : D = R.map Complex.ofReal * P := by
      rw [hRmap, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp only [D, Matrix.diagonal_apply_eq]
        by_cases hi : d i = 0
        · simp [p, hi]
        · simp [p, hi, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi))]
      · simp [D, Matrix.diagonal_apply_ne _ hij]
    have hPmul : Pᴴ * P = 1 := by
      rw [show Pᴴ = Matrix.diagonal (fun i => star (p i)) by
            ext i j; by_cases hij : i = j <;> simp [P, Matrix.conjTranspose_apply, hij, eq_comm],
          Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        simpa [Complex.star_def] using hP_unit i
      · simp [Matrix.one_apply_ne hij, hij]
    have hPP : P * Pᴴ = 1 := by
      rw [show Pᴴ = Matrix.diagonal (fun i => star (p i)) by
            ext i j; by_cases hij : i = j <;> simp [P, Matrix.conjTranspose_apply, hij, eq_comm],
          Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rw [mul_comm]; simpa [Complex.star_def] using hP_unit i
      · simp [Matrix.one_apply_ne hij, hij]
    let Ar : Matrix (Fin 3) (Fin 3) ℝ := R * (Cuᵀ * Cu) * R
    let Br : Matrix (Fin 3) (Fin 3) ℝ := R * (Cdᵀ * Cd) * R
    have hRt : (R.map Complex.ofReal)ᴴ = R.map Complex.ofReal := by
      rw [hRmap]; ext i j; by_cases hij : i = j <;>
        simp [Matrix.conjTranspose_apply, hij, eq_comm]
    rw [hDP,
        real_gram_polar_conj Cu R P hRt,
        real_gram_polar_conj Cd R P hRt,
        jarlskog_conj_unitary P (Ar.map Complex.ofReal) (Br.map Complex.ofReal) hPmul hPP]
    exact real_symm_jarlskog_zero Ar Br
      (by simp [Ar, R, Matrix.transpose_mul, Matrix.mul_assoc])
      (by simp [Br, R, Matrix.transpose_mul, Matrix.mul_assoc])
  exact ⟨hMMH, hMHM⟩

-- Non-factorizing Feruglio `A₄` triplet Yukawa matrix `diag(d) * circ(y₀, y₂, y₁)`.
def a4TripletYuk {R : Type*} [Ring R] (y₀ y₁ y₂ : R) (d : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun
    | 0, 0 => d 0 * y₀ | 0, 1 => d 0 * y₂ | 0, 2 => d 0 * y₁
    | 1, 0 => d 1 * y₁ | 1, 1 => d 1 * y₀ | 1, 2 => d 1 * y₂
    | 2, 0 => d 2 * y₂ | 2, 1 => d 2 * y₁ | 2, 2 => d 2 * y₀

/--
**Proved:** For any real `(y₀, y₁, y₂)` and real `du, dd`, the `A₄` triplet Yukawa pair has
`jarlskogInv = 0`. At the constrained complex triplet `(y₀, y₁, y₂) = (1, 1 + i, -i)`
(satisfying `y₁² + 2 y₀ y₂ = 0`) with `du = (1, 2, 5)`, `dd = (3, 1, 7)`,
`jarlskogInv = -109549440 ≠ 0`.

**Intuition:** Separates the CP-conserving real locus from genuine modular-triplet CP violation.
-/
@[unconditional]
theorem a4_triplet_jarlskog_real_zero_and_complex_witness :
    (∀ (y₀ y₁ y₂ : ℝ) (du dd : Fin 3 → ℝ),
      let Yu := a4TripletYuk (y₀ : ℂ) y₁ y₂ (fun i => du i)
      let Yd := a4TripletYuk (y₀ : ℂ) y₁ y₂ (fun i => dd i)
      jarlskogInv (Yuᴴ * Yu) (Ydᴴ * Yd) = 0) ∧
    ((1 + Complex.I) ^ 2 + 2 * 1 * (-Complex.I) = 0) ∧
    (let Yu := a4TripletYuk 1 (1 + Complex.I) (-Complex.I) ![(1 : ℂ), 2, 5]
     let Yd := a4TripletYuk 1 (1 + Complex.I) (-Complex.I) ![(3 : ℂ), 1, 7]
     jarlskogInv (Yuᴴ * Yu) (Ydᴴ * Yd) = -109549440 ∧
     jarlskogInv (Yuᴴ * Yu) (Ydᴴ * Yd) ≠ 0) := by
  refine ⟨?_, by ring_nf; simp [Complex.I_sq], ?_⟩
  · intro y₀ y₁ y₂ du dd
    let Yur := a4TripletYuk y₀ y₁ y₂ du
    let Ydr := a4TripletYuk y₀ y₁ y₂ dd
    have hYu : a4TripletYuk (y₀ : ℂ) y₁ y₂ (fun i => du i) = Yur.map Complex.ofReal := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a4TripletYuk, Yur, Matrix.map_apply]
    have hYd : a4TripletYuk (y₀ : ℂ) y₁ y₂ (fun i => dd i) = Ydr.map Complex.ofReal := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a4TripletYuk, Ydr, Matrix.map_apply]
    have hgram (Y : Matrix (Fin 3) (Fin 3) ℝ) :
        (Y.map Complex.ofReal)ᴴ * Y.map Complex.ofReal = (Yᵀ * Y).map Complex.ofReal := by
      have hYt : (Y.map Complex.ofReal)ᴴ = Yᵀ.map Complex.ofReal := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [hYt, matrix_ofReal_mul]
    dsimp only; rw [hYu, hYd, hgram Yur, hgram Ydr]
    exact real_symm_jarlskog_zero _ _ (by simp [Matrix.transpose_mul]) (by simp [Matrix.transpose_mul])
  · dsimp only
    let Yu := a4TripletYuk 1 (1 + Complex.I) (-Complex.I) ![(1 : ℂ), 2, 5]
    let Yd := a4TripletYuk 1 (1 + Complex.I) (-Complex.I) ![(3 : ℂ), 1, 7]
    let Hu : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun
        | 0, 0 => 34 | 0, 1 => -21 + 20 * Complex.I | 0, 2 => -3 + 22 * Complex.I
        | 1, 0 => -21 - 20 * Complex.I | 1, 1 => 55 | 1, 2 => 24 - 28 * Complex.I
        | 2, 0 => -3 - 22 * Complex.I | 2, 1 => 24 + 28 * Complex.I | 2, 2 => 31
    let Hd : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun
        | 0, 0 => 60 | 0, 1 => -48 + 39 * Complex.I | 0, 2 => 8 + 57 * Complex.I
        | 1, 0 => -48 - 39 * Complex.I | 1, 1 => 108 | 1, 2 => 40 - 41 * Complex.I
        | 2, 0 => 8 - 57 * Complex.I | 2, 1 => 40 + 41 * Complex.I | 2, 2 => 68
    have hHu : Yuᴴ * Yu = Hu := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Yu, Hu, a4TripletYuk, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_three, map_ofNat] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
    have hHd : Ydᴴ * Yd = Hd := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Yd, Hd, a4TripletYuk, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_three, map_ofNat] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
    let K : Matrix (Fin 3) (Fin 3) ℂ := Hu * Hd - Hd * Hu
    have hK : K = Matrix.of fun
        | 0, 0 => 412 * Complex.I | 0, 1 => 382 - 694 * Complex.I | 0, 2 => 40 - 272 * Complex.I
        | 1, 0 => -382 - 694 * Complex.I | 1, 1 => 10 * Complex.I | 1, 2 => -30 - 282 * Complex.I
        | 2, 0 => -40 - 272 * Complex.I | 2, 1 => 30 - 282 * Complex.I | 2, 2 => -422 * Complex.I := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [K, Hu, Hd, Matrix.mul_apply, Fin.sum_univ_three] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
    have hval : jarlskogInv (Yuᴴ * Yu) (Ydᴴ * Yd) = -109549440 := by
      rw [jarlskogInv, hHu, hHd, show Hu * Hd - Hd * Hu = K from rfl, hK, Matrix.det_fin_three]
      simp only [Matrix.of_apply]; ring_nf; simp [Complex.I_pow_three]; norm_num
    exact ⟨hval, by rw [hval]; norm_num⟩

/-!
## Section 5: Master Headline Theorem
-/

/--
**Proved:** Master unconditional (`𝒱 = ∅`) conjunction packaging `SO(10) × U(1)_ψ` anomalies
and `2/10` cubic selection, `SU(5) × U(1)_χ × U(1)_ψ` `5/3` ratio and `4/56` selection,
general complex skew-symmetric `ε_{ijk}` no-go vs. `diag(2, 3, 6)`, `Γ(3) ≅ A₄`
`ST`-eigenbasis diagonalization, nonlinear constraint covariance, Cayley-disk
`a₂ = -a₁² / (2 a₀)`, `E₄ = 0` / `E₆ = (27/8) Y₁³` orbifold identities, `10⁵` hierarchy witness
at `Im(τ) < 1`, shared-spurion Jarlskog CP cancellation (`M Mᴴ` and `Mᴴ M`), and constrained
complex `A₄` triplet CP witness (`J_inv = -109549440`).

**Intuition:** Kernel-verified algebraic backbone of the `E₆` `27³` Yukawa selection rule and
the `τ = ω + δ` orbifold-point fermion mass hierarchy mechanism.
-/
@[unconditional]
theorem e6_cubic_yukawa_and_orbifold_hierarchy_headline :
    ((∑ i : Fin 3, (so10Pieces i).dim) = 27 ∧
      (∑ i : Fin 3, (so10Pieces i).dim * (so10Pieces i).qPsi) = 0 ∧
      (∑ i : Fin 3, (so10Pieces i).dim * (so10Pieces i).qPsi ^ 2) = 72 ∧
      (∑ i : Fin 3, (so10Pieces i).dim * (so10Pieces i).qPsi ^ 3) = 0 ∧
      (∑ i : Fin 3, (so10Pieces i).dynkinT * (so10Pieces i).qPsi) = 0) ∧
    (so10CubicTriples.filter fun t => so10Allowed t = true) = {(0, 0, 1), (1, 1, 2)} ∧
    ((120 : ℚ) / 72 = 5 / 3) ∧
    (su5CubicTriples.filter fun t => su5Allowed t = true) =
      {(0, 0, 3), (0, 1, 4), (1, 2, 3), (3, 4, 5)} ∧
    (∀ a b c : ℂ,
      let s : ℝ := Complex.normSq a + Complex.normSq b + Complex.normSq c
      ((skewMat a b c)ᴴ * skewMat a b c).charpoly = X * (X - C (s : ℂ)) ^ 2 ∧
      ((a, b, c) ≠ (0, 0, 0) → 0 < s)) ∧
    ((symControlᴴ * symControl).charpoly =
      (X - C (4 : ℂ)) * (X - C (9 : ℂ)) * (X - C (36 : ℂ))) ∧
    (uSTᴴ * uST = 1 ∧ uSTᴴ * rhoST * uST = Matrix.diagonal ![omega ^ 2, omega, 1]) ∧
    (∀ Y : Fin 3 → ℂ,
      Y 1 ^ 2 + 2 * Y 0 * Y 2 = 0 ↔
        (uSTᴴ.mulVec Y) 1 ^ 2 + 2 * (uSTᴴ.mulVec Y) 0 * (uSTᴴ.mulVec Y) 2 = 0) ∧
    (∀ (a₀ a₁ a₂ : ℂ) (r₀ r₁ r₂ : PowerSeries ℂ),
      (PowerSeries.C a₁ * PowerSeries.X + PowerSeries.X ^ 2 * r₁) ^ 2 +
        2 * (PowerSeries.C a₀ + PowerSeries.X * r₀) *
            (PowerSeries.C a₂ * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 * r₂) = 0 →
      a₀ ≠ 0 → a₂ = -a₁ ^ 2 / (2 * a₀)) ∧
    (∀ y₁ : ℂ, e4OfY (yOmega y₁) = 0 ∧ e6OfY (yOmega y₁) = (27 / 8 : ℂ) * y₁ ^ 3) ∧
    ((1 : ℝ) / ((11 / 10) * (3 / 1000) ^ 2) > 10 ^ 5 ∧ Real.sqrt 3 / 2 + 3 / 1000 < 1) ∧
    (∀ (Cu Cd : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℂ),
      let D := Matrix.diagonal d
      jarlskogInv ((Cu.map Complex.ofReal * D) * (Cu.map Complex.ofReal * D)ᴴ)
                  ((Cd.map Complex.ofReal * D) * (Cd.map Complex.ofReal * D)ᴴ) = 0 ∧
      jarlskogInv ((Cu.map Complex.ofReal * D)ᴴ * (Cu.map Complex.ofReal * D))
                  ((Cd.map Complex.ofReal * D)ᴴ * (Cd.map Complex.ofReal * D)) = 0) ∧
    (let Yu := a4TripletYuk 1 (1 + Complex.I) (-Complex.I) ![(1 : ℂ), 2, 5]
     let Yd := a4TripletYuk 1 (1 + Complex.I) (-Complex.I) ![(3 : ℂ), 1, 7]
     jarlskogInv (Yuᴴ * Yu) (Ydᴴ * Yd) = -109549440) :=
  ⟨so10_dim_and_anomalies, so10_cubic_classification.2.2.2,
    su5_dim_traces_and_norm_ratio.2.2.2.2.2.2, su5_cubic_classification.2.2.2.1,
    skewMat_complex_spectrum, skewMat_236_vs_sym_control.2.1,
    ⟨uST_unitary_and_diag_rhoST.1, uST_unitary_and_diag_rhoST.2.2⟩,
    fun Y => (nonlinear_constraint_eigenbasis_equiv Y).2,
    fun a₀ a₁ a₂ r₀ r₁ r₂ h ha₀ => (cayley_disk_a2_relation a₀ a₁ a₂ r₀ r₁ r₂ h).2.1 ha₀,
    fun y₁ => ⟨(e4_e6_orbifold_identities 0 y₁).2.2.2.1,
      (e4_e6_orbifold_identities 0 y₁).2.2.2.2.1⟩,
    (orbifold_hierarchy_scaling_and_witness 0 0 0).2.2,
    shared_spurion_jarlskog_zero,
    a4_triplet_jarlskog_real_zero_and_complex_witness.2.2.1⟩

end UniversalRelativityCert.Physics.E6CubicYukawaAndOrbifoldHierarchy
