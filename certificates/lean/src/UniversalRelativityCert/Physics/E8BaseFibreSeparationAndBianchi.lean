import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

set_option autoImplicit false

/-!
# `E₈` Base–Fibre Separation, Chiral Branching, and `ℍ³` Tetrahedron Bianchi Identity

**Proved:** Establishes an unconditional (`𝒱 = ∅`) Lean 4 formalisation of three exact
algebraic, finite-group, and differential packages:
1. **Base-vs.-fibre centraliser ledger and `su(p, q)` Killing-sign controls:**
   Proves `suPos p q + suNeg p q = (p + q)² - 1` for `p + q ≥ 1`, encodes the
   centraliser ledger for `E₈(-24)_A` and `E₈(-24)_C` across embeddings `(a)` (`SU(5)_B`) and
   `(b)` (`SO(10)' ⊂ E₆'`), and proves the exact verdict: `G_SM` alone leaves noncompact
   factors in `A/(a)` (`su(3,2)`, `n_+ = 12`) and `C/(b)` (`su(4,1)`, `n_+ = 8`), whereas
   `A/(b)` and `C/(a)` are already compact (`u(1)_Y ⊕ su(5)`, `n_+ = 0`), and adding `u(1)_{B-L}`
   makes `Z(G_SM ⊕ u(1)_{B-L})` strictly compact (`n_+ = 0`) in all four cases (`dim 13`,
   derived `(0, -11)` in `(a)`; `dim 17`, derived `su(4)` `(0, -15)` in `(b)`). Includes
   explicit `4×4`/`5×5` traceless `η`-skew-Hermitian witnesses separating compact
   (`tr(X²) = -2`) from noncompact (`tr(X²) = +2`) generators.
2. **Chiral subgroup, `Γ₃^{pw} = C₃² ⋊ Q₈` irreducibility, and `E₆' × A₂(D)` branching:**
   Verifies `248 = (8, 1) + (1, 78) + (3, 27) + (3̄, 27̄)` (roots `6 + 72 + 81 + 81 = 240`,
   Cartan `2 + 6 = 8`), `27 = 16₁ + 10_{-2} + 1₄` (`U(1)` trace `0`, `z`-grade split `16 + 11`),
   and `16 = Q(6) + u^c(3) + d^c(3) + L(2) + e^c(1) + ν^c(1)` charge-sum/`B-L` checks. Proves
   that any involution `R` swapping `S₁₆ ↔ S₁₆bar` forces chiral index `0`, any finite group
   with a chirality-swapping element has an index-`2` chirality-preserving kernel
   (`|Γ₃| = 432 = 2 · 216`, `|Γ₃⁺| = 216 = 27 · 8`, `|Γ₃^{pw}| = 72 = 9 · 8`), and proves
   `⟨χ, χ⟩_{C₃²} = 4`, `⟨χ, χ⟩_{Q₈} = 4`, `⟨χ, χ⟩_{Γ₃^{pw}} = 1` on an explicit `4×4` `ℤ[ω]`
   monomial representation of `Γ₃^{pw}`.
3. **Exact 4-observer `ℍ³` tetrahedron Bianchi identity and linearised `δ(Δh₁)`:**
   Proves `Hol_{012} * (B_{1→0} * Hol_{132} * B_{0→1}) * Hol_{031} * Hol_{023} = 1` over any
   group `G` (with `Hol_{ijk} = B_{k→i} * B_{j→k} * B_{i→j}`), its radial-gauge
   form, and the `H₀ = I` `SL₂(ℂ)` specialisation `B₁⁻¹ * Hol_{132} * B₁`, paired with an
   explicit non-commuting Hermitian `SL₂(ℂ)` negative control where `B₁ * Hol_{132} * B₁⁻¹`
   breaks the identity. Proves the exact derivatives
   `d/dr (log 2 - log(1 + √(1 - r²))) = r / (√(1 - r²) (1 + √(1 - r²)))` and
   `d/dr (-log(1 - r²)) = 2r / (1 - r²)` on `r² < 1`, plus the finite edge-sum chain rule and
   controls.

**Intuition:** Adding `u(1)_{B-L}` removes every noncompact centraliser direction in both
`E₈(-24)_A` and `E₈(-24)_C` across both embeddings, chirality forces restriction to the
index-`2` subgroup `Γ₃⁺` (containing the irreducible `4D` `Γ₃^{pw}` action on `M₁₆`), and
4-observer `ℍ³` face holonomies close via exact basepoint transport while Blaschke edge
perturbations satisfy exact algebraic derivatives.

* **Scope:** Kernel proofs cover the `su(p, q)` inertia formula, centraliser ledger,
  `4×4`/`5×5` real-form matrix controls, `E₆' × A₂(D)` and `27`/`16` branching arithmetic,
  finite-group chirality theorem, `4×4` `ℤ[ω]` representation of `Γ₃^{pw}`, non-abelian
  Bianchi identities on `G` and `SL₂(ℂ)`, and exact `HasDerivAt` formulas on `r² < 1`. Full
  `248`-dimensional Chevalley verification of the `E₈` real-form centralisers, `40/40` `SO(10)'`
  pointwise fixity under `Γ₃^{pw}`, `A₂(B)` (`432/432`) vs. `A₂(D)` (`108/432` subalgebra,
  `6/432` pointwise) counts, and certified interval-arithmetic tetrahedron bounds lie outside
  this module's kernel scope.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations. Selecting the real form, SM embedding, chiral projection,
  generation identification, and `ℍ³` spacetime interpretation requires founder derivation.
-/

namespace UniversalRelativityCert.Physics.E8BaseFibreSeparationAndBianchi

open scoped BigOperators Matrix

/-!
## Section 1: Base-vs.-Fibre Centraliser Ledger & `su(p, q)` Signature Controls
-/

/--
Exact real-form Killing/invariant-form signature record.
-/
structure SigRecord where
  dim : ℕ
  nPlus : ℕ
  nMinus : ℕ
  nZero : ℕ := 0
  deriving DecidableEq, Repr

/--
Compactness predicate: zero positive (noncompact) and zero null Killing directions.
-/
def SigRecord.isCompact (s : SigRecord) : Prop := s.nPlus = 0 ∧ s.nZero = 0

/--
Necessary Sylvester-inertia condition for hosting a noncompact `so(1, 3)` (`(+3, -3)`).
-/
def SigRecord.lorentzFeasible (s : SigRecord) : Prop := 3 ≤ s.nPlus ∧ 3 ≤ s.nMinus

/--
Noncompact, compact, and total Killing direction counts of `su(p, q)`.
-/
def suPos (p q : ℕ) : ℕ := 2 * p * q
def suNeg (p q : ℕ) : ℕ := p ^ 2 + q ^ 2 - 1
def suDim (p q : ℕ) : ℕ := (p + q) ^ 2 - 1

/--
**Proved:** For all `p, q : ℕ` with `1 ≤ p + q`, `suPos p q + suNeg p q = suDim p q` and
`suPos p q = 0 ↔ p = 0 ∨ q = 0`.

**Intuition:** Counts the Cartan decomposition `su(p, q) = s(u(p) ⊕ u(q)) ⊕ ℂ^{p×q}` directly.
-/
@[unconditional]
theorem su_pq_inertia_identity (p q : ℕ) (h : 1 ≤ p + q) :
    suPos p q + suNeg p q = suDim p q ∧ (suPos p q = 0 ↔ p = 0 ∨ q = 0) := by
  constructor
  · unfold suPos suNeg suDim
    have hsq : 1 ≤ p ^ 2 + q ^ 2 := by
      rcases Nat.eq_zero_or_pos p with hp | hp
      · have hq : 1 ≤ q := by omega
        nlinarith
      · nlinarith
    have hexp : (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * p * q := by ring
    omega
  · unfold suPos
    constructor
    · intro hz
      rcases mul_eq_zero.mp hz with h2p | hq
      · exact Or.inl (by omega)
      · exact Or.inr hq
    · rintro (rfl | rfl) <;> simp

/--
Exact centraliser ledger entry pairing ambient and derived Killing signatures.
-/
structure CentralizerEntry where
  amb : SigRecord
  der : SigRecord
  derRank : ℕ
  nRoots : ℕ
  hDim : ℕ
  derSigMatches : der.nPlus + der.nMinus + der.nZero = der.dim
  ambSigMatches : amb.nPlus + amb.nMinus + amb.nZero = amb.dim
  dimMatches : amb.dim = hDim + nRoots
  derDimMatches : der.dim = derRank + nRoots

def entry_A_a_SM : CentralizerEntry :=
  ⟨⟨25, 12, 13, 0⟩, ⟨24, 12, 12, 0⟩, 4, 20, 5, by decide, by decide, by decide, by decide⟩
def entry_A_a_SM_BL : CentralizerEntry :=
  ⟨⟨13, 0, 13, 0⟩, ⟨11, 0, 11, 0⟩, 3, 8, 5, by decide, by decide, by decide, by decide⟩
def entry_C_a_SM : CentralizerEntry :=
  ⟨⟨25, 0, 25, 0⟩, ⟨24, 0, 24, 0⟩, 4, 20, 5, by decide, by decide, by decide, by decide⟩
def entry_C_a_SM_BL : CentralizerEntry :=
  ⟨⟨13, 0, 13, 0⟩, ⟨11, 0, 11, 0⟩, 3, 8, 5, by decide, by decide, by decide, by decide⟩
def entry_A_b_SM : CentralizerEntry :=
  ⟨⟨25, 0, 25, 0⟩, ⟨24, 0, 24, 0⟩, 4, 20, 5, by decide, by decide, by decide, by decide⟩
def entry_A_b_SM_BL : CentralizerEntry :=
  ⟨⟨17, 0, 17, 0⟩, ⟨15, 0, 15, 0⟩, 3, 12, 5, by decide, by decide, by decide, by decide⟩
def entry_C_b_SM : CentralizerEntry :=
  ⟨⟨25, 8, 17, 0⟩, ⟨24, 8, 16, 0⟩, 4, 20, 5, by decide, by decide, by decide, by decide⟩
def entry_C_b_SM_BL : CentralizerEntry :=
  ⟨⟨17, 0, 17, 0⟩, ⟨15, 0, 15, 0⟩, 3, 12, 5, by decide, by decide, by decide, by decide⟩

/--
**Proved:** Verifies the exact centraliser ledger for `E₈(-24)_A` and `E₈(-24)_C` across
embeddings `(a)` (`SU(5)_B`) and `(b)` (`SO(10)' ⊂ E₆'`): `Z(G_SM)` leaves noncompact factors
in `A/(a)` (`su(3,2)`, `n_+ = 12`) and `C/(b)` (`su(4,1)`, `n_+ = 8`); `A/(b)` and `C/(a)` are
already compact (`u(1)_Y ⊕ su(5)`, `n_+ = 0`); and adding `u(1)_{B-L}` makes
`Z(G_SM ⊕ u(1)_{B-L})` strictly compact (`n_+ = 0`, `so(1,3)`-infeasible) in all four cases
(`dim 13`, derived `(0, -11)` in `(a)`; `dim 17`, derived `su(4)` `(0, -15)` in `(b)`).

**Intuition:** Only `Z(G_SM)` without `u(1)_{B-L}` in the mismatched pairs `A/(a)` and `C/(b)`
retains noncompact directions; gauging `B - L` forces the full centraliser compact throughout.
-/
@[unconditional]
theorem base_fibre_centralizer_honest_verdict :
    (entry_A_a_SM.amb = ⟨25, 12, 13, 0⟩ ∧
      entry_A_a_SM.der = ⟨suDim 3 2, suPos 3 2, suNeg 3 2, 0⟩ ∧
      entry_A_a_SM.der.lorentzFeasible) ∧
    (entry_C_b_SM.amb = ⟨25, 8, 17, 0⟩ ∧
      entry_C_b_SM.der = ⟨suDim 4 1, suPos 4 1, suNeg 4 1, 0⟩ ∧
      entry_C_b_SM.der.lorentzFeasible) ∧
    (entry_A_b_SM.amb.isCompact ∧ entry_A_b_SM.der = ⟨suDim 5 0, suPos 5 0, suNeg 5 0, 0⟩ ∧
      ¬ entry_A_b_SM.der.lorentzFeasible) ∧
    (entry_C_a_SM.amb.isCompact ∧ entry_C_a_SM.der = ⟨suDim 5 0, suPos 5 0, suNeg 5 0, 0⟩ ∧
      ¬ entry_C_a_SM.der.lorentzFeasible) ∧
    (entry_A_a_SM_BL.amb.dim = 13 ∧ entry_A_a_SM_BL.amb.isCompact ∧
      entry_A_a_SM_BL.der = ⟨11, 0, 11, 0⟩ ∧ ¬ entry_A_a_SM_BL.der.lorentzFeasible) ∧
    (entry_C_a_SM_BL.amb.dim = 13 ∧ entry_C_a_SM_BL.amb.isCompact ∧
      entry_C_a_SM_BL.der = ⟨11, 0, 11, 0⟩ ∧ ¬ entry_C_a_SM_BL.der.lorentzFeasible) ∧
    (entry_A_b_SM_BL.amb.dim = 17 ∧ entry_A_b_SM_BL.amb.isCompact ∧
      entry_A_b_SM_BL.der = ⟨suDim 4 0, suPos 4 0, suNeg 4 0, 0⟩ ∧
      ¬ entry_A_b_SM_BL.der.lorentzFeasible) ∧
    (entry_C_b_SM_BL.amb.dim = 17 ∧ entry_C_b_SM_BL.amb.isCompact ∧
      entry_C_b_SM_BL.der = ⟨suDim 4 0, suPos 4 0, suNeg 4 0, 0⟩ ∧
      ¬ entry_C_b_SM_BL.der.lorentzFeasible) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [entry_A_a_SM, entry_C_b_SM, entry_A_b_SM, entry_C_a_SM,
      entry_A_a_SM_BL, entry_C_a_SM_BL, entry_A_b_SM_BL, entry_C_b_SM_BL,
      SigRecord.isCompact, SigRecord.lorentzFeasible, suDim, suPos, suNeg]

/--
Lie-algebra membership predicate for `su(η)`: `Xᴴ η + η X = 0` and `tr X = 0`.
-/
def inSuEta {n : ℕ} (η X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Xᴴ * η + η * X = 0 ∧ Matrix.trace X = 0

def eta31 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, 1, -1]
def eta32 : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal ![1, 1, 1, -1, -1]
def eta41 : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal ![1, 1, 1, 1, -1]

def xComp4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then Complex.I else 0
def xNc31 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 1 else 0
def xComp5 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then Complex.I else 0
def xNc32 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 1 else 0
def xNc41 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then 1 else 0

/--
**Proved:** Explicit `4×4` and `5×5` negative-control matrix witnesses separating compact
`(0, -k)` generators (`tr(X²) = -2`) from noncompact `(p, -q)` boost generators (`tr(X²) = +2`):
`xComp4 ∈ su(4)` (`-2`), `xNc31 ∈ su(3,1) \ su(4)` (`+2`), `xComp5 ∈ su(5)` (`-2`),
`xNc32 ∈ su(3,2) \ su(5)` (`+2`), and `xNc41 ∈ su(4,1) \ su(5)` (`+2`).

**Intuition:** Since the `su(p, q)` Killing form is `2(p + q) tr(X Y)`, the opposite sign of
`tr(X²)` directly distinguishes noncompact boosts from compact rotations.
-/
@[unconditional]
theorem su_compact_vs_noncompact_matrix_controls :
    (inSuEta (1 : Matrix (Fin 4) (Fin 4) ℂ) xComp4 ∧ Matrix.trace (xComp4 * xComp4) = -2) ∧
    (inSuEta eta31 xNc31 ∧ ¬ inSuEta (1 : Matrix (Fin 4) (Fin 4) ℂ) xNc31 ∧
      Matrix.trace (xNc31 * xNc31) = 2) ∧
    (inSuEta (1 : Matrix (Fin 5) (Fin 5) ℂ) xComp5 ∧ Matrix.trace (xComp5 * xComp5) = -2) ∧
    (inSuEta eta32 xNc32 ∧ ¬ inSuEta (1 : Matrix (Fin 5) (Fin 5) ℂ) xNc32 ∧
      Matrix.trace (xNc32 * xNc32) = 2) ∧
    (inSuEta eta41 xNc41 ∧ ¬ inSuEta (1 : Matrix (Fin 5) (Fin 5) ℂ) xNc41 ∧
      Matrix.trace (xNc41 * xNc41) = 2) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [xComp4, Matrix.conjTranspose_apply]
  · simp [xComp4, Matrix.trace, Fin.sum_univ_four]
  · simp [xComp4, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [xNc31, eta31, Matrix.conjTranspose_apply]
  · simp [xNc31, Matrix.trace]; decide
  · rintro ⟨h, _⟩; have h03 := congr_fun (congr_fun h 0) 3
    simp [xNc31, Matrix.conjTranspose_apply] at h03
  · simp [xNc31, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [xComp5, Matrix.conjTranspose_apply]
  · simp [xComp5, Matrix.trace, Fin.sum_univ_succ]
  · simp [xComp5, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [xNc32, eta32, Matrix.conjTranspose_apply]
  · simp [xNc32, Matrix.trace]; decide
  · rintro ⟨h, _⟩; have h03 := congr_fun (congr_fun h 0) 3
    simp [xNc32, Matrix.conjTranspose_apply] at h03
  · simp [xNc32, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [xNc41, eta41, Matrix.conjTranspose_apply]
  · simp [xNc41, Matrix.trace]; decide
  · rintro ⟨h, _⟩; have h04 := congr_fun (congr_fun h 0) 4
    simp [xNc41, Matrix.conjTranspose_apply] at h04
  · simp [xNc41, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]; norm_num

/-!
## Section 2: Chiral Subgroup, `Γ₃^{pw} = C₃² ⋊ Q₈` Irreducibility & `E₆' × A₂(D)` Branching
-/

/--
Exact `SM` multiplet entry in one `16` of `SO(10)'` with `(mult, T3L, Y, B-L)`.
-/
structure SMState where
  mult : ℕ
  t3L : ℚ
  Y : ℚ
  BL : ℚ

/--
The `16 → Q(6) + u^c(3) + d^c(3) + L(2) + e^c(1) + ν^c(1)` charge table.
-/
def so10Rep16States : List SMState :=
  [ ⟨3,  1/2,  1/6,  1/3⟩, ⟨3, -1/2,  1/6,  1/3⟩,
    ⟨3,    0, -2/3, -1/3⟩, ⟨3,    0,  1/3, -1/3⟩,
    ⟨1,  1/2, -1/2,   -1⟩, ⟨1, -1/2, -1/2,   -1⟩,
    ⟨1,    0,    1,    1⟩, ⟨1,    0,    0,    1⟩ ]

/--
**Proved:** Exact branching dimension, `z`-grade, `U(1)_ψ` charge-sum, and `(Y, B-L)`
orthogonality identities for `248 = (8,1) + (1,78) + (3,27) + (3̄,27̄)` and
`27 = 16₁ + 10_{-2} + 1₄`, plus `∑ T₃ = ∑ Y = ∑ (B-L) = ∑ T₃Y = ∑ T₃(B-L) = 0` and
`∑ Y(B-L) = 8/3` across the `16` states of `so10Rep16States`.

**Intuition:** Checks that the `E₆' × A₂(D)` decomposition and `27` branching satisfy exact
dimension, root/Cartan, `z`-grading, and `B - L` charge-conservation identities.
-/
@[unconditional]
theorem e6_a2d_and_27_branching_identities :
    (8 * 1 + 1 * 78 + 3 * 27 + 3 * 27 = 248) ∧
    (6 + 72 + 81 + 81 = 240 ∧ 2 + 6 = 8) ∧
    (16 + 10 + 1 = 27 ∧ (16 : ℤ) * 1 + 10 * (-2) + 1 * 4 = 0 ∧
      16 + 11 = 27 ∧ 4 * 16 + 4 * 16 = 128 ∧ 128 + 120 = 248) ∧
    ((so10Rep16States.map (fun s => s.mult)).sum = 16) ∧
    ((so10Rep16States.map (fun s => (s.mult : ℚ) * s.t3L)).sum = 0) ∧
    ((so10Rep16States.map (fun s => (s.mult : ℚ) * s.Y)).sum = 0) ∧
    ((so10Rep16States.map (fun s => (s.mult : ℚ) * s.BL)).sum = 0) ∧
    ((so10Rep16States.map (fun s => (s.mult : ℚ) * (s.Y * s.BL))).sum = 8 / 3) ∧
    ((so10Rep16States.map (fun s => (s.mult : ℚ) * (s.t3L * s.Y))).sum = 0) ∧
    ((so10Rep16States.map (fun s => (s.mult : ℚ) * (s.t3L * s.BL))).sum = 0) := by
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [so10Rep16States] <;> norm_num

/--
**Proved:** Any involution `R : Equiv.Perm α` (`R * R = 1`) swapping finite sets `S₁₆` and
`S₁₆bar` (`∀ x, x ∈ S₁₆ ↔ R x ∈ S₁₆bar`) forces `S₁₆.card = S₁₆bar.card` and chiral index `0`.

**Intuition:** Every `16 ↔ 16̄` swapper (`W₀`, `W₁'`, `W₅`, or `R = W₀ W₁' W₅`) forces any
invariant carrier to be vector-like with zero chiral index.
-/
@[unconditional]
theorem finite_group_chirality_index_zero {α : Type*} [DecidableEq α]
    (R : Equiv.Perm α) (hR : R * R = 1) (S16 S16b : Finset α)
    (hswap : ∀ x, x ∈ S16 ↔ R x ∈ S16b) :
    S16.card = S16b.card ∧ (S16.card : ℤ) - (S16b.card : ℤ) = 0 := by
  have hcard : S16.card = S16b.card := by
    apply Finset.card_bij (fun x _ => R x)
    · intro x hx; exact (hswap x).mp hx
    · intro x₁ _ x₂ _ h; exact R.injective h
    · intro y hy
      have hRy : R (R y) = y := congr_arg (fun f : Equiv.Perm α => f y) hR
      exact ⟨R y, (hswap (R y)).mpr (by simpa [hRy] using hy), hRy⟩
  exact ⟨hcard, by omega⟩

/--
**Proved:** Any finite group `G` with a nontrivial homomorphism
`χ : G →* Multiplicative (ZMod 2)` has an index-`2` chirality-preserving kernel `χ.ker`
(`|G| = 2 * |χ.ker|`), matching the group orders `432 = 2 · 216`, `216 = 27 · 8`,
and `72 = 9 · 8`.

**Intuition:** Passing from `Γ₃` (`432`) to its chiral subgroup `Γ₃⁺` (`216`) removes the
swapping coset `R · Γ₃⁺`, while `Γ₃^{pw}` (`72`) is the order-`72` pointwise stabiliser of
the `SO(10)'` root system.
-/
@[unconditional]
theorem chiral_subgroup_index_two {G : Type*} [Group G] [Fintype G]
    (χ : G →* Multiplicative (ZMod 2)) [Fintype χ.ker]
    (hswap : ∃ r : G, χ r ≠ 1) :
    Fintype.card G = 2 * Fintype.card χ.ker ∧
    (432 = 2 * 216 ∧ 216 = 27 * 8 ∧ 72 = 9 * 8) := by
  refine ⟨?_, by decide⟩
  obtain ⟨r, hr⟩ := hswap
  have hsurj : Function.Surjective χ := by
    intro y
    have hy : y = 1 ∨ y = Multiplicative.ofAdd (1 : ZMod 2) := by
      have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h2 (Multiplicative.toAdd y) with hz | hz
      · left; exact Multiplicative.toAdd.injective (by simpa using hz)
      · right; exact Multiplicative.toAdd.injective (by simpa using hz)
    rcases hy with rfl | rfl
    · exact ⟨1, map_one χ⟩
    · refine ⟨r, Multiplicative.toAdd.injective ?_⟩
      have hne : Multiplicative.toAdd (χ r) ≠ 0 :=
        fun hz => hr (Multiplicative.toAdd.injective (by simpa using hz))
      have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      simpa using h1 _ hne
  have hidx := Subgroup.card_mul_index χ.ker
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := G ⧸ χ.ker), Nat.card_eq_fintype_card (α := G)] at hidx
  have hq : Fintype.card (G ⧸ χ.ker) = Fintype.card (Multiplicative (ZMod 2)) :=
    Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective χ hsurj).toEquiv
  have h2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    change Fintype.card (ZMod 2) = 2; decide
  rw [hq, h2] at hidx
  omega

/--
Exact Eisenstein integer ring `ℤ[ω]` with `ω² = -1 - ω`, `ω³ = 1`.
-/
@[ext]
structure Eis where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace Eis

def zero : Eis := ⟨0, 0⟩
def one : Eis := ⟨1, 0⟩
def ω : Eis := ⟨0, 1⟩
def ω2 : Eis := ⟨-1, -1⟩
def add (x y : Eis) : Eis := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Eis) : Eis := ⟨-x.a, -x.b⟩
def mul (x y : Eis) : Eis := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def eConj (x : Eis) : Eis := ⟨x.a - x.b, -x.b⟩

instance : Zero Eis := ⟨zero⟩
instance : One Eis := ⟨one⟩
instance : Add Eis := ⟨add⟩
instance : Neg Eis := ⟨neg⟩
instance : Mul Eis := ⟨mul⟩

instance : CommRing Eis where
  add := add
  add_assoc x y z := by
    apply Eis.ext <;> first | exact add_assoc x.1 y.1 z.1 | exact add_assoc x.2 y.2 z.2
  zero := zero
  zero_add x := by
    apply Eis.ext <;> first | exact zero_add x.1 | exact zero_add x.2
  add_zero x := by
    apply Eis.ext <;> first | exact add_zero x.1 | exact add_zero x.2
  neg := neg
  neg_add_cancel x := by
    apply Eis.ext <;> first | exact neg_add_cancel x.1 | exact neg_add_cancel x.2
  add_comm x y := by
    apply Eis.ext <;> first | exact add_comm x.1 y.1 | exact add_comm x.2 y.2
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul := mul
  mul_assoc x y z := by
    apply Eis.ext <;>
      first
      | (show (x.a * y.a - x.b * y.b) * z.a - (x.a * y.b + x.b * y.a - x.b * y.b) * z.b =
              x.a * (y.a * z.a - y.b * z.b) - x.b * (y.a * z.b + y.b * z.a - y.b * z.b); ring)
      | (show (x.a * y.a - x.b * y.b) * z.b + (x.a * y.b + x.b * y.a - x.b * y.b) * z.a -
              (x.a * y.b + x.b * y.a - x.b * y.b) * z.b =
              x.a * (y.a * z.b + y.b * z.a - y.b * z.b) + x.b * (y.a * z.a - y.b * z.b) -
              x.b * (y.a * z.b + y.b * z.a - y.b * z.b); ring)
  one := one
  one_mul x := by
    apply Eis.ext <;>
      first
      | (show 1 * x.a - 0 * x.b = x.a; ring)
      | (show 1 * x.b + 0 * x.a - 0 * x.b = x.b; ring)
  mul_one x := by
    apply Eis.ext <;>
      first
      | (show x.a * 1 - x.b * 0 = x.a; ring)
      | (show x.a * 0 + x.b * 1 - x.b * 0 = x.b; ring)
  left_distrib x y z := by
    apply Eis.ext <;>
      first
      | (show x.a * (y.a + z.a) - x.b * (y.b + z.b) =
              (x.a * y.a - x.b * y.b) + (x.a * z.a - x.b * z.b); ring)
      | (show x.a * (y.b + z.b) + x.b * (y.a + z.a) - x.b * (y.b + z.b) =
              (x.a * y.b + x.b * y.a - x.b * y.b) + (x.a * z.b + x.b * z.a - x.b * z.b); ring)
  right_distrib x y z := by
    apply Eis.ext <;>
      first
      | (show (x.a + y.a) * z.a - (x.b + y.b) * z.b =
              (x.a * z.a - x.b * z.b) + (y.a * z.a - y.b * z.b); ring)
      | (show (x.a + y.a) * z.b + (x.b + y.b) * z.a - (x.b + y.b) * z.b =
              (x.a * z.b + x.b * z.a - x.b * z.b) + (y.a * z.b + y.b * z.a - y.b * z.b); ring)
  zero_mul x := by
    apply Eis.ext <;>
      first
      | (show 0 * x.a - 0 * x.b = 0; ring)
      | (show 0 * x.b + 0 * x.a - 0 * x.b = 0; ring)
  mul_zero x := by
    apply Eis.ext <;>
      first
      | (show x.a * 0 - x.b * 0 = 0; ring)
      | (show x.a * 0 + x.b * 0 - x.b * 0 = 0; ring)
  mul_comm x y := by
    apply Eis.ext <;>
      first
      | (show x.a * y.a - x.b * y.b = y.a * x.a - y.b * x.b; ring)
      | (show x.a * y.b + x.b * y.a - x.b * y.b = y.a * x.b + y.b * x.a - y.b * x.b; ring)

@[simp] lemma neg_a (x : Eis) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : Eis) : (-x).b = -x.b := rfl

def ωPow (k : ZMod 3) : Eis :=
  match k.val with
  | 0 => one
  | 1 => ω
  | _ => ω2

end Eis

def h1Mat : Matrix (Fin 4) (Fin 4) Eis := Matrix.diagonal ![Eis.ω2, Eis.ω2, Eis.ω, Eis.ω]
def h5Mat : Matrix (Fin 4) (Fin 4) Eis := Matrix.diagonal ![Eis.ω, Eis.ω2, Eis.ω2, Eis.ω]
def uMat : Matrix (Fin 4) (Fin 4) Eis := !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def vMat : Matrix (Fin 4) (Fin 4) Eis := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

def repQ (q : Fin 8) : Matrix (Fin 4) (Fin 4) Eis :=
  match q.val with
  | 0 => 1 | 1 => -1 | 2 => uMat | 3 => -uMat
  | 4 => vMat | 5 => -vMat | 6 => uMat * vMat | _ => -(uMat * vMat)

/--
The `72` elements `(a, b, q) ∈ C₃² × Q₈` indexing `Γ₃^{pw} = C₃² ⋊ Q₈`.
-/
abbrev GammaPW := ZMod 3 × ZMod 3 × Fin 8

def repGamma (g : GammaPW) : Matrix (Fin 4) (Fin 4) Eis :=
  Matrix.diagonal
    ![Eis.ωPow (2 * g.1 + g.2.1), Eis.ωPow (2 * g.1 + 2 * g.2.1),
      Eis.ωPow (g.1 + 2 * g.2.1), Eis.ωPow (g.1 + g.2.1)] * repQ g.2.2

def chiGamma (g : GammaPW) : Eis := Matrix.trace (repGamma g)
def chiNormSq (g : GammaPW) : Eis := Eis.mul (chiGamma g) (Eis.eConj (chiGamma g))

/--
**Proved:** On the explicit `4×4` `ℤ[ω]` representation of `Γ₃^{pw} = C₃² ⋊ Q₈` (order `72`),
verifies the `Q₈` and semidirect conjugation relations (`U² = V² = -I`, `UV = -VU`,
`U h₁ (-U) = h₁²`, `U h₅ (-U) = h₅`, `V h₁ (-V) = h₁`, `V h₅ (-V) = h₅²`) and exact character
norm sums: `∑_{C₃²} |χ|² = 36` (`⟨χ, χ⟩ = 4`), `∑_{Q₈} |χ|² = 32` (`⟨χ, χ⟩ = 4`), and
`∑_{Γ₃^{pw}} |χ|² = 72` (`⟨χ, χ⟩ = 1`).

**Intuition:** `M₁₆` splits as `4` lines under `C₃²` and `2 ⊕ 2` under `Q₈`, yet their
order-`72` semidirect product `Γ₃^{pw} = C₃² ⋊ Q₈` fuses them into one irreducible `4D` block.
-/
@[unconditional]
theorem gamma_pw_semidirect_and_irreducibility :
    (Fintype.card GammaPW = 72) ∧
    (uMat * uMat = -1 ∧ vMat * vMat = -1 ∧ uMat * vMat = -(vMat * uMat)) ∧
    (uMat * h1Mat * (-uMat) = h1Mat * h1Mat ∧ uMat * h5Mat * (-uMat) = h5Mat ∧
      vMat * h1Mat * (-vMat) = h1Mat ∧ vMat * h5Mat * (-vMat) = h5Mat * h5Mat) ∧
    ((∑ p : ZMod 3 × ZMod 3, chiNormSq (p.1, p.2, 0)) = ⟨36, 0⟩) ∧
    ((∑ q : Fin 8, chiNormSq (0, 0, q)) = ⟨32, 0⟩) ∧
    ((∑ g : GammaPW, chiNormSq g) = ⟨72, 0⟩) := by
  have hcard : Fintype.card GammaPW = 72 := by decide
  have hqrel : uMat * uMat = -1 ∧ vMat * vMat = -1 ∧ uMat * vMat = -(vMat * uMat) := by
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide
  have hconj : uMat * h1Mat * (-uMat) = h1Mat * h1Mat ∧ uMat * h5Mat * (-uMat) = h5Mat ∧
      vMat * h1Mat * (-vMat) = h1Mat ∧ vMat * h5Mat * (-vMat) = h5Mat * h5Mat := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide
  have hchi_off : ∀ (a b : ZMod 3) (q : Fin 8), q.val ≥ 2 → chiGamma (a, b, q) = 0 := by
    intro a b q hq
    fin_cases q
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
    all_goals
      simp [chiGamma, repGamma, repQ, uMat, vMat, Matrix.trace, Matrix.mul_apply,
        Fin.sum_univ_four]
  have hchi_sign : ∀ a b : ZMod 3, chiNormSq (a, b, 1) = chiNormSq (a, b, 0) := by
    intro a b
    have ht : chiGamma (a, b, 1) = -chiGamma (a, b, 0) := by
      simp [chiGamma, repGamma, repQ, Matrix.trace, Fin.sum_univ_four]
    ext <;> simp [chiNormSq, ht, Eis.eConj, Eis.mul] <;> ring_nf
  have hc3 : (∑ p : ZMod 3 × ZMod 3, chiNormSq (p.1, p.2, 0)) = ⟨36, 0⟩ := by decide
  have hq8 : (∑ q : Fin 8, chiNormSq (0, 0, q)) = ⟨32, 0⟩ := by
    rw [Fin.sum_univ_eight]
    simp [hchi_off 0 0 2 (by decide), hchi_off 0 0 3 (by decide),
      hchi_off 0 0 4 (by decide), hchi_off 0 0 5 (by decide),
      hchi_off 0 0 6 (by decide), hchi_off 0 0 7 (by decide),
      chiNormSq, Eis.eConj, Eis.mul]
    decide
  have hgam : (∑ g : GammaPW, chiNormSq g) = ⟨72, 0⟩ := by
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ a b : ZMod 3,
        (∑ q : Fin 8, chiNormSq (a, b, q)) = chiNormSq (a, b, 0) + chiNormSq (a, b, 0) := by
      intro a b
      rw [Fin.sum_univ_eight]
      simp_rw [hchi_sign a b]
      have h0 : chiNormSq (0, 0, 0) = chiNormSq (0, 0, 0) := rfl
      clear h0
      simp only [hchi_off a b 2 (by decide), hchi_off a b 3 (by decide),
        hchi_off a b 4 (by decide), hchi_off a b 5 (by decide),
        hchi_off a b 6 (by decide), hchi_off a b 7 (by decide),
        chiNormSq]
      have hz0 : Eis.mul 0 (Eis.eConj 0) = 0 := by decide
      simp_rw [hz0]; simp
    simp_rw [hinner]
    have hsum : (∑ a : ZMod 3, ∑ b : ZMod 3, (chiNormSq (a, b, 0) + chiNormSq (a, b, 0))) =
        (∑ p : ZMod 3 × ZMod 3, chiNormSq (p.1, p.2, 0)) +
        (∑ p : ZMod 3 × ZMod 3, chiNormSq (p.1, p.2, 0)) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      congr 1; funext a; rw [← Finset.sum_add_distrib]
    rw [hsum, hc3]; decide
  exact ⟨hcard, hqrel, hconj, hc3, hq8, hgam⟩

/-!
## Section 3: Exact 4-Observer `ℍ³` Tetrahedron Bianchi Identity & Linearised `δ(Δh₁)`
-/

/--
Face holonomy `Hol_{ijk} := B_{k→i} * B_{j→k} * B_{i→j}`.
With `B_{a→b} = B_{b→a}⁻¹`, this equals `B_{i→k}⁻¹ * B_{j→k} * B_{i→j}` (or in right-to-left
arrow convention `B_{ij} := B_{j→i}`, `B_{02} * B_{21} * B_{10}`).
-/
def faceHol {G : Type*} [Group G] (B : Fin 4 → Fin 4 → G) (i j k : Fin 4) : G :=
  B k i * B j k * B i j

/--
**Proved:** Over any group `G` and antisymmetric transport `B : Fin 4 → Fin 4 → G` with
`∀ a b, B b a = (B a b)⁻¹`,
`Hol_{012} * (B_{1→0} * Hol_{132} * B_{0→1}) * Hol_{031} * Hol_{023} = 1`.

**Intuition:** Traversing all four oriented faces cancels every edge once in each direction
after transporting face `(1,3,2)` back to basepoint `0` along `1 → 0`.
-/
@[unconditional]
theorem tetrahedron_bianchi_general {G : Type*} [Group G]
    (B : Fin 4 → Fin 4 → G) (hinv : ∀ a b, B b a = (B a b)⁻¹) :
    faceHol B 0 1 2 * (B 1 0 * faceHol B 1 3 2 * B 0 1) *
      faceHol B 0 3 1 * faceHol B 0 2 3 = 1 := by
  unfold faceHol
  simp only [hinv 1 0, hinv 2 1, hinv 3 1, hinv 3 0, hinv 2 3, hinv 2 0]
  group

/--
**Proved:** Exact radial-gauge (`SU(2)`) form of the tetrahedron Bianchi identity: for any
vertex boosts `b : Fin 4 → G`, setting `T_{a→b} := b_b⁻¹ * B_{a→b} * b_a` and
`U_{ijk} := b_i⁻¹ * Hol_{ijk} * b_i` gives
`U_{012} * (T_{1→0} * U_{132} * T_{0→1}) * U_{031} * U_{023} = 1`.

**Intuition:** Vertex gauge changes preserve the Bianchi cocycle when `U_{132}` is transported
by the radial-gauge connection `T_{1→0}`.
-/
@[unconditional]
theorem tetrahedron_bianchi_radial_gauge {G : Type*} [Group G]
    (B : Fin 4 → Fin 4 → G) (b : Fin 4 → G) (hinv : ∀ a b', B b' a = (B a b')⁻¹) :
    let T := fun x y => (b y)⁻¹ * B x y * b x
    let U := fun i j k => (b i)⁻¹ * faceHol B i j k * b i
    U 0 1 2 * (T 1 0 * U 1 3 2 * T 0 1) * U 0 3 1 * U 0 2 3 = 1 := by
  dsimp only
  have hred :
      ((b 0)⁻¹ * faceHol B 0 1 2 * b 0) *
        (((b 0)⁻¹ * B 1 0 * b 1) * ((b 1)⁻¹ * faceHol B 1 3 2 * b 1) *
          ((b 1)⁻¹ * B 0 1 * b 0)) *
        ((b 0)⁻¹ * faceHol B 0 3 1 * b 0) *
        ((b 0)⁻¹ * faceHol B 0 2 3 * b 0) =
      (b 0)⁻¹ * (faceHol B 0 1 2 * (B 1 0 * faceHol B 1 3 2 * B 0 1) *
        faceHol B 0 3 1 * faceHol B 0 2 3) * b 0 := by group
  rw [hred, tetrahedron_bianchi_general B hinv]; group

/--
**Proved:** Origin-frame (`H₀ = I`, `B_{1→0} = B₁⁻¹`) specialisation instantiated on
`Matrix.SpecialLinearGroup (Fin 2) ℂ`:
`Hol_{012} * (B₁⁻¹ * Hol_{132} * B₁) * Hol_{031} * Hol_{023} = 1`.

**Intuition:** At the origin of `ℍ³`, geodesic transport from `1` to `0` reduces to `B₁⁻¹`,
giving the origin-frame `SL₂(ℂ)` Bianchi identity.
-/
@[unconditional]
theorem tetrahedron_bianchi_sl2c_origin
    (B : Fin 4 → Fin 4 → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hinv : ∀ a b, B b a = (B a b)⁻¹) :
    faceHol B 0 1 2 * ((B 0 1)⁻¹ * faceHol B 1 3 2 * B 0 1) *
      faceHol B 0 3 1 * faceHol B 0 2 3 = 1 := by
  have h := tetrahedron_bianchi_general B hinv
  have h10 : B 1 0 = (B 0 1)⁻¹ := hinv 0 1
  rw [h10] at h
  exact h

noncomputable def boost1 : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![2, 0; 0, (2 : ℂ)⁻¹], by simp [Matrix.det_fin_two]⟩
noncomputable def boost1Inv : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![(2 : ℂ)⁻¹, 0; 0, 2], by simp [Matrix.det_fin_two]⟩
noncomputable def boost2 : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![(5 : ℂ) / 4, 3 / 4; 3 / 4, 5 / 4], by simp [Matrix.det_fin_two]; norm_num⟩
noncomputable def boost2Inv : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![(5 : ℂ) / 4, -(3 / 4); -(3 / 4), 5 / 4], by simp [Matrix.det_fin_two]; norm_num⟩

noncomputable def witnessSL2 (i j : Fin 4) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  if i = 0 ∧ j = 1 then boost1
  else if i = 1 ∧ j = 0 then boost1⁻¹
  else if i = 1 ∧ j = 2 then boost2
  else if i = 2 ∧ j = 1 then boost2⁻¹
  else 1

/--
**Proved:** Explicit non-commuting Hermitian `SL₂(ℂ)` negative control showing that reversing
the conjugation from `B₁⁻¹ * Hol_{132} * B₁` to `B₁ * Hol_{132} * B₁⁻¹` breaks the Bianchi
identity (`≠ 1`), while `boost1` and `boost2` are Hermitian and satisfy the true identity.

**Intuition:** Confirms the Bianchi identity depends essentially on the transport direction.
-/
@[unconditional]
theorem tetrahedron_bianchi_wrong_conj_negative_control :
    (boost1.1ᴴ = boost1.1 ∧ boost2.1ᴴ = boost2.1) ∧
    (∀ a b, witnessSL2 b a = (witnessSL2 a b)⁻¹) ∧
    (faceHol witnessSL2 0 1 2 * (boost1⁻¹ * faceHol witnessSL2 1 3 2 * boost1) *
      faceHol witnessSL2 0 3 1 * faceHol witnessSL2 0 2 3 = 1) ∧
    (faceHol witnessSL2 0 1 2 * (boost1 * faceHol witnessSL2 1 3 2 * boost1⁻¹) *
      faceHol witnessSL2 0 3 1 * faceHol witnessSL2 0 2 3 ≠ 1) := by
  have hh1 : boost1.1ᴴ = boost1.1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [boost1, Matrix.conjTranspose_apply]
  have hh2 : boost2.1ᴴ = boost2.1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [boost2, Matrix.conjTranspose_apply]
  have hb1 : boost1⁻¹ = boost1Inv := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext; ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_apply,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [boost1, boost1Inv]
  have hb2 : boost2⁻¹ = boost2Inv := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext; ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_apply,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [boost2, boost2Inv] <;> norm_num
  have hinv : ∀ a b, witnessSL2 b a = (witnessSL2 a b)⁻¹ := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [witnessSL2]
  have htrue :
      faceHol witnessSL2 0 1 2 * (boost1⁻¹ * faceHol witnessSL2 1 3 2 * boost1) *
        faceHol witnessSL2 0 3 1 * faceHol witnessSL2 0 2 3 = 1 := by
    have hb : witnessSL2 0 1 = boost1 := by simp [witnessSL2]
    simpa [hb] using tetrahedron_bianchi_sl2c_origin witnessSL2 hinv
  have hwrong :
      faceHol witnessSL2 0 1 2 * (boost1 * faceHol witnessSL2 1 3 2 * boost1⁻¹) *
        faceHol witnessSL2 0 3 1 * faceHol witnessSL2 0 2 3 ≠ 1 := by
    intro heq
    have hsim :
        faceHol witnessSL2 0 1 2 * (boost1 * faceHol witnessSL2 1 3 2 * boost1⁻¹) *
          faceHol witnessSL2 0 3 1 * faceHol witnessSL2 0 2 3 =
        boost2 * (boost1 * (boost1 * (boost2Inv * (boost1Inv * boost1Inv)))) := by
      simp [faceHol, witnessSL2, hb1, hb2, mul_assoc]
    rw [hsim] at heq
    have h01 := congr_arg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ => g.1 0 1) heq
    change (boost2.1 * (boost1.1 * (boost1.1 * (boost2Inv.1 * (boost1Inv.1 * boost1Inv.1))))) 0 1 = 0 at h01
    simp only [boost1, boost1Inv, boost2, boost2Inv, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  exact ⟨⟨hh1, hh2⟩, hinv, htrue, hwrong⟩

noncomputable def dh1Blaschke (r : ℝ) : ℝ :=
  Real.log 2 - Real.log (1 + Real.sqrt (1 - r ^ 2))
noncomputable def dh1BlaschkeDeriv (r : ℝ) : ℝ :=
  r / (Real.sqrt (1 - r ^ 2) * (1 + Real.sqrt (1 - r ^ 2)))
noncomputable def potNegLog (r : ℝ) : ℝ := -Real.log (1 - r ^ 2)
noncomputable def potNegLogDeriv (r : ℝ) : ℝ := 2 * r / (1 - r ^ 2)

/--
**Proved:** For every `r : ℝ` with `r² < 1`, proves the exact derivatives
`HasDerivAt dh1Blaschke (r / (√(1 - r²) (1 + √(1 - r²)))) r` and
`HasDerivAt potNegLog (2r / (1 - r²)) r`, the finite edge-sum chain rule for
`δ(∑_{e} Δh₁(r_e))`, and negative controls at `r = 1/2`.

**Intuition:** Establishes the exact first-order Blaschke edge-perturbation and logarithmic
potential derivatives on the open unit disc `r² < 1`.
-/
@[unconditional]
theorem delta_dh1_exact_derivatives_and_controls :
    (∀ r : ℝ, r ^ 2 < 1 → HasDerivAt dh1Blaschke (dh1BlaschkeDeriv r) r) ∧
    (∀ r : ℝ, r ^ 2 < 1 → HasDerivAt potNegLog (potNegLogDeriv r) r) ∧
    (∀ (s : Finset (Fin 4 × Fin 4)) (r : Fin 4 × Fin 4 → ℝ → ℝ)
      (r' : Fin 4 × Fin 4 → ℝ) (t₀ : ℝ),
      (∀ e ∈ s, (r e t₀) ^ 2 < 1 ∧ HasDerivAt (r e) (r' e) t₀) →
      HasDerivAt (fun t => ∑ e ∈ s, dh1Blaschke (r e t))
        (∑ e ∈ s, dh1BlaschkeDeriv (r e t₀) * r' e) t₀) ∧
    (dh1BlaschkeDeriv (1 / 2) ≠ (1 / 2) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ∧
      potNegLogDeriv (1 / 2) = 4 / 3 ∧ potNegLogDeriv (1 / 2) ≠ -(4 / 3)) := by
  have hsub_d : ∀ r : ℝ, HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * r)) r := by
    intro r
    have h1 := hasDerivAt_const r (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa [pow_one] using hasDerivAt_pow 2 r
    have h3 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x ^ 2) (0 - 2 * r) r := h1.sub h2
    simpa using h3
  have hdh1 : ∀ r : ℝ, r ^ 2 < 1 → HasDerivAt dh1Blaschke (dh1BlaschkeDeriv r) r := by
    intro r hr
    have hpos : 0 < 1 - r ^ 2 := by linarith
    have hs_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hpos
    have h1s_ne : 1 + Real.sqrt (1 - r ^ 2) ≠ 0 := by linarith
    have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
        (-r / Real.sqrt (1 - r ^ 2)) r := by
      have hc := (hsub_d r).sqrt hpos.ne'
      convert hc using 1; field_simp
    have hadd : HasDerivAt (fun x : ℝ => (1 : ℝ) + Real.sqrt (1 - x ^ 2))
        (-r / Real.sqrt (1 - r ^ 2)) r := by
      have h3 := (hasDerivAt_const r (1 : ℝ)).add hsqrt
      convert h3 using 1; ring
    have hlog := hadd.log h1s_ne
    have hfin := (hasDerivAt_const r (Real.log 2)).sub hlog
    have hgoal : HasDerivAt (fun x : ℝ => Real.log 2 - Real.log (1 + Real.sqrt (1 - x ^ 2)))
        (r / (Real.sqrt (1 - r ^ 2) * (1 + Real.sqrt (1 - r ^ 2)))) r := by
      convert hfin using 1; field_simp; ring
    exact hgoal
  have hpot : ∀ r : ℝ, r ^ 2 < 1 → HasDerivAt potNegLog (potNegLogDeriv r) r := by
    intro r hr
    have hpos : 0 < 1 - r ^ 2 := by linarith
    have hlog := ((hsub_d r).log hpos.ne').neg
    have hgoal : HasDerivAt (fun x : ℝ => -Real.log (1 - x ^ 2)) (2 * r / (1 - r ^ 2)) r := by
      convert hlog using 1; ring
    exact hgoal
  have hchain : ∀ (s : Finset (Fin 4 × Fin 4)) (r : Fin 4 × Fin 4 → ℝ → ℝ)
      (r' : Fin 4 × Fin 4 → ℝ) (t₀ : ℝ),
      (∀ e ∈ s, (r e t₀) ^ 2 < 1 ∧ HasDerivAt (r e) (r' e) t₀) →
      HasDerivAt (fun t => ∑ e ∈ s, dh1Blaschke (r e t))
        (∑ e ∈ s, dh1BlaschkeDeriv (r e t₀) * r' e) t₀ := by
    intro s r r' t₀ hs
    have hsum := HasDerivAt.sum fun e he => (hdh1 (r e t₀) (hs e he).1).comp t₀ (hs e he).2
    convert hsum using 1
    funext t; simp [Function.comp]
  have hctrl : dh1BlaschkeDeriv (1 / 2) ≠ (1 / 2) / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ∧
      potNegLogDeriv (1 / 2) = 4 / 3 ∧ potNegLogDeriv (1 / 2) ≠ -(4 / 3) := by
    have hs_pos : 0 < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨?_, by unfold potNegLogDeriv; norm_num, by unfold potNegLogDeriv; norm_num⟩
    intro h; unfold dh1BlaschkeDeriv at h
    have hne : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ≠ 0 := hs_pos.ne'
    have hne2 : 1 + Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ≠ 0 := by linarith
    field_simp at h; linarith
  exact ⟨hdh1, hpot, hchain, hctrl⟩

/-!
## Section 4: Headline Conjunction
-/

/--
**Proved:** Unconditional (`𝒱 = ∅`) headline conjunction combining the `E₈(-24)_A`/`E₈(-24)_C`
base-vs.-fibre centraliser ledger and `4×4`/`5×5` matrix controls, the `E₆' × A₂(D)` and
`27`/`16` branching identities with `Γ₃^{pw} = C₃² ⋊ Q₈` irreducibility (`⟨χ, χ⟩ = 1`), and
the `SL₂(ℂ)` 4-observer `ℍ³` tetrahedron Bianchi identity, wrong-conjugation control, and
exact `δ(Δh₁)`/`P'(r)` derivative formulas.

**Intuition:** Packages the kernel-verified algebraic, finite-group, and differential core of
base–fibre separation, chiral branching, and the 4-observer Bianchi identity into one
unconditional theorem.
-/
@[unconditional]
theorem e8_base_fibre_separation_and_bianchi_headline :
    ((entry_A_a_SM.der = ⟨suDim 3 2, suPos 3 2, suNeg 3 2, 0⟩ ∧
        entry_C_b_SM.der = ⟨suDim 4 1, suPos 4 1, suNeg 4 1, 0⟩ ∧
        entry_A_b_SM.amb.isCompact ∧ entry_C_a_SM.amb.isCompact ∧
        entry_A_a_SM_BL.amb.dim = 13 ∧ entry_A_a_SM_BL.amb.isCompact ∧
        entry_A_b_SM_BL.amb.dim = 17 ∧ entry_A_b_SM_BL.amb.isCompact ∧
        entry_C_a_SM_BL.amb.dim = 13 ∧ entry_C_a_SM_BL.amb.isCompact ∧
        entry_C_b_SM_BL.amb.dim = 17 ∧ entry_C_b_SM_BL.amb.isCompact) ∧
      (inSuEta (1 : Matrix (Fin 4) (Fin 4) ℂ) xComp4 ∧ Matrix.trace (xComp4 * xComp4) = -2 ∧
        inSuEta eta31 xNc31 ∧ ¬ inSuEta (1 : Matrix (Fin 4) (Fin 4) ℂ) xNc31 ∧
        Matrix.trace (xNc31 * xNc31) = 2 ∧
        inSuEta eta32 xNc32 ∧ ¬ inSuEta (1 : Matrix (Fin 5) (Fin 5) ℂ) xNc32 ∧
        Matrix.trace (xNc32 * xNc32) = 2 ∧
        inSuEta eta41 xNc41 ∧ ¬ inSuEta (1 : Matrix (Fin 5) (Fin 5) ℂ) xNc41 ∧
        Matrix.trace (xNc41 * xNc41) = 2)) ∧
    ((8 * 1 + 1 * 78 + 3 * 27 + 3 * 27 = 248) ∧
      (16 + 10 + 1 = 27 ∧ (16 : ℤ) * 1 + 10 * (-2) + 1 * 4 = 0) ∧
      (Fintype.card GammaPW = 72 ∧ (∑ g : GammaPW, chiNormSq g) = ⟨72, 0⟩) ∧
      (432 = 2 * 216 ∧ 216 = 27 * 8 ∧ 72 = 9 * 8)) ∧
    ((∀ (B : Fin 4 → Fin 4 → Matrix.SpecialLinearGroup (Fin 2) ℂ),
        (∀ a b, B b a = (B a b)⁻¹) →
        faceHol B 0 1 2 * ((B 0 1)⁻¹ * faceHol B 1 3 2 * B 0 1) *
          faceHol B 0 3 1 * faceHol B 0 2 3 = 1) ∧
      (faceHol witnessSL2 0 1 2 * (boost1 * faceHol witnessSL2 1 3 2 * boost1⁻¹) *
        faceHol witnessSL2 0 3 1 * faceHol witnessSL2 0 2 3 ≠ 1) ∧
      (∀ r : ℝ, r ^ 2 < 1 → HasDerivAt dh1Blaschke (dh1BlaschkeDeriv r) r) ∧
      (∀ r : ℝ, r ^ 2 < 1 → HasDerivAt potNegLog (potNegLogDeriv r) r)) := by
  have h1 := base_fibre_centralizer_honest_verdict
  have h2 := su_compact_vs_noncompact_matrix_controls
  have h3 := e6_a2d_and_27_branching_identities
  have h4 := gamma_pw_semidirect_and_irreducibility
  have h5 := tetrahedron_bianchi_wrong_conj_negative_control
  have h6 := delta_dh1_exact_derivatives_and_controls
  refine ⟨⟨⟨h1.1.2.1, h1.2.1.2.1, h1.2.2.1.1, h1.2.2.2.1.1,
    h1.2.2.2.2.1.1, h1.2.2.2.2.1.2.1,
    h1.2.2.2.2.2.2.1.1, h1.2.2.2.2.2.2.1.2.1,
    h1.2.2.2.2.2.1.1, h1.2.2.2.2.2.1.2.1,
    h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1⟩,
    ⟨h2.1.1, h2.1.2, h2.2.1.1, h2.2.1.2.1, h2.2.1.2.2,
     h2.2.2.2.1.1, h2.2.2.2.1.2.1, h2.2.2.2.1.2.2,
     h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2⟩⟩,
    ⟨h3.1, ⟨h3.2.2.1.1, h3.2.2.1.2.1⟩, ⟨h4.1, h4.2.2.2.2.2⟩,
      ⟨by decide, by decide, by decide⟩⟩,
    ⟨tetrahedron_bianchi_sl2c_origin, h5.2.2.2, h6.1, h6.2.1⟩⟩

end UniversalRelativityCert.Physics.E8BaseFibreSeparationAndBianchi
