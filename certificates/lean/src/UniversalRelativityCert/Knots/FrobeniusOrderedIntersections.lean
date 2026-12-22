import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Lattices.OctonionsAndE8

/-!
# Degree-30 Frobenius Orbit, Level-210 Ramification, and Ordered Frobenius Intersections

**Proved:** Establishes unconditionally (`𝒱 = ∅`) two complementary arithmetic certificates:
1. **Degree-30 Frobenius-7 orbit, `U₃₀` locality equivalence, and level-210 ramification
   (`frobenius_orbit_locality_iff_and_level210`):** Constructs the degree-30 primitive CRT basis
   `B30`, pairings `H30` and `H30Minus`, cyclic shift `T30`, partial reversal `R5`, golden-scale
   operator `IInf = 1 + S5 + S5^4`, Frobenius-7 automorphism `F7Mat = I₂ ⊗ F7A4`, and all eight
   unit matrices `FqMat k` (`q ∈ {1, 7, 11, 13, 17, 19, 23, 29}`) intertwining sheet multiplication
   `B30 * FqMat k = PqSheet q * B30`. Proves `F7Mat.det = 1`, `F7Mat^4 = 1`,
   `F7Mat * T30 = T30^7 * F7Mat`, `F7Mat * IInf = (1 - IInf) * F7Mat`, `F7Mat^2 = R5`,
   `(F7Mat^2)ᵀ * H30 * (F7Mat^2) = H30Minus`, `2 • (H₁ + H₃) = G30Mat`, the fixed-frame lag table
   for `H₁, H₃` with covariant invariance vs. fixed-`b₀` lag-3 failure (`+1`), the equivalence
   `fixed-frame locality ↔ q % 5 ∈ {1, 4} ↔ FqMat k * IInf = IInf * FqMat k` across all 8 units,
   and level-210 ramification (`48` units, `|ker(m₇)| = 7`, idempotent `7⁴ ≡ 91 (mod 210)`,
   6-to-1 projection onto `8` elements of exact additive order `30`, and `37⁴ ≠ 91 (mod 210)`
   despite `37 ≡ 7 (mod 30)`).
2. **Ordered Frobenius intersection paths (`ordered_frobenius_paths_summary`):** Models ordered
   two-step Frobenius scaling paths `frobPath N p q a = (a, p*a, q*p*a)` in `ZMod N`. Proves
   endpoint commutativity (`(frobPath N p q a).2.2 = (frobPath N q p a).2.2`), strict midpoint
   separation whenever `p*a ≠ q*a` in `ZMod N`, injectivity of `p ↦ frobStep N p a` on units `a`,
   and explicit witnesses on the Penrose sky mod `5` (`(p, q) = (7, 19)` at `a = 1`: `(1, 2, 3)`
   vs. `(1, 4, 3)`) and the Eisenstein sky mod `90` (`(p, q) = (11, 41)` at `a = 1`: `(1, 11, 1)`
   vs. `(1, 41, 1)`).
3. **Headline certificate (`frobenius_ordered_intersections_headline`):** Bundles the Frobenius-7
   orbit, `U₃₀` locality equivalence, level-210 ramification, and ordered Frobenius intersection
   separation into a single unconditional theorem.

**Intuition:** Shows how the omitted prime `7` acts modulo `30` as an exact order-4 operator
exchanging the two golden scales, ties fixed-frame locality directly to scale commutation,
exhibits the 6-to-1 projection once `7` enters the level at `210`, and records why two commuting
Frobenius steps arrive at the same endpoint while keeping their traversal order visible at the
midpoint.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Knots.FrobeniusOrderedIntersections

open scoped Matrix BigOperators

/-! ## Pure-`Bool` Kernel-Fast Matrix Helpers -/

private def isMatEqF {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)

private def matMulEvalF {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℤ)
    (B : Matrix (Fin k) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j => (List.finRange k).foldl (fun acc r => acc + A i r * B r j) 0

private lemma sum_fin_eq_foldlF (n : ℕ) (f : Fin n → ℤ) :
    ∑ x : Fin n, f x = (List.finRange n).foldl (fun acc x => acc + f x) 0 := by
  have hfold : ∀ (l : List (Fin n)) (init : ℤ),
      l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih => intro init; simp [List.foldl_cons, ih, add_assoc]
  rw [hfold, zero_add, ← List.sum_toFinset _ (List.nodup_finRange n)]
  congr 1; ext x; simp

private lemma eq_of_boolF {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (h : isMatEqF A B = true) : A = B := by
  ext i j
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp hi j (List.mem_finRange j))

private lemma mat_mul_eq_evalF {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℤ)
    (B : Matrix (Fin k) (Fin n) ℤ) : A * B = matMulEvalF A B := by
  ext i j; rw [Matrix.mul_apply, sum_fin_eq_foldlF]; rfl

private lemma mul_eq_of_boolF {m k n : ℕ} {A : Matrix (Fin m) (Fin k) ℤ}
    {B : Matrix (Fin k) (Fin n) ℤ} {C : Matrix (Fin m) (Fin n) ℤ}
    (h : isMatEqF (matMulEvalF A B) C = true) : A * B = C := by
  rw [mat_mul_eq_evalF]; exact eq_of_boolF h

private def matPowEval8 (A : Matrix (Fin 8) (Fin 8) ℤ) : ℕ → Matrix (Fin 8) (Fin 8) ℤ
  | 0 => 1
  | n + 1 => matMulEvalF (matPowEval8 A n) A

private lemma matPow_eq_eval8 (A : Matrix (Fin 8) (Fin 8) ℤ) (n : ℕ) :
    A ^ n = matPowEval8 A n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, mat_mul_eq_evalF]; rfl

/-! ## Section 1: Degree-30 Primitive Basis, Pairings, Operators & Frobenius-7 Matrices -/

/-- Consecutive-difference basis vector on `ℤ/pℤ`: `d_m(r) = δ_{r, m} - δ_{r, m + 1 mod p}`. -/
def diffVec (p m r : ℕ) : ℤ :=
  if r = m then 1 else if r = (m + 1) % p then -1 else 0

/-- CRT consecutive-difference tensor basis `B30 : Matrix (Fin 30) (Fin 8) ℤ`,
with column index `k = 4 * i + j` (`i : Fin 2`, `j : Fin 4`). -/
def B30 : Matrix (Fin 30) (Fin 8) ℤ := fun x k =>
  diffVec 2 0 (x.val % 2) * diffVec 3 (k.val / 4) (x.val % 3) * diffVec 5 (k.val % 4) (x.val % 5)

/-- Lower unitriangular tensor factor `V30 = V₂ ⊗ V₃ ⊗ V₅` on `Fin 8` (reused from `OctonionsAndE8`). -/
abbrev V30 : Matrix (Fin 8) (Fin 8) ℤ := UniversalRelativityCert.Lattices.OctonionsAndE8.V30

/-- One-turn pairing `H30 := V30 + V30ᵀ` (reused from `OctonionsAndE8`). -/
abbrev H30 : Matrix (Fin 8) (Fin 8) ℤ := UniversalRelativityCert.Lattices.OctonionsAndE8.H30

/-- Transposed-`V₅` Seifert factor `V30Minus = V₂ ⊗ V₃ ⊗ V₅ᵀ`. -/
def V30Minus : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 1, -1, 0, 0, 0, 0, 0],
    ![0, 0, 1, -1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 1, -1, 0, 0],
    ![0, -1, 1, 0, 0, 1, -1, 0],
    ![0, 0, -1, 1, 0, 0, 1, -1],
    ![0, 0, 0, -1, 0, 0, 0, 1]]

/-- Complementary pairing `H30Minus := V30Minus + V30Minusᵀ`. -/
def H30Minus : Matrix (Fin 8) (Fin 8) ℤ := fun i j => V30Minus i j + V30Minus j i

/-- Explicit ambient sheet Gram matrix `G30Mat = B30ᵀ * B30 = 2 • (G₃ ⊗ G₅)`. -/
def G30Mat : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![8, -4, 0, 0, -4, 2, 0, 0],
    ![-4, 8, -4, 0, 2, -4, 2, 0],
    ![0, -4, 8, -4, 0, 2, -4, 2],
    ![0, 0, -4, 8, 0, 0, 2, -4],
    ![-4, 2, 0, 0, 8, -4, 0, 0],
    ![2, -4, 2, 0, -4, 8, -4, 0],
    ![0, 2, -4, 2, 0, -4, 8, -4],
    ![0, 0, 2, -4, 0, 0, -4, 8]]

/-- Cyclic shift `T30 = T₂ ⊗ T₃ ⊗ T₅` in the CRT consecutive-difference basis. -/
def T30 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 1, 0, 0, -1],
    ![0, 0, 0, 0, 0, 1, 0, -1],
    ![0, 0, 0, 0, 0, 0, 1, -1],
    ![0, 0, 0, 1, 0, 0, 0, -1],
    ![-1, 0, 0, 1, 1, 0, 0, -1],
    ![0, -1, 0, 1, 0, 1, 0, -1],
    ![0, 0, -1, 1, 0, 0, 1, -1]]

/-- Reversal `R30` (`x ↦ (30 - x) % 30`) in the CRT consecutive-difference basis. -/
def R30 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, -1, 0, 0, 0, 0],
    ![1, 0, -1, 0, 0, 0, 0, 0],
    ![1, -1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, -1, 0, 0, 0],
    ![1, 0, 0, -1, -1, 0, 0, 1],
    ![1, 0, -1, 0, -1, 0, 1, 0],
    ![1, -1, 0, 0, -1, 1, 0, 0]]

/-- Partial reversal `R₃` reversing the order-3 CRT coordinate `(r₂, r₃, r₅) ↦ (r₂, -r₃, r₅)`. -/
def R3 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, -1, 0, 0, 0],
    ![0, 1, 0, 0, 0, -1, 0, 0],
    ![0, 0, 1, 0, 0, 0, -1, 0],
    ![0, 0, 0, 1, 0, 0, 0, -1]]

/-- Partial reversal `R₅` reversing the order-5 CRT coordinate `(r₂, r₃, r₅) ↦ (r₂, r₃, -r₅)`. -/
def R5 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, -1, 0, 0, 0, 0],
    ![1, 0, -1, 0, 0, 0, 0, 0],
    ![1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, -1],
    ![0, 0, 0, 0, 1, 0, -1, 0],
    ![0, 0, 0, 0, 1, -1, 0, 0]]

/-- Prime first-return operator `S₅ = I₂ ⊗ I₃ ⊗ T₅` (`T₃₀⁶`). -/
def S5 : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 0, -1, 0, 0, 0, 0],
    ![1, 0, 0, -1, 0, 0, 0, 0],
    ![0, 1, 0, -1, 0, 0, 0, 0],
    ![0, 0, 1, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 1, 0, 0, -1],
    ![0, 0, 0, 0, 0, 1, 0, -1],
    ![0, 0, 0, 0, 0, 0, 1, -1]]

/-- Golden-scale operator `IInf = 1 + S₅ + S₅⁴` on `P₃₀`. -/
def IInf : Matrix (Fin 8) (Fin 8) ℤ := 1 + S5 + S5 ^ 4

/-- Elementary basis vector `e₀ = [1, 0, 0, 0, 0, 0, 0, 0]` representing `b₀`. -/
def e0Vec : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0]

/-- `4 × 4` Frobenius-7 block acting on `A₄`. -/
def F7A4 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![1, 0, -1, 1], ![0, 1, -1, 1], ![0, 1, -1, 0]]

/-- Frobenius-7 lattice automorphism `F7Mat = I₂ ⊗ F7A4` on `P₃₀`. -/
def F7Mat : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j => if i.val / 4 = j.val / 4 then F7A4 ⟨i.val % 4, by omega⟩ ⟨j.val % 4, by omega⟩ else 0

/-- The eight residue classes in `U₃₀ = (ℤ/30ℤ)ˣ`. -/
def u30Vals : Fin 8 → ℕ := ![1, 7, 11, 13, 17, 19, 23, 29]

/-- Sheet-multiplication matrix `P_q : e_x ↦ e_{q x mod 30}` on `Fin 30`. -/
def PqSheet (q : ℕ) : Matrix (Fin 30) (Fin 30) ℤ :=
  fun i j => if i.val = (q * j.val) % 30 then 1 else 0

/-- Explicit lattice matrices `F_q` for all `q ∈ u30Vals = [1, 7, 11, 13, 17, 19, 23, 29]`. -/
def FqMat : Fin 8 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 => 1
  | 1 => F7Mat
  | 2 => R3
  | 3 =>
    ![![1, 0, 0, 0, 0, 0, 0, 0],
      ![1, -1, 1, 0, 0, 0, 0, 0],
      ![1, -1, 1, -1, 0, 0, 0, 0],
      ![0, 0, 1, -1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1, -1, 1, 0],
      ![0, 0, 0, 0, 1, -1, 1, -1],
      ![0, 0, 0, 0, 0, 0, 1, -1]]
  | 4 =>
    ![![1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, -1, 1, 0, 0, 0, 0],
      ![0, 1, -1, 1, 0, 0, 0, 0],
      ![0, 1, -1, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, -1, 0, 0, 0],
      ![1, 0, -1, 1, -1, 0, 1, -1],
      ![0, 1, -1, 1, 0, -1, 1, -1],
      ![0, 1, -1, 0, 0, -1, 1, 0]]
  | 5 => R5
  | 6 =>
    ![![1, 0, 0, 0, 0, 0, 0, 0],
      ![1, -1, 1, 0, 0, 0, 0, 0],
      ![1, -1, 1, -1, 0, 0, 0, 0],
      ![0, 0, 1, -1, 0, 0, 0, 0],
      ![1, 0, 0, 0, -1, 0, 0, 0],
      ![1, -1, 1, 0, -1, 1, -1, 0],
      ![1, -1, 1, -1, -1, 1, -1, 1],
      ![0, 0, 1, -1, 0, 0, -1, 1]]
  | 7 => R30

private def IInfLiteral : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 1, 0, -1, 0, 0, 0, 0],
    ![0, 1, 1, -1, 0, 0, 0, 0],
    ![-1, 1, 1, 0, 0, 0, 0, 0],
    ![-1, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, -1],
    ![0, 0, 0, 0, 0, 1, 1, -1],
    ![0, 0, 0, 0, -1, 1, 1, 0],
    ![0, 0, 0, 0, -1, 0, 1, 0]]

private lemma IInf_eq_literal : IInf = IInfLiteral := by
  let S2 := matMulEvalF S5 S5
  have h2 : S5 ^ 2 = S2 := by rw [pow_two, mat_mul_eq_evalF]
  have h4 : S5 ^ 4 = matMulEvalF S2 S2 := by
    change S5 ^ (2 + 2) = _; rw [pow_add, h2, mat_mul_eq_evalF]
  rw [IInf, h4]
  exact eq_of_boolF (by decide)

private lemma T30_pow7_eq :
    T30 ^ 7 =
      let T2 := matMulEvalF T30 T30
      let T4 := matMulEvalF T2 T2
      let T6 := matMulEvalF T4 T2
      matMulEvalF T6 T30 := by
  let T2 := matMulEvalF T30 T30
  let T4 := matMulEvalF T2 T2
  let T6 := matMulEvalF T4 T2
  have h2 : T30 ^ 2 = T2 := by rw [pow_two, mat_mul_eq_evalF]
  have h4 : T30 ^ 4 = T4 := by change T30 ^ (2 + 2) = _; rw [pow_add, h2, mat_mul_eq_evalF]
  have h6 : T30 ^ 6 = T6 := by change T30 ^ (4 + 2) = _; rw [pow_add, h4, h2, mat_mul_eq_evalF]
  change T30 ^ (6 + 1) = _; rw [pow_add, pow_one, h6, mat_mul_eq_evalF]

private lemma det_F7Mat : F7Mat.det = 1 := by
  let C : Matrix (Fin 4) (Fin 4) ℤ := 0
  have hblk : F7Mat.submatrix (finSumFinEquiv : Fin 4 ⊕ Fin 4 → Fin 8) finSumFinEquiv =
      Matrix.fromBlocks F7A4 C C F7A4 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => fin_cases i <;> fin_cases j <;> simp [F7Mat, F7A4, Matrix.fromBlocks, finSumFinEquiv]
      | inr j => fin_cases i <;> fin_cases j <;> simp [F7Mat, C, Matrix.fromBlocks, finSumFinEquiv]
    | inr i =>
      cases j with
      | inl j => fin_cases i <;> fin_cases j <;> simp [F7Mat, C, Matrix.fromBlocks, finSumFinEquiv]
      | inr j => fin_cases i <;> fin_cases j <;> simp [F7Mat, F7A4, Matrix.fromBlocks, finSumFinEquiv]
  have hdetA4 : F7A4.det = -1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [F7A4, Matrix.det_fin_three]; decide
  have hdet : F7Mat.det = (Matrix.fromBlocks F7A4 C C F7A4).det := by
    rw [← hblk, Matrix.det_submatrix_equiv_self]
  rw [hdet, Matrix.det_fromBlocks_zero₂₁, hdetA4]; norm_num

/-! ## Section 2: Level-210 Ramification -/

private def fibList210 : ℕ → List ℕ
  | 7 => [37, 67, 97, 127, 157, 187]
  | 49 => [19, 79, 109, 139, 169, 199]
  | 77 => [17, 47, 107, 137, 167, 197]
  | 91 => [1, 31, 61, 121, 151, 181]
  | 119 => [29, 59, 89, 149, 179, 209]
  | 133 => [13, 43, 73, 103, 163, 193]
  | 161 => [11, 41, 71, 101, 131, 191]
  | 203 => [23, 53, 83, 113, 143, 173]
  | _ => []

/-- The `48` primitive residue classes `units210 = {x ∈ ZMod 210 | gcd(x.val, 210) = 1}`. -/
def units210 : Finset (ZMod 210) :=
  Finset.univ.filter fun x : ZMod 210 => Nat.Coprime x.val 210

/--
**Proved:** At level `210 = 30 · 7`, multiplication by `7` on `ZMod 210` has kernel cardinality
`7`, `(7 : ZMod 210)^4 = 91` is idempotent, `units210` consists of exactly the `48` units of
`ZMod 210`, multiplication by `91` maps `units210` 6-to-1 onto `8` elements of exact additive
order `30`, and `37` satisfies `37 % 30 = 7`, `Nat.Coprime 37 210`, yet `(37 : ZMod 210)^4 ≠ 91`.
**Intuition:** Once `7` enters the modulus, the degree-30 Frobenius-7 idempotent `91` projects
the `48` level-210 units 6-to-1 onto the `8` order-30 survivors, and lifting `7` to `37` breaks
the idempotent relation.
-/
@[unconditional]
theorem level210_ramification :
    (Finset.univ.filter fun x : ZMod 210 => (7 : ZMod 210) * x = 0).card = 7 ∧
    (7 : ZMod 210) ^ 4 = 91 ∧ (91 : ZMod 210) * 91 = 91 ∧
    units210.card = 48 ∧ (∀ x : ZMod 210, IsUnit x ↔ x ∈ units210) ∧
    (units210.image fun x : ZMod 210 => (91 : ZMod 210) * x).card = 8 ∧
    (∀ y ∈ units210.image (fun x : ZMod 210 => (91 : ZMod 210) * x),
      (units210.filter fun x : ZMod 210 => (91 : ZMod 210) * x = y).card = 6 ∧
      addOrderOf y = 30) ∧
    37 % 30 = 7 ∧ Nat.Coprime 37 210 ∧ (37 : ZMod 210) ^ 4 ≠ 91 := by
  have hker7 : (Finset.univ.filter fun x : ZMod 210 => (7 : ZMod 210) * x = 0).card = 7 := by
    have hcard : (Finset.univ.filter fun x : ZMod 210 => (7 : ZMod 210) * x = 0) =
        ({0, 30, 60, 90, 120, 150, 180} : Finset (ZMod 210)) := by
      ext x
      have hx : (7 : ZMod 210) * x = 0 ↔ 210 ∣ 7 * x.val := by
        rw [show (7 : ZMod 210) * x = ((7 * x.val : ℕ) : ZMod 210) by simp,
          ZMod.natCast_eq_zero_iff]
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), hx]
      constructor
      · intro hd
        have hd30 : 30 ∣ x.val := by omega
        have hlt : x.val < 210 := x.val_lt
        have hcases : x.val = 0 ∨ x.val = 30 ∨ x.val = 60 ∨ x.val = 90 ∨
            x.val = 120 ∨ x.val = 150 ∨ x.val = 180 := by omega
        rcases hcases with h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
          (have : x = (x.val : ZMod 210) := (ZMod.natCast_zmod_val x).symm; rw [this, h0]; simp)
      · intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hcard]; decide
  have hisu : ∀ x : ZMod 210, IsUnit x ↔ x ∈ units210 := fun x => by
    simp only [units210, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← ZMod.isUnit_iff_coprime x.val 210, ZMod.natCast_zmod_val]
  have hunits : units210.card = 48 := by
    have hbij : units210.card = (Finset.univ.filter fun u : Fin 210 => Nat.Coprime u.val 210).card := by
      refine Finset.card_bij (fun x _ => (⟨x.val, x.val_lt⟩ : Fin 210)) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ hv
        have := congrArg (fun n : Fin 210 => (n.val : ZMod 210)) hv
        simpa [ZMod.natCast_zmod_val] using this
      · intro u hu
        refine ⟨(u.val : ZMod 210), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [ZMod.val_natCast_of_lt u.isLt] using (Finset.mem_filter.mp hu).2
        · apply Fin.ext; exact ZMod.val_natCast_of_lt u.isLt
    have htot : (Finset.univ.filter fun u : Fin 210 => Nat.Coprime u.val 210).card = Nat.totient 210 := by
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.isLt, Nat.coprime_comm.mp (Finset.mem_filter.mp hu).2⟩
      · intro u₁ _ u₂ _ hv; exact Fin.ext hv
      · intro n hn
        have ⟨hlt, hcop⟩ := Finset.mem_filter.mp hn
        exact ⟨⟨n, Finset.mem_range.mp hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.coprime_comm.mp hcop⟩, rfl⟩
    rw [hbij, htot]; decide
  let imgs210 : Finset (ZMod 210) := {7, 49, 77, 91, 119, 133, 161, 203}
  have hmul91_mod : ∀ x : ℕ, (91 * x) % 210 = (91 * (x % 30)) % 210 := fun x => by omega
  have hcop_iff : ∀ x : ℕ, Nat.Coprime x 210 ↔
      (x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 11 ∨ x % 30 = 13 ∨
       x % 30 = 17 ∨ x % 30 = 19 ∨ x % 30 = 23 ∨ x % 30 = 29) ∧ x % 7 ≠ 0 := by
    intro x
    rw [show Nat.Coprime x 210 ↔ Nat.Coprime x 30 ∧ Nat.Coprime x 7 by
      rw [show (210 : ℕ) = 30 * 7 by norm_num, Nat.coprime_mul_iff_right]]
    have hc30 : Nat.Coprime x 30 ↔ Nat.Coprime (x % 30) 30 := by
      simp only [Nat.coprime_iff_gcd_eq_one]; rw [Nat.gcd_comm x, Nat.gcd_rec]
    have hc7 : Nat.Coprime x 7 ↔ Nat.Coprime (x % 7) 7 := by
      simp only [Nat.coprime_iff_gcd_eq_one]; rw [Nat.gcd_comm x, Nat.gcd_rec]
    rw [hc30, hc7]
    have h30 : ∀ r : ℕ, r < 30 → (Nat.Coprime r 30 ↔
        r = 1 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29) := by decide
    have h7 : ∀ r : ℕ, r < 7 → (Nat.Coprime r 7 ↔ r ≠ 0) := by decide
    rw [h30 (x % 30) (Nat.mod_lt _ (by omega)), h7 (x % 7) (Nat.mod_lt _ (by omega))]
  have himg_eq :
      (units210.image fun x : ZMod 210 => (91 : ZMod 210) * x) = imgs210 := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hr := (hcop_iff x.val).mp (Finset.mem_filter.mp hx).2 |>.1
      have heq : (91 : ZMod 210) * x = (((91 * (x.val % 30)) % 210 : ℕ) : ZMod 210) := by
        rw [show (91 : ZMod 210) * x = ((91 * x.val : ℕ) : ZMod 210) by simp,
          ← ZMod.natCast_mod, hmul91_mod]
      rw [heq]
      rcases hr with h | h | h | h | h | h | h | h <;> (rw [h]; decide)
    · intro hy
      have hmem : ∀ (u w : ℕ), u < 210 → Nat.Coprime u 210 → (91 * u) % 210 = w →
          (w : ZMod 210) ∈ units210.image fun x : ZMod 210 => (91 : ZMod 210) * x := by
        intro u w hlt hcop hm
        refine Finset.mem_image.mpr ⟨(u : ZMod 210), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ZMod.val_natCast_of_lt hlt] using hcop⟩
        · rw [show (91 : ZMod 210) * (u : ZMod 210) = ((91 * u : ℕ) : ZMod 210) by simp,
            ← ZMod.natCast_mod, hm]
      simp only [imgs210, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem 37 7 (by decide) (by decide) (by decide)
      · exact hmem 19 49 (by decide) (by decide) (by decide)
      · exact hmem 17 77 (by decide) (by decide) (by decide)
      · exact hmem 1 91 (by decide) (by decide) (by decide)
      · exact hmem 29 119 (by decide) (by decide) (by decide)
      · exact hmem 13 133 (by decide) (by decide) (by decide)
      · exact hmem 11 161 (by decide) (by decide) (by decide)
      · exact hmem 23 203 (by decide) (by decide) (by decide)
  have hfib_card : ∀ (w r : ℕ),
      w < 210 →
      (∀ x : ℕ, (91 * x) % 210 = w → x % 30 = r) →
      (fibList210 w).Nodup ∧ (fibList210 w).length = 6 ∧
      (∀ x ∈ fibList210 w, x < 210 ∧ Nat.Coprime x 210 ∧ (91 * x) % 210 = w) ∧
      (∀ x : ℕ, x < 210 → x % 30 = r → x % 7 ≠ 0 → x ∈ fibList210 w) →
      (units210.filter fun x : ZMod 210 => (91 : ZMod 210) * x = (w : ZMod 210)).card = 6 := by
    intro w r hwlt hmod30 ⟨hnod, hlen, hok, hfull⟩
    rw [show 6 = (fibList210 w).toFinset.card by rw [List.toFinset_card_of_nodup hnod, hlen]]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      have ⟨hxu, hxm⟩ := Finset.mem_filter.mp hx
      have hcop : Nat.Coprime x.val 210 := (Finset.mem_filter.mp hxu).2
      have hm : (91 * x.val) % 210 = w := by
        have heq : (((91 * x.val) % 210 : ℕ) : ZMod 210) = (w : ZMod 210) := by
          rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
          exact hxm
        have hv : (((91 * x.val) % 210 : ℕ) : ZMod 210).val = (w : ZMod 210).val :=
          congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hwlt] at hv
        exact hv
      exact List.mem_toFinset.mpr (hfull _ x.val_lt (hmod30 _ hm) ((hcop_iff _).mp hcop).2)
    · intro x₁ _ x₂ _ hv
      have := congrArg (fun n : ℕ => (n : ZMod 210)) hv
      simpa [ZMod.natCast_zmod_val] using this
    · intro n hn
      obtain ⟨hnlt, hcop, hm⟩ := hok n (List.mem_toFinset.mp hn)
      refine ⟨(n : ZMod 210), Finset.mem_filter.mpr ⟨?_, ?_⟩, ZMod.val_natCast_of_lt hnlt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ZMod.val_natCast_of_lt hnlt] using hcop⟩
      · rw [show (91 : ZMod 210) * (n : ZMod 210) = ((91 * n : ℕ) : ZMod 210) by simp,
          ← ZMod.natCast_mod, hm]
  have hfib_full : ∀ (w r : ℕ),
      (∀ k : Fin 7, (r + 30 * k.val) % 7 ≠ 0 → r + 30 * k.val ∈ fibList210 w) →
      ∀ x : ℕ, x < 210 → x % 30 = r → x % 7 ≠ 0 → x ∈ fibList210 w := by
    intro w r hk x hxlt hxr hx7
    have hq : x / 30 < 7 := by omega
    have hxeq : x = r + 30 * (⟨x / 30, hq⟩ : Fin 7).val := by dsimp; omega
    rw [hxeq]; exact hk ⟨x / 30, hq⟩ (by rw [← hxeq]; exact hx7)
  have haord : ∀ w : ℕ, 210 / Nat.gcd 210 w = 30 → addOrderOf (w : ZMod 210) = 30 := fun w hw => by
    rw [ZMod.addOrderOf_coe w (by decide), hw]
  have hfib_ord : ∀ y ∈ imgs210,
      (units210.filter fun x : ZMod 210 => (91 : ZMod 210) * x = y).card = 6 ∧
      addOrderOf y = 30 := by
    intro y hy
    simp only [imgs210, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hfib_card 7 7 (by decide) (fun _ h => by omega)
        ⟨by decide, by decide, by decide, hfib_full 7 7 (by decide)⟩, haord 7 (by decide)⟩
    · exact ⟨hfib_card 49 19 (by decide) (fun _ h => by omega)
        ⟨by decide, by decide, by decide, hfib_full 49 19 (by decide)⟩, haord 49 (by decide)⟩
    · exact ⟨hfib_card 77 17 (by decide) (fun _ h => by omega)
        ⟨by decide, by decide, by decide, hfib_full 77 17 (by decide)⟩, haord 77 (by decide)⟩
    · exact ⟨hfib_card 91 1 (by decide) (fun _ h => by omega)
        ⟨by decide, by decide, by decide, hfib_full 91 1 (by decide)⟩, haord 91 (by decide)⟩
    · exact ⟨hfib_card 119 29 (by decide) (fun _ h => by omega)
        ⟨by decide, by decide, by decide, hfib_full 119 29 (by decide)⟩, haord 119 (by decide)⟩
    · exact ⟨hfib_card 133 13 (by decide) (fun _ h => by omega)
        ⟨by decide, by decide, by decide, hfib_full 133 13 (by decide)⟩, haord 133 (by decide)⟩
    · exact ⟨hfib_card 161 11 (by decide) (fun _ h => by omega)
        ⟨by decide, by decide, by decide, hfib_full 161 11 (by decide)⟩, haord 161 (by decide)⟩
    · exact ⟨hfib_card 203 23 (by decide) (fun _ h => by omega)
        ⟨by decide, by decide, by decide, hfib_full 203 23 (by decide)⟩, haord 203 (by decide)⟩
  exact ⟨hker7, by decide, by decide, hunits, hisu,
    by rw [himg_eq]; decide,
    by rw [himg_eq]; exact hfib_ord,
    by decide, by decide, by decide⟩

/-! ## Section 3: Frobenius-7 Orbit & `U₃₀` Locality Equivalence -/

/--
**Proved:** Complete Frobenius-7 orbit, `U₃₀` locality-vs-scale-commutation equivalence, and
level-210 ramification:
1. `B30 * FqMat k = PqSheet (u30Vals k) * B30` for all `k : Fin 8`; `F7Mat.det = 1`, `F7Mat ^ 4 = 1`,
   `F7Mat * T30 = T30 ^ 7 * F7Mat`, `F7Mat * IInf = (1 - IInf) * F7Mat`, `F7Mat ^ 2 = R5`,
   `(F7Mat ^ 2)ᵀ * H30 * (F7Mat ^ 2) = H30Minus`, and `2 • (H1 + H3) = G30Mat`.
2. Exact fixed-frame lag table for `H_j = (F7Mat ^ j)ᵀ * H30 * (F7Mat ^ j)` at `k = 0..4`
   (`H₁` lag-2 `= +1`, `H₃` lag-2 `= -1`), covariant invariance for `(F7Mat⁻¹ b₀, F7Mat⁻¹ T F7Mat)`,
   and fixed-`b₀` lag-3 failure (`+1`) when only `T` is transported.
3. For every `k : Fin 8` (`q = u30Vals k`), fixed-frame locality (`lag 2 = 0 ∧ lag 3 = 0`) holds
   iff `q % 5 = 1 ∨ q % 5 = 4` iff `FqMat k * IInf = IInf * FqMat k`.
4. All level-210 ramification properties from `level210_ramification`.
**Intuition:** Shows the next omitted prime `7` acts modulo `30` as an exact order-4 operator
exchanging the two golden scales, tying fixed-frame locality directly to scale commutation, and
exhibits the 6-to-1 recurrent projection once `7` enters the level at `210`.
-/
@[unconditional]
theorem frobenius_orbit_locality_iff_and_level210 :
    let H1 := F7Matᵀ * H30 * F7Mat
    let H3 := (F7Mat ^ 3)ᵀ * H30 * (F7Mat ^ 3)
    (∀ k : Fin 8, (B30 : Matrix (Fin 30) (Fin 8) ℤ) * FqMat k = PqSheet (u30Vals k) * B30) ∧
    (F7Mat.det = 1 ∧ F7Mat ^ 4 = 1 ∧ F7Mat * T30 = T30 ^ 7 * F7Mat ∧
      F7Mat * IInf = (1 - IInf) * F7Mat ∧ F7Mat ^ 2 = R5 ∧
      (F7Mat ^ 2)ᵀ * H30 * (F7Mat ^ 2) = H30Minus ∧ (2 : ℤ) • (H1 + H3) = G30Mat) ∧
    ((∀ k : Fin 5, e0Vec ⬝ᵥ (H1 * T30 ^ k.val).mulVec e0Vec = ![2, -1, 1, 0, 0] k) ∧
      (∀ k : Fin 5, e0Vec ⬝ᵥ (H3 * T30 ^ k.val).mulVec e0Vec = ![2, 0, -1, 0, 1] k) ∧
      (let b1 := (F7Mat ^ 3).mulVec e0Vec
       let T1 := F7Mat ^ 3 * T30 * F7Mat
       (∀ k : Fin 5, b1 ⬝ᵥ (H1 * T1 ^ k.val).mulVec b1 = ![2, -1, 0, 0, 0] k) ∧
       e0Vec ⬝ᵥ (H1 * T1 ^ 3).mulVec e0Vec = 1)) ∧
    (∀ k : Fin 8,
      let Hq := (FqMat k)ᵀ * H30 * FqMat k
      ((e0Vec ⬝ᵥ (Hq * T30 ^ 2).mulVec e0Vec = 0 ∧ e0Vec ⬝ᵥ (Hq * T30 ^ 3).mulVec e0Vec = 0) ↔
        (u30Vals k % 5 = 1 ∨ u30Vals k % 5 = 4)) ∧
      ((FqMat k * IInf = IInf * FqMat k) ↔ (u30Vals k % 5 = 1 ∨ u30Vals k % 5 = 4))) ∧
    ((Finset.univ.filter fun x : ZMod 210 => (7 : ZMod 210) * x = 0).card = 7 ∧
      (7 : ZMod 210) ^ 4 = 91 ∧ (91 : ZMod 210) * 91 = 91 ∧
      units210.card = 48 ∧ (∀ x : ZMod 210, IsUnit x ↔ x ∈ units210) ∧
      (units210.image fun x : ZMod 210 => (91 : ZMod 210) * x).card = 8 ∧
      (∀ y ∈ units210.image (fun x : ZMod 210 => (91 : ZMod 210) * x),
        (units210.filter fun x : ZMod 210 => (91 : ZMod 210) * x = y).card = 6 ∧
        addOrderOf y = 30) ∧
      37 % 30 = 7 ∧ Nat.Coprime 37 210 ∧ (37 : ZMod 210) ^ 4 ≠ 91) := by
  have hinter : ∀ k : Fin 8,
      (B30 : Matrix (Fin 30) (Fin 8) ℤ) * FqMat k = PqSheet (u30Vals k) * B30 := by
    intro k
    rw [mat_mul_eq_evalF B30 (FqMat k), mat_mul_eq_evalF (PqSheet (u30Vals k)) B30]
    fin_cases k <;> exact eq_of_boolF (by decide)
  let F2 := matMulEvalF F7Mat F7Mat
  let F3 := matMulEvalF F2 F7Mat
  have hF2 : F7Mat ^ 2 = F2 := by rw [pow_two, mat_mul_eq_evalF]
  have hF3 : F7Mat ^ 3 = F3 := by
    change F7Mat ^ (2 + 1) = _; rw [pow_add, pow_one, hF2, mat_mul_eq_evalF]
  have hF4 : F7Mat ^ 4 = 1 := by
    change F7Mat ^ (2 + 2) = 1; rw [pow_add, hF2]; exact mul_eq_of_boolF (by decide)
  have hF7T : F7Mat * T30 = T30 ^ 7 * F7Mat := by
    rw [T30_pow7_eq, mat_mul_eq_evalF F7Mat T30, mat_mul_eq_evalF _ F7Mat]
    exact eq_of_boolF (by decide)
  have hF7I : F7Mat * IInf = (1 - IInf) * F7Mat := by
    rw [IInf_eq_literal, mat_mul_eq_evalF F7Mat IInfLiteral, mat_mul_eq_evalF (1 - IInfLiteral) F7Mat]
    exact eq_of_boolF (by decide)
  have hF2R5 : F7Mat ^ 2 = R5 := by rw [hF2]; exact eq_of_boolF (by decide)
  have hF2H : (F7Mat ^ 2)ᵀ * H30 * (F7Mat ^ 2) = H30Minus := by
    rw [hF2]
    let A := matMulEvalF F2ᵀ H30
    rw [show F2ᵀ * H30 = A from mat_mul_eq_evalF F2ᵀ H30]
    exact mul_eq_of_boolF (by decide)
  let H1E := matMulEvalF (matMulEvalF F7Matᵀ H30) F7Mat
  have hH1 : F7Matᵀ * H30 * F7Mat = H1E := by
    rw [mat_mul_eq_evalF F7Matᵀ H30, mat_mul_eq_evalF _ F7Mat]
  let H3E := matMulEvalF (matMulEvalF F3ᵀ H30) F3
  have hH3 : (F7Mat ^ 3)ᵀ * H30 * (F7Mat ^ 3) = H3E := by
    rw [hF3, mat_mul_eq_evalF F3ᵀ H30, mat_mul_eq_evalF _ F3]
  have hsum : (2 : ℤ) • (F7Matᵀ * H30 * F7Mat + (F7Mat ^ 3)ᵀ * H30 * (F7Mat ^ 3)) = G30Mat := by
    rw [hH1, hH3]; exact eq_of_boolF (by decide)
  have hlags1 : ∀ k : Fin 5, e0Vec ⬝ᵥ (H1E * T30 ^ k.val).mulVec e0Vec = ![2, -1, 1, 0, 0] k := by
    intro k; rw [matPow_eq_eval8 T30 k.val, mat_mul_eq_evalF H1E (matPowEval8 T30 k.val)]
    fin_cases k <;> decide
  have hlags3 : ∀ k : Fin 5, e0Vec ⬝ᵥ (H3E * T30 ^ k.val).mulVec e0Vec = ![2, 0, -1, 0, 1] k := by
    intro k; rw [matPow_eq_eval8 T30 k.val, mat_mul_eq_evalF H3E (matPowEval8 T30 k.val)]
    fin_cases k <;> decide
  let T1E := matMulEvalF (matMulEvalF F3 T30) F7Mat
  have hT1 : F7Mat ^ 3 * T30 * F7Mat = T1E := by
    rw [hF3, mat_mul_eq_evalF F3 T30, mat_mul_eq_evalF _ F7Mat]
  have hcov : ∀ k : Fin 5,
      (F3.mulVec e0Vec) ⬝ᵥ (H1E * T1E ^ k.val).mulVec (F3.mulVec e0Vec) = ![2, -1, 0, 0, 0] k := by
    intro k; rw [matPow_eq_eval8 T1E k.val, mat_mul_eq_evalF H1E (matPowEval8 T1E k.val)]
    fin_cases k <;> decide
  have hbad : e0Vec ⬝ᵥ (H1E * T1E ^ 3).mulVec e0Vec = 1 := by
    rw [matPow_eq_eval8 T1E 3, mat_mul_eq_evalF H1E (matPowEval8 T1E 3)]; decide
  have hU30 : ∀ k : Fin 8,
      let Hq := (FqMat k)ᵀ * H30 * FqMat k
      ((e0Vec ⬝ᵥ (Hq * T30 ^ 2).mulVec e0Vec = 0 ∧ e0Vec ⬝ᵥ (Hq * T30 ^ 3).mulVec e0Vec = 0) ↔
        (u30Vals k % 5 = 1 ∨ u30Vals k % 5 = 4)) ∧
      ((FqMat k * IInf = IInf * FqMat k) ↔ (u30Vals k % 5 = 1 ∨ u30Vals k % 5 = 4)) := by
    intro k
    have hquad : ∀ (F H M : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ),
        v ⬝ᵥ ((Fᵀ * H * F) * M).mulVec v =
          (F.mulVec v) ⬝ᵥ H.mulVec (F.mulVec (M.mulVec v)) := fun F H M v => by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    let v2 : Fin 8 → ℤ := fun i => (T30.mulVec (T30.mulVec e0Vec)) i
    let v3 : Fin 8 → ℤ := fun i => (T30.mulVec v2) i
    have hv2_eq : (T30 ^ 2).mulVec e0Vec = v2 := by
      rw [pow_two, ← Matrix.mulVec_mulVec]
    have hv3_eq : (T30 ^ 3).mulVec e0Vec = v3 := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, hv2_eq]
    dsimp only
    constructor
    · rw [hquad, hquad, hv2_eq, hv3_eq]
      fin_cases k <;> decide
    · have hbool : ∀ j : Fin 8,
          (isMatEqF (matMulEvalF (FqMat j) IInfLiteral) (matMulEvalF IInfLiteral (FqMat j)) = true) ↔
            (u30Vals j % 5 = 1 ∨ u30Vals j % 5 = 4) := by
        intro j; fin_cases j <;> decide
      have heq_iff : (FqMat k * IInf = IInf * FqMat k) ↔
          isMatEqF (matMulEvalF (FqMat k) IInfLiteral) (matMulEvalF IInfLiteral (FqMat k)) = true := by
        rw [IInf_eq_literal, mat_mul_eq_evalF (FqMat k) IInfLiteral, mat_mul_eq_evalF IInfLiteral (FqMat k)]
        constructor
        · intro h
          rw [h]
          exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => decide_eq_true rfl
        · exact eq_of_boolF
      exact heq_iff.trans (hbool k)
  refine ⟨hinter,
    ⟨det_F7Mat, hF4, hF7T, hF7I, hF2R5, hF2H, hsum⟩,
    ⟨fun k => by rw [hH1]; exact hlags1 k,
     fun k => by rw [hH3]; exact hlags3 k,
     fun k => by rw [hH1, hT1, hF3]; exact hcov k,
     by rw [hH1, hT1]; exact hbad⟩,
    hU30,
    level210_ramification⟩

/-! ## Section 4: Ordered Frobenius Intersection Paths -/

/-- A single Frobenius scaling step `a ↦ p · a` in `ZMod N`. -/
def frobStep (N : ℕ) (p : ℕ) (a : ZMod N) : ZMod N :=
  (p : ZMod N) * a

/-- Ordered two-step Frobenius intersection path `(a, p·a, q·p·a)` in `ZMod N`. -/
def frobPath (N p q : ℕ) (a : ZMod N) : ZMod N × ZMod N × ZMod N :=
  (a, frobStep N p a, frobStep N q (frobStep N p a))

/--
**Proved:** For all `N p q : ℕ` and `a : ZMod N`, the two ordered Frobenius paths `frobPath N p q a`
and `frobPath N q p a` share the exact same terminal endpoint `(p * q : ZMod N) * a`.
**Intuition:** Multiplication in `ZMod N` commutes, so the two sides of a Frobenius square meet at
the same corner regardless of traversal order.
-/
@[unconditional]
theorem frobPath_endpoint_comm (N p q : ℕ) (a : ZMod N) :
    (frobPath N p q a).2.2 = (frobPath N q p a).2.2 := by
  simp only [frobPath, frobStep]
  ring

/--
**Proved:** Whenever `(p : ZMod N) * a ≠ (q : ZMod N) * a`, the ordered Frobenius paths
`frobPath N p q a` and `frobPath N q p a` are strictly distinct.
**Intuition:** Even though the composite endpoint forgets the order of steps, the intermediate
midpoint detects which Frobenius step was taken first.
-/
@[unconditional]
theorem frobPath_midpoint_separates {N p q : ℕ} {a : ZMod N}
    (h : (p : ZMod N) * a ≠ (q : ZMod N) * a) :
    frobPath N p q a ≠ frobPath N q p a := by
  intro heq
  exact h (congrArg (fun t => t.2.1) heq)

/--
**Proved:** Whenever `a : ZMod N` is a unit and `(p : ZMod N) ≠ (q : ZMod N)`, the ordered
Frobenius paths `frobPath N p q a` and `frobPath N q p a` are distinct.
**Intuition:** Multiplication by a unit preserves distinctness of step multipliers at the midpoint.
-/
@[unconditional]
theorem frobPath_unit_separates {N p q : ℕ} {a : ZMod N} (ha : IsUnit a)
    (hpq : (p : ZMod N) ≠ (q : ZMod N)) :
    frobPath N p q a ≠ frobPath N q p a :=
  frobPath_midpoint_separates fun hmul => hpq (ha.mul_right_cancel hmul)

/--
**Proved:** On the Penrose sky `ZMod 5` with `(p, q) = (7, 19)` at `a = 1`, we have
`frobPath 5 7 19 1 = (1, 2, 3)` and `frobPath 5 19 7 1 = (1, 4, 3)` (same endpoint `3`, distinct
midpoints `2 ≠ 4`); and on the Eisenstein sky `ZMod 90` with `(p, q) = (11, 41)` at `a = 1`, we
have `frobPath 90 11 41 1 = (1, 11, 1)` and `frobPath 90 41 11 1 = (1, 41, 1)` (same endpoint `1`,
distinct midpoints `11 ≠ 41`).
**Intuition:** Concrete Penrose (`mod 5`) and Eisenstein (`mod 90`) commuting squares whose two
sides land at the same vertex while remaining distinguished by their intermediate vertices.
-/
@[unconditional]
theorem frobPath_penrose_and_eisenstein_witnesses :
    (frobPath 5 7 19 1 = (1, 2, 3) ∧
      frobPath 5 19 7 1 = (1, 4, 3) ∧
      (frobPath 5 7 19 1).2.2 = (frobPath 5 19 7 1).2.2 ∧
      (frobPath 5 7 19 1).2.1 ≠ (frobPath 5 19 7 1).2.1 ∧
      frobPath 5 7 19 1 ≠ frobPath 5 19 7 1) ∧
    (frobPath 90 11 41 1 = (1, 11, 1) ∧
      frobPath 90 41 11 1 = (1, 41, 1) ∧
      (frobPath 90 11 41 1).2.2 = (frobPath 90 41 11 1).2.2 ∧
      (frobPath 90 11 41 1).2.1 ≠ (frobPath 90 41 11 1).2.1 ∧
      frobPath 90 11 41 1 ≠ frobPath 90 41 11 1) := by
  have hp1 : frobPath 5 7 19 1 = (1, 2, 3) := by decide
  have hp2 : frobPath 5 19 7 1 = (1, 4, 3) := by decide
  have he1 : frobPath 90 11 41 1 = (1, 11, 1) := by decide
  have he2 : frobPath 90 41 11 1 = (1, 41, 1) := by decide
  exact ⟨⟨hp1, hp2, frobPath_endpoint_comm 5 7 19 1,
      by rw [hp1, hp2]; decide,
      frobPath_midpoint_separates (by decide)⟩,
    ⟨he1, he2, frobPath_endpoint_comm 90 11 41 1,
      by rw [he1, he2]; decide,
      frobPath_midpoint_separates (by decide)⟩⟩

/-! ## Section 5: Headline Certificate -/

/--
**Proved:** Unconditional standalone certificate uniting:
1. the degree-30 Frobenius-7 orbit (`F7Mat.det = 1`, `F7Mat^4 = 1`, `F7Mat * T30 = T30^7 * F7Mat`,
   `F7Mat * IInf = (1 - IInf) * F7Mat`, `F7Mat^2 = R5`), `U₃₀` fixed-frame locality equivalence
   (`locality ↔ q % 5 ∈ {1, 4} ↔ Fq * IInf = IInf * Fq`), and level-210 ramification (`48` units,
   `7^4 = 91`, `37 % 30 = 7`, `37^4 ≠ 91`);
2. ordered Frobenius path endpoint commutativity and midpoint separation for general `(N, p, q, a)`;
3. explicit Penrose (`mod 5`, `(7, 19)`) and Eisenstein (`mod 90`, `(11, 41)`) path witnesses.
**Intuition:** Summarizes how the Frobenius-7 orbit couples arithmetic scaling, golden-scale
commutation, and locality at level `30` (and ramification at `210`), while ordered intersection
paths retain traversal order at the midpoint even when the endpoint commutes.
-/
@[unconditional]
theorem frobenius_ordered_intersections_headline :
    (F7Mat.det = 1 ∧ F7Mat ^ 4 = 1 ∧ F7Mat * T30 = T30 ^ 7 * F7Mat ∧
      F7Mat * IInf = (1 - IInf) * F7Mat ∧ F7Mat ^ 2 = R5) ∧
    (∀ k : Fin 8,
      let Hq := (FqMat k)ᵀ * H30 * FqMat k
      ((e0Vec ⬝ᵥ (Hq * T30 ^ 2).mulVec e0Vec = 0 ∧ e0Vec ⬝ᵥ (Hq * T30 ^ 3).mulVec e0Vec = 0) ↔
        (u30Vals k % 5 = 1 ∨ u30Vals k % 5 = 4)) ∧
      ((FqMat k * IInf = IInf * FqMat k) ↔ (u30Vals k % 5 = 1 ∨ u30Vals k % 5 = 4))) ∧
    (units210.card = 48 ∧ (7 : ZMod 210) ^ 4 = 91 ∧ 37 % 30 = 7 ∧ (37 : ZMod 210) ^ 4 ≠ 91) ∧
    (∀ (N p q : ℕ) (a : ZMod N), (frobPath N p q a).2.2 = (frobPath N q p a).2.2) ∧
    (∀ (N p q : ℕ) (a : ZMod N),
      (p : ZMod N) * a ≠ (q : ZMod N) * a → frobPath N p q a ≠ frobPath N q p a) ∧
    (frobPath 5 7 19 1 = (1, 2, 3) ∧ frobPath 5 19 7 1 = (1, 4, 3) ∧
      frobPath 90 11 41 1 = (1, 11, 1) ∧ frobPath 90 41 11 1 = (1, 41, 1)) := by
  obtain ⟨_, ⟨hdet, hF4, hF7T, hF7I, hF2R5, _, _⟩, _, hU30, _⟩ :=
    frobenius_orbit_locality_iff_and_level210
  obtain ⟨_, h7p4, _, hunits, _, _, _, h37m, _, h37ne⟩ := level210_ramification
  obtain ⟨⟨hp1, hp2, _⟩, ⟨he1, he2, _⟩⟩ := frobPath_penrose_and_eisenstein_witnesses
  exact ⟨⟨hdet, hF4, hF7T, hF7I, hF2R5⟩, hU30, ⟨hunits, h7p4, h37m, h37ne⟩,
    frobPath_endpoint_comm, fun _ _ _ _ h => frobPath_midpoint_separates h, ⟨hp1, hp2, he1, he2⟩⟩

end UniversalRelativityCert.Knots.FrobeniusOrderedIntersections
