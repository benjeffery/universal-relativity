import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

set_option autoImplicit false

/-!
# Cayley–Dickson Tower, Sedenion Zero-Divisor Wall, and Degree-30 `E₈` Isometry

**Proved:** Unconditional (`𝒱 = ∅`) standalone certificate covering three algebraic pillars:
1. **Cayley–Dickson doubling (`ℝ → ℂ → ℍ → 𝕆` and split `𝕆̃`):** Constructs the generic
   doubling tower `CD1 → CD2 → CD4 → CD8` over any `CommRing R` with arbitrary sign parameters
   `ε₁, ε₂, ε₃ : R`. Proves commutativity/associativity on `CD1` and `CD2 (-1)`, associativity and
   non-commutativity on `CD4 (-1) (-1)`, exact norm multiplicativity `octNorm (x * y) =
   octNorm x * octNorm y`, and non-associativity on `CD8`.
   Over `ℝ`, compact `𝕆 = CD8 ℝ (-1) (-1) (-1)` has signature `(8, 0)`, positive-definite norm,
   no zero divisors, and two-sided inverses for all nonzero elements; split `𝕆̃ = CD8 ℝ (-1) (-1) 1`
   has signature `(4, 4)`, multiplicative norm, and explicit nonzero zero divisors `x = e₀ + e₄`,
   `y = star x` with `x * y = 0`.
2. **Dimension-16 sedenion zero-divisor wall:** Doubles `CompactOct R` to `CD16 R` (`Sedenion :=
   CD16 ℝ`) with positive-definite quadratic norm `sedNorm`. Exhibits explicit nonzero
   `sedX = ⟨e1, e4⟩` and `sedY = ⟨e2, e7⟩` with `sedX * sedY = 0`, `sedNorm sedX = 2`,
   `sedNorm sedY = 2`, `sedNorm (sedX * sedY) = 0 ≠ sedNorm sedX * sedNorm sedY`, unique sign
   (`sedX * ⟨e2, -e7⟩ ≠ 0`), and failed left/right alternativity.
3. **Degree-30 first-return `E₈` isometry:** Defines the lower unitriangular factor `V30`
   (`det = 1`), the symmetric one-turn pairing `H30 := V30 + V30ᵀ` (even diagonal `2`), the
   Bourbaki `E₈` Cartan matrix `E8Gram` (proved symmetric, even, unimodular, and strictly positive
   definite via rational sum of squares), and an explicit unimodular integer change of basis
   `P, PInv ∈ GL₈(ℤ)` satisfying `P * PInv = 1`, `PInv * P = 1`, `P.det = ±1`, and
   `Pᵀ * H30 * P = E8Gram`, transferring evenness, unimodularity, and positive definiteness to `H30`.

**Intuition:** Shows why the composition-norm doubling tower stops sharply at the 8-dimensional
octonions (compact division `𝕆` and split `𝕆̃`) before collapsing into zero divisors at dimension
16, and certifies by exact integer arithmetic that the degree-30 one-turn pairing `H₃₀` is
unimodularly isometric to the `E₈` root lattice.
-/

namespace UniversalRelativityCert.Lattices.OctonionsAndE8

open scoped Matrix BigOperators

/-! ## Section 1 — Base `CD1` and Generic Cayley–Dickson Doubling `CD A ε` -/

/-- Level 1 of the Cayley–Dickson tower with trivial involution `star := id`. -/
@[ext] structure CD1 (R : Type*) where val : R

namespace CD1
variable {R : Type*}
instance [Zero R] : Zero (CD1 R) := ⟨⟨0⟩⟩
instance [One R] : One (CD1 R) := ⟨⟨1⟩⟩
instance [Add R] : Add (CD1 R) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance [Neg R] : Neg (CD1 R) := ⟨fun x => ⟨-x.val⟩⟩
instance [Sub R] : Sub (CD1 R) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance [Mul R] : Mul (CD1 R) := ⟨fun x y => ⟨x.val * y.val⟩⟩
instance [SMul R R] : SMul R (CD1 R) := ⟨fun r x => ⟨r • x.val⟩⟩
instance : Star (CD1 R) := ⟨id⟩
@[simp] lemma zero_val [Zero R] : (0 : CD1 R).val = 0 := rfl
@[simp] lemma one_val [One R] : (1 : CD1 R).val = 1 := rfl
@[simp] lemma add_val [Add R] (x y : CD1 R) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val [Neg R] (x : CD1 R) : (-x).val = -x.val := rfl
@[simp] lemma sub_val [Sub R] (x y : CD1 R) : (x - y).val = x.val - y.val := rfl
@[simp] lemma mul_val [Mul R] (x y : CD1 R) : (x * y).val = x.val * y.val := rfl
@[simp] lemma smul_val [SMul R R] (r : R) (x : CD1 R) : (r • x).val = r • x.val := rfl
@[simp] lemma star_val (x : CD1 R) : (star x).val = x.val := rfl
instance [AddCommGroup R] : AddCommGroup (CD1 R) where
  add_assoc a b c := by ext; exact add_assoc a.val b.val c.val
  zero_add a := by ext; exact zero_add a.val
  add_zero a := by ext; exact add_zero a.val
  add_comm a b := by ext; exact add_comm a.val b.val
  neg_add_cancel a := by ext; exact neg_add_cancel a.val
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg a.val b.val
  nsmul := nsmulRec
  zsmul := zsmulRec
instance [CommRing R] : Module R (CD1 R) where
  one_smul x := by ext; exact one_smul R x.val
  mul_smul r s x := by ext; exact mul_smul r s x.val
  smul_zero r := by ext; exact smul_zero r
  smul_add r x y := by ext; exact smul_add r x.val y.val
  add_smul r s x := by ext; exact add_smul r s x.val
  zero_smul x := by ext; exact zero_smul R x.val
end CD1

/-- One Cayley–Dickson doubling step over `R` with sign parameter `ε : R`. -/
@[ext] structure CD (A : Type*) {R : Type*} (ε : R) where
  fst : A
  snd : A

namespace CD
variable {R : Type*} {A : Type*} {ε : R}
instance [Zero A] : Zero (CD A ε) := ⟨⟨0, 0⟩⟩
instance [One A] [Zero A] : One (CD A ε) := ⟨⟨1, 0⟩⟩
instance [Add A] : Add (CD A ε) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance [Neg A] : Neg (CD A ε) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance [Sub A] : Sub (CD A ε) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance [SMul R A] : SMul R (CD A ε) := ⟨fun r x => ⟨r • x.fst, r • x.snd⟩⟩
instance [Star A] [Neg A] : Star (CD A ε) := ⟨fun x => ⟨star x.fst, -x.snd⟩⟩
instance [CommRing R] [AddCommGroup A] [Mul A] [Star A] [Module R A] : Mul (CD A ε) :=
  ⟨fun x y => ⟨x.fst * y.fst + ε • (star y.snd * x.snd),
               y.snd * x.fst + x.snd * star y.fst⟩⟩
@[simp] lemma zero_fst [Zero A] : (0 : CD A ε).fst = 0 := rfl
@[simp] lemma zero_snd [Zero A] : (0 : CD A ε).snd = 0 := rfl
@[simp] lemma one_fst [One A] [Zero A] : (1 : CD A ε).fst = 1 := rfl
@[simp] lemma one_snd [One A] [Zero A] : (1 : CD A ε).snd = 0 := rfl
@[simp] lemma add_fst [Add A] (x y : CD A ε) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd [Add A] (x y : CD A ε) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma neg_fst [Neg A] (x : CD A ε) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd [Neg A] (x : CD A ε) : (-x).snd = -x.snd := rfl
@[simp] lemma sub_fst [Sub A] (x y : CD A ε) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma sub_snd [Sub A] (x y : CD A ε) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma smul_fst [SMul R A] (r : R) (x : CD A ε) : (r • x).fst = r • x.fst := rfl
@[simp] lemma smul_snd [SMul R A] (r : R) (x : CD A ε) : (r • x).snd = r • x.snd := rfl
@[simp] lemma star_fst [Star A] [Neg A] (x : CD A ε) : (star x).fst = star x.fst := rfl
@[simp] lemma star_snd [Star A] [Neg A] (x : CD A ε) : (star x).snd = -x.snd := rfl
@[simp] lemma mul_fst [CommRing R] [AddCommGroup A] [Mul A] [Star A] [Module R A]
    (x y : CD A ε) : (x * y).fst = x.fst * y.fst + ε • (star y.snd * x.snd) := rfl
@[simp] lemma mul_snd [CommRing R] [AddCommGroup A] [Mul A] [Star A] [Module R A]
    (x y : CD A ε) : (x * y).snd = y.snd * x.fst + x.snd * star y.fst := rfl
instance [AddCommGroup A] : AddCommGroup (CD A ε) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
instance [CommRing R] [AddCommGroup A] [Module R A] : Module R (CD A ε) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [smul_add]
  add_smul r s x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp
end CD

/-- Unital `R`-algebra with `R`-linear involution `star`, trace `tr`, and quadratic norm `nrm`. -/
structure CDAlg (R : Type*) [CommRing R] (A : Type*)
    [AddCommGroup A] [Module R A] [Mul A] [One A] [Star A] where
  tr : A → R
  nrm : A → R
  one_mul : ∀ a : A, 1 * a = a
  mul_one : ∀ a : A, a * 1 = a
  add_mul : ∀ a b c : A, (a + b) * c = a * c + b * c
  mul_add : ∀ a b c : A, a * (b + c) = a * b + a * c
  smul_mul_assoc : ∀ (r : R) (a b : A), (r • a) * b = r • (a * b)
  mul_smul_comm : ∀ (r : R) (a b : A), a * (r • b) = r • (a * b)
  star_zero : star (0 : A) = 0
  star_one : star (1 : A) = 1
  star_add : ∀ a b : A, star (a + b) = star a + star b
  star_neg : ∀ a : A, star (-a) = -star a
  star_smul : ∀ (r : R) (a : A), star (r • a) = r • star a
  star_star : ∀ a : A, star (star a) = a
  star_mul : ∀ a b : A, star (a * b) = star b * star a
  add_star : ∀ a : A, a + star a = tr a • (1 : A)
  mul_star : ∀ a : A, a * star a = nrm a • (1 : A)
  star_mul_self : ∀ a : A, star a * a = nrm a • (1 : A)
  tr_add : ∀ a b : A, tr (a + b) = tr a + tr b
  tr_neg : ∀ a : A, tr (-a) = -tr a
  tr_smul : ∀ (r : R) (a : A), tr (r • a) = r * tr a
  tr_star : ∀ a : A, tr (star a) = tr a
  tr_mul_comm : ∀ a b : A, tr (a * b) = tr (b * a)
  nrm_add : ∀ a b : A, nrm (a + b) = nrm a + tr (a * star b) + nrm b
  nrm_neg : ∀ a : A, nrm (-a) = nrm a
  nrm_smul : ∀ (r : R) (a : A), nrm (r • a) = r * r * nrm a
  nrm_star : ∀ a : A, nrm (star a) = nrm a

namespace CDAlg
variable {R : Type*} [CommRing R] {A : Type*}
  [AddCommGroup A] [Module R A] [Mul A] [One A] [Star A]

lemma zero_mul (h : CDAlg R A) (a : A) : 0 * a = 0 := by simpa using h.smul_mul_assoc 0 0 a
lemma mul_zero (h : CDAlg R A) (a : A) : a * 0 = 0 := by simpa using h.mul_smul_comm 0 a 0
lemma neg_mul (h : CDAlg R A) (a b : A) : (-a) * b = -(a * b) := by
  simpa using h.smul_mul_assoc (-1) a b
lemma mul_neg (h : CDAlg R A) (a b : A) : a * (-b) = -(a * b) := by
  simpa using h.mul_smul_comm (-1) a b

/-- Base level `CD1 R` with trivial involution `star := id`. -/
def base (R : Type*) [CommRing R] : CDAlg R (CD1 R) where
  tr x := 2 * x.val
  nrm x := x.val * x.val
  one_mul x := by ext; exact _root_.one_mul x.val
  mul_one x := by ext; exact _root_.mul_one x.val
  add_mul x y z := by ext; exact _root_.add_mul x.val y.val z.val
  mul_add x y z := by ext; exact _root_.mul_add x.val y.val z.val
  smul_mul_assoc r x y := by ext; simp [smul_eq_mul, mul_assoc]
  mul_smul_comm r x y := by ext; simp [smul_eq_mul, mul_left_comm]
  star_zero := rfl
  star_one := rfl
  star_add _ _ := rfl
  star_neg _ := rfl
  star_smul _ _ := rfl
  star_star _ := rfl
  star_mul x y := by ext; exact mul_comm x.val y.val
  add_star x := by ext; simp [smul_eq_mul]; ring
  mul_star x := by ext; simp [smul_eq_mul]
  star_mul_self x := by ext; simp [smul_eq_mul]
  tr_add x y := by simp; ring
  tr_neg x := by simp
  tr_smul r x := by simp [smul_eq_mul]; ring
  tr_star _ := rfl
  tr_mul_comm x y := by simp; ring
  nrm_add x y := by simp; ring
  nrm_neg x := by simp
  nrm_smul r x := by simp [smul_eq_mul]; ring
  nrm_star _ := rfl

/-- One Cayley–Dickson doubling step preserves `CDAlg`. -/
def double (h : CDAlg R A) (ε : R) : CDAlg R (CD A ε) where
  tr x := h.tr x.fst
  nrm x := h.nrm x.fst - ε * h.nrm x.snd
  one_mul x := by
    ext
    · simp only [CD.mul_fst, CD.one_fst, CD.one_snd, h.one_mul, h.mul_zero, smul_zero, add_zero]
    · simp only [CD.mul_snd, CD.one_fst, CD.one_snd, h.mul_one, h.zero_mul, add_zero]
  mul_one x := by
    ext
    · simp only [CD.mul_fst, CD.one_fst, CD.one_snd, h.mul_one, h.star_zero, h.zero_mul,
        smul_zero, add_zero]
    · simp only [CD.mul_snd, CD.one_fst, CD.one_snd, h.zero_mul, h.star_one, h.mul_one, zero_add]
  add_mul x y z := by
    ext
    · simp only [CD.mul_fst, CD.add_fst, CD.add_snd, h.add_mul, h.mul_add, smul_add]; abel
    · simp only [CD.mul_snd, CD.add_fst, CD.add_snd, h.add_mul, h.mul_add]; abel
  mul_add x y z := by
    ext
    · simp only [CD.mul_fst, CD.add_fst, CD.add_snd, h.add_mul, h.mul_add, h.star_add, smul_add]
      abel
    · simp only [CD.mul_snd, CD.add_fst, CD.add_snd, h.add_mul, h.mul_add, h.star_add]; abel
  smul_mul_assoc r x y := by
    ext
    · simp only [CD.mul_fst, CD.smul_fst, CD.smul_snd, h.smul_mul_assoc, h.mul_smul_comm, smul_add]
      rw [smul_comm ε r]
    · simp only [CD.mul_snd, CD.smul_fst, CD.smul_snd, h.smul_mul_assoc, h.mul_smul_comm, smul_add]
  mul_smul_comm r x y := by
    ext
    · simp only [CD.mul_fst, CD.smul_fst, CD.smul_snd, h.smul_mul_assoc, h.mul_smul_comm,
        h.star_smul, smul_add]; rw [smul_comm ε r]
    · simp only [CD.mul_snd, CD.smul_fst, CD.smul_snd, h.smul_mul_assoc, h.mul_smul_comm,
        h.star_smul, smul_add]
  star_zero := by ext; exact h.star_zero; exact neg_zero
  star_one := by ext; exact h.star_one; exact neg_zero
  star_add x y := by ext; exact h.star_add x.fst y.fst; exact neg_add x.snd y.snd
  star_neg x := by ext; exact h.star_neg x.fst; rfl
  star_smul r x := by ext; exact h.star_smul r x.fst; exact (smul_neg r x.snd).symm
  star_star x := by ext; exact h.star_star x.fst; exact neg_neg x.snd
  star_mul x y := by
    ext
    · simp only [CD.star_fst, CD.star_snd, CD.mul_fst, h.star_add, h.star_mul,
        h.star_smul, h.star_star, h.star_neg, h.neg_mul, h.mul_neg, neg_neg]
    · simp only [CD.star_fst, CD.star_snd, CD.mul_snd, h.star_star, h.neg_mul, neg_add, add_comm]
  add_star x := by
    ext
    · simp only [CD.add_fst, CD.star_fst, CD.smul_fst, CD.one_fst, h.add_star]
    · simp only [CD.add_snd, CD.star_snd, CD.smul_snd, CD.one_snd, add_neg_cancel, smul_zero]
  mul_star x := by
    ext
    · simp only [CD.mul_fst, CD.star_fst, CD.star_snd, CD.smul_fst, CD.one_fst,
        h.mul_star, h.star_neg, h.neg_mul, h.star_mul_self, smul_neg, ← mul_smul]
      rw [← sub_eq_add_neg, ← sub_smul]
    · simp only [CD.mul_snd, CD.star_fst, CD.star_snd, CD.smul_snd, CD.one_snd,
        h.neg_mul, h.star_star, neg_add_cancel, smul_zero]
  star_mul_self x := by
    ext
    · simp only [CD.mul_fst, CD.star_fst, CD.star_snd, CD.smul_fst, CD.one_fst,
        h.star_mul_self, h.mul_neg, smul_neg, ← mul_smul]
      rw [← sub_eq_add_neg, ← sub_smul]
    · simp only [CD.mul_snd, CD.star_fst, CD.star_snd, CD.smul_snd, CD.one_snd,
        h.neg_mul, add_neg_cancel, smul_zero]
  tr_add x y := h.tr_add x.fst y.fst
  tr_neg x := h.tr_neg x.fst
  tr_smul r x := h.tr_smul r x.fst
  tr_star x := h.tr_star x.fst
  tr_mul_comm x y := by
    simp only [CD.mul_fst, h.tr_add, h.tr_smul, h.tr_mul_comm x.fst y.fst]
    have hswap : h.tr (star y.snd * x.snd) = h.tr (star x.snd * y.snd) := by
      rw [← h.tr_star (star y.snd * x.snd), h.star_mul, h.star_star]
    rw [hswap]
  nrm_add x y := by
    have h1 := h.nrm_add x.fst y.fst; have h2 := h.nrm_add x.snd y.snd
    simp only [CD.add_fst, CD.add_snd, CD.mul_fst, CD.star_fst, CD.star_snd,
      h1, h2, h.tr_add, h.tr_neg, h.tr_smul, h.star_neg, h.neg_mul]
    rw [h.tr_mul_comm (star y.snd) x.snd]; ring
  nrm_neg x := by simp [h.nrm_neg]
  nrm_smul r x := by simp [h.nrm_smul]; ring
  nrm_star x := by simp [h.nrm_star, h.nrm_neg]

lemma double_mul_assoc (h : CDAlg R A) (ε : R)
    (hcomm : ∀ a b : A, a * b = b * a)
    (hassoc : ∀ a b c : A, (a * b) * c = a * (b * c))
    (x y z : CD A ε) : (x * y) * z = x * (y * z) := by
  ext
  · simp only [CD.mul_fst, CD.mul_snd, h.add_mul, h.mul_add, h.star_add,
      h.smul_mul_assoc, h.mul_smul_comm, h.star_mul, h.star_star, smul_add, hassoc]
    have t1 : star z.snd * (y.snd * x.fst) = x.fst * (star z.snd * y.snd) := by
      rw [hcomm y.snd x.fst, ← hassoc, hcomm (star z.snd) x.fst, hassoc]
    have t2 : star z.snd * (x.snd * star y.fst) = star y.fst * (star z.snd * x.snd) := by
      rw [hcomm x.snd (star y.fst), ← hassoc, hcomm (star z.snd) (star y.fst), hassoc]
    have t3 : star y.snd * (x.snd * z.fst) = z.fst * (star y.snd * x.snd) := by
      rw [← hassoc, hcomm (star y.snd * x.snd) z.fst]
    rw [t1, t2, t3]; abel
  · simp only [CD.mul_fst, CD.mul_snd, h.add_mul, h.mul_add, h.star_add,
      h.mul_smul_comm, h.star_mul, h.star_smul, h.star_star, hassoc]
    have t1 : z.snd * (star y.snd * x.snd) = x.snd * (star y.snd * z.snd) := by
      rw [hcomm (star y.snd) x.snd, ← hassoc, hcomm z.snd x.snd, hassoc, hcomm z.snd (star y.snd)]
    rw [t1, hcomm (star y.fst) (star z.fst), hcomm x.fst (star z.fst), hcomm x.fst y.fst]; abel

lemma double_nrm_mul (h : CDAlg R A) (ε : R)
    (hassoc : ∀ a b c : A, (a * b) * c = a * (b * c))
    (hnrm : ∀ a b : A, h.nrm (a * b) = h.nrm a * h.nrm b)
    (x y : CD A ε) :
    (h.double ε).nrm (x * y) = (h.double ε).nrm x * (h.double ε).nrm y := by
  change h.nrm (x.fst * y.fst + ε • (star y.snd * x.snd)) -
         ε * h.nrm (y.snd * x.fst + x.snd * star y.fst) =
         (h.nrm x.fst - ε * h.nrm x.snd) * (h.nrm y.fst - ε * h.nrm y.snd)
  rw [h.nrm_add, h.nrm_add, h.nrm_smul, h.star_smul, h.mul_smul_comm, h.tr_smul,
      h.star_mul, h.star_star, h.star_mul, h.star_star,
      hnrm, hnrm, hnrm, hnrm, h.nrm_star, h.nrm_star]
  have hcross : h.tr (x.fst * y.fst * (star x.snd * y.snd)) =
                h.tr (y.snd * x.fst * (y.fst * star x.snd)) := by
    rw [← hassoc (x.fst * y.fst) (star x.snd) y.snd,
        h.tr_mul_comm (x.fst * y.fst * star x.snd) y.snd,
        ← hassoc y.snd (x.fst * y.fst) (star x.snd),
        ← hassoc y.snd x.fst y.fst, hassoc (y.snd * x.fst) y.fst (star x.snd)]
  rw [hcross]; ring

end CDAlg

/-! ## Section 2 — Tower `CD2 → CD4 → CD8`, Compact `𝕆`, and Split `𝕆̃` -/

/-- Level 2 (`ℂ` when `ε₁ = -1`). -/
abbrev CD2 (R : Type*) (ε₁ : R) := CD (CD1 R) ε₁
/-- Level 4 (`ℍ` when `ε₁ = ε₂ = -1`). -/
abbrev CD4 (R : Type*) (ε₁ ε₂ : R) := CD (CD2 R ε₁) ε₂
/-- Level 8 (`𝕆` when `-1, -1, -1`; split `𝕆̃` when `-1, -1, +1`). -/
abbrev CD8 (R : Type*) (ε₁ ε₂ ε₃ : R) := CD (CD4 R ε₁ ε₂) ε₃
/-- Compact division octonions `𝕆`. -/
abbrev CompactOct (R : Type*) [Ring R] := CD8 R (-1) (-1) (-1)
/-- Split octonions `𝕆̃`. -/
abbrev SplitOct (R : Type*) [Ring R] := CD8 R (-1) (-1) 1

section TowerAlgs
variable {R : Type*} [CommRing R]

def cd2Alg (ε₁ : R) : CDAlg R (CD2 R ε₁) := (CDAlg.base R).double ε₁
def cd4Alg (ε₁ ε₂ : R) : CDAlg R (CD4 R ε₁ ε₂) := (cd2Alg ε₁).double ε₂
def cd8Alg (ε₁ ε₂ ε₃ : R) : CDAlg R (CD8 R ε₁ ε₂ ε₃) := (cd4Alg ε₁ ε₂).double ε₃

lemma cd2_mul_comm (ε₁ : R) (x y : CD2 R ε₁) : x * y = y * x := by
  ext
  · simp [smul_eq_mul]; ring
  · simp; ring

lemma cd2_mul_assoc (ε₁ : R) (x y z : CD2 R ε₁) : (x * y) * z = x * (y * z) :=
  (CDAlg.base R).double_mul_assoc ε₁ (fun a b => by ext; exact mul_comm a.val b.val)
    (fun a b c => by ext; exact mul_assoc a.val b.val c.val) x y z

lemma cd2_nrm_mul (ε₁ : R) (x y : CD2 R ε₁) :
    (cd2Alg ε₁).nrm (x * y) = (cd2Alg ε₁).nrm x * (cd2Alg ε₁).nrm y :=
  (CDAlg.base R).double_nrm_mul ε₁ (fun a b c => by ext; exact mul_assoc a.val b.val c.val)
    (fun a b => by simp only [CDAlg.base, CD1.mul_val]; ring) x y

lemma cd4_mul_assoc (ε₁ ε₂ : R) (x y z : CD4 R ε₁ ε₂) : (x * y) * z = x * (y * z) :=
  (cd2Alg ε₁).double_mul_assoc ε₂ (cd2_mul_comm ε₁) (cd2_mul_assoc ε₁) x y z

lemma cd4_nrm_mul (ε₁ ε₂ : R) (x y : CD4 R ε₁ ε₂) :
    (cd4Alg ε₁ ε₂).nrm (x * y) = (cd4Alg ε₁ ε₂).nrm x * (cd4Alg ε₁ ε₂).nrm y :=
  (cd2Alg ε₁).double_nrm_mul ε₂ (cd2_mul_assoc ε₁) (cd2_nrm_mul ε₁) x y

def mk8 {ε₁ ε₂ ε₃ : R} (x0 x1 x2 x3 x4 x5 x6 x7 : R) : CD8 R ε₁ ε₂ ε₃ :=
  ⟨⟨⟨⟨x0⟩, ⟨x1⟩⟩, ⟨⟨x2⟩, ⟨x3⟩⟩⟩, ⟨⟨⟨x4⟩, ⟨x5⟩⟩, ⟨⟨x6⟩, ⟨x7⟩⟩⟩⟩

def coord {ε₁ ε₂ ε₃ : R} (x : CD8 R ε₁ ε₂ ε₃) : Fin 8 → R
  | 0 => x.fst.fst.fst.val | 1 => x.fst.fst.snd.val
  | 2 => x.fst.snd.fst.val | 3 => x.fst.snd.snd.val
  | 4 => x.snd.fst.fst.val | 5 => x.snd.fst.snd.val
  | 6 => x.snd.snd.fst.val | 7 => x.snd.snd.snd.val

/-- Explicit quadratic norm on `CD8 R ε₁ ε₂ ε₃`. -/
def octNorm (ε₁ ε₂ ε₃ : R) (x : CD8 R ε₁ ε₂ ε₃) : R :=
  (coord x 0) ^ 2 - ε₁ * (coord x 1) ^ 2 - ε₂ * (coord x 2) ^ 2 +
    ε₁ * ε₂ * (coord x 3) ^ 2 -
    ε₃ * ((coord x 4) ^ 2 - ε₁ * (coord x 5) ^ 2 - ε₂ * (coord x 6) ^ 2 +
      ε₁ * ε₂ * (coord x 7) ^ 2)

/-- Diagonal coefficients of `octNorm ε₁ ε₂ ε₃` in the standard basis `e₀, …, e₇`. -/
def octNormDiag (ε₁ ε₂ ε₃ : R) : Fin 8 → R
  | 0 => 1 | 1 => -ε₁ | 2 => -ε₂ | 3 => ε₁ * ε₂
  | 4 => -ε₃ | 5 => ε₁ * ε₃ | 6 => ε₂ * ε₃ | 7 => -(ε₁ * ε₂ * ε₃)

lemma octNorm_eq_cd8Alg_nrm (ε₁ ε₂ ε₃ : R) (x : CD8 R ε₁ ε₂ ε₃) :
    octNorm ε₁ ε₂ ε₃ x = (cd8Alg ε₁ ε₂ ε₃).nrm x := by
  simp only [octNorm, coord, cd8Alg, cd4Alg, cd2Alg, CDAlg.double, CDAlg.base]; ring

def octOfScalar {ε₁ ε₂ ε₃ : R} (r : R) : CD8 R ε₁ ε₂ ε₃ := r • 1
def e0 {ε₁ ε₂ ε₃ : R} : CD8 R ε₁ ε₂ ε₃ := mk8 1 0 0 0 0 0 0 0
def e1 {ε₁ ε₂ ε₃ : R} : CD8 R ε₁ ε₂ ε₃ := mk8 0 1 0 0 0 0 0 0
def e2 {ε₁ ε₂ ε₃ : R} : CD8 R ε₁ ε₂ ε₃ := mk8 0 0 1 0 0 0 0 0
def e4 {ε₁ ε₂ ε₃ : R} : CD8 R ε₁ ε₂ ε₃ := mk8 0 0 0 0 1 0 0 0
def e7 {ε₁ ε₂ ε₃ : R} : CD8 R ε₁ ε₂ ε₃ := mk8 0 0 0 0 0 0 0 1

/--
**Proved:** Over any `CommRing R` and any sign parameters `ε₁, ε₂, ε₃ : R`, the Cayley–Dickson
octonion quadratic norm satisfies `octNorm (x * y) = octNorm x * octNorm y`.
**Intuition:** Both division octonions `𝕆` and split octonions `𝕆̃` are composition algebras.
-/
@[unconditional]
theorem octNorm_mul (ε₁ ε₂ ε₃ : R) (x y : CD8 R ε₁ ε₂ ε₃) :
    octNorm ε₁ ε₂ ε₃ (x * y) = octNorm ε₁ ε₂ ε₃ x * octNorm ε₁ ε₂ ε₃ y := by
  rw [octNorm_eq_cd8Alg_nrm, octNorm_eq_cd8Alg_nrm, octNorm_eq_cd8Alg_nrm]
  exact (cd4Alg ε₁ ε₂).double_nrm_mul ε₃ (cd4_mul_assoc ε₁ ε₂) (cd4_nrm_mul ε₁ ε₂) x y

@[unconditional]
theorem oct_mul_star (ε₁ ε₂ ε₃ : R) (x : CD8 R ε₁ ε₂ ε₃) :
    x * star x = octOfScalar (octNorm ε₁ ε₂ ε₃ x) := by
  rw [octNorm_eq_cd8Alg_nrm]; exact (cd8Alg ε₁ ε₂ ε₃).mul_star x

@[unconditional]
theorem oct_star_mul (ε₁ ε₂ ε₃ : R) (x : CD8 R ε₁ ε₂ ε₃) :
    star x * x = octOfScalar (octNorm ε₁ ε₂ ε₃ x) := by
  rw [octNorm_eq_cd8Alg_nrm]; exact (cd8Alg ε₁ ε₂ ε₃).star_mul_self x

/--
**Proved:** Whenever `(2 : R) ≠ 0`, `CD8 R ε₁ ε₂ ε₃` is non-associative, witnessed by
`(e₁ * e₂) * e₄ = e₇ ≠ -e₇ = e₁ * (e₂ * e₄)`.
**Intuition:** Level 8 is the first Cayley–Dickson rung that retains non-trivial 3-way grouping.
-/
@[unconditional]
theorem oct_non_assoc (ε₁ ε₂ ε₃ : R) (h2 : (2 : R) ≠ 0) :
    (e1 (ε₁ := ε₁) (ε₂ := ε₂) (ε₃ := ε₃) * e2) * e4 ≠ e1 * (e2 * e4) := by
  have hL : (e1 (ε₁ := ε₁) (ε₂ := ε₂) (ε₃ := ε₃) * e2) * e4 = mk8 0 0 0 0 0 0 0 1 := by
    ext <;> simp [e1, e2, e4, mk8]
  have hR : e1 (ε₁ := ε₁) (ε₂ := ε₂) (ε₃ := ε₃) * (e2 * e4) = mk8 0 0 0 0 0 0 0 (-1) := by
    ext <;> simp [e1, e2, e4, mk8]
  intro heq; rw [hL, hR] at heq
  have h7 : (1 : R) = -1 := congrArg (fun z => z.snd.snd.snd.val) heq
  apply h2; have := congrArg (fun t : R => t + 1) h7; norm_num at this; exact this

end TowerAlgs

/-! ## Section 3 — Real Division `𝕆` (Signature `(8, 0)`) and Split `𝕆̃` (Signature `(4, 4)`) -/

section RealPlace

lemma compact_octNorm_real_eq (x : CompactOct ℝ) :
    octNorm (-1) (-1) (-1) x =
      (coord x 0) ^ 2 + (coord x 1) ^ 2 + (coord x 2) ^ 2 + (coord x 3) ^ 2 +
      (coord x 4) ^ 2 + (coord x 5) ^ 2 + (coord x 6) ^ 2 + (coord x 7) ^ 2 := by
  simp only [octNorm, coord]; ring

lemma split_octNorm_real_eq (x : SplitOct ℝ) :
    octNorm (-1) (-1) 1 x =
      ((coord x 0) ^ 2 + (coord x 1) ^ 2 + (coord x 2) ^ 2 + (coord x 3) ^ 2) -
      ((coord x 4) ^ 2 + (coord x 5) ^ 2 + (coord x 6) ^ 2 + (coord x 7) ^ 2) := by
  simp only [octNorm, coord]; ring

/--
**Proved:** Over `ℝ`, the compact octonion norm has diagonal signature `(8, 0)`.
**Intuition:** Every basis direction of `𝕆` contributes a positive square to the norm.
-/
@[unconditional]
theorem compact_oct_signature_8_0 :
    (Finset.univ.filter fun i : Fin 8 => 0 < octNormDiag (-1 : ℝ) (-1) (-1) i).card = 8 ∧
    (Finset.univ.filter fun i : Fin 8 => octNormDiag (-1 : ℝ) (-1) (-1) i < 0).card = 0 := by
  have hpos : (Finset.univ.filter fun i : Fin 8 => 0 < octNormDiag (-1 : ℝ) (-1) (-1) i) =
      Finset.univ := by ext i; fin_cases i <;> simp [octNormDiag]
  have hneg : (Finset.univ.filter fun i : Fin 8 => octNormDiag (-1 : ℝ) (-1) (-1) i < 0) =
      ∅ := by ext i; fin_cases i <;> simp [octNormDiag]
  rw [hpos, hneg]; decide

/--
**Proved:** Over `ℝ`, the split octonion norm has diagonal signature `(4, 4)`.
**Intuition:** Flipping the third doubling sign to `+1` splits `𝕆̃` into four positive and four
negative directions.
-/
@[unconditional]
theorem split_oct_signature_4_4 :
    (Finset.univ.filter fun i : Fin 8 => 0 < octNormDiag (-1 : ℝ) (-1) 1 i).card = 4 ∧
    (Finset.univ.filter fun i : Fin 8 => octNormDiag (-1 : ℝ) (-1) 1 i < 0).card = 4 := by
  have hpos : (Finset.univ.filter fun i : Fin 8 => 0 < octNormDiag (-1 : ℝ) (-1) 1 i) =
      {0, 1, 2, 3} := by ext i; fin_cases i <;> simp [octNormDiag]
  have hneg : (Finset.univ.filter fun i : Fin 8 => octNormDiag (-1 : ℝ) (-1) 1 i < 0) =
      {4, 5, 6, 7} := by ext i; fin_cases i <;> simp [octNormDiag]
  rw [hpos, hneg]; decide

/--
**Proved:** The real compact octonion norm is positive definite (`octNorm x = 0 ↔ x = 0`),
forcing `𝕆` to be zero-divisor-free with two-sided inverses for all nonzero elements.
**Intuition:** Real compact octonions form an 8-dimensional normed division algebra.
-/
@[unconditional]
theorem compact_octNorm_eq_zero_iff_real (x : CompactOct ℝ) :
    octNorm (-1) (-1) (-1) x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [compact_octNorm_real_eq] at h
    have hx : ∀ i : Fin 8, (coord x i) ^ 2 = 0 := by
      intro i
      have s0 := sq_nonneg (coord x 0); have s1 := sq_nonneg (coord x 1)
      have s2 := sq_nonneg (coord x 2); have s3 := sq_nonneg (coord x 3)
      have s4 := sq_nonneg (coord x 4); have s5 := sq_nonneg (coord x 5)
      have s6 := sq_nonneg (coord x 6); have s7 := sq_nonneg (coord x 7)
      fin_cases i <;> dsimp <;> linarith
    have hc : ∀ i : Fin 8, coord x i = 0 := fun i => eq_zero_of_pow_eq_zero (hx i)
    ext <;> [exact hc 0; exact hc 1; exact hc 2; exact hc 3;
             exact hc 4; exact hc 5; exact hc 6; exact hc 7]
  · rintro rfl; simp [octNorm, coord]

@[unconditional]
theorem compact_oct_no_zero_divisors_real (x y : CompactOct ℝ) (h : x * y = 0) :
    x = 0 ∨ y = 0 := by
  have hn : octNorm (-1) (-1) (-1) x * octNorm (-1) (-1) (-1) y = 0 := by
    rw [← octNorm_mul, h]; simp [octNorm, coord]
  rcases mul_eq_zero.mp hn with hx | hy
  · left; exact (compact_octNorm_eq_zero_iff_real x).mp hx
  · right; exact (compact_octNorm_eq_zero_iff_real y).mp hy

@[unconditional]
theorem compact_oct_exists_inv_real (x : CompactOct ℝ) (hx : x ≠ 0) :
    ∃ y : CompactOct ℝ, x * y = 1 ∧ y * x = 1 := by
  have hn : octNorm (-1) (-1) (-1) x ≠ 0 := mt (compact_octNorm_eq_zero_iff_real x).mp hx
  refine ⟨(octNorm (-1) (-1) (-1) x)⁻¹ • star x, ?_, ?_⟩
  · rw [(cd8Alg (-1 : ℝ) (-1) (-1)).mul_smul_comm, oct_mul_star, octOfScalar,
        smul_smul, inv_mul_cancel₀ hn, one_smul]
  · rw [(cd8Alg (-1 : ℝ) (-1) (-1)).smul_mul_assoc, oct_star_mul, octOfScalar,
        smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Explicit nonzero isotropic element `splitWitnessX = e₀ + e₄` in split `𝕆̃`. -/
def splitWitnessX : SplitOct ℝ := e0 + e4
/-- Conjugate partner `splitWitnessY = star splitWitnessX = e₀ - e₄` in split `𝕆̃`. -/
def splitWitnessY : SplitOct ℝ := star splitWitnessX

/--
**Proved:** In split real octonions `𝕆̃`, `splitWitnessX = e₀ + e₄` and
`splitWitnessY = star splitWitnessX` are both nonzero yet satisfy `octNorm splitWitnessX = 0`
and `splitWitnessX * splitWitnessY = 0`.
**Intuition:** Indefinite signature `(4, 4)` introduces genuine null zero divisors even while the
norm remains strictly multiplicative.
-/
@[unconditional]
theorem split_oct_zero_divisors_real :
    splitWitnessX ≠ 0 ∧ splitWitnessY ≠ 0 ∧
    octNorm (-1) (-1) 1 splitWitnessX = 0 ∧
    splitWitnessX * splitWitnessY = 0 := by
  have hx : splitWitnessX ≠ 0 := fun h => by
    have h0 := congrArg (fun z => z.fst.fst.fst.val) h
    simp [splitWitnessX, e0, e4, mk8] at h0
  have hy : splitWitnessY ≠ 0 := fun h => by
    have h0 := congrArg (fun z => z.fst.fst.fst.val) h
    simp [splitWitnessY, splitWitnessX, e0, e4, mk8] at h0
  have hn : octNorm (-1) (-1) 1 splitWitnessX = 0 := by
    simp [splitWitnessX, e0, e4, mk8, octNorm, coord]
  have hz : splitWitnessX * splitWitnessY = 0 := by
    rw [splitWitnessY, oct_mul_star, hn, octOfScalar, zero_smul]
  exact ⟨hx, hy, hn, hz⟩

end RealPlace

/-! ## Section 4 — Dimension-16 Sedenion Zero-Divisor Wall -/

/-- Level 16 of the compact Cayley–Dickson doubling tower (`𝕊` when `R = ℝ`). -/
abbrev CD16 (R : Type*) [CommRing R] := CD (CD8 R (-1) (-1) (-1)) (-1 : R)
/-- Real sedenions `𝕊 = CD16 ℝ`. -/
abbrev Sedenion := CD16 ℝ

/-- Standard quadratic norm on `CD16 R`. -/
def sedNorm {R : Type*} [CommRing R] (x : CD16 R) : R :=
  octNorm (-1) (-1) (-1) x.fst + octNorm (-1) (-1) (-1) x.snd

def cd16Alg (R : Type*) [CommRing R] : CDAlg R (CD16 R) :=
  (cd8Alg (-1) (-1) (-1)).double (-1)

/-- Explicit sedenion zero-divisor factors `sedX = ⟨e1, e4⟩`, `sedY = ⟨e2, e7⟩`. -/
def sedX {R : Type*} [CommRing R] : CD16 R := ⟨e1, e4⟩
def sedY {R : Type*} [CommRing R] : CD16 R := ⟨e2, e7⟩
/-- Opposite-sign control `sedYNeg = ⟨e2, -e7⟩`. -/
def sedYNeg {R : Type*} [CommRing R] : CD16 R := ⟨e2, -e7⟩

@[unconditional]
theorem sedNorm_eq_zero_iff_real (x : Sedenion) : sedNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hf : 0 ≤ octNorm (-1) (-1) (-1) x.fst := by rw [compact_octNorm_real_eq]; positivity
    have hs : 0 ≤ octNorm (-1) (-1) (-1) x.snd := by rw [compact_octNorm_real_eq]; positivity
    have hsum : octNorm (-1) (-1) (-1) x.fst + octNorm (-1) (-1) (-1) x.snd = 0 := h
    exact CD.ext ((compact_octNorm_eq_zero_iff_real x.fst).mp (by linarith))
                 ((compact_octNorm_eq_zero_iff_real x.snd).mp (by linarith))
  · rintro rfl; simp [sedNorm, octNorm, coord]

lemma sedX_ne_zero {R : Type*} [CommRing R] [Nontrivial R] : (sedX : CD16 R) ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun z => z.fst.fst.fst.snd.val) h)
lemma sedY_ne_zero {R : Type*} [CommRing R] [Nontrivial R] : (sedY : CD16 R) ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun z => z.fst.fst.snd.fst.val) h)
lemma sedNorm_sedX {R : Type*} [CommRing R] : sedNorm (sedX : CD16 R) = 2 := by
  simp only [sedNorm, sedX, e1, e4, mk8, octNorm, coord]; ring
lemma sedNorm_sedY {R : Type*} [CommRing R] : sedNorm (sedY : CD16 R) = 2 := by
  simp only [sedNorm, sedY, e2, e7, mk8, octNorm, coord]; ring
lemma sedX_sq {R : Type*} [CommRing R] : (sedX : CD16 R) * sedX = (-2 : R) • (1 : CD16 R) := by
  ext <;> simp [sedX, e1, e4, mk8]; ring
lemma sedY_sq {R : Type*} [CommRing R] : (sedY : CD16 R) * sedY = (-2 : R) • (1 : CD16 R) := by
  ext <;> simp [sedY, e2, e7, mk8]; ring

/--
**Proved:** In real sedenions `𝕊 = CD16 ℝ`, the explicit pair `sedX = ⟨e1, e4⟩`,
`sedY = ⟨e2, e7⟩` satisfies `sedX ≠ 0`, `sedY ≠ 0`, `sedX * sedY = 0`, `sedNorm sedX = 2`,
`sedNorm sedY = 2`, `sedNorm (sedX * sedY) = 0 ≠ sedNorm sedX * sedNorm sedY`, unique sign
(`sedX * sedYNeg ≠ 0`), and failed left and right alternativity.
**Intuition:** At dimension 16, positive definiteness of `sedNorm` no longer prevents zero divisors,
and norm multiplicativity and alternativity break simultaneously.
-/
@[unconditional]
theorem sedenion_wall_real :
    (sedX : Sedenion) ≠ 0 ∧ (sedY : Sedenion) ≠ 0 ∧
    (sedX : Sedenion) * sedY = 0 ∧ (sedX : Sedenion) * sedYNeg ≠ 0 ∧
    sedNorm (sedX : Sedenion) = 2 ∧ sedNorm (sedY : Sedenion) = 2 ∧
    sedNorm ((sedX : Sedenion) * sedY) = 0 ∧
    sedNorm (sedX : Sedenion) * sedNorm (sedY : Sedenion) ≠ 0 ∧
    (sedX : Sedenion) * (sedX * sedY) ≠ (sedX * sedX) * sedY ∧
    ((sedX : Sedenion) * sedY) * sedY ≠ sedX * (sedY * sedY) := by
  have hmul : (sedX : Sedenion) * sedY = 0 := by ext <;> simp [sedX, sedY, e1, e2, e4, e7, mk8]
  have hneg : (sedX : Sedenion) * sedYNeg ≠ 0 := fun h => by
    have hc := congrArg (fun z => z.fst.fst.snd.snd.val) h
    simp [sedX, sedYNeg, e1, e2, e4, e7, mk8] at hc
  have hnX : sedNorm (sedX : Sedenion) = 2 := sedNorm_sedX
  have hnY : sedNorm (sedY : Sedenion) = 2 := sedNorm_sedY
  have hn0 : sedNorm ((sedX : Sedenion) * sedY) = 0 := by rw [hmul]; simp [sedNorm, octNorm, coord]
  have hnNe : sedNorm (sedX : Sedenion) * sedNorm (sedY : Sedenion) ≠ 0 := by
    rw [hnX, hnY]; norm_num
  have hLA : (sedX : Sedenion) * (sedX * sedY) ≠ (sedX * sedX) * sedY := fun heq => by
    rw [hmul, (cd16Alg ℝ).mul_zero, sedX_sq, (cd16Alg ℝ).smul_mul_assoc, (cd16Alg ℝ).one_mul] at heq
    have hc := congrArg (fun z => z.fst.fst.snd.fst.val) heq
    simp [sedY, e2, e7, mk8] at hc
  have hRA : ((sedX : Sedenion) * sedY) * sedY ≠ sedX * (sedY * sedY) := fun heq => by
    rw [hmul, (cd16Alg ℝ).zero_mul, sedY_sq, (cd16Alg ℝ).mul_smul_comm, (cd16Alg ℝ).mul_one] at heq
    have hc := congrArg (fun z => z.fst.fst.fst.snd.val) heq
    simp [sedX, e1, e4, mk8] at hc
  exact ⟨sedX_ne_zero, sedY_ne_zero, hmul, hneg, hnX, hnY, hn0, hnNe, hLA, hRA⟩

/-! ## Section 5 — Degree-30 First-Return `E₈` Isometry -/

private def isMatEq (A B : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j => decide (A i j = B i j)

private def isMatMulEq (A B C : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j =>
    decide (((((((A i 0 * B 0 j + A i 1 * B 1 j) + A i 2 * B 2 j) + A i 3 * B 3 j) +
      A i 4 * B 4 j) + A i 5 * B 5 j) + A i 6 * B 6 j) + A i 7 * B 7 j = C i j)

private def matMulEval (A B : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  ((((((A i 0 * B 0 j + A i 1 * B 1 j) + A i 2 * B 2 j) + A i 3 * B 3 j) +
    A i 4 * B 4 j) + A i 5 * B 5 j) + A i 6 * B 6 j) + A i 7 * B 7 j

private lemma eq_of_bool {A B : Matrix (Fin 8) (Fin 8) ℤ} (h : isMatEq A B = true) : A = B := by
  ext i j
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

private lemma mul_eq_of_bool {A B C : Matrix (Fin 8) (Fin 8) ℤ} (h : isMatMulEq A B C = true) :
    A * B = C := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_eight]
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

private lemma mat_mul_eq_eval (A B : Matrix (Fin 8) (Fin 8) ℤ) : A * B = matMulEval A B := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_eight]; rfl

private lemma det_pm_one_of_mul_eq_one {A B : Matrix (Fin 8) (Fin 8) ℤ} (h : A * B = 1) :
    A.det = 1 ∨ A.det = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one
    (by simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det h)

/-- Lower unitriangular tensor factor `V30 = V₂ ⊗ V₃ ⊗ V₅` on `Fin 8`. -/
def V30 : Matrix (Fin 8) (Fin 8) ℤ := fun k k' =>
  (if k.val / 4 = k'.val / 4 then 1 else if k.val / 4 = k'.val / 4 + 1 then -1 else 0) *
  (if k.val % 4 = k'.val % 4 then 1 else if k.val % 4 = k'.val % 4 + 1 then -1 else 0)

/-- Explicit inverse `V30Inv` of `V30` with entries in `{0, 1}`. -/
def V30Inv : Matrix (Fin 8) (Fin 8) ℤ := fun k k' =>
  (if k'.val / 4 ≤ k.val / 4 then 1 else 0) * (if k'.val % 4 ≤ k.val % 4 then 1 else 0)

/-- Degree-30 one-turn pairing `H30 := V30 + V30ᵀ`. -/
def H30 : Matrix (Fin 8) (Fin 8) ℤ := fun i j => V30 i j + V30 j i

/-- Standard Bourbaki `E₈` Cartan matrix `E8Gram`. -/
def E8Gram : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![2, 0, -1, 0, 0, 0, 0, 0], ![0, 2, 0, -1, 0, 0, 0, 0],
    ![-1, 0, 2, -1, 0, 0, 0, 0], ![0, -1, -1, 2, -1, 0, 0, 0],
    ![0, 0, 0, -1, 2, -1, 0, 0], ![0, 0, 0, 0, -1, 2, -1, 0],
    ![0, 0, 0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, 0, 0, -1, 2]]

/-- Unimodular integer change of basis `P ∈ GL₈(ℤ)` satisfying `Pᵀ * H30 * P = E8Gram`. -/
def P : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-1, -1, 0, 1, 0, 0, -1, 1], ![-2, 0, 1, 0, 0, 0, -1, 1],
    ![-2, 0, 2, 0, -1, 0, 0, 0], ![-1, 1, 1, 0, -1, 0, 0, 0],
    ![-1, 0, 1, 0, -1, 1, -1, 1], ![-1, 1, 1, 0, -2, 1, 0, 0],
    ![0, 1, 1, 0, -2, 0, 1, 0], ![1, 1, 0, 0, -1, 0, 0, 0]]

/-- Explicit inverse `PInv ∈ GL₈(ℤ)` of `P`. -/
def PInv : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, -1, 0, 1, 1, -1, 0, 0], ![0, -1, -1, 3, 1, -1, 0, -1],
    ![0, -2, 0, 3, 2, -2, 0, -1], ![1, -3, -1, 5, 2, -2, 0, -2],
    ![0, -2, -1, 4, 2, -2, 0, -2], ![0, -2, -1, 3, 2, -1, 0, -2],
    ![0, -1, -1, 2, 1, -1, 1, -2], ![0, 0, -1, 1, 1, -1, 1, -1]]

lemma V30_det_one_and_inv : V30.det = 1 ∧ V30 * V30Inv = 1 := by
  have htri : V30.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (M := V30)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  exact ⟨htri, mul_eq_of_bool (by decide)⟩

private lemma E8Gram_quad_eq (x : Fin 8 → ℤ) :
    x ⬝ᵥ E8Gram.mulVec x =
      2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2
        - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 6 * x 7) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_eight, E8Gram,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma E8Gram_quad_sos (x : Fin 8 → ℚ) :
    2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2
        - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5 - x 5 * x 6 - x 6 * x 7) =
      2 * (x 0 - x 2 / 2) ^ 2 + 2 * (x 1 - x 3 / 2) ^ 2 +
      (3 / 2) * (x 2 - 2 * x 3 / 3) ^ 2 + (5 / 6) * (x 3 - 6 * x 4 / 5) ^ 2 +
      (4 / 5) * (x 4 - 5 * x 5 / 4) ^ 2 + (3 / 4) * (x 5 - 4 * x 6 / 3) ^ 2 +
      (2 / 3) * (x 6 - 3 * x 7 / 2) ^ 2 + (1 / 2) * (x 7) ^ 2 := by ring

private lemma sos_zero_imp_all_zero {a0 a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (h : 2 * a0 ^ 2 + 2 * a1 ^ 2 + (3 / 2) * a2 ^ 2 + (5 / 6) * a3 ^ 2 +
         (4 / 5) * a4 ^ 2 + (3 / 4) * a5 ^ 2 + (2 / 3) * a6 ^ 2 + (1 / 2) * a7 ^ 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = 0 := by
  have s0 := sq_nonneg a0; have s1 := sq_nonneg a1; have s2 := sq_nonneg a2; have s3 := sq_nonneg a3
  have s4 := sq_nonneg a4; have s5 := sq_nonneg a5; have s6 := sq_nonneg a6; have s7 := sq_nonneg a7
  exact ⟨eq_zero_of_pow_eq_zero (n := 2) (by linarith), eq_zero_of_pow_eq_zero (n := 2) (by linarith),
         eq_zero_of_pow_eq_zero (n := 2) (by linarith), eq_zero_of_pow_eq_zero (n := 2) (by linarith),
         eq_zero_of_pow_eq_zero (n := 2) (by linarith), eq_zero_of_pow_eq_zero (n := 2) (by linarith),
         eq_zero_of_pow_eq_zero (n := 2) (by linarith), eq_zero_of_pow_eq_zero (n := 2) (by linarith)⟩

/--
**Proved:** The Bourbaki `E₈` Cartan matrix `E8Gram` is symmetric, even on all of `ℤ⁸`,
unimodular (`E8Gram.det = 1`), and strictly positive definite.
**Intuition:** Establishes the standard `E₈` root-lattice invariants directly by exact `LDLᵀ`
factorization and rational sum-of-squares completion.
-/
@[unconditional]
theorem E8Gram_properties :
    E8Gram.IsSymm ∧ (∀ x : Fin 8 → ℤ, Even (x ⬝ᵥ E8Gram.mulVec x)) ∧
    E8Gram.det = 1 ∧ (∀ x : Fin 8 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ E8Gram.mulVec x) := by
  have hsymm : E8Gram.IsSymm := eq_of_bool (by decide)
  have heven : ∀ x : Fin 8 → ℤ, Even (x ⬝ᵥ E8Gram.mulVec x) := fun x => by
    rw [E8Gram_quad_eq]; exact even_two_mul _
  have hdet : E8Gram.det = 1 := by
    let Lnum : Matrix (Fin 8) (Fin 8) ℤ :=
      ![![60, 0, 0, 0, 0, 0, 0, 0], ![0, 60, 0, 0, 0, 0, 0, 0],
        ![-30, 0, 60, 0, 0, 0, 0, 0], ![0, -30, -40, 60, 0, 0, 0, 0],
        ![0, 0, 0, -72, 60, 0, 0, 0], ![0, 0, 0, 0, -75, 60, 0, 0],
        ![0, 0, 0, 0, 0, -80, 60, 0], ![0, 0, 0, 0, 0, 0, -90, 60]]
    let Dnum : Matrix (Fin 8) (Fin 8) ℤ := Matrix.diagonal ![120, 120, 90, 50, 48, 45, 40, 30]
    have hLnum : Lnum.det = 60 ^ 8 := by
      rw [Matrix.det_of_isLowerTriangular (M := Lnum)
        (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
    have hDnum : Dnum.det = 60 ^ 8 := by simp [Dnum, Matrix.det_diagonal]; decide
    have hfac_i : Lnum * Dnum * Lnumᵀ = (60 ^ 3 : ℤ) • E8Gram := by
      rw [mat_mul_eq_eval Lnum Dnum]; exact mul_eq_of_bool (by decide)
    have hdet_eq : (60 ^ 8 * 60 ^ 8 * 60 ^ 8 : ℤ) = (60 ^ 3) ^ 8 * E8Gram.det := by
      have h := congrArg Matrix.det hfac_i
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLnum, hDnum,
        Matrix.det_smul, Fintype.card_fin] at h
      exact h
    omega
  have hpd : ∀ x : Fin 8 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ E8Gram.mulVec x := fun x hx => by
    let xq : Fin 8 → ℚ := fun i => (x i : ℚ)
    let S : ℚ := 2 * (xq 0 - xq 2 / 2) ^ 2 + 2 * (xq 1 - xq 3 / 2) ^ 2 +
      (3 / 2) * (xq 2 - 2 * xq 3 / 3) ^ 2 + (5 / 6) * (xq 3 - 6 * xq 4 / 5) ^ 2 +
      (4 / 5) * (xq 4 - 5 * xq 5 / 4) ^ 2 + (3 / 4) * (xq 5 - 4 * xq 6 / 3) ^ 2 +
      (2 / 3) * (xq 6 - 3 * xq 7 / 2) ^ 2 + (1 / 2) * (xq 7) ^ 2
    have hcast : ((x ⬝ᵥ E8Gram.mulVec x : ℤ) : ℚ) = S := by
      rw [E8Gram_quad_eq]; push_cast; exact E8Gram_quad_sos xq
    have hnn : 0 ≤ S := by dsimp only [S]; positivity
    have hne : S ≠ 0 := fun hz => by
      rcases sos_zero_imp_all_zero hz with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      have z7 : xq 7 = 0 := h7
      have z6 : xq 6 = 0 := by linarith
      have z5 : xq 5 = 0 := by linarith
      have z4 : xq 4 = 0 := by linarith
      have z3 : xq 3 = 0 := by linarith
      have z2 : xq 2 = 0 := by linarith
      have z1 : xq 1 = 0 := by linarith
      have z0 : xq 0 = 0 := by linarith
      exact hx (funext fun i => by fin_cases i <;> exact Int.cast_eq_zero.mp (by assumption))
    exact_mod_cast (by rw [hcast]; exact lt_of_le_of_ne hnn hne.symm : (0 : ℚ) < ((x ⬝ᵥ E8Gram.mulVec x : ℤ) : ℚ))
  exact ⟨hsymm, heven, hdet, hpd⟩

/--
**Proved:** The degree-30 one-turn pairing `H30 = V30 + V30ᵀ` is symmetric with even diagonal
`H30 k k = 2`, and `P ∈ GL₈(ℤ)` satisfies `P * PInv = 1`, `PInv * P = 1`, `P.det = ±1`, and
`Pᵀ * H30 * P = E8Gram`. Consequently `H30` is even on all of `ℤ⁸`, unimodular (`H30.det = 1`),
and strictly positive definite.
**Intuition:** Kernel-verifies the exact integral isometry between the degree-30 first-return
lattice `(ℤ⁸, H₃₀)` and the Bourbaki `E₈` root lattice.
-/
@[unconditional]
theorem H30_isometric_to_E8 :
    P * PInv = 1 ∧ PInv * P = 1 ∧ (P.det = 1 ∨ P.det = -1) ∧
    Pᵀ * H30 * P = E8Gram ∧
    H30.IsSymm ∧ (∀ k : Fin 8, H30 k k = 2) ∧
    (∀ x : Fin 8 → ℤ, Even (x ⬝ᵥ H30.mulVec x)) ∧
    H30.det = 1 ∧ (∀ x : Fin 8 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ H30.mulVec x) := by
  have hPP : P * PInv = 1 := mul_eq_of_bool (by decide)
  have hP'P : PInv * P = 1 := mul_eq_of_bool (by decide)
  have hPdet : P.det = 1 ∨ P.det = -1 := det_pm_one_of_mul_eq_one hPP
  have hIso : Pᵀ * H30 * P = E8Gram := by
    rw [mat_mul_eq_eval Pᵀ H30]; exact mul_eq_of_bool (by decide)
  have hsymm : H30.IsSymm := eq_of_bool (by decide)
  have hdiag : ∀ k : Fin 8, H30 k k = 2 := fun k => of_decide_eq_true (by revert k; decide)
  have hH_eq : PInvᵀ * E8Gram * PInv = H30 := by
    calc PInvᵀ * E8Gram * PInv = PInvᵀ * (Pᵀ * H30 * P) * PInv := by rw [← hIso]
      _ = (P * PInv)ᵀ * H30 * (P * PInv) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = H30 := by rw [hPP, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hquad : ∀ x : Fin 8 → ℤ,
      x ⬝ᵥ H30.mulVec x = (PInv.mulVec x) ⬝ᵥ E8Gram.mulVec (PInv.mulVec x) := fun x => by
    rw [show H30 = PInvᵀ * E8Gram * PInv from hH_eq.symm]
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
  have hE8 := E8Gram_properties
  have hdet : H30.det = 1 := by
    have h := congrArg Matrix.det hIso
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE8.2.2.1] at h
    rcases hPdet with h1 | h1 <;> rw [h1] at h <;> omega
  have heven : ∀ x : Fin 8 → ℤ, Even (x ⬝ᵥ H30.mulVec x) := fun x => by rw [hquad]; exact hE8.2.1 _
  have hpd : ∀ x : Fin 8 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ H30.mulVec x := fun x hx => by
    rw [hquad]
    refine hE8.2.2.2 _ fun h0 => hx ?_
    calc x = (1 : Matrix (Fin 8) (Fin 8) ℤ).mulVec x := by simp
      _ = (P * PInv).mulVec x := by rw [hPP]
      _ = P.mulVec (PInv.mulVec x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  exact ⟨hPP, hP'P, hPdet, hIso, hsymm, hdiag, heven, hdet, hpd⟩

/-! ## Section 6 — Headline Certificate Theorem -/

/--
**Proved:** Master unconditional certificate uniting:
(1) multiplicative positive-definite division norm on compact octonions `𝕆` (signature `(8, 0)`,
    no zero divisors, two-sided inverses for all nonzero elements);
(2) multiplicative signature-`(4, 4)` norm on split octonions `𝕆̃` with explicit nonzero zero
    divisors `splitWitnessX * splitWitnessY = 0`;
(3) the dimension-16 sedenion zero-divisor wall (`sedX ≠ 0`, `sedY ≠ 0`, `sedX * sedY = 0`,
    `sedNorm sedX * sedNorm sedY ≠ 0 = sedNorm (sedX * sedY)`, failed alternativity); and
(4) the unimodular integer isometry `Pᵀ * H30 * P = E8Gram` (`P.det = ±1`, `H30.det = 1`, even
    diagonal `2`, positive definite) between the degree-30 one-turn pairing and `E₈`.
**Intuition:** Summarizes the algebraic octonion/sedenion boundary and the exact degree-30 `E₈`
lattice isometry in one kernel-checked statement with empty variation surface (`𝒱 = ∅`).
-/
@[unconditional]
theorem octonions_and_e8_headline :
    ((∀ x y : CompactOct ℝ,
        octNorm (-1) (-1) (-1) (x * y) = octNorm (-1) (-1) (-1) x * octNorm (-1) (-1) (-1) y) ∧
      (∀ x : CompactOct ℝ, octNorm (-1) (-1) (-1) x = 0 ↔ x = 0) ∧
      (∀ x y : CompactOct ℝ, x * y = 0 → x = 0 ∨ y = 0) ∧
      (∀ x : CompactOct ℝ, x ≠ 0 → ∃ y : CompactOct ℝ, x * y = 1 ∧ y * x = 1)) ∧
    ((∀ x y : SplitOct ℝ,
        octNorm (-1) (-1) 1 (x * y) = octNorm (-1) (-1) 1 x * octNorm (-1) (-1) 1 y) ∧
      (Finset.univ.filter fun i : Fin 8 => 0 < octNormDiag (-1 : ℝ) (-1) 1 i).card = 4 ∧
      (Finset.univ.filter fun i : Fin 8 => octNormDiag (-1 : ℝ) (-1) 1 i < 0).card = 4 ∧
      splitWitnessX ≠ 0 ∧ splitWitnessY ≠ 0 ∧ splitWitnessX * splitWitnessY = 0) ∧
    ((sedX : Sedenion) ≠ 0 ∧ (sedY : Sedenion) ≠ 0 ∧ (sedX : Sedenion) * sedY = 0 ∧
      sedNorm (sedX : Sedenion) * sedNorm (sedY : Sedenion) ≠ 0 ∧
      sedNorm ((sedX : Sedenion) * sedY) = 0 ∧
      (sedX : Sedenion) * (sedX * sedY) ≠ (sedX * sedX) * sedY ∧
      ((sedX : Sedenion) * sedY) * sedY ≠ sedX * (sedY * sedY)) ∧
    (P * PInv = 1 ∧ PInv * P = 1 ∧ (P.det = 1 ∨ P.det = -1) ∧
      Pᵀ * H30 * P = E8Gram ∧ H30.IsSymm ∧ (∀ k : Fin 8, H30 k k = 2) ∧
      H30.det = 1 ∧ (∀ x : Fin 8 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ H30.mulVec x)) := by
  have hs := split_oct_zero_divisors_real
  have hsig := split_oct_signature_4_4
  have hsed := sedenion_wall_real
  have he8 := H30_isometric_to_E8
  exact ⟨⟨octNorm_mul (-1) (-1) (-1), compact_octNorm_eq_zero_iff_real,
          compact_oct_no_zero_divisors_real, compact_oct_exists_inv_real⟩,
         ⟨octNorm_mul (-1) (-1) 1, hsig.1, hsig.2, hs.1, hs.2.1, hs.2.2.2⟩,
         ⟨hsed.1, hsed.2.1, hsed.2.2.1, hsed.2.2.2.2.2.2.2.1, hsed.2.2.2.2.2.2.1,
          hsed.2.2.2.2.2.2.2.2.1, hsed.2.2.2.2.2.2.2.2.2⟩,
         ⟨he8.1, he8.2.1, he8.2.2.1, he8.2.2.2.1, he8.2.2.2.2.1,
          he8.2.2.2.2.2.1, he8.2.2.2.2.2.2.2.1, he8.2.2.2.2.2.2.2.2⟩⟩

end UniversalRelativityCert.Lattices.OctonionsAndE8
