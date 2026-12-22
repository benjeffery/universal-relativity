import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

set_option autoImplicit false

/-!
# Shared `2×`-Scaled `E₈` Lattice Core, Involution Signs & Weyl Reflections

**Proved:** Unconditional (`𝒱 = ∅`) shared definitions and kernel-verified helper lemmas for the
`2×`-scaled `240`-root `E₈` lattice model inside `Fin 8 → ℤ`, reused verbatim by
`E8RealFormSquareAndSM12`, `ComplementaryChargeD4AndWeighting`, and `ChevalleyLiftDichotomyQ8C2`:
1. **Lattice Pairing & `240`-Root Index Model:**
   Defines the scaled integer dot product `ip4`, the root index types `D8Idx`, `HalfIdx`, and
   `E8RootIdx = D8Idx ⊕ HalfIdx`, the vector realisations `d8Vec2`, `halfVec2`, `rootVec2`, and
   the root predicate `isE8Root2`, together with `card_pair_lt_8` and the algebraic lemmas
   `ip4_comm`, `ip4_add_left`, and `ip4_neg_left`.
2. **Shared Root Data, Reflection Matrix & Involution Signs:**
   Defines the `A₄(B)` simple-root chain `B`, the distributed orthogonal marker pair `(rA, rC)`,
   the rational Weyl reflection matrix `reflMat`, and the parity sign `signOf`. Certifies the
   closed-form evaluation formulas `signOf_rC_d8`, `signOf_rA_d8`, `signOf_rC_half`, and
   `signOf_rA_half` across both `D8Idx` and `HalfIdx`.

**Intuition:** Factors out the single common `2×`-scaled `E₈` root-lattice kernel shared across
the real-form square, complementary-charge/`D₄²`, and Chevalley-lift dichotomy certificates so
every downstream statement shares definitionally identical types, roots, and pairings.

* **Scope:** All definitions operate on the `2×`-scaled integer lattice `Fin 8 → ℤ` and
  rational `8 × 8` reflection matrices; no smooth manifold or continuum completion is assumed.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations. Interpreting `B`, `rA`, `rC`, and `signOf` as physical
  symmetry markers remains prospective and requires derivation from the founding datum.
-/

namespace UniversalRelativityCert.Physics.E8LatticeCore

open scoped BigOperators Matrix

/-- Standard integer dot product on `Fin 8 → ℤ` (equals `4 * ⟨·, ·⟩` in `2×`-scaled `E₈`). -/
def ip4 (u v : Fin 8 → ℤ) : ℤ := ∑ i : Fin 8, u i * v i

/-- Ordered-pair index type for the `112` roots of type `D₈` in `E₈`. -/
abbrev D8Idx : Type := { p : Fin 8 × Fin 8 // p.1 < p.2 } × Bool × Bool

/-- Even-parity sign index type for the `128` half-integer roots in `E₈`. -/
abbrev HalfIdx : Type :=
  { s : Fin 8 → Bool // (Finset.univ.filter fun i => s i = true).card % 2 = 0 }

/-- Disjoint union indexing all `240` roots of `E₈`. -/
abbrev E8RootIdx : Type := D8Idx ⊕ HalfIdx

/-- `2×`-scaled vector realisation of a `D₈` root (`true ↦ -2`, `false ↦ +2`). -/
def d8Vec2 (x : D8Idx) : Fin 8 → ℤ :=
  fun i =>
    if i = x.1.1.1 then (if x.2.1 then -2 else 2)
    else if i = x.1.1.2 then (if x.2.2 then -2 else 2)
    else 0

/-- `2×`-scaled vector realisation of a half-integer `E₈` root (`true ↦ -1`, `false ↦ +1`). -/
def halfVec2 (s : HalfIdx) : Fin 8 → ℤ :=
  fun i => if s.1 i then -1 else 1

/-- `2×`-scaled vector realisation of all `240` roots of `E₈` inside `Fin 8 → ℤ`. -/
def rootVec2 : E8RootIdx → (Fin 8 → ℤ) := Sum.elim d8Vec2 halfVec2

/-- Predicate asserting that `v : Fin 8 → ℤ` is one of the `240` `2×`-scaled `E₈` roots. -/
def isE8Root2 (v : Fin 8 → ℤ) : Prop := ∃ α : E8RootIdx, rootVec2 α = v

/-- Involution eigenvalue sign `(-1)^{⟨r, v⟩}` on `2×`-scaled `E₈` vectors with `4 ∣ ip4 r v`. -/
def signOf (r v : Fin 8 → ℤ) : ℤ :=
  if (ip4 r v / 4) % 2 = 0 then 1 else -1

/-- Rational Weyl reflection matrix along a `2×`-scaled `E₈` root `r`. -/
def reflMat (r : Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - ((r i : ℚ) * (r j : ℚ)) / 4

/-- Simple roots of the `A₄(B)` factor (`2×` scaled in `Fin 8 → ℤ`). -/
def B : Fin 4 → (Fin 8 → ℤ)
  | 0 => ![0, 0, 0, 0, 0, 0, -2, -2]
  | 1 => ![0, 0, 0, 0, 0, -2, 2, 0]
  | 2 => ![0, 0, 0, 0, -2, 2, 0, 0]
  | 3 => ![0, 0, 0, -2, 2, 0, 0, 0]

/-- Distributed marker root `rA = ![-1, 1, -1, -1, -1, -1, -1, 1]`. -/
def rA : Fin 8 → ℤ := ![-1, 1, -1, -1, -1, -1, -1, 1]

/-- Distributed marker root `rC = ![0, 0, 0, -2, 0, 0, 2, 0]`. -/
def rC : Fin 8 → ℤ := ![0, 0, 0, -2, 0, 0, 2, 0]

/-- Number of strictly ordered index pairs in `Fin 8`. -/
@[unconditional]
theorem card_pair_lt_8 :
    Fintype.card { p : Fin 8 × Fin 8 // p.1 < p.2 } = 28 := by decide

/-- Symmetry of the scaled integer dot product `ip4`. -/
theorem ip4_comm (u v : Fin 8 → ℤ) : ip4 u v = ip4 v u := by
  simp only [ip4]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Left additivity of the scaled integer dot product `ip4`. -/
theorem ip4_add_left (u v w : Fin 8 → ℤ) :
    ip4 (u + v) w = ip4 u w + ip4 v w := by
  simp only [ip4, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Left negation homogeneity of the scaled integer dot product `ip4`. -/
theorem ip4_neg_left (u v : Fin 8 → ℤ) :
    ip4 (-u) v = -ip4 u v := by
  simp only [ip4, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem ip4_d8Vec2 (v : Fin 8 → ℤ) (x : D8Idx) :
    ip4 v (d8Vec2 x) =
      v x.1.1.1 * (if x.2.1 then -2 else 2) + v x.1.1.2 * (if x.2.2 then -2 else 2) := by
  rcases x with ⟨⟨⟨i, j⟩, hij⟩, si, sj⟩
  have hne : i ≠ j := ne_of_lt hij
  simp only [ip4, d8Vec2]
  have hsum : ∀ k : Fin 8,
      v k * (if k = i then (if si then (-2 : ℤ) else 2)
             else if k = j then (if sj then (-2 : ℤ) else 2) else 0) =
      (if k = i then v i * (if si then (-2 : ℤ) else 2) else 0) +
      (if k = j then v j * (if sj then (-2 : ℤ) else 2) else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [hne]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/--
**Proved:** On every `D₈` root `x : D8Idx`, `signOf rC (d8Vec2 x)` equals `1` if the two
support indices agree on membership in `{3, 6}`, and `-1` otherwise.

**Intuition:** Reduces the `rC`-involution eigenvalue on the `112` integer roots to a single
Boolean parity test on coordinates `{3, 6}`.
-/
@[unconditional]
theorem signOf_rC_d8 (x : D8Idx) :
    signOf rC (d8Vec2 x) =
      if ((x.1.1.1 = 3 || x.1.1.1 = 6) = (x.1.1.2 = 3 || x.1.1.2 = 6)) then 1 else -1 := by
  rcases x with ⟨⟨⟨i, j⟩, hij⟩, si, sj⟩
  have hterm : ∀ (k : Fin 8) (s : Bool),
      rC k * (if s then (-2 : ℤ) else 2) =
      4 * (((if k = 3 then (-1 : ℤ) else 0) + (if k = 6 then 1 else 0)) *
           (if s then -1 else 1)) := by
    intro k s; fin_cases k <;> cases s <;> decide
  have hdiv : ip4 rC (d8Vec2 ⟨⟨(i, j), hij⟩, si, sj⟩) / 4 =
      (((if i = 3 then (-1 : ℤ) else 0) + (if i = 6 then 1 else 0)) * (if si then -1 else 1) +
       ((if j = 3 then (-1 : ℤ) else 0) + (if j = 6 then 1 else 0)) * (if sj then -1 else 1)) := by
    rw [ip4_d8Vec2]; dsimp only; rw [hterm, hterm]; omega
  rw [signOf, hdiv]
  have hchk : ∀ (a b : Fin 8), a < b → ∀ (sa sb : Bool),
      (if ((((if a = 3 then (-1 : ℤ) else 0) + (if a = 6 then 1 else 0)) * (if sa then -1 else 1) +
            ((if b = 3 then (-1 : ℤ) else 0) + (if b = 6 then 1 else 0)) * (if sb then -1 else 1)) % 2 = 0)
       then (1 : ℤ) else -1) =
      if ((a = 3 || a = 6) = (b = 3 || b = 6)) then 1 else -1 := by decide
  exact hchk i j hij si sj

/--
**Proved:** On every `D₈` root `x : D8Idx`, `signOf rA (d8Vec2 x)` equals `1` if membership
equality on `{1, 7}` differs from sign equality `(x.2.1 = x.2.2)`, and `-1` otherwise.

**Intuition:** Reduces the `rA`-involution eigenvalue on the `112` integer roots to a single
Boolean parity test on coordinates `{1, 7}` and the two root signs.
-/
@[unconditional]
theorem signOf_rA_d8 (x : D8Idx) :
    signOf rA (d8Vec2 x) =
      if (((x.1.1.1 = 1 || x.1.1.1 = 7) = (x.1.1.2 = 1 || x.1.1.2 = 7)) ≠ (x.2.1 = x.2.2))
      then 1 else -1 := by
  rcases x with ⟨⟨⟨i, j⟩, hij⟩, si, sj⟩
  let a : Fin 8 → Bool → ℤ := fun k s => rA k * (if s then -1 else 1)
  have hterm : ∀ k s, rA k * (if s then (-2 : ℤ) else 2) = 2 * a k s := by
    intro k s; fin_cases k <;> cases s <;> decide
  have hsum : ip4 rA (d8Vec2 ⟨⟨(i, j), hij⟩, si, sj⟩) = 2 * (a i si + a j sj) := by
    rw [ip4_d8Vec2, hterm, hterm]; ring
  have ha_val : ∀ k s, a k s = if ((k = 1 || k = 7) ≠ s) then 1 else -1 := by
    intro k s; fin_cases k <;> cases s <;> decide
  simp only [signOf, hsum, ha_val]
  cases (i = 1 || i = 7) <;> cases (j = 1 || j = 7) <;> cases si <;> cases sj <;> norm_num

/--
**Proved:** On every half-integer root `s : HalfIdx`, `signOf rC (halfVec2 s)` equals `1` if
`s.1 3 = s.1 6`, and `-1` otherwise.

**Intuition:** The `rC`-involution on spinor roots compares only the two sign bits at coordinates
`3` and `6`.
-/
@[unconditional]
theorem signOf_rC_half (s : HalfIdx) :
    signOf rC (halfVec2 s) = if s.1 3 = s.1 6 then 1 else -1 := by
  have hsum : ip4 rC (halfVec2 s) =
      (-2 : ℤ) * (if s.1 3 then -1 else 1) + 2 * (if s.1 6 then -1 else 1) := by
    simp [ip4, halfVec2, Fin.sum_univ_eight, rC]
  simp only [signOf, hsum]; cases s.1 3 <;> cases s.1 6 <;> decide

/--
**Proved:** On every half-integer root `s : HalfIdx`, `signOf rA (halfVec2 s)` equals `1` when
half the Hamming weight plus the bits at coordinates `1` and `7` is odd, and `-1` otherwise.

**Intuition:** Expresses the `rA`-involution eigenvalue on all `128` spinor roots purely through
even-weight parity and coordinates `{1, 7}`.
-/
@[unconditional]
theorem signOf_rA_half (s : HalfIdx) :
    signOf rA (halfVec2 s) =
      if ((Finset.univ.filter fun k => s.1 k = true).card / 2 +
          (if s.1 1 then 1 else 0) + (if s.1 7 then 1 else 0)) % 2 = 1
      then 1 else -1 := by
  have hsum : ip4 rA (halfVec2 s) =
      -4 + 2 * ((Finset.univ.filter fun k => s.1 k = true).card : ℤ) -
      4 * ((if s.1 1 then (1 : ℤ) else 0) + (if s.1 7 then 1 else 0)) := by
    simp only [ip4, halfVec2]
    have hpt : ∀ k : Fin 8,
        rA k * (if s.1 k then (-1 : ℤ) else 1) =
        rA k + 2 * (if s.1 k then 1 else 0) -
        4 * (if k = 1 ∨ k = 7 then (if s.1 k then 1 else 0) else 0) := by
      intro k; fin_cases k <;> cases s.1 _ <;> decide
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hrAsum : (∑ k : Fin 8, rA k) = -4 := by decide
    have hc : (∑ k : Fin 8, if s.1 k then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun k => s.1 k = true).card : ℤ) := by
      rw [Finset.card_filter]; push_cast; rfl
    have ht : (∑ k : Fin 8, if k = 1 ∨ k = 7 then (if s.1 k then (1 : ℤ) else 0) else 0) =
        (if s.1 1 then (1 : ℤ) else 0) + (if s.1 7 then 1 else 0) := by
      simp [Fin.sum_univ_eight]
    rw [hrAsum, hc, ht]
  have hs2 : (Finset.univ.filter fun k => s.1 k = true).card % 2 = 0 := s.2
  set c := (Finset.univ.filter fun k => s.1 k = true).card
  set t1 : ℕ := if s.1 1 then 1 else 0
  set t7 : ℕ := if s.1 7 then 1 else 0
  have hdiv : ip4 rA (halfVec2 s) / 4 = -1 + (c / 2 : ℤ) - (t1 : ℤ) - (t7 : ℤ) := by
    rw [hsum]
    have : ((if s.1 1 then (1 : ℤ) else 0) + (if s.1 7 then 1 else 0)) = (t1 : ℤ) + (t7 : ℤ) := by
      simp only [t1, t7]; cases s.1 1 <;> cases s.1 7 <;> norm_num
    rw [this]; omega
  simp only [signOf, hdiv]
  have hmod : ((-1 + (c / 2 : ℤ) - (t1 : ℤ) - (t7 : ℤ)) % 2 = 0) ↔
      ((c / 2 + t1 + t7) % 2 = 1) := by omega
  by_cases h : (c / 2 + t1 + t7) % 2 = 1
  · simp [hmod.mpr h, h]
  · simp [show ¬ ((-1 + (c / 2 : ℤ) - (t1 : ℤ) - (t7 : ℤ)) % 2 = 0) from fun x => h (hmod.mp x), h]

end UniversalRelativityCert.Physics.E8LatticeCore
