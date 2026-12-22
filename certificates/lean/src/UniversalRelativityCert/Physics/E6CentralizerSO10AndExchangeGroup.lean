import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Physics.E8LatticeCore

set_option autoImplicit false

/-!
# `E₆ = Z_{E₈}(su(3)_c)`, Klein-Four Real-Form Square, `SO(10) × U(1)_ψ` & `G_ex ≅ C₂³`

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the centralizer
`E₆ = Z_{E₈}(su(3)_c)` inside the `240`-root `E₈` lattice (`2×`-scaled in `Fin 8 → ℤ`, reusing
the shared definitions from `E8LatticeCore`), its Klein-four real-form square, automatic
`SO(10) × U(1)_ψ` branching of the `27`, finite colour-preserving exchange group
`G_ex = ⟨W₀, W₁, W₅⟩ ≅ C₂³`, `4 × 4` normalized hypercharge Gram matrix, and exact single-slice
anomaly obstruction numbers:
1. **`E₆ = Z_{E₈}(su(3)_c)` (`72` Roots), Cartan Matrix, Killing Ratio `2/5` & `6 × 27 = 162`:**
   Verifies `Fintype.card D8Idx = 112`, `Fintype.card HalfIdx = 128`, and
   `Fintype.card E8RootIdx = 240`, norm squared `8`, universal integrality `4 ∣ ip4`, and the
   decidable lattice characterization `isE8Root2_iff_char`. Proves a vector is orthogonal to all
   `6` colour roots `colourList` iff `v 4 = v 5 ∧ v 5 = -v 7`, counting `40 + 32 = 72` roots of
   `E₆`. Exhibits the `6` Bourbaki `E₆` simple roots `e6Simple` inside `Φ(E₆)` with Cartan
   determinant `3` (rank `6`), proves the root-trace Killing ratio
   `K_{E₆} / K_{E₈} = 48 / 120 = 2 / 5`, and decomposes the remaining `168` roots into the `6`
   colour roots plus `6` nonzero `A₂` weights of `27` roots each (`8 + 78 + 3·27 + 3·27 = 248`).
2. **`E₆` Klein-Four Square (`78 = 22 + 16 + 16 + 24`) & `SO(10) × U(1)_ψ` (`27 = 16 ⊕ 10 ⊕ 1`):**
   Verifies `rA`, `rC`, and all `6` roots of the `3` colour-preserving exchanges lie strictly in
   `Φ(E₆)`, and `sixY ∈ Submodule.span ℚ (Set.range e6q)` with exact coefficients
   `(5, 6, 10, 12, 8, 4)` for `2 • sixY`. Proves the `E₆` Klein-four census
   `16 + 16 + 16 + 24 = 72` (`22 + 16 + 16 + 24 = 78` with `6` Cartan, signatures
   `(-78, +2, +2, -14)`). Exhibits the `5` Bourbaki `D₅` simple roots inside the `40`
   `θ_A θ_C`-fixed `E₆` roots (`det = 4`), `u1Psi` orthogonal to `D₅` and `colourList`, and the
   `w = (1, 0)` `27` decomposition `7 (+,+) + 8 (+,-) + 8 (-,+) + 4 (-,-) = 27`, where
   `θ_A θ_C = -1` isolates `16` roots with constant `u1Psi` pairing `+1` and `θ_A θ_C = +1`
   isolates `10` roots with `-2` plus `1` singlet with `+4` (exact charge ratio `2 : -4 : 8`).
3. **Finite Exchange Group `G_ex = ⟨W₀, W₁, W₅⟩ ≅ C₂³` & `4 × 4` Hypercharge Gram Matrix:**
   Constructs the `3` colour-preserving double reflections `Wmat 0`, `Wmat 1`, `Wmat 2` in
   `SO(8, ℚ)` fixing `c1` and `c2`, proves involutivity, pairwise commutativity, exact
   homomorphism from `(Fin 3 → Bool, xor)`, and injectivity of all `8` words on
   `e₀ = ![1, 0, 0, 0, 0, 0, 0, 0]`. Certifies the exact `4 × 4` normalized hypercharge Gram matrix
   `yGram`, its determinant `108 / 625`, and its characteristic polynomial
   `(t - 6/5)^2 * (t^2 - (8/5) * t + 3/25)`.
4. **Honest Single-Slice Anomaly Obstruction Numbers:**
   Certifies in exact `ℤ`/`ℚ` arithmetic that the one-sided `θ_A = +1` slice has `SU(5)³`
   anomaly `4 · 1 - 3 · 1 = 1 ≠ 0`, and that the one-sided `Ŵ² = -1` multiplicity vector
   `(-3, -2, -6, -4, -2)` yields nonzero `SU(3)³ = 2`, `SU(3)² U(1)_Y = -5/6`,
   `SU(2)² U(1)_Y = 1/4`, `grav² U(1)_Y = -3`, and `U(1)_Y³ = 1/36`, contrasted with the
   `10_B + 5̄_B` positive control `(1, 1, 1, 1, 1)` where all five vanish identically.

**Intuition:** Isolating the centralizer of `su(3)_c` inside `E₈` recovers the full `E₆` real-form
square, automatic `SO(10) × U(1)_ψ` `27 = 16 ⊕ 10 ⊕ 1` structure, and an elementary abelian
`C₂³` hypercharge-exchange group while recording honestly that a single one-sided slice remains
chiral-anomalous without cross-slice cancellation.

* **Scope:** All proofs operate on the `240`-root `2×`-scaled `E₈` lattice model in
  `Fin 8 → ℤ`, rational `8 × 8` orthogonal matrices, the `4 × 4` Gram matrix of the `G_ex` orbit
  of `sixY`, and exact anomaly polynomials on multiplicity tuples.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations. Interpreting `su(3)_c`, `E₆`, `SO(10) × U(1)_ψ`, `G_ex`, and
  the `16 ⊕ 10 ⊕ 1` weights as physical gauge and matter structure remains prospective and
  requires derivation from the founding datum.
-/

namespace UniversalRelativityCert.Physics.E6CentralizerSO10AndExchangeGroup

open scoped BigOperators Matrix

-- Re-export the shared `2×`-scaled `E₈` lattice core definitions from `E8LatticeCore`.
export UniversalRelativityCert.Physics.E8LatticeCore
  (ip4 D8Idx HalfIdx E8RootIdx d8Vec2 halfVec2 rootVec2 isE8Root2 signOf reflMat B rA rC
   card_pair_lt_8 ip4_comm ip4_add_left ip4_neg_left)

open UniversalRelativityCert.Physics.E8LatticeCore
  (signOf_rC_d8 signOf_rA_d8 signOf_rC_half signOf_rA_half)

-- ## Section 1: `E₈` Base Model, `E₆ = Z_{E₈}(su(3)_c)` (`72` Roots) & `6 × 27 = 162`

/-- First `A₂` colour simple root `c₁ = B 0 + B 1`. -/
def c1 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, -2, 0, -2]

/-- Second `A₂` colour simple root `c₂ = B 2`. -/
def c2 : Fin 8 → ℤ := ![0, 0, 0, 0, -2, 2, 0, 0]

/-- Highest `A₂` colour root `c₃ = B 0 + B 1 + B 2`. -/
def c3 : Fin 8 → ℤ := ![0, 0, 0, 0, -2, 0, 0, -2]

/-- All `6` roots of `su(3)_c` (`A₂`). -/
def colourList : List (Fin 8 → ℤ) := [c1, -c1, c2, -c2, c3, -c3]

/-- Predicate asserting a vector is orthogonal to all `6` colour roots. -/
def isE6Orth (v : Fin 8 → ℤ) : Prop := ∀ c ∈ colourList, ip4 c v = 0

/-- Predicate selecting the `E₆` root indices inside `E8RootIdx`. -/
def isE6Idx (α : E8RootIdx) : Prop := isE6Orth (rootVec2 α)

instance : DecidablePred isE6Orth := fun v => inferInstanceAs (Decidable (∀ c ∈ colourList, ip4 c v = 0))
instance : DecidablePred isE6Idx := fun α => inferInstanceAs (Decidable (isE6Orth (rootVec2 α)))

/-- `A₂` weight `(⟨c₁, v⟩, ⟨c₂, v⟩)` of a `2×`-scaled `E₈` vector. -/
def a2Weight (v : Fin 8 → ℤ) : ℤ × ℤ := (ip4 c1 v / 4, ip4 c2 v / 4)

-- Parameterize `HalfIdx` by `(b₀, b₂)` and `(b₁, b₃, b₄, b₅, b₆)` with `b₇` forced by even parity.
private def halfParamEquiv : HalfIdx ≃ (Bool × Bool) × Bool × Bool × Bool × Bool × Bool where
  toFun s := ((s.1 0, s.1 2), s.1 1, s.1 3, s.1 4, s.1 5, s.1 6)
  invFun t :=
    let b0 := t.1.1; let b2 := t.1.2
    let b1 := t.2.1; let b3 := t.2.2.1; let b4 := t.2.2.2.1
    let b5 := t.2.2.2.2.1; let b6 := t.2.2.2.2.2
    let p : ℕ :=
      (if b0 then 1 else 0) + (if b2 then 1 else 0) +
      (if b1 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) +
      (if b5 then 1 else 0) + (if b6 then 1 else 0)
    let b7 : Bool := decide (p % 2 = 1)
    let s : Fin 8 → Bool
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7
    ⟨s, by
      have hc : (Finset.univ.filter fun k : Fin 8 => s k = true).card =
          p + (if b7 then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_eight]
        simp only [s, p]; omega
      rw [hc]
      by_cases h : p % 2 = 1 <;> simp [b7, h] <;> omega⟩
  left_inv s := by
    apply Subtype.ext; funext k
    have hc : (Finset.univ.filter fun j : Fin 8 => s.1 j = true).card =
        (if s.1 0 then 1 else 0) + (if s.1 1 then 1 else 0) + (if s.1 2 then 1 else 0) +
        (if s.1 3 then 1 else 0) + (if s.1 4 then 1 else 0) + (if s.1 5 then 1 else 0) +
        (if s.1 6 then 1 else 0) + (if s.1 7 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_eight]
    have hev := s.2
    rw [hc] at hev
    fin_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change decide (_ % 2 = 1) = s.1 7
      set p0 :=
        (if s.1 0 then 1 else 0) + (if s.1 2 then 1 else 0) +
        (if s.1 1 then 1 else 0) + (if s.1 3 then 1 else 0) + (if s.1 4 then 1 else 0) +
        (if s.1 5 then 1 else 0) + (if s.1 6 then 1 else 0)
      have hev' : (p0 + (if s.1 7 then 1 else 0)) % 2 = 0 := by
        have hp : p0 = (if s.1 0 then 1 else 0) + (if s.1 1 then 1 else 0) +
            (if s.1 2 then 1 else 0) + (if s.1 3 then 1 else 0) + (if s.1 4 then 1 else 0) +
            (if s.1 5 then 1 else 0) + (if s.1 6 then 1 else 0) := by dsimp [p0]; omega
        rw [hp]; exact hev
      change decide (p0 % 2 = 1) = s.1 7
      cases h7 : s.1 7
      · rw [h7] at hev'; rw [decide_eq_false_iff_not]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hev'; omega
      · rw [h7] at hev'; rw [decide_eq_true_iff]
        simp only [↓reduceIte] at hev'; omega
  right_inv t := by
    rcases t with ⟨⟨b0, b2⟩, b1, b3, b4, b5, b6⟩; rfl

private def rest2 (p : Bool × Bool) : ℕ :=
  (if p.1 then 1 else 0) + (if p.2 then 1 else 0)

private theorem sum_rest2 {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    (∑ p : Bool × Bool, f (rest2 p)) = f 0 + f 1 + f 1 + f 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  simp only [rest2, ↓reduceIte, Bool.false_eq_true, Fintype.sum_bool]
  abel

private def halfFromParam (m : ℕ) (b1 b3 b4 b5 b6 : Bool) : ℕ × Bool :=
  let p := m + (if b1 then 1 else 0) + (if b3 then 1 else 0) +
    (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0)
  let b7 := decide (p % 2 = 1)
  (p + (if b7 then 1 else 0), b7)

private theorem sum_halfParam {α : Type*} [AddCommMonoid α]
    (f : ℕ → Bool → Bool → Bool → Bool → Bool → α) :
    (∑ t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool,
      f (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) =
    (∑ x : Bool × Bool × Bool × Bool × Bool, f 0 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) +
    (∑ x : Bool × Bool × Bool × Bool × Bool, f 1 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) +
    (∑ x : Bool × Bool × Bool × Bool × Bool, f 1 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) +
    (∑ x : Bool × Bool × Bool × Bool × Bool, f 2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  rw [Fintype.sum_prod_type]
  exact sum_rest2 fun m => ∑ x : Bool × Bool × Bool × Bool × Bool, f m x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

private theorem halfParamEquiv_card (t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool) :
    (Finset.univ.filter fun k : Fin 8 => (halfParamEquiv.symm t).1 k = true).card =
      (halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).1 := by
  rcases t with ⟨⟨b0, b2⟩, b1, b3, b4, b5, b6⟩
  rw [Finset.card_filter, Fin.sum_univ_eight]
  simp only [halfParamEquiv, Equiv.coe_fn_symm_mk, halfFromParam, rest2]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

private theorem halfParamEquiv_b7 (t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool) :
    (halfParamEquiv.symm t).1 7 =
      (halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).2 := rfl

/--
**Proved:** The finite `E₈` root index type satisfies `Fintype.card D8Idx = 112`,
`Fintype.card HalfIdx = 128`, and `Fintype.card E8RootIdx = 240`.

**Intuition:** Exact combinatorial census of the `112` integer-type and `128` half-integer-type
roots composing `Φ(E₈)`.
-/
@[unconditional]
theorem e8_root_card :
    Fintype.card D8Idx = 112 ∧
    Fintype.card HalfIdx = 128 ∧
    Fintype.card E8RootIdx = 240 := by
  have hd8 : Fintype.card D8Idx = 112 := by
    simp [D8Idx, Fintype.card_prod, card_pair_lt_8]
  have hhalf : Fintype.card HalfIdx = 128 := by
    rw [Fintype.card_congr halfParamEquiv]
    simp [Fintype.card_prod]
  have hsum : Fintype.card E8RootIdx = 240 := by
    change Fintype.card (D8Idx ⊕ HalfIdx) = 240
    rw [Fintype.card_sum, hd8, hhalf]
  exact ⟨hd8, hhalf, hsum⟩

private theorem d8_half_ip4_dvd_four (x : D8Idx) (s : HalfIdx) :
    (4 : ℤ) ∣ ip4 (d8Vec2 x) (halfVec2 s) := by
  rcases x with ⟨⟨⟨i, j⟩, hij⟩, si, sj⟩
  have hne : i ≠ j := ne_of_lt hij
  simp only [ip4, d8Vec2, halfVec2]
  have hsum : ∀ k : Fin 8,
      (if k = i then (if si then (-2 : ℤ) else 2)
       else if k = j then (if sj then (-2 : ℤ) else 2) else 0) *
      (if s.1 k then (-1 : ℤ) else 1) =
      (if k = i then (if si then (-2 : ℤ) else 2) * (if s.1 i then (-1 : ℤ) else 1) else 0) +
      (if k = j then (if sj then (-2 : ℤ) else 2) * (if s.1 j then (-1 : ℤ) else 1) else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [hne]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases si <;> cases sj <;> cases s.1 i <;> cases s.1 j <;> decide

/--
**Proved:** Every `rootVec2 α` has squared norm `8`, and `4 ∣ ip4 (rootVec2 α) (rootVec2 β)` for
all `α, β : E8RootIdx`.

**Intuition:** Confirms the `2×`-scaled `E₈` model is simply-laced and integral.
-/
@[unconditional]
theorem e8_norm_and_integrality :
    (∀ α : E8RootIdx, ip4 (rootVec2 α) (rootVec2 α) = 8) ∧
    (∀ α β : E8RootIdx, (4 : ℤ) ∣ ip4 (rootVec2 α) (rootVec2 β)) := by
  constructor
  · intro α
    cases α with
    | inl x =>
      rcases x with ⟨⟨⟨i, j⟩, hij⟩, si, sj⟩
      have hne : i ≠ j := ne_of_lt hij
      simp only [rootVec2, Sum.elim_inl, ip4, d8Vec2]
      have hsum : ∀ k : Fin 8,
          (if k = i then (if si then (-2 : ℤ) else 2)
           else if k = j then (if sj then (-2 : ℤ) else 2) else 0) *
          (if k = i then (if si then (-2 : ℤ) else 2)
           else if k = j then (if sj then (-2 : ℤ) else 2) else 0) =
          (if k = i then 4 else 0) + (if k = j then 4 else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki; cases si <;> simp [hne]
        · by_cases hkj : k = j
          · subst hkj; cases sj <;> simp [hki]
          · simp [hki, hkj]
      simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    | inr s =>
      simp only [rootVec2, Sum.elim_inr, ip4, halfVec2]
      have hterm : ∀ k : Fin 8,
          (if s.1 k then (-1 : ℤ) else 1) * (if s.1 k then (-1 : ℤ) else 1) = 1 := by
        intro k; cases s.1 k <;> norm_num
      simp [hterm]
  · intro α β
    cases α with
    | inl x =>
      cases β with
      | inl y =>
        simp only [rootVec2, Sum.elim_inl, ip4]
        apply Finset.dvd_sum; intro k _; simp only [d8Vec2]; split_ifs <;> decide
      | inr s => exact d8_half_ip4_dvd_four x s
    | inr s =>
      cases β with
      | inl y =>
        rw [rootVec2, Sum.elim_inr, Sum.elim_inl, ip4_comm]
        exact d8_half_ip4_dvd_four y s
      | inr t =>
        simp only [rootVec2, Sum.elim_inr, ip4, halfVec2]
        have hterm : ∀ k : Fin 8,
            (if s.1 k then (-1 : ℤ) else 1) * (if t.1 k then (-1 : ℤ) else 1) =
            1 - 2 * (if s.1 k ≠ t.1 k then (1 : ℤ) else 0) := by
          intro k; cases s.1 k <;> cases t.1 k <;> norm_num
        simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        have hparity : ∀ k : Fin 8,
            (if s.1 k then (1 : ℤ) else 0) + (if t.1 k then (1 : ℤ) else 0) =
            (if s.1 k ≠ t.1 k then (1 : ℤ) else 0) +
            2 * (if s.1 k = true ∧ t.1 k = true then (1 : ℤ) else 0) := by
          intro k; cases s.1 k <;> cases t.1 k <;> norm_num
        have hsum_par := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hparity k)
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_par
        have hs : (∑ k : Fin 8, if s.1 k then (1 : ℤ) else 0) =
            ((Finset.univ.filter fun k => s.1 k = true).card : ℤ) := by
          rw [Finset.card_filter]; push_cast; rfl
        have ht : (∑ k : Fin 8, if t.1 k then (1 : ℤ) else 0) =
            ((Finset.univ.filter fun k => t.1 k = true).card : ℤ) := by
          rw [Finset.card_filter]; push_cast; rfl
        have hs2 : ((Finset.univ.filter fun k => s.1 k = true).card : ℤ) % 2 = 0 := by
          exact_mod_cast s.2
        have ht2 : ((Finset.univ.filter fun k => t.1 k = true).card : ℤ) % 2 = 0 := by
          exact_mod_cast t.2
        omega

/--
**Proved:** A vector `v : Fin 8 → ℤ` satisfies `isE8Root2 v` iff `ip4 v v = 8`, all coordinates
share the same parity, and `(∑ k, v k) % 4 = 0`.

**Intuition:** Intrinsic, decidable lattice characterization of the `240` `2×`-scaled `E₈` roots.
-/
@[unconditional]
theorem isE8Root2_iff_char (v : Fin 8 → ℤ) :
    isE8Root2 v ↔
      ip4 v v = 8 ∧
      ((∀ k, Even (v k)) ∨ (∀ k, Odd (v k))) ∧
      (∑ k : Fin 8, v k) % 4 = 0 := by
  constructor
  · rintro ⟨α, rfl⟩
    refine ⟨e8_norm_and_integrality.1 α, ?_, ?_⟩
    · cases α with
      | inl x =>
        left; intro k; simp only [rootVec2, Sum.elim_inl, d8Vec2]; split_ifs <;> decide
      | inr s =>
        right; intro k; simp only [rootVec2, Sum.elim_inr, halfVec2]; split_ifs <;> decide
    · cases α with
      | inl x =>
        rcases x with ⟨⟨⟨i, j⟩, hij⟩, si, sj⟩
        have hne : i ≠ j := ne_of_lt hij
        simp only [rootVec2, Sum.elim_inl, d8Vec2]
        have hpt : ∀ k : Fin 8,
            (if k = i then (if si then (-2 : ℤ) else 2)
             else if k = j then (if sj then (-2 : ℤ) else 2) else 0) =
            (if k = i then (if si then (-2 : ℤ) else 2) else 0) +
            (if k = j then (if sj then (-2 : ℤ) else 2) else 0) := by
          intro k
          by_cases hki : k = i
          · subst hki; simp [hne]
          · by_cases hkj : k = j
            · subst hkj; simp [hki]
            · simp [hki, hkj]
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        cases si <;> cases sj <;> decide
      | inr s =>
        simp only [rootVec2, Sum.elim_inr, halfVec2]
        have hpt : ∀ k : Fin 8,
            (if s.1 k then (-1 : ℤ) else 1) = 1 - 2 * (if s.1 k then (1 : ℤ) else 0) := by
          intro k; cases s.1 k <;> norm_num
        simp only [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        have hc : (∑ k : Fin 8, if s.1 k then (1 : ℤ) else 0) =
            ((Finset.univ.filter fun k => s.1 k = true).card : ℤ) := by
          rw [Finset.card_filter]; push_cast; rfl
        have hs2 : ((Finset.univ.filter fun k => s.1 k = true).card : ℤ) % 2 = 0 := by
          exact_mod_cast s.2
        omega
  · rintro ⟨hnorm, hpar, hsum4⟩
    rcases hpar with hev | hodd
    · have hval : ∀ k : Fin 8, v k = -2 ∨ v k = 0 ∨ v k = 2 := by
        intro k
        rcases hev k with ⟨m, hm⟩
        have hle : v k * v k ≤ ip4 v v :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ k)
        rw [hnorm, hm] at hle
        have hlo : -1 ≤ m := by nlinarith
        have hhi : m ≤ 1 := by nlinarith
        have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
        rcases this with rfl | rfl | rfl <;> omega
      let S := Finset.univ.filter (fun k : Fin 8 => v k ≠ 0)
      have hsq : ∀ k : Fin 8, v k * v k = if v k ≠ 0 then 4 else 0 := by
        intro k; rcases hval k with h | h | h <;> simp [h]
      have hcard : S.card = 2 := by
        have htot : (∑ k : Fin 8, v k * v k) = 4 * (S.card : ℤ) := by
          simp only [hsq, S, Finset.card_filter]; push_cast; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_; split_ifs <;> norm_num
        change (∑ k : Fin 8, v k * v k) = 8 at hnorm; omega
      rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, hSab⟩
      let i := min a b; let j := max a b
      have hij : i < j := lt_of_le_of_ne min_le_max (by
        intro heq; apply hab
        rcases le_total a b with h | h
        · simpa [i, j, min_eq_left h, max_eq_right h] using heq
        · simpa [i, j, min_eq_right h, max_eq_left h] using heq.symm)
      have hSij : S = {i, j} := by
        rw [hSab]
        rcases le_total a b with h | h
        · simp [i, j, min_eq_left h, max_eq_right h]
        · simp [i, j, min_eq_right h, max_eq_left h, Finset.pair_comm]
      have hvi : v i = -2 ∨ v i = 2 := by
        have hiS : i ∈ S := by rw [hSij]; simp
        have hne : v i ≠ 0 := (Finset.mem_filter.mp hiS).2
        rcases hval i with h | h | h
        · exact Or.inl h
        · exact absurd h hne
        · exact Or.inr h
      have hvj : v j = -2 ∨ v j = 2 := by
        have hjS : j ∈ S := by rw [hSij]; simp
        have hne : v j ≠ 0 := (Finset.mem_filter.mp hjS).2
        rcases hval j with h | h | h
        · exact Or.inl h
        · exact absurd h hne
        · exact Or.inr h
      refine ⟨Sum.inl ⟨⟨(i, j), hij⟩, decide (v i = -2), decide (v j = -2)⟩, ?_⟩
      funext k
      simp only [rootVec2, Sum.elim_inl, d8Vec2]
      by_cases hki : k = i
      · subst hki; rcases hvi with h | h <;> simp [h]
      · by_cases hkj : k = j
        · subst hkj; rcases hvj with h | h <;> simp [hki, h]
        · simp only [hki, hkj, ↓reduceIte]
          by_contra hne
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hne⟩
          rw [hSij] at hkS; simp [hki, hkj] at hkS
    · have hval : ∀ k : Fin 8, v k = -1 ∨ v k = 1 := by
        intro k
        have hdiff : ∑ j : Fin 8, (v j * v j - 1) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          change ip4 v v - 8 = 0; omega
        have hnn : ∀ j ∈ Finset.univ, 0 ≤ v j * v j - 1 := by
          intro j _; rcases hodd j with ⟨m, hm⟩; rw [hm]
          have : 0 ≤ m * (m + 1) := by by_cases h : 0 ≤ m <;> nlinarith
          linarith
        have hk0 : v k * v k - 1 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff k (Finset.mem_univ k)
        rcases mul_eq_zero.mp (show (v k - 1) * (v k + 1) = 0 by linarith) with h | h
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      let f : Fin 8 → Bool := fun k => decide (v k = -1)
      have heven : (Finset.univ.filter fun k => f k = true).card % 2 = 0 := by
        have hsum_eq : (∑ k : Fin 8, v k) =
            8 - 2 * ((Finset.univ.filter fun k => f k = true).card : ℤ) := by
          have hpt : ∀ k : Fin 8, v k = 1 - 2 * (if f k = true then (1 : ℤ) else 0) := by
            intro k; rcases hval k with h | h <;> simp [f, h]
          simp only [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
          rw [Finset.card_filter]; push_cast; rfl
        rw [hsum_eq] at hsum4; omega
      refine ⟨Sum.inr ⟨f, heven⟩, ?_⟩
      funext k
      simp only [rootVec2, Sum.elim_inr, halfVec2]
      rcases hval k with h | h <;> simp [f, h]

/-- Decidable Boolean test equivalent to `isE8Root2`. -/
def isE8Root2Bool (v : Fin 8 → ℤ) : Bool :=
  decide (ip4 v v = 8) &&
  (decide (∀ k : Fin 8, v k % 2 = 0) || decide (∀ k : Fin 8, v k % 2 = 1)) &&
  decide ((∑ k : Fin 8, v k) % 4 = 0)

private theorem isE8Root2_iff_bool (v : Fin 8 → ℤ) : isE8Root2 v ↔ isE8Root2Bool v = true := by
  rw [isE8Root2_iff_char]
  simp only [isE8Root2Bool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    rcases h2 with h | h
    · left; intro k; rcases h k with ⟨m, hm⟩; omega
    · right; intro k; rcases h k with ⟨m, hm⟩; omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_, h3⟩
    rcases h2 with h | h
    · left; intro k; exact ⟨v k / 2, by have := h k; omega⟩
    · right; intro k; exact ⟨v k / 2, by have := h k; omega⟩

instance : DecidablePred isE8Root2 := fun v =>
  decidable_of_iff (isE8Root2Bool v = true) (isE8Root2_iff_bool v).symm

/--
**Proved:** A vector `v : Fin 8 → ℤ` is orthogonal to all `6` colour roots in `colourList` if and
only if `v 4 = v 5 ∧ v 5 = -v 7`.

**Intuition:** Because all `6` `su(3)_c` roots live in coordinates `{4, 5, 7}`, the entire
`Z_{E₈}(su(3)_c)` centralizer condition reduces to two linear equations on those three entries.
-/
@[unconditional]
theorem isE6Orth_iff (v : Fin 8 → ℤ) :
    isE6Orth v ↔ v 4 = v 5 ∧ v 5 = -v 7 := by
  have hc1 : ip4 c1 v = -2 * (v 5 + v 7) := by
    simp [ip4, c1, Fin.sum_univ_eight]; ring
  have hc2 : ip4 c2 v = 2 * (v 5 - v 4) := by
    simp [ip4, c2, Fin.sum_univ_eight]; ring
  have hc3 : ip4 c3 v = -2 * (v 4 + v 7) := by
    simp [ip4, c3, Fin.sum_univ_eight]; ring
  simp only [isE6Orth, colourList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ip4_neg_left, hc1, hc2, hc3]
  omega

private theorem ip4_d8Vec2 (u : Fin 8 → ℤ) (x : D8Idx) :
    ip4 u (d8Vec2 x) =
      u x.1.1.1 * (if x.2.1 then -2 else 2) + u x.1.1.2 * (if x.2.2 then -2 else 2) := by
  rcases x with ⟨⟨⟨i, j⟩, hij⟩, si, sj⟩
  have hne : i ≠ j := ne_of_lt hij
  simp only [ip4, d8Vec2]
  have hpt : ∀ k : Fin 8,
      u k * (if k = i then (if si then (-2 : ℤ) else 2)
             else if k = j then (if sj then (-2 : ℤ) else 2) else 0) =
      (if k = i then u i * (if si then (-2 : ℤ) else 2) else 0) +
      (if k = j then u j * (if sj then (-2 : ℤ) else 2) else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [hne]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem ip4_c1_half (s : HalfIdx) :
    ip4 c1 (halfVec2 s) / 4 =
      ((if s.1 5 then (1 : ℤ) else 0) + (if s.1 7 then 1 else 0) - 1) := by
  have h : ip4 c1 (halfVec2 s) =
      -2 * (if s.1 5 then (-1 : ℤ) else 1) - 2 * (if s.1 7 then (-1 : ℤ) else 1) := by
    simp [ip4, c1, halfVec2, Fin.sum_univ_eight]; cases s.1 5 <;> cases s.1 7 <;> norm_num
  rw [h]; cases s.1 5 <;> cases s.1 7 <;> decide

private theorem ip4_c2_half (s : HalfIdx) :
    ip4 c2 (halfVec2 s) / 4 =
      ((if s.1 4 then (1 : ℤ) else 0) - (if s.1 5 then 1 else 0)) := by
  have h : ip4 c2 (halfVec2 s) =
      -2 * (if s.1 4 then (-1 : ℤ) else 1) + 2 * (if s.1 5 then (-1 : ℤ) else 1) := by
    simp [ip4, c2, halfVec2, Fin.sum_univ_eight]
  rw [h]; cases s.1 4 <;> cases s.1 5 <;> decide

private theorem a2Weight_half (s : HalfIdx) :
    a2Weight (halfVec2 s) =
      ((if s.1 5 then (1 : ℤ) else 0) + (if s.1 7 then 1 else 0) - 1,
       (if s.1 4 then (1 : ℤ) else 0) - (if s.1 5 then 1 else 0)) := by
  simp only [a2Weight, ip4_c1_half, ip4_c2_half]

private theorem isE6Idx_d8_iff (x : D8Idx) :
    isE6Idx (Sum.inl x) ↔
      x.1.1.1 ≠ 4 ∧ x.1.1.1 ≠ 5 ∧ x.1.1.1 ≠ 7 ∧
      x.1.1.2 ≠ 4 ∧ x.1.1.2 ≠ 5 ∧ x.1.1.2 ≠ 7 := by
  rcases x with ⟨⟨⟨i, j⟩, hij⟩, si, sj⟩
  have hne : i ≠ j := ne_of_lt hij
  change isE6Orth (d8Vec2 ⟨⟨(i, j), hij⟩, si, sj⟩) ↔ _
  rw [isE6Orth_iff]
  have hv : ∀ k : Fin 8,
      d8Vec2 ⟨⟨(i, j), hij⟩, si, sj⟩ k =
      (if k = i then (if si then (-2 : ℤ) else 2) else 0) +
      (if k = j then (if sj then (-2 : ℤ) else 2) else 0) := by
    intro k
    simp only [d8Vec2]
    by_cases hki : k = i
    · subst hki; simp [hne]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  rw [hv 4, hv 5, hv 7]
  have hchk : ∀ (a b : Fin 8), a < b → ∀ (sa sb : Bool),
      (((if (4 : Fin 8) = a then (if sa then (-2 : ℤ) else 2) else 0) +
        (if (4 : Fin 8) = b then (if sb then (-2 : ℤ) else 2) else 0) =
        (if (5 : Fin 8) = a then (if sa then (-2 : ℤ) else 2) else 0) +
        (if (5 : Fin 8) = b then (if sb then (-2 : ℤ) else 2) else 0)) ∧
       ((if (5 : Fin 8) = a then (if sa then (-2 : ℤ) else 2) else 0) +
        (if (5 : Fin 8) = b then (if sb then (-2 : ℤ) else 2) else 0) =
        -((if (7 : Fin 8) = a then (if sa then (-2 : ℤ) else 2) else 0) +
          (if (7 : Fin 8) = b then (if sb then (-2 : ℤ) else 2) else 0)))) ↔
      (a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 7 ∧ b ≠ 4 ∧ b ≠ 5 ∧ b ≠ 7) := by decide
  exact hchk i j hij si sj

private theorem isE6Idx_half_iff (s : HalfIdx) :
    isE6Idx (Sum.inr s) ↔ s.1 4 = s.1 5 ∧ s.1 5 = !s.1 7 := by
  change isE6Orth (halfVec2 s) ↔ _
  rw [isE6Orth_iff]
  simp only [halfVec2]
  cases s.1 4 <;> cases s.1 5 <;> cases s.1 7 <;> decide

private theorem e6_d8_card :
    (Finset.univ.filter fun x : D8Idx => isE6Idx (Sum.inl x)).card = 40 := by
  rw [Finset.card_filter]
  change (∑ x : { p : Fin 8 × Fin 8 // p.1 < p.2 } × Bool × Bool, _) = 40
  rw [Fintype.sum_prod_type]
  have hinner : ∀ p : { p : Fin 8 × Fin 8 // p.1 < p.2 },
      (∑ sb : Bool × Bool, if isE6Idx (Sum.inl (p, sb)) then (1 : ℕ) else 0) =
      if p.1.1 ≠ 4 ∧ p.1.1 ≠ 5 ∧ p.1.1 ≠ 7 ∧ p.1.2 ≠ 4 ∧ p.1.2 ≠ 5 ∧ p.1.2 ≠ 7 then 4 else 0 := by
    intro p
    simp only [isE6Idx_d8_iff, Fintype.sum_prod_type, Fintype.sum_bool]
    split_ifs <;> norm_num
  simp only [hinner]
  decide

private theorem e6_half_card :
    (Finset.univ.filter fun s : HalfIdx => isE6Idx (Sum.inr s)).card = 32 := by
  rw [Finset.card_filter]
  calc (∑ s : HalfIdx, if isE6Idx (Sum.inr s) then (1 : ℕ) else 0)
      = ∑ t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool,
          if isE6Idx (Sum.inr (halfParamEquiv.symm t)) then (1 : ℕ) else 0 := by
          symm; exact Fintype.sum_equiv halfParamEquiv.symm _ _ fun _ => rfl
    _ = ∑ t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool,
          if t.2.2.2.1 = t.2.2.2.2.1 ∧
             t.2.2.2.2.1 = !(halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).2
          then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have h := isE6Idx_half_iff (halfParamEquiv.symm t)
          rw [halfParamEquiv_b7] at h
          exact if_congr h rfl rfl
    _ = 32 := by
          rw [sum_halfParam fun m b1 b3 b4 b5 b6 =>
            if b4 = b5 ∧ b5 = !(halfFromParam m b1 b3 b4 b5 b6).2 then (1 : ℕ) else 0]
          decide

/--
**Proved:** Exactly `72` roots of `E₈` lie in `Z_{E₈}(su(3)_c)` (`40` `D₈` roots plus `32`
half-integer roots).

**Intuition:** Recovers the exact `72`-root system `Φ(E₆)` (`6 + 72 = 78 = dim e₆`) as the
centralizer of `su(3)_c` inside `E₈`.
-/
@[unconditional]
theorem e6_root_count_72 :
    (Finset.univ.filter fun x : D8Idx => isE6Idx (Sum.inl x)).card = 40 ∧
    (Finset.univ.filter fun s : HalfIdx => isE6Idx (Sum.inr s)).card = 32 ∧
    (Finset.univ.filter isE6Idx).card = 72 := by
  have htot : (Finset.univ.filter isE6Idx).card =
      (Finset.univ.filter fun x : D8Idx => isE6Idx (Sum.inl x)).card +
      (Finset.univ.filter fun s : HalfIdx => isE6Idx (Sum.inr s)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_sum_type _
  rw [htot, e6_d8_card, e6_half_card]
  exact ⟨rfl, rfl, rfl⟩

/-- Exact Bourbaki `E₆` simple roots (`2×`-scaled in `Fin 8 → ℤ`). -/
def e6Simple : Fin 6 → (Fin 8 → ℤ)
  | 0 => ![0, 0, 0, -2, 0, 0, 2, 0]
  | 1 => ![2, 2, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 0, -2, 2, 0, 0, 0, 0]
  | 3 => ![0, -2, 2, 0, 0, 0, 0, 0]
  | 4 => ![-2, 2, 0, 0, 0, 0, 0, 0]
  | 5 => ![1, -1, -1, -1, -1, -1, -1, 1]

/-- Rational embedding of the `6` Bourbaki `E₆` simple roots. -/
def e6q (i : Fin 6) : Fin 8 → ℚ := fun k => (e6Simple i k : ℚ)

/-- Standard Bourbaki `E₆` Cartan matrix. -/
def E6Cartan : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 2,  0, -1,  0,  0,  0;
      0,  2,  0, -1,  0,  0;
     -1,  0,  2, -1,  0,  0;
      0, -1, -1,  2, -1,  0;
      0,  0,  0, -1,  2, -1;
      0,  0,  0,  0, -1,  2]

/--
**Proved:** All `6` Bourbaki simple roots `e6Simple i` lie in `Φ(E₈)` and satisfy `isE6Orth`,
their Gram matrix `ip4 (e6Simple i) (e6Simple j) / 4` equals `E6Cartan`, and `E6Cartan.det = 3`
(rank `6`).

**Intuition:** Exhibits an explicit Bourbaki `E₆` simple-root basis inside `Z_{E₈}(su(3)_c)`.
-/
@[unconditional]
theorem e6_bourbaki_cartan_and_det :
    (∀ i : Fin 6, isE8Root2 (e6Simple i) ∧ isE6Orth (e6Simple i)) ∧
    Matrix.of (fun i j : Fin 6 => ip4 (e6Simple i) (e6Simple j) / 4) = E6Cartan ∧
    E6Cartan.det = 3 := by
  refine ⟨by decide, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · simp [E6Cartan, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

private theorem rC_d8_ip4_div4 (x : D8Idx) :
    ip4 rC (d8Vec2 x) / 4 =
      (((if x.1.1.1 = 3 then (-1 : ℤ) else 0) + (if x.1.1.1 = 6 then 1 else 0)) *
         (if x.2.1 then -1 else 1) +
       ((if x.1.1.2 = 3 then (-1 : ℤ) else 0) + (if x.1.1.2 = 6 then 1 else 0)) *
         (if x.2.2 then -1 else 1)) := by
  rw [ip4_d8Vec2]
  have hterm : ∀ (k : Fin 8) (s : Bool),
      rC k * (if s then (-2 : ℤ) else 2) =
      4 * (((if k = 3 then (-1 : ℤ) else 0) + (if k = 6 then 1 else 0)) *
           (if s then -1 else 1)) := by
    intro k s; fin_cases k <;> cases s <;> decide
  rw [hterm, hterm]; omega

private theorem e6_root_trace_rC :
    (∑ α ∈ Finset.univ.filter isE6Idx, (ip4 rC (rootVec2 α) / 4) ^ 2) = 48 := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  have hd8 : (∑ x : D8Idx, if isE6Idx (Sum.inl x) then (ip4 rC (d8Vec2 x) / 4) ^ 2 else 0) = 32 := by
    change (∑ x : { p : Fin 8 × Fin 8 // p.1 < p.2 } × Bool × Bool, _) = 32
    rw [Fintype.sum_prod_type]
    have hinner : ∀ p : { p : Fin 8 × Fin 8 // p.1 < p.2 },
        (∑ sb : Bool × Bool,
          if isE6Idx (Sum.inl (p, sb)) then (ip4 rC (d8Vec2 (p, sb)) / 4) ^ 2 else 0) =
        if p.1.1 ≠ 4 ∧ p.1.1 ≠ 5 ∧ p.1.1 ≠ 7 ∧ p.1.2 ≠ 4 ∧ p.1.2 ≠ 5 ∧ p.1.2 ≠ 7 then
          ((if p.1.1 = 3 ∧ p.1.2 = 6 then (8 : ℤ) else 0) +
           (if (p.1.1 = 3 || p.1.1 = 6) ≠ (p.1.2 = 3 || p.1.2 = 6) then 4 else 0))
        else 0 := by
      intro p
      simp only [isE6Idx_d8_iff, rC_d8_ip4_div4, Fintype.sum_prod_type, Fintype.sum_bool]
      have hchk : ∀ (a b : Fin 8), a < b →
          let x0 := ((if a = 3 then (-1 : ℤ) else 0) + (if a = 6 then 1 else 0)) * (-1) +
                    ((if b = 3 then (-1 : ℤ) else 0) + (if b = 6 then 1 else 0)) * (-1)
          let x1 := ((if a = 3 then (-1 : ℤ) else 0) + (if a = 6 then 1 else 0)) * (-1) +
                    ((if b = 3 then (-1 : ℤ) else 0) + (if b = 6 then 1 else 0)) * 1
          let x2 := ((if a = 3 then (-1 : ℤ) else 0) + (if a = 6 then 1 else 0)) * 1 +
                    ((if b = 3 then (-1 : ℤ) else 0) + (if b = 6 then 1 else 0)) * (-1)
          let x3 := ((if a = 3 then (-1 : ℤ) else 0) + (if a = 6 then 1 else 0)) * 1 +
                    ((if b = 3 then (-1 : ℤ) else 0) + (if b = 6 then 1 else 0)) * 1
          x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 =
          (if a = 3 ∧ b = 6 then 8 else 0) +
          (if (a = 3 || a = 6) ≠ (b = 3 || b = 6) then 4 else 0) := by decide
      by_cases he : p.1.1 ≠ 4 ∧ p.1.1 ≠ 5 ∧ p.1.1 ≠ 7 ∧ p.1.2 ≠ 4 ∧ p.1.2 ≠ 5 ∧ p.1.2 ≠ 7
      · simp [he]
        have h := hchk p.1.1 p.1.2 p.2
        dsimp only at h
        by_cases hneq : (decide (p.1.1 = 3) || decide (p.1.1 = 6)) =
            (decide (p.1.2 = 3) || decide (p.1.2 = 6))
        · simp [hneq] at h ⊢; linarith
        · simp [hneq] at h ⊢; linarith
      · simp [he]
    simp only [hinner]; decide
  have hhalf : (∑ s : HalfIdx, if isE6Idx (Sum.inr s) then (ip4 rC (halfVec2 s) / 4) ^ 2 else 0) = 16 := by
    have hpt : ∀ s : HalfIdx,
        (ip4 rC (halfVec2 s) / 4) ^ 2 = if s.1 3 ≠ s.1 6 then (1 : ℤ) else 0 := by
      intro s
      have hsum : ip4 rC (halfVec2 s) =
          (-2 : ℤ) * (if s.1 3 then -1 else 1) + 2 * (if s.1 6 then -1 else 1) := by
        simp [ip4, halfVec2, Fin.sum_univ_eight, rC]
      rw [hsum]; cases s.1 3 <;> cases s.1 6 <;> decide
    simp only [hpt]
    calc (∑ s : HalfIdx, if isE6Idx (Sum.inr s) then (if s.1 3 ≠ s.1 6 then (1 : ℤ) else 0) else 0)
        = ∑ t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool,
            if t.2.2.2.1 = t.2.2.2.2.1 ∧
               t.2.2.2.2.1 = !(halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).2
            then (if t.2.2.1 ≠ t.2.2.2.2.2 then (1 : ℤ) else 0) else 0 := by
            symm
            refine Fintype.sum_equiv halfParamEquiv.symm _ _ fun t => ?_
            have h := isE6Idx_half_iff (halfParamEquiv.symm t)
            rw [halfParamEquiv_b7] at h
            exact if_congr h.symm rfl rfl
      _ = 16 := by
            rw [sum_halfParam fun m b1 b3 b4 b5 b6 =>
              if b4 = b5 ∧ b5 = !(halfFromParam m b1 b3 b4 b5 b6).2
              then (if b3 ≠ b6 then (1 : ℤ) else 0) else 0]
            decide
  change (∑ x : D8Idx, if isE6Idx (Sum.inl x) then (ip4 rC (d8Vec2 x) / 4) ^ 2 else 0) +
    (∑ s : HalfIdx, if isE6Idx (Sum.inr s) then (ip4 rC (halfVec2 s) / 4) ^ 2 else 0) = 48
  rw [hd8, hhalf]; norm_num

private theorem e8_root_trace_rC :
    (∑ α : E8RootIdx, (ip4 rC (rootVec2 α) / 4) ^ 2) = 120 := by
  rw [Fintype.sum_sum_type]
  have hd8 : (∑ x : D8Idx, (ip4 rC (d8Vec2 x) / 4) ^ 2) = 56 := by
    change (∑ x : { p : Fin 8 × Fin 8 // p.1 < p.2 } × Bool × Bool, _) = 56
    rw [Fintype.sum_prod_type]
    have hinner : ∀ p : { p : Fin 8 × Fin 8 // p.1 < p.2 },
        (∑ sb : Bool × Bool, (ip4 rC (d8Vec2 (p, sb)) / 4) ^ 2) =
        (if p.1.1 = 3 ∧ p.1.2 = 6 then (8 : ℤ) else 0) +
        (if (p.1.1 = 3 || p.1.1 = 6) ≠ (p.1.2 = 3 || p.1.2 = 6) then 4 else 0) := by
      intro p
      simp only [rC_d8_ip4_div4, Fintype.sum_prod_type, Fintype.sum_bool]
      have hchk : ∀ (a b : Fin 8), a < b →
          let x0 := ((if a = 3 then (-1 : ℤ) else 0) + (if a = 6 then 1 else 0)) * (-1) +
                    ((if b = 3 then (-1 : ℤ) else 0) + (if b = 6 then 1 else 0)) * (-1)
          let x1 := ((if a = 3 then (-1 : ℤ) else 0) + (if a = 6 then 1 else 0)) * (-1) +
                    ((if b = 3 then (-1 : ℤ) else 0) + (if b = 6 then 1 else 0)) * 1
          let x2 := ((if a = 3 then (-1 : ℤ) else 0) + (if a = 6 then 1 else 0)) * 1 +
                    ((if b = 3 then (-1 : ℤ) else 0) + (if b = 6 then 1 else 0)) * (-1)
          let x3 := ((if a = 3 then (-1 : ℤ) else 0) + (if a = 6 then 1 else 0)) * 1 +
                    ((if b = 3 then (-1 : ℤ) else 0) + (if b = 6 then 1 else 0)) * 1
          x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 =
          (if a = 3 ∧ b = 6 then 8 else 0) +
          (if (a = 3 || a = 6) ≠ (b = 3 || b = 6) then 4 else 0) := by decide
      have h := hchk p.1.1 p.1.2 p.2
      dsimp only at h
      simp only [Bool.false_eq_true, ↓reduceIte]
      convert h using 1
      ring
    simp only [hinner]; decide
  have hhalf : (∑ s : HalfIdx, (ip4 rC (halfVec2 s) / 4) ^ 2) = 64 := by
    have hpt : ∀ s : HalfIdx,
        (ip4 rC (halfVec2 s) / 4) ^ 2 = if s.1 3 ≠ s.1 6 then (1 : ℤ) else 0 := by
      intro s
      have hsum : ip4 rC (halfVec2 s) =
          (-2 : ℤ) * (if s.1 3 then -1 else 1) + 2 * (if s.1 6 then -1 else 1) := by
        simp [ip4, halfVec2, Fin.sum_univ_eight, rC]
      rw [hsum]; cases s.1 3 <;> cases s.1 6 <;> decide
    simp only [hpt]
    calc (∑ s : HalfIdx, if s.1 3 ≠ s.1 6 then (1 : ℤ) else 0)
        = ∑ t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool,
            if t.2.2.1 ≠ t.2.2.2.2.2 then (1 : ℤ) else 0 := by
            symm; exact Fintype.sum_equiv halfParamEquiv.symm _ _ fun _ => rfl
      _ = 64 := by simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num
  change (∑ x : D8Idx, (ip4 rC (d8Vec2 x) / 4) ^ 2) +
    (∑ s : HalfIdx, (ip4 rC (halfVec2 s) / 4) ^ 2) = 120
  rw [hd8, hhalf]; norm_num

/--
**Proved:** The intrinsic root-trace adjoint sum `∑ ⟨e6Simple 0, β⟩²` equals `48` over `Φ(E₆)`
(`2 * h∨(E₆) = 24`) and `120` over `Φ(E₈)` (`2 * h∨(E₈) = 60`), giving exact Killing ratio
`48 / 120 = 2 / 5`.

**Intuition:** Derives `K_{E₆} / K_{E₈} = 2 / 5` directly from root pairings without forming
explicit `248 × 248` matrices.
-/
@[unconditional]
theorem e6_killing_ratio :
    (∑ α ∈ Finset.univ.filter isE6Idx, (ip4 (e6Simple 0) (rootVec2 α) / 4) ^ 2) = 48 ∧
    (∑ α : E8RootIdx, (ip4 (e6Simple 0) (rootVec2 α) / 4) ^ 2) = 120 ∧
    (48 : ℚ) / 120 = 2 / 5 := by
  have heq : e6Simple 0 = rC := by funext i; fin_cases i <;> decide
  rw [heq]
  exact ⟨e6_root_trace_rC, e8_root_trace_rC, by norm_num⟩

/-- The `6` nonzero `A₂` weights of the `27` and `27̄` representations in `E₈ → SU(3)_c × E₆`. -/
def a2MatterWeights : List (ℤ × ℤ) :=
  [(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0)]

private theorem a2Weight_d8 (x : D8Idx) :
    a2Weight (d8Vec2 x) =
      ((c1 x.1.1.1 * (if x.2.1 then -2 else 2) + c1 x.1.1.2 * (if x.2.2 then -2 else 2)) / 4,
       (c2 x.1.1.1 * (if x.2.1 then -2 else 2) + c2 x.1.1.2 * (if x.2.2 then -2 else 2)) / 4) := by
  simp only [a2Weight, ip4_d8Vec2]

private theorem a2_weight_count_eq (w : ℤ × ℤ) (hw : w ∈ a2MatterWeights) :
    (Finset.univ.filter fun α : E8RootIdx => a2Weight (rootVec2 α) = w).card = 27 := by
  have hsum : (Finset.univ.filter fun α : E8RootIdx => a2Weight (rootVec2 α) = w).card =
      (Finset.univ.filter fun x : D8Idx => a2Weight (d8Vec2 x) = w).card +
      (Finset.univ.filter fun s : HalfIdx => a2Weight (halfVec2 s) = w).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_sum_type _
  have hd8 : (Finset.univ.filter fun x : D8Idx => a2Weight (d8Vec2 x) = w).card = 11 := by
    rw [Finset.card_filter]
    change (∑ x : { p : Fin 8 × Fin 8 // p.1 < p.2 } × Bool × Bool, _) = 11
    rw [Fintype.sum_prod_type]
    simp only [a2Weight_d8, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [a2MatterWeights, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hhalf : (Finset.univ.filter fun s : HalfIdx => a2Weight (halfVec2 s) = w).card = 16 := by
    rw [Finset.card_filter]
    have htr : (∑ s : HalfIdx, if a2Weight (halfVec2 s) = w then (1 : ℕ) else 0) =
        ∑ t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool,
          if ((if t.2.2.2.2.1 then (1 : ℤ) else 0) +
              (if (halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).2 then 1 else 0) - 1,
              (if t.2.2.2.1 then (1 : ℤ) else 0) - (if t.2.2.2.2.1 then 1 else 0)) = w
          then (1 : ℕ) else 0 := by
      symm
      refine Fintype.sum_equiv halfParamEquiv.symm _ _ fun t => ?_
      have h := a2Weight_half (halfParamEquiv.symm t)
      rw [halfParamEquiv_b7] at h
      exact if_congr (by rw [h]; rfl) rfl rfl
    rw [htr, sum_halfParam fun m b1 b3 b4 b5 b6 =>
      if ((if b5 then (1 : ℤ) else 0) + (if (halfFromParam m b1 b3 b4 b5 b6).2 then 1 else 0) - 1,
          (if b4 then (1 : ℤ) else 0) - (if b5 then 1 else 0)) = w
      then (1 : ℕ) else 0]
    simp only [a2MatterWeights, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hsum, hd8, hhalf]

/--
**Proved:** Each of the `6` nonzero `A₂` weights in `a2MatterWeights` contains exactly `27` roots
of `E₈` (`3 × 27 + 3 × 27 = 162`), completing the adjoint count `(6 + 2) + (72 + 6) + 162 = 248`.

**Intuition:** Exhibits the exact `248 = (8, 1) ⊕ (1, 78) ⊕ (3, 27) ⊕ (3̄, 27̄)` weight census
under `SU(3)_c × E₆ ⊂ E₈`.
-/
@[unconditional]
theorem e8_su3_e6_branching_248 :
    a2MatterWeights.Nodup ∧
    a2MatterWeights.length = 6 ∧
    (∀ w ∈ a2MatterWeights,
      (Finset.univ.filter fun α : E8RootIdx => a2Weight (rootVec2 α) = w).card = 27) ∧
    (6 + 2) + (72 + 6) + 6 * 27 = 248 := by
  exact ⟨by decide, rfl, a2_weight_count_eq, by norm_num⟩

-- ## Section 2: `E₆` Klein-Four Square & Automatic `SO(10) × U(1)_ψ` `27 = 16 ⊕ 10 ⊕ 1`

/-- Unscaled hypercharge vector `6Y = ![0, 0, 0, 3, -2, -2, 3, 2]`. -/
def sixY : Fin 8 → ℚ := ![0, 0, 0, 3, -2, -2, 3, 2]

/-- The `3` colour-preserving orthogonal exchange root pairs. -/
def exPairs : Fin 3 → (Fin 8 → ℤ) × (Fin 8 → ℤ)
  | 0 => (![-2, 0, 0, 0, 0, 0, -2, 0], ![1, 1, -1, 1, -1, -1, -1, 1])
  | 1 => (![-1, -1, -1, 1, -1, -1, -1, 1], ![0, 2, 0, 0, 0, 0, -2, 0])
  | 2 => (![-1, 1, 1, 1, -1, -1, -1, 1], ![0, 0, -2, 0, 0, 0, -2, 0])

/--
**Proved:** The distributed pair `(rA, rC)` and all `6` roots in `exPairs` lie in `Φ(E₆)`
(`isE8Root2` and `isE6Orth`), each exchange pair is orthogonal (`ip4 x y = 0`), and `sixY` lies
in `Submodule.span ℚ (Set.range e6q)` via `(2 : ℚ) • sixY = 5·e₆₁ + 6·e₆₂ + 10·e₆₃ + 12·e₆₄ +
8·e₆₅ + 4·e₆₆`.

**Intuition:** Confirms the Klein-four real-form involutions, all three colour-preserving
exchanges, and the Standard Model hypercharge all live strictly inside `E₆ = Z_{E₈}(su(3)_c)`.
-/
@[unconditional]
theorem markers_exchanges_and_sixY_in_e6 :
    isE8Root2 rA ∧ isE6Orth rA ∧
    isE8Root2 rC ∧ isE6Orth rC ∧
    (∀ i : Fin 3,
      isE8Root2 (exPairs i).1 ∧ isE6Orth (exPairs i).1 ∧
      isE8Root2 (exPairs i).2 ∧ isE6Orth (exPairs i).2 ∧
      ip4 (exPairs i).1 (exPairs i).2 = 0) ∧
    (2 : ℚ) • sixY =
      (5 : ℚ) • e6q 0 + (6 : ℚ) • e6q 1 + (10 : ℚ) • e6q 2 +
      (12 : ℚ) • e6q 3 + (8 : ℚ) • e6q 4 + (4 : ℚ) • e6q 5 ∧
    sixY ∈ Submodule.span ℚ (Set.range e6q) := by
  have hcomb : (2 : ℚ) • sixY =
      (5 : ℚ) • e6q 0 + (6 : ℚ) • e6q 1 + (10 : ℚ) • e6q 2 +
      (12 : ℚ) • e6q 3 + (8 : ℚ) • e6q 4 + (4 : ℚ) • e6q 5 := by
    funext i; fin_cases i <;> simp [sixY, e6q, e6Simple] <;> norm_num
  have hmem : sixY ∈ Submodule.span ℚ (Set.range e6q) := by
    have heq : sixY =
        (5 / 2 : ℚ) • e6q 0 + (3 : ℚ) • e6q 1 + (5 : ℚ) • e6q 2 +
        (6 : ℚ) • e6q 3 + (4 : ℚ) • e6q 4 + (2 : ℚ) • e6q 5 := by
      funext i; fin_cases i <;> simp [sixY, e6q, e6Simple] <;> norm_num
    rw [heq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  exact ⟨by decide, by decide, by decide, by decide, by decide, hcomb, hmem⟩

private theorem e6_d8_kf_count (sa sc : ℤ) (hsa : sa = 1 ∨ sa = -1) (hsc : sc = 1 ∨ sc = -1) :
    (Finset.univ.filter fun x : D8Idx =>
      isE6Idx (Sum.inl x) ∧ signOf rA (d8Vec2 x) = sa ∧ signOf rC (d8Vec2 x) = sc).card =
    if sa = -1 ∧ sc = -1 then 12
    else if sa = 1 ∧ sc = -1 then 12 else 8 := by
  rw [Finset.card_filter]
  change (∑ x : { p : Fin 8 × Fin 8 // p.1 < p.2 } × Bool × Bool, _) = _
  rw [Fintype.sum_prod_type]
  simp only [isE6Idx_d8_iff, signOf_rA_d8, signOf_rC_d8, Fintype.sum_prod_type, Fintype.sum_bool]
  rcases hsa with rfl | rfl <;> rcases hsc with rfl | rfl <;> decide

private theorem e6_half_kf_count (sa sc : ℤ) (hsa : sa = 1 ∨ sa = -1) (hsc : sc = 1 ∨ sc = -1) :
    (Finset.univ.filter fun s : HalfIdx =>
      isE6Idx (Sum.inr s) ∧ signOf rA (halfVec2 s) = sa ∧ signOf rC (halfVec2 s) = sc).card =
    if sa = -1 ∧ sc = -1 then 12
    else if sa = 1 ∧ sc = -1 then 4 else 8 := by
  rw [Finset.card_filter]
  have htr :
      (∑ s : HalfIdx,
        if isE6Idx (Sum.inr s) ∧ signOf rA (halfVec2 s) = sa ∧ signOf rC (halfVec2 s) = sc
        then (1 : ℕ) else 0) =
      ∑ t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool,
        let hb := halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
        if (t.2.2.2.1 = t.2.2.2.2.1 ∧ t.2.2.2.2.1 = !hb.2) ∧
           (if (hb.1 / 2 + (if t.2.1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
            then (1 : ℤ) else -1) = sa ∧
           (if t.2.2.1 = t.2.2.2.2.2 then (1 : ℤ) else -1) = sc
        then (1 : ℕ) else 0 := by
    symm
    refine Fintype.sum_equiv halfParamEquiv.symm _ _ fun t => ?_
    have h1 := isE6Idx_half_iff (halfParamEquiv.symm t)
    have h2 := signOf_rA_half (halfParamEquiv.symm t)
    have h3 := signOf_rC_half (halfParamEquiv.symm t)
    rw [halfParamEquiv_b7] at h1 h2
    rw [halfParamEquiv_card] at h2
    exact if_congr (by rw [h1, h2, h3]; rfl) rfl rfl
  rw [htr, sum_halfParam fun m b1 b3 b4 b5 b6 =>
    let hb := halfFromParam m b1 b3 b4 b5 b6
    if (b4 = b5 ∧ b5 = !hb.2) ∧
       (if (hb.1 / 2 + (if b1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
        then (1 : ℤ) else -1) = sa ∧
       (if b3 = b6 then (1 : ℤ) else -1) = sc
    then (1 : ℕ) else 0]
  rcases hsa with rfl | rfl <;> rcases hsc with rfl | rfl <;> decide

/--
**Proved:** Under `(signOf rA, signOf rC)`, the `72` roots of `Φ(E₆)` split as
`16 (+,+) + 16 (+,-) + 16 (-,+) + 24 (-,-) = 72`. Adding the `6` Cartan directions in `(+,+)`
gives `78 = 22 + 16 + 16 + 24` with Killing signatures `(-78, +2, +2, -14)` (`E₆(-78)`,
`E₆(+2)_A`, `E₆(+2)_C`, `E₆(-14)`).

**Intuition:** The exact same distributed pair `(rA, rC)` that generates `E₈(+8)` restricts to
the full Klein-four real-form square of `E₆` inside `Z_{E₈}(su(3)_c)`.
-/
@[unconditional]
theorem e6_klein_four_real_form_square :
    let nPP := (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = 1).card
    let nPM := (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = -1).card
    let nMP := (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = 1).card
    let nMM := (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = -1).card
    nPP = 16 ∧ nPM = 16 ∧ nMP = 16 ∧ nMM = 24 ∧
    (nPP + 6) + nPM + nMP + nMM = 78 ∧
    (0 : ℤ) - ((nPP + 6) + nPM + nMP + nMM) = -78 ∧
    ((nMP + nMM : ℤ) - ((nPP + 6) + nPM)) = 2 ∧
    ((nPM + nMM : ℤ) - ((nPP + 6) + nMP)) = 2 ∧
    ((nPM + nMP : ℤ) - ((nPP + 6) + nMM)) = -14 ∧
    (Finset.univ.filter fun α : E8RootIdx =>
      isE6Idx α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1).card = 40 := by
  have hsum : ∀ sa sc : ℤ,
      (Finset.univ.filter fun α : E8RootIdx =>
        isE6Idx α ∧ signOf rA (rootVec2 α) = sa ∧ signOf rC (rootVec2 α) = sc).card =
      (Finset.univ.filter fun x : D8Idx =>
        isE6Idx (Sum.inl x) ∧ signOf rA (d8Vec2 x) = sa ∧ signOf rC (d8Vec2 x) = sc).card +
      (Finset.univ.filter fun s : HalfIdx =>
        isE6Idx (Sum.inr s) ∧ signOf rA (halfVec2 s) = sa ∧ signOf rC (halfVec2 s) = sc).card := by
    intro sa sc
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_sum_type _
  have hPP : (Finset.univ.filter fun α : E8RootIdx =>
      isE6Idx α ∧ signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = 1).card = 16 := by
    rw [hsum, e6_d8_kf_count 1 1 (Or.inl rfl) (Or.inl rfl),
        e6_half_kf_count 1 1 (Or.inl rfl) (Or.inl rfl)]; norm_num
  have hPM : (Finset.univ.filter fun α : E8RootIdx =>
      isE6Idx α ∧ signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = -1).card = 16 := by
    rw [hsum, e6_d8_kf_count 1 (-1) (Or.inl rfl) (Or.inr rfl),
        e6_half_kf_count 1 (-1) (Or.inl rfl) (Or.inr rfl)]; norm_num
  have hMP : (Finset.univ.filter fun α : E8RootIdx =>
      isE6Idx α ∧ signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = 1).card = 16 := by
    rw [hsum, e6_d8_kf_count (-1) 1 (Or.inr rfl) (Or.inl rfl),
        e6_half_kf_count (-1) 1 (Or.inr rfl) (Or.inl rfl)]; norm_num
  have hMM : (Finset.univ.filter fun α : E8RootIdx =>
      isE6Idx α ∧ signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = -1).card = 24 := by
    rw [hsum, e6_d8_kf_count (-1) (-1) (Or.inr rfl) (Or.inr rfl),
        e6_half_kf_count (-1) (-1) (Or.inr rfl) (Or.inr rfl)]; norm_num
  have hfix : (Finset.univ.filter fun α : E8RootIdx =>
      isE6Idx α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1).card =
      (Finset.univ.filter fun α : E8RootIdx =>
        isE6Idx α ∧ signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = 1).card +
      (Finset.univ.filter fun α : E8RootIdx =>
        isE6Idx α ∧ signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = -1).card := by
    have hdisj : Disjoint
        (Finset.univ.filter fun α : E8RootIdx =>
          isE6Idx α ∧ signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = 1)
        (Finset.univ.filter fun α : E8RootIdx =>
          isE6Idx α ∧ signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = -1) := by
      rw [Finset.disjoint_filter]; intro α _ h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext α
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, hm⟩
      have hA : signOf rA (rootVec2 α) = 1 ∨ signOf rA (rootVec2 α) = -1 := by
        simp only [signOf]; split_ifs <;> simp
      have hC : signOf rC (rootVec2 α) = 1 ∨ signOf rC (rootVec2 α) = -1 := by
        simp only [signOf]; split_ifs <;> simp
      rcases hA with hA | hA <;> rcases hC with hC | hC
      · exact Or.inl ⟨he, hA, hC⟩
      · rw [hA, hC] at hm; norm_num at hm
      · rw [hA, hC] at hm; norm_num at hm
      · exact Or.inr ⟨he, hA, hC⟩
    · rintro (⟨he, h1, h2⟩ | ⟨he, h1, h2⟩) <;> exact ⟨he, by rw [h1, h2]; norm_num⟩
  dsimp only
  rw [hfix, hPP, hPM, hMP, hMM]
  decide

/-- Exact Bourbaki `D₅` (`SO(10)`) simple roots inside the `40` `θ_A θ_C`-fixed roots of `E₆`. -/
def d5Simple : Fin 5 → (Fin 8 → ℤ)
  | 0 => ![-2, 0, 2, 0, 0, 0, 0, 0]
  | 1 => ![2, 2, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, -2, 0, 2, 0, 0, 0, 0]
  | 3 => ![-1, 1, -1, -1, -1, -1, -1, 1]
  | 4 => ![0, 0, 0, -2, 0, 0, 2, 0]

/-- Standard Bourbaki `D₅` Cartan matrix. -/
def D5Cartan : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 2, -1,  0,  0,  0;
     -1,  2, -1,  0,  0;
      0, -1,  2, -1, -1;
      0,  0, -1,  2,  0;
      0,  0, -1,  0,  2]

/-- The `U(1)_ψ` Cartan generator in `h(E₆)` orthogonal to all `5` simple roots of `D₅`. -/
def u1Psi : Fin 8 → ℤ := ![3, -3, 3, -3, -1, -1, -3, 1]

/--
**Proved:** All `5` roots `d5Simple i` lie in `Φ(E₆)` with `signOf rA * signOf rC = 1`, their
Cartan matrix equals `D5Cartan` (`det = 4`), and `u1Psi` is orthogonal to all `5` `d5Simple i`
and all `6` colour roots in `colourList`.

**Intuition:** Exhibits the exact `SO(10) × U(1)_ψ ⊂ E₆` maximal subgroup fixed by `θ_A θ_C`.
-/
@[unconditional]
theorem d5_so10_and_u1Psi :
    (∀ i : Fin 5,
      isE8Root2 (d5Simple i) ∧ isE6Orth (d5Simple i) ∧
      signOf rA (d5Simple i) * signOf rC (d5Simple i) = 1) ∧
    Matrix.of (fun i j : Fin 5 => ip4 (d5Simple i) (d5Simple j) / 4) = D5Cartan ∧
    D5Cartan.det = 4 ∧
    (∀ i : Fin 5, ip4 u1Psi (d5Simple i) = 0) ∧
    isE6Orth u1Psi := by
  refine ⟨by decide, ?_, ?_, by decide, by decide⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · simp [D5Cartan, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

private theorem ip4_u1Psi_half (s : HalfIdx) :
    ip4 u1Psi (halfVec2 s) =
      20 - 2 * (3 * (if s.1 0 then (1 : ℤ) else 0) + 3 * (if s.1 2 then 1 else 0) +
                (-3) * (if s.1 1 then 1 else 0) + (-3) * (if s.1 3 then 1 else 0) +
                (-1) * (if s.1 4 then 1 else 0) + (-1) * (if s.1 5 then 1 else 0) +
                (-3) * (if s.1 6 then 1 else 0) + 1 * (if s.1 7 then 1 else 0)) - 24 := by
  have hpt : ∀ (k : Fin 8),
      u1Psi k * (if s.1 k then (-1 : ℤ) else 1) =
      u1Psi k * (1 - 2 * (if s.1 k then (1 : ℤ) else 0)) := by
    intro k; cases s.1 k <;> norm_num
  simp only [ip4, halfVec2, hpt, Fin.sum_univ_eight]
  simp only [u1Psi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Predicate selecting the `27` roots in the `A₂` weight fibre `w = (1, 0)`. -/
def in27 (α : E8RootIdx) : Prop := a2Weight (rootVec2 α) = (1, 0)

instance : DecidablePred in27 := fun α => inferInstanceAs (Decidable (a2Weight (rootVec2 α) = (1, 0)))

private theorem in27_d8_kf (sa sc : ℤ) (hsa : sa = 1 ∨ sa = -1) (hsc : sc = 1 ∨ sc = -1) :
    (Finset.univ.filter fun x : D8Idx =>
      in27 (Sum.inl x) ∧ signOf rA (d8Vec2 x) = sa ∧ signOf rC (d8Vec2 x) = sc).card =
    if sa = 1 ∧ sc = 1 then 3
    else if sa = 1 ∧ sc = -1 then 2
    else if sa = -1 ∧ sc = 1 then 4 else 2 := by
  rw [Finset.card_filter]
  change (∑ x : { p : Fin 8 × Fin 8 // p.1 < p.2 } × Bool × Bool, _) = _
  rw [Fintype.sum_prod_type]
  simp only [in27, rootVec2, Sum.elim_inl, a2Weight_d8, signOf_rA_d8, signOf_rC_d8, Fintype.sum_prod_type, Fintype.sum_bool]
  rcases hsa with rfl | rfl <;> rcases hsc with rfl | rfl <;> decide

private theorem in27_half_kf (sa sc : ℤ) (hsa : sa = 1 ∨ sa = -1) (hsc : sc = 1 ∨ sc = -1) :
    (Finset.univ.filter fun s : HalfIdx =>
      in27 (Sum.inr s) ∧ signOf rA (halfVec2 s) = sa ∧ signOf rC (halfVec2 s) = sc).card =
    if sa = 1 ∧ sc = 1 then 4
    else if sa = 1 ∧ sc = -1 then 6
    else if sa = -1 ∧ sc = 1 then 4 else 2 := by
  rw [Finset.card_filter]
  have htr :
      (∑ s : HalfIdx,
        if in27 (Sum.inr s) ∧ signOf rA (halfVec2 s) = sa ∧ signOf rC (halfVec2 s) = sc
        then (1 : ℕ) else 0) =
      ∑ t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool,
        let hb := halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
        if (((if t.2.2.2.2.1 then (1 : ℤ) else 0) + (if hb.2 then 1 else 0) - 1,
             (if t.2.2.2.1 then (1 : ℤ) else 0) - (if t.2.2.2.2.1 then 1 else 0)) = (1, 0)) ∧
           (if (hb.1 / 2 + (if t.2.1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
            then (1 : ℤ) else -1) = sa ∧
           (if t.2.2.1 = t.2.2.2.2.2 then (1 : ℤ) else -1) = sc
        then (1 : ℕ) else 0 := by
    symm
    refine Fintype.sum_equiv halfParamEquiv.symm _ _ fun t => ?_
    have h1 := a2Weight_half (halfParamEquiv.symm t)
    have h2 := signOf_rA_half (halfParamEquiv.symm t)
    have h3 := signOf_rC_half (halfParamEquiv.symm t)
    rw [halfParamEquiv_b7] at h1 h2
    rw [halfParamEquiv_card] at h2
    refine if_congr ?_ rfl rfl
    change _ ↔ a2Weight (halfVec2 (halfParamEquiv.symm t)) = (1, 0) ∧
      signOf rA (halfVec2 (halfParamEquiv.symm t)) = sa ∧
      signOf rC (halfVec2 (halfParamEquiv.symm t)) = sc
    rw [h1, h2, h3]; rfl
  rw [htr, sum_halfParam fun m b1 b3 b4 b5 b6 =>
    let hb := halfFromParam m b1 b3 b4 b5 b6
    if (((if b5 then (1 : ℤ) else 0) + (if hb.2 then 1 else 0) - 1,
         (if b4 then (1 : ℤ) else 0) - (if b5 then 1 else 0)) = (1, 0)) ∧
       (if (hb.1 / 2 + (if b1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
        then (1 : ℤ) else -1) = sa ∧
       (if b3 = b6 then (1 : ℤ) else -1) = sc
    then (1 : ℕ) else 0]
  rcases hsa with rfl | rfl <;> rcases hsc with rfl | rfl <;> decide

private theorem in27_d8_psi_count (sgn q : ℤ) (hs : sgn = 1 ∨ sgn = -1) :
    (Finset.univ.filter fun x : D8Idx =>
      in27 (Sum.inl x) ∧ signOf rA (d8Vec2 x) * signOf rC (d8Vec2 x) = sgn ∧
      ip4 u1Psi (d8Vec2 x) / 4 = q).card =
    if sgn = -1 ∧ q = 1 then 6
    else if sgn = 1 ∧ q = -2 then 5 else 0 := by
  have hall : ∀ (a b : Fin 8), a < b → ∀ (sa sb : Bool),
      let w : ℤ × ℤ :=
        ((c1 a * (if sa then -2 else 2) + c1 b * (if sb then -2 else 2)) / 4,
         (c2 a * (if sa then -2 else 2) + c2 b * (if sb then -2 else 2)) / 4)
      let sg : ℤ :=
        (if (((a = 1 || a = 7) = (b = 1 || b = 7)) ≠ (sa = sb)) then 1 else -1) *
        (if ((a = 3 || a = 6) = (b = 3 || b = 6)) then 1 else -1)
      let pq : ℤ := (u1Psi a * (if sa then -2 else 2) + u1Psi b * (if sb then -2 else 2)) / 4
      w = (1, 0) → (sg = 1 → pq = -2) ∧ (sg = -1 → pq = 1) := by decide
  rw [Finset.card_filter]
  have htr_d8 :
      (∑ x : D8Idx,
        if in27 (Sum.inl x) ∧ signOf rA (d8Vec2 x) * signOf rC (d8Vec2 x) = sgn ∧
           ip4 u1Psi (d8Vec2 x) / 4 = q
        then (1 : ℕ) else 0) =
      ∑ p : { p : Fin 8 × Fin 8 // p.1 < p.2 }, ∑ sb : Bool × Bool,
        let w : ℤ × ℤ :=
          ((c1 p.1.1 * (if sb.1 then -2 else 2) + c1 p.1.2 * (if sb.2 then -2 else 2)) / 4,
           (c2 p.1.1 * (if sb.1 then -2 else 2) + c2 p.1.2 * (if sb.2 then -2 else 2)) / 4)
        let sg : ℤ :=
          (if (((p.1.1 = 1 || p.1.1 = 7) = (p.1.2 = 1 || p.1.2 = 7)) ≠ (sb.1 = sb.2)) then 1 else -1) *
          (if ((p.1.1 = 3 || p.1.1 = 6) = (p.1.2 = 3 || p.1.2 = 6)) then 1 else -1)
        let pq : ℤ := (u1Psi p.1.1 * (if sb.1 then -2 else 2) + u1Psi p.1.2 * (if sb.2 then -2 else 2)) / 4
        if w = (1, 0) ∧ sg = sgn ∧ pq = q then (1 : ℕ) else 0 := by
    calc (∑ x : D8Idx,
            if in27 (Sum.inl x) ∧ signOf rA (d8Vec2 x) * signOf rC (d8Vec2 x) = sgn ∧
               ip4 u1Psi (d8Vec2 x) / 4 = q
            then (1 : ℕ) else 0)
        = ∑ p : { p : Fin 8 × Fin 8 // p.1 < p.2 }, ∑ sb : Bool × Bool,
            if in27 (Sum.inl (p, sb)) ∧ signOf rA (d8Vec2 (p, sb)) * signOf rC (d8Vec2 (p, sb)) = sgn ∧
               ip4 u1Psi (d8Vec2 (p, sb)) / 4 = q
            then (1 : ℕ) else 0 := Fintype.sum_prod_type _
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun sb _ => ?_
          simp only [in27, rootVec2, Sum.elim_inl, a2Weight_d8, signOf_rA_d8, signOf_rC_d8, ip4_d8Vec2]
  rw [htr_d8]
  rcases hs with rfl | rfl
  · by_cases hq : q = -2
    · subst hq; simp only [Fintype.sum_prod_type, Fintype.sum_bool]; decide
    · have hz : ∀ p : { p : Fin 8 × Fin 8 // p.1 < p.2 }, ∀ sb : Bool × Bool,
          (if (((c1 p.1.1 * (if sb.1 then -2 else 2) + c1 p.1.2 * (if sb.2 then -2 else 2)) / 4,
                (c2 p.1.1 * (if sb.1 then -2 else 2) + c2 p.1.2 * (if sb.2 then -2 else 2)) / 4) = (1, 0) ∧
               ((if (((p.1.1 = 1 || p.1.1 = 7) = (p.1.2 = 1 || p.1.2 = 7)) ≠ (sb.1 = sb.2)) then (1 : ℤ) else -1) *
                (if ((p.1.1 = 3 || p.1.1 = 6) = (p.1.2 = 3 || p.1.2 = 6)) then (1 : ℤ) else -1)) = 1 ∧
               (u1Psi p.1.1 * (if sb.1 then -2 else 2) + u1Psi p.1.2 * (if sb.2 then -2 else 2)) / 4 = q)
           then (1 : ℕ) else 0) = 0 := by
        intro p sb
        refine ite_eq_right fun ⟨h1, h2, h3⟩ => ?_
        exact hq (h3.symm.trans ((hall p.1.1 p.1.2 p.2 sb.1 sb.2 h1).1 h2))
      have htot : (∑ p : { p : Fin 8 × Fin 8 // p.1 < p.2 }, ∑ sb : Bool × Bool,
          let w : ℤ × ℤ :=
            ((c1 p.1.1 * (if sb.1 then -2 else 2) + c1 p.1.2 * (if sb.2 then -2 else 2)) / 4,
             (c2 p.1.1 * (if sb.1 then -2 else 2) + c2 p.1.2 * (if sb.2 then -2 else 2)) / 4)
          let sg : ℤ :=
            (if (((p.1.1 = 1 || p.1.1 = 7) = (p.1.2 = 1 || p.1.2 = 7)) ≠ (sb.1 = sb.2)) then 1 else -1) *
            (if ((p.1.1 = 3 || p.1.1 = 6) = (p.1.2 = 3 || p.1.2 = 6)) then 1 else -1)
          let pq : ℤ := (u1Psi p.1.1 * (if sb.1 then -2 else 2) + u1Psi p.1.2 * (if sb.2 then -2 else 2)) / 4
          if w = (1, 0) ∧ sg = 1 ∧ pq = q then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun sb _ => hz p sb
      rw [htot]; simp [hq]
  · by_cases hq : q = 1
    · subst hq; simp only [Fintype.sum_prod_type, Fintype.sum_bool]; decide
    · have hz : ∀ p : { p : Fin 8 × Fin 8 // p.1 < p.2 }, ∀ sb : Bool × Bool,
          (if (((c1 p.1.1 * (if sb.1 then -2 else 2) + c1 p.1.2 * (if sb.2 then -2 else 2)) / 4,
                (c2 p.1.1 * (if sb.1 then -2 else 2) + c2 p.1.2 * (if sb.2 then -2 else 2)) / 4) = (1, 0) ∧
               ((if (((p.1.1 = 1 || p.1.1 = 7) = (p.1.2 = 1 || p.1.2 = 7)) ≠ (sb.1 = sb.2)) then (1 : ℤ) else -1) *
                (if ((p.1.1 = 3 || p.1.1 = 6) = (p.1.2 = 3 || p.1.2 = 6)) then (1 : ℤ) else -1)) = -1 ∧
               (u1Psi p.1.1 * (if sb.1 then -2 else 2) + u1Psi p.1.2 * (if sb.2 then -2 else 2)) / 4 = q)
           then (1 : ℕ) else 0) = 0 := by
        intro p sb
        refine ite_eq_right fun ⟨h1, h2, h3⟩ => ?_
        exact hq (h3.symm.trans ((hall p.1.1 p.1.2 p.2 sb.1 sb.2 h1).2 h2))
      have htot : (∑ p : { p : Fin 8 × Fin 8 // p.1 < p.2 }, ∑ sb : Bool × Bool,
          let w : ℤ × ℤ :=
            ((c1 p.1.1 * (if sb.1 then -2 else 2) + c1 p.1.2 * (if sb.2 then -2 else 2)) / 4,
             (c2 p.1.1 * (if sb.1 then -2 else 2) + c2 p.1.2 * (if sb.2 then -2 else 2)) / 4)
          let sg : ℤ :=
            (if (((p.1.1 = 1 || p.1.1 = 7) = (p.1.2 = 1 || p.1.2 = 7)) ≠ (sb.1 = sb.2)) then 1 else -1) *
            (if ((p.1.1 = 3 || p.1.1 = 6) = (p.1.2 = 3 || p.1.2 = 6)) then 1 else -1)
          let pq : ℤ := (u1Psi p.1.1 * (if sb.1 then -2 else 2) + u1Psi p.1.2 * (if sb.2 then -2 else 2)) / 4
          if w = (1, 0) ∧ sg = -1 ∧ pq = q then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun sb _ => hz p sb
      rw [htot]; simp [hq]

private theorem in27_half_psi_count (sgn q : ℤ) (hs : sgn = 1 ∨ sgn = -1) :
    (Finset.univ.filter fun s : HalfIdx =>
      in27 (Sum.inr s) ∧ signOf rA (halfVec2 s) * signOf rC (halfVec2 s) = sgn ∧
      ip4 u1Psi (halfVec2 s) / 4 = q).card =
    if sgn = -1 ∧ q = 1 then 10
    else if sgn = 1 ∧ q = -2 then 5
    else if sgn = 1 ∧ q = 4 then 1 else 0 := by
  rw [Finset.card_filter]
  have htr :
      (∑ s : HalfIdx,
        if in27 (Sum.inr s) ∧ signOf rA (halfVec2 s) * signOf rC (halfVec2 s) = sgn ∧
           ip4 u1Psi (halfVec2 s) / 4 = q
        then (1 : ℕ) else 0) =
      ∑ t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool,
        let hb := halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
        let psiQ :=
          (20 - 2 * (3 * (rest2 t.1 : ℤ) + (-3) * (if t.2.1 then 1 else 0) +
                     (-3) * (if t.2.2.1 then 1 else 0) + (-1) * (if t.2.2.2.1 then 1 else 0) +
                     (-1) * (if t.2.2.2.2.1 then 1 else 0) + (-3) * (if t.2.2.2.2.2 then 1 else 0) +
                     (if hb.2 then 1 else 0)) - 24) / 4
        if (((if t.2.2.2.2.1 then (1 : ℤ) else 0) + (if hb.2 then 1 else 0) - 1,
             (if t.2.2.2.1 then (1 : ℤ) else 0) - (if t.2.2.2.2.1 then 1 else 0)) = (1, 0)) ∧
           ((if (hb.1 / 2 + (if t.2.1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
             then (1 : ℤ) else -1) *
            (if t.2.2.1 = t.2.2.2.2.2 then (1 : ℤ) else -1)) = sgn ∧
           psiQ = q
        then (1 : ℕ) else 0 := by
    symm
    refine Fintype.sum_equiv halfParamEquiv.symm _ _ fun t => ?_
    have h1 := a2Weight_half (halfParamEquiv.symm t)
    have h2 := signOf_rA_half (halfParamEquiv.symm t)
    have h3 := signOf_rC_half (halfParamEquiv.symm t)
    have h4 := ip4_u1Psi_half (halfParamEquiv.symm t)
    rw [halfParamEquiv_b7] at h1 h2 h4
    rw [halfParamEquiv_card] at h2
    have hrest :
        3 * (if t.1.1 then (1 : ℤ) else 0) + 3 * (if t.1.2 then 1 else 0) =
        3 * (rest2 t.1 : ℤ) := by
      rcases t.1 with ⟨b0, b2⟩; cases b0 <;> cases b2 <;> norm_num [rest2]
    have hpsi :
        (20 - 2 * (3 * (if t.1.1 then (1 : ℤ) else 0) + 3 * (if t.1.2 then 1 else 0) +
                   (-3) * (if t.2.1 then 1 else 0) + (-3) * (if t.2.2.1 then 1 else 0) +
                   (-1) * (if t.2.2.2.1 then 1 else 0) + (-1) * (if t.2.2.2.2.1 then 1 else 0) +
                   (-3) * (if t.2.2.2.2.2 then 1 else 0) +
                   (if (halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).2 then 1 else 0)) - 24) / 4 =
        (20 - 2 * (3 * (rest2 t.1 : ℤ) + (-3) * (if t.2.1 then 1 else 0) +
                   (-3) * (if t.2.2.1 then 1 else 0) + (-1) * (if t.2.2.2.1 then 1 else 0) +
                   (-1) * (if t.2.2.2.2.1 then 1 else 0) + (-3) * (if t.2.2.2.2.2 then 1 else 0) +
                   (if (halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).2 then 1 else 0)) - 24) / 4 := by
      congr 1; linarith
    have h4' :
        (20 - 2 * (3 * (if (halfParamEquiv.symm t).1 0 then (1 : ℤ) else 0) +
                   3 * (if (halfParamEquiv.symm t).1 2 then 1 else 0) +
                   (-3) * (if (halfParamEquiv.symm t).1 1 then 1 else 0) +
                   (-3) * (if (halfParamEquiv.symm t).1 3 then 1 else 0) +
                   (-1) * (if (halfParamEquiv.symm t).1 4 then 1 else 0) +
                   (-1) * (if (halfParamEquiv.symm t).1 5 then 1 else 0) +
                   (-3) * (if (halfParamEquiv.symm t).1 6 then 1 else 0) +
                   1 * (if (halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).2 then 1 else 0)) - 24) / 4 =
        (20 - 2 * (3 * (rest2 t.1 : ℤ) + (-3) * (if t.2.1 then 1 else 0) +
                   (-3) * (if t.2.2.1 then 1 else 0) + (-1) * (if t.2.2.2.1 then 1 else 0) +
                   (-1) * (if t.2.2.2.2.1 then 1 else 0) + (-3) * (if t.2.2.2.2.2 then 1 else 0) +
                   (if (halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).2 then 1 else 0)) - 24) / 4 := by
      have h0 : (halfParamEquiv.symm t).1 0 = t.1.1 := rfl
      have h2' : (halfParamEquiv.symm t).1 2 = t.1.2 := rfl
      have h1' : (halfParamEquiv.symm t).1 1 = t.2.1 := rfl
      have h3' : (halfParamEquiv.symm t).1 3 = t.2.2.1 := rfl
      have h4'' : (halfParamEquiv.symm t).1 4 = t.2.2.2.1 := rfl
      have h5' : (halfParamEquiv.symm t).1 5 = t.2.2.2.2.1 := rfl
      have h6' : (halfParamEquiv.symm t).1 6 = t.2.2.2.2.2 := rfl
      rw [h0, h2', h1', h3', h4'', h5', h6']
      simpa [one_mul] using hpsi
    have hcond :
        (in27 (Sum.inr (halfParamEquiv.symm t)) ∧
         signOf rA (halfVec2 (halfParamEquiv.symm t)) * signOf rC (halfVec2 (halfParamEquiv.symm t)) = sgn ∧
         ip4 u1Psi (halfVec2 (halfParamEquiv.symm t)) / 4 = q) ↔
        let hb := halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
        let psiQ :=
          (20 - 2 * (3 * (rest2 t.1 : ℤ) + (-3) * (if t.2.1 then 1 else 0) +
                     (-3) * (if t.2.2.1 then 1 else 0) + (-1) * (if t.2.2.2.1 then 1 else 0) +
                     (-1) * (if t.2.2.2.2.1 then 1 else 0) + (-3) * (if t.2.2.2.2.2 then 1 else 0) +
                     (if hb.2 then 1 else 0)) - 24) / 4
        (((if t.2.2.2.2.1 then (1 : ℤ) else 0) + (if hb.2 then 1 else 0) - 1,
          (if t.2.2.2.1 then (1 : ℤ) else 0) - (if t.2.2.2.2.1 then 1 else 0)) = (1, 0)) ∧
        ((if (hb.1 / 2 + (if t.2.1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
          then (1 : ℤ) else -1) *
         (if t.2.2.1 = t.2.2.2.2.2 then (1 : ℤ) else -1)) = sgn ∧
        psiQ = q := by
      change (a2Weight (halfVec2 (halfParamEquiv.symm t)) = (1, 0) ∧
              signOf rA (halfVec2 (halfParamEquiv.symm t)) * signOf rC (halfVec2 (halfParamEquiv.symm t)) = sgn ∧
              ip4 u1Psi (halfVec2 (halfParamEquiv.symm t)) / 4 = q) ↔ _
      rw [h1, h2, h3, h4, h4']
      rfl
    exact if_congr hcond.symm rfl rfl
  rw [htr, sum_halfParam fun m b1 b3 b4 b5 b6 =>
    let hb := halfFromParam m b1 b3 b4 b5 b6
    let psiQ :=
      (20 - 2 * (3 * (m : ℤ) + (-3) * (if b1 then 1 else 0) +
                 (-3) * (if b3 then 1 else 0) + (-1) * (if b4 then 1 else 0) +
                 (-1) * (if b5 then 1 else 0) + (-3) * (if b6 then 1 else 0) +
                 (if hb.2 then 1 else 0)) - 24) / 4
    if (((if b5 then (1 : ℤ) else 0) + (if hb.2 then 1 else 0) - 1,
         (if b4 then (1 : ℤ) else 0) - (if b5 then 1 else 0)) = (1, 0)) ∧
       ((if (hb.1 / 2 + (if b1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
         then (1 : ℤ) else -1) *
        (if b3 = b6 then (1 : ℤ) else -1)) = sgn ∧
       psiQ = q
    then (1 : ℕ) else 0]
  rcases hs with rfl | rfl
  · by_cases hq2 : q = -2
    · subst hq2; decide
    · by_cases hq4 : q = 4
      · subst hq4; decide
      · have hall : ∀ (m : ℕ), m = 0 ∨ m = 1 ∨ m = 2 →
            ∀ (b1 b3 b4 b5 b6 : Bool),
            let hb := halfFromParam m b1 b3 b4 b5 b6
            let psiQ :=
              (20 - 2 * (3 * (m : ℤ) + (-3) * (if b1 then 1 else 0) +
                         (-3) * (if b3 then 1 else 0) + (-1) * (if b4 then 1 else 0) +
                         (-1) * (if b5 then 1 else 0) + (-3) * (if b6 then 1 else 0) +
                         (if hb.2 then 1 else 0)) - 24) / 4
            (((if b5 then (1 : ℤ) else 0) + (if hb.2 then 1 else 0) - 1,
              (if b4 then (1 : ℤ) else 0) - (if b5 then 1 else 0)) = (1, 0)) →
            ((if (hb.1 / 2 + (if b1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
              then (1 : ℤ) else -1) *
             (if b3 = b6 then (1 : ℤ) else -1)) = 1 →
            psiQ = -2 ∨ psiQ = 4 := by
          intro m hm b1 b3 b4 b5 b6
          rcases hm with rfl | rfl | rfl <;> revert b1 b3 b4 b5 b6 <;> decide
        have hz : ∀ (m : ℕ), m = 0 ∨ m = 1 ∨ m = 2 →
            (∑ x : Bool × Bool × Bool × Bool × Bool,
              let hb := halfFromParam m x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
              let psiQ :=
                (20 - 2 * (3 * (m : ℤ) + (-3) * (if x.1 then 1 else 0) +
                           (-3) * (if x.2.1 then 1 else 0) + (-1) * (if x.2.2.1 then 1 else 0) +
                           (-1) * (if x.2.2.2.1 then 1 else 0) + (-3) * (if x.2.2.2.2 then 1 else 0) +
                           (if hb.2 then 1 else 0)) - 24) / 4
              if (((if x.2.2.2.1 then (1 : ℤ) else 0) + (if hb.2 then 1 else 0) - 1,
                   (if x.2.2.1 then (1 : ℤ) else 0) - (if x.2.2.2.1 then 1 else 0)) = (1, 0)) ∧
                 ((if (hb.1 / 2 + (if x.1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
                   then (1 : ℤ) else -1) *
                  (if x.2.1 = x.2.2.2.2 then (1 : ℤ) else -1)) = 1 ∧
                 psiQ = q
              then (1 : ℕ) else 0) = 0 := by
          intro m hm; refine Finset.sum_eq_zero fun x _ => ?_
          dsimp only
          exact ite_eq_right fun ⟨h1', h2', h3'⟩ => by
            rcases hall m hm x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 h1' h2' with hp | hp
            · exact hq2 (h3'.symm.trans hp)
            · exact hq4 (h3'.symm.trans hp)
        rw [hz 0 (Or.inl rfl), hz 1 (Or.inr (Or.inl rfl)), hz 2 (Or.inr (Or.inr rfl))]
        simp [hq2, hq4]
  · by_cases hq1 : q = 1
    · subst hq1; decide
    · have hall : ∀ (m : ℕ), m = 0 ∨ m = 1 ∨ m = 2 →
          ∀ (b1 b3 b4 b5 b6 : Bool),
          let hb := halfFromParam m b1 b3 b4 b5 b6
          let psiQ :=
            (20 - 2 * (3 * (m : ℤ) + (-3) * (if b1 then 1 else 0) +
                       (-3) * (if b3 then 1 else 0) + (-1) * (if b4 then 1 else 0) +
                       (-1) * (if b5 then 1 else 0) + (-3) * (if b6 then 1 else 0) +
                       (if hb.2 then 1 else 0)) - 24) / 4
          (((if b5 then (1 : ℤ) else 0) + (if hb.2 then 1 else 0) - 1,
            (if b4 then (1 : ℤ) else 0) - (if b5 then 1 else 0)) = (1, 0)) →
          ((if (hb.1 / 2 + (if b1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
            then (1 : ℤ) else -1) *
           (if b3 = b6 then (1 : ℤ) else -1)) = -1 →
          psiQ = 1 := by
        intro m hm b1 b3 b4 b5 b6
        rcases hm with rfl | rfl | rfl <;> revert b1 b3 b4 b5 b6 <;> decide
      have hz : ∀ (m : ℕ), m = 0 ∨ m = 1 ∨ m = 2 →
          (∑ x : Bool × Bool × Bool × Bool × Bool,
            let hb := halfFromParam m x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
            let psiQ :=
              (20 - 2 * (3 * (m : ℤ) + (-3) * (if x.1 then 1 else 0) +
                         (-3) * (if x.2.1 then 1 else 0) + (-1) * (if x.2.2.1 then 1 else 0) +
                         (-1) * (if x.2.2.2.1 then 1 else 0) + (-3) * (if x.2.2.2.2 then 1 else 0) +
                         (if hb.2 then 1 else 0)) - 24) / 4
            if (((if x.2.2.2.1 then (1 : ℤ) else 0) + (if hb.2 then 1 else 0) - 1,
                 (if x.2.2.1 then (1 : ℤ) else 0) - (if x.2.2.2.1 then 1 else 0)) = (1, 0)) ∧
               ((if (hb.1 / 2 + (if x.1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
                 then (1 : ℤ) else -1) *
                (if x.2.1 = x.2.2.2.2 then (1 : ℤ) else -1)) = -1 ∧
               psiQ = q
            then (1 : ℕ) else 0) = 0 := by
        intro m hm; refine Finset.sum_eq_zero fun x _ => ?_
        dsimp only
        exact ite_eq_right fun ⟨h1', h2', h3'⟩ =>
          hq1 (h3'.symm.trans (hall m hm x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 h1' h2'))
      rw [hz 0 (Or.inl rfl), hz 1 (Or.inr (Or.inl rfl)), hz 2 (Or.inr (Or.inr rfl))]
      simp [hq1]

/--
**Proved:** On the `27`-root `A₂` weight fibre `w = (1, 0)`, the Klein-four census under
`(signOf rA, signOf rC)` is `7 (+,+) + 8 (+,-) + 8 (-,+) + 4 (-,-) = 27`. Under `θ_A θ_C = -1`,
there are `16` roots, all with constant `ip4 u1Psi v / 4 = 1`. Under `θ_A θ_C = +1`, there are
`11` roots: `10` with `ip4 u1Psi v / 4 = -2` and `1` singlet with `ip4 u1Psi v / 4 = 4` (exact
`2 : -4 : 8` ratio for `ip4 u1Psi v / 2`).

**Intuition:** Shows that the `Ŵ² = θ_A θ_C` involution automatically splits the `E₆` fundamental
`27` into the exact `SO(10) × U(1)_ψ` branching `16_{+1} ⊕ 10_{-2} ⊕ 1_{+4}`.
-/
@[unconditional]
theorem e6_27_so10_u1psi_splitting :
    (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = 1).card = 7 ∧
    (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = -1).card = 8 ∧
    (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = 1).card = 8 ∧
    (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = -1).card = 4 ∧
    (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = -1 ∧ ip4 u1Psi (rootVec2 α) / 4 = 1).card = 16 ∧
    (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1 ∧ ip4 u1Psi (rootVec2 α) / 4 = -2).card = 10 ∧
    (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1 ∧ ip4 u1Psi (rootVec2 α) / 4 = 4).card = 1 ∧
    (∀ α : E8RootIdx, in27 α → signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = -1 → ip4 u1Psi (rootVec2 α) / 4 = 1) ∧
    (∀ α : E8RootIdx, in27 α → signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1 →
      ip4 u1Psi (rootVec2 α) / 4 = -2 ∨ ip4 u1Psi (rootVec2 α) / 4 = 4) := by
  have hkf : ∀ sa sc : ℤ,
      (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) = sa ∧ signOf rC (rootVec2 α) = sc).card =
      (Finset.univ.filter fun x : D8Idx => in27 (Sum.inl x) ∧ signOf rA (d8Vec2 x) = sa ∧ signOf rC (d8Vec2 x) = sc).card +
      (Finset.univ.filter fun s : HalfIdx => in27 (Sum.inr s) ∧ signOf rA (halfVec2 s) = sa ∧ signOf rC (halfVec2 s) = sc).card := by
    intro sa sc; rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]; exact Fintype.sum_sum_type _
  have hpsi : ∀ sgn q : ℤ,
      (Finset.univ.filter fun α : E8RootIdx =>
        in27 α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = sgn ∧ ip4 u1Psi (rootVec2 α) / 4 = q).card =
      (Finset.univ.filter fun x : D8Idx =>
        in27 (Sum.inl x) ∧ signOf rA (d8Vec2 x) * signOf rC (d8Vec2 x) = sgn ∧ ip4 u1Psi (d8Vec2 x) / 4 = q).card +
      (Finset.univ.filter fun s : HalfIdx =>
        in27 (Sum.inr s) ∧ signOf rA (halfVec2 s) * signOf rC (halfVec2 s) = sgn ∧ ip4 u1Psi (halfVec2 s) / 4 = q).card := by
    intro sgn q; rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]; exact Fintype.sum_sum_type _
  have h16 : (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = -1 ∧ ip4 u1Psi (rootVec2 α) / 4 = 1).card = 16 := by
    rw [hpsi, in27_d8_psi_count (-1) 1 (Or.inr rfl), in27_half_psi_count (-1) 1 (Or.inr rfl)]; norm_num
  have h10 : (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1 ∧ ip4 u1Psi (rootVec2 α) / 4 = -2).card = 10 := by
    rw [hpsi, in27_d8_psi_count 1 (-2) (Or.inl rfl), in27_half_psi_count 1 (-2) (Or.inl rfl)]; norm_num
  have h1 : (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1 ∧ ip4 u1Psi (rootVec2 α) / 4 = 4).card = 1 := by
    rw [hpsi, in27_d8_psi_count 1 4 (Or.inl rfl), in27_half_psi_count 1 4 (Or.inl rfl)]; norm_num
  have hall_neg : ∀ α : E8RootIdx, in27 α → signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = -1 → ip4 u1Psi (rootVec2 α) / 4 = 1 := by
    intro α hi hs
    by_contra hne
    have hpos : 0 < (Finset.univ.filter fun β : E8RootIdx =>
        in27 β ∧ signOf rA (rootVec2 β) * signOf rC (rootVec2 β) = -1 ∧
        ip4 u1Psi (rootVec2 β) / 4 = ip4 u1Psi (rootVec2 α) / 4).card :=
      Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hs, rfl⟩⟩
    rw [hpsi, in27_d8_psi_count (-1) _ (Or.inr rfl), in27_half_psi_count (-1) _ (Or.inr rfl)] at hpos
    simp [hne] at hpos
  have hall_pos : ∀ α : E8RootIdx, in27 α → signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1 →
      ip4 u1Psi (rootVec2 α) / 4 = -2 ∨ ip4 u1Psi (rootVec2 α) / 4 = 4 := by
    intro α hi hs
    by_contra hne
    push Not at hne
    have hpos : 0 < (Finset.univ.filter fun β : E8RootIdx =>
        in27 β ∧ signOf rA (rootVec2 β) * signOf rC (rootVec2 β) = 1 ∧
        ip4 u1Psi (rootVec2 β) / 4 = ip4 u1Psi (rootVec2 α) / 4).card :=
      Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hs, rfl⟩⟩
    rw [hpsi, in27_d8_psi_count 1 _ (Or.inl rfl), in27_half_psi_count 1 _ (Or.inl rfl)] at hpos
    simp [hne.1, hne.2] at hpos
  refine ⟨?_, ?_, ?_, ?_, h16, h10, h1, hall_neg, hall_pos⟩
  · rw [hkf, in27_d8_kf 1 1 (Or.inl rfl) (Or.inl rfl), in27_half_kf 1 1 (Or.inl rfl) (Or.inl rfl)]; norm_num
  · rw [hkf, in27_d8_kf 1 (-1) (Or.inl rfl) (Or.inr rfl), in27_half_kf 1 (-1) (Or.inl rfl) (Or.inr rfl)]; norm_num
  · rw [hkf, in27_d8_kf (-1) 1 (Or.inr rfl) (Or.inl rfl), in27_half_kf (-1) 1 (Or.inr rfl) (Or.inl rfl)]; norm_num
  · rw [hkf, in27_d8_kf (-1) (-1) (Or.inr rfl) (Or.inr rfl), in27_half_kf (-1) (-1) (Or.inr rfl) (Or.inr rfl)]; norm_num

-- ## Section 3: Finite Exchange Group `G_ex = ⟨W₀, W₁, W₅⟩ ≅ C₂³` & Hypercharge Gram

/-- Colour-preserving double reflection `W_k = s_x ∘ s_y` for `k ∈ {0, 1, 2}` (pairs `0, 1, 5`). -/
def Wmat (k : Fin 3) : Matrix (Fin 8) (Fin 8) ℚ :=
  reflMat (exPairs k).1 * reflMat (exPairs k).2

-- Integer matrix `4 * Wmat k` for fast exact multiplication proofs.
private def Wmat4 (k : Fin 3) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    (if i = j then 4 else 0) - (exPairs k).1 i * (exPairs k).1 j - (exPairs k).2 i * (exPairs k).2 j

private theorem Wmat_eq_quarter (k : Fin 3) :
    Wmat k = (1 / 4 : ℚ) • (Wmat4 k).map (Int.cast : ℤ → ℚ) := by
  have horth : ip4 (exPairs k).1 (exPairs k).2 = 0 := by fin_cases k <;> decide
  have hsum : ∑ m : Fin 8, ((exPairs k).1 m : ℚ) * ((exPairs k).2 m : ℚ) = 0 := by
    exact_mod_cast horth
  ext i j
  simp only [Wmat, Matrix.mul_apply, reflMat, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply,
    Wmat4, smul_eq_mul]
  have hexp : ∀ m : Fin 8,
      ((if i = m then (1 : ℚ) else 0) - ((exPairs k).1 i : ℚ) * ((exPairs k).1 m : ℚ) / 4) *
      ((if m = j then (1 : ℚ) else 0) - ((exPairs k).2 m : ℚ) * ((exPairs k).2 j : ℚ) / 4) =
      (if i = m then (if m = j then (1 : ℚ) else 0) else 0) -
      (if i = m then ((exPairs k).2 i : ℚ) * ((exPairs k).2 j : ℚ) / 4 else 0) -
      (if m = j then ((exPairs k).1 i : ℚ) * ((exPairs k).1 j : ℚ) / 4 else 0) +
      (((exPairs k).1 i : ℚ) * ((exPairs k).2 j : ℚ) / 16) *
        (((exPairs k).1 m : ℚ) * ((exPairs k).2 m : ℚ)) := by
    intro m
    by_cases him : i = m <;> by_cases hmj : m = j
    · subst him; subst hmj; simp; ring
    · subst him; simp [hmj]; ring
    · subst hmj; simp [him]; ring
    · simp [him, hmj]; ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, hsum]
  by_cases h : i = j <;> simp [h] <;> ring

/-- The `8` group words indexed by `b : Fin 3 → Bool` (`W₀^{b₀} W₁^{b₁} W₅^{b₂}`). -/
def gexWord (b : Fin 3 → Bool) : Matrix (Fin 8) (Fin 8) ℚ :=
  (if b 0 then Wmat 0 else 1) * (if b 1 then Wmat 1 else 1) * (if b 2 then Wmat 2 else 1)

private def gexWordZ (b : Fin 3 → Bool) : Matrix (Fin 8) (Fin 8) ℤ :=
  (if b 0 then Wmat4 0 else (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) *
  (if b 1 then Wmat4 1 else (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) *
  (if b 2 then Wmat4 2 else (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ))

private theorem gexWord_eq_scale (b : Fin 3 → Bool) :
    gexWord b = (1 / 64 : ℚ) • (gexWordZ b).map (Int.cast : ℤ → ℚ) := by
  have h1 : (1 : Matrix (Fin 8) (Fin 8) ℚ) =
      (1 / 4 : ℚ) • ((4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)).map (Int.cast : ℤ → ℚ) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h]
  have hmul : ∀ (A B : Matrix (Fin 8) (Fin 8) ℤ),
      ((A.map (Int.cast : ℤ → ℚ)) * (B.map (Int.cast : ℤ → ℚ))) =
      (A * B).map (Int.cast : ℤ → ℚ) := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have hf : ∀ (k : Fin 3) (c : Bool),
      (if c then Wmat k else 1) =
      (1 / 4 : ℚ) • (if c then Wmat4 k else (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)).map (Int.cast : ℤ → ℚ) := by
    intro k c; cases c
    · simpa using h1
    · simpa using Wmat_eq_quarter k
  simp only [gexWord, gexWordZ, hf 0, hf 1, hf 2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul]
  norm_num

/--
**Proved:** The three colour-preserving double reflections `W₀, W₁, W₅` are involutive, pairwise
commute, fix both colour simple roots `c1` and `c2`, give an exact group homomorphism
`gexWord : (Fin 3 → Bool) → Matrix (Fin 8) (Fin 8) ℚ` under bitwise `xor`, and `gexWord` is
injective (distinct on `e₀ = ![1, 0, 0, 0, 0, 0, 0, 0]`).

**Intuition:** Proves that the finite colour-preserving exchange group is literally the
elementary abelian group `G_ex = ⟨W₀, W₁, W₅⟩ ≅ C₂³` of order `8` inside `W(E₆)`.
-/
@[unconditional]
theorem gex_is_C2_cubed :
    (∀ k : Fin 3, Wmat k * Wmat k = 1) ∧
    (∀ j k : Fin 3, Wmat j * Wmat k = Wmat k * Wmat j) ∧
    (∀ k : Fin 3,
      (Wmat k).mulVec (fun i => (c1 i : ℚ)) = fun i => (c1 i : ℚ)) ∧
    (∀ k : Fin 3,
      (Wmat k).mulVec (fun i => (c2 i : ℚ)) = fun i => (c2 i : ℚ)) ∧
    (∀ a b : Fin 3 → Bool, gexWord (fun i => xor (a i) (b i)) = gexWord a * gexWord b) ∧
    Function.Injective gexWord := by
  have hmul : ∀ (A B : Matrix (Fin 8) (Fin 8) ℤ),
      ((A.map (Int.cast : ℤ → ℚ)) * (B.map (Int.cast : ℤ → ℚ))) =
      (A * B).map (Int.cast : ℤ → ℚ) := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have hinv : ∀ k : Fin 3, Wmat k * Wmat k = 1 := by
    intro k
    rw [Wmat_eq_quarter k, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul]
    have hz : Wmat4 k * Wmat4 k = (16 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
      ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
    rw [hz]; ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h]
    norm_num
  have hcomm : ∀ j k : Fin 3, Wmat j * Wmat k = Wmat k * Wmat j := by
    intro j k
    rw [Wmat_eq_quarter j, Wmat_eq_quarter k, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul, hmul]
    have hz : Wmat4 j * Wmat4 k = Wmat4 k * Wmat4 j := by
      ext a b; fin_cases j <;> fin_cases k <;> fin_cases a <;> fin_cases b <;> decide
    rw [hz, smul_smul]
  have hc1 : ∀ k : Fin 3, (Wmat k).mulVec (fun i => (c1 i : ℚ)) = fun i => (c1 i : ℚ) := by
    intro k; rw [Wmat_eq_quarter k, Matrix.smul_mulVec]
    have hz : (Wmat4 k).mulVec c1 = (4 : ℤ) • c1 := by
      funext i; fin_cases k <;> fin_cases i <;> decide
    funext i
    have hi : ((Wmat4 k).mulVec c1 i : ℚ) = (4 : ℚ) * (c1 i : ℚ) := by exact_mod_cast congrFun hz i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] at hi ⊢
    push_cast at hi ⊢; linarith
  have hc2 : ∀ k : Fin 3, (Wmat k).mulVec (fun i => (c2 i : ℚ)) = fun i => (c2 i : ℚ) := by
    intro k; rw [Wmat_eq_quarter k, Matrix.smul_mulVec]
    have hz : (Wmat4 k).mulVec c2 = (4 : ℤ) • c2 := by
      funext i; fin_cases k <;> fin_cases i <;> decide
    funext i
    have hi : ((Wmat4 k).mulVec c2 i : ℚ) = (4 : ℚ) * (c2 i : ℚ) := by exact_mod_cast congrFun hz i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] at hi ⊢
    push_cast at hi ⊢; linarith
  have hhom : ∀ a b : Fin 3 → Bool, gexWord (fun i => xor (a i) (b i)) = gexWord a * gexWord b := by
    intro a b
    have hstep : ∀ k : Fin 3,
        (if xor (a k) (b k) then Wmat k else 1) =
        (if a k then Wmat k else 1) * (if b k then Wmat k else 1) := by
      intro k; cases a k <;> cases b k <;> simp [hinv k]
    have hfc : ∀ j k : Fin 3,
        (if a j then Wmat j else 1) * (if b k then Wmat k else 1) =
        (if b k then Wmat k else 1) * (if a j then Wmat j else 1) := by
      intro j k; cases a j <;> cases b k <;> simp [hcomm j k]
    simp only [gexWord, hstep 0, hstep 1, hstep 2]
    calc (if a 0 then Wmat 0 else 1) * (if b 0 then Wmat 0 else 1) *
         ((if a 1 then Wmat 1 else 1) * (if b 1 then Wmat 1 else 1)) *
         ((if a 2 then Wmat 2 else 1) * (if b 2 then Wmat 2 else 1))
        = (if a 0 then Wmat 0 else 1) *
          ((if b 0 then Wmat 0 else 1) * (if a 1 then Wmat 1 else 1)) *
          (if b 1 then Wmat 1 else 1) *
          ((if a 2 then Wmat 2 else 1) * (if b 2 then Wmat 2 else 1)) := by
            simp only [Matrix.mul_assoc]
      _ = (if a 0 then Wmat 0 else 1) * (if a 1 then Wmat 1 else 1) *
          ((if b 0 then Wmat 0 else 1) * (if b 1 then Wmat 1 else 1) *
           (if a 2 then Wmat 2 else 1)) *
          (if b 2 then Wmat 2 else 1) := by
            rw [hfc 1 0 |>.symm]; simp only [Matrix.mul_assoc]
      _ = (if a 0 then Wmat 0 else 1) * (if a 1 then Wmat 1 else 1) *
          ((if b 0 then Wmat 0 else 1) *
           ((if a 2 then Wmat 2 else 1) * (if b 1 then Wmat 1 else 1))) *
          (if b 2 then Wmat 2 else 1) := by
            rw [Matrix.mul_assoc (if b 0 then Wmat 0 else 1), (hfc 2 1).symm]
      _ = (if a 0 then Wmat 0 else 1) * (if a 1 then Wmat 1 else 1) *
          (if a 2 then Wmat 2 else 1) *
          ((if b 0 then Wmat 0 else 1) * (if b 1 then Wmat 1 else 1) *
           (if b 2 then Wmat 2 else 1)) := by
            rw [← Matrix.mul_assoc (if b 0 then Wmat 0 else 1), (hfc 2 0).symm]
            simp only [Matrix.mul_assoc]
  have hinj : Function.Injective gexWord := by
    intro a b hab
    have hZ : gexWordZ a = gexWordZ b := by
      rw [gexWord_eq_scale a, gexWord_eq_scale b] at hab
      ext i j
      have hij := congrFun (congrFun hab i) j
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij
      exact_mod_cast (show (gexWordZ a i j : ℚ) = (gexWordZ b i j : ℚ) by linarith)
    have hcol : ∀ k : Fin 8, gexWordZ a k 0 = gexWordZ b k 0 := fun k => by
      exact congrFun (congrFun hZ k) 0
    let e (c : Fin 3 → Bool) : Fin 8 → ℤ := fun k => gexWordZ c k 0
    have hbool : ∀ (b0 b1 b2 b0' b1' b2' : Bool),
        e (fun i => match i with | 0 => b0 | 1 => b1 | 2 => b2) =
        e (fun i => match i with | 0 => b0' | 1 => b1' | 2 => b2') →
        b0 = b0' ∧ b1 = b1' ∧ b2 = b2' := by
      intro b0 b1 b2 b0' b1' b2' he
      cases b0 <;> cases b1 <;> cases b2 <;> cases b0' <;> cases b1' <;> cases b2' <;>
        first | exact ⟨rfl, rfl, rfl⟩ | (exfalso; revert he; decide)
    have ha_eq : a = fun i => match i with | 0 => a 0 | 1 => a 1 | 2 => a 2 := by
      funext i; fin_cases i <;> rfl
    have hb_eq : b = fun i => match i with | 0 => b 0 | 1 => b 1 | 2 => b 2 := by
      funext i; fin_cases i <;> rfl
    have he : e (fun i => match i with | 0 => a 0 | 1 => a 1 | 2 => a 2) =
        e (fun i => match i with | 0 => b 0 | 1 => b 1 | 2 => b 2) := by
      rw [← ha_eq, ← hb_eq]; funext k; exact hcol k
    obtain ⟨h0, h1, h2⟩ := hbool (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) he
    funext i; fin_cases i <;> assumption
  exact ⟨hinv, hcomm, hc1, hc2, hhom, hinj⟩

/-- The `4`-vector orbit `(sixY, W₀ sixY, W₁ sixY, W₅ sixY)`. -/
def yOrbit : Fin 4 → (Fin 8 → ℚ)
  | 0 => sixY
  | 1 => (Wmat 0).mulVec sixY
  | 2 => (Wmat 1).mulVec sixY
  | 3 => (Wmat 2).mulVec sixY

/-- Exact `4 × 4` normalized hypercharge Gram matrix `G_{ab} = (v_a, v_b) / (sixY, sixY)`. -/
def yGram : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun a b => dotProduct (yOrbit a) (yOrbit b) / dotProduct sixY sixY

/-- Expected closed-form `4 × 4` normalized hypercharge Gram matrix. -/
def yGramExpected : Matrix (Fin 4) (Fin 4) ℚ :=
  !![  1,   2/5,  2/5,  2/5;
     2/5,   1,   -1/5, -1/5;
     2/5, -1/5,   1,   -1/5;
     2/5, -1/5, -1/5,   1  ]

private theorem det4_eq (M : Matrix (Fin 4) (Fin 4) ℚ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/--
**Proved:** The normalized `4 × 4` hypercharge Gram matrix `yGram` equals `yGramExpected`, has
determinant `108 / 625`, and has characteristic polynomial
`(t - 6 / 5)^2 * (t^2 - (8 / 5) * t + 3 / 25)` for every `t : ℚ`.

**Intuition:** Confirms the `4` hypercharge vectors `(Y, W₀Y, W₁Y, W₅Y)` are linearly independent
with exact symmetric overlaps `2/5` and `-1/5`, yielding `2`-fold degenerate eigenvalue `6/5` and
quadratic pair `4/5 ± √13/5`.
-/
@[unconditional]
theorem hypercharge_gram_and_charpoly :
    yGram = yGramExpected ∧
    yGram.det = 108 / 625 ∧
    ∀ t : ℚ, (Matrix.scalar (Fin 4) t - yGram).det =
      (t - 6 / 5) ^ 2 * (t ^ 2 - (8 / 5) * t + 3 / 25) := by
  have hy1 : yOrbit 1 = ![-9/2, -3/2, 3/2, 3/2, -1/2, -1/2, 3/2, 1/2] := by
    funext i; rw [show yOrbit 1 = (Wmat 0).mulVec sixY from rfl, Wmat_eq_quarter 0]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Wmat4, exPairs, sixY] <;> norm_num
  have hy2 : yOrbit 2 = ![3/2, 9/2, 3/2, 3/2, -1/2, -1/2, 3/2, 1/2] := by
    funext i; rw [show yOrbit 2 = (Wmat 1).mulVec sixY from rfl, Wmat_eq_quarter 1]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Wmat4, exPairs, sixY] <;> norm_num
  have hy3 : yOrbit 3 = ![3/2, -3/2, -9/2, 3/2, -1/2, -1/2, 3/2, 1/2] := by
    funext i; rw [show yOrbit 3 = (Wmat 2).mulVec sixY from rfl, Wmat_eq_quarter 2]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Wmat4, exPairs, sixY] <;> norm_num
  let yOrbitExp : Fin 4 → (Fin 8 → ℚ)
    | 0 => sixY
    | 1 => ![-9/2, -3/2, 3/2, 3/2, -1/2, -1/2, 3/2, 1/2]
    | 2 => ![3/2, 9/2, 3/2, 3/2, -1/2, -1/2, 3/2, 1/2]
    | 3 => ![3/2, -3/2, -9/2, 3/2, -1/2, -1/2, 3/2, 1/2]
  have hyEq : yOrbit = yOrbitExp := by
    funext a
    fin_cases a
    · rfl
    · exact hy1
    · exact hy2
    · exact hy3
  have hG : yGram = yGramExpected := by
    ext i j
    change dotProduct (yOrbit i) (yOrbit j) / dotProduct sixY sixY = yGramExpected i j
    rw [hyEq]
    fin_cases i <;> fin_cases j <;>
      simp [yOrbitExp, yGramExpected, dotProduct, Fin.sum_univ_eight, sixY] <;>
      norm_num
  have hdet : yGram.det = 108 / 625 := by
    rw [hG, det4_eq]; simp [yGramExpected]; norm_num
  have hchar : ∀ t : ℚ, (Matrix.scalar (Fin 4) t - yGram).det =
      (t - 6 / 5) ^ 2 * (t ^ 2 - (8 / 5) * t + 3 / 25) := by
    intro t
    rw [hG, det4_eq]
    simp [Matrix.scalar_apply, yGramExpected]
    ring
  exact ⟨hG, hdet, hchar⟩

-- ## Section 4: Honest Single-Slice Anomaly Obstruction Numbers

/-- Exact `SU(3)³` anomaly polynomial on SM multiplicity tuple `(nQ, nu, nd, nL, ne)`. -/
def anomSU3Cubic (nQ nu nd _nL _ne : ℤ) : ℤ := 2 * nQ - nu - nd

/-- Exact `SU(3)² U(1)_Y` anomaly polynomial (with Dynkin index `1/2`). -/
def anomSU3SqY (nQ nu nd _nL _ne : ℚ) : ℚ :=
  (1 / 2) * (2 * nQ * (1 / 6) + nu * (-2 / 3) + nd * (1 / 3))

/-- Exact `SU(2)² U(1)_Y` anomaly polynomial (with Dynkin index `1/2`). -/
def anomSU2SqY (nQ _nu _nd nL _ne : ℚ) : ℚ :=
  (1 / 2) * (3 * nQ * (1 / 6) + nL * (-1 / 2))

/-- Exact `grav² U(1)_Y` anomaly polynomial. -/
def anomGravSqY (nQ nu nd nL ne : ℚ) : ℚ :=
  6 * nQ * (1 / 6) + 3 * nu * (-2 / 3) + 3 * nd * (1 / 3) + 2 * nL * (-1 / 2) + ne * 1

/-- Exact `U(1)_Y³` anomaly polynomial. -/
def anomYCubic (nQ nu nd nL ne : ℚ) : ℚ :=
  6 * nQ * (1 / 6) ^ 3 + 3 * nu * (-2 / 3) ^ 3 + 3 * nd * (1 / 3) ^ 3 +
  2 * nL * (-1 / 2) ^ 3 + ne * 1 ^ 3

/--
**Proved:** For the one-sided `θ_A = +1` slice `(10, 5) ⊕ (5, 10̄)`, the `SU(5)³` anomaly is
`4 * 1 - 3 * 1 = 1 ≠ 0`. For the one-sided `Ŵ² = -1` net multiplicity tuple
`(-3, -2, -6, -4, -2)`, the five Standard Model gauge/gravitational anomalies equal
`2`, `-5/6`, `1/4`, `-3`, and `1/36` (all nonzero). By contrast, on the single-generation
positive control `10_B + 5̄_B` with tuple `(1, 1, 1, 1, 1)`, all five anomalies vanish identically.

**Intuition:** Records honestly that a single one-sided projection of `A₄(D) ⊕ A₄(B)` does not
cancel anomalies on its own, while certifying the exact anomaly formulas against a full `10 + 5̄`
generation.
-/
@[unconditional]
theorem single_slice_anomaly_obstructions :
    ((4 : ℤ) * 1 - 3 * 1 = 1 ∧ (4 : ℤ) * 1 - 3 * 1 ≠ 0) ∧
    (anomSU3Cubic (-3) (-2) (-6) (-4) (-2) = 2 ∧
     anomSU3SqY (-3) (-2) (-6) (-4) (-2) = -5 / 6 ∧
     anomSU2SqY (-3) (-2) (-6) (-4) (-2) = 1 / 4 ∧
     anomGravSqY (-3) (-2) (-6) (-4) (-2) = -3 ∧
     anomYCubic (-3) (-2) (-6) (-4) (-2) = 1 / 36) ∧
    (anomSU3Cubic 1 1 1 1 1 = 0 ∧
     anomSU3SqY 1 1 1 1 1 = 0 ∧
     anomSU2SqY 1 1 1 1 1 = 0 ∧
     anomGravSqY 1 1 1 1 1 = 0 ∧
     anomYCubic 1 1 1 1 1 = 0) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;>
    simp [anomSU3Cubic, anomSU3SqY, anomSU2SqY, anomGravSqY, anomYCubic] <;>
    norm_num

-- ## Headline Summary Theorem

/--
**Proved:** Unconditional (`𝒱 = ∅`) conjunction bundling the main kernel-verified results across
all four sections: `Z_{E₈}(su(3)_c)` has `72` roots with Bourbaki `E₆` Cartan determinant `3`,
Killing ratio `48 / 120 = 2 / 5`, and six `27`-root `A₂` matter fibres; its Klein-four real-form
square splits `72 = 16 + 16 + 16 + 24` with `40` `θ_A θ_C`-fixed roots, `D₅` Cartan determinant
`4`, and `27 = 16_{+1} ⊕ 10_{-2} ⊕ 1_{+4}` under `u1Psi`; the colour-preserving exchange group
`G_ex = ⟨W₀, W₁, W₅⟩` is isomorphic to `C₂³` with normalized hypercharge Gram matrix determinant
`108 / 625`; and the single-slice anomaly obstructions remain nonzero while `(1, 1, 1, 1, 1)`
cancels identically.

**Intuition:** Single entry point summarizing the `E₆` centralizer, real-form square,
`SO(10) × U(1)_ψ` branching, `C₂³` exchange group, hypercharge Gram geometry, and honest
single-slice anomaly obstruction.
-/
@[unconditional]
theorem e6_centralizer_so10_and_exchange_headline :
    (Finset.univ.filter isE6Idx).card = 72 ∧
    E6Cartan.det = 3 ∧
    (∑ α ∈ Finset.univ.filter isE6Idx, (ip4 (e6Simple 0) (rootVec2 α) / 4) ^ 2) = 48 ∧
    (∑ α : E8RootIdx, (ip4 (e6Simple 0) (rootVec2 α) / 4) ^ 2) = 120 ∧
    (48 : ℚ) / 120 = 2 / 5 ∧
    (∀ w ∈ a2MatterWeights,
      (Finset.univ.filter fun α : E8RootIdx => a2Weight (rootVec2 α) = w).card = 27) ∧
    (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = 1).card = 16 ∧
    (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = -1).card = 16 ∧
    (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = 1).card = 16 ∧
    (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = -1).card = 24 ∧
    (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1).card = 40 ∧
    D5Cartan.det = 4 ∧
    (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = -1 ∧ ip4 u1Psi (rootVec2 α) / 4 = 1).card = 16 ∧
    (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1 ∧ ip4 u1Psi (rootVec2 α) / 4 = -2).card = 10 ∧
    (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1 ∧ ip4 u1Psi (rootVec2 α) / 4 = 4).card = 1 ∧
    (∀ a b : Fin 3 → Bool, gexWord (fun i => xor (a i) (b i)) = gexWord a * gexWord b) ∧
    Function.Injective gexWord ∧
    yGram = yGramExpected ∧
    yGram.det = 108 / 625 ∧
    ((4 : ℤ) * 1 - 3 * 1 = 1 ∧ (4 : ℤ) * 1 - 3 * 1 ≠ 0) ∧
    (anomSU3Cubic (-3) (-2) (-6) (-4) (-2) = 2 ∧
     anomSU3SqY (-3) (-2) (-6) (-4) (-2) = -5 / 6 ∧
     anomSU2SqY (-3) (-2) (-6) (-4) (-2) = 1 / 4 ∧
     anomGravSqY (-3) (-2) (-6) (-4) (-2) = -3 ∧
     anomYCubic (-3) (-2) (-6) (-4) (-2) = 1 / 36) ∧
    (anomSU3Cubic 1 1 1 1 1 = 0 ∧
     anomSU3SqY 1 1 1 1 1 = 0 ∧
     anomSU2SqY 1 1 1 1 1 = 0 ∧
     anomGravSqY 1 1 1 1 1 = 0 ∧
     anomYCubic 1 1 1 1 1 = 0) :=
  ⟨e6_root_count_72.2.2,
   e6_bourbaki_cartan_and_det.2.2,
   e6_killing_ratio.1,
   e6_killing_ratio.2.1,
   e6_killing_ratio.2.2,
   e8_su3_e6_branching_248.2.2.1,
   e6_klein_four_real_form_square.1,
   e6_klein_four_real_form_square.2.1,
   e6_klein_four_real_form_square.2.2.1,
   e6_klein_four_real_form_square.2.2.2.1,
   e6_klein_four_real_form_square.2.2.2.2.2.2.2.2.2,
   d5_so10_and_u1Psi.2.2.1,
   e6_27_so10_u1psi_splitting.2.2.2.2.1,
   e6_27_so10_u1psi_splitting.2.2.2.2.2.1,
   e6_27_so10_u1psi_splitting.2.2.2.2.2.2.1,
   gex_is_C2_cubed.2.2.2.2.1,
   gex_is_C2_cubed.2.2.2.2.2,
   hypercharge_gram_and_charpoly.1,
   hypercharge_gram_and_charpoly.2.1,
   single_slice_anomaly_obstructions.1,
   single_slice_anomaly_obstructions.2.1,
   single_slice_anomaly_obstructions.2.2⟩

end UniversalRelativityCert.Physics.E6CentralizerSO10AndExchangeGroup
