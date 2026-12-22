import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Physics.E8LatticeCore

set_option autoImplicit false

/-!
# Distributed `A₄(D) ⊕ A₄(B)` Inside `E₈`, Klein-Four Real-Form Square & Exact `12`-Generator SM Root System

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the distributed `A₄(D) ⊕ A₄(B)`
embedding inside the `240`-root `E₈` lattice (`2×` scaled in `Fin 8 → ℤ`), its Klein-four
real-form square containing `E₈(+8)`, the order-`5` spectator Coxeter cycle `V` reducing
`240 → 20 → 8 + 4 = 12`, the same-factor negative control (`8 → 4` roots), exact root-level
`su(3)_c ⊕ su(2)_L ⊕ u(1)_Y` direct-sum closure, `6Y` orthogonality and `A₄(B)` pairing
histogram, tree-level Weinberg angle `3 / 8`, and intrinsic root-trace Killing ratios `1 / 10`
and `1 / 15`:
1. **`E₈` Model, Distributed `A₄(D) ⊕ A₄(B)` & Klein-Four Real-Form Square:**
   Constructs `E8RootIdx = D8Idx ⊕ HalfIdx` (`112 + 128 = 240` roots) with `rootVec2` injective
   into `Fin 8 → ℤ`, norm squared `8`, universal integrality `4 ∣ ip4 (rootVec2 α) (rootVec2 β)`,
   and a decidable lattice characterization `isE8Root2_iff_char`. Defines the mutually orthogonal
   simple-root chains `D, B : Fin 4 → (Fin 8 → ℤ)` (both having the standard `A₄` Cartan matrix
   with `det = 5`) and the distributed orthogonal pair `rA = D 0 + D 1` and
   `rC = B 1 + B 2 + B 3`. Proves algebraic root-sum multiplicativity `signOf_add_of_e8` and the
   exact joint eigenspace census `240 = 64 (+,+) + 64 (+,-) + 64 (-,+) + 48 (-,-)`
   (`248 = 72 + 64 + 64 + 48` with `8` Cartan directions), giving Killing signatures
   `(-248, -24, -24, +8)`.
2. **Spectator `5`-Cycle `V` & Exact `240 → 20 → 8 + 4 = 12` Reduction:**
   Constructs the Coxeter reflection product `VM = reflMat (D 0) * reflMat (D 1) * reflMat (D 2) * reflMat (D 3)`
   in `SO(8, ℚ)` with `VM ^ 5 = 1`, `VM ≠ 1`, `VM.det = 1`, `VMᵀ * VM = 1`, fixing every `B j`
   and `rC`, with exact fixed subspace `ker (VM - id) = span(B)` of dimension `4`. Proves that the
   `5`-orbit `rAOrb k = V^k rA` consists of `5` `E₈` roots orthogonal to `B`, and cuts `Φ(E₈)`
   from `240` down to precisely the `20` roots of `A₄(B)` (equivalently those orthogonal to all
   `D j`). Adding `signOf rC r = 1` cuts `20` down to precisely the `8` roots
   `g12Roots8 = colourRoots6 ∪ weakRoots2` (`±(B₀+B₁), ±B₂, ±(B₀+B₁+B₂)` and `±rC`, labelled by
   positive prime pairs `(2,5), (5,7), (2,7), (3,11)`). Adding the same-factor marker `B 0 + B 1`
   is proved to cut `g12Roots8` from `8` down to `4` roots (negative control).
3. **Root-Level `su(3)_c ⊕ su(2)_L ⊕ u(1)_Y`, `6Y`, Weinberg Angle `3/8` & Killing Ratios:**
   Proves that `g12Roots8` and `colourRoots6` are closed under `E₈` root sums, `weakRoots2` has no
   `E₈` root sums, and every `r ∈ colourRoots6` satisfies `ip4 r s = 0 ∧ ¬ isE8Root2 (r + s)` for
   all `s ∈ weakRoots2` (`[su(3)_c, su(2)_L] = 0` at the root level). Proves
   `sixY = ![0, 0, 0, 3, -2, -2, 3, 2] ∈ span(B)` vanishes on all `8` roots of `g12Roots8` and
   takes values `-5` (`6` roots), `0` (`8` roots), `+5` (`6` roots) on `A₄(B)`. Proves
   `B(T3, T3) = 1 / 2`, `B(Y, Y) = 5 / 6`, and `sin² θ_W = 3 / 8`. Certifies the intrinsic
   root-trace adjoint sums `12` (`colourRoots6`), `8` (`weakRoots2`), and `120` (`E8RootIdx`),
   yielding exact Killing ratios `K_su3 / K_E8 = 1 / 10` (`6 / 60`) and
   `K_su2 / K_E8 = 1 / 15` (`4 / 60`).

**Intuition:** Unlike same-factor markers that break colour, pairing one root `rA` from `A₄(D)`
with one root `rC` from the mutually orthogonal factor `A₄(B)` preserves the full Klein-four
real-form square including `E₈(+8)` while the spectator `5`-cycle on `A₄(D)` isolates the exact
`12`-generator Standard Model root structure `A₂ ⊕ A₁ ⊕ u(1)_Y` inside `A₄(B)` with tree-level
`sin² θ_W = 3 / 8`.

* **Scope:** All statements operate on the `240`-root `E₈` lattice model (`2×`-scaled in
  `Fin 8 → ℤ`), the rational reflection group `SO(8, ℚ)`, the `20`-root `A₄(B)` subsystem, the
  `8`-root `g12Roots8` subsystem, and the `4`-dimensional Cartan subspace `span(B)`. The full
  `248`-dimensional Chevalley bracket, Jacobi identities, Frenkel-Kac cocycle, and literal
  `12 × 12` / `248 × 248` Killing matrices are not re-constructed as explicit `248 × 248`
  matrices in this standalone root-level certificate.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations. Selecting the distributed pair `(rA, rC)` inside
  `A₄(D) ⊕ A₄(B)` and interpreting the resulting `A₂ ⊕ A₁ ⊕ u(1)_Y` root system and `sin² θ_W`
  as physical gauge symmetry remain prospective identifications requiring derivation from the
  founding datum.
-/

namespace UniversalRelativityCert.Physics.E8RealFormSquareAndSM12

open scoped BigOperators Matrix

/-! ## Section 1: Exact `240`-Root `E₈` Model, `A₄(D) ⊕ A₄(B)` & Klein-Four Square -/

-- Re-export the shared `2×`-scaled `E₈` lattice core definitions from `E8LatticeCore`.
export UniversalRelativityCert.Physics.E8LatticeCore
  (ip4 D8Idx HalfIdx E8RootIdx d8Vec2 halfVec2 rootVec2 isE8Root2)

private def halfIdxEquiv : HalfIdx ≃ (Fin 7 → Bool) where
  toFun s i := s.1 i.castSucc
  invFun g :=
    let last : Bool := decide ((Finset.univ.filter fun i => g i = true).card % 2 = 1)
    let s : Fin 8 → Bool := Fin.snoc g last
    ⟨s, by
      have hcard : (Finset.univ.filter fun i => s i = true).card =
          (Finset.univ.filter fun i => g i = true).card + if last then 1 else 0 := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        have hsum : (∑ i : Fin 7, if s i.castSucc = true then 1 else 0) =
            ∑ i : Fin 7, if g i = true then 1 else 0 :=
          Finset.sum_congr rfl fun i _ => by simp [s]
        have hlast : (if s (Fin.last 7) = true then 1 else 0) = if last then 1 else 0 := by
          change (if (Fin.snoc (α := fun _ => Bool) g last (Fin.last 7)) = true then 1 else 0) =
            if last = true then 1 else 0
          rw [Fin.snoc_last]
        rw [hsum, hlast]
      rw [hcard]
      by_cases hodd : (Finset.univ.filter fun i => g i = true).card % 2 = 1
      · simp [last, hodd]; omega
      · simp [last, hodd]; omega⟩
  left_inv s := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
      have hs : (Finset.univ.filter fun j => s.1 j = true).card =
          (∑ j : Fin 7, if s.1 j.castSucc = true then 1 else 0) +
          if s.1 (Fin.last 7) = true then 1 else 0 := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc]
      have hg : (Finset.univ.filter fun j : Fin 7 => s.1 j.castSucc = true).card =
          ∑ j : Fin 7, if s.1 j.castSucc = true then 1 else 0 :=
        Finset.card_filter _ _
      have hev := s.2
      rw [hs, ← hg] at hev
      set c := (Finset.univ.filter fun j : Fin 7 => s.1 j.castSucc = true).card
      cases hlast : s.1 7
      · have h0 : c % 2 = 0 := by simpa [hlast] using hev
        change decide (c % 2 = 1) = s.1 7
        rw [hlast, decide_eq_false_iff_not]; omega
      · have h1 : (c + 1) % 2 = 0 := by simpa [hlast] using hev
        change decide (c % 2 = 1) = s.1 7
        rw [hlast, decide_eq_true_iff]; omega
    · intro j
      simp [Fin.snoc_castSucc]
  right_inv g := by
    funext j
    simp [Fin.snoc_castSucc]

open UniversalRelativityCert.Physics.E8LatticeCore (card_pair_lt_8)

/--
**Proved:** The finite index types satisfy `Fintype.card D8Idx = 112`,
`Fintype.card HalfIdx = 128`, and `Fintype.card E8RootIdx = 240`.

**Intuition:** Exact combinatorial census of the `112` integer-type and `128` half-integer-type
roots composing the `240`-root `E₈` root system.
-/
@[unconditional]
theorem e8_root_card :
    Fintype.card D8Idx = 112 ∧
    Fintype.card HalfIdx = 128 ∧
    Fintype.card E8RootIdx = 240 := by
  have hd8 : Fintype.card D8Idx = 112 := by
    simp [D8Idx, Fintype.card_prod, card_pair_lt_8]
  have hhalf : Fintype.card HalfIdx = 128 := by
    rw [Fintype.card_congr halfIdxEquiv]
    simp
  have hsum : Fintype.card E8RootIdx = 240 := by
    change Fintype.card (D8Idx ⊕ HalfIdx) = 240
    rw [Fintype.card_sum, hd8, hhalf]
  exact ⟨hd8, hhalf, hsum⟩

/--
**Proved:** Every root vector `rootVec2 α` has squared Euclidean norm
`ip4 (rootVec2 α) (rootVec2 α) = 8` (i.e. `⟨α, α⟩ = 2` in standard `E₈` normalization).

**Intuition:** Confirms that all `240` vectors lie on a single simply-laced root shell.
-/
@[unconditional]
theorem rootVec2_norm_sq (α : E8RootIdx) :
    ip4 (rootVec2 α) (rootVec2 α) = 8 := by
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
      intro k; cases h : s.1 k <;> norm_num
    simp [hterm]

/--
**Proved:** The map `rootVec2 : E8RootIdx → (Fin 8 → ℤ)` is injective.

**Intuition:** The `240` indexed entries represent `240` distinct vectors in `ℤ⁸`.
-/
@[unconditional]
theorem rootVec2_injective : Function.Injective rootVec2 := by
  intro α β h
  cases α with
  | inl x =>
    cases β with
    | inl y =>
      rcases x with ⟨⟨⟨i1, j1⟩, h1⟩, s1, t1⟩
      rcases y with ⟨⟨⟨i2, j2⟩, h2⟩, s2, t2⟩
      have hne_val : ∀ (a : Bool), (if a then (-2 : ℤ) else 2) ≠ 0 := by
        intro a; cases a <;> norm_num
      have hmem1 : ∀ k : Fin 8,
          d8Vec2 ⟨⟨(i1, j1), h1⟩, s1, t1⟩ k ≠ 0 ↔ k = i1 ∨ k = j1 := by
        intro k
        simp only [d8Vec2]
        by_cases hki : k = i1
        · subst hki; simp [hne_val s1]
        · by_cases hkj : k = j1
          · subst hkj; simp [hki, hne_val t1]
          · simp [hki, hkj]
      have hmem2 : ∀ k : Fin 8,
          d8Vec2 ⟨⟨(i2, j2), h2⟩, s2, t2⟩ k ≠ 0 ↔ k = i2 ∨ k = j2 := by
        intro k
        simp only [d8Vec2]
        by_cases hki : k = i2
        · subst hki; simp [hne_val s2]
        · by_cases hkj : k = j2
          · subst hkj; simp [hki, hne_val t2]
          · simp [hki, hkj]
      have hpair : ∀ k, (k = i1 ∨ k = j1) ↔ (k = i2 ∨ k = j2) := fun k => by
        rw [← hmem1 k, ← hmem2 k]
        exact Iff.of_eq (congrArg (fun f => f k ≠ 0) h)
      have hi1 := (hpair i1).mp (Or.inl rfl)
      have hj1 := (hpair j1).mp (Or.inr rfl)
      have h1v : i1.val < j1.val := h1
      have h2v : i2.val < j2.val := h2
      have hi : i1 = i2 := by
        rcases hi1 with hi1 | hi1
        · exact hi1
        · rcases hj1 with hj1 | hj1
          · have : i1.val = j2.val := congrArg Fin.val hi1
            have : j1.val = i2.val := congrArg Fin.val hj1
            omega
          · have : i1.val = j2.val := congrArg Fin.val hi1
            have : j1.val = j2.val := congrArg Fin.val hj1
            omega
      have hj : j1 = j2 := by
        rcases hj1 with hj1 | hj1
        · have : i1.val = i2.val := congrArg Fin.val hi
          have : j1.val = i2.val := congrArg Fin.val hj1
          omega
        · exact hj1
      subst hi; subst hj
      have hs : s1 = s2 := by
        have hv := congrFun h i1
        simp only [rootVec2, Sum.elim_inl, d8Vec2, ↓reduceIte] at hv
        cases s1 <;> cases s2 <;> simp at hv ⊢
      have ht : t1 = t2 := by
        have hv := congrFun h j1
        have hne : j1 ≠ i1 := ne_of_gt h1
        simp only [rootVec2, Sum.elim_inl, d8Vec2, hne, ↓reduceIte] at hv
        cases t1 <;> cases t2 <;> simp at hv ⊢
      subst hs; subst ht; rfl
    | inr s =>
      have hv := congrFun h 0
      simp only [rootVec2, Sum.elim_inl, Sum.elim_inr, d8Vec2, halfVec2] at hv
      split_ifs at hv <;> omega
  | inr s =>
    cases β with
    | inl y =>
      have hv := congrFun h 0
      simp only [rootVec2, Sum.elim_inl, Sum.elim_inr, d8Vec2, halfVec2] at hv
      split_ifs at hv <;> omega
    | inr t =>
      congr 1
      apply Subtype.ext
      funext i
      have hv := congrFun h i
      simp only [rootVec2, Sum.elim_inr, halfVec2] at hv
      cases hsi : s.1 i <;> cases hti : t.1 i <;> simp [hsi, hti] at hv ⊢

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
  cases si <;> cases sj <;> cases hsi : s.1 i <;> cases hsj : s.1 j <;> decide

/--
**Proved:** For every pair of roots `α, β : E8RootIdx`, `4 ∣ ip4 (rootVec2 α) (rootVec2 β)`
(equivalently `⟨α, β⟩ ∈ ℤ` in standard `E₈` normalization).

**Intuition:** Expresses the integrality of the `E₈` lattice, guaranteeing that `ip4 r v / 4` is
always an exact integer quotient on all `E₈` roots.
-/
@[unconditional]
theorem rootVec2_ip4_dvd_four (α β : E8RootIdx) :
    (4 : ℤ) ∣ ip4 (rootVec2 α) (rootVec2 β) := by
  cases α with
  | inl x =>
    cases β with
    | inl y =>
      simp only [rootVec2, Sum.elim_inl, ip4]
      apply Finset.dvd_sum
      intro k _
      simp only [d8Vec2]
      split_ifs <;> decide
    | inr s =>
      exact d8_half_ip4_dvd_four x s
  | inr s =>
    cases β with
    | inl y =>
      have hcomm : ip4 (halfVec2 s) (d8Vec2 y) = ip4 (d8Vec2 y) (halfVec2 s) := by
        simp only [ip4]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [rootVec2, Sum.elim_inr, Sum.elim_inl, hcomm]
      exact d8_half_ip4_dvd_four y s
    | inr t =>
      simp only [rootVec2, Sum.elim_inr, ip4, halfVec2]
      have hterm : ∀ k : Fin 8,
          (if s.1 k then (-1 : ℤ) else 1) * (if t.1 k then (-1 : ℤ) else 1) =
          1 - 2 * (if s.1 k ≠ t.1 k then (1 : ℤ) else 0) := by
        intro k; cases hs : s.1 k <;> cases ht : t.1 k <;> norm_num
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      have hparity : ∀ k : Fin 8,
          (if s.1 k then (1 : ℤ) else 0) + (if t.1 k then (1 : ℤ) else 0) =
          (if s.1 k ≠ t.1 k then (1 : ℤ) else 0) +
          2 * (if s.1 k = true ∧ t.1 k = true then (1 : ℤ) else 0) := by
        intro k; cases hs : s.1 k <;> cases ht : t.1 k <;> norm_num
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

open UniversalRelativityCert.Physics.E8LatticeCore (ip4_comm ip4_add_left ip4_neg_left)

private theorem ip4_add_right (u v w : Fin 8 → ℤ) :
    ip4 u (v + w) = ip4 u v + ip4 u w := by
  simp only [ip4, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem ip4_sub_self (u v : Fin 8 → ℤ) :
    ip4 (u - v) (u - v) = ip4 u u - 2 * ip4 u v + ip4 v v := by
  simp only [ip4, Pi.sub_apply]
  have hpt : ∀ k : Fin 8, (u k - v k) * (u k - v k) =
      u k * u k - 2 * (u k * v k) + v k * v k := fun k => by ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

private theorem ip4_add_self (u v : Fin 8 → ℤ) :
    ip4 (u + v) (u + v) = ip4 u u + 2 * ip4 u v + ip4 v v := by
  simp only [ip4, Pi.add_apply]
  have hpt : ∀ k : Fin 8, (u k + v k) * (u k + v k) =
      u k * u k + 2 * (u k * v k) + v k * v k := fun k => by ring
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem eq_of_ip4_sub_self_zero (u v : Fin 8 → ℤ) (h : ip4 (u - v) (u - v) = 0) :
    u = v := by
  funext k
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (u j - v j) * (u j - v j) :=
    fun j _ => mul_self_nonneg (u j - v j)
  have hk : (u k - v k) * (u k - v k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h k (Finset.mem_univ k)
  have := mul_self_eq_zero.mp hk
  omega

/--
**Proved:** A vector `v : Fin 8 → ℤ` satisfies `isE8Root2 v` if and only if `ip4 v v = 8`,
all coordinates share the same parity (`(∀ k, Even (v k)) ∨ (∀ k, Odd (v k))`), and
`(∑ k, v k) % 4 = 0`.

**Intuition:** Gives an intrinsic, decidable lattice characterization of the `240` `2×`-scaled
`E₈` roots without enumerating `E8RootIdx`.
-/
@[unconditional]
theorem isE8Root2_iff_char (v : Fin 8 → ℤ) :
    isE8Root2 v ↔
      ip4 v v = 8 ∧
      ((∀ k, Even (v k)) ∨ (∀ k, Odd (v k))) ∧
      (∑ k : Fin 8, v k) % 4 = 0 := by
  constructor
  · rintro ⟨α, rfl⟩
    refine ⟨rootVec2_norm_sq α, ?_, ?_⟩
    · cases α with
      | inl x =>
        left; intro k; simp only [rootVec2, Sum.elim_inl, d8Vec2]
        split_ifs <;> decide
      | inr s =>
        right; intro k; simp only [rootVec2, Sum.elim_inr, halfVec2]
        split_ifs <;> decide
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
          intro k; cases h : s.1 k <;> norm_num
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
        have hm2 : m * m ≤ 2 := by nlinarith
        have hlo : -1 ≤ m := by nlinarith
        have hhi : m ≤ 1 := by nlinarith
        have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
        rcases this with rfl | rfl | rfl <;> omega
      let S := Finset.univ.filter (fun k : Fin 8 => v k ≠ 0)
      have hsq : ∀ k : Fin 8, v k * v k = if v k ≠ 0 then 4 else 0 := by
        intro k; rcases hval k with h | h | h <;> simp [h]
      have hcard : S.card = 2 := by
        have htot : (∑ k : Fin 8, v k * v k) = 4 * (S.card : ℤ) := by
          simp only [hsq, S, Finset.card_filter]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> norm_num
        change (∑ k : Fin 8, v k * v k) = 8 at hnorm
        omega
      rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, hSab⟩
      let i := min a b
      let j := max a b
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
        have : i ∈ S := by rw [hSij]; simp
        have hne : v i ≠ 0 := (Finset.mem_filter.mp this).2
        rcases hval i with h | h | h
        · exact Or.inl h
        · exact absurd h hne
        · exact Or.inr h
      have hvj : v j = -2 ∨ v j = 2 := by
        have : j ∈ S := by rw [hSij]; simp
        have hne : v j ≠ 0 := (Finset.mem_filter.mp this).2
        rcases hval j with h | h | h
        · exact Or.inl h
        · exact absurd h hne
        · exact Or.inr h
      let si : Bool := decide (v i = -2)
      let sj : Bool := decide (v j = -2)
      refine ⟨Sum.inl ⟨⟨(i, j), hij⟩, si, sj⟩, ?_⟩
      funext k
      simp only [rootVec2, Sum.elim_inl, d8Vec2]
      by_cases hki : k = i
      · subst hki; rcases hvi with h | h <;> simp [si, h]
      · by_cases hkj : k = j
        · subst hkj; rcases hvj with h | h <;> simp [hki, sj, h]
        · simp only [hki, hkj, ↓reduceIte]
          by_contra hne
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hne⟩
          rw [hSij] at hkS
          simp [hki, hkj] at hkS
    · have hval : ∀ k : Fin 8, v k = -1 ∨ v k = 1 := by
        intro k
        have hdiff : ∑ j : Fin 8, (v j * v j - 1) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          change ip4 v v - 8 = 0
          omega
        have hnn : ∀ j ∈ Finset.univ, 0 ≤ v j * v j - 1 := by
          intro j _; rcases hodd j with ⟨m, hm⟩
          rw [hm]
          have : 0 ≤ m * (m + 1) := by by_cases h : 0 ≤ m <;> nlinarith
          linarith
        have hk0 : v k * v k - 1 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff k (Finset.mem_univ k)
        have : (v k - 1) * (v k + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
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
        rw [hsum_eq] at hsum4
        omega
      refine ⟨Sum.inr ⟨f, heven⟩, ?_⟩
      funext k
      simp only [rootVec2, Sum.elim_inr, halfVec2]
      rcases hval k with h | h <;> simp [f, h]

/-- Decidable Boolean test equivalent to `isE8Root2`. -/
def isE8Root2Bool (v : Fin 8 → ℤ) : Bool :=
  decide (ip4 v v = 8) &&
  (decide (∀ k : Fin 8, v k % 2 = 0) || decide (∀ k : Fin 8, v k % 2 = 1)) &&
  decide ((∑ k : Fin 8, v k) % 4 = 0)

theorem isE8Root2_iff_bool (v : Fin 8 → ℤ) : isE8Root2 v ↔ isE8Root2Bool v = true := by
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
    · left; intro k; have hk := h k; exact ⟨v k / 2, by omega⟩
    · right; intro k; have hk := h k; exact ⟨v k / 2, by omega⟩

instance : DecidablePred isE8Root2 := fun v =>
  decidable_of_iff (isE8Root2Bool v = true) (isE8Root2_iff_bool v).symm

/-- Simple roots of the first `A₄(D)` factor (`2×` scaled in `Fin 8 → ℤ`). -/
def D : Fin 4 → (Fin 8 → ℤ)
  | 0 => ![1, -1, -1, -1, -1, -1, -1, 1]
  | 1 => ![-2, 2, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, -2, 2, 0, 0, 0, 0, 0]
  | 3 => ![2, 2, 0, 0, 0, 0, 0, 0]

export UniversalRelativityCert.Physics.E8LatticeCore (B)

/-- Rational embedding of `D j`. -/
def Dq (j : Fin 4) : Fin 8 → ℚ := fun i => (D j i : ℚ)

/-- Rational embedding of `B j`. -/
def Bq (j : Fin 4) : Fin 8 → ℚ := fun i => (B j i : ℚ)

/-- Standard `A₄` Cartan matrix. -/
def A4Cartan : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0;
     -1, 2, -1, 0;
     0, -1, 2, -1;
     0, 0, -1, 2]

export UniversalRelativityCert.Physics.E8LatticeCore (rA rC)

/-- Same-factor negative-control marker `mB01 = B 0 + B 1 = ![0, 0, 0, 0, 0, -2, 0, -2]`. -/
def mB01 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, -2, 0, -2]

/--
**Proved:** All simple roots `D j`, `B j`, the distributed markers `rA`, `rC`, and the
same-factor control marker `mB01` satisfy `isE8Root2`.

**Intuition:** Confirms every generator used in the distributed `A₄(D) ⊕ A₄(B)` construction is
a genuine root of `Φ(E₈)`.
-/
@[unconditional]
theorem simple_roots_are_e8 :
    (∀ j : Fin 4, isE8Root2 (D j)) ∧
    (∀ j : Fin 4, isE8Root2 (B j)) ∧
    isE8Root2 rA ∧
    isE8Root2 rC ∧
    isE8Root2 mB01 := by
  decide

/--
**Proved:** The chains `D` and `B` are mutually orthogonal (`∀ i j, ip4 (D i) (B j) = 0`),
both Cartan matrices equal `A4Cartan`, and `A4Cartan.det = 5`.

**Intuition:** Exhibits an exact distributed `A₄(D) ⊕ A₄(B)` sub-root-system inside `E₈`.
-/
@[unconditional]
theorem distributed_a4_a4_cartan_and_orthogonality :
    (∀ i j : Fin 4, ip4 (D i) (B j) = 0) ∧
    Matrix.of (fun i j : Fin 4 => ip4 (D i) (D j) / 4) = A4Cartan ∧
    Matrix.of (fun i j : Fin 4 => ip4 (B i) (B j) / 4) = A4Cartan ∧
    A4Cartan.det = 5 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · decide

/--
**Proved:** The distributed pair satisfies `rA = D 0 + D 1`, `rC = B 1 + B 2 + B 3`,
`ip4 rA rA = 8`, `ip4 rC rC = 8`, and `ip4 rA rC = 0`.

**Intuition:** `rA` and `rC` are orthogonal roots living in the two separate `A₄` factors,
providing the exact pair needed to generate a Klein-four square containing `E₈(+8)`.
-/
@[unconditional]
theorem distributed_pair_roots_inner_products :
    rA = D 0 + D 1 ∧
    rC = B 1 + B 2 + B 3 ∧
    ip4 rA rA = 8 ∧
    ip4 rC rC = 8 ∧
    ip4 rA rC = 0 := by
  refine ⟨by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide, by decide,
    by decide, by decide⟩

export UniversalRelativityCert.Physics.E8LatticeCore (signOf)

/--
**Proved:** For any `r, u, v : Fin 8 → ℤ` with `4 ∣ ip4 r u` and `4 ∣ ip4 r v`,
`signOf r (u + v) = signOf r u * signOf r v`.

**Intuition:** Integrality of `⟨r, ·⟩` on the `E₈` lattice makes `signOf r` automatically
multiplicative on all root sums `u + v`.
-/
@[unconditional]
theorem signOf_add_of_e8 (r u v : Fin 8 → ℤ) (hu : (4 : ℤ) ∣ ip4 r u) (hv : (4 : ℤ) ∣ ip4 r v) :
    signOf r (u + v) = signOf r u * signOf r v := by
  rcases hu with ⟨a, ha⟩
  rcases hv with ⟨b, hb⟩
  have hadd : ip4 r (u + v) = ip4 r u + ip4 r v := ip4_add_right r u v
  simp only [signOf, hadd, ha, hb]
  have h1 : (4 * a + 4 * b) / 4 = a + b := by omega
  have h2 : 4 * a / 4 = a := by omega
  have h3 : 4 * b / 4 = b := by omega
  rw [h1, h2, h3]
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2
  · have : (a + b) % 2 = 0 := by omega
    simp [ha2, hb2, this]
  · have : (a + b) % 2 = 1 := by omega
    simp [ha2, hb2, this]
  · have : (a + b) % 2 = 1 := by omega
    simp [ha2, hb2, this]
  · have : (a + b) % 2 = 0 := by omega
    simp [ha2, hb2, this]

open UniversalRelativityCert.Physics.E8LatticeCore
  (signOf_rC_d8 signOf_rA_d8 signOf_rC_half signOf_rA_half)

private theorem d8_klein_counts :
    (Finset.univ.filter fun x : D8Idx => signOf rA (d8Vec2 x) = 1 ∧ signOf rC (d8Vec2 x) = 1).card = 32 ∧
    (Finset.univ.filter fun x : D8Idx => signOf rA (d8Vec2 x) = 1 ∧ signOf rC (d8Vec2 x) = -1).card = 24 ∧
    (Finset.univ.filter fun x : D8Idx => signOf rA (d8Vec2 x) = -1 ∧ signOf rC (d8Vec2 x) = 1).card = 32 ∧
    (Finset.univ.filter fun x : D8Idx => signOf rA (d8Vec2 x) = -1 ∧ signOf rC (d8Vec2 x) = -1).card = 24 := by
  have hcnt : ∀ (sa sc : ℤ), (sa = 1 ∨ sa = -1) → (sc = 1 ∨ sc = -1) →
      (Finset.univ.filter fun x : D8Idx => signOf rA (d8Vec2 x) = sa ∧ signOf rC (d8Vec2 x) = sc).card =
      2 * (Finset.univ.filter fun p : { p : Fin 8 × Fin 8 // p.1 < p.2 } =>
        if sc = 1 then (p.1.1 = 3 || p.1.1 = 6) = (p.1.2 = 3 || p.1.2 = 6)
        else ¬ (p.1.1 = 3 || p.1.1 = 6) = (p.1.2 = 3 || p.1.2 = 6)).card := by
    intro sa sc hsa hsc
    rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum]
    change (∑ x : { p : Fin 8 × Fin 8 // p.1 < p.2 } × Bool × Bool, _) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [signOf_rA_d8, signOf_rC_d8, Fintype.sum_prod_type, Fintype.sum_bool]
    rcases hsa with rfl | rfl <;> rcases hsc with rfl | rfl <;>
      cases (p.1.1 = 1 || p.1.1 = 7) <;> cases (p.1.2 = 1 || p.1.2 = 7) <;>
      cases (p.1.1 = 3 || p.1.1 = 6) <;> cases (p.1.2 = 3 || p.1.2 = 6) <;> norm_num
  have hpos : (Finset.univ.filter fun p : { p : Fin 8 × Fin 8 // p.1 < p.2 } =>
      (p.1.1 = 3 || p.1.1 = 6) = (p.1.2 = 3 || p.1.2 = 6)).card = 16 := by decide
  have hneg : (Finset.univ.filter fun p : { p : Fin 8 × Fin 8 // p.1 < p.2 } =>
      ¬ ((p.1.1 = 3 || p.1.1 = 6) = (p.1.2 = 3 || p.1.2 = 6))).card = 12 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcnt 1 1 (Or.inl rfl) (Or.inl rfl)]; simp only [↓reduceIte, hpos]
  · rw [hcnt 1 (-1) (Or.inl rfl) (Or.inr rfl)]
    simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, hneg]
  · rw [hcnt (-1) 1 (Or.inr rfl) (Or.inl rfl)]; simp only [↓reduceIte, hpos]
  · rw [hcnt (-1) (-1) (Or.inr rfl) (Or.inr rfl)]
    simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, hneg]

private def rest4 (r : Fin 4 → Bool) : ℕ :=
  (if r 0 then 1 else 0) + (if r 1 then 1 else 0) + (if r 2 then 1 else 0) + (if r 3 then 1 else 0)

private def halfSplitEquiv : HalfIdx ≃ (Fin 4 → Bool) × Bool × Bool × Bool where
  toFun s := (fun i => match i with | 0 => s.1 0 | 1 => s.1 2 | 2 => s.1 4 | 3 => s.1 5,
    s.1 1, s.1 3, s.1 6)
  invFun t :=
    let r := t.1
    let b1 := t.2.1
    let b3 := t.2.2.1
    let b6 := t.2.2.2
    let p : ℕ := rest4 r + (if b1 then 1 else 0) + (if b3 then 1 else 0) + (if b6 then 1 else 0)
    let b7 : Bool := decide (p % 2 = 1)
    let s : Fin 8 → Bool
      | 0 => r 0 | 1 => b1 | 2 => r 1 | 3 => b3
      | 4 => r 2 | 5 => r 3 | 6 => b6 | 7 => b7
    ⟨s, by
      have hc : (Finset.univ.filter fun k : Fin 8 => s k = true).card =
          p + (if b7 then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_eight]
        simp only [s, p, rest4]
        omega
      rw [hc]
      by_cases h : p % 2 = 1
      · simp [b7, h]; omega
      · simp [b7, h]; omega⟩
  left_inv s := by
    apply Subtype.ext; funext k
    have hc : (Finset.univ.filter fun j : Fin 8 => s.1 j = true).card =
        rest4 (fun i => match i with | 0 => s.1 0 | 1 => s.1 2 | 2 => s.1 4 | 3 => s.1 5) +
        (if s.1 1 then 1 else 0) + (if s.1 3 then 1 else 0) + (if s.1 6 then 1 else 0) +
        (if s.1 7 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_eight]; simp only [rest4]; omega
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
      dsimp only
      cases h7 : s.1 7
      · rw [h7] at hev; rw [decide_eq_false_iff_not]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hev; omega
      · rw [h7] at hev; rw [decide_eq_true_iff]; simp only [↓reduceIte] at hev; omega
  right_inv t := by
    rcases t with ⟨r, b1, b3, b6⟩
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i <;> rfl

private theorem half_klein_counts :
    (Finset.univ.filter fun s : HalfIdx => signOf rA (halfVec2 s) = 1 ∧ signOf rC (halfVec2 s) = 1).card = 32 ∧
    (Finset.univ.filter fun s : HalfIdx => signOf rA (halfVec2 s) = 1 ∧ signOf rC (halfVec2 s) = -1).card = 40 ∧
    (Finset.univ.filter fun s : HalfIdx => signOf rA (halfVec2 s) = -1 ∧ signOf rC (halfVec2 s) = 1).card = 32 ∧
    (Finset.univ.filter fun s : HalfIdx => signOf rA (halfVec2 s) = -1 ∧ signOf rC (halfVec2 s) = -1).card = 24 := by
  let aOf : ℕ → Bool → Bool → Bool → ℤ := fun m b1 b3 b6 =>
    let p := m + (if b1 then 1 else 0) + (if b3 then 1 else 0) + (if b6 then 1 else 0)
    let b7 := decide (p % 2 = 1)
    let c := p + (if b7 then 1 else 0)
    if (c / 2 + (if b1 then 1 else 0) + (if b7 then 1 else 0)) % 2 = 1 then 1 else -1
  let cOf : Bool → Bool → ℤ := fun b3 b6 => if b3 = b6 then 1 else -1
  have htr : ∀ (sa sc : ℤ),
      (Finset.univ.filter fun s : HalfIdx => signOf rA (halfVec2 s) = sa ∧ signOf rC (halfVec2 s) = sc).card =
      ∑ r : Fin 4 → Bool, ∑ b1 : Bool, ∑ b3 : Bool, ∑ b6 : Bool,
        if aOf (rest4 r) b1 b3 b6 = sa ∧ cOf b3 b6 = sc then 1 else 0 := by
    intro sa sc
    rw [Finset.card_filter]
    symm
    calc (∑ r : Fin 4 → Bool, ∑ b1 : Bool, ∑ b3 : Bool, ∑ b6 : Bool,
            if aOf (rest4 r) b1 b3 b6 = sa ∧ cOf b3 b6 = sc then 1 else 0)
        = ∑ t : (Fin 4 → Bool) × Bool × Bool × Bool,
            if aOf (rest4 t.1) t.2.1 t.2.2.1 t.2.2.2 = sa ∧ cOf t.2.2.1 t.2.2.2 = sc then 1 else 0 := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ s : HalfIdx, if signOf rA (halfVec2 s) = sa ∧ signOf rC (halfVec2 s) = sc then 1 else 0 := by
            refine Fintype.sum_equiv halfSplitEquiv.symm _ _ fun t => ?_
            rcases t with ⟨r, b1, b3, b6⟩
            let p := rest4 r + (if b1 then 1 else 0) + (if b3 then 1 else 0) + (if b6 then 1 else 0)
            let b7 := decide (p % 2 = 1)
            have hc : (Finset.univ.filter fun k : Fin 8 => (halfSplitEquiv.symm (r, b1, b3, b6)).1 k = true).card =
                p + (if b7 then 1 else 0) := by
              rw [Finset.card_filter, Fin.sum_univ_eight]
              change (if r 0 then 1 else 0) + (if b1 then 1 else 0) + (if r 1 then 1 else 0) +
                (if b3 then 1 else 0) + (if r 2 then 1 else 0) + (if r 3 then 1 else 0) +
                (if b6 then 1 else 0) + (if b7 then 1 else 0) = p + (if b7 then 1 else 0)
              dsimp only [p, rest4]
              omega
            rw [signOf_rA_half, signOf_rC_half, hc]
            rfl
  have hwt : ∀ (f : ℕ → ℕ),
      (∑ r : Fin 4 → Bool, f (rest4 r)) =
      f 0 + 4 * f 1 + 6 * f 2 + 4 * f 3 + f 4 := by
    intro f
    have hsplit : (∑ r : Fin 4 → Bool, f (rest4 r)) =
        ∑ m : Fin 5, (Finset.univ.filter fun r : Fin 4 → Bool => rest4 r = m.val).card * f m.val := by
      have : ∀ r : Fin 4 → Bool, rest4 r < 5 := fun r => by
        simp only [rest4]; cases r 0 <;> cases r 1 <;> cases r 2 <;> cases r 3 <;> norm_num
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin 4 → Bool => (⟨rest4 r, this r⟩ : Fin 5))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hcongr : (∑ r ∈ Finset.univ.filter (fun r => (⟨rest4 r, this r⟩ : Fin 5) = m), f (rest4 r)) =
          ∑ r ∈ Finset.univ.filter (fun r => rest4 r = m.val), f m.val := by
        refine Finset.sum_congr ?_ fun r hr => by rw [(Finset.mem_filter.mp hr).2]
        ext r; simp [Fin.ext_iff]
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    rw [hsplit, Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
    have h0 : (Finset.univ.filter fun r : Fin 4 → Bool => rest4 r = 0).card = 1 := by decide
    have h1 : (Finset.univ.filter fun r : Fin 4 → Bool => rest4 r = 1).card = 4 := by decide
    have h2 : (Finset.univ.filter fun r : Fin 4 → Bool => rest4 r = 2).card = 6 := by decide
    have h3 : (Finset.univ.filter fun r : Fin 4 → Bool => rest4 r = 3).card = 4 := by decide
    have h4 : (Finset.univ.filter fun r : Fin 4 → Bool => rest4 r = 4).card = 1 := by decide
    rw [h0, h1, h2, h3, h4]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htr 1 1]; rw [hwt (fun m => ∑ b1 : Bool, ∑ b3 : Bool, ∑ b6 : Bool,
      if aOf m b1 b3 b6 = 1 ∧ cOf b3 b6 = 1 then 1 else 0)]; decide
  · rw [htr 1 (-1)]; rw [hwt (fun m => ∑ b1 : Bool, ∑ b3 : Bool, ∑ b6 : Bool,
      if aOf m b1 b3 b6 = 1 ∧ cOf b3 b6 = -1 then 1 else 0)]; decide
  · rw [htr (-1) 1]; rw [hwt (fun m => ∑ b1 : Bool, ∑ b3 : Bool, ∑ b6 : Bool,
      if aOf m b1 b3 b6 = -1 ∧ cOf b3 b6 = 1 then 1 else 0)]; decide
  · rw [htr (-1) (-1)]; rw [hwt (fun m => ∑ b1 : Bool, ∑ b3 : Bool, ∑ b6 : Bool,
      if aOf m b1 b3 b6 = -1 ∧ cOf b3 b6 = -1 then 1 else 0)]; decide

/--
**Proved:** For the distributed orthogonal pair `(rA, rC)` inside `A₄(D) ⊕ A₄(B)`, the `240`
roots of `E₈` split into the exact joint eigenspace census
`64 (+,+) + 64 (+,-) + 64 (-,+) + 48 (-,-) = 240`. Including the `8` Cartan directions
(fixed by both involutions), the `248`-dimensional adjoint splits as `72 + 64 + 64 + 48 = 248`,
with Killing signatures `(-248, -24, -24, +8)`.

**Intuition:** Reproduces the full Klein-four real-form square containing both `E₈(-24)` and the
split real form `E₈(+8)` from the distributed `A₄(D) ⊕ A₄(B)` root pair.
-/
@[unconditional]
theorem klein_four_real_form_square_census :
    let nPP := (Finset.univ.filter fun α : E8RootIdx => signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = 1).card
    let nPM := (Finset.univ.filter fun α : E8RootIdx => signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = -1).card
    let nMP := (Finset.univ.filter fun α : E8RootIdx => signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = 1).card
    let nMM := (Finset.univ.filter fun α : E8RootIdx => signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = -1).card
    nPP = 64 ∧ nPM = 64 ∧ nMP = 64 ∧ nMM = 48 ∧
    (nPP + 8) + nPM + nMP + nMM = 248 ∧
    (0 : ℤ) - ((nPP + 8) + nPM + nMP + nMM) = -248 ∧
    ((nMP + nMM : ℤ) - ((nPP + 8) + nPM)) = -24 ∧
    ((nPM + nMM : ℤ) - ((nPP + 8) + nMP)) = -24 ∧
    ((nPM + nMP : ℤ) - ((nPP + 8) + nMM)) = 8 := by
  have hsum : ∀ (sa sc : ℤ),
      (Finset.univ.filter fun α : E8RootIdx => signOf rA (rootVec2 α) = sa ∧ signOf rC (rootVec2 α) = sc).card =
      (Finset.univ.filter fun x : D8Idx => signOf rA (d8Vec2 x) = sa ∧ signOf rC (d8Vec2 x) = sc).card +
      (Finset.univ.filter fun s : HalfIdx => signOf rA (halfVec2 s) = sa ∧ signOf rC (halfVec2 s) = sc).card := by
    intro sa sc
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_sum_type _
  obtain ⟨dPP, dPM, dMP, dMM⟩ := d8_klein_counts
  obtain ⟨hPP, hPM, hMP, hMM⟩ := half_klein_counts
  dsimp only
  rw [hsum 1 1, hsum 1 (-1), hsum (-1) 1, hsum (-1) (-1),
    dPP, dPM, dMP, dMM, hPP, hPM, hMP, hMM]
  decide

/-! ## Section 2: Spectator `5`-Cycle `V` & Exact `240 → 20 → 8 + 4 = 12` Reduction -/

/-- Weyl reflection along a `2×`-scaled `E₈` root `r` (exact on vectors with `4 ∣ ip4 r v`). -/
def refl2 (r v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  fun i => v i - (ip4 r v / 4) * r i

export UniversalRelativityCert.Physics.E8LatticeCore (reflMat)

/-- Spectator Coxeter `5`-cycle on integer vectors: `s_{D₀} ∘ s_{D₁} ∘ s_{D₂} ∘ s_{D₃}`. -/
def Vvec (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  refl2 (D 0) (refl2 (D 1) (refl2 (D 2) (refl2 (D 3) v)))

/-- Rational matrix of the spectator Coxeter `5`-cycle `V = s_{D₀} s_{D₁} s_{D₂} s_{D₃}`. -/
def VM : Matrix (Fin 8) (Fin 8) ℚ :=
  reflMat (D 0) * reflMat (D 1) * reflMat (D 2) * reflMat (D 3)

/-- Rational embedding of `rC`. -/
def rCq : Fin 8 → ℚ := fun i => (rC i : ℚ)

/-- Change-of-basis matrix with columns `(Dq 0, Dq 1, Dq 2, Dq 3, Bq 0, Bq 1, Bq 2, Bq 3)`. -/
def DBMat : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun i j => if h : j.val < 4 then Dq ⟨j.val, h⟩ i else Bq ⟨j.val - 4, by omega⟩ i

/-- The `4 × 4` Coxeter companion matrix describing `VM` in the basis `(Dq 0, Dq 1, Dq 2, Dq 3)`. -/
def VM_D : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 0, -1;
     1, 0, 0, -1;
     0, 1, 0, -1;
     0, 0, 1, -1]

/-- Block-diagonal matrix `diag(VM_D, I₄)` representing `VM` in the `(D, B)` basis. -/
def VM_DB : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun i j =>
    if hi : i.val < 4 then
      if hj : j.val < 4 then VM_D ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0

private theorem reflMat_mulVec_int (r v : Fin 8 → ℤ) (hdvd : (4 : ℤ) ∣ ip4 r v) :
    (reflMat r).mulVec (fun i => (v i : ℚ)) = fun i => ((refl2 r v i : ℤ) : ℚ) := by
  rcases hdvd with ⟨q, hq⟩
  have hsum : ∑ j : Fin 8, (r j : ℚ) * (v j : ℚ) = 4 * (q : ℚ) := by
    have : (∑ j : Fin 8, r j * v j : ℤ) = 4 * q := hq
    exact_mod_cast this
  funext i
  simp only [Matrix.mulVec, dotProduct, reflMat, Matrix.of_apply, refl2]
  have hpt : ∀ j : Fin 8,
      ((if i = j then (1 : ℚ) else 0) - (r i : ℚ) * (r j : ℚ) / 4) * (v j : ℚ) =
      (if i = j then (v j : ℚ) else 0) - ((r i : ℚ) / 4) * ((r j : ℚ) * (v j : ℚ)) := by
    intro j; split_ifs <;> ring
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, hsum]
  have hdiv : ip4 r v / 4 = q := by omega
  rw [hdiv]
  push_cast
  ring

private theorem reflMat_orthogonal (r : Fin 8 → ℤ) (hr : ip4 r r = 8) :
    (reflMat r)ᵀ * reflMat r = 1 := by
  have hdot : ∑ k : Fin 8, (r k : ℚ) * (r k : ℚ) = 8 := by
    have : (∑ k : Fin 8, r k * r k : ℤ) = 8 := hr
    exact_mod_cast this
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, reflMat, Matrix.of_apply, Matrix.one_apply]
  have hexp : ∀ k : Fin 8,
      ((if k = i then (1 : ℚ) else 0) - (r k : ℚ) * (r i : ℚ) / 4) *
      ((if k = j then (1 : ℚ) else 0) - (r k : ℚ) * (r j : ℚ) / 4) =
      (if k = i then (if k = j then (1 : ℚ) else 0) else 0) -
      (if k = i then (r i : ℚ) * (r j : ℚ) / 4 else 0) -
      (if k = j then (r i : ℚ) * (r j : ℚ) / 4 else 0) +
      (r i : ℚ) * (r j : ℚ) / 16 * ((r k : ℚ) * (r k : ℚ)) := by
    intro k
    by_cases hki : k = i <;> by_cases hkj : k = j
    · subst hki; subst hkj; simp; ring
    · subst hki; simp [hkj]; ring
    · subst hkj; simp [hki]; ring
    · simp [hki, hkj]; ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hdot]
  ring

private theorem VM_orthogonal : VMᵀ * VM = 1 := by
  have h0 : (reflMat (D 0))ᵀ * reflMat (D 0) = 1 := reflMat_orthogonal (D 0) (by decide)
  have h1 : (reflMat (D 1))ᵀ * reflMat (D 1) = 1 := reflMat_orthogonal (D 1) (by decide)
  have h2 : (reflMat (D 2))ᵀ * reflMat (D 2) = 1 := reflMat_orthogonal (D 2) (by decide)
  have h3 : (reflMat (D 3))ᵀ * reflMat (D 3) = 1 := reflMat_orthogonal (D 3) (by decide)
  calc VMᵀ * VM
      = (reflMat (D 3))ᵀ * (reflMat (D 2))ᵀ * (reflMat (D 1))ᵀ * ((reflMat (D 0))ᵀ * reflMat (D 0)) *
        reflMat (D 1) * reflMat (D 2) * reflMat (D 3) := by
          simp only [VM, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (reflMat (D 3))ᵀ * (reflMat (D 2))ᵀ * ((reflMat (D 1))ᵀ * reflMat (D 1)) *
        reflMat (D 2) * reflMat (D 3) := by rw [h0, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (reflMat (D 3))ᵀ * ((reflMat (D 2))ᵀ * reflMat (D 2)) * reflMat (D 3) := by
          rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (reflMat (D 3))ᵀ * reflMat (D 3) := by rw [h2, Matrix.mul_one]
    _ = 1 := h3

private theorem Vvec_on_D :
    Vvec (D 0) = D 1 ∧
    Vvec (D 1) = D 2 ∧
    Vvec (D 2) = D 3 ∧
    Vvec (D 3) = -(D 0 + D 1 + D 2 + D 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (funext i; fin_cases i <;> decide)

private theorem Vvec_on_B (j : Fin 4) : Vvec (B j) = B j := by
  fin_cases j <;> (funext i; fin_cases i <;> decide)

private theorem VM_mulVec_int (v : Fin 8 → ℤ)
    (h3 : (4 : ℤ) ∣ ip4 (D 3) v)
    (h2 : (4 : ℤ) ∣ ip4 (D 2) (refl2 (D 3) v))
    (h1 : (4 : ℤ) ∣ ip4 (D 1) (refl2 (D 2) (refl2 (D 3) v)))
    (h0 : (4 : ℤ) ∣ ip4 (D 0) (refl2 (D 1) (refl2 (D 2) (refl2 (D 3) v)))) :
    VM.mulVec (fun i => (v i : ℚ)) = fun i => ((Vvec v i : ℤ) : ℚ) := by
  simp only [VM, Vvec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [reflMat_mulVec_int (D 3) v h3,
      reflMat_mulVec_int (D 2) _ h2,
      reflMat_mulVec_int (D 1) _ h1,
      reflMat_mulVec_int (D 0) _ h0]

private theorem VM_mulVec_D :
    VM.mulVec (Dq 0) = Dq 1 ∧
    VM.mulVec (Dq 1) = Dq 2 ∧
    VM.mulVec (Dq 2) = Dq 3 ∧
    VM.mulVec (Dq 3) = -(Dq 0 + Dq 1 + Dq 2 + Dq 3) := by
  obtain ⟨h0, h1, h2, h3⟩ := Vvec_on_D
  refine ⟨?_, ?_, ?_, ?_⟩
  · change VM.mulVec (fun i => (D 0 i : ℚ)) = _
    rw [VM_mulVec_int (D 0) (by decide) (by decide) (by decide) (by decide), h0]; rfl
  · change VM.mulVec (fun i => (D 1 i : ℚ)) = _
    rw [VM_mulVec_int (D 1) (by decide) (by decide) (by decide) (by decide), h1]; rfl
  · change VM.mulVec (fun i => (D 2 i : ℚ)) = _
    rw [VM_mulVec_int (D 2) (by decide) (by decide) (by decide) (by decide), h2]; rfl
  · change VM.mulVec (fun i => (D 3 i : ℚ)) = _
    rw [VM_mulVec_int (D 3) (by decide) (by decide) (by decide) (by decide), h3]
    funext i; simp only [Dq, Pi.neg_apply, Pi.add_apply]; push_cast; rfl

private theorem VM_mulVec_B (j : Fin 4) : VM.mulVec (Bq j) = Bq j := by
  change VM.mulVec (fun i => (B j i : ℚ)) = _
  rw [VM_mulVec_int (B j) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide), Vvec_on_B j]
  rfl

private theorem VM_mul_DBMat : VM * DBMat = DBMat * VM_DB := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := VM_mulVec_D
  have hcol : ∀ j : Fin 8, VM.mulVec (fun i => DBMat i j) = (DBMat * VM_DB).transpose j := by
    intro j
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, VM_DB,
      Matrix.of_apply]
    have hL : ∑ k : Fin 8, VM i k * DBMat k j = VM.mulVec (fun k => DBMat k j) i := rfl
    rw [hL]
    fin_cases j
    · change VM.mulVec (Dq 0) i = _
      rw [hd0]; simp [DBMat, VM_D, Fin.sum_univ_eight]
    · change VM.mulVec (Dq 1) i = _
      rw [hd1]; simp [DBMat, VM_D, Fin.sum_univ_eight]
    · change VM.mulVec (Dq 2) i = _
      rw [hd2]; simp [DBMat, VM_D, Fin.sum_univ_eight]
    · change VM.mulVec (Dq 3) i = _
      rw [hd3]; simp [DBMat, VM_D, Fin.sum_univ_eight, Dq]; ring
    · change VM.mulVec (Bq 0) i = _
      rw [VM_mulVec_B 0]; simp [DBMat, Fin.sum_univ_eight]
    · change VM.mulVec (Bq 1) i = _
      rw [VM_mulVec_B 1]; simp [DBMat, Fin.sum_univ_eight]
    · change VM.mulVec (Bq 2) i = _
      rw [VM_mulVec_B 2]; simp [DBMat, Fin.sum_univ_eight]
    · change VM.mulVec (Bq 3) i = _
      rw [VM_mulVec_B 3]; simp [DBMat, Fin.sum_univ_eight]
  ext i j
  have := congrFun (hcol j) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this

private def sum4Equiv : Fin 4 ⊕ Fin 4 ≃ Fin 8 where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr j => ⟨j.val + 4, by omega⟩
  invFun k := if h : k.val < 4 then .inl ⟨k.val, h⟩ else .inr ⟨k.val - 4, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr j => simp [show ¬ (j.val + 4 < 4) by omega]
  right_inv k := by
    by_cases h : k.val < 4
    · simp [h]
    · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega

private theorem DBMat_det_ne_zero : DBMat.det ≠ 0 := by
  let A4Q : Matrix (Fin 4) (Fin 4) ℚ := (4 : ℚ) • A4Cartan.map (Int.cast : ℤ → ℚ)
  let G : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ := Matrix.fromBlocks A4Q 0 0 A4Q
  have hgram : Matrix.reindex sum4Equiv.symm sum4Equiv.symm (DBMatᵀ * DBMat) = G := by
    ext i j
    cases i with
    | inl i => cases j with
      | inl j => fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, DBMat, Dq, Bq, D, B, G, A4Q, A4Cartan,
            Fin.sum_univ_eight, Matrix.reindex_apply, Matrix.submatrix_apply, sum4Equiv] <;> norm_num
      | inr j => fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, DBMat, Dq, Bq, D, B, G, A4Q, A4Cartan,
            Fin.sum_univ_eight, Matrix.reindex_apply, Matrix.submatrix_apply, sum4Equiv]
    | inr i => cases j with
      | inl j => fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, DBMat, Dq, Bq, D, B, G, A4Q, A4Cartan,
            Fin.sum_univ_eight, Matrix.reindex_apply, Matrix.submatrix_apply, sum4Equiv]
      | inr j => fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, DBMat, Dq, Bq, D, B, G, A4Q, A4Cartan,
            Fin.sum_univ_eight, Matrix.reindex_apply, Matrix.submatrix_apply, sum4Equiv] <;> norm_num
  have hdetA : (A4Cartan.map (Int.cast : ℤ → ℚ)).det = 5 := by
    have hZ : A4Cartan.det = 5 := by decide
    have hcast : (A4Cartan.map (Int.cast : ℤ → ℚ)).det = (A4Cartan.det : ℚ) := by
      exact (Int.castRingHom ℚ).map_det A4Cartan |>.symm
    rw [hcast, hZ]; norm_num
  have hdetG : G.det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₂, show A4Q.det = (4 : ℚ) ^ 4 * 5 by
      simp only [A4Q, Matrix.det_smul, Fintype.card_fin, hdetA]]
    norm_num
  have hdetSq : DBMat.det * DBMat.det ≠ 0 := by
    have : (DBMatᵀ * DBMat).det = DBMat.det * DBMat.det := by
      rw [Matrix.det_mul, Matrix.det_transpose]
    rw [← this, ← Matrix.det_reindex_self sum4Equiv.symm (DBMatᵀ * DBMat), hgram]
    exact hdetG
  intro h0
  apply hdetSq
  simp [h0]

private theorem VM_DB_pow_five : VM_DB ^ 5 = 1 := by
  have hpow : VM_D ^ 5 = 1 := by
    have hsq : VM_D ^ 2 = !![0, 0, -1, 1; 0, 0, -1, 0; 1, 0, -1, 0; 0, 1, -1, 0] := by
      rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [VM_D, Matrix.mul_apply, Fin.sum_univ_four]
    have h4 : VM_D ^ 4 = !![-1, 1, 0, 0; -1, 0, 1, 0; -1, 0, 0, 1; -1, 0, 0, 0] := by
      have : VM_D ^ 4 = VM_D ^ 2 * VM_D ^ 2 := by rw [← pow_add]
      rw [this, hsq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
    have h5 : VM_D ^ 5 = VM_D ^ 4 * VM_D := by rw [← pow_succ]
    rw [h5, h4]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [VM_D, Matrix.mul_apply, Fin.sum_univ_four]
  have hblk : ∀ (n : ℕ), VM_DB ^ n = Matrix.of fun i j =>
      if hi : i.val < 4 then
        if hj : j.val < 4 then (VM_D ^ n) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if i = j then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      ext i j; simp only [pow_zero, Matrix.one_apply, Matrix.of_apply]
      by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4 <;> simp [hi, hj, Fin.ext_iff]
      omega
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      simp only [Matrix.mul_apply, VM_DB, Matrix.of_apply, pow_succ]
      by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
      · simp only [hi, hj, ↓reduceDIte, Fin.sum_univ_eight]
        norm_num
        simp [Fin.sum_univ_four]
      · simp only [hi, hj, ↓reduceDIte, Fin.sum_univ_eight]
        fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
      · simp only [hi, hj, ↓reduceDIte, Fin.sum_univ_eight]
        fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
      · simp only [hi, hj, ↓reduceDIte, Fin.sum_univ_eight]
        fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
  rw [hblk 5, hpow]
  ext i j
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4 <;> simp [hi, hj, Fin.ext_iff]
  omega

private theorem VM_DB_det : VM_DB.det = 1 := by
  let B4 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ := Matrix.fromBlocks VM_D 0 0 1
  have hre : Matrix.reindex sum4Equiv.symm sum4Equiv.symm VM_DB = B4 := by
    ext i j
    cases i with
    | inl i => cases j with
      | inl j => fin_cases i <;> fin_cases j <;>
          simp [VM_DB, B4, VM_D, Matrix.reindex_apply, Matrix.submatrix_apply, sum4Equiv]
      | inr j => fin_cases i <;> fin_cases j <;>
          simp [VM_DB, B4, VM_D, Matrix.reindex_apply, Matrix.submatrix_apply, sum4Equiv]
    | inr i => cases j with
      | inl j => fin_cases i <;> fin_cases j <;>
          simp [VM_DB, B4, VM_D, Matrix.reindex_apply, Matrix.submatrix_apply, sum4Equiv]
      | inr j => fin_cases i <;> fin_cases j <;>
          simp [VM_DB, B4, VM_D, Matrix.reindex_apply, Matrix.submatrix_apply, sum4Equiv]
  rw [← Matrix.det_reindex_self sum4Equiv.symm VM_DB, hre, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one]
  let MZ : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 1, 0, 0, -1; 0, 1, 0, -1; 0, 0, 1, -1]
  have hmap : VM_D = MZ.map (Int.cast : ℤ → ℚ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [VM_D, MZ]
  have hZ : MZ.det = 1 := by decide
  rw [hmap]
  have hcast : (MZ.map (Int.cast : ℤ → ℚ)).det = (MZ.det : ℚ) :=
    ((Int.castRingHom ℚ).map_det MZ).symm
  rw [hcast, hZ]; norm_num

/--
**Proved:** The spectator Coxeter matrix `VM = reflMat (D 0) * reflMat (D 1) * reflMat (D 2) * reflMat (D 3)`
satisfies `VM ^ 5 = 1`, `VM ≠ 1`, `VM.det = 1`, `VMᵀ * VM = 1`, fixes every `Bq j` pointwise,
and fixes `rCq`.

**Intuition:** `V` is an orientation-preserving orthogonal `5`-cycle acting strictly on the
`A₄(D)` spectator factor while leaving the entire `A₄(B)` subspace (including `rC`) pointwise fixed.
-/
@[unconditional]
theorem spectator_V_properties :
    VM ^ 5 = 1 ∧
    VM ≠ 1 ∧
    VM.det = 1 ∧
    VMᵀ * VM = 1 ∧
    (∀ j : Fin 4, VM.mulVec (Bq j) = Bq j) ∧
    VM.mulVec rCq = rCq := by
  have hunit : IsUnit DBMat.det := isUnit_iff_ne_zero.mpr DBMat_det_ne_zero
  have hsim : VM * DBMat = DBMat * VM_DB := VM_mul_DBMat
  have hconj : VM = DBMat * VM_DB * DBMat⁻¹ := by
    calc VM = VM * (DBMat * DBMat⁻¹) := by rw [Matrix.mul_nonsing_inv DBMat hunit, Matrix.mul_one]
      _ = (VM * DBMat) * DBMat⁻¹ := by rw [Matrix.mul_assoc]
      _ = DBMat * VM_DB * DBMat⁻¹ := by rw [hsim]
  have hpow5 : VM ^ 5 = 1 := by
    have hpow : ∀ n : ℕ, VM ^ n * DBMat = DBMat * VM_DB ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc VM ^ (n + 1) * DBMat = VM ^ n * (VM * DBMat) := by rw [pow_succ, Matrix.mul_assoc]
          _ = VM ^ n * (DBMat * VM_DB) := by rw [hsim]
          _ = (VM ^ n * DBMat) * VM_DB := by rw [Matrix.mul_assoc]
          _ = DBMat * VM_DB ^ n * VM_DB := by rw [ih]
          _ = DBMat * VM_DB ^ (n + 1) := by rw [Matrix.mul_assoc, ← pow_succ]
    calc VM ^ 5 = VM ^ 5 * (DBMat * DBMat⁻¹) := by rw [Matrix.mul_nonsing_inv DBMat hunit, Matrix.mul_one]
      _ = (VM ^ 5 * DBMat) * DBMat⁻¹ := by rw [Matrix.mul_assoc]
      _ = (DBMat * VM_DB ^ 5) * DBMat⁻¹ := by rw [hpow 5]
      _ = DBMat * DBMat⁻¹ := by rw [VM_DB_pow_five, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv DBMat hunit
  have hne : VM ≠ 1 := by
    intro h1
    have hd0 := VM_mulVec_D.1
    rw [h1, Matrix.one_mulVec] at hd0
    have := congrFun hd0 0
    simp [Dq, D] at this; norm_num at this
  have hdet : VM.det = 1 := by
    rw [hconj, Matrix.det_mul, Matrix.det_mul, VM_DB_det, mul_one]
    have hinv : DBMat⁻¹.det = DBMat.det⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    rw [hinv, mul_inv_cancel₀ DBMat_det_ne_zero]
  have hrC : VM.mulVec rCq = rCq := by
    have hdef : rCq = Bq 1 + Bq 2 + Bq 3 := by
      funext i; fin_cases i <;> simp [rCq, Bq, rC, B]
    rw [hdef, Matrix.mulVec_add, Matrix.mulVec_add, VM_mulVec_B 1, VM_mulVec_B 2, VM_mulVec_B 3]
  exact ⟨hpow5, hne, hdet, VM_orthogonal, VM_mulVec_B, hrC⟩

/--
**Proved:** The fixed-point subspace `LinearMap.ker (VM.mulVecLin - LinearMap.id)` equals
`Submodule.span ℚ (Set.range Bq)` and has dimension `4`.

**Intuition:** The spectator `5`-cycle `V` has no spurious fixed directions beyond `span(B)`.
-/
@[unconditional]
theorem spectator_V_fixed_subspace :
    LinearMap.ker (VM.mulVecLin - LinearMap.id) = Submodule.span ℚ (Set.range Bq) ∧
    Module.finrank ℚ (LinearMap.ker (VM.mulVecLin - LinearMap.id)) = 4 := by
  have hunit : IsUnit DBMat.det := isUnit_iff_ne_zero.mpr DBMat_det_ne_zero
  have hker : LinearMap.ker (VM.mulVecLin - LinearMap.id) = Submodule.span ℚ (Set.range Bq) := by
    ext v
    constructor
    · intro hv
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
        LinearMap.id_apply, sub_eq_zero] at hv
      obtain ⟨c, hv_eq⟩ : ∃ c : Fin 8 → ℚ, v = DBMat.mulVec c :=
        ⟨DBMat⁻¹.mulVec v, by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv DBMat hunit, Matrix.one_mulVec]⟩
      have hfix : (VM_DB - 1).mulVec c = 0 := by
        have h1 : DBMat.mulVec (VM_DB.mulVec c) = DBMat.mulVec c := by
          calc DBMat.mulVec (VM_DB.mulVec c)
              = (DBMat * VM_DB).mulVec c := Matrix.mulVec_mulVec c DBMat VM_DB
            _ = (VM * DBMat).mulVec c := by rw [← VM_mul_DBMat]
            _ = VM.mulVec (DBMat.mulVec c) := (Matrix.mulVec_mulVec c VM DBMat).symm
            _ = DBMat.mulVec c := by rw [← hv_eq, hv]
        have h2 : VM_DB.mulVec c = c := by
          have := congrArg (DBMat⁻¹.mulVec) h1
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul DBMat hunit,
            Matrix.one_mul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul DBMat hunit,
            Matrix.one_mulVec] at this
          exact this
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, h2, sub_self]
      have hc0 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 := by
        have e0 := congrFun hfix 0
        have e1 := congrFun hfix 1
        have e2 := congrFun hfix 2
        have e3 := congrFun hfix 3
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, VM_DB,
          Matrix.of_apply, VM_D, Fin.sum_univ_eight, Pi.zero_apply] at e0 e1 e2 e3
        norm_num at e0 e1 e2 e3
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hv_span : v = c 4 • Bq 0 + c 5 • Bq 1 + c 6 • Bq 2 + c 7 • Bq 3 := by
        rw [hv_eq]
        funext i
        simp only [Matrix.mulVec, dotProduct, DBMat, Matrix.of_apply, Fin.sum_univ_eight,
          hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        norm_num; ring
      rw [hv_span]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · intro hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply,
          LinearMap.id_apply, sub_eq_zero]
        exact VM_mulVec_B j
      · exact LinearMap.map_zero _
      · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
      · intro a x _ hx; exact Submodule.smul_mem _ a hx
  have hli : LinearIndependent ℚ Bq := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let w : Fin 8 → ℚ := fun k => if h : k.val ≥ 4 then g ⟨k.val - 4, by omega⟩ else 0
    have hmw : DBMat.mulVec w = 0 := by
      funext i
      have hi := congrFun hg i
      simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Matrix.mulVec, dotProduct, DBMat, Matrix.of_apply, w, Fin.sum_univ_eight,
        Pi.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      linarith
    have hw0 : w = 0 := by
      have := congrArg DBMat⁻¹.mulVec hmw
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul DBMat hunit, Matrix.one_mulVec] using this
    intro j
    have := congrFun hw0 ⟨j.val + 4, by omega⟩
    simpa [w] using this
  refine ⟨hker, ?_⟩
  rw [hker, finrank_span_eq_card hli, Fintype.card_fin]

/-- The `5`-orbit of `rA` under `Vvec`. -/
def rAOrb : Fin 5 → (Fin 8 → ℤ)
  | 0 => ![-1, 1, -1, -1, -1, -1, -1, 1]
  | 1 => ![-2, 0, 2, 0, 0, 0, 0, 0]
  | 2 => ![2, 0, 2, 0, 0, 0, 0, 0]
  | 3 => ![1, 1, -1, 1, 1, 1, 1, -1]
  | 4 => ![0, -2, -2, 0, 0, 0, 0, 0]

/--
**Proved:** The `5` vectors `rAOrb k` form the exact `V`-orbit of `rA` (`rAOrb 0 = rA`,
`Vvec (rAOrb k) = rAOrb (k + 1)`), all `5` are `E₈` roots, and all `5` are orthogonal to every `B j`.

**Intuition:** Confirms `rAOrb` is a closed `5`-element orbit of `E₈` roots living entirely in
the spectator `A₄(D)` factor.
-/
@[unconditional]
theorem rA_orbit_properties :
    rAOrb 0 = rA ∧
    (∀ k : Fin 5, isE8Root2 (rAOrb k)) ∧
    (∀ k : Fin 5, ∀ j : Fin 4, ip4 (rAOrb k) (B j) = 0) ∧
    (∀ k : Fin 5, Vvec (rAOrb k) = rAOrb (k + 1)) := by
  refine ⟨rfl, by decide, by decide, ?_⟩
  intro k; fin_cases k <;> (funext i; fin_cases i <;> decide)

/-- Explicit `20`-element list of all roots of `A₄(B)` (`±(B_a + ... + B_b)` for `0 ≤ a ≤ b ≤ 3`). -/
def a4BList : List (Fin 8 → ℤ) :=
  [ B 0, -(B 0),
    B 1, -(B 1),
    B 2, -(B 2),
    B 3, -(B 3),
    B 0 + B 1, -(B 0 + B 1),
    B 1 + B 2, -(B 1 + B 2),
    B 2 + B 3, -(B 2 + B 3),
    B 0 + B 1 + B 2, -(B 0 + B 1 + B 2),
    B 1 + B 2 + B 3, -(B 1 + B 2 + B 3),
    B 0 + B 1 + B 2 + B 3, -(B 0 + B 1 + B 2 + B 3) ]

/-- Predicate characterizing membership in the `20`-root `A₄(B)` subsystem. -/
def isA4BRoot (v : Fin 8 → ℤ) : Prop := v ∈ a4BList

instance : DecidablePred isA4BRoot := fun v => inferInstanceAs (Decidable (v ∈ a4BList))

/-- Explicit `6`-root `A₂` colour subsystem inside `A₄(B)` (positive prime pairs `(2,5), (5,7), (2,7)`). -/
def colourList : List (Fin 8 → ℤ) :=
  [ B 0 + B 1, -(B 0 + B 1),
    B 2, -(B 2),
    B 0 + B 1 + B 2, -(B 0 + B 1 + B 2) ]

/-- Explicit `2`-root `A₁` weak subsystem inside `A₄(B)` (positive prime pair `(3,11)`). -/
def weakList : List (Fin 8 → ℤ) :=
  [ rC, -rC ]

/-- Explicit `8`-root `g12` subsystem (`colourList ++ weakList`). -/
def g12List : List (Fin 8 → ℤ) := colourList ++ weakList

/-- Membership in `colourRoots6`. -/
def inColour (v : Fin 8 → ℤ) : Prop := v ∈ colourList
/-- Membership in `weakRoots2`. -/
def inWeak (v : Fin 8 → ℤ) : Prop := v ∈ weakList
/-- Membership in `g12Roots8`. -/
def inG12 (v : Fin 8 → ℤ) : Prop := v ∈ g12List

instance : DecidablePred inColour := fun v => inferInstanceAs (Decidable (v ∈ colourList))
instance : DecidablePred inWeak := fun v => inferInstanceAs (Decidable (v ∈ weakList))
instance : DecidablePred inG12 := fun v => inferInstanceAs (Decidable (v ∈ g12List))

private theorem rAOrb_in_D :
    rAOrb 0 = D 0 + D 1 ∧
    rAOrb 1 = D 1 + D 2 ∧
    rAOrb 2 = D 2 + D 3 ∧
    rAOrb 3 = -(D 0 + D 1 + D 2) ∧
    rAOrb 4 = -(D 1 + D 2 + D 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (funext i; fin_cases i <;> decide)

private theorem isE8Root2_orth_D_iff_isA4BRoot (v : Fin 8 → ℤ) (hv : isE8Root2 v) :
    (∀ j : Fin 4, ip4 (D j) v = 0) ↔ isA4BRoot v := by
  constructor
  · intro horth
    have h0 := horth 0
    have h1 := horth 1
    have h2 := horth 2
    have h3 := horth 3
    simp only [ip4, D, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 h3
    have hv0 : v 0 = 0 := by omega
    have hv1 : v 1 = 0 := by omega
    have hv2 : v 2 = 0 := by omega
    obtain ⟨α, rfl⟩ := hv
    cases α with
    | inr s =>
      simp only [rootVec2, Sum.elim_inr, halfVec2] at hv0
      split_ifs at hv0; omega
    | inl x =>
      rcases x with ⟨⟨⟨i, j⟩, hij⟩, si, sj⟩
      have hi3 : 3 ≤ i.val := by
        by_contra hlt
        have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
        rcases hi012 with rfl | rfl | rfl
        · simp [rootVec2, d8Vec2] at hv0; cases si <;> norm_num at hv0
        · simp [rootVec2, d8Vec2] at hv1; cases si <;> norm_num at hv1
        · simp [rootVec2, d8Vec2] at hv2; cases si <;> norm_num at hv2
      let d8B (a b : Fin 5) (sa sb : Bool) : Fin 8 → ℤ :=
        fun k =>
          if k.val = a.val + 3 then (if sa then -2 else 2)
          else if k.val = b.val + 3 then (if sb then -2 else 2)
          else 0
      have hd8B_eq : ∀ (x : Fin 8) (y : Fin 8) (hxy : x < y) (sx sy : Bool) (hx : 3 ≤ x.val),
          d8Vec2 ⟨⟨(x, y), hxy⟩, sx, sy⟩ =
          d8B ⟨x.val - 3, by omega⟩ ⟨y.val - 3, by omega⟩ sx sy := by
        intro x y hxy sx sy hx; funext k
        simp only [d8Vec2, d8B]
        have hx' : k = x ↔ k.val = x.val - 3 + 3 := by simp [Fin.ext_iff]; omega
        have hy' : k = y ↔ k.val = y.val - 3 + 3 := by simp [Fin.ext_iff]; omega
        simp [hx', hy']
      have h0 : ∀ b : Fin 5, 0 < b → ∀ sa sb : Bool,
          ip4 (D 0) (d8B 0 b sa sb) = 0 → isA4BRoot (d8B 0 b sa sb) := by decide
      have h1 : ∀ b : Fin 5, 1 < b → ∀ sa sb : Bool,
          ip4 (D 0) (d8B 1 b sa sb) = 0 → isA4BRoot (d8B 1 b sa sb) := by decide
      have h2 : ∀ b : Fin 5, 2 < b → ∀ sa sb : Bool,
          ip4 (D 0) (d8B 2 b sa sb) = 0 → isA4BRoot (d8B 2 b sa sb) := by decide
      have h3 : ∀ b : Fin 5, 3 < b → ∀ sa sb : Bool,
          ip4 (D 0) (d8B 3 b sa sb) = 0 → isA4BRoot (d8B 3 b sa sb) := by decide
      have heq := hd8B_eq i j hij si sj hi3
      have hD0 := horth 0
      change ip4 (D 0) (d8Vec2 ⟨⟨(i, j), hij⟩, si, sj⟩) = 0 at hD0
      change isA4BRoot (d8Vec2 ⟨⟨(i, j), hij⟩, si, sj⟩)
      rw [heq] at hD0 ⊢
      let a : Fin 5 := ⟨i.val - 3, by omega⟩
      let b : Fin 5 := ⟨j.val - 3, by omega⟩
      have hab : a < b := by show i.val - 3 < j.val - 3; have : i.val < j.val := hij; omega
      change isA4BRoot (d8B a b si sj)
      change ip4 (D 0) (d8B a b si sj) = 0 at hD0
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
        have hlt : a.val < 5 := a.isLt
        rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4) with h | h | h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
      rcases ha_cases with ha0 | ha1 | ha2 | ha3 | ha4
      · rw [ha0] at hab hD0 ⊢; exact h0 b hab si sj hD0
      · rw [ha1] at hab hD0 ⊢; exact h1 b hab si sj hD0
      · rw [ha2] at hab hD0 ⊢; exact h2 b hab si sj hD0
      · rw [ha3] at hab hD0 ⊢; exact h3 b hab si sj hD0
      · exfalso; rw [ha4] at hab; exact not_lt_of_ge (Fin.le_last b) hab
  · intro ha4
    have hall : ∀ r ∈ a4BList, ∀ j : Fin 4, ip4 (D j) r = 0 := by decide
    exact hall v ha4

/--
**Proved:** For every `α : E8RootIdx`, the `5` spectator constraints
`∀ k : Fin 5, signOf (rAOrb k) (rootVec2 α) = 1` hold if and only if
`∀ j : Fin 4, ip4 (D j) (rootVec2 α) = 0`, and if and only if `isA4BRoot (rootVec2 α)`.
Moreover, `a4BList` consists of `20` distinct `E₈` roots.

**Intuition:** The `5`-orbit of the single distributed root `rA` cuts `Φ(E₈)` from `240` down to
precisely the `20` roots of `A₄(B)`.
-/
@[unconditional]
theorem spectator_240_to_20 :
    a4BList.Nodup ∧
    a4BList.length = 20 ∧
    (∀ r ∈ a4BList, isE8Root2 r) ∧
    (∀ α : E8RootIdx,
      (∀ k : Fin 5, signOf (rAOrb k) (rootVec2 α) = 1) ↔
      (∀ j : Fin 4, ip4 (D j) (rootVec2 α) = 0)) ∧
    (∀ α : E8RootIdx,
      (∀ k : Fin 5, signOf (rAOrb k) (rootVec2 α) = 1) ↔
      isA4BRoot (rootVec2 α)) := by
  have hnodup : a4BList.Nodup := by decide
  have hlen : a4BList.length = 20 := by decide
  have he8 : ∀ r ∈ a4BList, isE8Root2 r := by decide
  have hstep1 : ∀ α : E8RootIdx,
      (∀ k : Fin 5, signOf (rAOrb k) (rootVec2 α) = 1) ↔
      (∀ j : Fin 4, ip4 (D j) (rootVec2 α) = 0) := by
    intro α
    let v := rootVec2 α
    have hD_e8 : ∀ j : Fin 4, (4 : ℤ) ∣ ip4 (D j) v := by
      intro j
      obtain ⟨β, hβ⟩ := simple_roots_are_e8.1 j
      rw [← hβ]; exact rootVec2_ip4_dvd_four β α
    obtain ⟨a0, ha0⟩ := hD_e8 0
    obtain ⟨a1, ha1⟩ := hD_e8 1
    obtain ⟨a2, ha2⟩ := hD_e8 2
    obtain ⟨a3, ha3⟩ := hD_e8 3
    obtain ⟨o0, o1, o2, o3, o4⟩ := rAOrb_in_D
    constructor
    · intro hsign
      have hev_of : ∀ (u : Fin 8 → ℤ) (m : ℤ), ip4 u v = 4 * m → signOf u v = 1 → m % 2 = 0 := by
        intro u m hm hs
        simp only [signOf, hm] at hs
        have hdiv : 4 * m / 4 = m := by omega
        rw [hdiv] at hs
        split_ifs at hs with h
        exact h
      have h0 := hev_of (rAOrb 0) (a0 + a1) (by rw [o0, ip4_add_left, ha0, ha1]; ring) (hsign 0)
      have h1 := hev_of (rAOrb 1) (a1 + a2) (by rw [o1, ip4_add_left, ha1, ha2]; ring) (hsign 1)
      have h2 := hev_of (rAOrb 2) (a2 + a3) (by rw [o2, ip4_add_left, ha2, ha3]; ring) (hsign 2)
      have h3 := hev_of (rAOrb 3) (-(a0 + a1 + a2))
        (by rw [o3, ip4_neg_left, ip4_add_left, ip4_add_left, ha0, ha1, ha2]; ring) (hsign 3)
      have hev0 : a0 % 2 = 0 := by omega
      have hev1 : a1 % 2 = 0 := by omega
      have hev2 : a2 % 2 = 0 := by omega
      have hev3 : a3 % 2 = 0 := by omega
      have hbound : ∀ (j : Fin 4) (m : ℤ), ip4 (D j) v = 4 * m → -2 ≤ m ∧ m ≤ 2 := by
        intro j m hm
        have hnd : ip4 (D j) (D j) = 8 := by fin_cases j <;> decide
        have hnv : ip4 v v = 8 := rootVec2_norm_sq α
        have hnn1 : 0 ≤ ip4 (D j - v) (D j - v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have hnn2 : 0 ≤ ip4 (D j + v) (D j + v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        rw [ip4_sub_self, hnd, hnv, hm] at hnn1
        rw [ip4_add_self, hnd, hnv, hm] at hnn2
        omega
      have hno2 : ∀ (j k : Fin 4) (mj mk : ℤ),
          ip4 (D j) v = 4 * mj → ip4 (D k) v = 4 * mk →
          ip4 (D k) (D j) = -4 → mk % 2 = 0 → mj ≠ 2 ∧ mj ≠ -2 := by
        intro j k mj mk hmj hmk hkj hevk
        have hnd : ip4 (D j) (D j) = 8 := by fin_cases j <;> decide
        have hnv : ip4 v v = 8 := rootVec2_norm_sq α
        constructor
        · intro heq
          have hz : ip4 (D j - v) (D j - v) = 0 := by
            rw [ip4_sub_self, hnd, hnv, hmj, heq]; norm_num
          have hveq : D j = v := eq_of_ip4_sub_self_zero (D j) v hz
          rw [← hveq, hkj] at hmk
          omega
        · intro heq
          have hz : ip4 (D j - (-v)) (D j - (-v)) = 0 := by
            rw [sub_neg_eq_add, ip4_add_self, hnd, hnv, hmj, heq]; norm_num
          have hveq : D j = -v := eq_of_ip4_sub_self_zero (D j) (-v) hz
          have : ip4 (D k) v = -ip4 (D k) (D j) := by
            have hneg : ip4 (D k) (-v) = -ip4 (D k) v := by
              rw [ip4_comm, ip4_neg_left, ip4_comm]
            rw [hveq, hneg, neg_neg]
          rw [this, hkj] at hmk
          omega
      have hb0 := hbound 0 a0 ha0
      have hb1 := hbound 1 a1 ha1
      have hb2 := hbound 2 a2 ha2
      have hb3 := hbound 3 a3 ha3
      have hn0 := hno2 0 1 a0 a1 ha0 ha1 (by decide) hev1
      have hn1 := hno2 1 0 a1 a0 ha1 ha0 (by decide) hev0
      have hn2 := hno2 2 1 a2 a1 ha2 ha1 (by decide) hev1
      have hn3 := hno2 3 2 a3 a2 ha3 ha2 (by decide) hev2
      have hz0 : a0 = 0 := by omega
      have hz1 : a1 = 0 := by omega
      have hz2 : a2 = 0 := by omega
      have hz3 : a3 = 0 := by omega
      intro j
      fin_cases j
      · change ip4 (D 0) v = 0; omega
      · change ip4 (D 1) v = 0; omega
      · change ip4 (D 2) v = 0; omega
      · change ip4 (D 3) v = 0; omega
    · intro horth k
      have h0 : ip4 (rAOrb k) (rootVec2 α) = 0 := by
        fin_cases k
        · change ip4 (rAOrb 0) v = 0; rw [o0, ip4_add_left, horth 0, horth 1]; norm_num
        · change ip4 (rAOrb 1) v = 0; rw [o1, ip4_add_left, horth 1, horth 2]; norm_num
        · change ip4 (rAOrb 2) v = 0; rw [o2, ip4_add_left, horth 2, horth 3]; norm_num
        · change ip4 (rAOrb 3) v = 0; rw [o3, ip4_neg_left, ip4_add_left, ip4_add_left, horth 0, horth 1, horth 2]; norm_num
        · change ip4 (rAOrb 4) v = 0; rw [o4, ip4_neg_left, ip4_add_left, ip4_add_left, horth 1, horth 2, horth 3]; norm_num
      simp [signOf, h0]
  have hstep2 : ∀ α : E8RootIdx,
      (∀ j : Fin 4, ip4 (D j) (rootVec2 α) = 0) ↔ isA4BRoot (rootVec2 α) := by
    intro α
    exact isE8Root2_orth_D_iff_isA4BRoot (rootVec2 α) ⟨α, rfl⟩
  exact ⟨hnodup, hlen, he8, hstep1, fun α => (hstep1 α).trans (hstep2 α)⟩

/--
**Proved:** Among the `20` roots of `A₄(B)`, `signOf rC r = 1` holds if and only if `r ∈ g12List`.
Moreover, `g12List = colourList ++ weakList` has `8` distinct roots (`6` colour + `2` weak,
disjoint).

**Intuition:** Adding the single distributed marker `rC ∈ A₄(B)` reduces the `20` roots of
`A₄(B)` to the exact `8` roots of `SU(3)_c × SU(2)_L` (with `4` Cartan directions giving `12`
generators total).
-/
@[unconditional]
theorem pair_rC_20_to_8 :
    g12List.Nodup ∧
    colourList.length = 6 ∧
    weakList.length = 2 ∧
    g12List.length = 8 ∧
    (∀ r ∈ a4BList, signOf rC r = 1 ↔ r ∈ g12List) := by
  decide

/--
**Proved:** Adding the same-factor marker `mB01 = B 0 + B 1` cuts `g12List` from `8` down to
exactly `4` roots (`±(B 0 + B 1)` and `±rC`), killing the `4` colour roots `±B 2` and
`±(B 0 + B 1 + B 2)`.

**Intuition:** Negative control contrasting the distributed pair `(rA, rC)` with a same-factor
marker: adding `B 0 + B 1` breaks `SU(3)_c` down to `SU(2) × U(1)`.
-/
@[unconditional]
theorem same_factor_negative_control :
    (g12List.filter fun r => signOf mB01 r == 1).length = 4 ∧
    (∀ r ∈ g12List, signOf mB01 r = 1 ↔
      r = B 0 + B 1 ∨ r = -(B 0 + B 1) ∨ r = rC ∨ r = -rC) ∧
    signOf mB01 (B 2) = -1 ∧
    signOf mB01 (-(B 2)) = -1 ∧
    signOf mB01 (B 0 + B 1 + B 2) = -1 ∧
    signOf mB01 (-(B 0 + B 1 + B 2)) = -1 := by
  decide

/-! ## Section 3: Root-Level `su(3)_c ⊕ su(2)_L ⊕ u(1)_Y`, `6Y`, Weinberg Angle & Killing Ratios -/

/-- Unscaled hypercharge vector `6Y = ![0, 0, 0, 3, -2, -2, 3, 2]`. -/
def sixY : Fin 8 → ℚ := ![0, 0, 0, 3, -2, -2, 3, 2]

/-- Standard hypercharge generator `Y = (1/6) • sixY`. -/
def Ygen : Fin 8 → ℚ := fun i => sixY i / 6

/-- Weak isospin Cartan generator `T₃ = (1/4) • rC` (since `rC` is `2×`-scaled: `T₃ = α_C / 2`). -/
def T3gen : Fin 8 → ℚ := fun i => (rC i : ℚ) / 4

/--
**Proved:** `g12List` and `colourList` are closed under `E₈` root sums, `weakList` contains no
`E₈` root sums, and every colour root `r ∈ colourList` is orthogonal to every weak root
`s ∈ weakList` with `¬ isE8Root2 (r + s)`.

**Intuition:** Establishes the exact root-level direct-sum decomposition `[su(3)_c, su(2)_L] = 0`
inside `Φ(E₈)`.
-/
@[unconditional]
theorem g12_root_sum_closure_and_commutativity :
    (∀ r ∈ g12List, ∀ s ∈ g12List, isE8Root2 (r + s) → r + s ∈ g12List) ∧
    (∀ r ∈ colourList, ∀ s ∈ colourList, isE8Root2 (r + s) → r + s ∈ colourList) ∧
    (∀ r ∈ weakList, ∀ s ∈ weakList, ¬ isE8Root2 (r + s)) ∧
    (∀ r ∈ colourList, ∀ s ∈ weakList, ip4 r s = 0 ∧ ¬ isE8Root2 (r + s)) := by
  decide

/--
**Proved:** `sixY ∈ Submodule.span ℚ (Set.range Bq)`, `sixY` is orthogonal to every root in
`g12List`, `dotProduct sixY sixY = 30`, `dotProduct Ygen Ygen = 5 / 6`,
`dotProduct T3gen T3gen = 1 / 2`, `dotProduct T3gen Ygen = 0`, and
`dotProduct T3gen T3gen / (dotProduct T3gen T3gen + dotProduct Ygen Ygen) = 3 / 8`.

**Intuition:** Identifies the exact `u(1)_Y` hypercharge generator inside the `4`-dimensional
`span(B)` Cartan subalgebra and recovers the `SU(5)` tree-level Weinberg angle `sin² θ_W = 3/8`.
-/
@[unconditional]
theorem hypercharge_and_weinberg_angle :
    sixY ∈ Submodule.span ℚ (Set.range Bq) ∧
    (∀ r ∈ g12List, dotProduct sixY (fun i => (r i : ℚ) / 2) = 0) ∧
    dotProduct sixY sixY = 30 ∧
    dotProduct Ygen Ygen = 5 / 6 ∧
    dotProduct T3gen T3gen = 1 / 2 ∧
    dotProduct T3gen Ygen = 0 ∧
    dotProduct T3gen T3gen / (dotProduct T3gen T3gen + dotProduct Ygen Ygen) = 3 / 8 := by
  have hmem : sixY ∈ Submodule.span ℚ (Set.range Bq) := by
    have heq : sixY = (-1 : ℚ) • Bq 0 + (1 / 2 : ℚ) • Bq 1 + (-1 / 2 : ℚ) • Bq 2 + (-3 / 2 : ℚ) • Bq 3 := by
      funext i; fin_cases i <;> simp [sixY, Bq, B] <;> norm_num
    rw [heq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have horth : ∀ r ∈ g12List, dotProduct sixY (fun i => (r i : ℚ) / 2) = 0 := by
    intro r hr
    simp only [g12List, colourList, weakList, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
      simp [dotProduct, Fin.sum_univ_eight, sixY, B, rC]
  have hs : dotProduct sixY sixY = 30 := by
    simp [dotProduct, Fin.sum_univ_eight, sixY]; norm_num
  have hy : dotProduct Ygen Ygen = 5 / 6 := by
    simp [dotProduct, Fin.sum_univ_eight, Ygen, sixY]; norm_num
  have ht : dotProduct T3gen T3gen = 1 / 2 := by
    simp [dotProduct, Fin.sum_univ_eight, T3gen, rC]; norm_num
  have hty : dotProduct T3gen Ygen = 0 := by
    simp [dotProduct, Fin.sum_univ_eight, T3gen, Ygen, rC, sixY]; norm_num
  refine ⟨hmem, horth, hs, hy, ht, hty, ?_⟩
  rw [ht, hy]; norm_num

/--
**Proved:** Across the `20` roots of `A₄(B)`, the unscaled hypercharge pairing
`dotProduct sixY (fun i => (r i : ℚ) / 2)` takes exactly the values `-5` (`6` roots), `0`
(`8` roots), and `+5` (`6` roots).

**Intuition:** Matches the standard `SU(5)` adjoint branching `24 → (8,1)_0 ⊕ (1,3)_0 ⊕ (1,1)_0
⊕ (3,2)_{-5/6} ⊕ (3̄,2)_{+5/6}` (`6 + 6 = 12` leptoquark roots with `6Y = ±5`).
-/
@[unconditional]
theorem sixY_pairing_histogram_on_a4B :
    (a4BList.filter fun r => decide (dotProduct sixY (fun i => (r i : ℚ) / 2) = -5)).length = 6 ∧
    (a4BList.filter fun r => decide (dotProduct sixY (fun i => (r i : ℚ) / 2) = 0)).length = 8 ∧
    (a4BList.filter fun r => decide (dotProduct sixY (fun i => (r i : ℚ) / 2) = 5)).length = 6 := by
  have hval : ∀ r ∈ a4BList,
      dotProduct sixY (fun i => (r i : ℚ) / 2) =
      (((0 : ℤ) * r 0 + 0 * r 1 + 0 * r 2 + 3 * r 3 - 2 * r 4 - 2 * r 5 + 3 * r 6 + 2 * r 7 : ℤ) : ℚ) / 2 := by
    intro r _
    simp [dotProduct, Fin.sum_univ_eight, sixY]
    ring
  have hcast : ∀ (target : ℤ),
      (a4BList.filter fun r => decide (dotProduct sixY (fun i => (r i : ℚ) / 2) = (target : ℚ))).length =
      (a4BList.filter fun r => decide (3 * r 3 - 2 * r 4 - 2 * r 5 + 3 * r 6 + 2 * r 7 = 2 * target)).length := by
    intro target
    congr 1
    refine List.filter_congr fun r hr => ?_
    rw [hval r hr]
    simp only [decide_eq_decide]
    constructor <;> intro h
    · have hq : ((3 * r 3 - 2 * r 4 - 2 * r 5 + 3 * r 6 + 2 * r 7 : ℤ) : ℚ) = ((2 * target : ℤ) : ℚ) := by
        push_cast at h ⊢; linarith
      exact_mod_cast hq
    · have hq : ((3 * r 3 - 2 * r 4 - 2 * r 5 + 3 * r 6 + 2 * r 7 : ℤ) : ℚ) = ((2 * target : ℤ) : ℚ) := by
        exact_mod_cast h
      push_cast at hq ⊢; linarith
  have hm5 := hcast (-5)
  have h0 := hcast 0
  have hp5 := hcast 5
  push_cast at hm5 h0 hp5
  rw [hm5, h0, hp5]
  decide

private theorem e8_root_trace_rC :
    (∑ α : E8RootIdx, (ip4 rC (rootVec2 α) / 4) ^ 2) = 120 := by
  rw [Fintype.sum_sum_type]
  have hd8 : (∑ x : D8Idx, (ip4 rC (d8Vec2 x) / 4) ^ 2) = 56 := by
    have hpt : ∀ x : D8Idx,
        (ip4 rC (d8Vec2 x) / 4) ^ 2 =
        ((if x.1.1.1 = 3 ∧ x.1.1.2 = 6 ∧ x.2.1 ≠ x.2.2 then 4 else 0) +
         (if (x.1.1.1 = 3 || x.1.1.1 = 6) ≠ (x.1.1.2 = 3 || x.1.1.2 = 6) then 1 else 0) : ℤ) := by
      rintro ⟨⟨⟨i, j⟩, hij⟩, si, sj⟩
      have hne : i ≠ j := ne_of_lt hij
      let c : Fin 8 → Bool → ℤ := fun k s =>
        ((if k = 3 then (-1 : ℤ) else 0) + (if k = 6 then 1 else 0)) * (if s then -1 else 1)
      have hterm : ∀ k s, rC k * (if s then (-2 : ℤ) else 2) = 4 * c k s := by
        intro k s; fin_cases k <;> cases s <;> decide
      have hsum : ip4 rC (d8Vec2 ⟨⟨(i, j), hij⟩, si, sj⟩) = 4 * (c i si + c j sj) := by
        simp only [ip4, d8Vec2]
        have hpt' : ∀ k : Fin 8,
            rC k * (if k = i then (if si then (-2 : ℤ) else 2)
                    else if k = j then (if sj then (-2 : ℤ) else 2) else 0) =
            (if k = i then 4 * c i si else 0) + (if k = j then 4 * c j sj else 0) := by
          intro k
          by_cases hki : k = i
          · subst hki; simp [hne, hterm]
          · by_cases hkj : k = j
            · subst hkj; simp [hki, hterm]
            · simp [hki, hkj]
        simp only [hpt', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hdiv : ip4 rC (d8Vec2 ⟨⟨(i, j), hij⟩, si, sj⟩) / 4 = c i si + c j sj := by
        rw [hsum]; omega
      rw [hdiv]
      have hchk : ∀ (a b : Fin 8), a < b → ∀ (sa sb : Bool),
          (c a sa + c b sb) ^ 2 =
          ((if a = 3 ∧ b = 6 ∧ sa ≠ sb then 4 else 0) +
           (if (a = 3 || a = 6) ≠ (b = 3 || b = 6) then 1 else 0) : ℤ) := by decide
      exact hchk i j hij si sj
    simp only [hpt]
    change (∑ x : { p : Fin 8 × Fin 8 // p.1 < p.2 } × Bool × Bool, _) = 56
    rw [Fintype.sum_prod_type]
    have hinner : ∀ p : { p : Fin 8 × Fin 8 // p.1 < p.2 },
        (∑ sb : Bool × Bool,
          ((if p.1.1 = 3 ∧ p.1.2 = 6 ∧ sb.1 ≠ sb.2 then (4 : ℤ) else 0) +
           (if (p.1.1 = 3 || p.1.1 = 6) ≠ (p.1.2 = 3 || p.1.2 = 6) then 1 else 0))) =
        (if p.1.1 = 3 ∧ p.1.2 = 6 then 8 else 0) +
        (if (p.1.1 = 3 || p.1.1 = 6) ≠ (p.1.2 = 3 || p.1.2 = 6) then 4 else 0) := by
      intro p
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
      by_cases h1 : p.1.1 = 3 ∧ p.1.2 = 6 <;>
        by_cases h2 : (p.1.1 = 3 || p.1.1 = 6) ≠ (p.1.2 = 3 || p.1.2 = 6) <;>
        simp [h1, h2]
    simp only [hinner]
    decide
  have hhalf : (∑ s : HalfIdx, (ip4 rC (halfVec2 s) / 4) ^ 2) = 64 := by
    have hpt : ∀ s : HalfIdx,
        (ip4 rC (halfVec2 s) / 4) ^ 2 = if s.1 3 ≠ s.1 6 then (1 : ℤ) else 0 := by
      intro s
      have hsum : ip4 rC (halfVec2 s) =
          (-2 : ℤ) * (if s.1 3 then -1 else 1) + 2 * (if s.1 6 then -1 else 1) := by
        simp only [ip4, halfVec2, Fin.sum_univ_eight, rC]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hsum]
      cases s.1 3 <;> cases s.1 6 <;> decide
    simp only [hpt]
    calc (∑ s : HalfIdx, if s.1 3 ≠ s.1 6 then (1 : ℤ) else 0)
        = ∑ t : (Fin 4 → Bool) × Bool × Bool × Bool, if t.2.2.1 ≠ t.2.2.2 then (1 : ℤ) else 0 := by
            symm
            exact Fintype.sum_equiv halfSplitEquiv.symm _ _ fun _ => rfl
      _ = 64 := by
            simp only [Fintype.sum_prod_type, Fintype.sum_bool]
            norm_num
  change (∑ x : D8Idx, (ip4 rC (d8Vec2 x) / 4) ^ 2) +
    (∑ s : HalfIdx, (ip4 rC (halfVec2 s) / 4) ^ 2) = 120
  rw [hd8, hhalf]
  norm_num

/--
**Proved:** The intrinsic root-trace adjoint sums `∑_{β} ⟨α, β⟩²` equal `12` on `colourList`
(for `α = B 2`), `8` on `weakList` (for `α = rC`), and `120` on `E8RootIdx` (for `α = rC`),
yielding exact Killing ratios `(12 : ℚ) / 120 = 1 / 10` (`2 * h∨(A₂) / 2 * h∨(E₈) = 6 / 60`) and
`(8 : ℚ) / 120 = 1 / 15` (`2 * h∨(A₁) / 2 * h∨(E₈) = 4 / 60`).

**Intuition:** Derives the exact `K_{su(3)_c} / K_{E₈} = 1 / 10` and `K_{su(2)_L} / K_{E₈} = 1 / 15`
Killing-form normalization ratios directly from the root pairings.
-/
@[unconditional]
theorem intrinsic_killing_ratios :
    (colourList.map fun β => (ip4 (B 2) β / 4) ^ 2).sum = 12 ∧
    (weakList.map fun β => (ip4 rC β / 4) ^ 2).sum = 8 ∧
    (∑ α : E8RootIdx, (ip4 rC (rootVec2 α) / 4) ^ 2) = 120 ∧
    (12 : ℚ) / 120 = 1 / 10 ∧
    (8 : ℚ) / 120 = 1 / 15 := by
  exact ⟨by decide, by decide, e8_root_trace_rC, by norm_num, by norm_num⟩

/-! ## Section 4: Combined Headline Certificate -/

/--
**Proved:** Packages the unconditional root-level `E₈` real-form square and `12`-generator
Standard Model root system theorem: (1) `|Φ(E₈)| = 240` with mutually orthogonal `A₄(D) ⊕ A₄(B)`
Cartan chains (`det = 5`) and orthogonal distributed pair `rA = D 0 + D 1`, `rC = B 1 + B 2 + B 3`;
(2) exact Klein-four real-form square census `240 = 64 + 64 + 64 + 48` (`248 = 72 + 64 + 64 + 48`)
and Killing signatures `(-248, -24, -24, +8)`; (3) orthogonal spectator `5`-cycle `V`
(`VM ^ 5 = 1`, `VM ≠ 1`, `VM.det = 1`, `VMᵀ * VM = 1`) with `4`-dimensional fixed subspace
`span(B)` cutting `240 → 20` (`A₄(B)`) and pairing with `rC` cutting `20 → 8 = 6 + 2`
(`g12List = colourList ++ weakList`), plus same-factor negative control (`8 → 4`); (4) root-level
direct-sum closure and commutativity of `su(3)_c ⊕ su(2)_L`; (5) `sixY ∈ span(B)` orthogonal to
`g12List` with `A₄(B)` histogram `(6, 8, 6)`, `B(T3, T3) = 1/2`, `B(Y, Y) = 5/6`, exact tree-level
`sin² θ_W = 3/8`, and root-trace Killing ratios `12/120 = 1/10` and `8/120 = 1/15`.

**Intuition:** Summarizes how the distributed `A₄(D) ⊕ A₄(B)` pair inside `E₈` yields both the
full Klein-four real-form square containing `E₈(+8)` and the exact `12`-generator
`su(3)_c ⊕ su(2)_L ⊕ u(1)_Y` root system with tree-level `sin² θ_W = 3/8`.
-/
@[unconditional]
theorem e8_real_form_square_and_sm12_headline :
    Fintype.card E8RootIdx = 240 ∧
    (∀ i j : Fin 4, ip4 (D i) (B j) = 0) ∧
    Matrix.of (fun i j : Fin 4 => ip4 (D i) (D j) / 4) = A4Cartan ∧
    Matrix.of (fun i j : Fin 4 => ip4 (B i) (B j) / 4) = A4Cartan ∧
    A4Cartan.det = 5 ∧
    rA = D 0 + D 1 ∧
    rC = B 1 + B 2 + B 3 ∧
    ip4 rA rC = 0 ∧
    (let nPP := (Finset.univ.filter fun α : E8RootIdx => signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = 1).card
     let nPM := (Finset.univ.filter fun α : E8RootIdx => signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = -1).card
     let nMP := (Finset.univ.filter fun α : E8RootIdx => signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = 1).card
     let nMM := (Finset.univ.filter fun α : E8RootIdx => signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = -1).card
     nPP = 64 ∧ nPM = 64 ∧ nMP = 64 ∧ nMM = 48 ∧
     (nPP + 8) + nPM + nMP + nMM = 248 ∧
     (0 : ℤ) - ((nPP + 8) + nPM + nMP + nMM) = -248 ∧
     ((nMP + nMM : ℤ) - ((nPP + 8) + nPM)) = -24 ∧
     ((nPM + nMM : ℤ) - ((nPP + 8) + nMP)) = -24 ∧
     ((nPM + nMP : ℤ) - ((nPP + 8) + nMM)) = 8) ∧
    VM ^ 5 = 1 ∧
    VM ≠ 1 ∧
    VM.det = 1 ∧
    VMᵀ * VM = 1 ∧
    Module.finrank ℚ (LinearMap.ker (VM.mulVecLin - LinearMap.id)) = 4 ∧
    a4BList.length = 20 ∧
    (∀ α : E8RootIdx,
      (∀ k : Fin 5, signOf (rAOrb k) (rootVec2 α) = 1) ↔
      isA4BRoot (rootVec2 α)) ∧
    colourList.length = 6 ∧
    weakList.length = 2 ∧
    g12List.length = 8 ∧
    (∀ r ∈ a4BList, signOf rC r = 1 ↔ r ∈ g12List) ∧
    (g12List.filter fun r => signOf mB01 r == 1).length = 4 ∧
    (∀ r ∈ g12List, ∀ s ∈ g12List, isE8Root2 (r + s) → r + s ∈ g12List) ∧
    (∀ r ∈ colourList, ∀ s ∈ colourList, isE8Root2 (r + s) → r + s ∈ colourList) ∧
    (∀ r ∈ weakList, ∀ s ∈ weakList, ¬ isE8Root2 (r + s)) ∧
    (∀ r ∈ colourList, ∀ s ∈ weakList, ip4 r s = 0 ∧ ¬ isE8Root2 (r + s)) ∧
    sixY ∈ Submodule.span ℚ (Set.range Bq) ∧
    (∀ r ∈ g12List, dotProduct sixY (fun i => (r i : ℚ) / 2) = 0) ∧
    dotProduct T3gen T3gen = 1 / 2 ∧
    dotProduct Ygen Ygen = 5 / 6 ∧
    dotProduct T3gen T3gen / (dotProduct T3gen T3gen + dotProduct Ygen Ygen) = 3 / 8 ∧
    (a4BList.filter fun r => decide (dotProduct sixY (fun i => (r i : ℚ) / 2) = -5)).length = 6 ∧
    (a4BList.filter fun r => decide (dotProduct sixY (fun i => (r i : ℚ) / 2) = 0)).length = 8 ∧
    (a4BList.filter fun r => decide (dotProduct sixY (fun i => (r i : ℚ) / 2) = 5)).length = 6 ∧
    (12 : ℚ) / 120 = 1 / 10 ∧
    (8 : ℚ) / 120 = 1 / 15 := by
  have hcard := e8_root_card.2.2
  obtain ⟨horth, hDD, hBB, hdetA4⟩ := distributed_a4_a4_cartan_and_orthogonality
  obtain ⟨hrA, hrC, _, _, hrAC⟩ := distributed_pair_roots_inner_products
  have hklein := klein_four_real_form_square_census
  obtain ⟨hV5, hVne, hVdet, hVorth, _, _⟩ := spectator_V_properties
  have hVrank := spectator_V_fixed_subspace.2
  obtain ⟨_, ha4len, _, _, h240_20⟩ := spectator_240_to_20
  obtain ⟨_, hclen, hwlen, hglen, h20_8⟩ := pair_rC_20_to_8
  have hneg := same_factor_negative_control.1
  obtain ⟨hgc, hcc, hwc, hcw⟩ := g12_root_sum_closure_and_commutativity
  obtain ⟨hYspan, hYorth, _, hYY, hT3, _, hsw⟩ := hypercharge_and_weinberg_angle
  obtain ⟨hh1, hh2, hh3⟩ := sixY_pairing_histogram_on_a4B
  obtain ⟨_, _, _, hk3, hk2⟩ := intrinsic_killing_ratios
  exact ⟨hcard, horth, hDD, hBB, hdetA4, hrA, hrC, hrAC, hklein,
    hV5, hVne, hVdet, hVorth, hVrank, ha4len, h240_20, hclen, hwlen, hglen, h20_8, hneg,
    hgc, hcc, hwc, hcw, hYspan, hYorth, hT3, hYY, hsw, hh1, hh2, hh3, hk3, hk2⟩

end UniversalRelativityCert.Physics.E8RealFormSquareAndSM12
