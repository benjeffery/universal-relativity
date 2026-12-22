import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# Recursive Comparison, Mal'cev Projection, and the `3^j`-adic Semidirect Tower

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the `3^j`-adic semidirect product
`SD j r U A = (Fin r → ZMod (3 ^ j)) ⋊_A U` under any additive group action `A` of `U`, with:
1. **Odd-Prime Inversion & Exact `δ`-Recovery:**
   With `tau g := ⟨-g.t, g.u⟩`, `delta g := tau g * g⁻¹`, and `ej j := (3 ^ j - 1) / 2`, proves
   `delta g = ⟨(-2 : ZMod (3 ^ j)) • g.t, 1⟩`, the exact arithmetic law `2 * ej j + 1 = 3 ^ j`,
   `((-2 : ZMod (3 ^ j)) * (ej j : ZMod (3 ^ j))) = 1`, exact recovery
   `recoverT g := (delta g) ^ ej j = ⟨g.t, 1⟩`, uniqueness of `ej j` mod `3 ^ j`, and the
   canonical factorization `recoverT g * malcevProj g = g`.
2. **Mal'cev Projection, Uniform Fibres & Return Semigroup:**
   For `malcevProj g := (g * (tau g)⁻¹) ^ ej j * g`, proves `malcevProj g = ⟨0, g.u⟩`, the
   level-1 ternary formula `malcevProj g = g * (tau g)⁻¹ * g`, multiplicativity (group
   homomorphism), idempotence, reversal invariance, uniform fibre cardinality `3 ^ (r * j)` via
   an explicit equivalence to `Fin r → ZMod (3 ^ j)` (both `Nat.card` and `Finset.card`), the
   multiplicative return semigroup law `returnOp m (returnOp n g) = returnOp (m * n) g`, the
   exact mod-3 trichotomy at `j = 1`, and exact mod-9 periodicity at `j = 2`.
3. **Projective Refinement Tower (`j → j + 1`):**
   Proves `ej (j + 1) = ej j + 3 ^ j`, lifts `ZMod (3 ^ (j + 1)) →+* ZMod (3 ^ j)` to a group
   homomorphism `redSD` under action compatibility, and establishes exact commutation of `redSD`
   with `tau`, `delta`, `recoverT`, `malcevProj`, and `returnOp`, plus non-vacuous instantiation
   by the sign action of `Multiplicative (ZMod 2)` at all levels `j` and ranks `r`.
4. **Negative Controls:**
   Proves `δ`-collision breaking unique recovery at all even moduli (instantiated at
   `M = 2, 4, 6`), failure of wrong exponent `e = 1` at `j = 2` (`(-2) * 1 * 1 = 7 ≠ 1` in
   `ZMod 9`), and failure of homomorphism for the naive projection `g * tau g` on `SD 1 1` with
   the nontrivial sign action of `Multiplicative (ZMod 2)`.
5. **Headline Synthesis (`malcev_projection_and_3adic_tower_headline`):**
   Packages the arithmetic exponent laws, exact recovery, multiplicative idempotent Mal'cev
   projection, uniform fibre cardinality, return semigroup, projective compatibility, non-vacuous
   sign-action tower, and all three negative controls into a single `@[unconditional]`
   certificate.

**Intuition:** Because `3^j` is odd, comparing an element with its reversal doubles the
translation component and becomes uniquely invertible via the exponent `(3^j - 1)/2`, separating
translations from the Mal'cev quotient uniformly across every level of the `3^j`-adic tower.

* **Inputs:** The return maps act on the specified `3`-adic tower.
* **Scope:** Theorems in Sections 1–4 hold for all `j r : ℕ`, all groups `U`, and all
  compatible additive actions `A` (with `Fintype U` assumed only for finite `Finset` counting).
  Extension from the finite quotient levels `ZMod (3 ^ j)` to the inverse limit `ℤ₃^r` is not
  formalized in this module.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations. Interpreting `tau`, `delta`, `malcevProj`, and `returnOp` as
  physical reversal, comparison, and cyclic return observables remains prospective.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Arithmetic.MalcevProjectionAnd3AdicTower

/-! ## Section 1: Arithmetic Exponent Laws for the `3^j`-adic Tower
-/

/-- The canonical inversion exponent `e_j = (3 ^ j - 1) / 2` for the `3^j`-adic tower.
-/
def ej (j : ℕ) : ℕ := (3 ^ j - 1) / 2

/-- **Proved:** For every `j : ℕ`, `3 ^ j` is odd (`3 ^ j % 2 = 1`).

**Intuition:** Powers of `3` remain invertible to `2` at every finite level `3^j`.
-/
@[unconditional]
theorem pow_three_mod_two (j : ℕ) : 3 ^ j % 2 = 1 := by
  induction j with
  | zero => decide
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]

/-- **Proved:** For every `j : ℕ`, `2 * ej j + 1 = 3 ^ j`.

**Intuition:** Halving `3^j - 1` is exact with zero remainder at every level of the tower.
-/
@[unconditional]
theorem two_mul_ej_add_one (j : ℕ) : 2 * ej j + 1 = 3 ^ j := by
  have hodd : 3 ^ j % 2 = 1 := pow_three_mod_two j
  have hpos : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
  unfold ej
  omega

/-- **Proved:** For every `j : ℕ`, `ej (j + 1) = ej j + 3 ^ j`.

**Intuition:** Stepping from level `j` to `j + 1` shifts the inversion exponent by exactly the
kernel modulus `3^j`, preserving reduction compatibility.
-/
@[unconditional]
theorem ej_step (j : ℕ) : ej (j + 1) = ej j + 3 ^ j := by
  have h1 : 2 * ej j + 1 = 3 ^ j := two_mul_ej_add_one j
  have h2 : 2 * ej (j + 1) + 1 = 3 ^ (j + 1) := two_mul_ej_add_one (j + 1)
  rw [pow_succ] at h2
  omega

/-- **Proved:** In `ZMod (3 ^ j)`, `(2 : ZMod (3 ^ j)) * (ej j : ZMod (3 ^ j)) = -1`.

**Intuition:** Raising a doubled element to power `e_j` negates it mod `3^j`.
-/
@[unconditional]
theorem two_mul_ej_zmod (j : ℕ) :
    (2 : ZMod (3 ^ j)) * (ej j : ZMod (3 ^ j)) = -1 := by
  have hnat : (2 * ej j + 1 : ℕ) = 3 ^ j := two_mul_ej_add_one j
  have hcast : ((2 * ej j + 1 : ℕ) : ZMod (3 ^ j)) = ((3 ^ j : ℕ) : ZMod (3 ^ j)) :=
    congrArg (Nat.cast : ℕ → ZMod (3 ^ j)) hnat
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    ZMod.natCast_self] at hcast
  exact eq_neg_of_add_eq_zero_left hcast

/-- **Proved:** In `ZMod (3 ^ j)`, `((-2 : ZMod (3 ^ j)) * (ej j : ZMod (3 ^ j))) = 1`.

**Intuition:** The exponent `e_j` is the exact multiplicative inverse of `-2` modulo `3^j`.
-/
@[unconditional]
theorem neg_two_mul_ej_zmod (j : ℕ) :
    ((-2 : ZMod (3 ^ j)) * (ej j : ZMod (3 ^ j))) = 1 := by
  rw [neg_mul, two_mul_ej_zmod j, neg_neg]

/-- **Proved:** `ej j` is the unique natural number modulo `3 ^ j` inverting `-2` in
`ZMod (3 ^ j)`.

**Intuition:** Rigidity control showing the recovery exponent is forced mod `3^j`, not an
arbitrary parameter choice.
-/
@[unconditional]
theorem ej_unique_mod (j k : ℕ)
    (hk : ((-2 : ZMod (3 ^ j)) * (k : ZMod (3 ^ j))) = 1) :
    k % 3 ^ j = ej j := by
  have hpos : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hlt : ej j < 3 ^ j := by
    have h := two_mul_ej_add_one j
    omega
  have hEq : (k : ZMod (3 ^ j)) = (ej j : ZMod (3 ^ j)) := by
    calc
      (k : ZMod (3 ^ j))
          = (1 : ZMod (3 ^ j)) * (k : ZMod (3 ^ j)) := (one_mul _).symm
      _ = ((-2 : ZMod (3 ^ j)) * (ej j : ZMod (3 ^ j))) * (k : ZMod (3 ^ j)) := by
            rw [neg_two_mul_ej_zmod j]
      _ = (ej j : ZMod (3 ^ j)) * ((-2 : ZMod (3 ^ j)) * (k : ZMod (3 ^ j))) := by
            ring
      _ = (ej j : ZMod (3 ^ j)) * 1 := by rw [hk]
      _ = (ej j : ZMod (3 ^ j)) := mul_one _
  have hval := congrArg ZMod.val hEq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
  exact hval

/-! ## Section 2: General `3^j`-adic Semidirect Product `SD`
-/

/-- A group action of `U` by additive automorphisms on `Fin r → ZMod (3 ^ j)`.
-/
structure SDAction (j r : ℕ) (U : Type*) [Group U] where
  /-- Action of `u : U` on a translation vector `t : Fin r → ZMod (3 ^ j)`.
  -/
  act : U → (Fin r → ZMod (3 ^ j)) → (Fin r → ZMod (3 ^ j))
  /-- Identity acts trivially.
  -/
  act_one : ∀ t, act 1 t = t
  /-- Multiplicative compatibility.
  -/
  act_mul : ∀ u v t, act (u * v) t = act u (act v t)
  /-- Additivity.
  -/
  act_add : ∀ u t₁ t₂, act u (t₁ + t₂) = act u t₁ + act u t₂
  /-- Preservation of negation.
  -/
  act_neg : ∀ u t, act u (-t) = -(act u t)

lemma SDAction.act_zero {j r : ℕ} {U : Type*} [Group U] (A : SDAction j r U) (u : U) :
    A.act u 0 = 0 := by
  have h : A.act u (0 + 0) = A.act u 0 + A.act u 0 := A.act_add u 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- Carrier of the `3^j`-adic semidirect product `(Fin r → ZMod (3 ^ j)) ⋊_A U`.
-/
@[ext]
structure SD (j r : ℕ) (U : Type*) [Group U] (A : SDAction j r U) where
  /-- Translation component in `Fin r → ZMod (3 ^ j)`.
  -/
  t : Fin r → ZMod (3 ^ j)
  /-- Multiplicative / symmetry component in `U`.
  -/
  u : U

instance instGroupSD {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U} :
    Group (SD j r U A) where
  one := ⟨0, 1⟩
  mul g₁ g₂ := ⟨g₁.t + A.act g₁.u g₂.t, g₁.u * g₂.u⟩
  inv g := ⟨-(A.act g.u⁻¹ g.t), g.u⁻¹⟩
  mul_assoc g₁ g₂ g₃ := by
    ext i
    · change (g₁.t + A.act g₁.u g₂.t + A.act (g₁.u * g₂.u) g₃.t) i =
        (g₁.t + A.act g₁.u (g₂.t + A.act g₂.u g₃.t)) i
      rw [A.act_mul, A.act_add, add_assoc]
    · exact mul_assoc g₁.u g₂.u g₃.u
  one_mul g := by
    ext i
    · change (0 + A.act 1 g.t) i = g.t i
      rw [zero_add, A.act_one]
    · exact one_mul g.u
  mul_one g := by
    ext i
    · change (g.t + A.act g.u 0) i = g.t i
      rw [A.act_zero, add_zero]
    · exact mul_one g.u
  inv_mul_cancel g := by
    ext i
    · change (-(A.act g.u⁻¹ g.t) + A.act g.u⁻¹ g.t) i = (0 : Fin r → ZMod (3 ^ j)) i
      rw [neg_add_cancel]
    · exact inv_mul_cancel g.u

@[simp]
lemma SD.one_t {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U} :
    (1 : SD j r U A).t = 0 := rfl

@[simp]
lemma SD.one_u {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U} :
    (1 : SD j r U A).u = 1 := rfl

@[simp]
lemma SD.mul_t {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U} (g₁ g₂ : SD j r U A) :
    (g₁ * g₂).t = g₁.t + A.act g₁.u g₂.t := rfl

@[simp]
lemma SD.mul_u {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U} (g₁ g₂ : SD j r U A) :
    (g₁ * g₂).u = g₁.u * g₂.u := rfl

@[simp]
lemma SD.inv_t {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U} (g : SD j r U A) :
    g⁻¹.t = -(A.act g.u⁻¹ g.t) := rfl

@[simp]
lemma SD.inv_u {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U} (g : SD j r U A) :
    g⁻¹.u = g.u⁻¹ := rfl

lemma SD.pure_pow {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (t : Fin r → ZMod (3 ^ j)) (n : ℕ) :
    (⟨t, 1⟩ : SD j r U A) ^ n = ⟨(n : ZMod (3 ^ j)) • t, 1⟩ := by
  induction n with
  | zero =>
      ext i <;> simp
  | succ k ih =>
      rw [pow_succ, ih]
      ext i
      · change ((k : ZMod (3 ^ j)) • t + A.act 1 t) i = (((k + 1 : ℕ) : ZMod (3 ^ j)) • t) i
        rw [A.act_one]
        simp [Nat.cast_add, add_mul]
      · simp

lemma SD.pure_pow_pow_three {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (t : Fin r → ZMod (3 ^ j)) :
    (⟨t, 1⟩ : SD j r U A) ^ (3 ^ j) = 1 := by
  rw [SD.pure_pow]
  ext i <;> simp

/-! ## Section 3: Reversal, `δ`-Comparison, Recovery, Mal'cev Projection & Return Semigroup
-/

/-- Translation reversal involution `τ(t, u) = (-t, u)`.
-/
def tau {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (g : SD j r U A) : SD j r U A :=
  ⟨-g.t, g.u⟩

/-- Self-comparison element `δ(g) = τ(g) * g⁻¹`.
-/
def delta {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (g : SD j r U A) : SD j r U A :=
  tau g * g⁻¹

/-- Translation recovery map `recoverT(g) = δ(g)^{e_j}`.
-/
def recoverT {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (g : SD j r U A) : SD j r U A :=
  (delta g) ^ (ej j)

/-- Mal'cev projection `malcevProj(g) = (g * τ(g)⁻¹)^{e_j} * g`.
-/
def malcevProj {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (g : SD j r U A) : SD j r U A :=
  (g * (tau g)⁻¹) ^ (ej j) * g

/-- Discrete return operator `returnOp n g = (recoverT g)^n * malcevProj g`.
-/
def returnOp {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (n : ℕ) (g : SD j r U A) : SD j r U A :=
  (recoverT g) ^ n * malcevProj g

/-- **Proved:** Reversal `tau` is an involution (`tau (tau g) = g`).

**Intuition:** Reversing the translation direction twice returns the original element.
-/
@[unconditional]
theorem tau_involutive {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (g : SD j r U A) : tau (tau g) = g := by
  ext i <;> simp [tau]

/-- **Proved:** For every `g : SD j r U A`, `delta g = ⟨(-2 : ZMod (3 ^ j)) • g.t, 1⟩`.

**Intuition:** Comparing `g` with its reversal cancels the `U`-component identically and leaves
`-2` times the translation vector.
-/
@[unconditional]
theorem delta_eq {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (g : SD j r U A) : delta g = ⟨(-2 : ZMod (3 ^ j)) • g.t, 1⟩ := by
  ext i
  · change (-g.t + A.act g.u (-(A.act g.u⁻¹ g.t))) i = ((-2 : ZMod (3 ^ j)) • g.t) i
    rw [A.act_neg, ← A.act_mul, mul_inv_cancel, A.act_one]
    change -(g.t i) + -(g.t i) = (-2 : ZMod (3 ^ j)) * g.t i
    ring
  · exact mul_inv_cancel g.u

/-- **Proved:** For every `g : SD j r U A`, `g * (tau g)⁻¹ = ⟨(2 : ZMod (3 ^ j)) • g.t, 1⟩`.

**Intuition:** The dual comparison cancels `U` and doubles the translation vector.
-/
@[unconditional]
theorem mul_tau_inv_eq {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (g : SD j r U A) : g * (tau g)⁻¹ = ⟨(2 : ZMod (3 ^ j)) • g.t, 1⟩ := by
  ext i
  · change (g.t + A.act g.u (-(A.act g.u⁻¹ (-g.t)))) i = ((2 : ZMod (3 ^ j)) • g.t) i
    rw [A.act_neg, A.act_neg, A.act_neg, neg_neg, ← A.act_mul, mul_inv_cancel, A.act_one]
    change g.t i + g.t i = (2 : ZMod (3 ^ j)) * g.t i
    ring
  · exact mul_inv_cancel g.u

/-- **Proved:** For every `g : SD j r U A`, `recoverT g = ⟨g.t, 1⟩`.

**Intuition:** Raising the comparison `δ(g)` to the canonical exponent `e_j` recovers the exact
translation vector without knowing `U` or its action `A`.
-/
@[unconditional]
theorem recoverT_eq {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (g : SD j r U A) : recoverT g = ⟨g.t, 1⟩ := by
  unfold recoverT
  rw [delta_eq, SD.pure_pow]
  ext i
  · change (ej j : ZMod (3 ^ j)) * ((-2 : ZMod (3 ^ j)) * g.t i) = g.t i
    rw [← mul_assoc, mul_comm (ej j : ZMod (3 ^ j)) (-2 : ZMod (3 ^ j)),
      neg_two_mul_ej_zmod j, one_mul]
  · rfl

/-- **Proved:** For every `g : SD j r U A`, `malcevProj g = ⟨0, g.u⟩`.

**Intuition:** The intrinsic reversal word `malcevProj` kills the translation fibre and projects
cleanly onto the symmetry section `U`.
-/
@[unconditional]
theorem malcevProj_eq {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (g : SD j r U A) : malcevProj g = ⟨0, g.u⟩ := by
  unfold malcevProj
  rw [mul_tau_inv_eq, SD.pure_pow]
  ext i
  · change ((ej j : ZMod (3 ^ j)) * ((2 : ZMod (3 ^ j)) * g.t i)) + (A.act 1 g.t) i = 0
    rw [A.act_one, ← mul_assoc, mul_comm (ej j : ZMod (3 ^ j)) (2 : ZMod (3 ^ j)),
      two_mul_ej_zmod j, neg_one_mul, neg_add_cancel]
  · exact one_mul g.u

/-- **Proved:** At level `j = 1` (`mod 3`), `malcevProj g = g * (tau g)⁻¹ * g`.

**Intuition:** At the base level, the Mal'cev projection reduces to the exact multiplicative
analogue `x y⁻¹ z` of the affine Mal'cev operation `x - y + z`.
-/
@[unconditional]
theorem malcevProj_level1_eq {r : ℕ} {U : Type*} [Group U] {A : SDAction 1 r U}
    (g : SD 1 r U A) : malcevProj g = g * (tau g)⁻¹ * g := by
  unfold malcevProj
  have he : ej 1 = 1 := by decide
  rw [he, pow_one]

/-- **Proved:** `malcevProj` is a group homomorphism: `malcevProj (g₁ * g₂) = malcevProj g₁ * malcevProj g₂`.

**Intuition:** The reversal-built projection respects composition across the entire semidirect
group, regardless of the action `A`.
-/
@[unconditional]
theorem malcevProj_mul {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (g₁ g₂ : SD j r U A) : malcevProj (g₁ * g₂) = malcevProj g₁ * malcevProj g₂ := by
  rw [malcevProj_eq, malcevProj_eq, malcevProj_eq]
  ext i
  · change (0 : Fin r → ZMod (3 ^ j)) i = (0 + A.act g₁.u 0) i
    rw [A.act_zero, add_zero]
  · rfl

/-- **Proved:** `malcevProj` is idempotent: `malcevProj (malcevProj g) = malcevProj g`.

**Intuition:** Applying the Mal'cev projection twice leaves elements of the section fixed.
-/
@[unconditional]
theorem malcevProj_idem {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (g : SD j r U A) : malcevProj (malcevProj g) = malcevProj g := by
  rw [malcevProj_eq, malcevProj_eq]

/-- **Proved:** `malcevProj` is invariant under reversal: `malcevProj (tau g) = malcevProj g`.

**Intuition:** Reversing the translation direction does not alter the projected `U`-class.
-/
@[unconditional]
theorem malcevProj_tau {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (g : SD j r U A) : malcevProj (tau g) = malcevProj g := by
  rw [malcevProj_eq, malcevProj_eq]
  rfl

/-- **Proved:** Every element factors canonically as `recoverT g * malcevProj g = g`.

**Intuition:** Together, translation recovery and Mal'cev projection reconstruct `g` without
loss of information.
-/
@[unconditional]
theorem recoverT_mul_malcevProj {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (g : SD j r U A) : recoverT g * malcevProj g = g := by
  rw [recoverT_eq, malcevProj_eq]
  ext i
  · change (g.t + A.act 1 0) i = g.t i
    rw [A.act_zero, add_zero]
  · exact one_mul g.u

/-- Explicit bijection between any `malcevProj`-fibre over `u : U` and `Fin r → ZMod (3 ^ j)`.
-/
def malcevFibreEquiv {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U} (u : U) :
    {g : SD j r U A // (malcevProj g).u = u} ≃ (Fin r → ZMod (3 ^ j)) where
  toFun g := g.1.t
  invFun t := ⟨⟨t, u⟩, by simp [malcevProj_eq]⟩
  left_inv g := by
    apply Subtype.ext
    ext i
    · rfl
    · have hu : (malcevProj g.1).u = u := g.2
      rw [malcevProj_eq] at hu
      exact hu.symm
  right_inv _ := rfl

/-- **Proved:** Every fibre `{g // (malcevProj g).u = u}` has exact cardinality `3 ^ (r * j)`.

**Intuition:** All fibres of the Mal'cev projection are uniformly sized copies of
`(Z/3^j Z)^r`, with no degenerate or collapsed fibres.
-/
@[unconditional]
theorem malcevProj_fibre_nat_card {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U} (u : U) :
    Nat.card {g : SD j r U A // (malcevProj g).u = u} = 3 ^ (r * j) := by
  rw [Nat.card_congr (malcevFibreEquiv (A := A) u)]
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]

/-- **Proved:** For any finite group `U`, every `Finset`-filtered fibre of `malcevProj` has
exact cardinality `3 ^ (r * j)`.

**Intuition:** Finite-level counting form of the uniform `3^(r j)` fibre theorem.
-/
@[unconditional]
theorem malcevProj_fibre_finset_card {j r : ℕ} {U : Type*} [Group U] [Fintype U] [DecidableEq U]
    {A : SDAction j r U} [Fintype (SD j r U A)] (u : U) :
    (Finset.univ.filter (fun g : SD j r U A => (malcevProj g).u = u)).card = 3 ^ (r * j) := by
  have h1 : (Finset.univ.filter (fun g : SD j r U A => (malcevProj g).u = u)).card =
      Fintype.card {g : SD j r U A // (malcevProj g).u = u} := by
    exact (Fintype.card_subtype (fun g : SD j r U A => (malcevProj g).u = u)).symm
  rw [h1, ← Nat.card_eq_fintype_card]
  exact malcevProj_fibre_nat_card (A := A) u

/-- **Proved:** For every `n : ℕ` and `g : SD j r U A`,
`returnOp n g = ⟨(n : ZMod (3 ^ j)) • g.t, g.u⟩`.

**Intuition:** The `n`-th return operator scales the recovered translation by `n mod 3^j` while
preserving the Mal'cev `U`-component.
-/
@[unconditional]
theorem returnOp_eq {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (n : ℕ) (g : SD j r U A) : returnOp n g = ⟨(n : ZMod (3 ^ j)) • g.t, g.u⟩ := by
  unfold returnOp
  rw [recoverT_eq, malcevProj_eq, SD.pure_pow]
  ext i
  · change ((n : ZMod (3 ^ j)) • g.t + A.act 1 0) i = ((n : ZMod (3 ^ j)) • g.t) i
    rw [A.act_zero, add_zero]
  · exact one_mul g.u

/-- **Proved:** The return operators form an exact multiplicative semigroup:
`returnOp m (returnOp n g) = returnOp (m * n) g`.

**Intuition:** Composing an `n`-step return with an `m`-step return produces the exact `(m n)`-step
return at every level `3^j`.
-/
@[unconditional]
theorem returnOp_mul {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    (m n : ℕ) (g : SD j r U A) :
    returnOp m (returnOp n g) = returnOp (m * n) g := by
  rw [returnOp_eq, returnOp_eq, returnOp_eq]
  ext i
  · change (m : ZMod (3 ^ j)) * ((n : ZMod (3 ^ j)) * g.t i) =
      ((m * n : ℕ) : ZMod (3 ^ j)) * g.t i
    rw [Nat.cast_mul, mul_assoc]
  · rfl

/-- **Proved:** `returnOp n g` depends only on `n % 3 ^ j`.

**Intuition:** At level `j`, the return semigroup factors cleanly through `ZMod (3 ^ j)`.
-/
@[unconditional]
theorem returnOp_mod_eq {j r : ℕ} {U : Type*} [Group U] {A : SDAction j r U}
    {n₁ n₂ : ℕ} (h : n₁ % 3 ^ j = n₂ % 3 ^ j) (g : SD j r U A) :
    returnOp n₁ g = returnOp n₂ g := by
  have hcast : (n₁ : ZMod (3 ^ j)) = (n₂ : ZMod (3 ^ j)) := by
    apply ZMod.val_injective (3 ^ j)
    simpa [ZMod.val_natCast] using h
  rw [returnOp_eq, returnOp_eq, hcast]

/-- **Proved:** At level `j = 1`, `returnOp` obeys the exact mod-3 trichotomy:
`n % 3 = 1 → g`, `n % 3 = 2 → tau g`, and `n % 3 = 0 → g * (tau g)⁻¹ * g`.

**Intuition:** Every return exponent at the base level collapses to identity, reversal, or the
ternary Mal'cev projection according to `n mod 3`.
-/
@[unconditional]
theorem returnOp_level1_trichotomy {r : ℕ} {U : Type*} [Group U] {A : SDAction 1 r U}
    (n : ℕ) (g : SD 1 r U A) :
    (n % 3 = 1 → returnOp n g = g) ∧
    (n % 3 = 2 → returnOp n g = tau g) ∧
    (n % 3 = 0 → returnOp n g = g * (tau g)⁻¹ * g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    rw [returnOp_mod_eq (n₂ := 1) (by simpa using h1), returnOp_eq]
    ext i <;> simp
  · intro h2
    rw [returnOp_mod_eq (n₂ := 2) (by simpa using h2), returnOp_eq]
    ext i
    · have htwo : (2 : ZMod 3) = -1 := by decide
      change (2 : ZMod 3) * g.t i = -(g.t i)
      rw [htwo, neg_one_mul]
    · rfl
  · intro h0
    rw [returnOp_mod_eq (n₂ := 0) (by simpa using h0), returnOp_eq, ← malcevProj_level1_eq,
      malcevProj_eq]
    ext i <;> simp

/-- **Proved:** At level `j = 2`, `returnOp` has exact mod-9 periodicity:
`n₁ % 9 = n₂ % 9 → returnOp n₁ g = returnOp n₂ g`.

**Intuition:** Level-2 returns refine the mod-3 cycle into a mod-9 cycle.
-/
@[unconditional]
theorem returnOp_level2_mod9_periodic {r : ℕ} {U : Type*} [Group U] {A : SDAction 2 r U}
    {n₁ n₂ : ℕ} (h : n₁ % 9 = n₂ % 9) (g : SD 2 r U A) :
    returnOp n₁ g = returnOp n₂ g :=
  returnOp_mod_eq (j := 2) (by simpa using h) g

/-! ## Section 4: Projective Refinement Compatibility (`j → j + 1`)
-/

/-- Canonical ring reduction `ZMod (3 ^ (j + 1)) →+* ZMod (3 ^ j)`.
-/
def redZMod (j : ℕ) : ZMod (3 ^ (j + 1)) →+* ZMod (3 ^ j) :=
  ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ j)) (ZMod (3 ^ j))

/-- Compatibility of actions across a refinement step `j + 1 → j`.
-/
def CompatibleAction {j r : ℕ} {U : Type*} [Group U]
    (A_hi : SDAction (j + 1) r U) (A_lo : SDAction j r U) : Prop :=
  ∀ u t i, redZMod j (A_hi.act u t i) = A_lo.act u (fun k => redZMod j (t k)) i

/-- Reduction map `SD (j + 1) r U A_hi → SD j r U A_lo` projecting coordinates mod `3 ^ j`.
-/
def redSD {j r : ℕ} {U : Type*} [Group U]
    {A_hi : SDAction (j + 1) r U} {A_lo : SDAction j r U}
    (g : SD (j + 1) r U A_hi) : SD j r U A_lo :=
  ⟨fun i => redZMod j (g.t i), g.u⟩

/-- **Proved:** Under action compatibility, `redSD` is a group homomorphism.

**Intuition:** Projective refinement preserves group multiplication identically between
adjacent tower levels.
-/
@[unconditional]
theorem redSD_mul {j r : ℕ} {U : Type*} [Group U]
    {A_hi : SDAction (j + 1) r U} {A_lo : SDAction j r U}
    (hcompat : CompatibleAction A_hi A_lo) (g₁ g₂ : SD (j + 1) r U A_hi) :
    redSD (A_lo := A_lo) (g₁ * g₂) = redSD (A_lo := A_lo) g₁ * redSD (A_lo := A_lo) g₂ := by
  ext i
  · change redZMod j (g₁.t i + A_hi.act g₁.u g₂.t i) =
      redZMod j (g₁.t i) + A_lo.act g₁.u (fun k => redZMod j (g₂.t k)) i
    rw [map_add, hcompat]
  · rfl

lemma redSD_one {j r : ℕ} {U : Type*} [Group U]
    {A_hi : SDAction (j + 1) r U} {A_lo : SDAction j r U} :
    redSD (A_lo := A_lo) (1 : SD (j + 1) r U A_hi) = 1 := by
  ext i <;> simp [redSD]

lemma redSD_pow {j r : ℕ} {U : Type*} [Group U]
    {A_hi : SDAction (j + 1) r U} {A_lo : SDAction j r U}
    (hcompat : CompatibleAction A_hi A_lo) (g : SD (j + 1) r U A_hi) (n : ℕ) :
    redSD (A_lo := A_lo) (g ^ n) = (redSD (A_lo := A_lo) g) ^ n := by
  induction n with
  | zero => simpa using redSD_one (A_hi := A_hi) (A_lo := A_lo)
  | succ k ih => rw [pow_succ, pow_succ, redSD_mul hcompat, ih]

/-- **Proved:** `redSD` commutes with `recoverT` across every refinement step `j + 1 → j`,
explicitly matching the exponent shift `ej (j + 1) = ej j + 3 ^ j`.

**Intuition:** Translation recovery is coherent across the entire `3^j`-adic inverse system.
-/
@[unconditional]
theorem redSD_recoverT {j r : ℕ} {U : Type*} [Group U]
    {A_hi : SDAction (j + 1) r U} {A_lo : SDAction j r U}
    (hcompat : CompatibleAction A_hi A_lo) (g : SD (j + 1) r U A_hi) :
    redSD (A_lo := A_lo) (recoverT g) = recoverT (redSD (A_lo := A_lo) g) := by
  have hdelta : redSD (A_lo := A_lo) (delta g) = delta (redSD (A_lo := A_lo) g) := by
    rw [delta_eq, delta_eq]
    ext i
    · change redZMod j ((-2 : ZMod (3 ^ (j + 1))) * g.t i) =
        (-2 : ZMod (3 ^ j)) * redZMod j (g.t i)
      rw [map_mul, map_neg, map_ofNat]
    · rfl
  unfold recoverT
  rw [redSD_pow hcompat, hdelta, ej_step j, pow_add, delta_eq, SD.pure_pow_pow_three, mul_one]

/-- **Proved:** `redSD` commutes with `malcevProj` across every refinement step `j + 1 → j`.

**Intuition:** The Mal'cev projection on level `j + 1` projects down to the Mal'cev projection on
level `j` without level-dependent distortion.
-/
@[unconditional]
theorem redSD_malcevProj {j r : ℕ} {U : Type*} [Group U]
    {A_hi : SDAction (j + 1) r U} {A_lo : SDAction j r U}
    (g : SD (j + 1) r U A_hi) :
    redSD (A_lo := A_lo) (malcevProj g) = malcevProj (redSD (A_lo := A_lo) g) := by
  rw [malcevProj_eq, malcevProj_eq]
  ext i <;> simp [redSD]

/-- **Proved:** `redSD` commutes with `returnOp n` for every `n : ℕ` across `j + 1 → j`.

**Intuition:** Return dynamics commute strictly with projective refinement down the tower.
-/
@[unconditional]
theorem redSD_returnOp {j r : ℕ} {U : Type*} [Group U]
    {A_hi : SDAction (j + 1) r U} {A_lo : SDAction j r U}
    (n : ℕ) (g : SD (j + 1) r U A_hi) :
    redSD (A_lo := A_lo) (returnOp n g) = returnOp n (redSD (A_lo := A_lo) g) := by
  rw [returnOp_eq, returnOp_eq]
  ext i
  · change redZMod j ((n : ZMod (3 ^ (j + 1))) * g.t i) =
      (n : ZMod (3 ^ j)) * redZMod j (g.t i)
    simp
  · rfl

/-! ## Section 5: Non-Vacuous Sign-Action Tower & Negative Controls
-/

/-- The nontrivial sign action of `Multiplicative (ZMod 2)` on `Fin r → ZMod (3 ^ j)`.
-/
def signAction (j r : ℕ) : SDAction j r (Multiplicative (ZMod 2)) where
  act u t := if Multiplicative.toAdd u = 0 then t else -t
  act_one t := by simp
  act_mul u v t := by
    have hsplit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
      intro a
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    change (if Multiplicative.toAdd u + Multiplicative.toAdd v = 0 then t else -t) =
      if Multiplicative.toAdd u = 0 then
        (if Multiplicative.toAdd v = 0 then t else -t)
      else -(if Multiplicative.toAdd v = 0 then t else -t)
    rcases hsplit (Multiplicative.toAdd u) with hu | hu <;>
    rcases hsplit (Multiplicative.toAdd v) with hv | hv <;>
    simp [hu, hv, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide]
  act_add u t₁ t₂ := by
    split_ifs <;> abel
  act_neg u t := by
    split_ifs <;> simp

/-- **Proved:** The sign action of `Multiplicative (ZMod 2)` is compatible across every
refinement step `j + 1 → j`, certifying non-vacuousness of the tower hypotheses.

**Intuition:** A genuine nontrivial non-abelian dihedral-type tower satisfies all compatibility
laws at every level `j` and rank `r`.
-/
@[unconditional]
theorem signAction_compatible (j r : ℕ) :
    CompatibleAction (signAction (j + 1) r) (signAction j r) := by
  intro u t i
  change redZMod j ((if Multiplicative.toAdd u = 0 then t else -t) i) =
    (if Multiplicative.toAdd u = 0 then (fun k => redZMod j (t k))
      else -(fun k => redZMod j (t k))) i
  split_ifs <;> simp

/-- **Proved:** For every positive even modulus `M = 2 * k` (`k ≥ 1`), multiplication by `-2`
in `ZMod M` collides `0` and `M / 2` while `(0 : ZMod M) ≠ (M / 2 : ZMod M)`.

**Intuition:** Even moduli suffer an intrinsic `δ`-collision that destroys unique recovery of
translation vectors from reversal comparison.
-/
@[unconditional]
theorem even_modulus_delta_collision (k : ℕ) (hk : 0 < k) :
    (-2 : ZMod (2 * k)) * (0 : ZMod (2 * k)) =
      (-2 : ZMod (2 * k)) * (((2 * k) / 2 : ℕ) : ZMod (2 * k)) ∧
    (0 : ZMod (2 * k)) ≠ (((2 * k) / 2 : ℕ) : ZMod (2 * k)) := by
  have hdiv : (2 * k) / 2 = k := Nat.mul_div_right k (by decide)
  rw [hdiv]
  refine ⟨?_, ?_⟩
  · have hzero : ((-2 : ZMod (2 * k)) * (k : ZMod (2 * k))) = 0 := by
      rw [neg_mul]
      have hcast : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self (2 * k)
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast
      rw [hcast, neg_zero]
    simp [hzero]
  · intro heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    omega

/-- **Proved:** Concrete `δ`-collision negative controls at the even moduli `M = 2, 4, 6`.

**Intuition:** Explicit small-modulus witness that even parity breaks reversal recovery.
-/
@[unconditional]
theorem even_moduli_2_4_6_collision :
    ((-2 : ZMod 2) * 0 = (-2 : ZMod 2) * ((2 / 2 : ℕ) : ZMod 2) ∧ (0 : ZMod 2) ≠ ((2 / 2 : ℕ) : ZMod 2)) ∧
    ((-2 : ZMod 4) * 0 = (-2 : ZMod 4) * ((4 / 2 : ℕ) : ZMod 4) ∧ (0 : ZMod 4) ≠ ((4 / 2 : ℕ) : ZMod 4)) ∧
    ((-2 : ZMod 6) * 0 = (-2 : ZMod 6) * ((6 / 2 : ℕ) : ZMod 6) ∧ (0 : ZMod 6) ≠ ((6 / 2 : ℕ) : ZMod 6)) :=
  ⟨even_modulus_delta_collision 1 (by decide),
   even_modulus_delta_collision 2 (by decide),
   even_modulus_delta_collision 3 (by decide)⟩

/-- **Proved:** Using the level-1 exponent `e = 1` at level `j = 2` (`mod 9`) fails exact
recovery: `((-2 : ZMod 9) * 1) * 1 = 7` and `(7 : ZMod 9) ≠ 1`.

**Intuition:** The exponent must step from `e_1 = 1` to `e_2 = 4`; holding it fixed breaks
recovery at level `2`.
-/
@[unconditional]
theorem wrong_exponent_level2_control :
    ((-2 : ZMod 9) * (1 : ZMod 9)) * (1 : ZMod 9) = (7 : ZMod 9) ∧
    (7 : ZMod 9) ≠ (1 : ZMod 9) := by
  decide

/-- **Proved:** On `SD 1 1 (Multiplicative (ZMod 2)) (signAction 1 1)`, the naive projection
`badProj g := g * tau g` fails to be a group homomorphism.

**Intuition:** Reversing the factor order or omitting the inverse breaks multiplicativity on
non-abelian semidirect products.
-/
@[unconditional]
theorem wrong_proj_not_homomorphism :
    ∃ g₁ g₂ : SD 1 1 (Multiplicative (ZMod 2)) (signAction 1 1),
      (g₁ * g₂) * tau (g₁ * g₂) ≠ (g₁ * tau g₁) * (g₂ * tau g₂) := by
  let g₁ : SD 1 1 (Multiplicative (ZMod 2)) (signAction 1 1) :=
    ⟨fun _ => 0, Multiplicative.ofAdd (1 : ZMod 2)⟩
  let g₂ : SD 1 1 (Multiplicative (ZMod 2)) (signAction 1 1) := ⟨fun _ => 1, 1⟩
  refine ⟨g₁, g₂, ?_⟩
  intro h
  have h0 : ((g₁ * g₂) * tau (g₁ * g₂)).t 0 = ((g₁ * tau g₁) * (g₂ * tau g₂)).t 0 :=
    congrFun (congrArg SD.t h) 0
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hact_s : ∀ t : Fin 1 → ZMod 3,
      (signAction 1 1).act (Multiplicative.ofAdd (1 : ZMod 2)) t = -t := by
    intro t
    change (if (1 : ZMod 2) = 0 then t else -t) = -t
    rw [ite_eq_right h1]
  have hact_1 : ∀ t : Fin 1 → ZMod 3,
      (signAction 1 1).act 1 t = t := (signAction 1 1).act_one
  have hlhs : ((g₁ * g₂) * tau (g₁ * g₂)).t 0 = (1 : ZMod 3) := by
    simp only [g₁, g₂, tau, SD.mul_t, SD.mul_u, mul_one, hact_s, Pi.add_apply, Pi.neg_apply,
      zero_add, neg_neg]
    decide
  have hrhs : ((g₁ * tau g₁) * (g₂ * tau g₂)).t 0 = (0 : ZMod 3) := by
    have hss : (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
      change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
      rw [h11]
    simp only [g₁, g₂, tau, SD.mul_t, SD.mul_u, hact_s, hact_1, hss, Pi.add_apply, Pi.neg_apply,
      neg_zero, add_zero, add_neg_cancel, Pi.zero_apply]
  rw [hlhs, hrhs] at h0
  exact (by decide : (1 : ZMod 3) ≠ 0) h0

/-! ## Section 6: Headline Theorem
-/

/-- **Proved:** Headline bundle of the `3^j`-adic semidirect Mal'cev projection, uniform fibre
cardinality, discrete return semigroup (with mod-3 trichotomy and mod-9 periodicity), projective
refinement compatibility across `j → j + 1`, non-vacuous sign-action tower, and all three
negative controls.

**Intuition:** Collects the entire unconditional algebraic engine showing how reversal and
self-comparison isolate translations, project multiplicatively onto `U`, and refine coherently
along the `3^j`-adic tower.
-/
@[unconditional]
theorem malcev_projection_and_3adic_tower_headline :
    (∀ j : ℕ, 2 * ej j + 1 = 3 ^ j ∧ ej (j + 1) = ej j + 3 ^ j ∧
      ((-2 : ZMod (3 ^ j)) * (ej j : ZMod (3 ^ j))) = 1) ∧
    (∀ (j r : ℕ) (U : Type) [Group U] (A : SDAction j r U) (g : SD j r U A),
      delta g = ⟨(-2 : ZMod (3 ^ j)) • g.t, 1⟩ ∧
      recoverT g = ⟨g.t, 1⟩ ∧
      malcevProj g = ⟨0, g.u⟩ ∧
      malcevProj (malcevProj g) = malcevProj g ∧
      recoverT g * malcevProj g = g) ∧
    (∀ (j r : ℕ) (U : Type) [Group U] (A : SDAction j r U) (g₁ g₂ : SD j r U A),
      malcevProj (g₁ * g₂) = malcevProj g₁ * malcevProj g₂) ∧
    (∀ (j r : ℕ) (U : Type) [Group U] (A : SDAction j r U) (u : U),
      Nat.card {g : SD j r U A // (malcevProj g).u = u} = 3 ^ (r * j)) ∧
    (∀ (j r : ℕ) (U : Type) [Group U] (A : SDAction j r U) (m n : ℕ) (g : SD j r U A),
      returnOp m (returnOp n g) = returnOp (m * n) g) ∧
    (∀ (j r : ℕ) (U : Type) [Group U] (A_hi : SDAction (j + 1) r U) (A_lo : SDAction j r U),
      CompatibleAction A_hi A_lo →
      ∀ (n : ℕ) (g : SD (j + 1) r U A_hi),
        redSD (A_lo := A_lo) (recoverT g) = recoverT (redSD (A_lo := A_lo) g) ∧
        redSD (A_lo := A_lo) (malcevProj g) = malcevProj (redSD (A_lo := A_lo) g) ∧
        redSD (A_lo := A_lo) (returnOp n g) = returnOp n (redSD (A_lo := A_lo) g)) ∧
    (∀ j r : ℕ, CompatibleAction (signAction (j + 1) r) (signAction j r)) ∧
    (((-2 : ZMod 2) * 0 = (-2 : ZMod 2) * ((2 / 2 : ℕ) : ZMod 2) ∧ (0 : ZMod 2) ≠ ((2 / 2 : ℕ) : ZMod 2)) ∧
      ((-2 : ZMod 4) * 0 = (-2 : ZMod 4) * ((4 / 2 : ℕ) : ZMod 4) ∧ (0 : ZMod 4) ≠ ((4 / 2 : ℕ) : ZMod 4)) ∧
      ((-2 : ZMod 6) * 0 = (-2 : ZMod 6) * ((6 / 2 : ℕ) : ZMod 6) ∧ (0 : ZMod 6) ≠ ((6 / 2 : ℕ) : ZMod 6))) ∧
    (((-2 : ZMod 9) * (1 : ZMod 9)) * (1 : ZMod 9) = (7 : ZMod 9) ∧ (7 : ZMod 9) ≠ (1 : ZMod 9)) ∧
    (∃ g₁ g₂ : SD 1 1 (Multiplicative (ZMod 2)) (signAction 1 1),
      (g₁ * g₂) * tau (g₁ * g₂) ≠ (g₁ * tau g₁) * (g₂ * tau g₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, even_moduli_2_4_6_collision,
    wrong_exponent_level2_control, wrong_proj_not_homomorphism⟩
  · intro j
    exact ⟨two_mul_ej_add_one j, ej_step j, neg_two_mul_ej_zmod j⟩
  · intro j r U _ A g
    exact ⟨delta_eq g, recoverT_eq g, malcevProj_eq g, malcevProj_idem g,
      recoverT_mul_malcevProj g⟩
  · intro j r U _ A g₁ g₂
    exact malcevProj_mul g₁ g₂
  · intro j r U _ A u
    exact malcevProj_fibre_nat_card (A := A) u
  · intro j r U _ A m n g
    exact returnOp_mul m n g
  · intro j r U _ A_hi A_lo hcompat n g
    exact ⟨redSD_recoverT hcompat g, redSD_malcevProj g, redSD_returnOp n g⟩
  · intro j r
    exact signAction_compatible j r

end UniversalRelativityCert.Arithmetic.MalcevProjectionAnd3AdicTower
