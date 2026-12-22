import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Physics.E8LatticeCore

set_option autoImplicit false

/-!
# Complex-Scale Chevalley Exchange Lifts, `r_A - r_C` Commutator Law & Finite Group Dichotomy

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization combining the finite group dichotomy
(`Q₈ ≇ D₄` and `Q₈ × C₂ ≇ Q₈ ∘ C₄`) with the `E₈` root-level `r_A - r_C` identities and general
`ℂˣ` Cartan-torus commutator law for colour-preserving exchange lifts:
1. **Concrete Finite Group Dichotomy (`Q₈ ≇ D₄` and `Q₈ × C₂ ≇ Q₈ ∘ C₄`):**
   Constructs `Q8`, `D4`, `Q8xC2`, and the central product `Q8oC4` with verified `Group` and
   `Fintype` instances. Proves the order-4 characterization
   `orderOf x = 4 ↔ x ≠ 1 ∧ x ^ 2 ≠ 1 ∧ x ^ 4 = 1`, exact order-4 counts
   (`Q8`: `6`, `D4`: `2`, `Q8xC2`: `12`, `Q8oC4`: `8`), center cardinality `4`
   for both order-16 groups, the non-isomorphisms `IsEmpty (Q8 ≃* D4)` and
   `IsEmpty (Q8xC2 ≃* Q8oC4)`, and the defining generator / `ω = g₀ g₁ g₂` centrality contrast
   (`ω ∈ Z(Q₈ × C₂)` versus `ω ∉ Z(Q₈ ∘ C₄)`).
2. **Exact `E₈` `r_A - r_C` Root-Level Identities (Pairs `0, 1, 5`):**
   Encodes the `2×`-scaled integer coordinates `rA, rC, x0, y0, x1, y1, x5, y5 : Fin 8 → ℤ`,
   the pairing `ip4 u v = ∑ i, u i * v i`, reflections `refl r v`, and pair-swap involutions
   `pairW x y v = refl x (refl y v)`. Verifies `x_k + y_k = rA - rC`, `ip4 x_k y_k = 0`, all
   cross-pair inner products equal to `4` (`⟨·,·⟩ = +1`), `ip4 x_k rA = ip4 y_k rA = 4`,
   `ip4 x_k rC = ip4 y_k rC = -4`, `W_a(x_b) = -y_b`, `W_a(y_b) = -x_b` (`a ≠ b`),
   `W_k(rA) = rC`, `W_k(rC) = rA`, `W_k(rA + rC) = rA + rC`, `W_k(rA - rC) = -(rA - rC)`,
   the self-adjointness and involution properties of `refl` / `pairW` on vectors with `4 ∣ ip4 r v`,
   and the explicit `E₈` root `α₁ = ![-2, 0, 0, 0, 0, 0, 0, 2]` with `ip4 (rA - rC) α₁ / 4 = 1`.
3. **Exact `ℂˣ` Cartan-Torus Commutator Law & Order-2 Dichotomy:**
   Models the diagonal torus action `torusH r u α = u ^ (ip4 r α / 4)` valued in `ℂˣ`. For any
   scales `t_k, s_k : ℂˣ` with `c_k = t_k * s_k` and any lattice vector `α` with `4 ∣ ip4 x_k α`,
   `4 ∣ ip4 y_k α`, proves:
   - same-pair cancellation `(h(x_k, t) h(y_k, s)) · (h(-x_k, t) h(-y_k, s)) = 1`;
   - exact `c_k⁻¹` / `c_k` scaling of `h(x_k, t_k) h(y_k, s_k)` on `rC` and `rA`;
   - exact conjugation `W_a · h(x_b, t) h(y_b, s) · W_a⁻¹ = h(y_b, t⁻¹) h(x_b, s⁻¹)` (`a ≠ b`);
   - exact commutator torus factor equal to `h(rA - rC, c_a / c_b)` on all lattice vectors `α`
     divisible by `4` under `x_a, y_a, x_b, y_b`;
   - order-dividing-2 characterization: `h(rA - rC, u)` squares to `1` on all `α` with
     `4 ∣ ip4 (rA - rC) α` iff `u = 1 ∨ u = -1`;
   - infinite order for `unitTwo = 2 : ℂˣ`: `h(rA - rC, unitTwo)` acts on `rA` by `4`, and
     `(4 : ℂ) ^ n ≠ 1` for all `n ≥ 1`.

**Intuition:** Scaling exchange lifts by complex Cartan-torus elements `h(x_k, t_k) h(y_k, s_k)`
preserves their squares while shifting pairwise commutators by `h(r_A - r_C, c_a / c_b)`, so
only `c_a / c_b = ±1` keeps the lifted exchange group of order `16` (`Q₈ × C₂` vs. `Q₈ ∘ C₄`),
matching the sharp finite-group dichotomy between `Q₈` and `D₄`.

* **Scope:** Section 1 treats explicit finite groups of orders `8` and `16`; Section 2
  treats the `2×`-scaled `E₈` root-lattice coordinates of `rA, rC` and three orthogonal exchange
  pairs; Section 3 models the diagonal torus and monomial root-space action on `Vec8 → ℂˣ`.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations. Interpreting complex-scale torus twists as physical holonomy
  or phase choices remains prospective and requires derivation from the founding datum.
-/

namespace UniversalRelativityCert.Physics.ChevalleyLiftDichotomyQ8C2

open scoped BigOperators

/-! ## Section 1: Concrete Finite Group Dichotomy (`Q₈ ≇ D₄` and `Q₈ × C₂ ≇ Q₈ ∘ C₄`) -/

/-- Exact characterization of elements of order `4` in any group. -/
private lemma orderOf_eq_four_iff {G : Type*} [Group G] (x : G) :
    orderOf x = 4 ↔ x ≠ 1 ∧ x ^ 2 ≠ 1 ∧ x ^ 4 = 1 := by
  constructor
  · intro h
    refine ⟨?_, ?_, by rw [← h]; exact pow_orderOf_eq_one x⟩
    · intro hx1
      have h1 : orderOf x = 1 := by simp [hx1]
      omega
    · intro hx2
      have hdiv : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
      rw [h] at hdiv
      norm_num at hdiv
  · rintro ⟨h1, h2, h4⟩
    have hdiv : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one h4
    have hpos : 0 < orderOf x :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, h4⟩)
    have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdiv
    interval_cases ho : orderOf x
    · exact absurd (orderOf_eq_one_iff.mp ho) h1
    · exfalso; apply h2; rw [← ho]; exact pow_orderOf_eq_one x
    · norm_num at hdiv
    · rfl

/-- Quaternion group `Q₈ = {±1, ±i, ±j, ±k}` encoded as `(neg : Bool, unit : Fin 4)`. -/
@[ext]
structure Q8 where
  neg : Bool
  unit : Fin 4
  deriving DecidableEq, Repr

instance : Fintype Q8 where
  elems := Finset.univ.map ⟨fun p : Bool × Fin 4 => ⟨p.1, p.2⟩,
    fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by cases h; rfl⟩
  complete := fun ⟨a, b⟩ => Finset.mem_map.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩

namespace Q8

/-- Unsigned unit multiplication table on `{1, i, j, k}` returning `(sign, unit)`. -/
def unitMul : Fin 4 → Fin 4 → Bool × Fin 4
  | 0, u => (false, u)
  | 1, 0 => (false, 1)
  | 2, 0 => (false, 2)
  | 3, 0 => (false, 3)
  | 1, 1 => (true, 0)
  | 1, 2 => (false, 3)
  | 1, 3 => (true, 2)
  | 2, 1 => (true, 3)
  | 2, 2 => (true, 0)
  | 2, 3 => (false, 1)
  | 3, 1 => (false, 2)
  | 3, 2 => (true, 1)
  | 3, 3 => (true, 0)

def one : Q8 := ⟨false, 0⟩
def neg1 : Q8 := ⟨true, 0⟩
def gi : Q8 := ⟨false, 1⟩
def gj : Q8 := ⟨false, 2⟩
def gk : Q8 := ⟨false, 3⟩

def mul (a b : Q8) : Q8 :=
  let p := unitMul a.unit b.unit
  ⟨xor a.neg (xor b.neg p.1), p.2⟩

def inv (a : Q8) : Q8 :=
  ⟨if a.unit = 0 then a.neg else !a.neg, a.unit⟩

instance : Group Q8 where
  mul := mul
  one := one
  inv := inv
  mul_assoc := by
    rintro ⟨s1, u1⟩ ⟨s2, u2⟩ ⟨s3, u3⟩
    fin_cases u1 <;> fin_cases u2 <;> fin_cases u3 <;>
      cases s1 <;> cases s2 <;> cases s3 <;> rfl
  one_mul := by rintro ⟨s, u⟩; fin_cases u <;> cases s <;> rfl
  mul_one := by rintro ⟨s, u⟩; fin_cases u <;> cases s <;> rfl
  inv_mul_cancel := by rintro ⟨s, u⟩; fin_cases u <;> cases s <;> rfl

lemma neg1_mul (a : Q8) : neg1 * a = ⟨!a.neg, a.unit⟩ := by
  cases a with | mk s u => fin_cases u <;> cases s <;> rfl

lemma mul_neg1 (a : Q8) : a * neg1 = ⟨!a.neg, a.unit⟩ := by
  cases a with | mk s u => fin_cases u <;> cases s <;> rfl

lemma neg1_comm (a : Q8) : neg1 * a = a * neg1 := by rw [neg1_mul, mul_neg1]

lemma neg1_sq : neg1 * neg1 = 1 := rfl

lemma mul_neg1_right_assoc (a b : Q8) : a * (b * neg1) = a * b * neg1 := by
  rw [mul_assoc]

end Q8

/-- Dihedral group `D₄` of order `8` encoded as `(flip : Bool, rot : Fin 4)` (`r^k`, `s r^k`). -/
@[ext]
structure D4 where
  flip : Bool
  rot : Fin 4
  deriving DecidableEq, Repr

instance : Fintype D4 where
  elems := Finset.univ.map ⟨fun p : Bool × Fin 4 => ⟨p.1, p.2⟩,
    fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by cases h; rfl⟩
  complete := fun ⟨a, b⟩ => Finset.mem_map.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩

namespace D4

def r : D4 := ⟨false, 1⟩
def s : D4 := ⟨true, 0⟩

def mul (a b : D4) : D4 :=
  match a.flip, b.flip with
  | false, false => ⟨false, a.rot + b.rot⟩
  | false, true  => ⟨true, b.rot - a.rot⟩
  | true,  false => ⟨true, a.rot + b.rot⟩
  | true,  true  => ⟨false, b.rot - a.rot⟩

def inv (a : D4) : D4 :=
  if a.flip then a else ⟨false, -a.rot⟩

instance : Group D4 where
  mul := mul
  one := ⟨false, 0⟩
  inv := inv
  mul_assoc := by
    rintro ⟨f1, r1⟩ ⟨f2, r2⟩ ⟨f3, r3⟩
    cases f1 <;> cases f2 <;> cases f3 <;>
      fin_cases r1 <;> fin_cases r2 <;> fin_cases r3 <;> rfl
  one_mul := by rintro ⟨f, k⟩; cases f <;> fin_cases k <;> rfl
  mul_one := by rintro ⟨f, k⟩; cases f <;> fin_cases k <;> rfl
  inv_mul_cancel := by rintro ⟨f, k⟩; cases f <;> fin_cases k <;> rfl

/-- **Proved:** The generators `r` and `s` of `D4` satisfy `r ^ 4 = 1`, `s ^ 2 = 1`, and
`s * r * s = r⁻¹`. -/
@[unconditional]
theorem d4_defining_relations :
    r ^ 4 = 1 ∧ s ^ 2 = 1 ∧ s * r * s = r⁻¹ := by decide

end D4

/-- Direct product `Q₈ × C₂` of order `16` on `Q8 × Bool` with `xor`. -/
@[ext]
structure Q8xC2 where
  q : Q8
  u : Bool
  deriving DecidableEq, Repr

instance : Fintype Q8xC2 where
  elems := Finset.univ.map ⟨fun p : Q8 × Bool => ⟨p.1, p.2⟩,
    fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by cases h; rfl⟩
  complete := fun ⟨a, b⟩ => Finset.mem_map.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩

namespace Q8xC2

def mul (a b : Q8xC2) : Q8xC2 := ⟨a.q * b.q, xor a.u b.u⟩
def one : Q8xC2 := ⟨1, false⟩
def inv (a : Q8xC2) : Q8xC2 := ⟨a.q⁻¹, a.u⟩

instance : Group Q8xC2 where
  mul := mul
  one := one
  inv := inv
  mul_assoc := fun ⟨q1, u1⟩ ⟨q2, u2⟩ ⟨q3, u3⟩ => by
    apply Q8xC2.ext
    · exact mul_assoc q1 q2 q3
    · cases u1 <;> cases u2 <;> cases u3 <;> rfl
  one_mul := fun ⟨q, u⟩ => by
    apply Q8xC2.ext
    · exact one_mul q
    · cases u <;> rfl
  mul_one := fun ⟨q, u⟩ => by
    apply Q8xC2.ext
    · exact mul_one q
    · cases u <;> rfl
  inv_mul_cancel := fun ⟨q, u⟩ => by
    apply Q8xC2.ext
    · exact inv_mul_cancel q
    · cases u <;> rfl

def z : Q8xC2 := ⟨Q8.neg1, false⟩
def g0 : Q8xC2 := ⟨Q8.gi, true⟩
def g1 : Q8xC2 := ⟨Q8.gj, true⟩
def g2 : Q8xC2 := ⟨Q8.gk, true⟩
def omega : Q8xC2 := g0 * g1 * g2

end Q8xC2

/-- Central product `Q₈ ∘ C₄` of order `16` on `Q8 × Bool` with central unit `u = true`
squaring to `-1`. -/
@[ext]
structure Q8oC4 where
  q : Q8
  u : Bool
  deriving DecidableEq, Repr

instance : Fintype Q8oC4 where
  elems := Finset.univ.map ⟨fun p : Q8 × Bool => ⟨p.1, p.2⟩,
    fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by cases h; rfl⟩
  complete := fun ⟨a, b⟩ => Finset.mem_map.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩

namespace Q8oC4

def mul (a b : Q8oC4) : Q8oC4 :=
  ⟨a.q * b.q * (if a.u && b.u then Q8.neg1 else 1), xor a.u b.u⟩

def one : Q8oC4 := ⟨1, false⟩

def inv (a : Q8oC4) : Q8oC4 :=
  ⟨if a.u then a.q⁻¹ * Q8.neg1 else a.q⁻¹, a.u⟩

instance : Group Q8oC4 where
  mul := mul
  one := one
  inv := inv
  mul_assoc := by
    rintro ⟨q1, u1⟩ ⟨q2, u2⟩ ⟨q3, u3⟩
    cases u1 <;> cases u2 <;> cases u3 <;> apply Q8oC4.ext <;> (try rfl)
    · change q1 * q2 * 1 * q3 * 1 = q1 * (q2 * q3 * 1) * 1; simp [mul_assoc]
    · change q1 * q2 * 1 * q3 * 1 = q1 * (q2 * q3 * 1) * 1; simp [mul_assoc]
    · change q1 * q2 * 1 * q3 * 1 = q1 * (q2 * q3 * 1) * 1; simp [mul_assoc]
    · change q1 * q2 * 1 * q3 * Q8.neg1 = q1 * (q2 * q3 * Q8.neg1) * 1; simp [mul_assoc]
    · change q1 * q2 * 1 * q3 * 1 = q1 * (q2 * q3 * 1) * 1; simp [mul_assoc]
    · change q1 * q2 * 1 * q3 * Q8.neg1 = q1 * (q2 * q3 * 1) * Q8.neg1; simp [mul_assoc]
    · change q1 * q2 * Q8.neg1 * q3 * 1 = q1 * (q2 * q3 * 1) * Q8.neg1
      simp [mul_assoc, Q8.neg1_comm]
    · change q1 * q2 * Q8.neg1 * q3 * 1 = q1 * (q2 * q3 * Q8.neg1) * 1
      simp [mul_assoc, Q8.neg1_comm]
  one_mul := by
    rintro ⟨q, u⟩; cases u <;> apply Q8oC4.ext <;> (try rfl) <;>
      (change 1 * q * 1 = q; simp)
  mul_one := by
    rintro ⟨q, u⟩; cases u <;> apply Q8oC4.ext <;> (try rfl) <;>
      (change q * 1 * 1 = q; simp)
  inv_mul_cancel := by
    rintro ⟨q, u⟩; cases u <;> apply Q8oC4.ext <;> (try rfl)
    · change q⁻¹ * q * 1 = 1; simp
    · change q⁻¹ * Q8.neg1 * q * Q8.neg1 = 1
      simp [mul_assoc, Q8.neg1_comm, Q8.neg1_sq]

def z : Q8oC4 := ⟨Q8.neg1, false⟩
def g0 : Q8oC4 := ⟨Q8.gi, false⟩
def g1 : Q8oC4 := ⟨1, true⟩
def g2 : Q8oC4 := ⟨Q8.gj, false⟩
def omega : Q8oC4 := g0 * g1 * g2

end Q8oC4

private def order4Count (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℕ :=
  (Finset.univ.filter fun x : G => x ≠ 1 ∧ x ^ 2 ≠ 1 ∧ x ^ 4 = 1).card

private lemma order4Count_eq_of_mulEquiv {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] (e : G ≃* H) :
    order4Count G = order4Count H := by
  unfold order4Count
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← orderOf_eq_four_iff] at hx ⊢
    simpa [orderOf_injective e.toMonoidHom e.injective x] using hx
  · intro x _ y _ h; exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← orderOf_eq_four_iff] at hy ⊢
    simpa [orderOf_injective e.symm.toMonoidHom e.symm.injective y] using hy

/-- **Proved:** `Q₈` has exactly `6` elements of order `4` while `D₄` has exactly `2`.

**Intuition:** Both groups have order `8`, yet their element-order histograms separate them
immediately without choosing generators. -/
@[unconditional]
theorem q8_d4_order4_counts :
    order4Count Q8 = 6 ∧ order4Count D4 = 2 := by
  exact ⟨by decide, by decide⟩

/-- **Proved:** There is no group isomorphism between `Q₈` and `D₄`.

**Intuition:** The quaternion and dihedral groups of order `8` are genuinely non-isomorphic. -/
@[unconditional]
theorem q8_not_iso_d4 : IsEmpty (Q8 ≃* D4) := by
  refine ⟨fun e => ?_⟩
  have h := order4Count_eq_of_mulEquiv e
  rw [q8_d4_order4_counts.1, q8_d4_order4_counts.2] at h
  norm_num at h

/-- **Proved:** `Q₈ × C₂` has order-4 count `12` while `Q₈ ∘ C₄` has order-4 count `8`, and both
have order `16` and center cardinality `4`.

**Intuition:** The direct and central products share order and center size yet split cleanly by
element-order histogram (`1/3/12` versus `1/7/8`). -/
@[unconditional]
theorem q8xc2_q8oc4_counts :
    Fintype.card Q8xC2 = 16 ∧ Fintype.card Q8oC4 = 16 ∧
    order4Count Q8xC2 = 12 ∧ order4Count Q8oC4 = 8 ∧
    (Finset.univ.filter fun x : Q8xC2 => ∀ y : Q8xC2, x * y = y * x).card = 4 ∧
    (Finset.univ.filter fun x : Q8oC4 => ∀ y : Q8oC4, x * y = y * x).card = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Proved:** There is no group isomorphism between `Q₈ × C₂` and `Q₈ ∘ C₄`.

**Intuition:** The uniform-sign (`u = +1`) and alternating-sign (`u = -1`) order-16 lifts lie in
distinct isomorphism classes. -/
@[unconditional]
theorem q8xc2_not_iso_q8oc4 : IsEmpty (Q8xC2 ≃* Q8oC4) := by
  refine ⟨fun e => ?_⟩
  have h := order4Count_eq_of_mulEquiv e
  rw [q8xc2_q8oc4_counts.2.2.1, q8xc2_q8oc4_counts.2.2.2.1] at h
  norm_num at h

/-- **Proved:** In `Q₈ × C₂`, the generators `g₀, g₁, g₂` square to central `z`, pairwise
commutators equal `z`, and `ω = g₀ g₁ g₂ = (-1, true)` is a central involution.

**Intuition:** In the uniform `Q₈ × C₂` lift, the triple product `ω` commutes with every element
of the lifted exchange group. -/
@[unconditional]
theorem q8xc2_generators_and_central_omega :
    Q8xC2.g0 ^ 2 = Q8xC2.z ∧ Q8xC2.g1 ^ 2 = Q8xC2.z ∧ Q8xC2.g2 ^ 2 = Q8xC2.z ∧
    Q8xC2.z ^ 2 = 1 ∧ (∀ x : Q8xC2, Q8xC2.z * x = x * Q8xC2.z) ∧
    Q8xC2.g0 * Q8xC2.g1 * Q8xC2.g0⁻¹ * Q8xC2.g1⁻¹ = Q8xC2.z ∧
    Q8xC2.g0 * Q8xC2.g2 * Q8xC2.g0⁻¹ * Q8xC2.g2⁻¹ = Q8xC2.z ∧
    Q8xC2.g1 * Q8xC2.g2 * Q8xC2.g1⁻¹ * Q8xC2.g2⁻¹ = Q8xC2.z ∧
    Q8xC2.omega = ⟨Q8.neg1, true⟩ ∧
    Q8xC2.omega * Q8xC2.omega = 1 ∧
    (∀ x : Q8xC2, Q8xC2.omega * x = x * Q8xC2.omega) := by
  decide

/-- **Proved:** In `Q₈ ∘ C₄`, the generators `g₀ = (i, false), g₁ = (1, true), g₂ = (j, false)`
square to central `z`, satisfy `[g₀, g₁] = [g₁, g₂] = 1` and `[g₀, g₂] = z`, and
`ω = g₀ g₁ g₂ = (k, true)` is a non-central involution (`g₀ * ω ≠ ω * g₀`).

**Intuition:** In the central-product `Q₈ ∘ C₄` lift, `ω` drops out of the center while remaining
an involution. -/
@[unconditional]
theorem q8oc4_generators_and_noncentral_omega :
    Q8oC4.g0 ^ 2 = Q8oC4.z ∧ Q8oC4.g1 ^ 2 = Q8oC4.z ∧ Q8oC4.g2 ^ 2 = Q8oC4.z ∧
    Q8oC4.z ^ 2 = 1 ∧ (∀ x : Q8oC4, Q8oC4.z * x = x * Q8oC4.z) ∧
    Q8oC4.g0 * Q8oC4.g1 * Q8oC4.g0⁻¹ * Q8oC4.g1⁻¹ = 1 ∧
    Q8oC4.g1 * Q8oC4.g2 * Q8oC4.g1⁻¹ * Q8oC4.g2⁻¹ = 1 ∧
    Q8oC4.g0 * Q8oC4.g2 * Q8oC4.g0⁻¹ * Q8oC4.g2⁻¹ = Q8oC4.z ∧
    Q8oC4.omega = ⟨Q8.gk, true⟩ ∧
    Q8oC4.omega * Q8oC4.omega = 1 ∧
    Q8oC4.g0 * Q8oC4.omega ≠ Q8oC4.omega * Q8oC4.g0 := by
  decide

/-! ## Section 2: Exact `E₈` `r_A - r_C` Root-Level Identities -/

abbrev Vec8 := Fin 8 → ℤ

export UniversalRelativityCert.Physics.E8LatticeCore (ip4 rA rC)

/-- Weyl reflection in a root `r` (`ip4 r r = 8`): `refl r v = v - (ip4 r v / 4) • r`. -/
def refl (r v : Vec8) : Vec8 := v - fun i => (ip4 r v / 4) * r i

/-- Composite pair-swap Weyl transformation `W(x, y) = s_x ∘ s_y`. -/
def pairW (x y v : Vec8) : Vec8 := refl x (refl y v)
def x0 : Vec8 := ![-2,  0,  0,  0,  0,  0, -2, 0]
def y0 : Vec8 := ![ 1,  1, -1,  1, -1, -1, -1, 1]
def x1 : Vec8 := ![-1, -1, -1,  1, -1, -1, -1, 1]
def y1 : Vec8 := ![ 0,  2,  0,  0,  0,  0, -2, 0]
def x5 : Vec8 := ![-1,  1,  1,  1, -1, -1, -1, 1]
def y5 : Vec8 := ![ 0,  0, -2,  0,  0,  0, -2, 0]
def alpha1 : Vec8 := ![-2, 0, 0, 0, 0, 0, 0, 2]

def pairX : Fin 3 → Vec8
  | 0 => x0
  | 1 => x1
  | 2 => x5

def pairY : Fin 3 → Vec8
  | 0 => y0
  | 1 => y1
  | 2 => y5

/-- **Proved:** Exact `r_A - r_C` decomposition, orthogonality, cross-pair inner products,
pair-swap actions, and `r_A ↔ r_C` exchange identities for Pairs `0, 1, 5`.

**Intuition:** Every exchange pair `(x_k, y_k)` splits the same root difference `r_A - r_C`,
while each `W_a` negates and swaps the other pairs, forcing `c_a = t_a s_a` to appear intact. -/
@[unconditional]
theorem e8_ra_minus_rc_root_identities :
    (∀ k : Fin 3, pairX k + pairY k = rA - rC) ∧
    (∀ k : Fin 3, ip4 (pairX k) (pairX k) = 8 ∧ ip4 (pairY k) (pairY k) = 8) ∧
    ip4 rA rA = 8 ∧ ip4 rC rC = 8 ∧ ip4 rA rC = 0 ∧
    (∀ k : Fin 3, ip4 (pairX k) (pairY k) = 0) ∧
    (∀ a b : Fin 3, a ≠ b →
      ip4 (pairX a) (pairX b) = 4 ∧ ip4 (pairX a) (pairY b) = 4 ∧
      ip4 (pairY a) (pairX b) = 4 ∧ ip4 (pairY a) (pairY b) = 4) ∧
    (∀ k : Fin 3, ip4 (pairX k) rA = 4 ∧ ip4 (pairY k) rA = 4 ∧
      ip4 (pairX k) rC = -4 ∧ ip4 (pairY k) rC = -4) ∧
    (∀ a b : Fin 3, a ≠ b →
      pairW (pairX a) (pairY a) (pairX b) = -(pairY b) ∧
      pairW (pairX a) (pairY a) (pairY b) = -(pairX b)) ∧
    (∀ k : Fin 3,
      pairW (pairX k) (pairY k) (pairX k) = -(pairX k) ∧
      pairW (pairX k) (pairY k) (pairY k) = -(pairY k) ∧
      pairW (pairX k) (pairY k) rA = rC ∧
      pairW (pairX k) (pairY k) rC = rA ∧
      pairW (pairX k) (pairY k) (rA + rC) = rA + rC ∧
      pairW (pairX k) (pairY k) (rA - rC) = -(rA - rC)) := by
  decide

export UniversalRelativityCert.Physics.E8LatticeCore (ip4_comm ip4_add_left ip4_neg_left)

lemma ip4_sub_left (u v w : Vec8) : ip4 (u - v) w = ip4 u w - ip4 v w := by
  simp only [ip4, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma ip4_smul_left (c : ℤ) (u v : Vec8) : ip4 (fun i => c * u i) v = c * ip4 u v := by
  simp only [ip4, mul_assoc, Finset.mul_sum]

lemma ip4_refl_neg {r v : Vec8} (hr : ip4 r r = 8) (hdiv : 4 ∣ ip4 r v) :
    ip4 r (refl r v) = -ip4 r v := by
  have h1 : ip4 (refl r v) r = ip4 v r - (ip4 r v / 4) * ip4 r r := by
    unfold refl
    rw [ip4_sub_left, ip4_smul_left]
  rw [ip4_comm r (refl r v), h1, ip4_comm v r, hr]
  obtain ⟨k, hk⟩ := hdiv
  omega

lemma refl_involutive {r v : Vec8} (hr : ip4 r r = 8) (hdiv : 4 ∣ ip4 r v) :
    refl r (refl r v) = v := by
  ext i
  unfold refl
  have hneg := ip4_refl_neg hr hdiv
  change v i - ip4 r v / 4 * r i - ip4 r (refl r v) / 4 * r i = v i
  rw [hneg]
  obtain ⟨k, hk⟩ := hdiv
  have hq1 : 4 * k / 4 = k := by omega
  have hq2 : -(4 * k) / 4 = -k := by omega
  rw [hk, hq1, hq2]; ring

lemma ip4_refl_adj {r u v : Vec8} (hru : 4 ∣ ip4 r u) (hrv : 4 ∣ ip4 r v) :
    ip4 (refl r u) v = ip4 u (refl r v) := by
  rw [ip4_comm u (refl r v)]
  unfold refl
  rw [ip4_sub_left, ip4_smul_left, ip4_sub_left, ip4_smul_left, ip4_comm v u]
  obtain ⟨a, ha⟩ := hru
  obtain ⟨b, hb⟩ := hrv
  rw [ha, hb]
  have hqa : 4 * a / 4 = a := by omega
  have hqb : 4 * b / 4 = b := by omega
  rw [hqa, hqb]; ring

lemma ip4_pairW_adj {x y u v : Vec8}
    (hxy : ip4 x y = 0)
    (hxu : 4 ∣ ip4 x u) (hyu : 4 ∣ ip4 y u)
    (hxv : 4 ∣ ip4 x v) (hyv : 4 ∣ ip4 y v) :
    ip4 (pairW x y u) v = ip4 u (pairW x y v) := by
  have horth : ∀ {a b w : Vec8}, ip4 a b = 0 → ip4 b (refl a w) = ip4 b w := by
    intro a b w hab
    rw [ip4_comm]; unfold refl; rw [ip4_sub_left, ip4_smul_left, hab, ip4_comm w b]; ring
  have hyx : ip4 y x = 0 := by rw [ip4_comm, hxy]
  have hx_ryu : 4 ∣ ip4 x (refl y u) := by rwa [horth hyx]
  have hy_rxv : 4 ∣ ip4 y (refl x v) := by rwa [horth hxy]
  have hcomm : refl x (refl y v) = refl y (refl x v) := by
    ext i
    have h1 : ip4 x (refl y v) = ip4 x v := horth hyx
    have h2 : ip4 y (refl x v) = ip4 y v := horth hxy
    change v i - (ip4 y v / 4) * y i - (ip4 x (refl y v) / 4) * x i =
      v i - (ip4 x v / 4) * x i - (ip4 y (refl x v) / 4) * y i
    rw [h1, h2]; ring
  unfold pairW
  rw [ip4_refl_adj hx_ryu hxv, ip4_refl_adj hyu hy_rxv, hcomm]

/-- **Proved:** The explicit `E₈` root `α₁ = ![-2, 0, 0, 0, 0, 0, 0, 2]` has `ip4 α₁ α₁ = 8` and
`ip4 (rA - rC) α₁ / 4 = 1`, while `rA` and `rC` give `±2`.

**Intuition:** Because `⟨r_A - r_C, α⟩` attains `+1` on an `E₈` root, `h(r_A - r_C, u)` has order
dividing `2` iff `u = ±1`. -/
@[unconditional]
theorem ra_minus_rc_root_pairings :
    ip4 alpha1 alpha1 = 8 ∧
    ip4 (rA - rC) alpha1 / 4 = 1 ∧
    ip4 (rA - rC) rA / 4 = 2 ∧
    ip4 (rA - rC) rC / 4 = -2 := by
  decide

/-! ## Section 3: Exact `ℂˣ` Cartan-Torus Commutator Law & Order-2 Dichotomy -/

/-- Cartan-torus diagonal character `h(r, u)(α) = u ^ (ip4 r α / 4)` valued in `ℂˣ`. -/
def torusH (r : Vec8) (u : ℂˣ) (α : Vec8) : ℂˣ := u ^ (ip4 r α / 4)

lemma torusH_mul_val (r : Vec8) (u v : ℂˣ) (α : Vec8) :
    torusH r (u * v) α = torusH r u α * torusH r v α := by
  unfold torusH; exact mul_zpow u v (ip4 r α / 4)

lemma torusH_inv_val (r : Vec8) (u : ℂˣ) (α : Vec8) :
    torusH r u⁻¹ α = (torusH r u α)⁻¹ := by
  unfold torusH; exact inv_zpow u (ip4 r α / 4)

lemma torusH_neg_root (r : Vec8) (u : ℂˣ) (α : Vec8) (hdiv : 4 ∣ ip4 r α) :
    torusH (-r) u α = torusH r u⁻¹ α := by
  obtain ⟨k, hk⟩ := hdiv
  unfold torusH
  rw [ip4_neg_left, hk, show 4 * k / 4 = k by omega, show -(4 * k) / 4 = -k by omega,
    zpow_neg, inv_zpow]

/-- **Proved:** Weyl conjugation of a single torus character `h(r, u)` by any map `W` satisfying
`ip4 r (W α) = ip4 s α` yields `h(s, u)` on `α`. -/
@[unconditional]
theorem torusH_conj_by_weyl {r s : Vec8} {W : Vec8 → Vec8} (u : ℂˣ) (α : Vec8)
    (hW : ip4 r (W α) = ip4 s α) :
    torusH r u (W α) = torusH s u α := by
  unfold torusH; rw [hW]

/-- **Proved:** For distinct exchange pairs `a ≠ b`, composing `h(x_b, t) * h(y_b, s)` with the
pair-swap `pairW (pairX a) (pairY a)` produces `h(y_b, t⁻¹) * h(x_b, s⁻¹)` on any lattice vector
divisible by `4` under `x_a, y_a, x_b, y_b`.

**Intuition:** Because `W_a` swaps and negates `(x_b, y_b)`, conjugating a twisted exchange lift
exchanges the roles of `t_b` and `s_b` and inverts both exponents. -/
@[unconditional]
theorem torus_twist_cross_conjugation
    (a b : Fin 3) (hab : a ≠ b) (t s : ℂˣ) (α : Vec8)
    (hdaX : 4 ∣ ip4 (pairX a) α) (hdaY : 4 ∣ ip4 (pairY a) α)
    (hdbX : 4 ∣ ip4 (pairX b) α) (hdbY : 4 ∣ ip4 (pairY b) α) :
    torusH (pairX b) t (pairW (pairX a) (pairY a) α) *
      torusH (pairY b) s (pairW (pairX a) (pairY a) α) =
    torusH (pairY b) t⁻¹ α * torusH (pairX b) s⁻¹ α := by
  have hid := e8_ra_minus_rc_root_identities
  have hxy : ip4 (pairX a) (pairY a) = 0 := hid.2.2.2.2.2.1 a
  have hcross := hid.2.2.2.2.2.2.1 a b hab
  have hswap := hid.2.2.2.2.2.2.2.2.1 a b hab
  have hdiv_xa_xb : 4 ∣ ip4 (pairX a) (pairX b) := by rw [hcross.1]
  have hdiv_ya_xb : 4 ∣ ip4 (pairY a) (pairX b) := by rw [hcross.2.2.1]
  have hdiv_xa_yb : 4 ∣ ip4 (pairX a) (pairY b) := by rw [hcross.2.1]
  have hdiv_ya_yb : 4 ∣ ip4 (pairY a) (pairY b) := by rw [hcross.2.2.2]
  have h1 : ip4 (pairX b) (pairW (pairX a) (pairY a) α) = ip4 (-(pairY b)) α := by
    rw [← ip4_pairW_adj hxy hdiv_xa_xb hdiv_ya_xb hdaX hdaY, hswap.1]
  have h2 : ip4 (pairY b) (pairW (pairX a) (pairY a) α) = ip4 (-(pairX b)) α := by
    rw [← ip4_pairW_adj hxy hdiv_xa_yb hdiv_ya_yb hdaX hdaY, hswap.2]
  rw [torusH_conj_by_weyl t α h1, torusH_conj_by_weyl s α h2,
    torusH_neg_root (pairY b) t α hdbY, torusH_neg_root (pairX b) s α hdbX]

/-- **Proved:** Two-root torus twist `h(x_k, t) * h(y_k, s)` cancels identically against
`h(-x_k, t) * h(-y_k, s)` on any vector divisible by `4` under `x_k` and `y_k`.

**Intuition:** `W_k(x_k) = -x_k, W_k(y_k) = -y_k` guarantees `Ŵ_k(t, s)² = Ŵ_k(1, 1)²` for every
complex scale pair `(t, s) ∈ (ℂˣ)²`, while `W_a(x_b) = -y_b, W_a(y_b) = -x_b` binds `t_k` and `s_k`
into the single product `c_k = t_k * s_k`. -/
@[unconditional]
theorem torus_twist_square_and_cross_conjugation
    (k : Fin 3) (t s : ℂˣ) (α : Vec8)
    (hdivX : 4 ∣ ip4 (pairX k) α) (hdivY : 4 ∣ ip4 (pairY k) α) :
    (torusH (pairX k) t α * torusH (pairY k) s α) *
      (torusH (-(pairX k)) t α * torusH (-(pairY k)) s α) = 1 := by
  obtain ⟨kx, hkx⟩ := hdivX
  obtain ⟨ky, hky⟩ := hdivY
  unfold torusH
  rw [ip4_neg_left, ip4_neg_left, hkx, hky]
  have hqx : 4 * kx / 4 = kx := by omega
  have hqy : 4 * ky / 4 = ky := by omega
  have hnqx : -(4 * kx) / 4 = -kx := by omega
  have hnqy : -(4 * ky) / 4 = -ky := by omega
  rw [hqx, hqy, hnqx, hnqy, zpow_neg, zpow_neg]
  calc
    t ^ kx * s ^ ky * ((t ^ kx)⁻¹ * (s ^ ky)⁻¹)
      = (t ^ kx * (t ^ kx)⁻¹) * (s ^ ky * (s ^ ky)⁻¹) := mul_mul_mul_comm _ _ _ _
    _ = 1 := by simp

/-- **Proved:** Exact `c_k⁻¹` and `c_k` scaling of `Ŵ_k(t_k, s_k)` on `E_{rA}` and `E_{rC}`.

**Intuition:** Twisting `Ŵ_k` by `h(x_k, t_k) h(y_k, s_k)` multiplies the `r_A → r_C` transition
by `c_k⁻¹` and the `r_C → r_A` transition by `c_k`, where `c_k = t_k s_k`. -/
@[unconditional]
theorem torus_twist_rA_rC_scaling (k : Fin 3) (t s : ℂˣ) :
    torusH (pairX k) t rC * torusH (pairY k) s rC = (t * s)⁻¹ ∧
    torusH (pairX k) t rA * torusH (pairY k) s rA = t * s := by
  have h := e8_ra_minus_rc_root_identities.2.2.2.2.2.2.2.1 k
  unfold torusH
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  constructor
  · norm_num; exact mul_comm _ _
  · norm_num

/-- **Proved:** Exact `r_A - r_C` commutator torus factor for any pair `a, b` and any
complex scales `t_a, s_a, t_b, s_b ∈ ℂˣ` with `c_a = t_a s_a` and `c_b = t_b s_b`:
the torus factor in `[Ŵ_a(t_a, s_a), Ŵ_b(t_b, s_b)] = factor · [Ŵ_a(1, 1), Ŵ_b(1, 1)]`
equals `h(rA - rC, c_a / c_b)` on every vector `α` with `4 ∣ ip4 x_k α`, `4 ∣ ip4 y_k α`.

**Intuition:** In the commutator `A B A⁻¹ B⁻¹`, the individual parameters `t_k, s_k` collapse
identically into `c_k = t_k s_k`, shifting every pairwise commutator by `h(r_A - r_C, c_a / c_b)`. -/
@[unconditional]
theorem torus_commutator_ra_minus_rc_law
    (a b : Fin 3) (ta sa tb sb : ℂˣ) (α : Vec8)
    (hdaX : 4 ∣ ip4 (pairX a) α) (hdaY : 4 ∣ ip4 (pairY a) α)
    (hdbX : 4 ∣ ip4 (pairX b) α) (hdbY : 4 ∣ ip4 (pairY b) α) :
    let h := fun r u => torusH r u α
    (h (pairX a) ta * h (pairY a) sa) *
    (h (-(pairY b)) tb * h (-(pairX b)) sb) *
    (h (-(pairY a)) ta⁻¹ * h (-(pairX a)) sa⁻¹) *
    (h (pairX b) tb⁻¹ * h (pairY b) sb⁻¹) =
    h (rA - rC) ((ta * sa) / (tb * sb)) := by
  intro h
  have hsumA := e8_ra_minus_rc_root_identities.1 a
  have hsumB := e8_ra_minus_rc_root_identities.1 b
  obtain ⟨kxa, hkxa⟩ := hdaX
  obtain ⟨kya, hkya⟩ := hdaY
  obtain ⟨kxb, hkxb⟩ := hdbX
  obtain ⟨kyb, hkyb⟩ := hdbY
  have hdiffA : ip4 (rA - rC) α = 4 * (kxa + kya) := by
    rw [← hsumA, ip4_add_left, hkxa, hkya]; ring
  have hdiffB : ip4 (rA - rC) α = 4 * (kxb + kyb) := by
    rw [← hsumB, ip4_add_left, hkxb, hkyb]; ring
  have hks : kxa + kya = kxb + kyb := by omega
  dsimp only [h, torusH]
  simp only [ip4_neg_left, hkxa, hkya, hkxb, hkyb, hdiffA]
  have q1 : ∀ m : ℤ, 4 * m / 4 = m := fun m => by omega
  have q2 : ∀ m : ℤ, -(4 * m) / 4 = -m := fun m => by omega
  simp only [q1, q2, zpow_neg, inv_zpow, inv_inv, div_eq_mul_inv, mul_zpow]
  have hpow : ∀ (x : ℂˣ) (m n : ℤ), x ^ m * x ^ n = x ^ (m + n) :=
    fun x m n => (zpow_add x m n).symm
  have hpowi : ∀ (x : ℂˣ) (m n : ℤ), (x ^ m)⁻¹ * (x ^ n)⁻¹ = (x ^ (m + n))⁻¹ := by
    intro x m n; rw [← mul_inv, hpow]
  calc
    ta ^ kxa * sa ^ kya * ((tb ^ kyb)⁻¹ * (sb ^ kxb)⁻¹) * (ta ^ kya * sa ^ kxa) *
        ((tb ^ kxb)⁻¹ * (sb ^ kyb)⁻¹)
      = (ta ^ kxa * ta ^ kya) * (sa ^ kya * sa ^ kxa) *
          ((tb ^ kyb)⁻¹ * (tb ^ kxb)⁻¹) * ((sb ^ kxb)⁻¹ * (sb ^ kyb)⁻¹) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = ta ^ (kxa + kya) * sa ^ (kxa + kya) *
          (tb ^ (kxb + kyb))⁻¹ * (sb ^ (kxb + kyb))⁻¹ := by
        rw [hpow, hpow, hpowi, hpowi, add_comm kya kxa, add_comm kyb kxb]
    _ = ta ^ (kxa + kya) * sa ^ (kxa + kya) *
          (tb ^ (kxa + kya))⁻¹ * (sb ^ (kxa + kya))⁻¹ := by
        rw [hks]
    _ = ta ^ (kxa + kya) * sa ^ (kxa + kya) *
          (tb ^ (kxa + kya) * sb ^ (kxa + kya))⁻¹ := by
        simp only [mul_inv, mul_assoc]

/-- **Proved:** `h(rA - rC, u)` has order dividing `2` on every vector with `4 ∣ ip4 (rA - rC) α`
and hits `1` on `α₁` iff `u = 1 ∨ u = -1`.

**Intuition:** Only the two real signs `u = ±1` keep `[Ŵ_a, Ŵ_b]` of order dividing `2` (producing
the two order-16 groups `Q₈ × C₂` and `Q₈ ∘ C₄`). -/
@[unconditional]
theorem torusH_ra_minus_rc_order_div_two_iff (u : ℂˣ) :
    (∀ α : Vec8, 4 ∣ ip4 (rA - rC) α → (torusH (rA - rC) u α) ^ 2 = 1) ↔
      u = 1 ∨ u = -1 := by
  constructor
  · intro hall
    have h1 := hall alpha1 (by decide)
    unfold torusH at h1
    rw [ra_minus_rc_root_pairings.2.1, zpow_one] at h1
    have hsq : (u : ℂ) ^ 2 = 1 := by
      have := congrArg (fun x : ℂˣ => (x : ℂ)) h1
      simpa using this
    have hfac : ((u : ℂ) - 1) * ((u : ℂ) + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with hm | hp
    · left; exact Units.ext (sub_eq_zero.mp hm)
    · right; exact Units.ext (eq_neg_of_add_eq_zero_left hp)
  · intro hu α hdiv
    obtain ⟨k, hk⟩ := hdiv
    unfold torusH
    rw [hk, show 4 * k / 4 = k by omega]
    have hu2 : u ^ 2 = 1 := by
      rcases hu with rfl | rfl <;> exact Units.ext (by norm_num)
    rw [← zpow_natCast (u ^ k) 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu2, one_zpow]

/-- The unit `2 ∈ ℂˣ` used to exhibit an infinite-order Cartan-torus deformation. -/
noncomputable def unitTwo : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)

/-- **Proved:** For `unitTwo = 2 : ℂˣ`, `h(rA - rC, unitTwo)` acts on `E_{rA}` by `4` and has
infinite order: its `n`-th power is `(4 : ℂ) ^ n ≠ 1` for every `n ≥ 1`.

**Intuition:** Generic non-root-of-unity scale ratios `u = c_a / c_b` force infinite-order
commutators and cannot close into any finite group. -/
@[unconditional]
theorem torusH_ra_minus_rc_scale_two_infinite_order (n : ℕ) (hn : 1 ≤ n) :
    ((torusH (rA - rC) unitTwo rA : ℂˣ) : ℂ) ^ n = (4 : ℂ) ^ n ∧ (4 : ℂ) ^ n ≠ 1 := by
  have hval : ((torusH (rA - rC) unitTwo rA : ℂˣ) : ℂ) = 4 := by
    unfold torusH
    rw [ra_minus_rc_root_pairings.2.2.1]
    norm_num [unitTwo]
  refine ⟨by rw [hval], ?_⟩
  have hlt : 1 < (4 : ℕ) ^ n := Nat.one_lt_pow (by omega) (by decide)
  exact_mod_cast (ne_of_gt hlt)

/-! ## Section 4: Headline Certificate Bundle -/

/-- **Proved:** Unconditional headline bundle uniting the finite group dichotomy
(`Q₈ ≇ D₄`, `Q₈ × C₂ ≇ Q₈ ∘ C₄`, `ω` centrality contrast), the `E₈` `r_A - r_C`
root-level identities, the general `ℂˣ`-twisted Chevalley lift identities and exact
`[Ŵ_a, Ŵ_b]` commutator law, the `u = ±1` order-2 characterization, and infinite order at `u = 2`.

**Intuition:** Links the discrete finite-group classification directly to the complex-scale
Cartan-torus deformation of `E₈` exchange lifts. -/
@[unconditional]
theorem chevalley_lift_dichotomy_q8c2_headline :
    IsEmpty (Q8 ≃* D4) ∧
    IsEmpty (Q8xC2 ≃* Q8oC4) ∧
    (Q8xC2.omega * Q8xC2.omega = 1 ∧ ∀ x : Q8xC2, Q8xC2.omega * x = x * Q8xC2.omega) ∧
    (Q8oC4.omega * Q8oC4.omega = 1 ∧ Q8oC4.g0 * Q8oC4.omega ≠ Q8oC4.omega * Q8oC4.g0) ∧
    (∀ k : Fin 3, pairX k + pairY k = rA - rC) ∧
    (∀ k : Fin 3,
      pairW (pairX k) (pairY k) rA = rC ∧
      pairW (pairX k) (pairY k) rC = rA ∧
      pairW (pairX k) (pairY k) (rA - rC) = -(rA - rC)) ∧
    (∀ (k : Fin 3) (t s : ℂˣ) (α : Vec8),
      4 ∣ ip4 (pairX k) α → 4 ∣ ip4 (pairY k) α →
      (torusH (pairX k) t α * torusH (pairY k) s α) *
        (torusH (-(pairX k)) t α * torusH (-(pairY k)) s α) = 1) ∧
    (∀ (k : Fin 3) (t s : ℂˣ),
      torusH (pairX k) t rC * torusH (pairY k) s rC = (t * s)⁻¹ ∧
      torusH (pairX k) t rA * torusH (pairY k) s rA = t * s) ∧
    (∀ (a b : Fin 3) (ta sa tb sb : ℂˣ) (α : Vec8),
      4 ∣ ip4 (pairX a) α → 4 ∣ ip4 (pairY a) α →
      4 ∣ ip4 (pairX b) α → 4 ∣ ip4 (pairY b) α →
      let h := fun r u => torusH r u α
      (h (pairX a) ta * h (pairY a) sa) *
      (h (-(pairY b)) tb * h (-(pairX b)) sb) *
      (h (-(pairY a)) ta⁻¹ * h (-(pairX a)) sa⁻¹) *
      (h (pairX b) tb⁻¹ * h (pairY b) sb⁻¹) =
      h (rA - rC) ((ta * sa) / (tb * sb))) ∧
    (∀ u : ℂˣ,
      (∀ α : Vec8, 4 ∣ ip4 (rA - rC) α → (torusH (rA - rC) u α) ^ 2 = 1) ↔
        u = 1 ∨ u = -1) ∧
    (∀ n : ℕ, 1 ≤ n → (4 : ℂ) ^ n ≠ 1) := by
  refine ⟨q8_not_iso_d4, q8xc2_not_iso_q8oc4,
    ⟨q8xc2_generators_and_central_omega.2.2.2.2.2.2.2.2.2.1,
     q8xc2_generators_and_central_omega.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨q8oc4_generators_and_noncentral_omega.2.2.2.2.2.2.2.2.2.1,
     q8oc4_generators_and_noncentral_omega.2.2.2.2.2.2.2.2.2.2⟩,
    e8_ra_minus_rc_root_identities.1,
    fun k => ⟨(e8_ra_minus_rc_root_identities.2.2.2.2.2.2.2.2.2 k).2.2.1,
              (e8_ra_minus_rc_root_identities.2.2.2.2.2.2.2.2.2 k).2.2.2.1,
              (e8_ra_minus_rc_root_identities.2.2.2.2.2.2.2.2.2 k).2.2.2.2.2⟩,
    torus_twist_square_and_cross_conjugation,
    torus_twist_rA_rC_scaling,
    torus_commutator_ra_minus_rc_law,
    torusH_ra_minus_rc_order_div_two_iff,
    fun n hn => (torusH_ra_minus_rc_scale_two_infinite_order n hn).2⟩

end UniversalRelativityCert.Physics.ChevalleyLiftDichotomyQ8C2
