import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# Connes–Consani Additive Monoids, Frobenius Stabilisers, and Archimedean Rigidity

**Proved:** Unconditional (`𝒱 = ∅`) standalone formalization covering two pillars:
1. **Connes–Consani additive structures on finite cyclic monoids `M_n = WithZero (Multiplicative (ZMod n))`:**
   defines `AdditiveStructure` and bijective `FieldAdditiveStructure` (yielding a genuine
   `Field` structure on `WithZero H` keeping `0`, `1`, `*`, and `⁻¹`), proves the Boolean
   semifield `𝔹` coexists with `𝔽₂` at `n = 1` (`2` additive structures, `1` field additive
   structure), proves the exact census on `M₁..M₆` (`2` at `M₁` including `𝔹`, and
   `1, 1, 2, 0, 2` field additive structures on `M₂..M₆`, with `IsEmpty` at `M₅` because `6`
   is not a prime power), proves the general criterion
   `Nonempty (FieldAdditiveStructure (Multiplicative (ZMod n))) ↔ IsPrimePow (n + 1)`, and
   characterizes the `Aut(H)`-stabiliser of a field additive structure as the ring/field
   automorphism group of `(WithZero H, F.toField)` (with Frobenius `x ↦ x ^ p` lying in the
   stabiliser in characteristic `p`).
2. **Finite-place order-3 Frobenius (`𝔽₈`) vs. archimedean degree-2 cap and `ℝ ≇ ℚ_p`:**
   constructs `GF8 = 𝔽₂[x]/(x³ + x + 1)` explicitly (`|GF8| = 8`, `CharP GF8 2`,
   `α³ + α + 1 = 0`), proves its Frobenius automorphism `frob8Equiv` has exact order `3`,
   induces `f8Additive` on `M₇` stabilized by the order-3 cyclic automorphism `frobC7Aut`,
   contrasts with `Aut_Ring(ℝ) = {id}` (order `1`), `Module.finrank ℝ ℂ = 2`, complex
   conjugation of exact order `2`, and `∀ σ : ℂ ≃ₐ[ℝ] ℂ, σ² = id ∧ orderOf σ ≠ 3`, and
   proves `IsEmpty (ℝ ≃+* ℚ_[p])` for every prime `p`.

**Intuition:** Compatible additive laws on bare multiplicative cyclic monoids select exactly
the prime-power field orders (skipping `M₅` of total size `6`), their automorphism stabilisers
recover Frobenius symmetries of unbounded finite orders (`1, 2, 3, …`), and the archimedean
completion caps real-linear symmetries at order `2` with no ring isomorphism to any `ℚ_p`.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Arithmetic.AdditiveMonoidsAndFrobenius

open Complex

/-! ## Section 1 — Connes–Consani `AdditiveStructure`, `FieldAdditiveStructure`, and Stabilisers -/

/-- A Connes–Consani additive structure on a commutative group `H` (with `0` adjoined). -/
@[ext]
structure AdditiveStructure (H : Type*) [CommGroup H] where
  /-- The successor map `x ↦ 1 + x` on `WithZero H`. -/
  s : WithZero H → WithZero H
  /-- `1 + 0 = 1`. -/
  s_zero : s 0 = 1
  /-- Commutation–conjugation postulate encoding associativity of addition. -/
  comm_conj : ∀ (x : H) (y : WithZero H),
    s ((x : WithZero H) * s (y * (x⁻¹ : H))) = (x : WithZero H) * s (s y * (x⁻¹ : H))

namespace AdditiveStructure
variable {H : Type*} [CommGroup H]

/-- The binary addition induced by `A`, written by pattern matching on `WithZero H`. -/
def addOf (A : AdditiveStructure H) (x y : WithZero H) : WithZero H :=
  match x with
  | 0 => y
  | (a : H) => (a : WithZero H) * A.s (y * (a⁻¹ : H))

theorem s_eq_mul_inv (A : AdditiveStructure H) (x : H) :
    A.s (x : WithZero H) = (x : WithZero H) * A.s (x⁻¹ : H) := by
  have h := A.comm_conj x 0; rw [zero_mul, A.s_zero, mul_one, one_mul] at h; exact h

@[simp] theorem zero_addOf (A : AdditiveStructure H) (y : WithZero H) : A.addOf 0 y = y := rfl
@[simp] theorem addOf_zero (A : AdditiveStructure H) (x : WithZero H) : A.addOf x 0 = x := by
  cases x with | zero => rfl | coe a => simp [addOf, A.s_zero]
@[simp] theorem one_addOf (A : AdditiveStructure H) (y : WithZero H) : A.addOf 1 y = A.s y := by
  change (1 : WithZero H) * A.s (y * ((1 : H)⁻¹ : H)) = A.s y; simp

theorem addOf_comm (A : AdditiveStructure H) (x y : WithZero H) : A.addOf x y = A.addOf y x := by
  cases x with
  | zero => simp
  | coe a => cases y with
    | zero => simp
    | coe b =>
      simp only [addOf]
      have hba : (b : WithZero H) * (a⁻¹ : H) = ((b * a⁻¹ : H) : WithZero H) :=
        (WithZero.coe_mul b a⁻¹).symm
      rw [hba, A.s_eq_mul_inv (b * a⁻¹), ← mul_assoc]
      have hmul : (a : WithZero H) * ((b * a⁻¹ : H) : WithZero H) = (b : WithZero H) := by
        rw [← WithZero.coe_mul]; congr 1; rw [mul_left_comm, mul_inv_cancel, mul_one]
      rw [hmul, show ((b * a⁻¹)⁻¹ : H) = a * b⁻¹ by simp [mul_inv_rev], WithZero.coe_mul]

theorem left_distrib_of (A : AdditiveStructure H) (x y z : WithZero H) :
    x * A.addOf y z = A.addOf (x * y) (x * z) := by
  cases x with
  | zero => simp
  | coe a => cases y with
    | zero => simp
    | coe b =>
      rw [(WithZero.coe_mul a b).symm]; simp only [addOf]; rw [← mul_assoc]; congr 1
      have hinv : (((a * b)⁻¹ : H) : WithZero H) = (a⁻¹ : H) * (b⁻¹ : H) := by
        rw [← WithZero.coe_mul]; congr 1; simp [mul_inv_rev, mul_comm]
      have ha : (a : WithZero H) * (a⁻¹ : H) = 1 := by
        rw [← WithZero.coe_mul, mul_inv_cancel, WithZero.coe_one]
      rw [hinv, show (a : WithZero H) * z * ((a⁻¹ : H) * (b⁻¹ : H)) =
        ((a : WithZero H) * (a⁻¹ : H)) * (z * (b⁻¹ : H)) by simp [mul_assoc, mul_left_comm, mul_comm],
        ha, one_mul]

theorem right_distrib_of (A : AdditiveStructure H) (x y z : WithZero H) :
    A.addOf x y * z = A.addOf (x * z) (y * z) := by
  rw [mul_comm _ z, A.left_distrib_of, mul_comm z x, mul_comm z y]

theorem addOf_assoc (A : AdditiveStructure H) (x y z : WithZero H) :
    A.addOf (A.addOf x y) z = A.addOf x (A.addOf y z) := by
  cases x with
  | zero => simp
  | coe a =>
    have haux : ∀ y' z', A.addOf (A.addOf 1 y') z' = A.addOf 1 (A.addOf y' z') := by
      intro y' z'; cases z' with
      | zero => simp
      | coe c =>
        rw [A.one_addOf, A.one_addOf, A.addOf_comm (A.s y') (c : WithZero H),
          A.addOf_comm y' (c : WithZero H)]
        exact (A.comm_conj c y').symm
    have hmul := congr_arg (fun w => (a : WithZero H) * w) (haux (y * (a⁻¹ : H)) (z * (a⁻¹ : H)))
    have ha : (a : WithZero H) * (a⁻¹ : H) = 1 := by
      rw [← WithZero.coe_mul, mul_inv_cancel, WithZero.coe_one]
    have hc : ∀ w, (a : WithZero H) * (w * (a⁻¹ : H)) = w := fun w => by
      rw [show (a : WithZero H) * (w * (a⁻¹ : H)) = ((a : WithZero H) * (a⁻¹ : H)) * w
        by simp [mul_left_comm, mul_comm], ha, one_mul]
    rw [A.left_distrib_of, A.left_distrib_of, mul_one, hc y, hc z,
      A.left_distrib_of, mul_one, A.left_distrib_of, hc y, hc z] at hmul
    exact hmul
end AdditiveStructure

/-- A Connes–Consani additive structure whose successor map `s` is bijective. -/
@[ext]
structure FieldAdditiveStructure (H : Type*) [CommGroup H] extends AdditiveStructure H where
  /-- Bijectivity of `s` produces additive inverses and makes `WithZero H` a field. -/
  bij : Function.Bijective s

namespace FieldAdditiveStructure
variable {H : Type*} [CommGroup H]

/-- The additive inverse of `1` inside a `FieldAdditiveStructure`. -/
noncomputable def negOne (F : FieldAdditiveStructure H) : WithZero H := Classical.choose (F.bij.2 0)
theorem s_negOne (F : FieldAdditiveStructure H) : F.s F.negOne = 0 := Classical.choose_spec (F.bij.2 0)

theorem neg_addOf_cancel (F : FieldAdditiveStructure H) (x : WithZero H) :
    F.addOf (F.negOne * x) x = 0 := by
  rw [F.addOf_comm, mul_comm F.negOne x]
  conv_rhs => rw [← mul_zero x]
  rw [← F.s_negOne, ← F.one_addOf, F.left_distrib_of, mul_one]

/-- The genuine `Field` structure induced on `WithZero H`, keeping `0`, `1`, `*`, and `⁻¹`. -/
@[instance_reducible]
noncomputable def toField (F : FieldAdditiveStructure H) : Field (WithZero H) :=
  letI : Add (WithZero H) := ⟨F.addOf⟩
  letI : Neg (WithZero H) := ⟨fun x => F.negOne * x⟩
  letI : Sub (WithZero H) := ⟨fun x y => F.addOf x (F.negOne * y)⟩
  letI : AddCommGroup (WithZero H) :=
    { add := F.addOf, zero := 0, neg := fun x => F.negOne * x,
      sub := fun x y => F.addOf x (F.negOne * y), nsmul := nsmulRec, zsmul := zsmulRec,
      add_assoc := F.addOf_assoc, zero_add := F.zero_addOf, add_zero := F.addOf_zero,
      neg_add_cancel := F.neg_addOf_cancel, add_comm := F.addOf_comm,
      sub_eq_add_neg := fun _ _ => rfl }
  letI : CommRing (WithZero H) :=
    { toAddCommGroup := inferInstance, mul := (· * ·), one := 1,
      npow := fun n x => x ^ n, npow_zero := pow_zero, npow_succ := fun n x => pow_succ x n,
      mul_assoc := mul_assoc, one_mul := one_mul, mul_one := mul_one, mul_comm := mul_comm,
      left_distrib := F.left_distrib_of, right_distrib := F.right_distrib_of,
      zero_mul := zero_mul, mul_zero := mul_zero }
  { toCommRing := inferInstance, inv := Inv.inv, div := Div.div,
    div_eq_mul_inv := div_eq_mul_inv, zpow := zpowRec,
    exists_pair_ne := ⟨0, 1, zero_ne_one⟩,
    mul_inv_cancel := fun _ ha => mul_inv_cancel₀ ha, inv_zero := inv_zero,
    qsmul := _, nnqsmul := _ }

/-- Pull back field addition `x ↦ x + 1` across a multiplicative equivalence `WithZero H ≃* K`. -/
def ofFieldMulEquiv {K : Type*} [Field K] (e : WithZero H ≃* K) : FieldAdditiveStructure H where
  s x := e.symm (e x + 1)
  s_zero := by simp
  comm_conj x y := by
    have hx : e (x : WithZero H) ≠ 0 := fun h0 =>
      WithZero.coe_ne_zero (e.injective (h0.trans (map_zero e).symm))
    have hxinv : e ((x⁻¹ : H) : WithZero H) = (e (x : WithZero H))⁻¹ := by
      change e ((x : WithZero H)⁻¹) = (e (x : WithZero H))⁻¹; exact map_inv₀ e _
    apply e.injective; simp only [map_mul, MulEquiv.apply_symm_apply]; rw [hxinv]
    field_simp [hx]; ring
  bij := e.symm.bijective.comp ((Equiv.addRight (1 : K)).bijective.comp e.bijective)
end FieldAdditiveStructure

/-- Lift `φ : H ≃* H` to `WithZero H ≃* WithZero H`, fixing `0`. -/
def liftWithZero {H : Type*} [CommGroup H] (φ : H ≃* H) : WithZero H ≃* WithZero H where
  toFun x := match x with | 0 => 0 | (a : H) => (φ a : WithZero H)
  invFun x := match x with | 0 => 0 | (a : H) => (φ.symm a : WithZero H)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_mul' x y := by
    cases x with
    | zero => simp
    | coe a => cases y with
      | zero => simp
      | coe b =>
        change (φ (a * b) : WithZero H) = (φ a : WithZero H) * (φ b : WithZero H)
        rw [map_mul, WithZero.coe_mul]

/-- `φ ∈ Aut(H)` stabilizes `A` when its `WithZero`-lift commutes with `A.s`. -/
def Stabilizes {H : Type*} [CommGroup H] (φ : H ≃* H) (A : AdditiveStructure H) : Prop :=
  ∀ x : WithZero H, liftWithZero φ (A.s x) = A.s (liftWithZero φ x)

/-- **Proved:** An automorphism `φ : H ≃* H` stabilizes a `FieldAdditiveStructure F` iff its
`WithZero`-lift is a ring automorphism of `(WithZero H, F.toField)`.

**Intuition:** The `Aut(C_n)`-stabiliser of a field additive structure is precisely the field
automorphism group, generated by Frobenius for finite cyclic `C_n`. -/
@[unconditional]
theorem stabilizes_iff_ringEquiv {H : Type*} [CommGroup H]
    (φ : H ≃* H) (F : FieldAdditiveStructure H) :
    letI : Field (WithZero H) := F.toField
    Stabilizes φ F.toAdditiveStructure ↔
      ∃ e : WithZero H ≃+* WithZero H, ∀ x, e x = liftWithZero φ x := by
  let _ : Field (WithZero H) := F.toField
  let ψ := liftWithZero φ
  constructor
  · intro hstab
    refine ⟨{
      toFun := ψ, invFun := ψ.symm, left_inv := ψ.left_inv, right_inv := ψ.right_inv,
      map_mul' := ψ.map_mul,
      map_add' := fun x y => by
        cases x with
        | zero =>
          change ψ y = F.addOf (ψ 0) (ψ y); rw [show ψ 0 = 0 from rfl, F.zero_addOf]
        | coe a =>
          change ψ ((a : WithZero H) * F.s (y * (a⁻¹ : H))) =
            (φ a : WithZero H) * F.s (ψ y * ((φ a)⁻¹ : H))
          rw [ψ.map_mul, hstab, ψ.map_mul]
          congr 2; exact congr_arg (fun w => ψ y * w)
            (show (φ a⁻¹ : WithZero H) = ((φ a)⁻¹ : WithZero H) by rw [map_inv, WithZero.coe_inv]) },
      fun _ => rfl⟩
  · rintro ⟨e, he⟩ x
    rw [← he, ← he]
    have hs : ∀ z : WithZero H, F.s z = 1 + z := fun z => (F.one_addOf z).symm
    rw [hs, hs, map_add, map_one]

/-- **Proved:** In prime characteristic `p`, any `φ : H ≃* H` acting by `a ↦ a ^ p`
automatically stabilizes `F.toAdditiveStructure`.

**Intuition:** The Frobenius power map `x ↦ x ^ p` is additive in characteristic `p`, so it
always stabilizes compatible field addition structures on `WithZero H`. -/
@[unconditional]
theorem frob_stabilizes_of_charP {H : Type*} [CommGroup H]
    (F : FieldAdditiveStructure H) (p : ℕ) (hp : p.Prime)
    (hchar : letI : Field (WithZero H) := F.toField; CharP (WithZero H) p)
    (φ : H ≃* H) (hφ : ∀ a : H, φ a = a ^ p) :
    Stabilizes φ F.toAdditiveStructure := by
  let _ : Field (WithZero H) := F.toField
  let _ : CharP (WithZero H) p := hchar
  let _ : Fact p.Prime := ⟨hp⟩
  have hlift : ∀ x : WithZero H, liftWithZero φ x = x ^ p := fun x => by
    cases x with
    | zero => exact (zero_pow hp.ne_zero).symm
    | coe a => change (φ a : WithZero H) = (a : WithZero H) ^ p; rw [hφ, WithZero.coe_pow]
  intro x; rw [hlift, hlift]
  have hs : ∀ z : WithZero H, F.s z = 1 + z := fun z => (F.one_addOf z).symm
  rw [hs, hs, add_pow_char, one_pow]

/-- The idempotent Boolean semifield `𝔹` on `WithZero (Multiplicative (ZMod 1))`. -/
def boolAdditive : AdditiveStructure (Multiplicative (ZMod 1)) where
  s _ := 1
  s_zero := rfl
  comm_conj x _ := by rw [Subsingleton.elim x 1]; simp

/-- **Proved:** `boolAdditive` is idempotent (`s (s x) = s x`) and not bijective.

**Intuition:** At `M₁`, idempotent Boolean addition `1 + 1 = 1` coexists alongside `𝔽₂`. -/
@[unconditional]
theorem boolAdditive_idempotent_and_nonbijective :
    (∀ x, boolAdditive.s (boolAdditive.s x) = boolAdditive.s x) ∧
    ¬ Function.Bijective boolAdditive.s :=
  ⟨fun _ => rfl, fun h => zero_ne_one (h.1 rfl)⟩

/-- The field `𝔽₂` additive structure on `WithZero (Multiplicative (ZMod 1))`. -/
def f2Additive : FieldAdditiveStructure (Multiplicative (ZMod 1)) where
  s x := match x with | 0 => 1 | (_ : Multiplicative (ZMod 1)) => 0
  s_zero := rfl
  comm_conj x y := by
    rw [Subsingleton.elim x 1]
    cases y with | zero => simp | coe a => rw [Subsingleton.elim a 1]; simp
  bij := ⟨fun x y hxy => by
      cases x with
      | zero => cases y with | zero => rfl | coe _ => exact absurd hxy one_ne_zero
      | coe a => cases y with
        | zero => exact absurd hxy zero_ne_one
        | coe b => exact congr_arg WithZero.coe (Subsingleton.elim a b),
    fun y => by
      cases y with
      | zero => exact ⟨1, rfl⟩
      | coe a => exact ⟨0, congr_arg WithZero.coe (Subsingleton.elim 1 a)⟩⟩

/-! ## Section 2 — Exact Census `M₁..M₆` (`2, 1, 1, 2, 0, 2`) and Prime-Power Criterion -/

/-- Exact equivalence `AdditiveStructure (Multiplicative (ZMod 1)) ≃ Bool`. -/
def additiveC1Equiv : AdditiveStructure (Multiplicative (ZMod 1)) ≃ Bool where
  toFun A := match A.s 1 with | 0 => false | (_ : Multiplicative (ZMod 1)) => true
  invFun b := if b then boolAdditive else f2Additive.toAdditiveStructure
  left_inv A := by
    ext x; cases x with
    | zero => dsimp only; cases A.s 1 <;> simp [f2Additive, boolAdditive, A.s_zero]
    | coe a =>
      rw [Subsingleton.elim a 1]; dsimp only
      cases h : A.s 1 with
      | zero => simp [f2Additive]
      | coe b => simp [boolAdditive, Subsingleton.elim b 1]
  right_inv b := by cases b <;> rfl

/-- **Proved:** `M₁` carries exactly `2` additive structures (`𝔽₂` and `𝔹`) and `1` field
additive structure (`𝔽₂`).

**Intuition:** The smallest cyclic monoid splits into `𝔽₂` and the idempotent semifield `𝔹`. -/
@[unconditional]
theorem card_additive_C1 :
    Nat.card (AdditiveStructure (Multiplicative (ZMod 1))) = 2 ∧
    Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 1))) = 1 := by
  refine ⟨by rw [Nat.card_congr additiveC1Equiv]; simp, ?_⟩
  have e : FieldAdditiveStructure (Multiplicative (ZMod 1)) ≃ Unit :=
    { toFun := fun _ => (), invFun := fun _ => f2Additive, right_inv := fun _ => rfl,
      left_inv := fun F => by
        ext x; cases x with
        | zero => exact F.s_zero.symm
        | coe a =>
          rw [Subsingleton.elim a 1]; change (0 : WithZero _) = F.s 1
          cases h : F.s 1 with
          | zero => rfl
          | coe b =>
            have := F.bij.1 (h.trans (by rw [Subsingleton.elim b 1]; exact F.s_zero.symm))
            exact absurd this (by decide) }
  rw [Nat.card_congr e]; simp

private lemma card_withZero_cyclic (n : ℕ) [NeZero n] :
    @Fintype.card (WithZero (Multiplicative (ZMod n)))
      (inferInstanceAs (Fintype (Option (Multiplicative (ZMod n))))) = n + 1 := by
  change Fintype.card (Option (Multiplicative (ZMod n))) = n + 1
  rw [Fintype.card_option, Fintype.card_multiplicative, ZMod.card]

private noncomputable def withZeroCyclicMulEquiv {K : Type*} [Field K] [Fintype K]
    {n : ℕ} (hcard : Fintype.card K = n + 1) (ζ : Kˣ) (hord : orderOf ζ = n) :
    WithZero (Multiplicative (ZMod n)) ≃* K := by
  classical
  haveI : NeZero n := ⟨by intro hn; rw [hn] at hcard; have := Fintype.one_lt_card (α := K); omega⟩
  let φ : Multiplicative (ZMod n) →* Kˣ :=
    { toFun := fun a => ζ ^ (Multiplicative.toAdd a).val, map_one' := by simp,
      map_mul' := fun a b => by
        rw [toAdd_mul, ZMod.val_add, ← pow_add]
        rw [show ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % n =
          ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % orderOf ζ by rw [hord]]
        rw [pow_mod_orderOf] }
  have hinj : Function.Injective φ := fun a b hab => by
    have hpow : ζ ^ (Multiplicative.toAdd a).val = ζ ^ (Multiplicative.toAdd b).val := hab
    have hm : (Multiplicative.toAdd a).val % n = (Multiplicative.toAdd b).val % n := by
      have hm' := pow_eq_pow_iff_modEq.mp hpow
      rwa [hord] at hm'
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
    exact Multiplicative.toAdd.injective (ZMod.val_injective n hm)
  have hcardU : Fintype.card (Multiplicative (ZMod n)) = Fintype.card Kˣ := by
    rw [Fintype.card_multiplicative, ZMod.card, Fintype.card_units, hcard]; omega
  let eU : Multiplicative (ZMod n) ≃* Kˣ :=
    MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcardU⟩)
  exact
    { toFun := fun x => match x with | 0 => 0 | (a : Multiplicative (ZMod n)) => (eU a : K)
      invFun := fun y => if hy : y = 0 then 0 else ((eU.symm (Units.mk0 y hy)) : WithZero _)
      left_inv := fun x => by cases x with | zero => simp | coe a => simp [Units.ne_zero (eU a)]
      right_inv := fun y => by by_cases hy : y = 0 <;> simp [hy]
      map_mul' := fun x y => by
        cases x with | zero => simp | coe a => cases y with
        | zero => simp
        | coe b => change (eU (a * b) : K) = (eU a : K) * (eU b : K); simp [map_mul] }

/-- **Proved:** For every `n ≥ 1`, `Multiplicative (ZMod n)` admits a Connes–Consani
`FieldAdditiveStructure` if and only if `n + 1` is a prime power.

**Intuition:** Finite fields exist solely in prime-power orders, so bare cyclic monoids `M_n`
support field addition exactly when `|M_n| = n + 1` is a prime power. -/
@[unconditional]
theorem nonempty_fieldAdditiveStructure_iff_isPrimePow (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (FieldAdditiveStructure (Multiplicative (ZMod n))) ↔ IsPrimePow (n + 1) := by
  have _ : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨F⟩
    let _ : Field (WithZero (Multiplicative (ZMod n))) := F.toField
    let _ : Fintype (WithZero (Multiplicative (ZMod n))) :=
      inferInstanceAs (Fintype (Option (Multiplicative (ZMod n))))
    obtain ⟨k, hpr, hk⟩ := FiniteField.card (WithZero (Multiplicative (ZMod n))) (ringChar _)
    have hcard : Fintype.card (WithZero (Multiplicative (ZMod n))) = n + 1 :=
      card_withZero_cyclic n
    exact ⟨ringChar _, k, hpr.prime, k.pos, hk.symm.trans hcard⟩
  · rintro ⟨p, k, hp, hk, hpk⟩
    have _ : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
    let K := GaloisField p k
    let _ : Fintype K := Fintype.ofFinite K
    let _ : DecidableEq K := Classical.decEq K
    have hcardK : Fintype.card K = n + 1 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p k (ne_of_gt hk), hpk]
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hord : orderOf ζ = n := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, Fintype.card_units]
      omega
    exact ⟨FieldAdditiveStructure.ofFieldMulEquiv (withZeroCyclicMulEquiv hcardK ζ hord)⟩

private noncomputable def zmodRingEquivOfCardPrime {K : Type*} [Field K] [Fintype K]
    {p : ℕ} (hp : p.Prime) (hcard : Fintype.card K = p) : ZMod p ≃+* K :=
  letI : Fact p.Prime := ⟨hp⟩
  have hch : ringChar K = p := by
    obtain ⟨m, hpr, hm⟩ := FiniteField.card K (ringChar K)
    exact (hp.eq_one_or_self_of_dvd _ (by rw [← hcard, hm]; exact dvd_pow_self _ m.ne_zero)).resolve_left hpr.ne_one
  letI : CharP K p := hch ▸ ringChar.charP K
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  RingEquiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨RingHom.injective φ, by rw [ZMod.card, hcard]⟩)

private lemma ofFieldMulEquiv_symm_add {H K : Type*} [CommGroup H] [Field K]
    (e : WithZero H ≃* K) (x y : K) :
    (FieldAdditiveStructure.ofFieldMulEquiv e).addOf (e.symm x) (e.symm y) = e.symm (x + y) := by
  by_cases hx : x = 0
  · subst hx
    rw [show e.symm 0 = 0 from e.injective (by simp), AdditiveStructure.zero_addOf, zero_add]
  · cases hux : e.symm x with
    | zero =>
      have hx0 : x = 0 := by
        have := congr_arg e hux
        rw [MulEquiv.apply_symm_apply] at this
        exact this.trans (map_zero e)
      exact absurd hx0 hx
    | coe u =>
      simp only [AdditiveStructure.addOf]
      change (u : WithZero H) * e.symm (e (e.symm y * (u⁻¹ : H)) + 1) = e.symm (x + y)
      have hinv : e ((u⁻¹ : H) : WithZero H) = (e (u : WithZero H))⁻¹ := by
        change e ((u : WithZero H)⁻¹) = (e (u : WithZero H))⁻¹; exact map_inv₀ e _
      apply e.injective
      rw [map_mul, MulEquiv.apply_symm_apply, map_mul, MulEquiv.apply_symm_apply, hinv,
        show e (u : WithZero H) = x by rw [← hux, MulEquiv.apply_symm_apply],
        MulEquiv.apply_symm_apply]
      field_simp [hx]; ring

/-- **Proved:** For prime `p = n + 1`, `FieldAdditiveStructure (Multiplicative (ZMod n))`
corresponds bijectively to primitive roots `{ ζ : (ZMod p)ˣ // orderOf ζ = n }`.

**Intuition:** Every prime-field additive structure on `M_{p-1}` corresponds uniquely to the
primitive root of `𝔽_pˣ` matching the cyclic generator. -/
@[unconditional]
noncomputable def fieldAdditivePrimeEquiv {p n : ℕ} (hp : p.Prime) (hpn : p = n + 1) :
    FieldAdditiveStructure (Multiplicative (ZMod n)) ≃ { ζ : (ZMod p)ˣ // orderOf ζ = n } := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hn1 : 1 ≤ n := by have := hp.two_le; omega
  haveI : NeZero n := ⟨by omega⟩
  letI : Fintype (WithZero (Multiplicative (ZMod n))) :=
    inferInstanceAs (Fintype (Option (Multiplicative (ZMod n))))
  let g0 : Multiplicative (ZMod n) := Multiplicative.ofAdd 1
  have hcardZ : Fintype.card (ZMod p) = n + 1 := by rw [ZMod.card, hpn]
  have hord_of : ∀ (F : FieldAdditiveStructure (Multiplicative (ZMod n))),
      letI : Field (WithZero (Multiplicative (ZMod n))) := F.toField
      ∀ (e : ZMod p ≃+* WithZero (Multiplicative (ZMod n))) (hne : e.symm (g0 : WithZero _) ≠ 0),
      orderOf (Units.mk0 (e.symm (g0 : WithZero _)) hne) = n := by
    intro F e hne; let _ : Field (WithZero (Multiplicative (ZMod n))) := F.toField
    have hpow_coe : ∀ m : ℕ, ((g0 : WithZero _) ^ m) = WithZero.coe (g0 ^ m) := fun m => by
      induction m with | zero => rfl | succ m ih => rw [pow_succ, ih, pow_succ, ← WithZero.coe_mul]
    have hiff : ∀ k : ℕ, (Units.mk0 (e.symm (g0 : WithZero _)) hne) ^ k = 1 ↔ g0 ^ k = 1 :=
      fun k => ⟨fun hk => by
        have h1 : (e.symm (g0 : WithZero _)) ^ k = 1 := congr_arg Units.val hk
        rw [← map_pow] at h1
        exact WithZero.coe_injective (hpow_coe k ▸ e.symm.injective (h1.trans (map_one e.symm).symm)),
      fun hk => Units.ext (by
        change (e.symm (g0 : WithZero _)) ^ k = 1
        rw [← map_pow, hpow_coe k, hk, WithZero.coe_one, map_one])⟩
    exact (orderOf_eq_orderOf_iff.mpr hiff).trans (ZMod.addOrderOf_one n)
  exact
    { toFun := fun F =>
        letI : Field (WithZero (Multiplicative (ZMod n))) := F.toField
        let e : ZMod p ≃+* WithZero (Multiplicative (ZMod n)) :=
          zmodRingEquivOfCardPrime hp (hpn ▸ card_withZero_cyclic n)
        have hne : e.symm (g0 : WithZero _) ≠ 0 := fun h0 =>
          WithZero.coe_ne_zero (e.symm.injective (h0.trans (map_zero e.symm).symm))
        ⟨Units.mk0 (e.symm (g0 : WithZero _)) hne, hord_of F e hne⟩
      invFun := fun ⟨ζ, hord⟩ =>
        FieldAdditiveStructure.ofFieldMulEquiv (withZeroCyclicMulEquiv hcardZ ζ hord)
      left_inv := fun F => by
        let _ : Field (WithZero (Multiplicative (ZMod n))) := F.toField
        let e : ZMod p ≃+* WithZero (Multiplicative (ZMod n)) :=
          zmodRingEquivOfCardPrime hp (hpn ▸ card_withZero_cyclic n)
        have hne : e.symm (g0 : WithZero _) ≠ 0 := fun h0 =>
          WithZero.coe_ne_zero (e.symm.injective (h0.trans (map_zero e.symm).symm))
        let ζ := Units.mk0 (e.symm (g0 : WithZero _)) hne
        let ew := withZeroCyclicMulEquiv hcardZ ζ (hord_of F e hne)
        have hew : ∀ y, e (ew y) = y := fun y => by
          cases y with
          | zero => exact map_zero e
          | coe a =>
            change e ((ζ ^ (Multiplicative.toAdd a).val : (ZMod p)ˣ) : ZMod p) = (a : WithZero _)
            change e ((e.symm (g0 : WithZero _)) ^ (Multiplicative.toAdd a).val) = (a : WithZero _)
            rw [map_pow, RingEquiv.apply_symm_apply, ← WithZero.coe_pow]; congr 1
            change (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd a).val = a
            rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
        have hsymm : ∀ z : ZMod p, ew.symm z = e z := fun z =>
          ew.injective (by rw [MulEquiv.apply_symm_apply]; exact e.injective (hew _).symm)
        ext x; change ew.symm (ew x + 1) = F.s x
        rw [hsymm, map_add, map_one, hew]; change F.addOf x 1 = F.s x
        rw [F.addOf_comm, F.one_addOf]
      right_inv := fun ⟨ζ, hord⟩ => by
        apply Subtype.ext; apply Units.ext
        let ew := withZeroCyclicMulEquiv hcardZ ζ hord
        let F := FieldAdditiveStructure.ofFieldMulEquiv ew
        let _ : Field (WithZero (Multiplicative (ZMod n))) := F.toField
        let e : ZMod p ≃+* WithZero (Multiplicative (ZMod n)) :=
          zmodRingEquivOfCardPrime hp (hpn ▸ card_withZero_cyclic n)
        let ψ : ZMod p →+* WithZero (Multiplicative (ZMod n)) :=
          { toFun := ew.symm, map_one' := ew.injective (by simp), map_mul' := ew.symm.map_mul,
            map_zero' := ew.injective (by simp),
            map_add' := fun x y => (ofFieldMulEquiv_symm_add ew x y).symm }
        have he_eq : ∀ z, e z = ew.symm z := fun z =>
          (congr_fun (congr_arg DFunLike.coe (Subsingleton.elim ψ e.toRingHom)) z).symm
        have hg0 : ew (g0 : WithZero _) = (ζ : ZMod p) := by
          rcases eq_or_lt_of_le hn1 with rfl | hgt
          · have hsub : (ζ : ZMod p) = 1 := by
              have h1 : ζ ^ 1 = 1 := by rw [← hord]; exact pow_orderOf_eq_one ζ
              simpa using congr_arg Units.val h1
            subst hpn; rw [hsub]
            change ((ζ ^ (1 : ZMod 1).val : (ZMod 2)ˣ) : ZMod 2) = 1
            rw [show (1 : ZMod 1).val = 0 by decide, pow_zero]; rfl
          · change (ζ ^ (1 : ZMod n).val : (ZMod p)ˣ) = (ζ : ZMod p)
            rw [ZMod.val_one'' (by omega), pow_one]
        change e.symm (g0 : WithZero _) = (ζ : ZMod p)
        exact e.injective (by rw [RingEquiv.apply_symm_apply, he_eq, ← hg0, MulEquiv.symm_apply_apply]) }

private lemma zmod_unit_val_ne_zero {p : ℕ} (hne : (1 : ZMod p) ≠ 0) (ζ : (ZMod p)ˣ) :
    ζ.val ≠ 0 :=
  fun hz => hne (by rw [← ζ.val_inv, hz, zero_mul])

private lemma card_primRoots_pair {p n : ℕ} (a b : (ZMod p)ˣ) (hne : a ≠ b)
    (hchar : ∀ ζ : (ZMod p)ˣ, orderOf ζ = n ↔ ζ = a ∨ ζ = b) :
    Nat.card { ζ : (ZMod p)ˣ // orderOf ζ = n } = 2 := by
  have e : { ζ : (ZMod p)ˣ // orderOf ζ = n } ≃ Bool :=
    { toFun := fun x => decide (x.1 = a)
      invFun := fun t => if t then ⟨a, (hchar a).mpr (Or.inl rfl)⟩ else ⟨b, (hchar b).mpr (Or.inr rfl)⟩
      left_inv := fun ⟨ζ, h⟩ => by
        rcases (hchar ζ).mp h with rfl | rfl <;> apply Subtype.ext <;> simp [hne.symm]
      right_inv := fun t => by cases t <;> simp [hne.symm] }
  rw [Nat.card_congr e]; simp

/-- **Proved:** `M₂` carries exactly `1` field additive structure (`𝔽₃`). -/
@[unconditional]
theorem card_fieldAdditive_C2 :
    Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 2))) = 1 := by
  rw [Nat.card_congr (fieldAdditivePrimeEquiv (by decide : Nat.Prime 3) rfl)]
  have hord : ∀ ζ : (ZMod 3)ˣ, orderOf ζ = 2 ↔ ζ = -1 := fun ζ => by
    constructor
    · intro h
      have hv : ζ.val.val = 1 ∨ ζ.val.val = 2 := by
        have h0 : ζ.val.val ≠ 0 := fun hz =>
          zmod_unit_val_ne_zero (by decide) ζ (ZMod.val_injective 3 (by simp [hz]))
        have := ζ.val.val_lt; omega
      rcases hv with h1 | h2
      · have : ζ = 1 := Units.ext (ZMod.val_injective 3 (by rw [h1]; decide))
        rw [this, orderOf_one] at h; omega
      · exact Units.ext (ZMod.val_injective 3 (by rw [h2]; decide))
    · rintro rfl
      rw [orderOf_eq_iff (by omega : 0 < 2)]
      refine ⟨Units.ext (by change (-1 : ZMod 3) ^ 2 = 1; decide), fun m hm0 hm2 h => ?_⟩
      interval_cases m; exact absurd (congr_arg Units.val h) (by decide)
  have e : { ζ : (ZMod 3)ˣ // orderOf ζ = 2 } ≃ Unit :=
    { toFun := fun _ => (), invFun := fun _ => ⟨-1, (hord (-1)).mpr rfl⟩,
      left_inv := fun ⟨ζ, h⟩ => Subtype.ext ((hord ζ).mp h).symm, right_inv := fun _ => rfl }
  rw [Nat.card_congr e]; simp

/-- **Proved:** `M₄` carries exactly `2` field additive structures (`𝔽₅`). -/
@[unconditional]
theorem card_fieldAdditive_C4 :
    Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 4))) = 2 := by
  rw [Nat.card_congr (fieldAdditivePrimeEquiv (by decide : Nat.Prime 5) rfl)]
  refine card_primRoots_pair (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ)
    ⟨3, 2, by decide, by decide⟩ (fun h => absurd (congr_arg Units.val h) (by decide)) ?_
  intro ζ; constructor
  · intro h
    have hv : ζ.val.val = 1 ∨ ζ.val.val = 2 ∨ ζ.val.val = 3 ∨ ζ.val.val = 4 := by
      have h0 : ζ.val.val ≠ 0 := fun hz =>
        zmod_unit_val_ne_zero (by decide) ζ (ZMod.val_injective 5 (by simp [hz]))
      have := ζ.val.val_lt; omega
    rcases hv with h1 | h2 | h3 | h4
    · have : ζ = 1 := Units.ext (ZMod.val_injective 5 (by rw [h1]; decide))
      rw [this, orderOf_one] at h; omega
    · exact Or.inl (Units.ext (ZMod.val_injective 5 (by rw [h2]; decide)))
    · exact Or.inr (Units.ext (ZMod.val_injective 5 (by rw [h3]; decide)))
    · have h4z : ζ.val = 4 := ZMod.val_injective 5 (by rw [h4]; decide)
      have hdvd := orderOf_dvd_of_pow_eq_one
        (Units.ext (by change ζ.val ^ 2 = 1; rw [h4z]; decide) : ζ ^ 2 = 1)
      rw [h] at hdvd; omega
  · rintro (rfl | rfl)
    · rw [orderOf_eq_iff (by omega : 0 < 4)]
      refine ⟨Units.ext (by change (2 : ZMod 5) ^ 4 = 1; decide), fun m hm0 hm4 h => ?_⟩
      interval_cases m <;> exact absurd (congr_arg Units.val h) (by decide)
    · rw [orderOf_eq_iff (by omega : 0 < 4)]
      refine ⟨Units.ext (by change (3 : ZMod 5) ^ 4 = 1; decide), fun m hm0 hm4 h => ?_⟩
      interval_cases m <;> exact absurd (congr_arg Units.val h) (by decide)

/-- **Proved:** `M₅` carries zero field additive structures (`|M₅| = 6` is not a prime power).

**Intuition:** The first gap in the cyclic additive-universe family appears at `M₅`, since
`6 = 2 · 3` has two distinct prime factors. -/
@[unconditional]
theorem isEmpty_fieldAdditive_C5 :
    IsEmpty (FieldAdditiveStructure (Multiplicative (ZMod 5))) := by
  rw [← not_nonempty_iff, nonempty_fieldAdditiveStructure_iff_isPrimePow 5 (by omega)]
  rintro ⟨p, k, hp, hk, hpk⟩
  have hpN : p.Prime := Nat.prime_iff.mpr hp
  have hdvd : p ∣ 6 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, ← hpk]; exact dvd_pow_self p (ne_of_gt hk)
  have hle : p ≤ 6 := Nat.le_of_dvd (by omega) hdvd
  interval_cases p
  · exact absurd hpN (by decide)
  · exact absurd hpN (by decide)
  · have : k ≤ 2 := by
      by_contra h; push Not at h
      have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) h; norm_num at this; omega
    interval_cases k <;> omega
  · have : k ≤ 1 := by
      by_contra h; push Not at h
      have := Nat.pow_le_pow_right (show 1 ≤ 3 by omega) h; norm_num at this; omega
    interval_cases k; omega
  · exact absurd hpN (by decide)
  · have : k ≤ 1 := by
      by_contra h; push Not at h
      have := Nat.pow_le_pow_right (show 1 ≤ 5 by omega) h; norm_num at this; omega
    interval_cases k; omega
  · exact absurd hpN (by decide)

/-- **Proved:** `M₆` carries exactly `2` field additive structures (`𝔽₇`). -/
@[unconditional]
theorem card_fieldAdditive_C6 :
    Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 6))) = 2 := by
  rw [Nat.card_congr (fieldAdditivePrimeEquiv (by decide : Nat.Prime 7) rfl)]
  refine card_primRoots_pair (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)
    ⟨5, 3, by decide, by decide⟩ (fun h => absurd (congr_arg Units.val h) (by decide)) ?_
  intro ζ; constructor
  · intro h
    have hv : ζ.val.val = 1 ∨ ζ.val.val = 2 ∨ ζ.val.val = 3 ∨
        ζ.val.val = 4 ∨ ζ.val.val = 5 ∨ ζ.val.val = 6 := by
      have h0 : ζ.val.val ≠ 0 := fun hz =>
        zmod_unit_val_ne_zero (by decide) ζ (ZMod.val_injective 7 (by simp [hz]))
      have := ζ.val.val_lt; omega
    rcases hv with h1 | h2 | h3 | h4 | h5 | h6
    · have : ζ = 1 := Units.ext (ZMod.val_injective 7 (by rw [h1]; decide))
      rw [this, orderOf_one] at h; omega
    · have h2z : ζ.val = 2 := ZMod.val_injective 7 (by rw [h2]; decide)
      have hdvd := orderOf_dvd_of_pow_eq_one
        (Units.ext (by change ζ.val ^ 3 = 1; rw [h2z]; decide) : ζ ^ 3 = 1)
      rw [h] at hdvd; omega
    · exact Or.inl (Units.ext (ZMod.val_injective 7 (by rw [h3]; decide)))
    · have h4z : ζ.val = 4 := ZMod.val_injective 7 (by rw [h4]; decide)
      have hdvd := orderOf_dvd_of_pow_eq_one
        (Units.ext (by change ζ.val ^ 3 = 1; rw [h4z]; decide) : ζ ^ 3 = 1)
      rw [h] at hdvd; omega
    · exact Or.inr (Units.ext (ZMod.val_injective 7 (by rw [h5]; decide)))
    · have h6z : ζ.val = 6 := ZMod.val_injective 7 (by rw [h6]; decide)
      have hdvd := orderOf_dvd_of_pow_eq_one
        (Units.ext (by change ζ.val ^ 2 = 1; rw [h6z]; decide) : ζ ^ 2 = 1)
      rw [h] at hdvd; omega
  · rintro (rfl | rfl)
    · rw [orderOf_eq_iff (by omega : 0 < 6)]
      refine ⟨Units.ext (by change (3 : ZMod 7) ^ 6 = 1; decide), fun m hm0 hm6 h => ?_⟩
      interval_cases m <;> exact absurd (congr_arg Units.val h) (by decide)
    · rw [orderOf_eq_iff (by omega : 0 < 6)]
      refine ⟨Units.ext (by change (5 : ZMod 7) ^ 6 = 1; decide), fun m hm0 hm6 h => ?_⟩
      interval_cases m <;> exact absurd (congr_arg Units.val h) (by decide)

private lemma mult_zmod3_cases (a : Multiplicative (ZMod 3)) :
    a = Multiplicative.ofAdd 0 ∨ a = Multiplicative.ofAdd 1 ∨ a = Multiplicative.ofAdd 2 := by
  rcases Multiplicative.ofAdd.surjective a with ⟨k, rfl⟩
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The canonical field additive structure `𝔽₄` on `WithZero (Multiplicative (ZMod 3))`. -/
def f4Additive : FieldAdditiveStructure (Multiplicative (ZMod 3)) where
  s x := match x with
    | 0 => 1
    | (a : Multiplicative (ZMod 3)) =>
      match Multiplicative.toAdd a with
      | 0 => 0 | 1 => (Multiplicative.ofAdd (2 : ZMod 3) : Multiplicative (ZMod 3))
      | 2 => (Multiplicative.ofAdd (1 : ZMod 3) : Multiplicative (ZMod 3))
  s_zero := rfl
  comm_conj x y := by
    rcases mult_zmod3_cases x with rfl | rfl | rfl <;>
    cases y with | zero => decide | coe b => rcases mult_zmod3_cases b with rfl | rfl | rfl <;> decide
  bij := ⟨fun x y hxy => by
      cases x with
      | zero => cases y with
        | zero => rfl
        | coe b => rcases mult_zmod3_cases b with rfl | rfl | rfl <;> exact absurd hxy (by decide)
      | coe a => cases y with
        | zero => rcases mult_zmod3_cases a with rfl | rfl | rfl <;> exact absurd hxy (by decide)
        | coe b => rcases mult_zmod3_cases a with rfl | rfl | rfl <;>
          rcases mult_zmod3_cases b with rfl | rfl | rfl <;> first | rfl | exact absurd hxy (by decide),
    fun y => by
      cases y with
      | zero => exact ⟨(Multiplicative.ofAdd 0 : Multiplicative (ZMod 3)), rfl⟩
      | coe b =>
        rcases mult_zmod3_cases b with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨(Multiplicative.ofAdd 2 : Multiplicative (ZMod 3)), rfl⟩
        · exact ⟨(Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)), rfl⟩⟩

/-- **Proved:** `M₃` admits a unique field additive structure `f4Additive` (`𝔽₄`), so
`#A_field(M₃) = 1`. -/
@[unconditional]
theorem card_fieldAdditive_C3 :
    (∀ F : FieldAdditiveStructure (Multiplicative (ZMod 3)), F = f4Additive) ∧
    Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 3))) = 1 := by
  have huniq : ∀ F : FieldAdditiveStructure (Multiplicative (ZMod 3)), F = f4Additive := by
    intro F
    let g0 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 0
    let g1 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
    let g2 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 2
    have hne0 : ∀ a : Multiplicative (ZMod 3), F.s (a : WithZero _) ≠ (g0 : WithZero _) :=
      fun a h => WithZero.coe_ne_zero (F.bij.1 (h.trans F.s_zero.symm))
    have h1 : F.s (g0 : WithZero _) = 0 := by
      by_contra h1ne; rcases F.bij.2 0 with ⟨z, hz⟩
      cases z with
      | zero => rw [F.s_zero] at hz; exact WithZero.coe_ne_zero hz
      | coe a =>
        rcases mult_zmod3_cases a with rfl | rfl | rfl
        · exact h1ne hz
        · have hg2 := F.s_eq_mul_inv g2; rw [show g2⁻¹ = g1 from rfl, hz, mul_zero] at hg2
          exact absurd (WithZero.coe_injective (F.bij.1 (hg2.trans hz.symm))) (by decide)
        · have hg1 := F.s_eq_mul_inv g1; rw [show g1⁻¹ = g2 from rfl, hz, mul_zero] at hg1
          exact absurd (WithZero.coe_injective (F.bij.1 (hg1.trans hz.symm))) (by decide)
    have hg1_val : F.s (g1 : WithZero _) = (g2 : WithZero _) := by
      cases h : F.s (g1 : WithZero _) with
      | zero => exact absurd (WithZero.coe_injective (F.bij.1 (h.trans h1.symm))) (by decide)
      | coe c =>
        rcases mult_zmod3_cases c with rfl | rfl | rfl
        · exact absurd h (hne0 g1)
        · have hg2 := F.s_eq_mul_inv g2; rw [show g2⁻¹ = g1 from rfl, h] at hg2
          exact absurd (by rw [hg2]; decide : F.s (g2 : WithZero _) = (g0 : WithZero _)) (hne0 g2)
        · rfl
    have hg2_val : F.s (g2 : WithZero _) = (g1 : WithZero _) := by
      rw [F.s_eq_mul_inv g2, show g2⁻¹ = g1 from rfl, hg1_val]; decide
    ext x; cases x with
    | zero => exact F.s_zero
    | coe a =>
      rcases mult_zmod3_cases a with rfl | rfl | rfl
      · exact h1
      · exact hg1_val
      · exact hg2_val
  have e : FieldAdditiveStructure (Multiplicative (ZMod 3)) ≃ Unit :=
    { toFun := fun _ => (), invFun := fun _ => f4Additive,
      left_inv := fun F => (huniq F).symm, right_inv := fun _ => rfl }
  exact ⟨huniq, by rw [Nat.card_congr e]; simp⟩

/-- The order-2 Frobenius automorphism `a ↦ a ^ 2` of `Multiplicative (ZMod 3)`. -/
def frobC3Aut : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3) where
  toFun a := a ^ 2
  invFun a := a ^ 2
  left_inv a := by rcases mult_zmod3_cases a with rfl | rfl | rfl <;> decide
  right_inv a := by rcases mult_zmod3_cases a with rfl | rfl | rfl <;> decide
  map_mul' a b := mul_pow a b 2

/-- **Proved:** `frobC3Aut` stabilizes `f4Additive` (`𝔽₄`) and has exact order `2`. -/
@[unconditional]
theorem frobC3Aut_stabilizes_and_order_two :
    Stabilizes frobC3Aut f4Additive.toAdditiveStructure ∧ frobC3Aut ^ 2 = 1 ∧ frobC3Aut ≠ 1 :=
  ⟨fun x => by cases x with
    | zero => decide
    | coe a => rcases mult_zmod3_cases a with rfl | rfl | rfl <;> decide,
   by ext a; rcases mult_zmod3_cases a with rfl | rfl | rfl <;> decide,
   fun h => absurd (congr_arg (fun e : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3) =>
     e (Multiplicative.ofAdd 1)) h) (by decide)⟩

/-! ## Section 3 — Explicit `𝔽₈ = 𝔽₂[x]/(x³ + x + 1)` and Order-3 Frobenius -/

/-- Explicit model of `𝔽₈ = 𝔽₂[x]/(x³ + x + 1)`, with `⟨c0, c1, c2⟩ = c0 + c1 α + c2 α²`. -/
@[ext]
structure GF8 where
  c0 : ZMod 2
  c1 : ZMod 2
  c2 : ZMod 2
deriving DecidableEq, Repr

namespace GF8

def alpha : GF8 := ⟨0, 1, 0⟩
def equivTriple : GF8 ≃ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun x := (x.c0, x.c1, x.c2)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype GF8 := Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2) equivTriple.symm

/-- **Proved:** `Fintype.card GF8 = 8`. -/
@[unconditional]
theorem card_eq_eight : Fintype.card GF8 = 8 := by rw [Fintype.card_congr equivTriple]; simp

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide
private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl
private lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := by rcases zmod2_cases x with rfl | rfl <;> decide
private lemma zmod2_cancel_r (a b : ZMod 2) : b + (a + b) = a := by
  calc b + (a + b) = a + (b + b) := by ring
    _ = a := by rw [zmod2_add_self, add_zero]
private lemma zmod2_cancel_l (a b : ZMod 2) : a + b + (b + (a + b)) = b := by
  calc a + b + (b + (a + b)) = b + ((a + a) + (b + b)) := by ring
    _ = b := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]

private lemma gf8_cases (x : GF8) :
    x = ⟨0, 0, 0⟩ ∨ x = ⟨1, 0, 0⟩ ∨ x = ⟨0, 1, 0⟩ ∨ x = ⟨0, 0, 1⟩ ∨
    x = ⟨1, 1, 0⟩ ∨ x = ⟨0, 1, 1⟩ ∨ x = ⟨1, 1, 1⟩ ∨ x = ⟨1, 0, 1⟩ := by
  rcases x with ⟨a, b, c⟩
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
  rcases zmod2_cases c with rfl | rfl <;> simp

instance : Zero GF8 := ⟨⟨0, 0, 0⟩⟩
instance : One GF8 := ⟨⟨1, 0, 0⟩⟩
instance : Add GF8 := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩
instance : Neg GF8 := ⟨fun x => x⟩
instance : Sub GF8 := ⟨fun x y => x + y⟩
instance : Mul GF8 :=
  ⟨fun x y =>
    ⟨x.c0 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1,
     x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1 + x.c2 * y.c2,
     x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c2 * y.c2⟩⟩
instance : Inv GF8 :=
  ⟨fun x => match x with
    | ⟨0, 0, 0⟩ => ⟨0, 0, 0⟩ | ⟨1, 0, 0⟩ => ⟨1, 0, 0⟩
    | ⟨0, 1, 0⟩ => ⟨1, 0, 1⟩ | ⟨0, 0, 1⟩ => ⟨1, 1, 1⟩
    | ⟨1, 1, 0⟩ => ⟨0, 1, 1⟩ | ⟨0, 1, 1⟩ => ⟨1, 1, 0⟩
    | ⟨1, 1, 1⟩ => ⟨0, 0, 1⟩ | ⟨1, 0, 1⟩ => ⟨0, 1, 0⟩⟩

private lemma zero_def : (0 : GF8) = ⟨0, 0, 0⟩ := rfl
private lemma one_def : (1 : GF8) = ⟨1, 0, 0⟩ := rfl
private lemma add_def (x y : GF8) : x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := rfl
private lemma neg_def (x : GF8) : -x = x := rfl
private lemma mul_def (x y : GF8) :
    x * y = ⟨x.c0 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1,
      x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1 + x.c2 * y.c2,
      x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c2 * y.c2⟩ := rfl

instance : CommRing GF8 where
  add := (· + ·); zero := 0; neg := Neg.neg; sub := (· - ·); mul := (· * ·); one := 1
  nsmul := nsmulRec; zsmul := zsmulRec; npow := npowRec
  add_assoc _ _ _ := by ext <;> simp only [add_def] <;> ring
  zero_add _ := by ext <;> simp only [zero_def, add_def, zero_add]
  add_zero _ := by ext <;> simp only [zero_def, add_def, add_zero]
  neg_add_cancel _ := by ext <;> simp only [zero_def, add_def, neg_def, zmod2_add_self]
  add_comm _ _ := by ext <;> simp only [add_def] <;> ring
  sub_eq_add_neg _ _ := rfl
  left_distrib _ _ _ := by ext <;> simp only [add_def, mul_def] <;> ring
  right_distrib _ _ _ := by ext <;> simp only [add_def, mul_def] <;> ring
  zero_mul _ := by ext <;> simp only [zero_def, mul_def] <;> ring
  mul_zero _ := by ext <;> simp only [zero_def, mul_def] <;> ring
  mul_assoc _ _ _ := by ext <;> simp only [mul_def] <;> ring_nf
  one_mul _ := by ext <;> simp only [one_def, mul_def] <;> ring
  mul_one _ := by ext <;> simp only [one_def, mul_def] <;> ring
  mul_comm _ _ := by ext <;> simp only [mul_def] <;> ring

instance : Field GF8 where
  toCommRing := inferInstance; inv := Inv.inv; div x y := x * y⁻¹
  div_eq_mul_inv _ _ := rfl; zpow := zpowRec; exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel a ha := by
    rcases gf8_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl ha
    all_goals decide
  inv_zero := rfl; qsmul := _; nnqsmul := _

instance : CharP GF8 2 where
  cast_eq_zero_iff n := by
    have hcast : ∀ m : ℕ, (m : GF8) = ⟨(m : ZMod 2), 0, 0⟩ := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Nat.cast_succ, ih]; ext <;> simp only [add_def, one_def, Nat.cast_succ, add_zero]
    rw [hcast n]
    exact ⟨fun h => (CharP.cast_eq_zero_iff (ZMod 2) 2 n).mp (congr_arg GF8.c0 h),
      fun hd => by rw [(CharP.cast_eq_zero_iff (ZMod 2) 2 n).mpr hd]; rfl⟩

/-- **Proved:** Defining irreducible relation `α³ + α + 1 = 0` in `GF8`. -/
@[unconditional]
theorem alpha_minpoly : alpha ^ 3 + alpha + 1 = 0 := by decide

private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := rfl

theorem sq_eq (x : GF8) : x ^ 2 = ⟨x.c0, x.c2, x.c1 + x.c2⟩ := by
  rw [sq]; ext <;> simp only [mul_def] <;> ring_nf <;>
    simp only [zmod2_two_eq_zero, mul_zero, add_zero, zero_add]
  · exact zmod2_sq x.c0
  · exact zmod2_sq x.c2
  · rw [zmod2_sq x.c2, zmod2_sq x.c1, add_comm]

def frob8 (x : GF8) : GF8 := x ^ 2

def frob8Equiv : GF8 ≃+* GF8 where
  toFun := frob8; invFun x := frob8 (frob8 x)
  left_inv x := by
    simp only [frob8, sq_eq]; ext
    · rfl
    · exact zmod2_cancel_r x.c1 x.c2
    · exact zmod2_cancel_l x.c1 x.c2
  right_inv x := by
    simp only [frob8, sq_eq]; ext
    · rfl
    · exact zmod2_cancel_r x.c1 x.c2
    · exact zmod2_cancel_l x.c1 x.c2
  map_mul' x y := mul_pow x y 2
  map_add' x y := by
    simp only [frob8, sq_eq, add_def]
    ext
    · rfl
    · rfl
    · simp; ring

/-- **Proved:** Frobenius on `𝔽₈` has exact order `3` (`frob8^[3] = id`, `frob8 ≠ id`,
`frob8^[2] ≠ id`, and `orderOf frob8Equiv = 3`).

**Intuition:** Finite-place extensions support genuine order-3 Frobenius symmetry, breaking
past the archimedean order-2 cap. -/
@[unconditional]
theorem frob8_exact_order_three :
    frob8^[3] = id ∧ frob8 ≠ id ∧ frob8^[2] ≠ id ∧ orderOf frob8Equiv = 3 := by
  have h3 : frob8^[3] = id := by
    funext x; change frob8 (frob8 (frob8 x)) = x; simp only [frob8, sq_eq]
    ext
    · rfl
    · exact zmod2_cancel_r x.c1 x.c2
    · exact zmod2_cancel_l x.c1 x.c2
  refine ⟨h3, fun h => absurd (congr_fun h alpha) (by decide),
    fun h => absurd (congr_fun h alpha) (by decide), ?_⟩
  rw [orderOf_eq_iff (by omega : 0 < 3)]
  refine ⟨RingEquiv.ext (fun x => congr_fun h3 x), fun m hm0 hm3 h => ?_⟩
  have hx := congr_arg (fun e : GF8 ≃+* GF8 => e alpha) h
  interval_cases m <;> exact absurd hx (by decide)

def alphaUnit : GF8ˣ := ⟨alpha, ⟨1, 0, 1⟩, by decide, by decide⟩

theorem orderOf_alphaUnit : orderOf alphaUnit = 7 := by
  rw [orderOf_eq_iff (by omega : 0 < 7)]
  refine ⟨Units.ext (by decide : alpha ^ 7 = 1), fun m hm0 hm7 h => ?_⟩
  have hv := congr_arg Units.val h
  interval_cases m <;> exact absurd hv (by decide)

end GF8

/-- The order-3 Frobenius automorphism `a ↦ a ^ 2` of `Multiplicative (ZMod 7)`. -/
def frobC7Aut : Multiplicative (ZMod 7) ≃* Multiplicative (ZMod 7) where
  toFun a := a ^ 2; invFun a := a ^ 4
  left_inv a := by rcases Multiplicative.ofAdd.surjective a with ⟨k, rfl⟩; fin_cases k <;> decide
  right_inv a := by rcases Multiplicative.ofAdd.surjective a with ⟨k, rfl⟩; fin_cases k <;> decide
  map_mul' a b := mul_pow a b 2

/-- Field additive structure on `M₇ = Multiplicative (ZMod 7)` induced from `GF8` via `α`. -/
noncomputable def f8Additive : FieldAdditiveStructure (Multiplicative (ZMod 7)) :=
  FieldAdditiveStructure.ofFieldMulEquiv
    (withZeroCyclicMulEquiv GF8.card_eq_eight GF8.alphaUnit GF8.orderOf_alphaUnit)

/-- **Proved:** `frobC7Aut` stabilizes `f8Additive` (`𝔽₈`) on `M₇` and has exact order `3`. -/
@[unconditional]
theorem frobC7Aut_stabilizes_f8_and_order_three :
    Stabilizes frobC7Aut f8Additive.toAdditiveStructure ∧ orderOf frobC7Aut = 3 := by
  let e := withZeroCyclicMulEquiv GF8.card_eq_eight GF8.alphaUnit GF8.orderOf_alphaUnit
  have hcomm : ∀ x : WithZero (Multiplicative (ZMod 7)), e (liftWithZero frobC7Aut x) = (e x) ^ 2 := by
    intro x; cases x with
    | zero => exact (zero_pow two_ne_zero).symm
    | coe a =>
      have : liftWithZero frobC7Aut (a : WithZero (Multiplicative (ZMod 7))) =
          (a : WithZero (Multiplicative (ZMod 7))) ^ 2 := by
        change ((a ^ 2 : Multiplicative (ZMod 7)) : WithZero (Multiplicative (ZMod 7))) =
          (a : WithZero (Multiplicative (ZMod 7))) ^ 2
        exact WithZero.coe_pow a 2
      rw [this, map_pow]
  have hstab : Stabilizes frobC7Aut f8Additive.toAdditiveStructure := fun x => by
    apply e.injective; rw [hcomm]
    change (e (e.symm (e x + 1))) ^ 2 = e (e.symm (e (liftWithZero frobC7Aut x) + 1))
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hcomm]
    have h2 : (2 : GF8) = 0 := CharP.cast_eq_zero GF8 2
    calc (e x + 1) ^ 2 = (e x) ^ 2 + 1 + 2 * e x := by ring
      _ = (e x) ^ 2 + 1 := by rw [h2, zero_mul, add_zero]
  have hord : orderOf frobC7Aut = 3 := by
    rw [orderOf_eq_iff (by omega : 0 < 3)]
    refine ⟨by ext a; rcases Multiplicative.ofAdd.surjective a with ⟨k, rfl⟩; fin_cases k <;> decide,
      fun m hm0 hm3 h => ?_⟩
    have hx := congr_arg (fun φ : Multiplicative (ZMod 7) ≃* Multiplicative (ZMod 7) =>
      φ (Multiplicative.ofAdd 1)) h
    interval_cases m <;> exact absurd hx (by decide)
  exact ⟨hstab, hord⟩

/-! ## Section 4 — Archimedean Degree-2 Cap (`ℝ`, `ℂ`) and `IsEmpty (ℝ ≃+* ℚ_[p])` -/

/-- **Proved:** Every ring automorphism of `ℝ` is the identity (`Aut_Ring(ℝ) = {id}`), so
`orderOf e = 1` and `Nat.card (ℝ ≃+* ℝ) = 1`.

**Intuition:** Squares detect positivity and `ℚ` is dense in `ℝ`, ruling out any nontrivial
ring automorphism of `ℝ`. -/
@[unconditional]
theorem real_ringEquiv_eq_refl :
    (∀ e : ℝ ≃+* ℝ, e = RingEquiv.refl ℝ) ∧
    (∀ e : ℝ ≃+* ℝ, orderOf e = 1) ∧
    Nat.card (ℝ ≃+* ℝ) = 1 := by
  have heq : ∀ e : ℝ ≃+* ℝ, e = RingEquiv.refl ℝ := fun e => by
    have hmono : ∀ x y : ℝ, x ≤ y → e x ≤ e y := fun x y hxy => by
      have hpos : 0 ≤ e (y - x) := by
        rw [(Real.sq_sqrt (sub_nonneg.mpr hxy)).symm, map_pow]; exact sq_nonneg _
      rw [map_sub] at hpos; linarith
    have hstrict : ∀ x y : ℝ, x < y → e x < e y := fun x y hxy =>
      lt_of_le_of_ne (hmono x y hxy.le) (fun h => hxy.ne (e.injective h))
    ext x; change e x = x; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have := hstrict q x hq2; rw [map_ratCast] at this; linarith
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
      have := hstrict x q hq1; rw [map_ratCast] at this; linarith
  have eUnit : (ℝ ≃+* ℝ) ≃ Unit :=
    { toFun := fun _ => (), invFun := fun _ => RingEquiv.refl ℝ,
      left_inv := fun e => (heq e).symm, right_inv := fun _ => rfl }
  exact ⟨heq, fun e => by rw [heq e]; exact orderOf_one, by rw [Nat.card_congr eUnit]; simp⟩

/-- **Proved:** `Module.finrank ℝ ℂ = 2` and complex conjugation has exact order `2`. -/
@[unconditional]
theorem finrank_real_complex_and_conj_order_two :
    Module.finrank ℝ ℂ = 2 ∧ orderOf (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) = 2 := by
  have hfr : Module.finrank ℝ ℂ = 2 := by
    let e : ℂ ≃ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun z => (z.re, z.im), invFun := fun p => ⟨p.1, p.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => by ext <;> simp }
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hord : orderOf (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) = 2 := by
    rw [orderOf_eq_iff (by omega : 0 < 2)]
    refine ⟨by ext z; change star (star z) = z; exact star_star z, fun m hm0 hm2 h => ?_⟩
    interval_cases m
    have hI := congr_arg (fun σ : ℂ ≃ₐ[ℝ] ℂ => (σ Complex.I).im) h
    change (-1 : ℝ) = 1 at hI; norm_num at hI
  exact ⟨hfr, hord⟩

/-- **Proved:** Every `ℝ`-algebra automorphism of `ℂ` satisfies `σ² = id` and `orderOf σ ≠ 3`.

**Intuition:** Unlike finite places admitting Frobenius of order `3` (already at `𝔽₈`),
archimedean automorphisms cap strictly at order `2`. -/
@[unconditional]
theorem complex_algEquiv_order_cap (σ : ℂ ≃ₐ[ℝ] ℂ) :
    σ.trans σ = AlgEquiv.refl ∧ orderOf σ ≠ 3 := by
  have hI_sq : σ Complex.I ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hsq : σ.trans σ = AlgEquiv.refl := by
    ext z; change σ (σ z) = z
    have hdecomp : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    have hsmul : ∀ (r : ℝ) (w : ℂ), σ (r • w) = r • σ w := fun r w =>
      σ.toLinearEquiv.map_smul r w
    rw [hdecomp, map_add, hsmul, hsmul, map_add, hsmul, hsmul, map_one, map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hI_sq with hpos | hneg
    · rw [hpos, hpos]
    · rw [hneg, map_neg, hneg, neg_neg]
  exact ⟨hsq, fun h3 => by
    have hdvd : orderOf σ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hsq
    rw [h3] at hdvd; omega⟩

/-- **Proved:** For every prime `p`, there is no ring isomorphism `ℝ ≃+* ℚ_[p]`.

**Intuition:** Every prime `p` has a square root in `ℝ`, whereas `v_p(p) = 1` is odd in `ℚ_[p]`. -/
@[unconditional]
theorem no_real_ringEquiv_padic (p : ℕ) [Fact p.Prime] : IsEmpty (ℝ ≃+* ℚ_[p]) := by
  refine ⟨fun e => ?_⟩
  let y : ℚ_[p] := e (Real.sqrt p)
  have hsq : y ^ 2 = (p : ℚ_[p]) := by
    change e (Real.sqrt p) ^ 2 = (p : ℚ_[p])
    rw [← map_pow, Real.sq_sqrt (Nat.cast_nonneg p), map_natCast]
  have hval := congr_arg Padic.valuation hsq
  rw [Padic.valuation_pow, Padic.valuation_p] at hval; omega

/-! ## Section 5 — Headline Theorem -/

/-- **Proved:** Unified headline certificate bundling the `M₁..M₆` Connes–Consani census
(`2, 1, 1, 2, 0, 2` with Boolean semifield `𝔹` at `M₁` and `M₅` empty), the general
prime-power criterion `Nonempty (FieldAdditiveStructure (Multiplicative (ZMod n))) ↔ IsPrimePow (n + 1)`,
Frobenius stabilisers on `M₃` (order `2`) and `M₇` (order `3`), explicit `GF8 = 𝔽₂[x]/(x³ + x + 1)`
order-`3` Frobenius vs. `Aut_Ring(ℝ) = {id}` (order `1`) and complex conjugation / degree-`2` cap
on `ℂ`, and `IsEmpty (ℝ ≃+* ℚ_[p])` for every prime `p`.

**Intuition:** Bare multiplicative cyclic monoids generate finite-field addition laws strictly
at prime-power sizes with unbounded Frobenius orders, sharply separated from the order-2
archimedean cap and `p`-adic valuations. -/
@[unconditional]
theorem additive_monoids_and_frobenius_headline :
    (Nat.card (AdditiveStructure (Multiplicative (ZMod 1))) = 2 ∧
      Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 1))) = 1 ∧
      ¬ Function.Bijective boolAdditive.s ∧
      Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 2))) = 1 ∧
      Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 3))) = 1 ∧
      Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 4))) = 2 ∧
      IsEmpty (FieldAdditiveStructure (Multiplicative (ZMod 5))) ∧
      Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 6))) = 2) ∧
    ((∀ n : ℕ, 1 ≤ n →
        (Nonempty (FieldAdditiveStructure (Multiplicative (ZMod n))) ↔ IsPrimePow (n + 1))) ∧
      Stabilizes frobC3Aut f4Additive.toAdditiveStructure ∧
      Stabilizes frobC7Aut f8Additive.toAdditiveStructure ∧
      orderOf frobC7Aut = 3) ∧
    (Fintype.card GF8 = 8 ∧
      GF8.alpha ^ 3 + GF8.alpha + 1 = 0 ∧
      orderOf GF8.frob8Equiv = 3 ∧
      Nat.card (ℝ ≃+* ℝ) = 1 ∧
      Module.finrank ℝ ℂ = 2 ∧
      orderOf (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) = 2 ∧
      (∀ σ : ℂ ≃ₐ[ℝ] ℂ, σ.trans σ = AlgEquiv.refl ∧ orderOf σ ≠ 3)) ∧
    (∀ (p : ℕ) [Fact p.Prime], IsEmpty (ℝ ≃+* ℚ_[p])) :=
  ⟨⟨card_additive_C1.1, card_additive_C1.2, boolAdditive_idempotent_and_nonbijective.2,
    card_fieldAdditive_C2, card_fieldAdditive_C3.2, card_fieldAdditive_C4,
    isEmpty_fieldAdditive_C5, card_fieldAdditive_C6⟩,
   ⟨nonempty_fieldAdditiveStructure_iff_isPrimePow,
    frobC3Aut_stabilizes_and_order_two.1,
    frobC7Aut_stabilizes_f8_and_order_three.1,
    frobC7Aut_stabilizes_f8_and_order_three.2⟩,
   ⟨GF8.card_eq_eight, GF8.alpha_minpoly, GF8.frob8_exact_order_three.2.2.2,
    real_ringEquiv_eq_refl.2.2, finrank_real_complex_and_conj_order_two.1,
    finrank_real_complex_and_conj_order_two.2, complex_algEquiv_order_cap⟩,
   fun p _ => no_real_ringEquiv_padic p⟩

end UniversalRelativityCert.Arithmetic.AdditiveMonoidsAndFrobenius
