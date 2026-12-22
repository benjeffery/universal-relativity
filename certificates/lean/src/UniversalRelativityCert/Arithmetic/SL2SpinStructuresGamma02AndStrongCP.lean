import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Arithmetic.SymplecticQuadraticRefinementsZMod2

set_option autoImplicit false

/-!
# `SL₂(𝔽₂) ≅ S₃` Spin-Structure Orbits, `Γ₀(2)` Uniqueness of `qWrapR`, and Mod-4 Lift

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the exact discrete modular,
spin-structure, Weil-cocycle, Heisenberg, and mod-4 lift algebra, reusing `sgn2`, `omega2`,
`IsQuadRef`, `qEvenRS`, `qEvenS`, `qWrapR`, `qOdd`, `quadGaussSum`, `arfInvariant`, and
`quad_refinements_classification_zmod2sq` from
`UniversalRelativityCert.Arithmetic.SymplecticQuadraticRefinementsZMod2`:
1. **Exact `SL₂(ZMod 2) ≅ S₃` group structure:**
   Defines `SL2 R` for any commutative ring `R` with a full `Group` instance and reduction
   homomorphism `red42 : SL2 (ZMod 4) →* SL2 (ZMod 2)`. Enumerates all `6` elements
   `{I, S, T, ST, TS, STS}` of `SL2 (ZMod 2)`, proves exact inverses, exact orders
   `(1, 2, 2, 3, 3, 2)`, the braid relation `S * T * S = T * S * T`, non-commutativity
   `S * T ≠ T * S`, and an explicit group isomorphism `sl2ZMod2MulEquivPermFin3 :
   SL2 (ZMod 2) ≃* Equiv.Perm (Fin 3)` realizing the faithful left action on `𝔽₂² \ {0}`.
   Proves that the left action `(g • q)(v) = q(g⁻¹ v)` preserves `omega2`, `IsQuadRef`,
   `quadGaussSum`, and `arfInvariant`.
2. **Orbit–stabilizer decomposition and `Γ₀(2)` uniqueness theorem:**
   Proves that `{qOdd}` is the unique orbit of size `1` (stabilizer = all `6` elements of
   `SL2 (ZMod 2)`), and `{qEvenRS, qEvenS, qWrapR}` is a single transitive orbit of size `3`
   with exact order-`2` stabilizers `Stab(qEvenRS) = {I, S}` (`Γ_θ mod 2`),
   `Stab(qEvenS) = {I, STS}` (`Γ⁰(2) mod 2`), and `Stab(qWrapR) = {I, T}` (`Γ₀(2) mod 2`).
   Proves the uniqueness theorem `qWrapR_unique_even_T_invariant`:
   for every `q : ZMod 2 × ZMod 2 → ℤ`,
   `IsQuadRef q ∧ arfInvariant q = 0 ∧ (∀ r s, q (r + s, s) = q (r, s)) ↔ q = qWrapR`.
   Includes negative controls: `T`-invariance alone allows `{qOdd, qWrapR}` (`2` solutions),
   `Arf = 0` alone allows `{qEvenRS, qEvenS, qWrapR}` (`3` solutions), and `T` swaps
   `qEvenRS ↔ qEvenS`.
3. **Linear characteristics vs. symmetric Weil cocycle and discrete Heisenberg cocycle:**
   Defines `m3(r, s) = 1`, `m4(r, s) = (-1)^s`, `m2(r, s) = (-1)^r`, `m1(r, s) = (-1)^{r+s}` and
   proves the Weil-cocycle identity `q_α(r, s) = sgn2 (r * s) * m_α(r, s)` for all four
   `α ∈ {1, 2, 3, 4}`, with cubing stability `x ^ 3 = x` for `x ∈ {±1}`. Proves the exact
   catch: `m2` fails `T`-invariance (`m2 (1, 1) = -1 ≠ 1 = m2 (0, 1)`), while `qWrapR` is
   `T`-invariant with `qWrapR (1, 1) = 1`. Formalizes the order-`8` discrete Heisenberg group
   on `ZMod 2 × ZMod 2 × ZMod 2` (proving associativity, commutator `omega2`, non-coboundary
   of the Heisenberg cocycle `sgn2 (a.1 * b.2)` among nowhere-vanishing functions, and the
   coboundary identity for `qWrapR`) and evaluates the exact 5-wrap sign vector
   `[-1, -1, 1, 1, 1]` on `[(3, 0), (1, 0), (0, 3), (0, 1), (1, 1)]`.
4. **Exact mod-4 lift `SL₂(ZMod 4)`:**
   Constructs the explicit bijection `SL2 (ZMod 4) ≃ SL2 (ZMod 2) × (ZMod 2 × ZMod 2 × ZMod 2)`
   via surjectivity of `red42` and the exact parametrization `[[1+2x, 2y], [2z, 1+2x]]` of
   `ker(red42)`. Proves `Fintype.card (SL2 (ZMod 4)) = 48`, `Fintype.card (ker red42) = 8`,
   `Fintype.card (gamma02Mod4) = 16` (exact index `3`), `g ∈ Γ₀(2) mod 4 ↔ (g.c : ZMod 2) = 0`,
   and proves the three left cosets `{I₄, S₄, TS₄} · Γ₀(2)` are pairwise disjoint, cover
   `SL2 (ZMod 4)`, and map `qWrapR ↦ (qWrapR, qEvenS, qEvenRS)` under `red42`.
5. **Master headline theorem:** `sl2_spin_structures_gamma02_and_strong_cp_headline`.

**Intuition:** Each of the three even spin structures on `𝔽₂²` takes the value `-1` on a
unique nonzero vector (`qWrapR` on `(1, 0)`, `qEvenS` on `(0, 1)`, `qEvenRS` on `(1, 1)`), so
`SL₂(𝔽₂) ≅ S₃` permutes them faithfully, `Γ₀(2)` singles out `qWrapR` uniquely among even
refinements, and the symmetric Weil factor `(-1)^{rs}` corrects the `T`-transformation failure
of the bare linear characteristic `(-1)^r`.

* **Scope:** Covers the exact finite modular, spin-structure, Weil-cocycle, Heisenberg,
  and mod-4 lift algebra over `ZMod 2`, `ZMod 4`, and `ℤ`. Analytic Jacobi theta nullwert and
  transformation identities lie outside Lean's finite algebraic subdomain here.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from standard
  Lean kernel foundations (`[propext, Classical.choice, Quot.sound]`). The spin comparison fixes
  the `T`-move and the wrap sign.
-/

namespace UniversalRelativityCert.Arithmetic.SL2SpinStructuresGamma02AndStrongCP

open UniversalRelativityCert.Arithmetic.SymplecticQuadraticRefinementsZMod2

/--
Special linear group `SL₂(R)` represented by explicit matrix entries `(a, b; c, d)` with
`a * d - b * c = 1` over any commutative ring `R`.
-/
@[ext]
structure SL2 (R : Type*) [CommRing R] where
  a : R
  b : R
  c : R
  d : R
  det_eq : a * d - b * c = 1
  deriving DecidableEq

namespace SL2

variable {R : Type*} [CommRing R]

instance : One (SL2 R) where
  one := ⟨1, 0, 0, 1, by ring⟩

instance : Mul (SL2 R) where
  mul g h :=
    ⟨g.a * h.a + g.b * h.c,
     g.a * h.b + g.b * h.d,
     g.c * h.a + g.d * h.c,
     g.c * h.b + g.d * h.d,
     by
       have hg := g.det_eq; have hh := h.det_eq
       calc (g.a * h.a + g.b * h.c) * (g.c * h.b + g.d * h.d) -
              (g.a * h.b + g.b * h.d) * (g.c * h.a + g.d * h.c)
           = (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) := by ring
         _ = 1 * 1 := by rw [hg, hh]
         _ = 1 := one_mul 1⟩

instance : Inv (SL2 R) where
  inv g :=
    ⟨g.d, -g.b, -g.c, g.a,
     by
       calc g.d * g.a - (-g.b) * (-g.c) = g.a * g.d - g.b * g.c := by ring
         _ = 1 := g.det_eq⟩

@[simp] lemma one_a : (1 : SL2 R).a = 1 := rfl
@[simp] lemma one_b : (1 : SL2 R).b = 0 := rfl
@[simp] lemma one_c : (1 : SL2 R).c = 0 := rfl
@[simp] lemma one_d : (1 : SL2 R).d = 1 := rfl

@[simp] lemma mul_a (g h : SL2 R) : (g * h).a = g.a * h.a + g.b * h.c := rfl
@[simp] lemma mul_b (g h : SL2 R) : (g * h).b = g.a * h.b + g.b * h.d := rfl
@[simp] lemma mul_c (g h : SL2 R) : (g * h).c = g.c * h.a + g.d * h.c := rfl
@[simp] lemma mul_d (g h : SL2 R) : (g * h).d = g.c * h.b + g.d * h.d := rfl

@[simp] lemma inv_a (g : SL2 R) : g⁻¹.a = g.d := rfl
@[simp] lemma inv_b (g : SL2 R) : g⁻¹.b = -g.b := rfl
@[simp] lemma inv_c (g : SL2 R) : g⁻¹.c = -g.c := rfl
@[simp] lemma inv_d (g : SL2 R) : g⁻¹.d = g.a := rfl

instance : Group (SL2 R) where
  mul_assoc g h k := by ext <;> simp <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    have hg := g.det_eq
    ext <;> simp <;> first | linear_combination hg | ring

/-- Left matrix-vector action of `SL2 R` on `R × R`. -/
def actVec (g : SL2 R) (v : R × R) : R × R :=
  (g.a * v.1 + g.b * v.2, g.c * v.1 + g.d * v.2)

lemma actVec_one (v : R × R) : actVec (1 : SL2 R) v = v := by
  ext <;> simp [actVec]

lemma actVec_mul (g h : SL2 R) (v : R × R) :
    actVec (g * h) v = actVec g (actVec h v) := by
  ext <;> simp [actVec] <;> ring

lemma actVec_inv_left (g : SL2 R) (v : R × R) :
    actVec g⁻¹ (actVec g v) = v := by
  rw [← actVec_mul, inv_mul_cancel, actVec_one]

lemma actVec_inv_right (g : SL2 R) (v : R × R) :
    actVec g (actVec g⁻¹ v) = v := by
  rw [← actVec_mul, mul_inv_cancel, actVec_one]

lemma actVec_add (g : SL2 R) (u v : R × R) :
    actVec g (u + v) = actVec g u + actVec g v := by
  ext <;> simp [actVec] <;> ring

/-- Entrywise ring-homomorphism functoriality for `SL2`. -/
def mapHom {S : Type*} [CommRing S] (f : R →+* S) : SL2 R →* SL2 S where
  toFun g :=
    ⟨f g.a, f g.b, f g.c, f g.d, by
      calc f g.a * f g.d - f g.b * f g.c = f (g.a * g.d - g.b * g.c) := by simp
        _ = f 1 := by rw [g.det_eq]
        _ = 1 := map_one f⟩
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp

@[simp] lemma mapHom_a {S : Type*} [CommRing S] (f : R →+* S) (g : SL2 R) :
    (mapHom f g).a = f g.a := rfl
@[simp] lemma mapHom_b {S : Type*} [CommRing S] (f : R →+* S) (g : SL2 R) :
    (mapHom f g).b = f g.b := rfl
@[simp] lemma mapHom_c {S : Type*} [CommRing S] (f : R →+* S) (g : SL2 R) :
    (mapHom f g).c = f g.c := rfl
@[simp] lemma mapHom_d {S : Type*} [CommRing S] (f : R →+* S) (g : SL2 R) :
    (mapHom f g).d = f g.d := rfl

end SL2

/-- Standard identity matrix `I ∈ SL₂(ZMod 2)`. -/
def mI : SL2 (ZMod 2) := ⟨1, 0, 0, 1, by decide⟩

/-- Standard inversion generator `S = [[0, 1], [1, 0]] ∈ SL₂(ZMod 2)`. -/
def mS : SL2 (ZMod 2) := ⟨0, 1, 1, 0, by decide⟩

/-- Standard translation generator `T = [[1, 1], [0, 1]] ∈ SL₂(ZMod 2)`. -/
def mT : SL2 (ZMod 2) := ⟨1, 1, 0, 1, by decide⟩

/-- Composite element `ST = [[0, 1], [1, 1]] ∈ SL₂(ZMod 2)`. -/
def mST : SL2 (ZMod 2) := ⟨0, 1, 1, 1, by decide⟩

/-- Composite element `TS = [[1, 1], [1, 0]] ∈ SL₂(ZMod 2)`. -/
def mTS : SL2 (ZMod 2) := ⟨1, 1, 1, 0, by decide⟩

/-- Composite element `STS = [[1, 0], [1, 1]] ∈ SL₂(ZMod 2)`. -/
def mSTS : SL2 (ZMod 2) := ⟨1, 0, 1, 1, by decide⟩

lemma mI_eq_one : mI = 1 := rfl
lemma mST_eq : mS * mT = mST := by ext <;> decide
lemma mTS_eq : mT * mS = mTS := by ext <;> decide
lemma mSTS_eq : mS * mT * mS = mSTS := by ext <;> decide

/-- Exhaustive enumeration of all 6 elements of `SL₂(ZMod 2)`. -/
def sl2ZMod2List : List (SL2 (ZMod 2)) := [mI, mS, mT, mST, mTS, mSTS]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

lemma sl2ZMod2_exhaustive (g : SL2 (ZMod 2)) :
    g = mI ∨ g = mS ∨ g = mT ∨ g = mST ∨ g = mTS ∨ g = mSTS := by
  rcases g with ⟨a, b, c, d, hdet⟩
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl
  all_goals first
    | (exfalso; exact absurd hdet (by decide))
    | (exact Or.inl rfl)
    | (exact Or.inr (Or.inl rfl))
    | (exact Or.inr (Or.inr (Or.inl rfl)))
    | (exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | (exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

lemma sl2ZMod2_mem_list (g : SL2 (ZMod 2)) : g ∈ sl2ZMod2List := by
  rcases sl2ZMod2_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sl2ZMod2List]

lemma sl2ZMod2_nodup : sl2ZMod2List.Nodup := by
  simp only [sl2ZMod2List, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, not_or, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  all_goals
    intro h
    have ha := congrArg SL2.a h; have hb := congrArg SL2.b h
    have hc := congrArg SL2.c h; have hd := congrArg SL2.d h
    simp [mI, mS, mT, mST, mTS, mSTS] at ha hb hc hd

instance : Fintype (SL2 (ZMod 2)) where
  elems := ⟨sl2ZMod2List, sl2ZMod2_nodup⟩
  complete := sl2ZMod2_mem_list

lemma card_sl2ZMod2 : Fintype.card (SL2 (ZMod 2)) = 6 := by
  change sl2ZMod2List.length = 6
  rfl

/-- Ordered enumeration of the three nonzero vectors of `𝔽₂²`:
`0 ↦ (1, 0)`, `1 ↦ (0, 1)`, `2 ↦ (1, 1)`. -/
def nzVec : Fin 3 → ZMod 2 × ZMod 2
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (1, 1)

/-- Inverse index of a nonzero vector in `𝔽₂² \ {0}`. -/
def nzIdx (v : ZMod 2 × ZMod 2) : Fin 3 :=
  if v = (0, 1) then 1 else if v = (1, 1) then 2 else 0

lemma nzIdx_nzVec (i : Fin 3) : nzIdx (nzVec i) = i := by
  fin_cases i <;> simp [nzIdx, nzVec]

lemma nzVec_nzIdx {v : ZMod 2 × ZMod 2} (hv : v ≠ (0, 0)) : nzVec (nzIdx v) = v := by
  rcases v with ⟨r, s⟩
  rcases zmod2_eq_zero_or_one r with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one s with rfl | rfl
  · exact absurd rfl hv
  · simp [nzIdx, nzVec]
  · simp [nzIdx, nzVec]
  · simp [nzIdx, nzVec]

lemma actVec_nz (g : SL2 (ZMod 2)) (v : ZMod 2 × ZMod 2) (hv : v ≠ (0, 0)) :
    SL2.actVec g v ≠ (0, 0) := by
  intro h
  have := SL2.actVec_inv_left g v
  rw [h] at this
  have hzero : SL2.actVec g⁻¹ (0, 0) = (0, 0) := by ext <;> simp [SL2.actVec]
  rw [hzero] at this
  exact hv this.symm

/-- Permutation of `Fin 3` induced by the left action of `SL2 (ZMod 2)` on `𝔽₂² \ {0}`. -/
def toPermFin3 (g : SL2 (ZMod 2)) : Equiv.Perm (Fin 3) where
  toFun i := nzIdx (SL2.actVec g (nzVec i))
  invFun i := nzIdx (SL2.actVec g⁻¹ (nzVec i))
  left_inv i := by
    have hnz : nzVec i ≠ (0, 0) := by fin_cases i <;> simp [nzVec]
    dsimp only
    rw [nzVec_nzIdx (actVec_nz g _ hnz), SL2.actVec_inv_left, nzIdx_nzVec]
  right_inv i := by
    have hnz : nzVec i ≠ (0, 0) := by fin_cases i <;> simp [nzVec]
    dsimp only
    rw [nzVec_nzIdx (actVec_nz g⁻¹ _ hnz), SL2.actVec_inv_right, nzIdx_nzVec]

private lemma det_of_perm_fin3 (σ : Equiv.Perm (Fin 3)) :
    (nzVec (σ 0)).1 * (nzVec (σ 1)).2 - (nzVec (σ 1)).1 * (nzVec (σ 0)).2 = 1 := by
  have hne : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have h0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by
    generalize σ 0 = x; fin_cases x <;> simp
  have h1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by
    generalize σ 1 = x; fin_cases x <;> simp
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · rw [h0, h1]; simp [nzVec]
  · rw [h0, h1]; simp [nzVec]
  · rw [h0, h1]; simp [nzVec]
  · exact absurd (h0.trans h1.symm) hne
  · rw [h0, h1]; simp [nzVec]
  · rw [h0, h1]; simp [nzVec]
  · rw [h0, h1]; simp [nzVec]
  · exact absurd (h0.trans h1.symm) hne

/-- Explicit matrix of `SL2 (ZMod 2)` realizing a permutation of `𝔽₂² \ {0}`. -/
def ofPermFin3 (σ : Equiv.Perm (Fin 3)) : SL2 (ZMod 2) :=
  ⟨(nzVec (σ 0)).1, (nzVec (σ 1)).1, (nzVec (σ 0)).2, (nzVec (σ 1)).2, det_of_perm_fin3 σ⟩

/-- Explicit group isomorphism `SL₂(ZMod 2) ≃* Equiv.Perm (Fin 3)` via the faithful action
on `𝔽₂² \ {0}`. -/
def sl2ZMod2MulEquivPermFin3 : SL2 (ZMod 2) ≃* Equiv.Perm (Fin 3) where
  toFun := toPermFin3
  invFun := ofPermFin3
  left_inv g := by
    rcases sl2ZMod2_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (ext <;> simp [ofPermFin3, toPermFin3, SL2.actVec, nzVec, nzIdx,
                     mI, mS, mT, mST, mTS, mSTS])
  right_inv σ := by
    ext i
    have hinj := σ.injective
    have hcase : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
    rcases hcase (σ 0) with ha | ha | ha <;>
      rcases hcase (σ 1) with hb | hb | hb <;>
      rcases hcase (σ 2) with hc | hc | hc
    all_goals first
      | exact absurd (hinj (ha.trans hb.symm)) (by decide)
      | exact absurd (hinj (ha.trans hc.symm)) (by decide)
      | exact absurd (hinj (hb.trans hc.symm)) (by decide)
      | (fin_cases i <;>
          simp [toPermFin3, ofPermFin3, ha, hb, hc, nzVec, nzIdx, SL2.actVec, zmod2_one_add_one])
  map_mul' g h := by
    ext i
    simp only [Equiv.Perm.mul_apply, toPermFin3, Equiv.coe_fn_mk]
    have hnz : nzVec i ≠ (0, 0) := by fin_cases i <;> simp [nzVec]
    rw [nzVec_nzIdx (actVec_nz h _ hnz), SL2.actVec_mul]

/-- Left action of `SL2 (ZMod 2)` on functions `ZMod 2 × ZMod 2 → ℤ`:
`(g • q)(v) = q(g⁻¹ v)`. -/
def actQuad (g : SL2 (ZMod 2)) (q : ZMod 2 × ZMod 2 → ℤ) : ZMod 2 × ZMod 2 → ℤ :=
  fun v => q (SL2.actVec g⁻¹ v)

lemma actQuad_one (q : ZMod 2 × ZMod 2 → ℤ) : actQuad mI q = q := by
  funext v; simp [actQuad, mI_eq_one, SL2.actVec_one]

lemma actQuad_mul (g h : SL2 (ZMod 2)) (q : ZMod 2 × ZMod 2 → ℤ) :
    actQuad (g * h) q = actQuad g (actQuad h q) := by
  funext v; simp only [actQuad, mul_inv_rev, SL2.actVec_mul]

/--
**Proved:** `SL₂(ZMod 2)` has cardinality `6`, consists of `{I, S, T, ST, TS, STS}` with exact
inverses, exact element orders `(1, 2, 2, 3, 3, 2)`, satisfies the braid relation
`STS = TST`, is non-abelian (`ST ≠ TS`), and is isomorphic as a group to `Equiv.Perm (Fin 3)`
via its faithful left action on `𝔽₂² \ {0}`.

**Intuition:** Establishes the exact `SL₂(𝔽₂) ≅ S₃` symmetry acting on the three nonzero
elements of `𝔽₂²` (and therefore on the three even spin structures).
-/
@[unconditional]
theorem sl2_zmod2_iso_s3_and_orders :
    Fintype.card (SL2 (ZMod 2)) = 6 ∧
    (∀ g : SL2 (ZMod 2), g = mI ∨ g = mS ∨ g = mT ∨ g = mST ∨ g = mTS ∨ g = mSTS) ∧
    (mI⁻¹ = mI ∧ mS⁻¹ = mS ∧ mT⁻¹ = mT ∧ mST⁻¹ = mTS ∧ mTS⁻¹ = mST ∧ mSTS⁻¹ = mSTS) ∧
    (orderOf mI = 1 ∧ orderOf mS = 2 ∧ orderOf mT = 2 ∧
      orderOf mST = 3 ∧ orderOf mTS = 3 ∧ orderOf mSTS = 2) ∧
    mS * mT * mS = mT * mS * mT ∧
    mS * mT ≠ mT * mS ∧
    Nonempty (SL2 (ZMod 2) ≃* Equiv.Perm (Fin 3)) := by
  have hne : ∀ g : SL2 (ZMod 2), (g.a ≠ 1 ∨ g.b ≠ 0 ∨ g.c ≠ 0 ∨ g.d ≠ 1) → g ≠ 1 := by
    intro g h heq
    subst heq
    simp at h
  have hS_ne : mS ≠ 1 := hne mS (Or.inl (by decide))
  have hT_ne : mT ≠ 1 := hne mT (Or.inr (Or.inl (by decide)))
  have hST_ne : mST ≠ 1 := hne mST (Or.inl (by decide))
  have hTS_ne : mTS ≠ 1 := hne mTS (Or.inr (Or.inl (by decide)))
  have hSTS_ne : mSTS ≠ 1 := hne mSTS (Or.inr (Or.inr (Or.inl (by decide))))
  have hS2 : mS ^ 2 = 1 := by rw [sq]; ext <;> simp [mS]
  have hT2 : mT ^ 2 = 1 := by rw [sq]; ext <;> simp [mT, zmod2_one_add_one]
  have hSTS2 : mSTS ^ 2 = 1 := by rw [sq]; ext <;> simp [mSTS, zmod2_one_add_one]
  have hST3 : mST ^ 3 = 1 := by rw [pow_succ, sq]; ext <;> simp [mST] <;> decide
  have hTS3 : mTS ^ 3 = 1 := by rw [pow_succ, sq]; ext <;> simp [mTS] <;> decide
  have hBraid : mS * mT * mS = mT * mS * mT := by ext <;> simp [mS, mT, zmod2_one_add_one]
  have hNonAb : mS * mT ≠ mT * mS := fun h => by
    have := congrArg SL2.a h; simp [mS, mT] at this
  refine ⟨card_sl2ZMod2, sl2ZMod2_exhaustive,
    ⟨by ext <;> simp [mI], by ext <;> simp [mS], by ext <;> simp [mT],
     by ext <;> simp [mST, mTS], by ext <;> simp [mST, mTS], by ext <;> simp [mSTS]⟩,
    ⟨by simp [mI_eq_one], orderOf_eq_prime hS2 hS_ne, orderOf_eq_prime hT2 hT_ne,
     orderOf_eq_prime hST3 hST_ne, orderOf_eq_prime hTS3 hTS_ne,
     orderOf_eq_prime hSTS2 hSTS_ne⟩,
    hBraid, hNonAb, ⟨sl2ZMod2MulEquivPermFin3⟩⟩

/--
**Proved:** Every element `g ∈ SL₂(ZMod 2)` preserves the symplectic pairing `omega2`, the
quadratic-refinement predicate `IsQuadRef`, the Gauss sum `quadGaussSum`, and the Arf invariant
`arfInvariant` under the left action `actQuad g q v = q (g⁻¹ v)`.

**Intuition:** Symplectic transformations act strictly as symmetries of the space of spin
structures on `𝔽₂²`, preserving the even/odd Arf parity.
-/
@[unconditional]
theorem sl2_zmod2_preserves_omega2_and_arf (g : SL2 (ZMod 2)) :
    (∀ u v : ZMod 2 × ZMod 2, omega2 (SL2.actVec g u) (SL2.actVec g v) = omega2 u v) ∧
    (∀ q : ZMod 2 × ZMod 2 → ℤ, IsQuadRef q → IsQuadRef (actQuad g q)) ∧
    (∀ q : ZMod 2 × ZMod 2 → ℤ, quadGaussSum (actQuad g q) = quadGaussSum q) ∧
    (∀ q : ZMod 2 × ZMod 2 → ℤ, arfInvariant (actQuad g q) = arfInvariant q) := by
  have homega : ∀ u v : ZMod 2 × ZMod 2,
      omega2 (SL2.actVec g u) (SL2.actVec g v) = omega2 u v := by
    intro u v
    have hchar2 : ∀ x : ZMod 2, x + x = 0 := zmod2_add_self
    have hneg : ∀ x : ZMod 2, -x = x := zmod2_neg_eq
    have hdet' : g.a * g.d + g.b * g.c = 1 := by
      have := g.det_eq; rwa [sub_eq_add_neg, hneg] at this
    dsimp [omega2, SL2.actVec]
    calc (g.a * u.1 + g.b * u.2) * (g.c * v.1 + g.d * v.2) +
           (g.c * u.1 + g.d * u.2) * (g.a * v.1 + g.b * v.2)
        = (g.a * g.c + g.a * g.c) * (u.1 * v.1) +
          (g.b * g.d + g.b * g.d) * (u.2 * v.2) +
          (g.a * g.d + g.b * g.c) * (u.1 * v.2 + u.2 * v.1) := by ring
      _ = 0 * (u.1 * v.1) + 0 * (u.2 * v.2) + 1 * (u.1 * v.2 + u.2 * v.1) := by
          rw [hchar2, hchar2, hdet']
      _ = u.1 * v.2 + u.2 * v.1 := by ring
  have homega_inv : ∀ u v : ZMod 2 × ZMod 2,
      omega2 (SL2.actVec g⁻¹ u) (SL2.actVec g⁻¹ v) = omega2 u v := by
    intro u v
    have := homega (SL2.actVec g⁻¹ u) (SL2.actVec g⁻¹ v)
    rw [SL2.actVec_inv_right, SL2.actVec_inv_right] at this
    exact this.symm
  have hQ : ∀ q : ZMod 2 × ZMod 2 → ℤ, IsQuadRef q → IsQuadRef (actQuad g q) := by
    intro q ⟨h0, hadd⟩
    refine ⟨?_, ?_⟩
    · dsimp [actQuad]
      have hz : SL2.actVec g⁻¹ (0, 0) = (0, 0) := by ext <;> simp [SL2.actVec]
      rw [hz, h0]
    · intro u v
      dsimp [actQuad]
      rw [SL2.actVec_add, hadd, homega_inv]
  have hG : ∀ q : ZMod 2 × ZMod 2 → ℤ, quadGaussSum (actQuad g q) = quadGaussSum q := by
    intro q
    dsimp [quadGaussSum, actQuad]
    exact Fintype.sum_equiv
      { toFun := SL2.actVec g⁻¹
        invFun := SL2.actVec g
        left_inv := SL2.actVec_inv_right g
        right_inv := SL2.actVec_inv_left g }
      (fun v => q (SL2.actVec g⁻¹ v)) q (fun _ => rfl)
  exact ⟨homega, hQ, hG, fun q => by simp [arfInvariant, hG]⟩

private lemma fun_eq_zmod2sq {f g : ZMod 2 × ZMod 2 → ℤ}
    (h00 : f (0, 0) = g (0, 0)) (h01 : f (0, 1) = g (0, 1))
    (h10 : f (1, 0) = g (1, 0)) (h11 : f (1, 1) = g (1, 1)) : f = g := by
  funext ⟨r, s⟩
  rcases zmod2_eq_zero_or_one r with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one s with rfl | rfl
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private lemma g_ne_of_entries {g h : SL2 (ZMod 2)} (p : g.a ≠ h.a ∨ g.b ≠ h.b ∨ g.c ≠ h.c ∨ g.d ≠ h.d) :
    g ≠ h := by
  intro heq; subst heq; simp at p

/--
**Proved:** Under the left action `actQuad` of `SL₂(ZMod 2)` on quadratic refinements:
1. `{qOdd}` is fixed by all `6` elements of `SL₂(ZMod 2)` (orbit size `1`, stabilizer size `6`).
2. `{qEvenRS, qEvenS, qWrapR}` forms a single transitive orbit of size `3` with exact order-`2`
   stabilizers: `Stab(qEvenRS) = {I, S}` (`Γ_θ mod 2`), `Stab(qEvenS) = {I, STS}` (`Γ⁰(2) mod 2`),
   and `Stab(qWrapR) = {I, T}` (`Γ₀(2) mod 2`).
3. Explicitly, `S • qWrapR = qEvenS`, `(TS) • qWrapR = qEvenRS`, and `T` swaps `qEvenRS ↔ qEvenS`.

**Intuition:** Records the exact `1 + 3` orbit decomposition of the four spin structures on `𝔽₂²`
and identifies the three index-`3` congruence subgroups `Γ_θ`, `Γ⁰(2)`, `Γ₀(2)` mod `2` with
the stabilizers of `qEvenRS`, `qEvenS`, and `qWrapR`.
-/
@[unconditional]
theorem sl2_zmod2_spin_structure_orbits_and_stabilizers :
    (∀ g : SL2 (ZMod 2), actQuad g qOdd = qOdd) ∧
    (∀ g : SL2 (ZMod 2), actQuad g qEvenRS = qEvenRS ↔ g = mI ∨ g = mS) ∧
    (∀ g : SL2 (ZMod 2), actQuad g qEvenS = qEvenS ↔ g = mI ∨ g = mSTS) ∧
    (∀ g : SL2 (ZMod 2), actQuad g qWrapR = qWrapR ↔ g = mI ∨ g = mT) ∧
    (∀ g : SL2 (ZMod 2), g = mI ∨ g = mT ↔ g.c = 0) ∧
    (∀ g : SL2 (ZMod 2), g = mI ∨ g = mSTS ↔ g.b = 0) ∧
    (actQuad mS qWrapR = qEvenS ∧
      actQuad mTS qWrapR = qEvenRS ∧
      actQuad mT qEvenRS = qEvenS ∧
      actQuad mT qEvenS = qEvenRS) := by
  have hOdd : ∀ g : SL2 (ZMod 2), actQuad g qOdd = qOdd := by
    intro g
    rcases sl2ZMod2_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact fun_eq_zmod2sq
        (by simp [actQuad, SL2.actVec, qOdd, mI, mS, mT, mST, mTS, mSTS, sgn2])
        (by simp [actQuad, SL2.actVec, qOdd, mI, mS, mT, mST, mTS, mSTS, sgn2, zmod2_one_add_one])
        (by simp [actQuad, SL2.actVec, qOdd, mI, mS, mT, mST, mTS, mSTS, sgn2, zmod2_one_add_one])
        (by simp [actQuad, SL2.actVec, qOdd, mI, mS, mT, mST, mTS, mSTS, sgn2, zmod2_one_add_one])
  have hStabRS : ∀ g : SL2 (ZMod 2), actQuad g qEvenRS = qEvenRS ↔ g = mI ∨ g = mS := by
    intro g
    rcases sl2ZMod2_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ => Or.inl rfl, fun _ => fun_eq_zmod2sq
        (by simp [actQuad, SL2.actVec, qEvenRS, mI, sgn2])
        (by simp [actQuad, SL2.actVec, qEvenRS, mI, sgn2])
        (by simp [actQuad, SL2.actVec, qEvenRS, mI, sgn2])
        (by simp [actQuad, SL2.actVec, qEvenRS, mI, sgn2])⟩
    · exact ⟨fun _ => Or.inr rfl, fun _ => fun_eq_zmod2sq
        (by simp [actQuad, SL2.actVec, qEvenRS, mS, sgn2])
        (by simp [actQuad, SL2.actVec, qEvenRS, mS, sgn2])
        (by simp [actQuad, SL2.actVec, qEvenRS, mS, sgn2])
        (by simp [actQuad, SL2.actVec, qEvenRS, mS, sgn2])⟩
    · exact ⟨fun h => absurd (congrFun h (0, 1))
        (by simp [actQuad, SL2.actVec, qEvenRS, mT, sgn2]),
        fun h => by rcases h with h | h <;> exact absurd h (g_ne_of_entries (by simp [mI, mS, mT]))⟩
    · exact ⟨fun h => absurd (congrFun h (1, 1))
        (by simp [actQuad, SL2.actVec, qEvenRS, mST, sgn2, zmod2_one_add_one]),
        fun h => by rcases h with h | h <;> exact absurd h (g_ne_of_entries (by simp [mI, mS, mST]))⟩
    · exact ⟨fun h => absurd (congrFun h (0, 1))
        (by simp [actQuad, SL2.actVec, qEvenRS, mTS, sgn2]),
        fun h => by rcases h with h | h <;> exact absurd h (g_ne_of_entries (by simp [mI, mS, mTS]))⟩
    · exact ⟨fun h => absurd (congrFun h (1, 0))
        (by simp [actQuad, SL2.actVec, qEvenRS, mSTS, sgn2]),
        fun h => by rcases h with h | h <;> exact absurd h (g_ne_of_entries (by simp [mI, mS, mSTS]))⟩
  have hStabS : ∀ g : SL2 (ZMod 2), actQuad g qEvenS = qEvenS ↔ g = mI ∨ g = mSTS := by
    intro g
    rcases sl2ZMod2_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ => Or.inl rfl, fun _ => fun_eq_zmod2sq
        (by simp [actQuad, SL2.actVec, qEvenS, mI, sgn2])
        (by simp [actQuad, SL2.actVec, qEvenS, mI, sgn2])
        (by simp [actQuad, SL2.actVec, qEvenS, mI, sgn2])
        (by simp [actQuad, SL2.actVec, qEvenS, mI, sgn2])⟩
    · exact ⟨fun h => absurd (congrFun h (1, 0))
        (by simp [actQuad, SL2.actVec, qEvenS, mS, sgn2]),
        fun h => by rcases h with h | h <;> exact absurd h (g_ne_of_entries (by simp [mI, mS, mSTS]))⟩
    · exact ⟨fun h => absurd (congrFun h (1, 1))
        (by simp [actQuad, SL2.actVec, qEvenS, mT, sgn2, zmod2_one_add_one]),
        fun h => by rcases h with h | h <;> exact absurd h (g_ne_of_entries (by simp [mI, mT, mSTS]))⟩
    · exact ⟨fun h => absurd (congrFun h (0, 1))
        (by simp [actQuad, SL2.actVec, qEvenS, mST, sgn2]),
        fun h => by rcases h with h | h <;> exact absurd h (g_ne_of_entries (by simp [mI, mST, mSTS]))⟩
    · exact ⟨fun h => absurd (congrFun h (0, 1))
        (by simp [actQuad, SL2.actVec, qEvenS, mTS, sgn2, zmod2_one_add_one]),
        fun h => by rcases h with h | h <;> exact absurd h (g_ne_of_entries (by simp [mI, mTS, mSTS]))⟩
    · exact ⟨fun _ => Or.inr rfl, fun _ => fun_eq_zmod2sq
        (by simp [actQuad, SL2.actVec, qEvenS, mSTS, sgn2])
        (by simp [actQuad, SL2.actVec, qEvenS, mSTS, sgn2])
        (by simp [actQuad, SL2.actVec, qEvenS, mSTS, sgn2, zmod2_one_add_one])
        (by simp [actQuad, SL2.actVec, qEvenS, mSTS, sgn2, zmod2_one_add_one])⟩
  have hStabR : ∀ g : SL2 (ZMod 2), actQuad g qWrapR = qWrapR ↔ g = mI ∨ g = mT := by
    intro g
    rcases sl2ZMod2_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ => Or.inl rfl, fun _ => fun_eq_zmod2sq
        (by simp [actQuad, SL2.actVec, qWrapR, mI, sgn2])
        (by simp [actQuad, SL2.actVec, qWrapR, mI, sgn2])
        (by simp [actQuad, SL2.actVec, qWrapR, mI, sgn2])
        (by simp [actQuad, SL2.actVec, qWrapR, mI, sgn2])⟩
    · exact ⟨fun h => absurd (congrFun h (0, 1))
        (by simp [actQuad, SL2.actVec, qWrapR, mS, sgn2]),
        fun h => by rcases h with h | h <;> exact absurd h (g_ne_of_entries (by simp [mI, mS, mT]))⟩
    · exact ⟨fun _ => Or.inr rfl, fun _ => fun_eq_zmod2sq
        (by simp [actQuad, SL2.actVec, qWrapR, mT, sgn2])
        (by simp [actQuad, SL2.actVec, qWrapR, mT, sgn2, zmod2_one_add_one])
        (by simp [actQuad, SL2.actVec, qWrapR, mT, sgn2])
        (by simp [actQuad, SL2.actVec, qWrapR, mT, sgn2, zmod2_one_add_one])⟩
    · exact ⟨fun h => absurd (congrFun h (0, 1))
        (by simp [actQuad, SL2.actVec, qWrapR, mST, sgn2]),
        fun h => by rcases h with h | h <;> exact absurd h (g_ne_of_entries (by simp [mI, mST, mT]))⟩
    · exact ⟨fun h => absurd (congrFun h (1, 1))
        (by simp [actQuad, SL2.actVec, qWrapR, mTS, sgn2, zmod2_one_add_one]),
        fun h => by rcases h with h | h <;> exact absurd h (g_ne_of_entries (by simp [mI, mTS, mT]))⟩
    · exact ⟨fun h => absurd (congrFun h (1, 1))
        (by simp [actQuad, SL2.actVec, qWrapR, mSTS, sgn2, zmod2_one_add_one]),
        fun h => by rcases h with h | h <;> exact absurd h (g_ne_of_entries (by simp [mI, mSTS, mT]))⟩
  have hGamma0 : ∀ g : SL2 (ZMod 2), g = mI ∨ g = mT ↔ g.c = 0 := by
    intro g
    rcases sl2ZMod2_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mI, mS, mT, mST, mTS, mSTS]
  have hGammaUp : ∀ g : SL2 (ZMod 2), g = mI ∨ g = mSTS ↔ g.b = 0 := by
    intro g
    rcases sl2ZMod2_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mI, mS, mT, mST, mTS, mSTS]
  have hMaps : actQuad mS qWrapR = qEvenS ∧
      actQuad mTS qWrapR = qEvenRS ∧
      actQuad mT qEvenRS = qEvenS ∧
      actQuad mT qEvenS = qEvenRS :=
    ⟨fun_eq_zmod2sq
      (by simp [actQuad, SL2.actVec, qWrapR, qEvenS, mS, sgn2])
      (by simp [actQuad, SL2.actVec, qWrapR, qEvenS, mS, sgn2])
      (by simp [actQuad, SL2.actVec, qWrapR, qEvenS, mS, sgn2])
      (by simp [actQuad, SL2.actVec, qWrapR, qEvenS, mS, sgn2, zmod2_one_add_one]),
     fun_eq_zmod2sq
      (by simp [actQuad, SL2.actVec, qWrapR, qEvenRS, mTS, sgn2])
      (by simp [actQuad, SL2.actVec, qWrapR, qEvenRS, mTS, sgn2, zmod2_one_add_one])
      (by simp [actQuad, SL2.actVec, qWrapR, qEvenRS, mTS, sgn2])
      (by simp [actQuad, SL2.actVec, qWrapR, qEvenRS, mTS, sgn2, zmod2_one_add_one]),
     fun_eq_zmod2sq
      (by simp [actQuad, SL2.actVec, qEvenRS, qEvenS, mT, sgn2])
      (by simp [actQuad, SL2.actVec, qEvenRS, qEvenS, mT, sgn2])
      (by simp [actQuad, SL2.actVec, qEvenRS, qEvenS, mT, sgn2])
      (by simp [actQuad, SL2.actVec, qEvenRS, qEvenS, mT, sgn2, zmod2_one_add_one]),
     fun_eq_zmod2sq
      (by simp [actQuad, SL2.actVec, qEvenS, qEvenRS, mT, sgn2])
      (by simp [actQuad, SL2.actVec, qEvenS, qEvenRS, mT, sgn2, zmod2_one_add_one])
      (by simp [actQuad, SL2.actVec, qEvenS, qEvenRS, mT, sgn2])
      (by simp [actQuad, SL2.actVec, qEvenS, qEvenRS, mT, sgn2, zmod2_one_add_one])⟩
  exact ⟨hOdd, hStabRS, hStabS, hStabR, hGamma0, hGammaUp, hMaps⟩

/--
**Proved:** A function `q : ZMod 2 × ZMod 2 → ℤ` is an even quadratic refinement
(`IsQuadRef q ∧ arfInvariant q = 0`) that is `T`-invariant (`∀ r s, q (r + s, s) = q (r, s)`)
if and only if `q = qWrapR`.

**Intuition:** `Γ₀(2)` (`T`-invariance) together with even spin-structure parity (`Arf = 0`)
uniquely selects the real-wrap sign `qWrapR(r, s) = (-1)^{r + r s}` with zero residual freedom.
-/
@[unconditional]
theorem qWrapR_unique_even_T_invariant (q : ZMod 2 × ZMod 2 → ℤ) :
    (IsQuadRef q ∧ arfInvariant q = 0 ∧ (∀ r s : ZMod 2, q (r + s, s) = q (r, s))) ↔
      q = qWrapR := by
  obtain ⟨_, ⟨_, _, hQWrap, _⟩, _, hClass,
    ⟨_, _, _, _, _, hArfWrap, _, hArfOdd⟩⟩ := quad_refinements_classification_zmod2sq
  constructor
  · rintro ⟨hq, harf, hT⟩
    rcases hClass q hq with rfl | rfl | rfl | rfl
    · have := hT 0 1; simp [qEvenRS, sgn2] at this
    · have := hT 0 1; simp [qEvenS, sgn2, zmod2_one_add_one] at this
    · rfl
    · rw [hArfOdd] at harf; exact absurd harf (by decide)
  · rintro rfl
    exact ⟨hQWrap, hArfWrap, fun r s => by decide +revert⟩

/--
**Proved:** Negative controls showing both hypotheses of `qWrapR_unique_even_T_invariant` are
strictly necessary:
1. `T`-invariance alone allows exactly two refinements: `qOdd` and `qWrapR`.
2. `Arf = 0` alone allows exactly three refinements: `qEvenRS`, `qEvenS`, and `qWrapR`.
3. `T` swaps `qEvenRS ↔ qEvenS` and fixes neither.

**Intuition:** Dropping `Arf = 0` admits the odd form `qOdd`, while dropping `T`-invariance
admits all three even spin structures.
-/
@[unconditional]
theorem qWrapR_uniqueness_negative_controls :
    (∀ q : ZMod 2 × ZMod 2 → ℤ,
      (IsQuadRef q ∧ ∀ r s : ZMod 2, q (r + s, s) = q (r, s)) ↔ q = qOdd ∨ q = qWrapR) ∧
    (∀ q : ZMod 2 × ZMod 2 → ℤ,
      (IsQuadRef q ∧ arfInvariant q = 0) ↔ q = qEvenRS ∨ q = qEvenS ∨ q = qWrapR) ∧
    (actQuad mT qEvenRS = qEvenS ∧ actQuad mT qEvenS = qEvenRS ∧
      actQuad mT qEvenRS ≠ qEvenRS ∧ actQuad mT qEvenS ≠ qEvenS) := by
  obtain ⟨_, ⟨hQRS, hQS, hQWrap, hQOdd⟩, ⟨hRS_ne_S, _⟩, hClass,
    ⟨_, hArfRS, _, hArfS, _, hArfWrap, _, hArfOdd⟩⟩ := quad_refinements_classification_zmod2sq
  obtain ⟨_, _, _, _, _, _, _, _, hT_RS, hT_S⟩ := sl2_zmod2_spin_structure_orbits_and_stabilizers
  refine ⟨?_, ?_, ⟨hT_RS, hT_S, ?_, ?_⟩⟩
  · intro q
    constructor
    · rintro ⟨hq, hT⟩
      rcases hClass q hq with rfl | rfl | rfl | rfl
      · have := hT 0 1; simp [qEvenRS, sgn2] at this
      · have := hT 0 1; simp [qEvenS, sgn2, zmod2_one_add_one] at this
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨hQOdd, fun r s => by decide +revert⟩
      · exact ⟨hQWrap, fun r s => by decide +revert⟩
  · intro q
    constructor
    · rintro ⟨hq, harf⟩
      rcases hClass q hq with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rw [hArfOdd] at harf; exact absurd harf (by decide)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hQRS, hArfRS⟩
      · exact ⟨hQS, hArfS⟩
      · exact ⟨hQWrap, hArfWrap⟩
  · rw [hT_RS]; exact hRS_ne_S.symm
  · rw [hT_S]; exact hRS_ne_S

/-- Linear characteristic `m3(r, s) = 1` (associated to `θ₃`). -/
def m3 (_ : ZMod 2 × ZMod 2) : ℤ := 1

/-- Linear characteristic `m4(r, s) = (-1)^s` (associated to `θ₄`). -/
def m4 (p : ZMod 2 × ZMod 2) : ℤ := sgn2 p.2

/-- Linear characteristic `m2(r, s) = (-1)^r` (associated to `θ₂`). -/
def m2 (p : ZMod 2 × ZMod 2) : ℤ := sgn2 p.1

/-- Linear characteristic `m1(r, s) = (-1)^{r+s}` (associated to `θ₁`). -/
def m1 (p : ZMod 2 × ZMod 2) : ℤ := sgn2 (p.1 + p.2)

/--
Discrete Heisenberg group of order `8` over `𝔽₂²` with multiplication
`(a, z) * (b, w) = (a + b, z + w + a.1 * b.2)`.
-/
@[ext]
structure Heis2 where
  v : ZMod 2 × ZMod 2
  z : ZMod 2
  deriving DecidableEq

namespace Heis2

instance : One Heis2 where
  one := ⟨(0, 0), 0⟩

instance : Mul Heis2 where
  mul g h := ⟨g.v + h.v, g.z + h.z + g.v.1 * h.v.2⟩

instance : Inv Heis2 where
  inv g := ⟨g.v, g.z + g.v.1 * g.v.2⟩

@[simp] lemma one_v : (1 : Heis2).v = (0, 0) := rfl
@[simp] lemma one_z : (1 : Heis2).z = 0 := rfl
@[simp] lemma mul_v (g h : Heis2) : (g * h).v = g.v + h.v := rfl
@[simp] lemma mul_z (g h : Heis2) : (g * h).z = g.z + h.z + g.v.1 * h.v.2 := rfl
@[simp] lemma inv_v (g : Heis2) : g⁻¹.v = g.v := rfl
@[simp] lemma inv_z (g : Heis2) : g⁻¹.z = g.z + g.v.1 * g.v.2 := rfl

instance : Group Heis2 where
  mul_assoc g h k := by ext <;> simp <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    have h2 : ∀ x : ZMod 2, x + x = 0 := zmod2_add_self
    ext
    · simp; exact h2 g.v.1
    · simp; exact h2 g.v.2
    · simp
      calc g.z + g.v.1 * g.v.2 + g.z + g.v.1 * g.v.2
          = (g.z + g.z) + (g.v.1 * g.v.2 + g.v.1 * g.v.2) := by ring
        _ = 0 := by rw [h2, h2, add_zero]

end Heis2

/-- Heisenberg 2-cocycle `c(a, b) = (-1)^{a₁ b₂}` on `𝔽₂²`. -/
def heisCocycle (a b : ZMod 2 × ZMod 2) : ℤ :=
  sgn2 (a.1 * b.2)

/-- The five wrap vectors `((3,0), (1,0), (0,3), (0,1), (1,1))` in `ZMod 2 × ZMod 2`. -/
def w8WrapVectors : List (ZMod 2 × ZMod 2) :=
  [(3, 0), (1, 0), (0, 3), (0, 1), (1, 1)]

/--
**Proved:**
1. Exact Weil-cocycle relation: `q_α(r, s) = sgn2 (r * s) * m_α(r, s)` for all four
   spin structures `(qEvenRS, m3)`, `(qEvenS, m4)`, `(qWrapR, m2)`, `(qOdd, m1)`, and cubing
   preserves every sign (`x = 1 ∨ x = -1 → x ^ 3 = x`).
2. Exact catch: bare linear `m2` is NOT `T`-invariant (`m2 (1, 1) = -1 ≠ 1 = m2 (0, 1)`),
   whereas `qWrapR (r, s) = sgn2 (r * s) * m2 (r, s)` IS `T`-invariant and equals `1` at `(1, 1)`.
3. Discrete Heisenberg cocycle and group: `heisCocycle` satisfies the 2-cocycle identity, its
   symmetrization equals `sgn2 (omega2 a b)`, it is non-symmetric (hence not a coboundary of
   any nowhere-vanishing `f : ZMod 2 × ZMod 2 → ℤ`), `qWrapR` trivializes the commutator cocycle
   `qWrapR (a + b) = qWrapR a * qWrapR b * sgn2 (omega2 a b)`, and the commutator in `Heis2`
   has central phase `omega2 a b`.
4. Exact 5-wrap sign vector: `w8WrapVectors.map qWrapR = [-1, -1, 1, 1, 1]`, distinct
   from `m2`, `qEvenRS`, `qEvenS`, and `qOdd`.

**Intuition:** Shows why the naive linear theta shift sign `m2 = (-1)^r` breaks under `T` at
`(1, 1)` while the Weil-corrected refinement `qWrapR = (-1)^{r + rs}` restores `T`-invariance
and matches the `[-1, -1, 1, 1, 1]` wrap-sign vector.
-/
@[unconditional]
theorem weil_cocycle_bridge_t_catch_and_heisenberg :
    ((∀ p, qEvenRS p = sgn2 (p.1 * p.2) * m3 p) ∧
      (∀ p, qEvenS p = sgn2 (p.1 * p.2) * m4 p) ∧
      (∀ p, qWrapR p = sgn2 (p.1 * p.2) * m2 p) ∧
      (∀ p, qOdd p = sgn2 (p.1 * p.2) * m1 p)) ∧
    (∀ x : ℤ, x = 1 ∨ x = -1 → x ^ 3 = x) ∧
    (m2 (1, 1) = -1 ∧ m2 ((1 : ZMod 2) + 1, (1 : ZMod 2)) = 1 ∧
      m2 ((1 : ZMod 2) + 1, (1 : ZMod 2)) ≠ m2 (1, 1) ∧
      qWrapR (1, 1) = 1 ∧ qWrapR ((1 : ZMod 2) + 1, (1 : ZMod 2)) = 1) ∧
    ((∀ a b d, heisCocycle a b * heisCocycle (a + b) d =
        heisCocycle b d * heisCocycle a (b + d)) ∧
      (∀ a b, heisCocycle a b * heisCocycle b a = sgn2 (omega2 a b)) ∧
      (heisCocycle (1, 0) (0, 1) = -1 ∧ heisCocycle (0, 1) (1, 0) = 1) ∧
      (∀ f : ZMod 2 × ZMod 2 → ℤ, (∀ a, f a ≠ 0) →
        ¬ (∀ a b, heisCocycle a b * f (a + b) = f a * f b)) ∧
      (∀ a b, qWrapR (a + b) = qWrapR a * qWrapR b * sgn2 (omega2 a b)) ∧
      (∀ g h : Heis2, g * h * g⁻¹ * h⁻¹ = ⟨(0, 0), omega2 g.v h.v⟩)) ∧
    (w8WrapVectors.map qWrapR = [-1, -1, 1, 1, 1] ∧
      w8WrapVectors.map m2 = [-1, -1, 1, 1, -1] ∧
      w8WrapVectors.map qEvenRS = [1, 1, 1, 1, -1] ∧
      w8WrapVectors.map qEvenS = [1, 1, -1, -1, 1] ∧
      w8WrapVectors.map qOdd = [-1, -1, -1, -1, -1]) := by
  have hBridge : (∀ p, qEvenRS p = sgn2 (p.1 * p.2) * m3 p) ∧
      (∀ p, qEvenS p = sgn2 (p.1 * p.2) * m4 p) ∧
      (∀ p, qWrapR p = sgn2 (p.1 * p.2) * m2 p) ∧
      (∀ p, qOdd p = sgn2 (p.1 * p.2) * m1 p) :=
    ⟨fun p => by decide +revert, fun p => by decide +revert,
     fun p => by decide +revert, fun p => by decide +revert⟩
  have hCube : ∀ x : ℤ, x = 1 ∨ x = -1 → x ^ 3 = x := by
    rintro x (rfl | rfl) <;> norm_num
  have hCatch : m2 (1, 1) = -1 ∧ m2 ((1 : ZMod 2) + 1, (1 : ZMod 2)) = 1 ∧
      m2 ((1 : ZMod 2) + 1, (1 : ZMod 2)) ≠ m2 (1, 1) ∧
      qWrapR (1, 1) = 1 ∧ qWrapR ((1 : ZMod 2) + 1, (1 : ZMod 2)) = 1 :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hCob : ∀ f : ZMod 2 × ZMod 2 → ℤ, (∀ a, f a ≠ 0) →
      ¬ (∀ a b, heisCocycle a b * f (a + b) = f a * f b) := by
    intro f hnz h
    have h1 := h (1, 0) (0, 1)
    have h2 := h (0, 1) (1, 0)
    rw [show heisCocycle (1, 0) (0, 1) = -1 by decide,
        show ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (1, 1) by decide] at h1
    rw [show heisCocycle (0, 1) (1, 0) = 1 by decide,
        show ((0, 1) : ZMod 2 × ZMod 2) + (1, 0) = (1, 1) by decide] at h2
    exact hnz (1, 1) (by linarith)
  have hComm : ∀ g h : Heis2, g * h * g⁻¹ * h⁻¹ = ⟨(0, 0), omega2 g.v h.v⟩ := by
    intro g h
    have h2 : ∀ x : ZMod 2, x + x = 0 := zmod2_add_self
    ext
    · simp; rw [show g.v.1 + h.v.1 + g.v.1 + h.v.1 = (g.v.1 + g.v.1) + (h.v.1 + h.v.1) by ring,
                h2, h2, add_zero]
    · simp; rw [show g.v.2 + h.v.2 + g.v.2 + h.v.2 = (g.v.2 + g.v.2) + (h.v.2 + h.v.2) by ring,
                h2, h2, add_zero]
    · simp [omega2]
      have hmid : g.v.1 + h.v.1 + g.v.1 = h.v.1 := by
        rw [add_comm g.v.1 h.v.1, add_assoc, h2, add_zero]
      have h2eq : (2 : ZMod 2) = 0 := by decide
      rw [hmid]
      ring_nf
      simp only [h2eq, mul_zero, add_zero, zero_add]
  obtain ⟨_, ⟨_, _, hQWrap, _⟩, _⟩ := quad_refinements_classification_zmod2sq
  have hHeis : (∀ a b d, heisCocycle a b * heisCocycle (a + b) d =
        heisCocycle b d * heisCocycle a (b + d)) ∧
      (∀ a b, heisCocycle a b * heisCocycle b a = sgn2 (omega2 a b)) ∧
      (heisCocycle (1, 0) (0, 1) = -1 ∧ heisCocycle (0, 1) (1, 0) = 1) ∧
      (∀ f : ZMod 2 × ZMod 2 → ℤ, (∀ a, f a ≠ 0) →
        ¬ (∀ a b, heisCocycle a b * f (a + b) = f a * f b)) ∧
      (∀ a b, qWrapR (a + b) = qWrapR a * qWrapR b * sgn2 (omega2 a b)) ∧
      (∀ g h : Heis2, g * h * g⁻¹ * h⁻¹ = ⟨(0, 0), omega2 g.v h.v⟩) :=
    ⟨fun a b d => by decide +revert, fun a b => by decide +revert,
     ⟨by decide, by decide⟩, hCob, hQWrap.2, hComm⟩
  have hVec : w8WrapVectors.map qWrapR = [-1, -1, 1, 1, 1] ∧
      w8WrapVectors.map m2 = [-1, -1, 1, 1, -1] ∧
      w8WrapVectors.map qEvenRS = [1, 1, 1, 1, -1] ∧
      w8WrapVectors.map qEvenS = [1, 1, -1, -1, 1] ∧
      w8WrapVectors.map qOdd = [-1, -1, -1, -1, -1] :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  exact ⟨hBridge, hCube, hCatch, hHeis, hVec⟩

/-- Canonical reduction ring homomorphism `ZMod 4 →+* ZMod 2`. -/
abbrev cast42 : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)

/-- Canonical reduction group homomorphism `SL₂(ZMod 4) →* SL₂(ZMod 2)`. -/
def red42 : SL2 (ZMod 4) →* SL2 (ZMod 2) :=
  SL2.mapHom cast42

/-- Explicit lift of `I` from `SL₂(ZMod 2)` into `SL₂(ZMod 4)`. -/
def liftI : SL2 (ZMod 4) := ⟨1, 0, 0, 1, by decide⟩

/-- Explicit lift of `S` from `SL₂(ZMod 2)` into `SL₂(ZMod 4)`. -/
def liftS : SL2 (ZMod 4) := ⟨0, 3, 1, 0, by decide⟩

/-- Explicit lift of `T` from `SL₂(ZMod 2)` into `SL₂(ZMod 4)`. -/
def liftT : SL2 (ZMod 4) := ⟨1, 1, 0, 1, by decide⟩

/-- Explicit lift of `ST` from `SL₂(ZMod 2)` into `SL₂(ZMod 4)`. -/
def liftST : SL2 (ZMod 4) := ⟨0, 3, 1, 1, by decide⟩

/-- Explicit lift of `TS` from `SL₂(ZMod 2)` into `SL₂(ZMod 4)`. -/
def liftTS : SL2 (ZMod 4) := ⟨1, 3, 1, 0, by decide⟩

/-- Explicit lift of `STS` from `SL₂(ZMod 2)` into `SL₂(ZMod 4)`. -/
def liftSTS : SL2 (ZMod 4) := ⟨1, 0, 3, 1, by decide⟩

/-- Explicit section `SL₂(ZMod 2) → SL₂(ZMod 4)` of `red42`. -/
def sec24 (g : SL2 (ZMod 2)) : SL2 (ZMod 4) :=
  if g = mI then liftI
  else if g = mS then liftS
  else if g = mT then liftT
  else if g = mST then liftST
  else if g = mTS then liftTS
  else liftSTS

lemma red42_sec24 (g : SL2 (ZMod 2)) : red42 (sec24 g) = g := by
  have hcast3 : cast42 3 = 1 := by decide
  rcases sl2ZMod2_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [sec24, mI, mS, mT, mST, mTS, mSTS]
     ext <;> simp [red42, liftI, liftS, liftT, liftST, liftTS, liftSTS, hcast3])

/-- Kernel element `[[1 + 2x, 2y], [2z, 1 + 2x]] ∈ SL₂(ZMod 4)` indexed by `(x, y, z) ∈ 𝔽₂³`. -/
def kerElem (t : ZMod 2 × ZMod 2 × ZMod 2) : SL2 (ZMod 4) :=
  ⟨1 + 2 * (t.1.val : ZMod 4), 2 * (t.2.1.val : ZMod 4),
   2 * (t.2.2.val : ZMod 4), 1 + 2 * (t.1.val : ZMod 4), by
    rcases zmod2_eq_zero_or_one t.1 with hx | hx <;>
      rcases zmod2_eq_zero_or_one t.2.1 with hy | hy <;>
      rcases zmod2_eq_zero_or_one t.2.2 with hz | hz <;>
      simp [hx, hy, hz] <;> decide⟩

lemma red42_kerElem (t : ZMod 2 × ZMod 2 × ZMod 2) : red42 (kerElem t) = 1 := by
  rcases t with ⟨x, y, z⟩
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one z with rfl | rfl <;>
    (ext <;> simp [red42, kerElem] <;> decide)

/-- Inverse coordinate map `ker(red42) → ZMod 2 × ZMod 2 × ZMod 2`. -/
def kerCoords (k : SL2 (ZMod 4)) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (if k.a = 1 then 0 else 1, if k.b = 0 then 0 else 1, if k.c = 0 then 0 else 1)

lemma kerCoords_kerElem (t : ZMod 2 × ZMod 2 × ZMod 2) : kerCoords (kerElem t) = t := by
  rcases t with ⟨x, y, z⟩
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one z with rfl | rfl <;>
    simp [kerCoords, kerElem] <;> decide

lemma kerElem_kerCoords (k : SL2 (ZMod 4)) (hk : red42 k = 1) :
    kerElem (kerCoords k) = k := by
  have h1 : ∀ u : ZMod 4, cast42 u = 1 → u = 1 ∨ u = 3 := by
    intro u hu; fin_cases u <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hu (by decide)
  have h0 : ∀ u : ZMod 4, cast42 u = 0 → u = 0 ∨ u = 2 := by
    intro u hu; fin_cases u <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hu (by decide)
  have ha := h1 k.a (by simpa [red42] using congrArg SL2.a hk)
  have hb := h0 k.b (by simpa [red42] using congrArg SL2.b hk)
  have hc := h0 k.c (by simpa [red42] using congrArg SL2.c hk)
  have hd := h1 k.d (by simpa [red42] using congrArg SL2.d hk)
  have hdet := k.det_eq
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  all_goals first
    | (rw [ha, hb, hc, hd] at hdet; exact absurd hdet (by decide))
    | (ext <;> (simp only [kerElem, kerCoords, ha, hb, hc, hd]; decide))

/-- Explicit equivalence `ker(red42) ≃ ZMod 2 × ZMod 2 × ZMod 2`. -/
def kerRed42Equiv : {k : SL2 (ZMod 4) // red42 k = 1} ≃ (ZMod 2 × ZMod 2 × ZMod 2) where
  toFun k := kerCoords k.1
  invFun t := ⟨kerElem t, red42_kerElem t⟩
  left_inv k := Subtype.ext (kerElem_kerCoords k.1 k.2)
  right_inv := kerCoords_kerElem

/-- Explicit equivalence `SL₂(ZMod 4) ≃ SL₂(ZMod 2) × (ZMod 2 × ZMod 2 × ZMod 2)`. -/
def sl2ZMod4Equiv : SL2 (ZMod 4) ≃ SL2 (ZMod 2) × (ZMod 2 × ZMod 2 × ZMod 2) where
  toFun g := (red42 g, kerCoords ((sec24 (red42 g))⁻¹ * g))
  invFun p := sec24 p.1 * kerElem p.2
  left_inv g := by
    have hk : red42 ((sec24 (red42 g))⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, red42_sec24, inv_mul_cancel]
    dsimp only
    rw [kerElem_kerCoords _ hk, mul_inv_cancel_left]
  right_inv p := by
    rcases p with ⟨g2, t⟩
    have hr : red42 (sec24 g2 * kerElem t) = g2 := by
      rw [map_mul, red42_sec24, red42_kerElem, mul_one]
    apply Prod.ext hr
    dsimp; rw [hr, inv_mul_cancel_left, kerCoords_kerElem]

instance : Fintype {k : SL2 (ZMod 4) // red42 k = 1} :=
  Fintype.ofEquiv _ kerRed42Equiv.symm

instance : Fintype (SL2 (ZMod 4)) :=
  Fintype.ofEquiv _ sl2ZMod4Equiv.symm

/-- Congruence subgroup `Γ₀(2) mod 4 := { g ∈ SL₂(ZMod 4) | red42 g = I ∨ red42 g = T }`. -/
def inGamma02Mod4 (g : SL2 (ZMod 4)) : Prop :=
  red42 g = mI ∨ red42 g = mT

instance : DecidablePred inGamma02Mod4 := fun g => by
  unfold inGamma02Mod4; infer_instance

/-- Explicit equivalence `Γ₀(2) mod 4 ≃ Bool × (ZMod 2 × ZMod 2 × ZMod 2)`. -/
def gamma02Mod4Equiv : {g : SL2 (ZMod 4) // inGamma02Mod4 g} ≃
    Bool × (ZMod 2 × ZMod 2 × ZMod 2) where
  toFun g := (decide (red42 g.1 = mT), kerCoords ((sec24 (red42 g.1))⁻¹ * g.1))
  invFun p :=
    let g2 := if p.1 then mT else mI
    ⟨sec24 g2 * kerElem p.2, by
      have hr : red42 (sec24 g2 * kerElem p.2) = g2 := by
        rw [map_mul, red42_sec24, red42_kerElem, mul_one]
      rw [inGamma02Mod4, hr]
      dsimp only [g2]
      cases p.1 <;> simp⟩
  left_inv g := by
    apply Subtype.ext
    have hk : red42 ((sec24 (red42 g.1))⁻¹ * g.1) = 1 := by
      rw [map_mul, map_inv, red42_sec24, inv_mul_cancel]
    have hI_ne_T : mI ≠ mT := g_ne_of_entries (by simp [mI, mT])
    rcases g.2 with h | h
    · simp only [h, hI_ne_T, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hk' : red42 ((sec24 mI)⁻¹ * g.1) = 1 := by rwa [h] at hk
      rw [kerElem_kerCoords _ hk', mul_inv_cancel_left]
    · simp only [h, decide_true, ↓reduceIte]
      have hk' : red42 ((sec24 mT)⁻¹ * g.1) = 1 := by rwa [h] at hk
      rw [kerElem_kerCoords _ hk', mul_inv_cancel_left]
  right_inv p := by
    rcases p with ⟨b, t⟩
    have hI_ne_T : mI ≠ mT := g_ne_of_entries (by simp [mI, mT])
    cases b
    · have hr : red42 (sec24 mI * kerElem t) = mI := by
        rw [map_mul, red42_sec24, red42_kerElem, mul_one]
      simp [hr, hI_ne_T, inv_mul_cancel_left, kerCoords_kerElem]
    · have hr : red42 (sec24 mT * kerElem t) = mT := by
        rw [map_mul, red42_sec24, red42_kerElem, mul_one]
      simp [hr, inv_mul_cancel_left, kerCoords_kerElem]

instance : Fintype {g : SL2 (ZMod 4) // inGamma02Mod4 g} :=
  Fintype.ofEquiv _ gamma02Mod4Equiv.symm

/-- Predicate for membership in the left coset `rep · Γ₀(2)` inside `SL₂(ZMod 4)`. -/
def inLeftCoset02 (rep g : SL2 (ZMod 4)) : Prop :=
  inGamma02Mod4 (rep⁻¹ * g)

/--
**Proved:** For the canonical reduction `red42 : SL₂(ZMod 4) →* SL₂(ZMod 2)`:
1. `red42` is surjective, `|ker red42| = 8`, `|SL₂(ZMod 4)| = 48`, `|Γ₀(2) mod 4| = 16`, and
   the index satisfies `3 * 16 = 48`.
2. `g ∈ Γ₀(2) mod 4 ↔ (g.c : ZMod 2) = 0`.
3. The three left cosets `liftI · Γ₀(2)`, `liftS · Γ₀(2)`, and `liftTS · Γ₀(2)` are pairwise
   disjoint, cover all of `SL₂(ZMod 4)`, and map `qWrapR` to `qWrapR`, `qEvenS`, and `qEvenRS`
   respectively via `actQuad (red42 g)`.

**Intuition:** Lifts the exact index-`3` orbit decomposition of `qWrapR` from `SL₂(𝔽₂)` to the
full level-`4` modular group `SL₂(ℤ/4ℤ)` of order `48`.
-/
@[unconditional]
theorem sl2_zmod4_lift_and_gamma02_cosets :
    Function.Surjective red42 ∧
    Fintype.card {k : SL2 (ZMod 4) // red42 k = 1} = 8 ∧
    Fintype.card (SL2 (ZMod 4)) = 48 ∧
    Fintype.card {g : SL2 (ZMod 4) // inGamma02Mod4 g} = 16 ∧
    3 * Fintype.card {g : SL2 (ZMod 4) // inGamma02Mod4 g} = Fintype.card (SL2 (ZMod 4)) ∧
    (∀ g : SL2 (ZMod 4), inGamma02Mod4 g ↔ cast42 g.c = 0) ∧
    (∀ g : SL2 (ZMod 4),
      inLeftCoset02 liftI g ∨ inLeftCoset02 liftS g ∨ inLeftCoset02 liftTS g) ∧
    (∀ g : SL2 (ZMod 4),
      ¬ (inLeftCoset02 liftI g ∧ inLeftCoset02 liftS g) ∧
      ¬ (inLeftCoset02 liftI g ∧ inLeftCoset02 liftTS g) ∧
      ¬ (inLeftCoset02 liftS g ∧ inLeftCoset02 liftTS g)) ∧
    (∀ g : SL2 (ZMod 4), inLeftCoset02 liftI g → actQuad (red42 g) qWrapR = qWrapR) ∧
    (∀ g : SL2 (ZMod 4), inLeftCoset02 liftS g → actQuad (red42 g) qWrapR = qEvenS) ∧
    (∀ g : SL2 (ZMod 4), inLeftCoset02 liftTS g → actQuad (red42 g) qWrapR = qEvenRS) := by
  have hSurj : Function.Surjective red42 := fun g => ⟨sec24 g, red42_sec24 g⟩
  have hKer : Fintype.card {k : SL2 (ZMod 4) // red42 k = 1} = 8 := by
    rw [Fintype.card_congr kerRed42Equiv]; simp
  have hCard48 : Fintype.card (SL2 (ZMod 4)) = 48 := by
    rw [Fintype.card_congr sl2ZMod4Equiv, Fintype.card_prod, card_sl2ZMod2]; simp
  have hCard16 : Fintype.card {g : SL2 (ZMod 4) // inGamma02Mod4 g} = 16 := by
    rw [Fintype.card_congr gamma02Mod4Equiv]; simp
  have hrI : red42 liftI = mI := by ext <;> simp [red42, liftI, mI]
  have hcast3 : cast42 3 = 1 := by decide
  have hrS : red42 liftS = mS := by ext <;> simp [red42, liftS, mS, hcast3]
  have hrTS : red42 liftTS = mTS := by ext <;> simp [red42, liftTS, mTS, hcast3]
  have hCosetI : ∀ g, inLeftCoset02 liftI g ↔ red42 g = mI ∨ red42 g = mT := by
    intro g; rw [inLeftCoset02, inGamma02Mod4, map_mul, map_inv, hrI, mI_eq_one, inv_one, one_mul]
  have hCosetS : ∀ g, inLeftCoset02 liftS g ↔ red42 g = mS ∨ red42 g = mST := by
    intro g
    rw [inLeftCoset02, inGamma02Mod4, map_mul, map_inv, hrS]
    rcases sl2ZMod2_exhaustive (red42 g) with h | h | h | h | h | h <;> rw [h]
    · simp [g_ne_of_entries, mI, mS, mT, mST]
    · simp only [true_or, iff_true]; exact Or.inl (by ext <;> simp [mS, mI])
    · simp [g_ne_of_entries, mI, mS, mT, mST]
    · simp only [or_true, iff_true]; exact Or.inr (by ext <;> simp [mS, mST, mT])
    · simp [g_ne_of_entries, mI, mS, mT, mST, mTS]
    · simp [g_ne_of_entries, mI, mS, mT, mST, mSTS]
  have hCosetTS : ∀ g, inLeftCoset02 liftTS g ↔ red42 g = mTS ∨ red42 g = mSTS := by
    intro g
    rw [inLeftCoset02, inGamma02Mod4, map_mul, map_inv, hrTS]
    rcases sl2ZMod2_exhaustive (red42 g) with h | h | h | h | h | h <;> rw [h]
    · simp [g_ne_of_entries, mI, mT, mTS, mSTS]
    · simp [g_ne_of_entries, mI, mS, mT, mTS, mSTS]
    · simp [g_ne_of_entries, mI, mT, mTS, mSTS]
    · simp [g_ne_of_entries, mI, mST, mT, mTS, mSTS]
    · simp only [true_or, iff_true]; exact Or.inl (by ext <;> simp [mTS, mI])
    · simp only [or_true, iff_true]; exact Or.inr (by ext <;> simp [mTS, mSTS, mT, zmod2_one_add_one])
  obtain ⟨_, _, _, hStabR, hGamma0, _, hS_map, hTS_map, _, _⟩ :=
    sl2_zmod2_spin_structure_orbits_and_stabilizers
  refine ⟨hSurj, hKer, hCard48, hCard16, by omega, fun g => hGamma0 (red42 g), ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [hCosetI, hCosetS, hCosetTS]
    rcases sl2ZMod2_exhaustive (red42 g) with h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro g
    rw [hCosetI, hCosetS, hCosetTS]
    rcases sl2ZMod2_exhaustive (red42 g) with h | h | h | h | h | h <;> rw [h] <;>
      refine ⟨by simp [mI, mS, mT, mST, mTS, mSTS],
              by simp [mI, mS, mT, mST, mTS, mSTS],
              by simp [mI, mS, mT, mST, mTS, mSTS]⟩
  · intro g hg; rw [hCosetI] at hg; exact (hStabR (red42 g)).2 hg
  · intro g hg
    rw [hCosetS] at hg
    rcases hg with h | h
    · rw [h, hS_map]
    · rw [h, ← mST_eq, actQuad_mul, (hStabR mT).2 (Or.inr rfl), hS_map]
  · intro g hg
    rw [hCosetTS] at hg
    rcases hg with h | h
    · rw [h, hTS_map]
    · have hSTS_eq : mSTS = mTS * mT := by ext <;> simp [mSTS, mTS, mT, zmod2_one_add_one]
      rw [h, hSTS_eq, actQuad_mul, (hStabR mT).2 (Or.inr rfl), hTS_map]

/--
**Proved:** Unconditional (`𝒱 = ∅`) master headline theorem combining:
1. `SL₂(ZMod 2) ≅ Equiv.Perm (Fin 3)` (`|SL₂(ZMod 2)| = 6`, braid relation, non-abelian,
   exact preservation of `omega2`, `IsQuadRef`, `quadGaussSum`, and `arfInvariant`).
2. Orbit–stabilizer decomposition (`{qOdd}` fixed; `{qEvenRS, qEvenS, qWrapR}` transitive with
   order-`2` stabilizers `{I, S}`, `{I, STS}`, `{I, T}`), uniqueness theorem
   `qWrapR_unique_even_T_invariant`, and both negative controls.
3. Weil-cocycle relation `q_α(r, s) = sgn2 (r * s) * m_α(r, s)`, the `T`-transformation catch on
   plain `m2`, the `Heis2` commutator cocycle, and the 5-wrap sign vector
   `[-1, -1, 1, 1, 1]`.
4. Exact mod-4 lift `|SL₂(ZMod 4)| = 48`, `|ker red42| = 8`, `|Γ₀(2) mod 4| = 16` (index `3`),
   and the three disjoint left cosets `{I₄, S₄, TS₄} · Γ₀(2)` mapping
   `qWrapR ↦ (qWrapR, qEvenS, qEvenRS)`.

**Intuition:** Complete exact finite modular verification of the `SL₂(𝔽₂) ≅ S₃` spin-structure
symmetry and uniqueness of `qWrapR` under `Γ₀(2)`.
-/
@[unconditional]
theorem sl2_spin_structures_gamma02_and_strong_cp_headline :
    (Fintype.card (SL2 (ZMod 2)) = 6 ∧
      mS * mT * mS = mT * mS * mT ∧
      mS * mT ≠ mT * mS ∧
      Nonempty (SL2 (ZMod 2) ≃* Equiv.Perm (Fin 3))) ∧
    ((∀ g : SL2 (ZMod 2), actQuad g qOdd = qOdd) ∧
      (∀ g : SL2 (ZMod 2), actQuad g qEvenRS = qEvenRS ↔ g = mI ∨ g = mS) ∧
      (∀ g : SL2 (ZMod 2), actQuad g qEvenS = qEvenS ↔ g = mI ∨ g = mSTS) ∧
      (∀ g : SL2 (ZMod 2), actQuad g qWrapR = qWrapR ↔ g = mI ∨ g = mT) ∧
      (∀ q : ZMod 2 × ZMod 2 → ℤ,
        (IsQuadRef q ∧ arfInvariant q = 0 ∧ (∀ r s : ZMod 2, q (r + s, s) = q (r, s))) ↔
          q = qWrapR)) ∧
    ((∀ p, qWrapR p = sgn2 (p.1 * p.2) * m2 p) ∧
      m2 ((1 : ZMod 2) + 1, (1 : ZMod 2)) ≠ m2 (1, 1) ∧
      qWrapR (1, 1) = 1 ∧
      w8WrapVectors.map qWrapR = [-1, -1, 1, 1, 1]) ∧
    (Fintype.card (SL2 (ZMod 4)) = 48 ∧
      Fintype.card {k : SL2 (ZMod 4) // red42 k = 1} = 8 ∧
      Fintype.card {g : SL2 (ZMod 4) // inGamma02Mod4 g} = 16 ∧
      (∀ g : SL2 (ZMod 4), inLeftCoset02 liftI g → actQuad (red42 g) qWrapR = qWrapR) ∧
      (∀ g : SL2 (ZMod 4), inLeftCoset02 liftS g → actQuad (red42 g) qWrapR = qEvenS) ∧
      (∀ g : SL2 (ZMod 4), inLeftCoset02 liftTS g → actQuad (red42 g) qWrapR = qEvenRS)) := by
  obtain ⟨hCard2, _, _, _, hBraid, hNonAb, hIso⟩ := sl2_zmod2_iso_s3_and_orders
  obtain ⟨hOdd, hStabRS, hStabS, hStabR, _⟩ := sl2_zmod2_spin_structure_orbits_and_stabilizers
  obtain ⟨⟨_, _, hBrR, _⟩, _, ⟨_, _, hCatch, hQR11, _⟩, _, ⟨hVecR, _⟩⟩ :=
    weil_cocycle_bridge_t_catch_and_heisenberg
  obtain ⟨_, hKer, hCard48, hCard16, _, _, _, _, hMapI, hMapS, hMapTS⟩ :=
    sl2_zmod4_lift_and_gamma02_cosets
  exact ⟨⟨hCard2, hBraid, hNonAb, hIso⟩,
         ⟨hOdd, hStabRS, hStabS, hStabR, qWrapR_unique_even_T_invariant⟩,
         ⟨hBrR, hCatch, hQR11, hVecR⟩,
         ⟨hCard48, hKer, hCard16, hMapI, hMapS, hMapTS⟩⟩

end UniversalRelativityCert.Arithmetic.SL2SpinStructuresGamma02AndStrongCP
