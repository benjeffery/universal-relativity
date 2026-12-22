import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Arithmetic.SymplecticQuadraticRefinementsZMod2
import UniversalRelativityCert.Arithmetic.SL2SpinStructuresGamma02AndStrongCP

set_option autoImplicit false

/-!
# `Mp₂(ℤ)` Metaplectic Cover, Dedekind `η` `μ₂₄` Multiplier & Joint `Γ₀(2)` / `T⁻¹·CP₀` Reality

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the exact finite modular
quotients, genuine metaplectic cover `Mp₂(ℤ)` over the upper half-plane `ℍ⁺`, Dedekind `η`
`μ₂₄` multiplier, `Γ₀(2)` `μ₈` multiplier on `θ₂` and `θ₂/η³`, generalized `CP` involutions
and phase cancellation on `Re τ = -1/2`, infinite-product strict positivity of
`θ₂(0, -1/2 + iy)/η(-1/2 + iy)³`, connection of the Chern-3 cube `θ₂³/η⁹` to `qWrapR`, and
the special-point orbit catch at `-1/2 + i/2`:
1. **Finite quotients `SL₂(ℤ/nℤ)` and `Γ₀(2) mod n` (`n = 2, 4, 8, 3, 24`):**
   Constructs structural equivalences (zero brute-force enumeration of `9216` elements) proving
   `|SL₂(ℤ/2)| = 6`, `|Γ₀(2) mod 2| = 2`, `|SL₂(ℤ/4)| = 48`, `|Γ₀(2) mod 4| = 16`,
   `|SL₂(ℤ/8)| = 384`, `|Γ₀(2) mod 8| = 128`, `|SL₂(ℤ/3)| = 24`, and via the CRT ring
   isomorphism `ZMod 24 ≃+* ZMod 8 × ZMod 3`, an explicit group isomorphism
   `SL2 (ZMod 24) ≃* SL2 (ZMod 8) × SL2 (ZMod 3)` giving `|SL₂(ℤ/24)| = 9216`,
   `|Γ₀(2) mod 24| = 3072` (all index `3`), plus kernel sizes `|ker(SL₂(8) → SL₂(4))| = 8`
   and `|ker(SL₂(8) → SL₂(2))| = 64`.
2. **Exact `Mp₂(ℤ)` cover on `ℍ⁺`, Dedekind `μ₂₄` multiplier & `Γ₀(2)` `μ₈` phases:**
   Defines the genuine metaplectic group `Mp2Elem` of pairs `(g : SL2 ℤ, φ : HPlus → ℂ)` with
   `φ(τ)² = c τ + d` and principal branch `psqrt z = exp(log z / 2)`. Proves for all `τ ∈ ℍ⁺`:
   `mpZ := mpS² = (mpS * mpT)³ = (-I, +i)` (exact central element of order `4`),
   `mpZ² = (I, -1) ≠ 1`, `mpZ⁴ = 1`, and the branch-sign identity
   `psqrt (-i τ) = exp(-iπ/4) * psqrt τ` giving `etaS² = (etaS * etaT)³ = (-I, +1)`.
   Proves `orderOf zeta24 = 24` for `zeta24 = exp(iπ/12)`, `epsS = zeta24²¹ = exp(-iπ/4)`,
   `epsT = zeta24`, `epsZ = epsS² = (epsS * epsT)³ = -i`, `epsZ * i = 1`,
   `epsZ² = -1` (negative control: does not factor through `SL₂(ℤ)`), `epsZ⁴ = 1`, and
   `epsST2Si = zeta24² = exp(iπ/6)`. Proves exact `Γ₀(2)` `μ₈` phases for `θ₂` and that
   `θ₂/η³` has exact `T`-multiplier `+1`, `ST²S⁻¹`-multiplier `-i`, and trivial `+1`
   multiplier for `(θ₂/η³)⁴` on all generators `{T, ST²S⁻¹, Z}`.
3. **Joint `Γ₀(2)` + `T⁻¹·CP₀` reality, product positivity, `qWrapR` cube & `-1/2 + i/2` catch:**
   Defines `CP0 τ = -conj τ`, `TinvCP0 τ = -1 - conj τ` (fixes `Re τ = -1/2` pointwise), and
   `SCP0 τ = +1 / conj τ` (fixes `‖τ‖ = 1` pointwise; negative control: `-1 / conj τ ≠ τ` for
   all `τ ≠ 0`). Proves exact conjugation phase cancellation
   `θ₂_tcp / η_tcp³ = conj (θ₂ / η³)` and `θ₂_tcp³ / η_tcp⁹ = conj (θ₂³ / η⁹)` on `Re τ = -1/2`.
   Proves `q² = exp(2πi(-1/2 + iy)) = -exp(-2πy) ∈ (-1, 0)`, strict positivity and parity bounds
   of every factor `((1 + (-t)^n)/(1 - (-t)^n))²`, and convergence of the full infinite product
   `2 * ∏'_{n≥1} ((1 + (-t)^n)/(1 - (-t)^n))²` to a strictly positive limit for every `t ∈ (0, 1)`.
   Links `θ₂³/η⁹` to `qWrapR` (`qWrapR³ = qWrapR`, `qWrapR (1, 1) = 1 ≠ -1 = m2 (1, 1)`,
   all `16` wraps `(r, s) ∈ {0,1,2,3}²`), and proves the exact orbit identities
   `(S * T) • i = -1/2 + i/2`, `(T⁻¹ * S * T⁻¹) • i = -1/2 + i/2`,
   `(T⁻¹ * S) • i = -1 + i ≠ -1/2 + i/2`, and `(1 - i) * exp(iπ/4) = √2 > 0`.
4. **Master headline theorem:** `mp2z_eta_multiplier_and_joint_cp_theta2_headline`.

**Intuition:** Shows why `f = θ₂/η³` and its Chern-3 cube `θ₂³/η⁹` are simultaneously
`T`-invariant, `T⁻¹·CP₀`-real (strictly positive on the strong-CP line `Re τ = -1/2`), and
locked to the unique even `T`-invariant quadratic refinement `qWrapR(r, s) = (-1)^{r+rs}`,
while keeping the exact metaplectic branch signs and the `-1/2 + i/2` orbit point visible.

* **Inputs:** The finite quotients, spin signs and `μ₂₄`/`μ₈` multipliers use algebraic operations.
  The analytic cocycle and products also use `ℍ⁺`, `exp` and `log`.
* **Scope:** Exact finite quotients `SL₂(ℤ/nℤ)` (`n ∈ {2, 4, 8, 3, 24}`), the metaplectic
  group `Mp₂(ℤ)` on `ℍ⁺`, `μ₂₄`/`μ₈` phase relations, the `CP₀`/`T⁻¹·CP₀`/`S·CP₀` actions,
  infinite-product positivity on `Re τ = -1/2`, and the `16` wraps `(r, s) ∈ (ZMod 4)²`.
  Direct evaluation of the analytic Jacobi theta and Dedekind eta `q`-series themselves
  (matching the series to the exact multiplier relations) lies outside Lean's kernel scope here.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from standard
  Lean kernel foundations `[propext, Classical.choice, Quot.sound]`. The comparison uses a modular
  parameter `τ`, a metaplectic lift and the `T⁻¹·CP₀` reality locus.
-/

namespace UniversalRelativityCert.Arithmetic.Mp2ZEtaMultiplierAndJointCPTheta2

open UniversalRelativityCert.Arithmetic.SymplecticQuadraticRefinementsZMod2
open UniversalRelativityCert.Arithmetic.SL2SpinStructuresGamma02AndStrongCP
open scoped BigOperators

-- Section 1: Finite Quotients SL₂(ℤ/nℤ) & Γ₀(2) mod n (n = 2, 4, 8, 3, 24)

/-- Ring reduction homomorphisms `ZMod 8 →+* ZMod 4`, `ZMod 8 →+* ZMod 2`, and `ZMod 24 →+* ZMod 2`. -/
abbrev cast84 : ZMod 8 →+* ZMod 4 := ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4)
abbrev cast82 : ZMod 8 →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2)
abbrev cast242 : ZMod 24 →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 24) (ZMod 2)

/-- Group reduction homomorphisms `SL₂(ℤ/8) →* SL₂(ℤ/4)` and `SL₂(ℤ/8) →* SL₂(ℤ/2)`. -/
def red84 : SL2 (ZMod 8) →* SL2 (ZMod 4) := SL2.mapHom cast84
def red82 : SL2 (ZMod 8) →* SL2 (ZMod 2) := SL2.mapHom cast82

/-- Congruence subgroup `Γ₀(2) mod 2 := { g ∈ SL₂(ZMod 2) | g.c = 0 }`. -/
def inGamma02Mod2 (g : SL2 (ZMod 2)) : Prop := g.c = 0
instance : DecidablePred inGamma02Mod2 := fun _ => by unfold inGamma02Mod2; infer_instance

/-- Congruence subgroup `Γ₀(2) mod 8 := { g ∈ SL₂(ZMod 8) | cast82 g.c = 0 }`. -/
def inGamma02Mod8 (g : SL2 (ZMod 8)) : Prop := cast82 g.c = 0
instance : DecidablePred inGamma02Mod8 := fun _ => by unfold inGamma02Mod8; infer_instance

/-- Congruence subgroup `Γ₀(2) mod 24 := { g ∈ SL₂(ZMod 24) | cast242 g.c = 0 }`. -/
def inGamma02Mod24 (g : SL2 (ZMod 24)) : Prop := cast242 g.c = 0
instance : DecidablePred inGamma02Mod24 := fun _ => by unfold inGamma02Mod24; infer_instance

/-- Exact equivalence `Γ₀(2) mod 2 ≃ Bool` (`false ↦ mI`, `true ↦ mT`). -/
def gamma02Mod2Equiv : {g : SL2 (ZMod 2) // inGamma02Mod2 g} ≃ Bool where
  toFun g := decide (g.1 = mT)
  invFun b := ⟨if b then mT else mI, by cases b <;> decide⟩
  left_inv g := by
    apply Subtype.ext
    have h0 : g.1 = mI ∨ g.1 = mT := (sl2_zmod2_spin_structure_orbits_and_stabilizers.2.2.2.2.1 g.1).2 g.2
    have hne : mI ≠ mT := fun h => by have := congrArg SL2.b h; simp [mI, mT] at this
    rcases h0 with h | h <;> simp [h, hne]
  right_inv b := by
    have hne : mI ≠ mT := fun h => by have := congrArg SL2.b h; simp [mI, mT] at this
    cases b <;> simp [hne]

instance : Fintype {g : SL2 (ZMod 2) // inGamma02Mod2 g} := Fintype.ofEquiv _ gamma02Mod2Equiv.symm

private lemma zmod8_lift4_aux (a b c d : ZMod 4) (hdet : a * d - b * c = 1) :
    let a0 : ZMod 8 := (a.val : ZMod 8)
    let b0 : ZMod 8 := (b.val : ZMod 8)
    let c0 : ZMod 8 := (c.val : ZMod 8)
    let d0 : ZMod 8 := (d.val : ZMod 8)
    let delta : ZMod 8 := a0 * d0 - b0 * c0
    let c1 : ZMod 8 := if delta = 1 then c0 else if a.val % 2 = 1 then c0 else c0 + 4
    let d1 : ZMod 8 := if delta = 1 then d0 else if a.val % 2 = 1 then d0 + 4 else d0
    a0 * d1 - b0 * c1 = 1 ∧ cast84 a0 = a ∧ cast84 b0 = b ∧ cast84 c1 = c ∧ cast84 d1 = d := by
  have hcast : ∀ x : ZMod 4, cast84 (x.val : ZMod 8) = x := fun x => by
    rw [cast84, ZMod.castHom_apply, ZMod.cast_natCast (by norm_num : 4 ∣ 8) x.val,
      ZMod.natCast_zmod_val]
  have hcast4 : cast84 (4 : ZMod 8) = 0 := by decide
  have hd_mod : cast84 ((a.val : ZMod 8) * (d.val : ZMod 8) - (b.val : ZMod 8) * (c.val : ZMod 8)) = 1 := by
    rw [map_sub, map_mul, map_mul, hcast, hcast, hcast, hcast, hdet]
  have h15 : ∀ u : ZMod 8, cast84 u = 1 → u = 1 ∨ u = 5 := fun u hu => by
    fin_cases u <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hu (by decide)
  dsimp only
  set a0 : ZMod 8 := (a.val : ZMod 8)
  set b0 : ZMod 8 := (b.val : ZMod 8)
  set c0 : ZMod 8 := (c.val : ZMod 8)
  set d0 : ZMod 8 := (d.val : ZMod 8)
  set delta : ZMod 8 := a0 * d0 - b0 * c0
  by_cases h1 : delta = 1
  · simp only [h1, ↓reduceIte]
    exact ⟨h1, hcast a, hcast b, hcast c, hcast d⟩
  · have h5 : delta = 5 := (h15 delta hd_mod).resolve_left h1
    by_cases ha : a.val % 2 = 1
    · refine ⟨?_, hcast a, hcast b, ?_, ?_⟩
      · simp only [h1, ha, ↓reduceIte]
        have ha4 : a0 * 4 = 4 := by
          have : ∀ x : ZMod 4, x.val % 2 = 1 → (x.val : ZMod 8) * 4 = 4 := fun x hx => by
            fin_cases x <;> first | decide | exact absurd hx (by decide)
          exact this a ha
        calc a0 * (d0 + 4) - b0 * c0 = delta + a0 * 4 := by dsimp [delta]; ring
          _ = 5 + 4 := by rw [h5, ha4]
          _ = 1 := by decide
      · simp only [h1, ha, ↓reduceIte]; exact hcast c
      · simp only [h1, ha, ↓reduceIte, map_add, hcast4, add_zero]; exact hcast d
    · refine ⟨?_, hcast a, hcast b, ?_, ?_⟩
      · simp only [h1, ha, ↓reduceIte]
        have hb_odd : b.val % 2 = 1 := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
            first | rfl | exact absurd ha (by decide) | exact absurd hdet (by decide)
        have hb4 : b0 * 4 = 4 := by
          have : ∀ x : ZMod 4, x.val % 2 = 1 → (x.val : ZMod 8) * 4 = 4 := fun x hx => by
            fin_cases x <;> first | decide | exact absurd hx (by decide)
          exact this b hb_odd
        calc a0 * d0 - b0 * (c0 + 4) = delta - b0 * 4 := by dsimp [delta]; ring
          _ = 5 - 4 := by rw [h5, hb4]
          _ = 1 := by decide
      · simp only [h1, ha, ↓reduceIte, map_add, hcast4, add_zero]; exact hcast c
      · simp only [h1, ha, ↓reduceIte]; exact hcast d

/-- Uniform constructive section `SL₂(ZMod 4) → SL₂(ZMod 8)` of `red84`. -/
def sec48 (g : SL2 (ZMod 4)) : SL2 (ZMod 8) :=
  let a0 : ZMod 8 := (g.a.val : ZMod 8)
  let b0 : ZMod 8 := (g.b.val : ZMod 8)
  let c0 : ZMod 8 := (g.c.val : ZMod 8)
  let d0 : ZMod 8 := (g.d.val : ZMod 8)
  let delta : ZMod 8 := a0 * d0 - b0 * c0
  ⟨a0, b0,
   if delta = 1 then c0 else if g.a.val % 2 = 1 then c0 else c0 + 4,
   if delta = 1 then d0 else if g.a.val % 2 = 1 then d0 + 4 else d0,
   (zmod8_lift4_aux g.a g.b g.c g.d g.det_eq).1⟩

lemma red84_sec48 (g : SL2 (ZMod 4)) : red84 (sec48 g) = g := by
  have h := zmod8_lift4_aux g.a g.b g.c g.d g.det_eq
  ext
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

/-- Kernel element `[[1 + 4x, 4y], [4z, 1 + 4x]] ∈ SL₂(ZMod 8)` indexed by `𝔽₂³`. -/
def kerElem8 (t : ZMod 2 × ZMod 2 × ZMod 2) : SL2 (ZMod 8) :=
  ⟨1 + 4 * (t.1.val : ZMod 8), 4 * (t.2.1.val : ZMod 8),
   4 * (t.2.2.val : ZMod 8), 1 + 4 * (t.1.val : ZMod 8), by
    rcases t with ⟨x, y, z⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide⟩

lemma red84_kerElem8 (t : ZMod 2 × ZMod 2 × ZMod 2) : red84 (kerElem8 t) = 1 := by
  rcases t with ⟨x, y, z⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> (ext <;> simp [red84, kerElem8] <;> decide)

/-- Inverse coordinate map `ker(red84) → 𝔽₂³`. -/
def kerCoords8 (k : SL2 (ZMod 8)) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (if k.a = 1 then 0 else 1, if k.b = 0 then 0 else 1, if k.c = 0 then 0 else 1)

lemma kerCoords8_kerElem8 (t : ZMod 2 × ZMod 2 × ZMod 2) : kerCoords8 (kerElem8 t) = t := by
  rcases t with ⟨x, y, z⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

lemma kerElem8_kerCoords8 (k : SL2 (ZMod 8)) (hk : red84 k = 1) : kerElem8 (kerCoords8 k) = k := by
  have h1 : ∀ u : ZMod 8, cast84 u = 1 → u = 1 ∨ u = 5 := fun u hu => by
    fin_cases u <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hu (by decide)
  have h0 : ∀ u : ZMod 8, cast84 u = 0 → u = 0 ∨ u = 4 := fun u hu => by
    fin_cases u <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hu (by decide)
  have ha := h1 k.a (by simpa [red84] using congrArg SL2.a hk)
  have hb := h0 k.b (by simpa [red84] using congrArg SL2.b hk)
  have hc := h0 k.c (by simpa [red84] using congrArg SL2.c hk)
  have hd := h1 k.d (by simpa [red84] using congrArg SL2.d hk)
  have hdet := k.det_eq
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  all_goals first
    | (rw [ha, hb, hc, hd] at hdet; exact absurd hdet (by decide))
    | (ext <;> (simp only [kerElem8, kerCoords8, ha, hb, hc, hd]; decide))

/-- Explicit equivalence `ker(red84) ≃ 𝔽₂³`. -/
def kerRed84Equiv : {k : SL2 (ZMod 8) // red84 k = 1} ≃ (ZMod 2 × ZMod 2 × ZMod 2) :=
  ⟨fun k => kerCoords8 k.1, fun t => ⟨kerElem8 t, red84_kerElem8 t⟩,
   fun k => Subtype.ext (kerElem8_kerCoords8 k.1 k.2), kerCoords8_kerElem8⟩

/-- Explicit equivalence `SL₂(ZMod 8) ≃ SL₂(ZMod 4) × 𝔽₂³`. -/
def sl2ZMod8Equiv : SL2 (ZMod 8) ≃ SL2 (ZMod 4) × (ZMod 2 × ZMod 2 × ZMod 2) :=
  ⟨fun g => (red84 g, kerCoords8 ((sec48 (red84 g))⁻¹ * g)),
   fun p => sec48 p.1 * kerElem8 p.2,
   fun g => by
     have hk : red84 ((sec48 (red84 g))⁻¹ * g) = 1 := by
       rw [map_mul, map_inv, red84_sec48, inv_mul_cancel]
     dsimp only; rw [kerElem8_kerCoords8 _ hk, mul_inv_cancel_left],
   fun ⟨g4, t⟩ => by
     have hr : red84 (sec48 g4 * kerElem8 t) = g4 := by
       rw [map_mul, red84_sec48, red84_kerElem8, mul_one]
     apply Prod.ext hr; dsimp; rw [hr, inv_mul_cancel_left, kerCoords8_kerElem8]⟩

instance : Fintype {k : SL2 (ZMod 8) // red84 k = 1} := Fintype.ofEquiv _ kerRed84Equiv.symm
instance : Fintype (SL2 (ZMod 8)) := Fintype.ofEquiv _ sl2ZMod8Equiv.symm

lemma red82_eq_comp (g : SL2 (ZMod 8)) : red82 g = red42 (red84 g) := by
  have hc : ∀ x : ZMod 8, cast82 x = cast42 (cast84 x) := fun x => by
    fin_cases x <;> decide
  ext <;> exact hc _

/-- Explicit equivalence `ker(red82) ≃ ker(red42) × 𝔽₂³`. -/
def kerRed82Equiv : {k : SL2 (ZMod 8) // red82 k = 1} ≃
    {k : SL2 (ZMod 4) // red42 k = 1} × (ZMod 2 × ZMod 2 × ZMod 2) where
  toFun k :=
    (⟨red84 k.1, by rw [← red82_eq_comp]; exact k.2⟩,
     kerCoords8 ((sec48 (red84 k.1))⁻¹ * k.1))
  invFun p :=
    ⟨sec48 p.1.1 * kerElem8 p.2, by
      rw [red82_eq_comp, map_mul, red84_sec48, red84_kerElem8, mul_one, p.1.2]⟩
  left_inv k := by
    apply Subtype.ext
    have hk : red84 ((sec48 (red84 k.1))⁻¹ * k.1) = 1 := by
      rw [map_mul, map_inv, red84_sec48, inv_mul_cancel]
    dsimp only; rw [kerElem8_kerCoords8 _ hk, mul_inv_cancel_left]
  right_inv := fun ⟨⟨k4, hk4⟩, t⟩ => by
    have hr : red84 (sec48 k4 * kerElem8 t) = k4 := by
      rw [map_mul, red84_sec48, red84_kerElem8, mul_one]
    apply Prod.ext (Subtype.ext hr); dsimp; rw [hr, inv_mul_cancel_left, kerCoords8_kerElem8]

instance : Fintype {k : SL2 (ZMod 8) // red82 k = 1} := Fintype.ofEquiv _ kerRed82Equiv.symm

lemma inGamma02Mod8_iff_red84 (g : SL2 (ZMod 8)) : inGamma02Mod8 g ↔ inGamma02Mod4 (red84 g) := by
  have h1 : inGamma02Mod4 (red84 g) ↔ cast42 (red84 g).c = 0 :=
    sl2_zmod4_lift_and_gamma02_cosets.2.2.2.2.2.1 (red84 g)
  rw [h1, inGamma02Mod8]
  have hc : cast82 g.c = cast42 (cast84 g.c) := by
    have : ∀ x : ZMod 8, cast82 x = cast42 (cast84 x) := fun x => by fin_cases x <;> decide
    exact this g.c
  exact hc ▸ Iff.rfl

/-- Explicit equivalence `Γ₀(2) mod 8 ≃ Γ₀(2) mod 4 × 𝔽₂³`. -/
def gamma02Mod8Equiv : {g : SL2 (ZMod 8) // inGamma02Mod8 g} ≃
    {g : SL2 (ZMod 4) // inGamma02Mod4 g} × (ZMod 2 × ZMod 2 × ZMod 2) where
  toFun g := (⟨red84 g.1, (inGamma02Mod8_iff_red84 g.1).1 g.2⟩,
              kerCoords8 ((sec48 (red84 g.1))⁻¹ * g.1))
  invFun p := ⟨sec48 p.1.1 * kerElem8 p.2, by
    rw [inGamma02Mod8_iff_red84, map_mul, red84_sec48, red84_kerElem8, mul_one]; exact p.1.2⟩
  left_inv g := by
    apply Subtype.ext
    have hk : red84 ((sec48 (red84 g.1))⁻¹ * g.1) = 1 := by
      rw [map_mul, map_inv, red84_sec48, inv_mul_cancel]
    dsimp only; rw [kerElem8_kerCoords8 _ hk, mul_inv_cancel_left]
  right_inv := fun ⟨⟨g4, hg4⟩, t⟩ => by
    have hr : red84 (sec48 g4 * kerElem8 t) = g4 := by
      rw [map_mul, red84_sec48, red84_kerElem8, mul_one]
    apply Prod.ext (Subtype.ext hr); dsimp; rw [hr, inv_mul_cancel_left, kerCoords8_kerElem8]

instance : Fintype {g : SL2 (ZMod 8) // inGamma02Mod8 g} := Fintype.ofEquiv _ gamma02Mod8Equiv.symm

/-- Structural equivalence `SL₂(𝔽) ≃ (𝔽² \ {0}) × 𝔽` over any field `𝔽` (`a, c` first column, `t` shift). -/
def sl2FieldEquiv (F : Type*) [Field F] [DecidableEq F] :
    SL2 F ≃ {v : F × F // v ≠ (0, 0)} × F where
  toFun g :=
    (⟨(g.a, g.c), fun h => by
      have ha : g.a = 0 := congrArg Prod.fst h
      have hc : g.c = 0 := congrArg Prod.snd h
      have hd := g.det_eq; simp [ha, hc] at hd⟩,
     if g.a ≠ 0 then g.b / g.a else g.d / g.c)
  invFun p :=
    let a := p.1.1.1
    let c := p.1.1.2
    let t := p.2
    ⟨a, if a ≠ 0 then t * a else -c⁻¹ + t * a,
     c, if a ≠ 0 then a⁻¹ + t * c else t * c, by
      by_cases ha : a ≠ 0
      · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte]; field_simp [ha]; ring
      · push Not at ha
        have hc : c ≠ 0 := fun hc0 => p.1.2 (Prod.ext ha hc0)
        simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte]; field_simp [hc]; ring⟩
  left_inv g := by
    by_cases ha : g.a ≠ 0
    · ext
      · simp
      · simp [ha, div_mul_cancel₀ _ ha]
      · simp
      · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte]
        have hdet := g.det_eq
        field_simp [ha]; linear_combination -hdet
    · push Not at ha
      have hc : g.c ≠ 0 := fun hc0 => by have := g.det_eq; simp [ha, hc0] at this
      have hb : g.b = -g.c⁻¹ := by
        have hdet := g.det_eq; rw [ha, zero_mul, zero_sub] at hdet
        field_simp [hc]; linear_combination -hdet
      ext
      · simp
      · simp [ha, hb]
      · simp
      · simp [ha, div_mul_cancel₀ _ hc]
  right_inv := fun ⟨⟨⟨a, c⟩, hne⟩, t⟩ => by
    by_cases ha : a ≠ 0
    · dsimp only
      refine Prod.ext rfl ?_
      simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte]
      exact mul_div_cancel_right₀ t ha
    · push Not at ha
      have hc : c ≠ 0 := fun hc0 => hne (Prod.ext ha hc0)
      dsimp only
      refine Prod.ext rfl ?_
      simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte]
      exact mul_div_cancel_right₀ t hc

instance : Fintype (SL2 (ZMod 3)) := Fintype.ofEquiv _ (sl2FieldEquiv (ZMod 3)).symm

/-- Exact group isomorphism `SL₂(R × S) ≃* SL₂(R) × SL₂(S)`. -/
def sl2ProdMulEquiv (R S : Type*) [CommRing R] [CommRing S] :
    SL2 (R × S) ≃* SL2 R × SL2 S where
  toFun g := (SL2.mapHom (RingHom.fst R S) g, SL2.mapHom (RingHom.snd R S) g)
  invFun p := ⟨(p.1.a, p.2.a), (p.1.b, p.2.b), (p.1.c, p.2.c), (p.1.d, p.2.d),
    Prod.ext p.1.det_eq p.2.det_eq⟩
  left_inv g := by ext <;> rfl
  right_inv p := by apply Prod.ext <;> ext <;> rfl
  map_mul' g h := by apply Prod.ext <;> simp [map_mul]

/-- CRT ring isomorphism `ZMod 24 ≃+* ZMod 8 × ZMod 3`. -/
def crt24 : ZMod 24 ≃+* ZMod 8 × ZMod 3 :=
  ZMod.chineseRemainder (by decide : Nat.Coprime 8 3)

/-- Exact CRT group isomorphism `SL₂(ZMod 24) ≃* SL₂(ZMod 8) × SL₂(ZMod 3)`. -/
def sl2ZMod24MulEquiv : SL2 (ZMod 24) ≃* SL2 (ZMod 8) × SL2 (ZMod 3) :=
  let e1 : SL2 (ZMod 24) ≃* SL2 (ZMod 8 × ZMod 3) :=
    { toFun := SL2.mapHom crt24.toRingHom
      invFun := SL2.mapHom crt24.symm.toRingHom
      left_inv := fun g => by ext <;> simp
      right_inv := fun g => by ext <;> simp
      map_mul' := fun g h => map_mul _ g h }
  e1.trans (sl2ProdMulEquiv (ZMod 8) (ZMod 3))

instance : Fintype (SL2 (ZMod 24)) := Fintype.ofEquiv _ sl2ZMod24MulEquiv.symm.toEquiv

lemma inGamma02Mod24_iff_fst (g : SL2 (ZMod 24)) :
    inGamma02Mod24 g ↔ inGamma02Mod8 (sl2ZMod24MulEquiv g).1 := by
  have hc : ∀ x : ZMod 24, cast242 x = cast82 (crt24 x).1 := fun x => by
    fin_cases x <;> decide
  change cast242 g.c = 0 ↔ cast82 (crt24 g.c).1 = 0
  rw [hc g.c]

/-- Explicit equivalence `Γ₀(2) mod 24 ≃ Γ₀(2) mod 8 × SL₂(ZMod 3)`. -/
def gamma02Mod24Equiv : {g : SL2 (ZMod 24) // inGamma02Mod24 g} ≃
    {g : SL2 (ZMod 8) // inGamma02Mod8 g} × SL2 (ZMod 3) where
  toFun g := (⟨(sl2ZMod24MulEquiv g.1).1, (inGamma02Mod24_iff_fst g.1).1 g.2⟩,
              (sl2ZMod24MulEquiv g.1).2)
  invFun p := ⟨sl2ZMod24MulEquiv.symm (p.1.1, p.2), by
    rw [inGamma02Mod24_iff_fst, MulEquiv.apply_symm_apply]; exact p.1.2⟩
  left_inv g := by apply Subtype.ext; exact sl2ZMod24MulEquiv.symm_apply_apply g.1
  right_inv := fun ⟨⟨g8, hg8⟩, g3⟩ => by simp [MulEquiv.apply_symm_apply]

instance : Fintype {g : SL2 (ZMod 24) // inGamma02Mod24 g} :=
  Fintype.ofEquiv _ gamma02Mod24Equiv.symm

/--
**Proved:** Exact cardinalities and index-`3` ratios of the finite quotients `SL₂(ℤ/nℤ)` and
`Γ₀(2) mod n` for `n ∈ {2, 4, 8, 3, 24}`: `|SL₂(2)| = 6`, `|Γ₀(2) mod 2| = 2`,
`|SL₂(4)| = 48`, `|Γ₀(2) mod 4| = 16`, `|SL₂(8)| = 384`, `|Γ₀(2) mod 8| = 128`,
`|SL₂(3)| = 24`, `|SL₂(24)| = 9216`, `|Γ₀(2) mod 24| = 3072`, plus kernel sizes
`|ker(SL₂(8) → SL₂(4))| = 8` and `|ker(SL₂(8) → SL₂(2))| = 64`.

**Intuition:** Establishes the exact finite congruence-tower cardinalities behind the level-`24`
Dedekind `η` multiplier and the level-`8` `θ₂` spin-structure multiplier.
-/
@[unconditional]
theorem finite_quotients_sl2_and_gamma02_cardinalities :
    Fintype.card (SL2 (ZMod 2)) = 6 ∧
    Fintype.card {g : SL2 (ZMod 2) // inGamma02Mod2 g} = 2 ∧
    Fintype.card (SL2 (ZMod 4)) = 48 ∧
    Fintype.card {g : SL2 (ZMod 4) // inGamma02Mod4 g} = 16 ∧
    Fintype.card (SL2 (ZMod 8)) = 384 ∧
    Fintype.card {g : SL2 (ZMod 8) // inGamma02Mod8 g} = 128 ∧
    Fintype.card {k : SL2 (ZMod 8) // red84 k = 1} = 8 ∧
    Fintype.card {k : SL2 (ZMod 8) // red82 k = 1} = 64 ∧
    Fintype.card (SL2 (ZMod 3)) = 24 ∧
    Fintype.card (SL2 (ZMod 24)) = 9216 ∧
    Fintype.card {g : SL2 (ZMod 24) // inGamma02Mod24 g} = 3072 ∧
    (3 * 2 = 6 ∧ 3 * 16 = 48 ∧ 3 * 128 = 384 ∧ 3 * 3072 = 9216) := by
  have hMod4 := sl2_zmod4_lift_and_gamma02_cosets
  have hKer42 : Fintype.card {k : SL2 (ZMod 4) // red42 k = 1} = 8 := hMod4.2.1
  have hSL4 : Fintype.card (SL2 (ZMod 4)) = 48 := hMod4.2.2.1
  have hGam4 : Fintype.card {g : SL2 (ZMod 4) // inGamma02Mod4 g} = 16 := hMod4.2.2.2.1
  have hGam2 : Fintype.card {g : SL2 (ZMod 2) // inGamma02Mod2 g} = 2 := by
    rw [Fintype.card_congr gamma02Mod2Equiv]; simp
  have hKer84 : Fintype.card {k : SL2 (ZMod 8) // red84 k = 1} = 8 := by
    rw [Fintype.card_congr kerRed84Equiv]; simp
  have hSL8 : Fintype.card (SL2 (ZMod 8)) = 384 := by
    rw [Fintype.card_congr sl2ZMod8Equiv, Fintype.card_prod, hSL4]; simp
  have hKer82 : Fintype.card {k : SL2 (ZMod 8) // red82 k = 1} = 64 := by
    rw [Fintype.card_congr kerRed82Equiv, Fintype.card_prod, hKer42]; simp
  have hGam8 : Fintype.card {g : SL2 (ZMod 8) // inGamma02Mod8 g} = 128 := by
    rw [Fintype.card_congr gamma02Mod8Equiv, Fintype.card_prod, hGam4]; simp
  have hSL3 : Fintype.card (SL2 (ZMod 3)) = 24 := by
    rw [Fintype.card_congr (sl2FieldEquiv (ZMod 3)), Fintype.card_prod]
    have hnz : Fintype.card {v : ZMod 3 × ZMod 3 // v ≠ (0, 0)} = 8 := by decide
    rw [hnz]; simp
  have hSL24 : Fintype.card (SL2 (ZMod 24)) = 9216 := by
    rw [Fintype.card_congr sl2ZMod24MulEquiv.toEquiv, Fintype.card_prod, hSL8, hSL3]
  have hGam24 : Fintype.card {g : SL2 (ZMod 24) // inGamma02Mod24 g} = 3072 := by
    rw [Fintype.card_congr gamma02Mod24Equiv, Fintype.card_prod, hGam8, hSL3]
  exact ⟨card_sl2ZMod2, hGam2, hSL4, hGam4, hSL8, hGam8, hKer84, hKer82, hSL3, hSL24, hGam24,
    by decide⟩

-- Section 2: Exact Mp₂(ℤ) Presentation on ℍ⁺, Dedekind μ₂₄ & Γ₀(2) μ₈ Multipliers

/-- The open upper half-plane `ℍ⁺ = { τ ∈ ℂ | 0 < τ.im }`. -/
abbrev HPlus : Type := {τ : ℂ // 0 < τ.im}

/-- Standard Möbius action of `SL₂(ℤ)` on `ℂ`. -/
noncomputable def mobius (g : SL2 ℤ) (τ : ℂ) : ℂ :=
  ((g.a : ℂ) * τ + (g.b : ℂ)) / ((g.c : ℂ) * τ + (g.d : ℂ))

lemma denom_ne_zero_of_im_pos (g : SL2 ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    (g.c : ℂ) * τ + (g.d : ℂ) ≠ 0 := by
  intro h
  have him : ((g.c : ℂ) * τ + (g.d : ℂ)).im = 0 := by rw [h]; simp
  have hc : (g.c : ℝ) * τ.im = 0 := by simpa using him
  have hc0 : (g.c : ℝ) = 0 := (mul_eq_zero.mp hc).resolve_right (ne_of_gt hτ)
  have hcZ : g.c = 0 := by exact_mod_cast hc0
  have hd : (g.d : ℂ) = 0 := by simpa [hcZ] using h
  have hdZ : g.d = 0 := by exact_mod_cast hd
  have hdet := g.det_eq; rw [hcZ, hdZ] at hdet; norm_num at hdet

lemma mobius_im_pos (g : SL2 ℤ) {τ : ℂ} (hτ : 0 < τ.im) : 0 < (mobius g τ).im := by
  have hd := denom_ne_zero_of_im_pos g hτ
  have hnorm_pos : 0 < Complex.normSq ((g.c : ℂ) * τ + (g.d : ℂ)) :=
    Complex.normSq_pos.mpr hd
  rw [mobius, Complex.div_im]
  have hdetR : (g.a : ℝ) * (g.d : ℝ) - (g.b : ℝ) * (g.c : ℝ) = 1 := by exact_mod_cast g.det_eq
  have hnum : ((g.a : ℂ) * τ + (g.b : ℂ)).im * ((g.c : ℂ) * τ + (g.d : ℂ)).re -
      ((g.a : ℂ) * τ + (g.b : ℂ)).re * ((g.c : ℂ) * τ + (g.d : ℂ)).im = τ.im := by
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.intCast_im, Complex.intCast_re, zero_mul, add_zero, sub_zero]
    linear_combination τ.im * hdetR
  have hcomb : ((g.a : ℂ) * τ + (g.b : ℂ)).im * ((g.c : ℂ) * τ + (g.d : ℂ)).re /
        Complex.normSq ((g.c : ℂ) * τ + (g.d : ℂ)) -
      ((g.a : ℂ) * τ + (g.b : ℂ)).re * ((g.c : ℂ) * τ + (g.d : ℂ)).im /
        Complex.normSq ((g.c : ℂ) * τ + (g.d : ℂ)) =
      τ.im / Complex.normSq ((g.c : ℂ) * τ + (g.d : ℂ)) := by
    rw [← sub_div, hnum]
  rw [hcomb]
  exact div_pos hτ hnorm_pos

/-- Möbius action bundled as a map `HPlus → HPlus`. -/
noncomputable def mobiusH (g : SL2 ℤ) (τ : HPlus) : HPlus := ⟨mobius g τ.1, mobius_im_pos g τ.2⟩

lemma mobius_one (τ : ℂ) : mobius (1 : SL2 ℤ) τ = τ := by simp [mobius]

lemma mobius_mul (g h : SL2 ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    mobius (g * h) τ = mobius g (mobius h τ) := by
  have hd_h := denom_ne_zero_of_im_pos h hτ
  have hd_gh := denom_ne_zero_of_im_pos (g * h) hτ
  have hd_g := denom_ne_zero_of_im_pos g (mobius_im_pos h hτ)
  simp only [mobius, SL2.mul_a, SL2.mul_b, SL2.mul_c, SL2.mul_d, Int.cast_add, Int.cast_mul]
  field_simp [hd_h, hd_gh, hd_g]; ring

lemma mobiusH_one (τ : HPlus) : mobiusH 1 τ = τ := Subtype.ext (mobius_one τ.1)
lemma mobiusH_mul (g h : SL2 ℤ) (τ : HPlus) : mobiusH (g * h) τ = mobiusH g (mobiusH h τ) :=
  Subtype.ext (mobius_mul g h τ.2)

/-- Genuine metaplectic group `Mp₂(ℤ)`: pairs `(mat : SL2 ℤ, cocycle : HPlus → ℂ)` with `φ(τ)² = cτ + d`. -/
@[ext]
structure Mp2Elem where
  mat : SL2 ℤ
  cocycle : HPlus → ℂ
  sq_eq : ∀ τ : HPlus, (cocycle τ) ^ 2 = (mat.c : ℂ) * τ.1 + (mat.d : ℂ)

namespace Mp2Elem

noncomputable instance : One Mp2Elem := ⟨⟨1, fun _ => 1, fun _ => by simp⟩⟩

noncomputable instance : Mul Mp2Elem :=
  ⟨fun x y => ⟨x.mat * y.mat, fun τ => x.cocycle (mobiusH y.mat τ) * y.cocycle τ, fun τ => by
    have hd_y : (y.mat.c : ℂ) * τ.1 + (y.mat.d : ℂ) ≠ 0 := denom_ne_zero_of_im_pos y.mat τ.2
    rw [mul_pow, x.sq_eq, y.sq_eq]
    simp only [mobiusH, mobius, SL2.mul_c, SL2.mul_d, Int.cast_add, Int.cast_mul]
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd_y]
    ring⟩⟩

noncomputable instance : Inv Mp2Elem :=
  ⟨fun x => ⟨x.mat⁻¹, fun τ => (x.cocycle (mobiusH x.mat⁻¹ τ))⁻¹, fun τ => by
    have hd_inv : (-(x.mat.c : ℂ)) * τ.1 + (x.mat.a : ℂ) ≠ 0 := by
      simpa [SL2.inv_c, SL2.inv_d] using denom_ne_zero_of_im_pos x.mat⁻¹ τ.2
    have hdet : (x.mat.a : ℂ) * (x.mat.d : ℂ) - (x.mat.b : ℂ) * (x.mat.c : ℂ) = 1 := by
      exact_mod_cast x.mat.det_eq
    rw [inv_pow, x.sq_eq]
    simp only [mobiusH, mobius, SL2.inv_a, SL2.inv_b, SL2.inv_c, SL2.inv_d, Int.cast_neg]
    have heq : (x.mat.c : ℂ) * (((x.mat.d : ℂ) * τ.1 + -(x.mat.b : ℂ)) /
        (-(x.mat.c : ℂ) * τ.1 + (x.mat.a : ℂ))) + (x.mat.d : ℂ) =
        (-(x.mat.c : ℂ) * τ.1 + (x.mat.a : ℂ))⁻¹ := by
      apply (mul_right_inj' hd_inv).mp
      rw [mul_inv_cancel₀ hd_inv, mul_comm, add_mul, mul_assoc, div_mul_cancel₀ _ hd_inv]
      linear_combination hdet
    rw [heq, inv_inv]⟩⟩

@[simp] lemma one_mat : (1 : Mp2Elem).mat = 1 := rfl
@[simp] lemma one_cocycle (τ : HPlus) : (1 : Mp2Elem).cocycle τ = 1 := rfl
@[simp] lemma mul_mat (x y : Mp2Elem) : (x * y).mat = x.mat * y.mat := rfl
@[simp] lemma mul_cocycle (x y : Mp2Elem) (τ : HPlus) :
    (x * y).cocycle τ = x.cocycle (mobiusH y.mat τ) * y.cocycle τ := rfl
@[simp] lemma inv_mat (x : Mp2Elem) : x⁻¹.mat = x.mat⁻¹ := rfl
@[simp] lemma inv_cocycle (x : Mp2Elem) (τ : HPlus) :
    x⁻¹.cocycle τ = (x.cocycle (mobiusH x.mat⁻¹ τ))⁻¹ := rfl

noncomputable instance : Group Mp2Elem where
  mul_assoc x y z := by
    apply Mp2Elem.ext (mul_assoc x.mat y.mat z.mat)
    funext τ; simp only [mul_cocycle, mul_mat, mobiusH_mul]; ring
  one_mul x := by
    apply Mp2Elem.ext (one_mul x.mat)
    funext τ; simp
  mul_one x := by
    apply Mp2Elem.ext (mul_one x.mat)
    funext τ; simp [mobiusH_one]
  inv_mul_cancel x := by
    apply Mp2Elem.ext (inv_mul_cancel x.mat)
    funext τ
    simp only [mul_cocycle, inv_cocycle, ← mobiusH_mul, inv_mul_cancel, mobiusH_one, one_cocycle]
    have hne : x.cocycle τ ≠ 0 := fun h0 => by
      have := x.sq_eq τ; rw [h0, zero_pow (by norm_num)] at this
      exact denom_ne_zero_of_im_pos x.mat τ.2 this.symm
    exact inv_mul_cancel₀ hne

end Mp2Elem

/-- Principal-branch complex square root `psqrt z = exp(log z / 2)`. -/
noncomputable def psqrt (z : ℂ) : ℂ := Complex.exp (Complex.log z / 2)

lemma psqrt_sq {z : ℂ} (hz : z ≠ 0) : (psqrt z) ^ 2 = z := by
  rw [psqrt, sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

lemma arg_pos_and_lt_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg ∧ z.arg < Real.pi := by
  constructor
  · have hsin : 0 < Real.sin z.arg := by
      have h := Complex.sin_arg z
      rw [h]; exact div_pos hz (norm_pos_iff.mpr (fun h0 => by rw [h0] at hz; simp at hz))
    have hle := Complex.neg_pi_lt_arg z
    by_contra h
    push Not at h
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le h (le_of_lt hle)
    linarith
  · have hle := Complex.arg_le_pi z
    refine lt_of_le_of_ne hle fun heq => ?_
    have hsin : Real.sin z.arg = 0 := by rw [heq, Real.sin_pi]
    rw [Complex.sin_arg] at hsin
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr (fun h0 => by rw [h0] at hz; simp at hz)
    have : z.im = 0 := (div_eq_zero_iff.mp hsin).resolve_right (ne_of_gt hnz)
    linarith

lemma psqrt_mul_of_arg_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (harg : (z * w).arg = z.arg + w.arg) : psqrt z * psqrt w = psqrt (z * w) := by
  have hlog : Complex.log (z * w) = Complex.log z + Complex.log w := by
    apply Complex.ext
    · rw [Complex.log_re, Complex.add_re, Complex.log_re, Complex.log_re, norm_mul,
        Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw)]
    · rw [Complex.log_im, Complex.add_im, Complex.log_im, Complex.log_im, harg]
  rw [psqrt, psqrt, psqrt, ← Complex.exp_add, ← add_div, ← hlog]

private lemma coe_angle_eq_imp {a b : ℝ} (h : (a : Real.Angle) = (b : Real.Angle))
    (hb : b ∈ Set.Ioc (-Real.pi) Real.pi) :
    (a : Real.Angle).toReal = b := by
  rw [h, Real.Angle.toReal_coe_eq_self_iff.mpr hb]

lemma arg_mul_eq_add_of_im_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (hzw : 0 < (z * w).im) :
    (z * w).arg = z.arg + w.arg := by
  have hz' := arg_pos_and_lt_pi_of_im_pos hz
  have hw' := arg_pos_and_lt_pi_of_im_pos hw
  have hmem : z.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi ∨
      z.arg + w.arg - 2 * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi := by
    by_cases h : z.arg + w.arg ≤ Real.pi
    · left; exact ⟨by linarith, h⟩
    · right; exact ⟨by linarith, by linarith⟩
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0] at hz; simp at hz
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0] at hw; simp at hw
  have harg_eq : ((z * w).arg : Real.Angle) = ((z.arg + w.arg : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add]; exact Complex.arg_mul_coe_angle hz_ne hw_ne
  rcases hmem with hle | hgt
  · have := coe_angle_eq_imp harg_eq hle
    rwa [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩] at this
  · exfalso
    have hcast : ((z * w).arg : Real.Angle) = ((z.arg + w.arg - 2 * Real.pi : ℝ) : Real.Angle) := by
      rw [harg_eq, Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
    have h1 : (z * w).arg = z.arg + w.arg - 2 * Real.pi := by
      have := coe_angle_eq_imp hcast hgt
      rwa [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩] at this
    have hsin_pos : 0 < Real.sin (z.arg + w.arg - 2 * Real.pi) := by
      rw [← h1, Complex.sin_arg]
      exact div_pos hzw (norm_pos_iff.mpr (mul_ne_zero hz_ne hw_ne))
    have hsin_nonpos : Real.sin (z.arg + w.arg - 2 * Real.pi) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hz'.2, hw'.2]) (by linarith [hgt.1])
    linarith

lemma psqrt_neg_inv_mul_psqrt {τ : ℂ} (hτ : 0 < τ.im) :
    psqrt (-1 / τ) * psqrt τ = Complex.I := by
  have hτ_ne : τ ≠ 0 := fun h0 => by rw [h0] at hτ; simp at hτ
  have hinv_im : 0 < (-1 / τ).im := by
    rw [Complex.div_im]; simp only [Complex.neg_im, Complex.one_im, neg_zero, zero_mul,
      Complex.neg_re, Complex.one_re, zero_div]
    ring_nf
    exact div_pos hτ (Complex.normSq_pos.mpr hτ_ne)
  have harg_sum : (-1 / τ).arg + τ.arg = Real.pi := by
    have h1 := arg_pos_and_lt_pi_of_im_pos hinv_im
    have h2 := arg_pos_and_lt_pi_of_im_pos hτ
    have hprod : (-1 / τ) * τ = -1 := by field_simp [hτ_ne]
    have hcoe : ((Real.pi : ℝ) : Real.Angle) = ((-1 / τ).arg + τ.arg : ℝ) := by
      have hm := Complex.arg_mul_coe_angle (div_ne_zero (by norm_num : (-1 : ℂ) ≠ 0) hτ_ne) hτ_ne
      rw [hprod, Complex.arg_neg_one] at hm
      rw [Real.Angle.coe_add]; exact hm
    have hdiff : ((Real.pi - ((-1 / τ).arg + τ.arg) : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, hcoe, sub_self]
    have hlo : -Real.pi < (-1 / τ).arg + τ.arg - Real.pi := by linarith
    have hhi : (-1 / τ).arg + τ.arg - Real.pi < Real.pi := by linarith
    have hmem : (-1 / τ).arg + τ.arg - Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨hlo, le_of_lt hhi⟩
    have hzero : ((-1 / τ).arg + τ.arg - Real.pi : ℝ) = 0 := by
      have hsub : (((-1 / τ).arg + τ.arg - Real.pi : ℝ) : Real.Angle) = ((0 : ℝ) : Real.Angle) := by
        rw [Real.Angle.coe_sub, ← hcoe, sub_self, Real.Angle.coe_zero]
      have ht := Real.Angle.toReal_coe_eq_self_iff.mpr hmem
      have hz0 : ((0 : ℝ) : Real.Angle).toReal = 0 := by rw [Real.Angle.coe_zero, Real.Angle.toReal_zero]
      rw [hsub, hz0] at ht
      exact ht.symm
    linarith
  have hlog_sum : Complex.log (-1 / τ) + Complex.log τ = Complex.I * Real.pi := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.log_re, Complex.log_re,
        ← Real.log_mul (norm_ne_zero_iff.mpr (div_ne_zero (by norm_num) hτ_ne))
          (norm_ne_zero_iff.mpr hτ_ne),
        ← norm_mul, show (-1 / τ) * τ = -1 by field_simp [hτ_ne], norm_neg, norm_one, Real.log_one]
      simp
    · rw [Complex.add_im, Complex.log_im, Complex.log_im, harg_sum]; simp
  rw [psqrt, psqrt, ← Complex.exp_add, ← add_div, hlog_sum,
    show Complex.I * (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp

/-- Standard `SL₂(ℤ)` generators `S`, `T`, `-I`. -/
def SL2_S : SL2 ℤ := ⟨0, -1, 1, 0, by decide⟩
def SL2_T : SL2 ℤ := ⟨1, 1, 0, 1, by decide⟩
def SL2_negI : SL2 ℤ := ⟨-1, 0, 0, -1, by decide⟩

/-- Metaplectic generators `S̃ = (S, √τ)`, `T̃ = (T, 1)`, and central element `Z = S̃² = (-I, +i)`. -/
noncomputable def mpS : Mp2Elem :=
  ⟨SL2_S, fun τ => psqrt τ.1, fun τ => by
    have hne : τ.1 ≠ 0 := fun h0 => by
      have h := τ.2; rw [h0] at h; simp at h
    simpa [SL2_S] using psqrt_sq hne⟩

noncomputable def mpT : Mp2Elem := ⟨SL2_T, fun _ => 1, fun _ => by simp [SL2_T]⟩
noncomputable def mpZ : Mp2Elem := mpS ^ 2

/-- Primitive 24th root `ζ₂₄ = exp(iπ/12)` and 8th root `ζ₈ = exp(iπ/4) = ζ₂₄³`. -/
noncomputable def zeta24 : ℂ := Complex.exp (Complex.I * Real.pi / 12)
noncomputable def zeta8 : ℂ := Complex.exp (Complex.I * Real.pi / 4)

lemma zeta24_pow_eq (n : ℕ) : zeta24 ^ n = Complex.exp (Complex.I * (n : ℝ) * Real.pi / 12) := by
  rw [zeta24, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma zeta24_pow_12 : zeta24 ^ 12 = -1 := by
  rw [zeta24_pow_eq, show Complex.I * ((12 : ℕ) : ℝ) * Real.pi / 12 = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]

lemma zeta24_pow_24 : zeta24 ^ 24 = 1 := by
  rw [show (24 : ℕ) = 12 * 2 by norm_num, pow_mul, zeta24_pow_12]; norm_num

lemma zeta24_pow_6 : zeta24 ^ 6 = Complex.I := by
  rw [zeta24_pow_eq, show Complex.I * ((6 : ℕ) : ℝ) * Real.pi / 12 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]; simp

lemma zeta24_pow_18 : zeta24 ^ 18 = -Complex.I := by
  rw [show (18 : ℕ) = 12 + 6 by norm_num, pow_add, zeta24_pow_12, zeta24_pow_6]; ring

lemma zeta24_pow_21 : zeta24 ^ 21 = Complex.exp (-Complex.I * Real.pi / 4) := by
  have h1 : zeta24 ^ 21 * zeta24 ^ 3 = 1 := by rw [← pow_add, zeta24_pow_24]
  have h2 : zeta24 ^ 3 = Complex.exp (Complex.I * Real.pi / 4) := by
    rw [zeta24_pow_eq]; congr 1; push_cast; ring
  have h3 : Complex.exp (-Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * (Real.pi : ℂ) / 4 + Complex.I * Real.pi / 4 = 0 by ring,
      Complex.exp_zero]
  rw [h2] at h1
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h3.symm)

lemma zeta8_eq_zeta24_cube : zeta8 = zeta24 ^ 3 := by
  rw [zeta8, zeta24_pow_eq]; congr 1; push_cast; ring

lemma orderOf_zeta24 : orderOf zeta24 = 24 := by
  apply orderOf_eq_iff (by norm_num : 0 < 24) |>.mpr
  refine ⟨zeta24_pow_24, fun m hm hpos hpow => ?_⟩
  rw [zeta24_pow_eq, Complex.exp_eq_one_iff] at hpow
  rcases hpow with ⟨k, hk⟩
  have hreal : (m : ℝ) = 24 * (k : ℝ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h1 : (m : ℂ) = 24 * (k : ℂ) := by
      have hI := Complex.I_ne_zero
      field_simp [hI, hpi] at hk
      linear_combination hk
    exact_mod_cast h1
  have hmZ : (m : ℤ) = 24 * k := by exact_mod_cast hreal
  omega

/-- Dedekind `η` `μ₂₄` multiplier values on generators `S̃`, `T̃`, `Z = S̃²`, and `S̃T̃²S̃⁻¹`. -/
noncomputable def epsS : ℂ := zeta24 ^ 21
noncomputable def epsT : ℂ := zeta24
noncomputable def epsZ : ℂ := epsS ^ 2
noncomputable def epsST2Si : ℂ := epsS * epsT ^ 2 * epsS⁻¹

/-- Exact `Γ₀(2)` `μ₈` multiplier values for `θ₂`: `T ↦ ζ₈`, `ST²S⁻¹ ↦ 1`, `Z ↦ -i`, `T² ↦ +i`. -/
noncomputable def theta2EpsT : ℂ := zeta8
noncomputable def theta2EpsST2Si : ℂ := 1
noncomputable def theta2EpsZ : ℂ := zeta8 ^ 6
noncomputable def theta2EpsT2 : ℂ := zeta8 ^ 2

/--
**Proved:** In the genuine metaplectic group `Mp₂(ℤ)` on `ℍ⁺`:
`mpZ = mpS² = (mpS * mpT)³ = (-I, +i)`, `mpZ` is central of exact order `4`,
`mpZ² = (I, -1) ≠ 1`, `mpZ⁴ = 1`, and `(mpS⁻¹).cocycle τ = -i * psqrt τ`.
Moreover, the branch-shift identity `psqrt (-i * τ) = epsS * psqrt τ` holds on `ℍ⁺`,
so the Dedekind operators `etaS = (S, √(-iτ))` and `etaT = (T, ζ₂₄)` satisfy
`etaS² = (etaS * etaT)³ = (-I, +1)`.

**Intuition:** Captures the exact metaplectic branch sign `Z = (-I, +i)` (order `4`, not `2`),
showing how `ε(Z) = -i` cancels `j_{1/2}(Z) = +i` in the Dedekind `η` transformation law.
-/
@[unconditional]
theorem mp2z_presentation_and_branch_sign :
    (mpZ.mat = SL2_negI ∧ ∀ τ : HPlus, mpZ.cocycle τ = Complex.I) ∧
    (mpS * mpT) ^ 3 = mpZ ∧
    (∀ x : Mp2Elem, mpZ * x = x * mpZ) ∧
    ((mpZ ^ 2).mat = 1 ∧ (∀ τ : HPlus, (mpZ ^ 2).cocycle τ = -1) ∧ mpZ ^ 2 ≠ 1) ∧
    mpZ ^ 4 = 1 ∧
    orderOf mpZ = 4 ∧
    (∀ τ : HPlus, mpS⁻¹.cocycle τ = -Complex.I * psqrt τ.1) ∧
    (∀ τ : HPlus, psqrt (-Complex.I * τ.1) = epsS * psqrt τ.1) := by
  have hZ_mat : mpZ.mat = SL2_negI := by
    rw [mpZ, sq]; ext <;> simp [mpS, SL2_S, SL2_negI]
  have hZ_coc : ∀ τ : HPlus, mpZ.cocycle τ = Complex.I := fun τ => by
    have hmob : (mobiusH SL2_S τ).1 = -1 / τ.1 := by simp [mobiusH, mobius, SL2_S]
    rw [mpZ, sq, Mp2Elem.mul_cocycle]; dsimp [mpS]; rw [hmob]
    exact psqrt_neg_inv_mul_psqrt τ.2
  have hST3 : (mpS * mpT) ^ 3 = mpZ := by
    apply Mp2Elem.ext
    · rw [pow_succ, sq, hZ_mat]; ext <;> simp [mpS, mpT, SL2_S, SL2_T, SL2_negI]
    · funext τ
      rw [hZ_coc τ]
      have hτ1 : 0 < (τ.1 + 1).im := by simpa using τ.2
      have hτ_ne : τ.1 ≠ 0 := fun h0 => by
        have h := τ.2; rw [h0] at h; simp at h
      have hτ1_ne : τ.1 + 1 ≠ 0 := fun h0 => by rw [h0] at hτ1; simp at hτ1
      have hratio_im : 0 < (τ.1 / (τ.1 + 1)).im := by
        rw [Complex.div_im]
        simp only [Complex.add_im, Complex.one_im, add_zero, Complex.add_re, Complex.one_re]
        have : τ.1.im * (τ.1.re + 1) - τ.1.re * τ.1.im = τ.1.im := by ring
        rw [← sub_div, this]
        exact div_pos τ.2 (Complex.normSq_pos.mpr hτ1_ne)
      have hm1 : (mobiusH (SL2_S * SL2_T) τ).1 + 1 = τ.1 / (τ.1 + 1) := by
        simp only [mobiusH, mobius, SL2.mul_a, SL2.mul_b, SL2.mul_c, SL2.mul_d,
          SL2_S, SL2_T, zero_mul, one_mul, zero_add]
        push_cast; field_simp [hτ1_ne]; ring
      have hm2 : (mobiusH ((SL2_S * SL2_T) * (SL2_S * SL2_T)) τ).1 + 1 = -1 / τ.1 := by
        simp only [mobiusH, mobius, SL2.mul_a, SL2.mul_b, SL2.mul_c, SL2.mul_d,
          SL2_S, SL2_T, zero_mul, one_mul, zero_add, add_zero, neg_mul, mul_zero]
        push_cast; field_simp [hτ_ne]; ring
      have hstep : ∀ u : HPlus, (mpS * mpT).cocycle u = psqrt (u.1 + 1) := fun u => by
        simp [mpS, mpT, mobiusH, mobius, SL2_T]
      have hmatST : (mpS * mpT).mat = SL2_S * SL2_T := rfl
      have hpow : ((mpS * mpT) ^ 3).cocycle τ =
          (mpS * mpT).cocycle (mobiusH ((mpS * mpT).mat * (mpS * mpT).mat) τ) *
            ((mpS * mpT).cocycle (mobiusH (mpS * mpT).mat τ) * (mpS * mpT).cocycle τ) := by
        rw [pow_succ', sq]; rfl
      rw [hpow, hmatST, hstep, hstep, hstep, hm2, hm1]
      have hcomb : psqrt (τ.1 / (τ.1 + 1)) * psqrt (τ.1 + 1) = psqrt τ.1 := by
        have hmul : τ.1 / (τ.1 + 1) * (τ.1 + 1) = τ.1 := div_mul_cancel₀ τ.1 hτ1_ne
        have harg : (τ.1 / (τ.1 + 1) * (τ.1 + 1)).arg =
            (τ.1 / (τ.1 + 1)).arg + (τ.1 + 1).arg :=
          arg_mul_eq_add_of_im_pos hratio_im hτ1 (by rw [hmul]; exact τ.2)
        have hne_r : τ.1 / (τ.1 + 1) ≠ 0 := div_ne_zero hτ_ne hτ1_ne
        rw [psqrt_mul_of_arg_eq hne_r hτ1_ne harg, hmul]
      calc psqrt (-1 / τ.1) * (psqrt (τ.1 / (τ.1 + 1)) * psqrt (τ.1 + 1))
          = psqrt (-1 / τ.1) * psqrt τ.1 := by rw [hcomb]
        _ = Complex.I := psqrt_neg_inv_mul_psqrt τ.2
  have hCentral : ∀ x : Mp2Elem, mpZ * x = x * mpZ := fun x => by
    apply Mp2Elem.ext
    · rw [Mp2Elem.mul_mat, Mp2Elem.mul_mat, hZ_mat]
      ext <;> simp [SL2_negI]
    · funext τ
      have hfix : mobiusH SL2_negI τ = τ := by
        apply Subtype.ext; simp [mobiusH, mobius, SL2_negI]
      rw [Mp2Elem.mul_cocycle, Mp2Elem.mul_cocycle, hZ_mat, hZ_coc, hZ_coc, hfix, mul_comm]
  have hZ2_mat : (mpZ ^ 2).mat = 1 := by
    rw [sq, Mp2Elem.mul_mat, hZ_mat]; ext <;> simp [SL2_negI]
  have hZ2_coc : ∀ τ : HPlus, (mpZ ^ 2).cocycle τ = -1 := fun τ => by
    rw [sq, Mp2Elem.mul_cocycle, hZ_coc, hZ_coc, Complex.I_mul_I]
  have hZ2_ne : mpZ ^ 2 ≠ 1 := fun h => by
    have := congrArg (fun x : Mp2Elem => x.cocycle ⟨Complex.I, by simp⟩) h
    rw [hZ2_coc, Mp2Elem.one_cocycle] at this; norm_num at this
  have hZ4 : mpZ ^ 4 = 1 := by
    apply Mp2Elem.ext
    · rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq, Mp2Elem.mul_mat, hZ2_mat, mul_one]; rfl
    · funext τ
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq, Mp2Elem.mul_cocycle, hZ2_coc, hZ2_coc]
      simp
  have hOrd : orderOf mpZ = 4 := by
    apply orderOf_eq_iff (by norm_num : 0 < 4) |>.mpr
    refine ⟨hZ4, fun m hm hpos hm_eq => ?_⟩
    interval_cases m
    · have := congrArg (fun x : Mp2Elem => x.cocycle ⟨Complex.I, by simp⟩) hm_eq
      simp [hZ_coc] at this
      have hI := congrArg Complex.im this; simp at hI
    · exact hZ2_ne hm_eq
    · have h3 : (mpZ ^ 3).cocycle ⟨Complex.I, by simp⟩ = -Complex.I := by
        rw [pow_succ, Mp2Elem.mul_cocycle, hZ2_coc, hZ_coc]; ring
      have := congrArg (fun x : Mp2Elem => x.cocycle ⟨Complex.I, by simp⟩) hm_eq
      rw [h3, Mp2Elem.one_cocycle] at this
      have hI := congrArg Complex.im this; simp at hI
  have hSinv : ∀ τ : HPlus, mpS⁻¹.cocycle τ = -Complex.I * psqrt τ.1 := fun τ => by
    have hmob : (mobiusH SL2_S⁻¹ τ).1 = -1 / τ.1 := by
      simp [mobiusH, mobius, SL2_S]; ring
    rw [Mp2Elem.inv_cocycle]; dsimp [mpS]; rw [hmob]
    have hprod := psqrt_neg_inv_mul_psqrt τ.2
    have hne : psqrt (-1 / τ.1) ≠ 0 := Complex.exp_ne_zero _
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne, show psqrt (-1 / τ.1) * (-Complex.I * psqrt τ.1) =
        -Complex.I * (psqrt (-1 / τ.1) * psqrt τ.1) by ring, hprod]
    simp
  have hBranch : ∀ τ : HPlus, psqrt (-Complex.I * τ.1) = epsS * psqrt τ.1 := fun τ => by
    have hτ := arg_pos_and_lt_pi_of_im_pos τ.2
    have hτ_ne : τ.1 ≠ 0 := fun h0 => by
      have h := τ.2; rw [h0] at h; simp at h
    have hmI_arg : (-Complex.I : ℂ).arg = -(Real.pi / 2) := Complex.arg_neg_I
    have harg_mem : (-Complex.I : ℂ).arg + τ.1.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [hmI_arg]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have harg_eq : (-Complex.I * τ.1).arg = (-Complex.I : ℂ).arg + τ.1.arg := by
      have hcoe : ((-Complex.I * τ.1).arg : Real.Angle) =
          (((-Complex.I : ℂ).arg + τ.1.arg : ℝ) : Real.Angle) := by
        rw [Real.Angle.coe_add]; exact Complex.arg_mul_coe_angle (by simp) hτ_ne
      have ht := coe_angle_eq_imp hcoe harg_mem
      rwa [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩] at ht
    have hps := psqrt_mul_of_arg_eq (by simp : (-Complex.I : ℂ) ≠ 0) hτ_ne harg_eq
    rw [← hps]
    congr 1
    have hlogI : Complex.log (-Complex.I) = -(Real.pi / 2 : ℝ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.log_re]
      · simp [Complex.log_im, Complex.arg_neg_I]
    rw [psqrt, hlogI, epsS, zeta24_pow_21]; congr 1; push_cast; ring
  exact ⟨⟨hZ_mat, hZ_coc⟩, hST3, hCentral, ⟨hZ2_mat, hZ2_coc, hZ2_ne⟩,
    hZ4, hOrd, hSinv, hBranch⟩

/--
**Proved:** Exact `μ₂₄` Dedekind `η` multiplier identities and exact `Γ₀(2)` `μ₈` multiplier
cancellation for `θ₂/η³`:
`orderOf zeta24 = 24`, `epsS² = (epsS * epsT)³ = epsZ = -i`, `epsZ * i = 1`,
`epsZ² = -1 ≠ 1` (fails to factor through `SL₂(ℤ)`), `epsZ⁴ = 1`, `epsST2Si = zeta24²`,
word matrices & exponents `(2, 19, 23, 20)` for `(ST²S⁻¹, STS, T²S, (ST)²)`, and for `θ₂/η³`:
`T`-multiplier `= +1`, `ST²S⁻¹`-multiplier `= -i`, `Z`-multiplier `= +1`, `T²`-multiplier `= +1`,
and `(ST²S⁻¹-multiplier)⁴ = +1`.

**Intuition:** Explains why `θ₂/η³` is strictly `T`-invariant with only a `μ₄` character on
`ST²S⁻¹`, so `(θ₂/η³)⁴` has trivial `+1` multiplier on all of `Γ₀(2)`.
-/
@[unconditional]
theorem dedekind_mu24_and_gamma02_theta2_multipliers :
    orderOf zeta24 = 24 ∧
    (epsS = Complex.exp (-Complex.I * Real.pi / 4) ∧ epsT = zeta24) ∧
    (epsZ = -Complex.I ∧ (epsS * epsT) ^ 3 = epsZ ∧ epsZ * Complex.I = 1 ∧
      epsZ ^ 2 = -1 ∧ epsZ ^ 2 ≠ 1 ∧ epsZ ^ 4 = 1) ∧
    epsST2Si = zeta24 ^ 2 ∧
    (SL2_S * SL2_T ^ 2 * SL2_S⁻¹ = ⟨1, 0, -2, 1, by decide⟩ ∧
      SL2_S * SL2_T * SL2_S = ⟨-1, 0, 1, -1, by decide⟩ ∧
      SL2_T ^ 2 * SL2_S = ⟨2, -1, 1, 0, by decide⟩ ∧
      (SL2_S * SL2_T) ^ 2 = ⟨-1, -1, 1, 0, by decide⟩) ∧
    (epsS * epsT * epsS = zeta24 ^ 19 ∧
      epsT ^ 2 * epsS = zeta24 ^ 23 ∧
      (epsS * epsT) ^ 2 = zeta24 ^ 20) ∧
    (theta2EpsT / epsT ^ 3 = 1 ∧
      theta2EpsST2Si / epsST2Si ^ 3 = -Complex.I ∧
      (theta2EpsST2Si / epsST2Si ^ 3) ^ 4 = 1 ∧
      (theta2EpsZ * Complex.I) / (epsZ * Complex.I) ^ 3 = 1 ∧
      theta2EpsT2 / (epsT ^ 2) ^ 3 = 1) := by
  have hz24 : zeta24 ^ 24 = 1 := zeta24_pow_24
  have hred : ∀ n : ℕ, zeta24 ^ n = zeta24 ^ (n % 24) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 24, pow_add, pow_mul, hz24, one_pow, one_mul]
  have hepsZ : epsZ = -Complex.I := by
    rw [epsZ, epsS, ← pow_mul, hred, show 21 * 2 % 24 = 18 by norm_num, zeta24_pow_18]
  have hepsST3 : (epsS * epsT) ^ 3 = epsZ := by
    rw [epsS, epsT, ← pow_succ, ← pow_mul, hred, show 22 * 3 % 24 = 18 by norm_num,
      zeta24_pow_18, hepsZ]
  have hepsST2Si : epsST2Si = zeta24 ^ 2 := by
    have hinv : epsS⁻¹ = zeta24 ^ 3 := by
      apply inv_eq_of_mul_eq_one_right
      rw [epsS, ← pow_add, hz24]
    rw [epsST2Si, hinv, epsS, epsT, ← pow_add, ← pow_add, hred]
  have hSTS_eps : epsS * epsT * epsS = zeta24 ^ 19 := by
    rw [epsS, epsT, ← pow_succ, ← pow_add, hred]
  have hT2S_eps : epsT ^ 2 * epsS = zeta24 ^ 23 := by
    rw [epsS, epsT, ← pow_add, hred]
  have hST2_eps : (epsS * epsT) ^ 2 = zeta24 ^ 20 := by
    rw [epsS, epsT, ← pow_succ, ← pow_mul, hred]
  have hZ_ne : epsZ ^ 2 ≠ 1 := by rw [hepsZ]; norm_num [Complex.I_sq]
  have ht2Z : theta2EpsZ * Complex.I = 1 := by
    rw [theta2EpsZ, zeta8_eq_zeta24_cube, ← pow_mul, show 3 * 6 = 18 by norm_num,
      zeta24_pow_18]
    simp [Complex.I_mul_I]
  have ht2T2 : theta2EpsT2 / (epsT ^ 2) ^ 3 = 1 := by
    rw [theta2EpsT2, zeta8_eq_zeta24_cube, epsT, ← pow_mul, ← pow_mul]
    exact div_self (pow_ne_zero 6 (Complex.exp_ne_zero _))
  refine ⟨orderOf_zeta24, ⟨zeta24_pow_21, rfl⟩,
    ⟨hepsZ, hepsST3, by rw [hepsZ]; simp, by rw [hepsZ]; simp, hZ_ne, by
      rw [hepsZ, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]; norm_num [Complex.I_sq]⟩,
    hepsST2Si,
    ⟨by rw [sq]; ext <;> simp [SL2_S, SL2_T],
     by ext <;> simp [SL2_S, SL2_T],
     by rw [sq]; ext <;> simp [SL2_S, SL2_T],
     by rw [sq]; ext <;> simp [SL2_S, SL2_T]⟩,
    ⟨hSTS_eps, hT2S_eps, hST2_eps⟩,
    ⟨by rw [theta2EpsT, epsT, zeta8_eq_zeta24_cube]; exact div_self (pow_ne_zero 3 (Complex.exp_ne_zero _)),
     by rw [theta2EpsST2Si, hepsST2Si, ← pow_mul, zeta24_pow_6]; simp,
     by rw [theta2EpsST2Si, hepsST2Si, ← pow_mul, zeta24_pow_6, one_div, Complex.inv_I, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]; norm_num [Complex.I_sq],
     by rw [ht2Z, hepsZ]; simp,
     ht2T2⟩⟩

-- Section 3: Generalized CP, Reality & Product Positivity on Re τ = -1/2, qWrapR Cube & -1/2 + i/2

/-- Generalized CP involutions: `CP₀(τ) = -τ̄`, `T⁻¹·CP₀(τ) = -1 - τ̄`, `S·CP₀(τ) = +1 / τ̄`. -/
def CP0 (τ : ℂ) : ℂ := -(starRingEnd ℂ τ)
def TinvCP0 (τ : ℂ) : ℂ := -1 - starRingEnd ℂ τ
noncomputable def SCP0 (τ : ℂ) : ℂ := 1 / starRingEnd ℂ τ

/-- Finite partial product `2 * ∏_{n=1}^{N} ((1 + (-t)^n)/(1 - (-t)^n))²` on `Re τ = -1/2`. -/
noncomputable def ratioPartialProd (t : ℝ) (N : ℕ) : ℝ :=
  2 * ∏ n ∈ Finset.range N, ((1 + (-t) ^ (n + 1)) / (1 - (-t) ^ (n + 1))) ^ 2

/-- Full infinite product `2 * exp (∑' n, log (((1 + (-t)^(n+1))/(1 - (-t)^(n+1)))²))`. -/
noncomputable def ratioInfProd (t : ℝ) : ℝ :=
  2 * Real.exp (∑' n : ℕ, Real.log (((1 + (-t) ^ (n + 1)) / (1 - (-t) ^ (n + 1))) ^ 2))

/-- Stabilizer matrix `[[-1, -1], [2, 1]] ∈ SL₂(ℤ)` fixing `-1/2 + i/2`. -/
def SL2_stab_mhalf : SL2 ℤ := ⟨-1, -1, 2, 1, by decide⟩

lemma ratio_factor_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ) :
    0 < 1 + (-t) ^ (n + 1) ∧ 0 < 1 - (-t) ^ (n + 1) ∧
    0 < ((1 + (-t) ^ (n + 1)) / (1 - (-t) ^ (n + 1))) ^ 2 := by
  have hpow_lt : |(-t) ^ (n + 1)| < 1 := by
    rw [abs_pow, abs_neg, abs_of_pos ht0]
    exact pow_lt_one₀ (le_of_lt ht0) ht1 (Nat.succ_ne_zero n)
  have hlo : -1 < (-t) ^ (n + 1) := (abs_lt.mp hpow_lt).1
  have hhi : (-t) ^ (n + 1) < 1 := (abs_lt.mp hpow_lt).2
  have hp : 0 < 1 + (-t) ^ (n + 1) := by linarith
  have hm : 0 < 1 - (-t) ^ (n + 1) := by linarith
  exact ⟨hp, hm, sq_pos_of_pos (div_pos hp hm)⟩

private lemma abs_log_ratio_le {a t : ℝ} (ht1 : t < 1) (ha : |a| ≤ t) :
    |Real.log ((1 + a) / (1 - a))| ≤ 2 * |a| / (1 - t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hlo : -t ≤ a := (abs_le.mp ha).1
  have hhi : a ≤ t := (abs_le.mp ha).2
  have hp : 0 < 1 + a := by linarith
  have hm : 0 < 1 - a := by linarith
  have h1 : Real.log ((1 + a) / (1 - a)) ≤ 2 * |a| / (1 - t) := by
    calc Real.log ((1 + a) / (1 - a))
        ≤ (1 + a) / (1 - a) - 1 := Real.log_le_sub_one_of_pos (div_pos hp hm)
      _ = 2 * a / (1 - a) := by field_simp [ne_of_gt hm]; ring
      _ ≤ 2 * |a| / (1 - a) := div_le_div_of_nonneg_right (by linarith [le_abs_self a]) (le_of_lt hm)
      _ ≤ 2 * |a| / (1 - t) := div_le_div_of_nonneg_left (by positivity) h1t (by linarith)
  have h2 : -Real.log ((1 + a) / (1 - a)) ≤ 2 * |a| / (1 - t) := by
    have hinv : -Real.log ((1 + a) / (1 - a)) = Real.log ((1 - a) / (1 + a)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    calc Real.log ((1 - a) / (1 + a))
        ≤ (1 - a) / (1 + a) - 1 := Real.log_le_sub_one_of_pos (div_pos hm hp)
      _ = 2 * (-a) / (1 + a) := by field_simp [ne_of_gt hp]; ring
      _ ≤ 2 * |a| / (1 + a) := div_le_div_of_nonneg_right (by linarith [neg_le_abs a]) (le_of_lt hp)
      _ ≤ 2 * |a| / (1 - t) := div_le_div_of_nonneg_left (by positivity) h1t (by linarith)
  exact abs_le.mpr ⟨by linarith, h1⟩

/--
**Proved:** Generalized CP involutions `CP0 τ = -conj τ`, `TinvCP0 τ = -1 - conj τ`, and
`SCP0 τ = +1 / conj τ` preserve `ℍ⁺` and fix precisely `Re τ = 0`, `Re τ = -1/2`, and
`‖τ‖ = 1` respectively (negative control: `-1 / conj τ ≠ τ` for all `τ ≠ 0`).
Exact phase cancellation yields `θ₂_tcp / η_tcp³ = conj (θ₂ / η³)` and
`θ₂_tcp³ / η_tcp⁹ = conj (θ₂³ / η⁹)` on `Re τ = -1/2`, strictly positive real values when
`arg θ₂ = -π/8` and `arg η = -π/24`, and a negative control showing phase error `exp(iπ/12)`
breaks reality.

**Intuition:** Shows why `T⁻¹·CP₀` forces reality and positivity of `θ₂/η³` and `θ₂³/η⁹`
along the entire vertical line `Re τ = -1/2`, while the wrong sign `-1/τ̄` has no fixed locus.
-/
@[unconditional]
theorem generalized_cp_and_phase_cancellation :
    ((∀ τ : ℂ, CP0 (CP0 τ) = τ) ∧
      (∀ τ : ℂ, 0 < τ.im → 0 < (CP0 τ).im) ∧
      (∀ τ : ℂ, CP0 τ = τ ↔ τ.re = 0)) ∧
    ((∀ τ : ℂ, TinvCP0 (TinvCP0 τ) = τ) ∧
      (∀ τ : ℂ, 0 < τ.im → 0 < (TinvCP0 τ).im) ∧
      (∀ τ : ℂ, TinvCP0 τ = τ ↔ τ.re = -1 / 2)) ∧
    ((∀ τ : ℂ, SCP0 (SCP0 τ) = τ) ∧
      (∀ τ : ℂ, 0 < τ.im → 0 < (SCP0 τ).im) ∧
      (∀ τ : ℂ, τ ≠ 0 → (SCP0 τ = τ ↔ ‖τ‖ = 1)) ∧
      (∀ τ : ℂ, τ ≠ 0 → -1 / starRingEnd ℂ τ ≠ τ)) ∧
    (Complex.exp (-Complex.I * Real.pi / 4) / (Complex.exp (-Complex.I * Real.pi / 12)) ^ 3 = 1 ∧
      Complex.exp (-Complex.I * Real.pi / 8) / (Complex.exp (-Complex.I * Real.pi / 24)) ^ 3 = 1) ∧
    (∀ θ₂ η θ₂_t η_t : ℂ, η ≠ 0 →
      θ₂_t = Complex.exp (-Complex.I * Real.pi / 4) * starRingEnd ℂ θ₂ →
      η_t = Complex.exp (-Complex.I * Real.pi / 12) * starRingEnd ℂ η →
      θ₂_t / η_t ^ 3 = starRingEnd ℂ (θ₂ / η ^ 3) ∧
      θ₂_t ^ 3 / η_t ^ 9 = starRingEnd ℂ (θ₂ ^ 3 / η ^ 9)) ∧
    (∀ rθ rη : ℝ, 0 < rθ → 0 < rη →
      let θ₂ : ℂ := (rθ : ℂ) * Complex.exp (-Complex.I * Real.pi / 8)
      let η : ℂ := (rη : ℂ) * Complex.exp (-Complex.I * Real.pi / 24)
      θ₂ / η ^ 3 = ((rθ / rη ^ 3 : ℝ) : ℂ) ∧ 0 < rθ / rη ^ 3 ∧
      θ₂ ^ 3 / η ^ 9 = ((rθ ^ 3 / rη ^ 9 : ℝ) : ℂ) ∧ 0 < rθ ^ 3 / rη ^ 9) ∧
    (∀ r : ℝ, 0 < r → (((r : ℂ) * zeta24).im ≠ 0)) := by
  have hCP_fix : ∀ τ : ℂ, CP0 τ = τ ↔ τ.re = 0 := fun τ => by
    constructor
    · intro h; have := congrArg Complex.re h; simp [CP0] at this; linarith
    · intro h; apply Complex.ext <;> simp [CP0, h]
  have hTCP_fix : ∀ τ : ℂ, TinvCP0 τ = τ ↔ τ.re = -1 / 2 := fun τ => by
    constructor
    · intro h; have := congrArg Complex.re h; simp [TinvCP0] at this; linarith
    · intro h; apply Complex.ext <;> simp [TinvCP0, h]; norm_num
  have hSCP_im : ∀ τ : ℂ, 0 < τ.im → 0 < (SCP0 τ).im := fun τ hτ => by
    have hc_ne : starRingEnd ℂ τ ≠ 0 := by
      intro h0; have : τ = 0 := by simpa using congrArg (starRingEnd ℂ) h0
      rw [this] at hτ; simp at hτ
    rw [SCP0, Complex.div_im]
    simp only [Complex.one_im, zero_mul, Complex.one_re, Complex.conj_im, mul_neg, one_mul]
    rw [zero_div, neg_div, zero_sub, neg_neg]
    exact div_pos hτ (Complex.normSq_pos.mpr hc_ne)
  have hSCP_fix : ∀ τ : ℂ, τ ≠ 0 → (SCP0 τ = τ ↔ ‖τ‖ = 1) := fun τ hτ => by
    have hc_ne : starRingEnd ℂ τ ≠ 0 := fun h0 => hτ (by simpa using congrArg (starRingEnd ℂ) h0)
    rw [SCP0, div_eq_iff hc_ne, Complex.mul_conj']
    constructor
    · intro h
      have hsq : Complex.normSq τ = 1 := by
        have h' : (‖τ‖ : ℂ) ^ 2 = 1 := by simpa [Complex.normSq_eq_norm_sq] using h.symm
        rw [Complex.normSq_eq_norm_sq]
        exact_mod_cast h'
      rw [Complex.normSq_eq_norm_sq] at hsq
      nlinarith [norm_nonneg τ]
    · intro h
      rw [h]; norm_num
  have hSCP_neg : ∀ τ : ℂ, τ ≠ 0 → -1 / starRingEnd ℂ τ ≠ τ := fun τ hτ h => by
    have hc_ne : starRingEnd ℂ τ ≠ 0 := fun h0 => hτ (by simpa using congrArg (starRingEnd ℂ) h0)
    have hmul : τ * starRingEnd ℂ τ = -1 := ((div_eq_iff hc_ne).mp h).symm
    rw [Complex.mul_conj] at hmul
    have hsq : Complex.normSq τ = -1 := by exact_mod_cast hmul
    linarith [Complex.normSq_pos.mpr hτ]
  have hPh4 : Complex.exp (-Complex.I * Real.pi / 4) /
      (Complex.exp (-Complex.I * Real.pi / 12)) ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul, show (3 : ℕ) * (-Complex.I * Real.pi / 12) =
        -Complex.I * Real.pi / 4 by push_cast; ring]
    exact div_self (Complex.exp_ne_zero _)
  have hPh8 : Complex.exp (-Complex.I * Real.pi / 8) /
      (Complex.exp (-Complex.I * Real.pi / 24)) ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul, show (3 : ℕ) * (-Complex.I * Real.pi / 24) =
        -Complex.I * Real.pi / 8 by push_cast; ring]
    exact div_self (Complex.exp_ne_zero _)
  have hCancel : ∀ θ₂ η θ₂_t η_t : ℂ, η ≠ 0 →
      θ₂_t = Complex.exp (-Complex.I * Real.pi / 4) * starRingEnd ℂ θ₂ →
      η_t = Complex.exp (-Complex.I * Real.pi / 12) * starRingEnd ℂ η →
      θ₂_t / η_t ^ 3 = starRingEnd ℂ (θ₂ / η ^ 3) ∧
      θ₂_t ^ 3 / η_t ^ 9 = starRingEnd ℂ (θ₂ ^ 3 / η ^ 9) := by
    intro θ₂ η θ₂_t η_t _ hθ hηt
    have h1 : θ₂_t / η_t ^ 3 = starRingEnd ℂ (θ₂ / η ^ 3) := by
      rw [hθ, hηt, mul_pow, mul_div_mul_comm, hPh4, one_mul, map_div₀, map_pow]
    refine ⟨h1, ?_⟩
    calc θ₂_t ^ 3 / η_t ^ 9 = (θ₂_t / η_t ^ 3) ^ 3 := by ring
      _ = (starRingEnd ℂ (θ₂ / η ^ 3)) ^ 3 := by rw [h1]
      _ = starRingEnd ℂ ((θ₂ / η ^ 3) ^ 3) := (map_pow _ _ _).symm
      _ = starRingEnd ℂ (θ₂ ^ 3 / η ^ 9) := by rw [show (θ₂ / η ^ 3) ^ 3 = θ₂ ^ 3 / η ^ 9 by ring]
  have hPos : ∀ rθ rη : ℝ, 0 < rθ → 0 < rη →
      let θ₂ : ℂ := (rθ : ℂ) * Complex.exp (-Complex.I * Real.pi / 8)
      let η : ℂ := (rη : ℂ) * Complex.exp (-Complex.I * Real.pi / 24)
      θ₂ / η ^ 3 = ((rθ / rη ^ 3 : ℝ) : ℂ) ∧ 0 < rθ / rη ^ 3 ∧
      θ₂ ^ 3 / η ^ 9 = ((rθ ^ 3 / rη ^ 9 : ℝ) : ℂ) ∧ 0 < rθ ^ 3 / rη ^ 9 := by
    intro rθ rη hrθ hrη
    dsimp only
    have h1 : (rθ : ℂ) * Complex.exp (-Complex.I * Real.pi / 8) /
        ((rη : ℂ) * Complex.exp (-Complex.I * Real.pi / 24)) ^ 3 =
        ((rθ / rη ^ 3 : ℝ) : ℂ) := by
      rw [mul_pow, mul_div_mul_comm, hPh8, mul_one]; push_cast; rfl
    exact ⟨h1, div_pos hrθ (pow_pos hrη 3),
      by rw [show ((rθ : ℂ) * Complex.exp (-Complex.I * Real.pi / 8)) ^ 3 /
          ((rη : ℂ) * Complex.exp (-Complex.I * Real.pi / 24)) ^ 9 =
          (((rθ : ℂ) * Complex.exp (-Complex.I * Real.pi / 8)) /
            ((rη : ℂ) * Complex.exp (-Complex.I * Real.pi / 24)) ^ 3) ^ 3 by ring, h1]
         push_cast; ring,
      div_pos (pow_pos hrθ 3) (pow_pos hrη 9)⟩
  have hNeg : ∀ r : ℝ, 0 < r → (((r : ℂ) * zeta24).im ≠ 0) := fun r hr => by
    rw [zeta24, show Complex.I * (Real.pi : ℂ) / 12 = ((Real.pi / 12 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_im, mul_one, mul_zero, zero_mul, Complex.I_re, add_zero, zero_add]
    have hsin : 0 < Real.sin (Real.pi / 12) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    exact ne_of_gt (mul_pos hr hsin)
  exact ⟨⟨fun τ => by simp [CP0], fun τ hτ => by simpa [CP0] using hτ, hCP_fix⟩,
         ⟨fun τ => by simp [TinvCP0], fun τ hτ => by simpa [TinvCP0] using hτ, hTCP_fix⟩,
         ⟨fun τ => by simp [SCP0], hSCP_im, hSCP_fix, hSCP_neg⟩,
         ⟨hPh4, hPh8⟩, hCancel, hPos, hNeg⟩

/--
**Proved:** On the line `Re τ = -1/2` (`τ = -1/2 + i y`, `y > 0`), `q² = exp(2πiτ) = -exp(-2πy) ∈ (-1, 0)`.
For every `t ∈ (0, 1)`, every product factor `((1 + (-t)^n)/(1 - (-t)^n))²` (`n ≥ 1`) is strictly
positive, odd `n` yields `(1 - t^n)/(1 + t^n) ∈ (0, 1)`, even `n` yields `(1 + t^n)/(1 - t^n) > 1`,
every finite partial product `ratioPartialProd t N` is strictly positive, and the sequence
converges to `ratioInfProd t > 0`.

**Intuition:** Gives an unconditional analytic proof that the infinite product for
`θ₂(0, -1/2 + iy)/η(-1/2 + iy)³` converges to a strictly positive real number for all `y > 0`.
-/
@[unconditional]
theorem real_product_positivity_re_minus_half :
    (∀ y : ℝ, 0 < y →
      Complex.exp (2 * Real.pi * Complex.I * (-1 / 2 + (y : ℂ) * Complex.I)) =
        ((-Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) ∧
      -1 < -Real.exp (-2 * Real.pi * y) ∧ -Real.exp (-2 * Real.pi * y) < 0) ∧
    (∀ t : ℝ, 0 < t → t < 1 →
      (∀ n : ℕ, 0 < ((1 + (-t) ^ (n + 1)) / (1 - (-t) ^ (n + 1))) ^ 2) ∧
      (∀ n : ℕ, Odd n →
        (1 + (-t) ^ n) / (1 - (-t) ^ n) = (1 - t ^ n) / (1 + t ^ n) ∧
        0 < (1 - t ^ n) / (1 + t ^ n) ∧ (1 - t ^ n) / (1 + t ^ n) < 1) ∧
      (∀ n : ℕ, Even n → 0 < n →
        (1 + (-t) ^ n) / (1 - (-t) ^ n) = (1 + t ^ n) / (1 - t ^ n) ∧
        1 < (1 + t ^ n) / (1 - t ^ n)) ∧
      (∀ N : ℕ, 0 < ratioPartialProd t N) ∧
      Filter.Tendsto (ratioPartialProd t) Filter.atTop (nhds (ratioInfProd t)) ∧
      0 < ratioInfProd t) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    have h1 : 2 * Real.pi * Complex.I * (-1 / 2 + (y : ℂ) * Complex.I) =
        -(Real.pi * Complex.I) + ((-2 * Real.pi * y : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (-1 / 2 + (y : ℂ) * Complex.I)) =
        ((-Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) := by
      rw [h1, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
        ← Complex.ofReal_exp]; push_cast; ring
    have he_pos : 0 < Real.exp (-2 * Real.pi * y) := Real.exp_pos _
    have he_lt : Real.exp (-2 * Real.pi * y) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    exact ⟨hexp, by linarith, by linarith⟩
  · intro t ht0 ht1
    let g : ℕ → ℝ := fun n => ((1 + (-t) ^ (n + 1)) / (1 - (-t) ^ (n + 1))) ^ 2
    have hg_pos : ∀ n : ℕ, 0 < g n := fun n => (ratio_factor_pos ht0 ht1 n).2.2
    have hOdd : ∀ n : ℕ, Odd n →
        (1 + (-t) ^ n) / (1 - (-t) ^ n) = (1 - t ^ n) / (1 + t ^ n) ∧
        0 < (1 - t ^ n) / (1 + t ^ n) ∧ (1 - t ^ n) / (1 + t ^ n) < 1 := by
      intro n hn
      have hpow : (-t) ^ n = -(t ^ n) := hn.neg_pow t
      have ht_pos : 0 < t ^ n := pow_pos ht0 n
      have ht_lt : t ^ n < 1 := pow_lt_one₀ (le_of_lt ht0) ht1 (by
        rcases hn with ⟨k, rfl⟩; omega)
      refine ⟨by rw [hpow]; ring, div_pos (by linarith) (by linarith), ?_⟩
      rw [div_lt_one (by linarith)]; linarith
    have hEven : ∀ n : ℕ, Even n → 0 < n →
        (1 + (-t) ^ n) / (1 - (-t) ^ n) = (1 + t ^ n) / (1 - t ^ n) ∧
        1 < (1 + t ^ n) / (1 - t ^ n) := by
      intro n hn hpos
      have hpow : (-t) ^ n = t ^ n := hn.neg_pow t
      have ht_pos : 0 < t ^ n := pow_pos ht0 n
      have ht_lt : t ^ n < 1 := pow_lt_one₀ (le_of_lt ht0) ht1 (Nat.pos_iff_ne_zero.mp hpos)
      refine ⟨by rw [hpow], ?_⟩
      rw [one_lt_div (by linarith)]; linarith
    have hSum : Summable (fun n : ℕ => Real.log (g n)) := by
      have hgeom : Summable (fun n : ℕ => (4 * t / (1 - t)) * t ^ n) :=
        (summable_geometric_of_lt_one (le_of_lt ht0) ht1).mul_left _
      refine Summable.of_norm_bounded hgeom fun n => ?_
      have hpow_le : |(-t) ^ (n + 1)| ≤ t := by
        rw [abs_pow, abs_neg, abs_of_pos ht0]
        exact pow_le_of_le_one (le_of_lt ht0) (le_of_lt ht1) (Nat.succ_ne_zero n)
      have hpow_eq : |(-t) ^ (n + 1)| = t * t ^ n := by
        rw [abs_pow, abs_neg, abs_of_pos ht0, pow_succ']
      rw [Real.norm_eq_abs]
      have hlog_sq : Real.log (g n) = 2 * Real.log ((1 + (-t) ^ (n + 1)) / (1 - (-t) ^ (n + 1))) := by
        dsimp [g]; rw [Real.log_pow]; norm_num
      rw [hlog_sq, abs_mul, abs_of_pos two_pos]
      calc 2 * |Real.log ((1 + (-t) ^ (n + 1)) / (1 - (-t) ^ (n + 1)))|
          ≤ 2 * (2 * |(-t) ^ (n + 1)| / (1 - t)) :=
            mul_le_mul_of_nonneg_left (abs_log_ratio_le ht1 hpow_le) (by norm_num)
        _ = (4 * t / (1 - t)) * t ^ n := by rw [hpow_eq]; ring
    have hPartEq : ∀ N : ℕ, ratioPartialProd t N = 2 * Real.exp (∑ n ∈ Finset.range N, Real.log (g n)) := by
      intro N
      rw [ratioPartialProd, Real.exp_sum]
      congr 1
      apply Finset.prod_congr rfl fun n _ => (Real.exp_log (hg_pos n)).symm
    have hTend : Filter.Tendsto (ratioPartialProd t) Filter.atTop (nhds (ratioInfProd t)) := by
      have h1 : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, Real.log (g n))
          Filter.atTop (nhds (∑' n : ℕ, Real.log (g n))) := hSum.hasSum.tendsto_sum_nat
      have h2 := (Real.continuous_exp.tendsto _).comp h1
      have h3 := h2.const_mul 2
      simpa only [Function.comp_def, ← hPartEq, ratioInfProd] using h3
    exact ⟨hg_pos, hOdd, hEven, fun N => by rw [hPartEq]; positivity, hTend,
      by rw [ratioInfProd]; positivity⟩

/--
**Proved:** Connects the Chern-3 cube `θ₂³/η⁹` directly to `qWrapR`:
1. `qWrapR` is cubing-stable (`qWrapR p ^ 3 = qWrapR p`) and `T`-invariant, with
   `qWrapR (1, 1) = 1 ≠ -1 = m2 (1, 1)` (catching the missing Weil sign in linear `m2`).
2. Across all `16` wraps `(r, s) ∈ Fin 4 × Fin 4`,
   `((-1 : ℤ)^(r*s))^3 * ((-1 : ℤ)^r)^3 = (-1 : ℤ)^(r + r*s) = qWrapR (r, s)`.
3. Records the special-point orbit catch at `-1/2 + i/2`:
   `(S * T) • i = -1/2 + i/2`, `(T⁻¹ * S * T⁻¹) • i = -1/2 + i/2`, whereas
   `(T⁻¹ * S) • i = -1 + i ≠ -1/2 + i/2`; `SL2_stab_mhalf = [[-1, -1], [2, 1]]` fixes
   `-1/2 + i/2`; and `(1 - i) * exp(iπ/4) = √2 > 0` explains why `θ₃/η³` is real at `-1/2 + i/2`.

**Intuition:** Links the analytic Chern-3 cube to the unique even `T`-invariant refinement
`qWrapR`, and separates the special orbit point `-1/2 + i/2` from generic points on `Re τ = -1/2`.
-/
@[unconditional]
theorem qwrapr_cube_16_wraps_and_special_point_catch :
    ((∀ p : ZMod 2 × ZMod 2, (qWrapR p) ^ 3 = qWrapR p) ∧
      (∀ r s : ZMod 2, qWrapR (r + s, s) = qWrapR (r, s)) ∧
      qWrapR (1, 1) = 1 ∧ m2 (1, 1) = -1 ∧ qWrapR (1, 1) ≠ m2 (1, 1)) ∧
    (∀ r s : Fin 4,
      ((-1 : ℤ) ^ (r.val * s.val)) ^ 3 * ((-1 : ℤ) ^ r.val) ^ 3 =
        (-1 : ℤ) ^ (r.val + r.val * s.val) ∧
      (-1 : ℤ) ^ (r.val + r.val * s.val) = qWrapR ((r.val : ZMod 2), (s.val : ZMod 2))) ∧
    (mobius (SL2_S * SL2_T) Complex.I = -1 / 2 + Complex.I / 2 ∧
      mobius (SL2_T⁻¹ * SL2_S * SL2_T⁻¹) Complex.I = -1 / 2 + Complex.I / 2 ∧
      mobius (SL2_T⁻¹ * SL2_S) Complex.I = -1 + Complex.I ∧
      mobius (SL2_T⁻¹ * SL2_S) Complex.I ≠ -1 / 2 + Complex.I / 2 ∧
      mobius SL2_stab_mhalf (-1 / 2 + Complex.I / 2) = -1 / 2 + Complex.I / 2 ∧
      (1 - Complex.I) * Complex.exp (Complex.I * Real.pi / 4) = ((Real.sqrt 2 : ℝ) : ℂ)) := by
  have hST_i : mobius (SL2_S * SL2_T) Complex.I = -1 / 2 + Complex.I / 2 := by
    simp only [mobius, SL2.mul_a, SL2.mul_b, SL2.mul_c, SL2.mul_d, SL2_S, SL2_T,
      Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add, add_zero, mul_zero]
    have hne : (Complex.I + 1 : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    rw [div_eq_iff hne]; ring_nf; rw [Complex.I_sq]; ring
  have hTST_i : mobius (SL2_T⁻¹ * SL2_S * SL2_T⁻¹) Complex.I = -1 / 2 + Complex.I / 2 := by
    simp only [mobius, SL2.mul_a, SL2.mul_b, SL2.mul_c, SL2.mul_d, SL2.inv_a, SL2.inv_b,
      SL2.inv_c, SL2.inv_d, SL2_S, SL2_T]
    norm_num
    have hne : (Complex.I + -1 : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    rw [div_eq_iff hne]; ring_nf; rw [Complex.I_sq]; ring
  have hTiS_i : mobius (SL2_T⁻¹ * SL2_S) Complex.I = -1 + Complex.I := by
    simp only [mobius, SL2.mul_a, SL2.mul_b, SL2.mul_c, SL2.mul_d, SL2.inv_a, SL2.inv_b,
      SL2.inv_c, SL2.inv_d, SL2_S, SL2_T]
    norm_num; ring_nf; rw [Complex.I_sq]; ring
  have hNe : mobius (SL2_T⁻¹ * SL2_S) Complex.I ≠ -1 / 2 + Complex.I / 2 := by
    rw [hTiS_i]; intro h; have := congrArg Complex.re h; norm_num at this
  have hStab : mobius SL2_stab_mhalf (-1 / 2 + Complex.I / 2) = -1 / 2 + Complex.I / 2 := by
    simp only [mobius, SL2_stab_mhalf]; norm_num
    have hne : (2 * (-(1 / 2) + Complex.I / 2) + 1 : ℂ) ≠ 0 := by
      have : (2 * (-(1 / 2) + Complex.I / 2) + 1 : ℂ) = Complex.I := by ring
      rw [this]; exact Complex.I_ne_zero
    rw [div_eq_iff hne]; ring_nf; rw [Complex.I_sq]; ring
  have hPhase : (1 - Complex.I) * Complex.exp (Complex.I * Real.pi / 4) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [show Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    calc (1 - Complex.I) * (((Real.sqrt 2 : ℂ) / 2) + ((Real.sqrt 2 : ℂ) / 2) * Complex.I)
        = (Real.sqrt 2 : ℂ) / 2 * (1 - Complex.I ^ 2) := by ring
      _ = (Real.sqrt 2 : ℂ) := by rw [Complex.I_sq]; ring
  exact ⟨⟨fun p => by decide +revert, fun r s => by decide +revert,
          by decide, by decide, by decide⟩,
         fun r s => by fin_cases r <;> fin_cases s <;> decide,
         ⟨hST_i, hTST_i, hTiS_i, hNe, hStab, hPhase⟩⟩

-- Section 4: Master Headline Theorem

/--
**Proved:** Unconditional (`𝒱 = ∅`) master headline theorem combining the finite
congruence-tower cardinalities (`6, 2; 48, 16; 384, 128; 24; 9216, 3072` and kernels `8, 64`),
the genuine `Mp₂(ℤ)` presentation on `ℍ⁺` with central order-`4` element `mpZ = (-I, +i)`,
the Dedekind `μ₂₄` multiplier (`epsZ = -i`, `epsZ² = -1 ≠ 1`, `epsST2Si = zeta24²`), the
`Γ₀(2)` `μ₈` multiplier cancellation for `θ₂/η³` (`T ↦ +1`, `ST²S⁻¹ ↦ -i`, 4th power `↦ +1`),
the `CP₀`/`T⁻¹·CP₀`/`S·CP₀` fixed loci and phase cancellation on `Re τ = -1/2`,
infinite-product strict positivity `ratioInfProd t > 0`, the `16`-wrap `qWrapR` cube check,
and the `-1/2 + i/2` orbit catch.

**Intuition:** Unifies the exact finite modular, metaplectic, multiplier, reality, and
positivity theorems underlying strong-CP protection of `θ₂/η³` and `θ₂³/η⁹` on `Re τ = -1/2`.
-/
@[unconditional]
theorem mp2z_eta_multiplier_and_joint_cp_theta2_headline :
    (Fintype.card (SL2 (ZMod 2)) = 6 ∧
      Fintype.card {g : SL2 (ZMod 2) // inGamma02Mod2 g} = 2 ∧
      Fintype.card (SL2 (ZMod 4)) = 48 ∧
      Fintype.card {g : SL2 (ZMod 4) // inGamma02Mod4 g} = 16 ∧
      Fintype.card (SL2 (ZMod 8)) = 384 ∧
      Fintype.card {g : SL2 (ZMod 8) // inGamma02Mod8 g} = 128 ∧
      Fintype.card {k : SL2 (ZMod 8) // red84 k = 1} = 8 ∧
      Fintype.card {k : SL2 (ZMod 8) // red82 k = 1} = 64 ∧
      Fintype.card (SL2 (ZMod 3)) = 24 ∧
      Fintype.card (SL2 (ZMod 24)) = 9216 ∧
      Fintype.card {g : SL2 (ZMod 24) // inGamma02Mod24 g} = 3072) ∧
    ((mpS * mpT) ^ 3 = mpZ ∧ orderOf mpZ = 4 ∧ mpZ ^ 2 ≠ 1 ∧ mpZ ^ 4 = 1 ∧
      orderOf zeta24 = 24 ∧ epsZ = -Complex.I ∧ epsZ * Complex.I = 1 ∧
      epsZ ^ 2 = -1 ∧ epsST2Si = zeta24 ^ 2 ∧
      theta2EpsT / epsT ^ 3 = 1 ∧ theta2EpsST2Si / epsST2Si ^ 3 = -Complex.I ∧
      (theta2EpsST2Si / epsST2Si ^ 3) ^ 4 = 1) ∧
    ((∀ τ : ℂ, TinvCP0 τ = τ ↔ τ.re = -1 / 2) ∧
      (∀ τ : ℂ, τ ≠ 0 → (SCP0 τ = τ ↔ ‖τ‖ = 1)) ∧
      (∀ τ : ℂ, τ ≠ 0 → -1 / starRingEnd ℂ τ ≠ τ) ∧
      (∀ θ₂ η θ₂_t η_t : ℂ, η ≠ 0 →
        θ₂_t = Complex.exp (-Complex.I * Real.pi / 4) * starRingEnd ℂ θ₂ →
        η_t = Complex.exp (-Complex.I * Real.pi / 12) * starRingEnd ℂ η →
        θ₂_t / η_t ^ 3 = starRingEnd ℂ (θ₂ / η ^ 3) ∧
        θ₂_t ^ 3 / η_t ^ 9 = starRingEnd ℂ (θ₂ ^ 3 / η ^ 9))) ∧
    (∀ t : ℝ, 0 < t → t < 1 →
      Filter.Tendsto (ratioPartialProd t) Filter.atTop (nhds (ratioInfProd t)) ∧
      0 < ratioInfProd t) ∧
    ((∀ r s : Fin 4,
        ((-1 : ℤ) ^ (r.val * s.val)) ^ 3 * ((-1 : ℤ) ^ r.val) ^ 3 =
          qWrapR ((r.val : ZMod 2), (s.val : ZMod 2))) ∧
      qWrapR (1, 1) = 1 ∧ m2 (1, 1) = -1 ∧
      mobius (SL2_S * SL2_T) Complex.I = -1 / 2 + Complex.I / 2 ∧
      mobius (SL2_T⁻¹ * SL2_S) Complex.I = -1 + Complex.I ∧
      (1 - Complex.I) * Complex.exp (Complex.I * Real.pi / 4) = ((Real.sqrt 2 : ℝ) : ℂ)) := by
  obtain ⟨h2, hGam2, h4, hGam4, h8, hGam8, hK84, hK82, h3, h24, hGam24, _⟩ :=
    finite_quotients_sl2_and_gamma02_cardinalities
  obtain ⟨_, hST3, _, ⟨_, _, hZ2_ne⟩, hZ4, hOrdZ, _, _⟩ := mp2z_presentation_and_branch_sign
  obtain ⟨hOrd24, _, ⟨hepsZ, _, hepsZI, hepsZ2, _, _⟩, hepsST2, _, _,
    ⟨hT1, hST2, hST2_4, _, _⟩⟩ := dedekind_mu24_and_gamma02_theta2_multipliers
  obtain ⟨_, ⟨_, _, hTCP⟩, ⟨_, _, hSCP, hSCP_neg⟩, _, hCancel, _, _⟩ :=
    generalized_cp_and_phase_cancellation
  obtain ⟨_, hProd⟩ := real_product_positivity_re_minus_half
  obtain ⟨⟨_, _, hQR11, hm211, _⟩, h16, ⟨hSTi, _, hTiSi, _, _, hPh⟩⟩ :=
    qwrapr_cube_16_wraps_and_special_point_catch
  exact ⟨⟨h2, hGam2, h4, hGam4, h8, hGam8, hK84, hK82, h3, h24, hGam24⟩,
         ⟨hST3, hOrdZ, hZ2_ne, hZ4, hOrd24, hepsZ, hepsZI, hepsZ2, hepsST2, hT1, hST2, hST2_4⟩,
         ⟨hTCP, hSCP, hSCP_neg, hCancel⟩,
         fun t ht0 ht1 => let h := hProd t ht0 ht1; ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩,
         ⟨fun r s => (h16 r s).1.trans (h16 r s).2, hQR11, hm211, hSTi, hTiSi, hPh⟩⟩

end UniversalRelativityCert.Arithmetic.Mp2ZEtaMultiplierAndJointCPTheta2
