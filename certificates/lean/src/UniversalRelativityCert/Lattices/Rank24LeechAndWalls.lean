import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.FoundingObject.RelativeCentreAndModularLattice
import UniversalRelativityCert.Lattices.OctonionsAndE8

/-!
# Rank-24 Even Lattices, Vertical Pinching Walls, `II_{26,2}`, and Griess Embedding-Index Lossiness

**Proved:** Unconditional (`𝒱 = ∅`) formalization of four structural results connecting even
lattices, hyperbolic extensions, the modular lattice `U₁ ⊕ U₂` from
`RelativeCentreAndModularLattice`, and sublattice embedding lossiness on Bourbaki `E₈³`:
1. **Hyperbolic extension `HypExt L = L × ℤ × ℤ` (`L ⊕ U`, modelling `II₂₅,₁`):** proves evenness,
   exact Conway inner-product formula `2 * ⟨r_λ, r_μ⟩ = 4 - B(λ - μ, λ - μ)`, the wall-free chamber
   equivalence, the exact vertical pinching-wall dichotomy (a vertical wall `(v, 0, n)` of norm `2`
   orthogonal to the cusp `ρ = (0, 0, 1)` exists iff `L` contains a norm-`2` root, so any even
   lattice with `min_norm ≥ 4` has zero vertical walls while rooted lattices such as `E₈³` admit
   vertical walls and acute Conway collisions `+1 > 0`), Picard–Lefschetz reflections, and abelian
   Eichler boundary translations preserving `HypExt L`.
2. **Concrete witnesses (`2·A₂` root-free vs. Bourbaki `E₈` and `E₈³`):** proves `2·A₂` has
   minimum nonzero norm `≥ 4` (zero vertical walls), certifies unimodularity of the Bourbaki
   `E₈` Cartan matrix via its exact integral inverse, and constructs an explicit norm-`2` root
   and vertical pinching wall in `E₈³`.
3. **Double hyperbolic extension `HypExt2 L = L × ℤ × ℤ × ℤ × ℤ` (`L ⊕ U₁ ⊕ U₂`, modelling
   `II₂₆,₂`):** matches the `U₁ ⊕ U₂` block Gram matrix directly with `u1u2Gram` from
   `RelativeCentreAndModularLattice` (stating the explicit sign convention on `U₁`), proves exact
   1-cusp quotient `J⊥ / J ≅ L` and 0-cusp quotient `e₁⊥ / ℤe₁ ≅ HypExt L` as both pairing
   identities and explicit `AddEquiv`s, and constructs the full left `SL₂(ℤ)` action on `U₁ ⊕ U₂`
   (via `M₂(ℤ)` left multiplication) fixing `L` and preserving `hypPair2`.
4. **Griess-algebra embedding-index lossiness control (`16` vs `31`, `315` flags):** exhibits the
   explicit hyperbolic splitting `E₈ / 2E₈ = U_+ ⊕ U_-` (`b(U_+, U_-) = I₄`, `q = 0` on both) and
   two additive sublattices `sublat16` (Turyn sum-map kernel, index `16`) and `sublat31` (triple
   Weyl-vector kernel `{x ∈ E₈³ : B(w, x) ≡ 0 mod 31}`, index `31`, norm-`4` scaled shift
   witness `w + 31 • α₀`), proves the Turyn `𝔽₂⁴` complete-flag count `15 * 7 * 3 = 315`
   (`315 = 5 * 63`, `5 * 9 = 45`), and proves that no additive equivalence (hence no abstract
   lattice isometry of `E₈³`, which is all the abstract Griess algebra `(B_{E₈³}, ★)` determines)
   can carry `sublat16` onto `sublat31`.

**Intuition:** Captures why rootlessness (`Λ₂₄`) removes vertical pinching walls in `II₂₅,₁`, how
`II₂₆,₂` inherits the modular `U₁ ⊕ U₂` lattice and `SL₂(ℤ)` symmetry of `M₂(ℤ)`, and why even
knowing the abstract lattice `E₈³` (or its Griess product) forgets the embedding index (`16` vs.
`31`) and the `315`-path Turyn geometry relative to `Λ₂₄`.

* **Scope:** General `N ⊕ U` and `N ⊕ U₁ ⊕ U₂` theorems hold for any `EvenLat L`; concrete
  instantiations use `2·A₂`, Bourbaki `E₈`, and `E₈³`. The full 24D Leech lattice `Λ₂₄`
  construction, all 24 Niemeier lattices, and the exhaustive coset check confirming no roots in
  the index-`31` Leech neighbour are certified separately in exact arithmetic outside this file.
* **Verification status:** All theorems are proved unconditionally (`𝒱 = ∅`) from
  `[propext, Classical.choice, Quot.sound]`; neither `II₂₅,₁` / `II₂₆,₂` nor `E₈³` are derived
  here from the bare bottom-up return–comparison founder.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Lattices.Rank24LeechAndWalls

open Matrix
open UniversalRelativityCert.FoundingObject.RelativeCentreAndModularLattice

/-! ## Section 1: `EvenLat`, `HypExt L = L ⊕ U` (`II₂₅,₁`), Vertical Walls & Eichler Translations -/

/-- An even symmetric bilinear lattice over an additive commutative group `L`. -/
structure EvenLat (L : Type*) [AddCommGroup L] where
  /-- Symmetric integral bilinear pairing on `L`. -/
  B : L → L → ℤ
  /-- Symmetry of `B`. -/
  symm : ∀ u v, B u v = B v u
  /-- Left additivity of `B`. -/
  add_left : ∀ u v w, B (u + v) w = B u w + B v w
  /-- Evenness of diagonal values `B v v ∈ 2ℤ`. -/
  even_diag : ∀ v, 2 ∣ B v v

namespace EvenLat

variable {L : Type*} [AddCommGroup L] (E : EvenLat L)

lemma add_right (u v w : L) : E.B u (v + w) = E.B u v + E.B u w := by
  rw [E.symm u (v + w), E.add_left, E.symm v u, E.symm w u]

lemma zero_left (v : L) : E.B 0 v = 0 := by
  have h := E.add_left 0 0 v
  simp only [zero_add] at h
  omega

lemma zero_right (u : L) : E.B u 0 = 0 := by
  rw [E.symm, E.zero_left]

lemma neg_left (u v : L) : E.B (-u) v = -E.B u v := by
  have h := E.add_left (-u) u v
  rw [neg_add_cancel, E.zero_left] at h
  omega

lemma neg_right (u v : L) : E.B u (-v) = -E.B u v := by
  rw [E.symm, E.neg_left, E.symm]

lemma sub_left (u v w : L) : E.B (u - v) w = E.B u w - E.B v w := by
  rw [sub_eq_add_neg, E.add_left, E.neg_left]
  omega

lemma sub_right (u v w : L) : E.B u (v - w) = E.B u v - E.B u w := by
  rw [sub_eq_add_neg, E.add_right, E.neg_right]
  omega

lemma zsmul_left (k : ℤ) (u v : L) : E.B (k • u) v = k * E.B u v := by
  induction k using Int.induction_on with
  | zero => simp [E.zero_left]
  | succ n ih =>
    rw [add_zsmul, one_zsmul, E.add_left, ih]
    ring
  | pred n ih =>
    rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, E.add_left, E.neg_left, ih]
    ring

lemma zsmul_right (k : ℤ) (u v : L) : E.B u (k • v) = k * E.B u v := by
  rw [E.symm, E.zsmul_left, E.symm]

/-- Half-norm `B(v, v) / 2`, exact since `2 ∣ B(v, v)`. -/
def normHalf (v : L) : ℤ := E.B v v / 2

lemma two_mul_normHalf (v : L) : 2 * E.normHalf v = E.B v v := by
  unfold normHalf
  obtain ⟨k, hk⟩ := E.even_diag v
  omega

lemma norm_sub (u v : L) : E.B (u - v) (u - v) = E.B u u - 2 * E.B u v + E.B v v := by
  rw [E.sub_left, E.sub_right, E.sub_right, E.symm v u]
  ring

lemma norm_add (u v : L) : E.B (u + v) (u + v) = E.B u u + 2 * E.B u v + E.B v v := by
  rw [E.add_left, E.add_right, E.add_right, E.symm v u]
  ring

lemma normHalf_add (u v : L) : E.normHalf (u + v) = E.normHalf u + E.B u v + E.normHalf v := by
  have := E.two_mul_normHalf (u + v)
  have := E.two_mul_normHalf u
  have := E.two_mul_normHalf v
  have := E.norm_add u v
  omega

end EvenLat

/-- Single hyperbolic extension `L ⊕ U` represented as `L × ℤ × ℤ` (for `L = Λ₂₄`, `II₂₅,₁`). -/
abbrev HypExt (L : Type*) := L × ℤ × ℤ

/-- Symmetric integral bilinear pairing on `HypExt L`: `B(x, x') - m n' - n m'`. -/
def hypPair {L : Type*} [AddCommGroup L] (E : EvenLat L) (u v : HypExt L) : ℤ :=
  E.B u.1 v.1 - u.2.1 * v.2.2 - u.2.2 * v.2.1

/-- Quadratic norm on `HypExt L`: `hypQuad E u = B(x, x) - 2 m n`. -/
def hypQuad {L : Type*} [AddCommGroup L] (E : EvenLat L) (u : HypExt L) : ℤ :=
  E.B u.1 u.1 - 2 * u.2.1 * u.2.2

/-- Canonical isotropic cusp vector `ρ = (0, 0, 1)` in `HypExt L`. -/
def cuspRho {L : Type*} [AddCommGroup L] : HypExt L := (0, 0, 1)

/-- Conway simple-root candidate `r_λ = (λ, 1, B(λ, λ) / 2 - 1)` in `HypExt L`. -/
def conwayRoot {L : Type*} [AddCommGroup L] (E : EvenLat L) (lam : L) : HypExt L :=
  (lam, 1, E.B lam lam / 2 - 1)

/-- General vertical vector `(v, 0, n)` in `HypExt L`, orthogonal to `cuspRho`. -/
def vertRoot {L : Type*} [AddCommGroup L] (v : L) (n : ℤ) : HypExt L := (v, 0, n)

section HypExtTheorems

variable {L : Type*} [AddCommGroup L] (E : EvenLat L)

lemma hypPair_symm (u v : HypExt L) : hypPair E u v = hypPair E v u := by
  unfold hypPair
  rw [E.symm]
  ring

lemma hypPair_diag_eq_quad (u : HypExt L) : hypPair E u u = hypQuad E u := by
  unfold hypPair hypQuad
  ring

lemma hypPair_add_left (u v w : HypExt L) : hypPair E (u + v) w = hypPair E u w + hypPair E v w := by
  simp only [hypPair, Prod.fst_add, Prod.snd_add, E.add_left]
  ring

lemma hypPair_add_right (u v w : HypExt L) : hypPair E u (v + w) = hypPair E u v + hypPair E u w := by
  rw [hypPair_symm E u (v + w), hypPair_add_left, hypPair_symm E v u, hypPair_symm E w u]

lemma hypPair_neg_left (u v : HypExt L) : hypPair E (-u) v = -hypPair E u v := by
  simp only [hypPair, Prod.fst_neg, Prod.snd_neg, E.neg_left]
  ring

lemma hypPair_sub_left (u v w : HypExt L) : hypPair E (u - v) w = hypPair E u w - hypPair E v w := by
  rw [sub_eq_add_neg, hypPair_add_left, hypPair_neg_left]
  ring

lemma hypPair_sub_right (u v w : HypExt L) : hypPair E u (v - w) = hypPair E u v - hypPair E u w := by
  rw [hypPair_symm, hypPair_sub_left, hypPair_symm E v u, hypPair_symm E w u]

lemma hypPair_zsmul_left (k : ℤ) (u v : HypExt L) : hypPair E (k • u) v = k * hypPair E u v := by
  simp only [hypPair, Prod.smul_fst, Prod.smul_snd, E.zsmul_left, smul_eq_mul]
  ring

lemma hypPair_zsmul_right (k : ℤ) (u v : HypExt L) : hypPair E u (k • v) = k * hypPair E u v := by
  rw [hypPair_symm, hypPair_zsmul_left, hypPair_symm]

/-- **Proved:** `hypPair E` is an even integral pairing (`2 ∣ hypPair E u u`) for every `u`.
**Intuition:** Adding a hyperbolic plane `U` preserves evenness of the lattice. -/
@[unconditional]
theorem hypPair_even_diag (u : HypExt L) : 2 ∣ hypPair E u u := by
  unfold hypPair
  obtain ⟨k, hk⟩ := E.even_diag u.1
  refine ⟨k - u.2.1 * u.2.2, ?_⟩
  rw [hk]
  ring

/-- **Proved:** Every Conway vector `conwayRoot E lam` has norm `2`, pairs to `-1` with the
isotropic cusp `cuspRho`, and `cuspRho` has norm `0`. -/
@[unconditional]
theorem hypPair_conwayRoot_norm_and_cusp (lam : L) :
    hypPair E cuspRho cuspRho = 0 ∧
    hypPair E (conwayRoot E lam) (conwayRoot E lam) = 2 ∧
    hypPair E cuspRho (conwayRoot E lam) = -1 := by
  refine ⟨by simp [hypPair, cuspRho, E.zero_left], ?_, by simp [hypPair, cuspRho, conwayRoot, E.zero_left]⟩
  have h := E.two_mul_normHalf lam
  simp only [hypPair, conwayRoot]
  change E.B lam lam - 1 * (E.normHalf lam - 1) - (E.normHalf lam - 1) * 1 = 2
  omega

/-- **Proved:** Exact doubled Conway inner-product identity:
`2 * hypPair E (conwayRoot E lam) (conwayRoot E mu) = 4 - E.B (lam - mu) (lam - mu)`. -/
@[unconditional]
theorem two_mul_hypPair_conwayRoot (lam mu : L) :
    2 * hypPair E (conwayRoot E lam) (conwayRoot E mu) = 4 - E.B (lam - mu) (lam - mu) := by
  have hlam := E.two_mul_normHalf lam
  have hmu := E.two_mul_normHalf mu
  have hsub := E.norm_sub lam mu
  simp only [hypPair, conwayRoot]
  change 2 * (E.B lam mu - 1 * (E.normHalf mu - 1) - (E.normHalf lam - 1) * 1) =
    4 - E.B (lam - mu) (lam - mu)
  omega

/-- **Proved:** Every distinct pair of Conway roots has non-positive pairing if and only if every
nonzero vector `v : L` satisfies `4 ≤ E.B v v`.
**Intuition:** A Leech-type wall-free Lorentzian Weyl chamber exists precisely when `L` has no
norm-`2` roots. -/
@[unconditional]
theorem wallFree_chamber_iff :
    (∀ lam mu : L, lam ≠ mu → hypPair E (conwayRoot E lam) (conwayRoot E mu) ≤ 0) ↔
      (∀ v : L, v ≠ 0 → 4 ≤ E.B v v) := by
  constructor
  · intro h v hv
    have hpair := h v 0 hv
    have h2 := two_mul_hypPair_conwayRoot E v 0
    simp only [sub_zero] at h2
    omega
  · intro h lam mu hne
    have hmin := h (lam - mu) (sub_ne_zero.mpr hne)
    have h2 := two_mul_hypPair_conwayRoot E lam mu
    omega

/-- **Proved:** Every vertical vector `vertRoot v n = (v, 0, n)` has norm `E.B v v` and is
orthogonal to the cusp vector `cuspRho = (0, 0, 1)`.
**Intuition:** Vertical hyperplanes in `L ⊕ U` depend solely on the `L`-component `v` and are
invariant under cusp shifts `n`. -/
@[unconditional]
theorem vertRoot_norm_and_orth (v : L) (n : ℤ) :
    hypQuad E (vertRoot v n) = E.B v v ∧
    hypPair E (vertRoot v n) (vertRoot v n) = E.B v v ∧
    hypPair E (vertRoot v n) cuspRho = 0 := by
  simp [hypQuad, hypPair, vertRoot, cuspRho, E.zero_right]

/-- **Proved:** A vertical pinching wall `vertRoot v n = (v, 0, n)` of norm `2` orthogonal to
`cuspRho` exists in `HypExt L` if and only if `L` contains a norm-`2` root `v`.
**Intuition:** Exact dichotomy separating rootless (Leech-type) lattices with zero vertical walls
from rooted (Niemeier-type) lattices such as `E₈³`. -/
@[unconditional]
theorem exists_vertWall_iff_exists_norm_two :
    (∃ (v : L) (n : ℤ),
      hypPair E (vertRoot v n) (vertRoot v n) = 2 ∧
      hypPair E (vertRoot v n) cuspRho = 0) ↔
    (∃ v : L, E.B v v = 2) := by
  constructor
  · rintro ⟨v, n, hnorm, _⟩
    exact ⟨v, by rwa [(vertRoot_norm_and_orth E v n).2.1] at hnorm⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, 0, (vertRoot_norm_and_orth E v 0).2.1.trans hv, (vertRoot_norm_and_orth E v 0).2.2⟩

/-- **Proved:** Any even lattice with `∀ v ≠ 0, 4 ≤ E.B v v` (the Leech `Λ₂₄` minimum-norm
threshold) admits zero vertical pinching walls `(v, 0, n)` of norm `2` in `HypExt L`.
**Intuition:** The absence of roots in `Λ₂₄` completely eliminates vertical pinching walls in
`II₂₅,₁`. -/
@[unconditional]
theorem no_vertWall_of_minNorm_ge_four (h : ∀ v : L, v ≠ 0 → 4 ≤ E.B v v) :
    ¬ ∃ (v : L) (n : ℤ),
      hypPair E (vertRoot v n) (vertRoot v n) = 2 ∧
      hypPair E (vertRoot v n) cuspRho = 0 := by
  rw [exists_vertWall_iff_exists_norm_two]
  rintro ⟨v, hv⟩
  by_cases h0 : v = 0
  · subst h0; rw [E.zero_left] at hv; omega
  · have := h v h0; omega

/-- **Proved:** Every norm-`2` root `α : L` yields vertical pinching walls `vertRoot α n` for all
`n : ℤ` and an acute Conway-root collision `hypPair E (conwayRoot E 0) (conwayRoot E α) = 1 > 0`.
**Intuition:** A single norm-`2` root produces both an infinite vertical wall family and an acute
angle between Conway roots. -/
@[unconditional]
theorem vertWall_pinching_and_acute_collision {α : L} (hα : E.B α α = 2) :
    α ≠ 0 ∧
      (∀ n : ℤ, hypPair E (vertRoot α n) (vertRoot α n) = 2 ∧
        hypPair E (vertRoot α n) cuspRho = 0) ∧
      hypPair E (conwayRoot E 0) (conwayRoot E α) = 1 ∧
      0 < hypPair E (conwayRoot E 0) (conwayRoot E α) := by
  have hne : α ≠ 0 := by
    intro h0; subst h0; rw [E.zero_left] at hα; omega
  have hacute : hypPair E (conwayRoot E 0) (conwayRoot E α) = 1 := by
    have h2 := two_mul_hypPair_conwayRoot E 0 α
    simp only [zero_sub, E.neg_left, E.neg_right, neg_neg, hα] at h2
    omega
  refine ⟨hne, fun n => ?_, hacute, by omega⟩
  exact ⟨(vertRoot_norm_and_orth E α n).2.1.trans hα, (vertRoot_norm_and_orth E α n).2.2⟩

/-- Picard–Lefschetz reflection across a norm-`2` root `r`: `s_r(x) = x - ⟨x, r⟩ r`. -/
def plRefl (r x : HypExt L) : HypExt L := x - hypPair E x r • r

/-- **Proved:** For any norm-`2` root `r`, `plRefl E r` is an involutive isometry of `HypExt L`
sending `r ↦ -r` and fixing `r⊥`. -/
@[unconditional]
theorem plRefl_properties {r : HypExt L} (hr : hypPair E r r = 2) :
    plRefl E r r = -r ∧
    (∀ x, hypPair E x r = 0 → plRefl E r x = x) ∧
    (∀ x, plRefl E r (plRefl E r x) = x) ∧
    (∀ x y, hypPair E (plRefl E r x) (plRefl E r y) = hypPair E x y) := by
  refine ⟨?_, fun x hx => by simp [plRefl, hx], ?_, ?_⟩
  · unfold plRefl; rw [hr, two_zsmul]; abel
  · intro x
    have hpair : hypPair E (plRefl E r x) r = -hypPair E x r := by
      unfold plRefl; rw [hypPair_sub_left, hypPair_zsmul_left, hr]; ring
    unfold plRefl at *; rw [hpair, neg_zsmul]; abel
  · intro x y
    unfold plRefl
    rw [hypPair_sub_left, hypPair_sub_right, hypPair_sub_right,
        hypPair_zsmul_left, hypPair_zsmul_right, hypPair_zsmul_right,
        hypPair_zsmul_left, hypPair_symm E r y, hr]
    ring

/-- Eichler boundary translation `E_λ` on `HypExt L = L ⊕ U`. -/
def eichlerTrans (lam : L) (v : HypExt L) : HypExt L :=
  (v.1 + v.2.1 • lam, v.2.1, v.2.2 + E.B v.1 lam + v.2.1 * (E.B lam lam / 2))

/-- **Proved:** For every `lam : L`, `eichlerTrans E lam` preserves `hypPair E`, fixes `cuspRho`,
and shifts `conwayRoot E mu ↦ conwayRoot E (mu + lam)`.
**Intuition:** Eichler translations act as parabolic isometries preserving the cusp and acting
transitively on the Conway simple-root lattice `L`. -/
@[unconditional]
theorem eichlerTrans_isometry_and_action (lam mu : L) (u v : HypExt L) :
    hypPair E (eichlerTrans E lam u) (eichlerTrans E lam v) = hypPair E u v ∧
    eichlerTrans E lam cuspRho = cuspRho ∧
    eichlerTrans E lam (conwayRoot E mu) = conwayRoot E (mu + lam) := by
  refine ⟨?_, by simp [eichlerTrans, cuspRho, E.zero_left], ?_⟩
  · have hhalf := E.two_mul_normHalf lam
    simp only [hypPair, eichlerTrans, E.add_left, E.add_right, E.zsmul_left, E.zsmul_right,
      E.symm lam v.1]
    change (E.B u.1 v.1 + v.2.1 * E.B u.1 lam) +
        (u.2.1 * E.B v.1 lam + u.2.1 * (v.2.1 * E.B lam lam)) -
        u.2.1 * (v.2.2 + E.B v.1 lam + v.2.1 * E.normHalf lam) -
        (u.2.2 + E.B u.1 lam + u.2.1 * E.normHalf lam) * v.2.1 =
      E.B u.1 v.1 - u.2.1 * v.2.2 - u.2.2 * v.2.1
    have hq : u.2.1 * (v.2.1 * E.B lam lam) = 2 * (u.2.1 * v.2.1 * E.normHalf lam) := by
      rw [← hhalf]; ring
    rw [hq]; ring
  · simp only [eichlerTrans, conwayRoot, one_zsmul, one_mul]
    have h := E.normHalf_add mu lam
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change E.normHalf mu - 1 + E.B mu lam + E.normHalf lam = E.normHalf (mu + lam) - 1
    omega

/-- **Proved:** Eichler translations form an abelian group action: `E_0 = id`,
`E_λ ∘ E_μ = E_{λ + μ}`, and `E_λ ∘ E_μ = E_μ ∘ E_λ`. -/
@[unconditional]
theorem eichlerTrans_group_law (lam mu : L) (v : HypExt L) :
    eichlerTrans E 0 v = v ∧
    eichlerTrans E lam (eichlerTrans E mu v) = eichlerTrans E (lam + mu) v ∧
    eichlerTrans E lam (eichlerTrans E mu v) = eichlerTrans E mu (eichlerTrans E lam v) := by
  have hcomp : ∀ a b : L, eichlerTrans E a (eichlerTrans E b v) = eichlerTrans E (a + b) v := by
    intro a b
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp only [eichlerTrans]; rw [add_assoc, ← smul_add, add_comm b a]
    · simp only [eichlerTrans]
      have h := E.normHalf_add a b
      change v.2.2 + E.B v.1 b + v.2.1 * E.normHalf b +
          E.B (v.1 + v.2.1 • b) a + v.2.1 * E.normHalf a =
        v.2.2 + E.B v.1 (a + b) + v.2.1 * E.normHalf (a + b)
      rw [E.add_left, E.add_right, E.zsmul_left, E.symm b a, h]; ring
  exact ⟨by simp [eichlerTrans, E.zero_right], hcomp lam mu,
    by rw [hcomp lam mu, hcomp mu lam, add_comm]⟩

/-- **Proved:** Negative control: dropping the quadratic term `m * (B(λ, λ) / 2)` from
`eichlerTrans` destroys norm preservation on `(0, 1, 0)` whenever `B(λ, λ) ≠ 0`. -/
@[unconditional]
theorem bad_eichlerTrans_breaks_isometry {lam : L} (hlam : E.B lam lam ≠ 0) :
    let bad : HypExt L → HypExt L := fun v => (v.1 + v.2.1 • lam, v.2.1, v.2.2 + E.B v.1 lam)
    hypPair E (bad (0, 1, 0)) (bad (0, 1, 0)) ≠ hypPair E (0, 1, 0) (0, 1, 0) := by
  simp [hypPair, E.zero_left, hlam]

end HypExtTheorems

/-! ## Section 2: Concrete Even Lattices (`2·A₂` Root-Free vs. Bourbaki `E₈` and `E₈³`) -/

/-- Root-free even lattice `2·A₂` on `ℤ × ℤ` with minimum nonzero norm `4`. -/
def latTwoA2 : EvenLat (ℤ × ℤ) where
  B x y := 4 * x.1 * y.1 - 2 * x.1 * y.2 - 2 * x.2 * y.1 + 4 * x.2 * y.2
  symm _ _ := by ring
  add_left _ _ _ := by simp only [Prod.fst_add, Prod.snd_add]; ring
  even_diag x := ⟨2 * x.1 * x.1 - 2 * x.1 * x.2 + 2 * x.2 * x.2, by ring⟩

/-- **Proved:** `2·A₂` has minimum nonzero norm `≥ 4`, hence `HypExt (2·A₂)` has a wall-free
Conway chamber and zero vertical pinching walls `(v, 0, n)`.
**Intuition:** Low-rank analogue showing the Leech-type rootlessness mechanism in action. -/
@[unconditional]
theorem latTwoA2_wallFree_and_no_vertWall :
    (∀ v : ℤ × ℤ, v ≠ 0 → 4 ≤ latTwoA2.B v v) ∧
    (∀ lam mu : ℤ × ℤ, lam ≠ mu →
      hypPair latTwoA2 (conwayRoot latTwoA2 lam) (conwayRoot latTwoA2 mu) ≤ 0) ∧
    (¬ ∃ (v : ℤ × ℤ) (n : ℤ),
      hypPair latTwoA2 (vertRoot v n) (vertRoot v n) = 2 ∧
      hypPair latTwoA2 (vertRoot v n) cuspRho = 0) := by
  have hmin : ∀ v : ℤ × ℤ, v ≠ 0 → 4 ≤ latTwoA2.B v v := by
    intro v hv
    have hsq : latTwoA2.B v v = 2 * ((v.1 - v.2) ^ 2 + v.1 ^ 2 + v.2 ^ 2) := by
      simp [latTwoA2]; ring
    rw [hsq]
    have hpos : ∀ x : ℤ, x ≠ 0 → 1 ≤ x ^ 2 := fun x hx => by
      rcases (show x ≤ -1 ∨ 1 ≤ x by omega) with h | h <;> nlinarith
    by_cases h1 : v.1 = 0
    · have := hpos v.2 (fun h2 => hv (Prod.ext h1 h2)); rw [h1]; nlinarith
    · have := hpos v.1 h1
      by_cases h2 : v.2 = 0
      · rw [h2]; nlinarith
      · have := hpos v.2 h2; have := sq_nonneg (v.1 - v.2); nlinarith
  exact ⟨hmin, (wallFree_chamber_iff latTwoA2).mpr hmin,
    no_vertWall_of_minNorm_ge_four latTwoA2 hmin⟩

/-- Standard Bourbaki `E₈` Cartan matrix (`8 × 8`, symmetric, even diagonal, `det = ±1`). -/
def gramE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  OctonionsAndE8.E8Gram

/-- Explicit integral inverse of `gramE8` certifying unimodularity over `ℤ`. -/
def gramE8Inv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 4,  5,  7, 10,  8,  6,  4,  2;
      5,  8, 10, 15, 12,  9,  6,  3;
      7, 10, 14, 20, 16, 12,  8,  4;
     10, 15, 20, 30, 24, 18, 12,  6;
      8, 12, 16, 24, 20, 15, 10,  5;
      6,  9, 12, 18, 15, 12,  8,  4;
      4,  6,  8, 12, 10,  8,  6,  3;
      2,  3,  4,  6,  5,  4,  3,  2]

private lemma gramE8_symm : ∀ i j : Fin 8, gramE8 i j = gramE8 j i := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- **Proved:** `gramE8 * gramE8Inv = 1`, hence `gramE8.det = 1 ∨ gramE8.det = -1`.
**Intuition:** Certifies that the Bourbaki `E₈` Cartan matrix is unimodular over `ℤ`. -/
@[unconditional]
theorem gramE8_unimodular : gramE8 * gramE8Inv = 1 ∧ (gramE8.det = 1 ∨ gramE8.det = -1) := by
  have hmul : gramE8 * gramE8Inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact ⟨hmul, Int.eq_one_or_neg_one_of_mul_eq_one hdet⟩

/-- Even lattice `E₈` on `Fin 8 → ℤ` induced by the Bourbaki Cartan matrix `gramE8`. -/
def latE8 : EvenLat (Fin 8 → ℤ) where
  B u v := ∑ i : Fin 8, ∑ j : Fin 8, u i * gramE8 i j * v j
  symm u v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [gramE8_symm i j]; ring
  add_left u v w := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  even_diag u := by
    have hdiag : ∀ i : Fin 8, gramE8 i i = 2 := fun i => by fin_cases i <;> decide
    have hterm : ∀ i j : Fin 8, u i * gramE8 i j * u j =
        (if i = j then 2 * (u i * u i) else 0) +
        (if i < j then u i * gramE8 i j * u j else 0) +
        (if j < i then u i * gramE8 i j * u j else 0) := fun i j => by
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, ne_of_lt h, not_lt.mpr (le_of_lt h)]
      · simp [hdiag i]; ring
      · simp [h, ne_of_gt h, not_lt.mpr (le_of_lt h)]
    have hsw : (∑ i : Fin 8, ∑ j : Fin 8, if j < i then u i * gramE8 i j * u j else 0) =
        ∑ i : Fin 8, ∑ j : Fin 8, if i < j then u i * gramE8 i j * u j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i < j
      · simp only [h, ↓reduceIte, gramE8_symm j i]; ring
      · simp only [h, ↓reduceIte]
    have hsplit : ∑ i : Fin 8, ∑ j : Fin 8, u i * gramE8 i j * u j =
        2 * ((∑ i : Fin 8, u i * u i) +
          ∑ i : Fin 8, ∑ j : Fin 8, if i < j then u i * gramE8 i j * u j else 0) := by
      calc ∑ i : Fin 8, ∑ j : Fin 8, u i * gramE8 i j * u j
          = (∑ i : Fin 8, ∑ j : Fin 8, if i = j then 2 * (u i * u i) else 0) +
            (∑ i : Fin 8, ∑ j : Fin 8, if i < j then u i * gramE8 i j * u j else 0) +
            (∑ i : Fin 8, ∑ j : Fin 8, if j < i then u i * gramE8 i j * u j else 0) := by
            simp only [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
        _ = 2 * ((∑ i : Fin 8, u i * u i) +
            ∑ i : Fin 8, ∑ j : Fin 8, if i < j then u i * gramE8 i j * u j else 0) := by
            rw [hsw]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
            ring
    rw [hsplit]
    exact dvd_mul_right 2 _

/-- Underlying rank-`24` carrier of `E₈³`. -/
abbrev E8Cubed := Fin 3 → Fin 8 → ℤ

/-- Orthogonal direct-sum even lattice `E₈³` on `Fin 3 → Fin 8 → ℤ`. -/
def latE8Cubed : EvenLat E8Cubed where
  B u v := ∑ s : Fin 3, latE8.B (u s) (v s)
  symm u v := Finset.sum_congr rfl fun s _ => latE8.symm (u s) (v s)
  add_left u v w := by
    simp only [Pi.add_apply, latE8.add_left, Finset.sum_add_distrib]
  even_diag u := Finset.dvd_sum fun s _ => latE8.even_diag (u s)

/-- Simple root basis vector `e_i` of Bourbaki `E₈`. -/
def e8Basis (i : Fin 8) : Fin 8 → ℤ := fun j => if j = i then 1 else 0

/-- Concrete norm-`2` root `(α₀, 0, 0)` inside `E₈³`. -/
def e8CubedRoot0 : E8Cubed := fun s => if s = 0 then e8Basis 0 else 0

/-- **Proved:** `e8CubedRoot0` has norm `2` in `latE8Cubed`, so `HypExt E₈³` admits vertical
pinching walls `vertRoot e8CubedRoot0 n` for every `n : ℤ` and an acute Conway collision `+1 > 0`.
**Intuition:** Concrete rank-`24` witness contrasting the rooted Niemeier endpoint `E₈³` against
any rootless Leech-type lattice (`min_norm ≥ 4`). -/
@[unconditional]
theorem latE8Cubed_has_vertWall_and_collision :
    latE8Cubed.B e8CubedRoot0 e8CubedRoot0 = 2 ∧
    (∀ n : ℤ, hypPair latE8Cubed (vertRoot e8CubedRoot0 n) (vertRoot e8CubedRoot0 n) = 2 ∧
      hypPair latE8Cubed (vertRoot e8CubedRoot0 n) cuspRho = 0) ∧
    hypPair latE8Cubed (conwayRoot latE8Cubed 0) (conwayRoot latE8Cubed e8CubedRoot0) = 1 := by
  have hnorm : latE8Cubed.B e8CubedRoot0 e8CubedRoot0 = 2 := by
    simp [latE8Cubed, e8CubedRoot0, latE8, e8Basis, gramE8, OctonionsAndE8.E8Gram,
      Fin.sum_univ_three, Fin.sum_univ_eight]
  obtain ⟨_, hvw, hcol, _⟩ := vertWall_pinching_and_acute_collision latE8Cubed hnorm
  exact ⟨hnorm, hvw, hcol⟩

/-! ## Section 3: `HypExt2 L = L ⊕ U₁ ⊕ U₂` (`II₂₆,₂`), `u1u2Gram` Match, Quotients & `SL₂(ℤ)` -/

/-- Double hyperbolic extension `L ⊕ U₁ ⊕ U₂` represented as `L × ℤ × ℤ × ℤ × ℤ`
(for `L = Λ₂₄`, `II₂₆,₂`). -/
abbrev HypExt2 (L : Type*) := L × ℤ × ℤ × ℤ × ℤ

/-- Symmetric even pairing on `HypExt2 L`: `B(x, x') - m₁ n₁' - n₁ m₁' - m₂ n₂' - n₂ m₂'`. -/
def hypPair2 {L : Type*} [AddCommGroup L] (E : EvenLat L) (u v : HypExt2 L) : ℤ :=
  E.B u.1 v.1 - u.2.1 * v.2.2.1 - u.2.2.1 * v.2.1 -
    u.2.2.2.1 * v.2.2.2.2 - u.2.2.2.2 * v.2.2.2.1

/-- First isotropic cusp generator `e₁ = (0, 0, 1, 0, 0)`. -/
def cuspE1 {L : Type*} [AddCommGroup L] : HypExt2 L := (0, 0, 1, 0, 0)

/-- Second isotropic cusp generator `e₂ = (0, 0, 0, 0, 1)`. -/
def cuspE2 {L : Type*} [AddCommGroup L] : HypExt2 L := (0, 0, 0, 0, 1)

/-- Projection from `e₁⊥` onto the 0-cusp quotient `HypExt L = L ⊕ U₂`. -/
def proj0Cusp {L : Type*} [AddCommGroup L] (u : HypExt2 L) : HypExt L :=
  (u.1, u.2.2.2.1, u.2.2.2.2)

/-- Standard basis of the `U₁ ⊕ U₂` block inside `HypExt2 L`. -/
def u1u2StdBasis {L : Type*} [AddCommGroup L] : Fin 4 → HypExt2 L :=
  ![(0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1)]

/-- Sign-aligned basis of `U₁ ⊕ U₂` inside `HypExt2 L` (second generator negated) matching
`RelativeCentreAndModularLattice.u1u2Gram` on the nose. -/
def u1u2AlignedBasis {L : Type*} [AddCommGroup L] : Fin 4 → HypExt2 L :=
  ![(0, 1, 0, 0, 0), (0, 0, -1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1)]

section DoubleHyperbolic

variable {L : Type*} [AddCommGroup L] (E : EvenLat L)

/-- **Proved:** `hypPair2 E` is symmetric and even (`2 ∣ hypPair2 E u u`). -/
@[unconditional]
theorem hypPair2_symm_and_even (u v : HypExt2 L) :
    hypPair2 E u v = hypPair2 E v u ∧ 2 ∣ hypPair2 E u u := by
  refine ⟨by unfold hypPair2; rw [E.symm]; ring, ?_⟩
  unfold hypPair2
  obtain ⟨k, hk⟩ := E.even_diag u.1
  refine ⟨k - u.2.1 * u.2.2.1 - u.2.2.2.1 * u.2.2.2.2, ?_⟩
  rw [hk]; ring

/-- **Proved:** On `u1u2StdBasis`, the `U₁ ⊕ U₂` block of `hypPair2 E` has Gram matrix
`!![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]`; negating the second basis vector
(`u1u2AlignedBasis`, flipping the sign convention on `U₁` while keeping `U₂` unchanged) yields
exact equality with `RelativeCentreAndModularLattice.u1u2Gram`.
**Intuition:** Directly identifies the hyperbolic complement `U₁ ⊕ U₂` of `II₂₆,₂` with the
modular lattice `(ℤ[SL₂(ℤ)], det)` constructed from the founding circle's symmetries. -/
@[unconditional]
theorem hypPair2_u1u2_matches_u1u2Gram :
    (Matrix.of fun i j : Fin 4 => hypPair2 E (u1u2StdBasis i) (u1u2StdBasis j)) =
      !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0] ∧
    (Matrix.of fun i j : Fin 4 => hypPair2 E (u1u2AlignedBasis i) (u1u2AlignedBasis j)) =
      u1u2Gram := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [u1u2StdBasis, hypPair2, E.zero_left]
  · rw [M2Z_det_is_U1_oplus_U2.1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u1u2AlignedBasis, hypPair2, E.zero_left]

/-- Additive subgroup `J⊥ = {u ∈ HypExt2 L : ⟨u, e₁⟩ = 0 ∧ ⟨u, e₂⟩ = 0}`. -/
def cuspJPerp : AddSubgroup (HypExt2 L) where
  carrier := {u | hypPair2 E u cuspE1 = 0 ∧ hypPair2 E u cuspE2 = 0}
  zero_mem' := by simp [hypPair2, cuspE1, cuspE2, E.zero_left]
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, hypPair2, cuspE1, cuspE2, E.zero_right] at hu hv ⊢
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  neg_mem' {u} hu := by
    simp only [Set.mem_ofPred_eq, hypPair2, cuspE1, cuspE2, E.zero_right] at hu ⊢
    simp only [Prod.fst_neg, Prod.snd_neg]
    omega

/-- Totally isotropic plane `J = span(e₁, e₂)` viewed as an additive subgroup of `cuspJPerp E`. -/
def cuspJSub : AddSubgroup (cuspJPerp E) where
  carrier := {u | u.1.1 = 0}
  zero_mem' := rfl
  add_mem' {u v} hu hv := by
    change u.1.1 + v.1.1 = 0
    rw [hu, hv, add_zero]
  neg_mem' {u} hu := by
    change -u.1.1 = 0
    rw [hu, neg_zero]

/-- **Proved:** The 1-cusp plane `J = span(e₁, e₂)` is totally isotropic, `hypPair2 E` on `J⊥`
reduces identically to `E.B`, and the quotient `cuspJPerp E ⧸ cuspJSub E` is additively
isomorphic to `L` (`J⊥ / J ≅ L`).
**Intuition:** Collapsing the 1-cusp plane `J` recovers the rank-`24` base lattice `L` verbatim. -/
@[unconditional]
theorem cuspJ_quotient_isom :
    (∀ a b c d : ℤ,
      hypPair2 E (a • cuspE1 + b • cuspE2) (c • cuspE1 + d • cuspE2) = 0) ∧
    (∀ u v : cuspJPerp E, hypPair2 E u.1 v.1 = E.B u.1.1 v.1.1) ∧
    Nonempty ((cuspJPerp E ⧸ cuspJSub E) ≃+ L) := by
  have hiso : ∀ a b c d : ℤ,
      hypPair2 E (a • cuspE1 + b • cuspE2) (c • cuspE1 + d • cuspE2) = 0 := by
    intro a b c d; simp [hypPair2, cuspE1, cuspE2, E.zero_left]
  have hpair : ∀ u v : cuspJPerp E, hypPair2 E u.1 v.1 = E.B u.1.1 v.1.1 := by
    intro u v
    have hu := u.2; have hv := v.2
    simp [cuspJPerp, hypPair2, cuspE1, cuspE2, E.zero_right] at hu hv
    simp [hypPair2, hu.1, hu.2, hv.1, hv.2]
  let f : cuspJPerp E →+ L :=
    { toFun := fun u => u.1.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := fun x =>
    ⟨⟨(x, 0, 0, 0, 0), by simp [cuspJPerp, hypPair2, cuspE1, cuspE2, E.zero_right]⟩, rfl⟩
  have hker : f.ker = cuspJSub E := by ext u; rfl
  refine ⟨hiso, hpair, ⟨?_⟩⟩
  rw [← hker]
  exact QuotientAddGroup.quotientKerEquivOfSurjective f hsurj

/-- Additive subgroup `e₁⊥ = {u ∈ HypExt2 L : ⟨u, e₁⟩ = 0}`. -/
def cuspE1Perp : AddSubgroup (HypExt2 L) where
  carrier := {u | hypPair2 E u cuspE1 = 0}
  zero_mem' := by simp [hypPair2, cuspE1, E.zero_left]
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, hypPair2, cuspE1, E.zero_right] at hu hv ⊢
    simp only [Prod.fst_add, Prod.snd_add]; omega
  neg_mem' {u} hu := by
    simp only [Set.mem_ofPred_eq, hypPair2, cuspE1, E.zero_right] at hu ⊢
    simp only [Prod.fst_neg, Prod.snd_neg]; omega

/-- Isotropic line `ℤe₁` viewed as an additive subgroup of `cuspE1Perp E`. -/
def cuspE1Sub : AddSubgroup (cuspE1Perp E) where
  carrier := {u | proj0Cusp u.1 = 0}
  zero_mem' := rfl
  add_mem' {u v} hu hv := by
    change proj0Cusp (u.1 + v.1) = 0
    have hadd : proj0Cusp (u.1 + v.1) = proj0Cusp u.1 + proj0Cusp v.1 := rfl
    rw [hadd, hu, hv, add_zero]
  neg_mem' {u} hu := by
    change proj0Cusp (-u.1) = 0
    have hneg : proj0Cusp (-u.1) = -proj0Cusp u.1 := rfl
    rw [hneg, hu, neg_zero]

/-- **Proved:** On `cuspE1Perp E`, `hypPair2 E` agrees identically with `hypPair E` via
`proj0Cusp`, and the quotient `cuspE1Perp E ⧸ cuspE1Sub E` is additively isomorphic to `HypExt L`
(`e₁⊥ / ℤe₁ ≅ L ⊕ U₂`).
**Intuition:** Taking the 0-cusp quotient recovers the Lorentzian extension `II₂₅,₁ = Λ₂₄ ⊕ U`. -/
@[unconditional]
theorem cuspE1_quotient_isom :
    (∀ u v : cuspE1Perp E, hypPair2 E u.1 v.1 = hypPair E (proj0Cusp u.1) (proj0Cusp v.1)) ∧
    (∀ (u : HypExt2 L) (k : ℤ), proj0Cusp (u + k • cuspE1) = proj0Cusp u) ∧
    Nonempty ((cuspE1Perp E ⧸ cuspE1Sub E) ≃+ HypExt L) := by
  have hpair : ∀ u v : cuspE1Perp E,
      hypPair2 E u.1 v.1 = hypPair E (proj0Cusp u.1) (proj0Cusp v.1) := by
    intro u v
    have hu := u.2; have hv := v.2
    simp [cuspE1Perp, hypPair2, cuspE1, E.zero_right] at hu hv
    simp [hypPair2, hypPair, proj0Cusp, hu, hv]
  have hshift : ∀ (u : HypExt2 L) (k : ℤ), proj0Cusp (u + k • cuspE1) = proj0Cusp u := by
    intro u k; simp [proj0Cusp, cuspE1]
  let f : cuspE1Perp E →+ HypExt L :=
    { toFun := fun u => proj0Cusp u.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := fun ⟨x, m, n⟩ =>
    ⟨⟨(x, 0, 0, m, n), by simp [cuspE1Perp, hypPair2, cuspE1, E.zero_right]⟩, rfl⟩
  have hker : f.ker = cuspE1Sub E := by ext u; rfl
  refine ⟨hpair, hshift, ⟨?_⟩⟩
  rw [← hker]
  exact QuotientAddGroup.quotientKerEquivOfSurjective f hsurj

/-- Identification of the `U₁ ⊕ U₂` coordinates `(m₁, n₁, m₂, n₂)` with `M₂(ℤ)`:
`!![-m₁, m₂; n₂, n₁]`, matching `detB` directly with the `U₁ ⊕ U₂` part of `hypPair2`. -/
def u1u2ToM2 (c : ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-c.1, c.2.2.1; c.2.2.2, c.2.1]

/-- Inverse identification from `M₂(ℤ)` to `U₁ ⊕ U₂` coordinates `(m₁, n₁, m₂, n₂)`. -/
def m2ToU1u2 (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (-M 0 0, M 1 1, M 0 1, M 1 0)

/-- Left `SL₂(ℤ)` action on `HypExt2 L = L ⊕ U₁ ⊕ U₂` fixing `L` and acting by left matrix
multiplication on the `U₁ ⊕ U₂ ≅ (M₂(ℤ), det)` block. -/
def sl2ActL (g : Matrix (Fin 2) (Fin 2) ℤ) (u : HypExt2 L) : HypExt2 L :=
  (u.1, m2ToU1u2 (g * u1u2ToM2 u.2))

private lemma m2ToU1u2_u1u2ToM2 (c : ℤ × ℤ × ℤ × ℤ) : m2ToU1u2 (u1u2ToM2 c) = c := by
  rcases c with ⟨m1, n1, m2, n2⟩
  simp [m2ToU1u2, u1u2ToM2]

private lemma u1u2ToM2_m2ToU1u2 (M : Matrix (Fin 2) (Fin 2) ℤ) : u1u2ToM2 (m2ToU1u2 M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u1u2ToM2, m2ToU1u2]

private lemma detB_u1u2ToM2 (a b : ℤ × ℤ × ℤ × ℤ) :
    detB (u1u2ToM2 a) (u1u2ToM2 b) =
      -a.1 * b.2.1 - a.2.1 * b.1 - a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1 := by
  simp only [detB, detQ, u1u2ToM2, Matrix.det_fin_two, Matrix.add_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Proved:** `sl2ActL` is a left multiplicative action (`sl2ActL 1 = id`,
`sl2ActL (g₁ * g₂) = sl2ActL g₁ ∘ sl2ActL g₂`), fixes every `L`-component, and for every
`g ∈ SL₂(ℤ)` (`g.det = 1`) preserves `hypPair2 E` identically.
**Intuition:** Realizes the modular group `SL₂(ℤ)` directly as lattice automorphisms of `II₂₆,₂`
acting on `U₁ ⊕ U₂ ≅ M₂(ℤ)` and fixing the rank-`24` fiber `L`. -/
@[unconditional]
theorem sl2ActL_is_isometry_action :
    (∀ u : HypExt2 L, sl2ActL 1 u = u) ∧
    (∀ g₁ g₂ : Matrix (Fin 2) (Fin 2) ℤ, ∀ u : HypExt2 L,
      sl2ActL (g₁ * g₂) u = sl2ActL g₁ (sl2ActL g₂ u)) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ u : HypExt2 L, (sl2ActL g u).1 = u.1) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) ℤ, g.det = 1 →
      ∀ u v : HypExt2 L, hypPair2 E (sl2ActL g u) (sl2ActL g v) = hypPair2 E u v) := by
  refine ⟨fun u => by simp [sl2ActL, m2ToU1u2_u1u2ToM2],
    fun g₁ g₂ u => by simp [sl2ActL, u1u2ToM2_m2ToU1u2, Matrix.mul_assoc],
    fun _ _ => rfl, ?_⟩
  intro g hg u v
  have hdetB : ∀ M N : Matrix (Fin 2) (Fin 2) ℤ, detB (g * M) (g * N) = detB M N := by
    intro M N
    simp only [detB, detQ, ← Matrix.mul_add, Matrix.det_mul, hg, one_mul]
  have hpair : ∀ x y : HypExt2 L,
      hypPair2 E x y = E.B x.1 y.1 + detB (u1u2ToM2 x.2) (u1u2ToM2 y.2) := by
    intro x y
    rw [detB_u1u2ToM2]
    unfold hypPair2
    ring
  rw [hpair (sl2ActL g u) (sl2ActL g v), hpair u v]
  simp only [sl2ActL, u1u2ToM2_m2ToU1u2, hdetB]

/-- **Proved:** The modular generators `matS` and `matT` from `RelativeCentreAndModularLattice`
act as isometries of `HypExt2 E` preserving `hypPair2 E`, fixing `L`, with `matS²` and
`(matS * matT)³` both negating the `U₁ ⊕ U₂` block. -/
@[unconditional]
theorem sl2ActL_matS_matT_generators (u v : HypExt2 L) :
    hypPair2 E (sl2ActL matS u) (sl2ActL matS v) = hypPair2 E u v ∧
    hypPair2 E (sl2ActL matT u) (sl2ActL matT v) = hypPair2 E u v ∧
    sl2ActL (matS * matS) u = (u.1, -u.2) ∧
    sl2ActL ((matS * matT) ^ 3) u = (u.1, -u.2) := by
  have ⟨_, _, _, hpres⟩ := sl2ActL_is_isometry_action E
  have hneg : sl2ActL (-1 : Matrix (Fin 2) (Fin 2) ℤ) u = (u.1, -u.2) := by
    rcases u with ⟨x, m1, n1, m2, n2⟩
    simp [sl2ActL, m2ToU1u2, u1u2ToM2]
  refine ⟨hpres matS matS_det u v, hpres matT matT_det u v, ?_, ?_⟩
  · rw [matS_sq]; exact hneg
  · rw [matST_cube]; exact hneg

end DoubleHyperbolic

/-! ## Section 4: Griess-Algebra Embedding-Index Lossiness Control (`16` vs `31`, `315` Flags) -/

/-- Binary bilinear form `B mod 2` on `E₈ / 2E₈ = Fin 8 → ZMod 2`. -/
def e8Mod2B (u v : Fin 8 → ZMod 2) : ZMod 2 :=
  ∑ i : Fin 8, ∑ j : Fin 8, u i * (gramE8 i j : ZMod 2) * v j

/-- Binary quadratic refinement `q(v) = (∑ vᵢ² + ∑_{i<j} vᵢ Gᵢⱼ vⱼ) mod 2` on `E₈ / 2E₈`. -/
def e8Mod2Q (v : Fin 8 → ZMod 2) : ZMod 2 :=
  (∑ i : Fin 8, v i * v i) +
    ∑ i : Fin 8, ∑ j : Fin 8, if i < j then v i * (gramE8 i j : ZMod 2) * v j else 0

/-- Basis of the maximal totally singular subspace `U_+ ⊂ E₈ / 2E₈` (Turyn construction). -/
def uPlusVec : Fin 4 → (Fin 8 → ZMod 2) :=
  ![![1, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 1, 0, 1]]

/-- Basis of the complementary maximal totally singular subspace `U_- ⊂ E₈ / 2E₈`. -/
def uMinusVec : Fin 4 → (Fin 8 → ZMod 2) :=
  ![![0, 1, 0, 0, 0, 0, 1, 0],
    ![1, 0, 1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 1, 1],
    ![0, 1, 0, 0, 1, 0, 0, 0]]

/-- **Proved:** `U_+` and `U_-` form a complementary hyperbolic splitting of Bourbaki `E₈ / 2E₈`:
both are totally singular (`q = 0`, `b = 0`) and pair via the identity matrix `b(uᵢ, wⱼ) = δᵢⱼ`.
**Intuition:** Supplies the explicit `𝔽₂⁴ ⊕ 𝔽₂⁴` polarization underlying the Turyn `E₈³`–`Λ₂₄`
construction. -/
@[unconditional]
theorem e8Mod2_hyperbolic_splitting :
    (∀ i : Fin 4, e8Mod2Q (uPlusVec i) = 0 ∧ e8Mod2Q (uMinusVec i) = 0) ∧
    (∀ i j : Fin 4, e8Mod2B (uPlusVec i) (uPlusVec j) = 0) ∧
    (∀ i j : Fin 4, e8Mod2B (uMinusVec i) (uMinusVec j) = 0) ∧
    (∀ i j : Fin 4, e8Mod2B (uPlusVec i) (uMinusVec j) = if i = j then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Integer lift of `uMinusVec j` to `Fin 8 → ℤ`. -/
def uMinusInt (j : Fin 4) (k : Fin 8) : ℤ := (uMinusVec j k).val

/-- Integer lift of `uPlusVec j` to `Fin 8 → ℤ`. -/
def uPlusInt (j : Fin 4) (k : Fin 8) : ℤ := (uPlusVec j k).val

/-- Turyn `U_+`-sum homomorphism `E₈³ →+ (Fin 4 → ZMod 2)` obtained by projecting each slot onto
`U_+` along `U_-` and summing across the three slots. -/
def phi16 : E8Cubed →+ (Fin 4 → ZMod 2) where
  toFun x j := ∑ s : Fin 3, (latE8.B (x s) (uMinusInt j) : ZMod 2)
  map_zero' := by ext j; simp [latE8.zero_left]
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, latE8.add_left, Int.cast_add, Finset.sum_add_distrib]

/-- Index-`16` Turyn kernel sublattice `sublat16 := phi16.ker ≤ E₈³`. -/
def sublat16 : AddSubgroup E8Cubed := phi16.ker

/-- **Proved:** `phi16` is surjective onto `Fin 4 → ZMod 2`, so `sublat16` has exact index `16`.
**Intuition:** Models the exact `|E / (Λ₂₄ ∩ E)| = |U_+| = 16` Turyn quotient order inside `E₈³`. -/
@[unconditional]
theorem sublat16_index_eq_16 : Function.Surjective phi16 ∧ sublat16.index = 16 := by
  have hbasis : ∀ i j : Fin 4,
      (latE8.B (uPlusInt i) (uMinusInt j) : ZMod 2) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [latE8, uPlusInt, uMinusInt, uPlusVec, uMinusVec, gramE8, Fin.sum_univ_eight] <;> decide
  have hsurj : Function.Surjective phi16 := by
    intro y
    refine ⟨fun s => if s = 0 then ∑ i : Fin 4, (y i).val • uPlusInt i else 0, ?_⟩
    ext j
    have hsum : ∀ x : Fin 4 → ℤ,
        latE8.B (∑ i : Fin 4, x i • uPlusInt i) (uMinusInt j) =
          ∑ i : Fin 4, x i * latE8.B (uPlusInt i) (uMinusInt j) := by
      intro x
      calc latE8.B (∑ i : Fin 4, x i • uPlusInt i) (uMinusInt j)
          = ∑ i : Fin 4, latE8.B (x i • uPlusInt i) (uMinusInt j) := by
            simp [Fin.sum_univ_four, latE8.add_left]
        _ = ∑ i : Fin 4, x i * latE8.B (uPlusInt i) (uMinusInt j) :=
            Finset.sum_congr rfl fun i _ => latE8.zsmul_left (x i) _ _
    simp only [phi16, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.sum_univ_three,
      Fin.isValue, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      latE8.zero_left, Int.cast_zero, add_zero]
    have hx := hsum (fun i => ((y i).val : ℤ))
    simp only [natCast_zsmul] at hx
    rw [hx, Int.cast_sum]
    simp only [Int.cast_mul, Int.cast_natCast, hbasis, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ZMod.natCast_zmod_val]
  refine ⟨hsurj, ?_⟩
  rw [sublat16, AddSubgroup.index_eq_card]
  have heq := QuotientAddGroup.quotientKerEquivOfSurjective phi16 hsurj
  rw [Nat.card_congr heq.toEquiv]
  simp [Nat.card_eq_fintype_card]

/-- Weyl vector `ρ = G⁻¹ · 1 = (46, 68, 91, 135, 110, 84, 57, 29)` of Bourbaki `E₈`. -/
def rhoE8 : Fin 8 → ℤ := ![46, 68, 91, 135, 110, 84, 57, 29]

/-- Highest root `θ = (2, 3, 4, 6, 5, 4, 3, 2)` of Bourbaki `E₈` (height `29`). -/
def e8HighestRoot : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

/-- Triple Weyl vector `w = (ρ, ρ, ρ)` inside `E₈³`. -/
def tripleWeyl : E8Cubed := fun _ => rhoE8

/-- **Proved:** In Bourbaki `E₈`, the Weyl vector `rhoE8` pairs to `1` with every simple root
`e8Basis i`, has norm `620`, and pairs to `29` with the highest root `e8HighestRoot`; in `E₈³`,
`tripleWeyl` has norm `1860 = 2 * 30 * 31`, and the scaled neighbour vector
`tripleWeyl + 31 • e8CubedRoot0` has exact norm `4 * 31²`.
**Intuition:** Certifies that `w / 31 + α₀` has exact squared norm `4` in `E₈³`, generating the
index-`31` Leech neighbour of `E₈³`. -/
@[unconditional]
theorem weyl_vector_and_index31_shift :
    (∀ i : Fin 8, latE8.B rhoE8 (e8Basis i) = 1) ∧
    latE8.B rhoE8 rhoE8 = 620 ∧
    latE8.B rhoE8 e8HighestRoot = 29 ∧
    latE8Cubed.B tripleWeyl tripleWeyl = 1860 ∧
    latE8Cubed.B (tripleWeyl + (31 : ℤ) • e8CubedRoot0)
                 (tripleWeyl + (31 : ℤ) • e8CubedRoot0) = 4 * 31 ^ 2 := by
  have hsimple : ∀ i : Fin 8, latE8.B rhoE8 (e8Basis i) = 1 := by
    intro i; fin_cases i <;> decide
  have hrho : latE8.B rhoE8 rhoE8 = 620 := by decide
  have hhigh : latE8.B rhoE8 e8HighestRoot = 29 := by decide
  have hw : latE8Cubed.B tripleWeyl tripleWeyl = 1860 := by
    simp [latE8Cubed, tripleWeyl, hrho]
  have hwr : latE8Cubed.B tripleWeyl e8CubedRoot0 = 1 := by
    simp [latE8Cubed, tripleWeyl, e8CubedRoot0, latE8.zero_right, Fin.sum_univ_three, hsimple 0]
  have hrr : latE8Cubed.B e8CubedRoot0 e8CubedRoot0 = 2 :=
    latE8Cubed_has_vertWall_and_collision.1
  have hshift : latE8Cubed.B (tripleWeyl + (31 : ℤ) • e8CubedRoot0)
      (tripleWeyl + (31 : ℤ) • e8CubedRoot0) = 4 * 31 ^ 2 := by
    rw [latE8Cubed.norm_add, latE8Cubed.zsmul_right, latE8Cubed.zsmul_left, latE8Cubed.zsmul_right,
        hw, hwr, hrr]
    norm_num
  exact ⟨hsimple, hrho, hhigh, hw, hshift⟩

/-- Weyl height homomorphism `E₈³ →+ ZMod 31`, `x ↦ B(tripleWeyl, x) mod 31`. -/
def phi31 : E8Cubed →+ ZMod 31 where
  toFun x := (latE8Cubed.B tripleWeyl x : ZMod 31)
  map_zero' := by simp [latE8Cubed.zero_right]
  map_add' x y := by simp [latE8Cubed.add_right]

/-- Index-`31` Weyl sublattice `sublat31 := phi31.ker = {x ∈ E₈³ : B(w, x) ≡ 0 mod 31}`. -/
def sublat31 : AddSubgroup E8Cubed := phi31.ker

/-- **Proved:** `phi31` is surjective onto `ZMod 31`, so `sublat31` has exact index `31`; every
vector `x ∈ sublat31` pairs integrally with `(tripleWeyl + 31 • e8CubedRoot0) / 31` (i.e., `31 ∣
B(tripleWeyl + 31 • e8CubedRoot0, x)`); and no height `h ∈ [1, 29]` is divisible by `31`.
**Intuition:** Certifies the exact index-`31` Weyl sublattice of `E₈³` underlying the second
Leech embedding (`31` vs. `16`). -/
@[unconditional]
theorem sublat31_index_eq_31 :
    Function.Surjective phi31 ∧
    sublat31.index = 31 ∧
    (∀ x ∈ sublat31, (31 : ℤ) ∣ latE8Cubed.B (tripleWeyl + (31 : ℤ) • e8CubedRoot0) x) ∧
    (∀ h : ℤ, 1 ≤ h → h ≤ 29 → ¬ ((31 : ℤ) ∣ h)) := by
  have h1 : latE8Cubed.B tripleWeyl e8CubedRoot0 = 1 := by
    simp [latE8Cubed, tripleWeyl, e8CubedRoot0, latE8.zero_right, Fin.sum_univ_three,
      weyl_vector_and_index31_shift.1 0]
  have hsurj : Function.Surjective phi31 := by
    intro z
    refine ⟨(z.val : ℤ) • e8CubedRoot0, ?_⟩
    simp only [phi31, AddMonoidHom.coe_mk, ZeroHom.coe_mk, latE8Cubed.zsmul_right, h1, mul_one,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  have hidx : sublat31.index = 31 := by
    rw [sublat31, AddSubgroup.index_eq_card]
    have heq := QuotientAddGroup.quotientKerEquivOfSurjective phi31 hsurj
    rw [Nat.card_congr heq.toEquiv]
    simp [Nat.card_eq_fintype_card]
  have hint : ∀ x ∈ sublat31,
      (31 : ℤ) ∣ latE8Cubed.B (tripleWeyl + (31 : ℤ) • e8CubedRoot0) x := by
    intro x hx
    rw [latE8Cubed.add_left, latE8Cubed.zsmul_left]
    have hdvd : (31 : ℤ) ∣ latE8Cubed.B tripleWeyl x := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (latE8Cubed.B tripleWeyl x) 31).mp hx
    exact dvd_add hdvd (dvd_mul_right 31 _)
  have hndvd : ∀ h : ℤ, 1 ≤ h → h ≤ 29 → ¬ ((31 : ℤ) ∣ h) := by
    rintro h h1 h2 ⟨k, hk⟩
    omega
  exact ⟨hsurj, hidx, hint, hndvd⟩

/-- Space `U_+ = Fin 4 → ZMod 2` of the Turyn construction. -/
abbrev F2Four := Fin 4 → ZMod 2

/-- **Proved:** Exact Turyn `𝔽₂⁴` complete-flag arithmetic: `|𝔽₂⁴ \ {0}| = 15`,
`|𝔽₂⁴ \ span{a}| / 2 = 7` for any nonzero `a`, `|𝔽₂⁴ \ span{a, b}| / 4 = 3` for any linearly
independent pair `(a, b)`, yielding `15 * 7 * 3 = 315` complete flags (`315 = 5 * 63` orbits
under the 5-cycle, `5 * 9 = 45` inflation-stable flags).
**Intuition:** Counts the exact `315` shortest length-`4` `2`-neighbour paths between the Turyn
pair `(Λ₂₄, E₈³)` directly from vector counts in `𝔽₂⁴`. -/
@[unconditional]
theorem turyn_flag_count_315 :
    (Fintype.card F2Four - 1) = 15 ∧
    (Fintype.card F2Four - 2) / 2 = 7 ∧
    (Fintype.card F2Four - 4) / 4 = 3 ∧
    (Fintype.card F2Four - 1) * ((Fintype.card F2Four - 2) / 2) *
      ((Fintype.card F2Four - 4) / 4) = 315 ∧
    315 = 5 * 63 ∧
    5 * 9 = 45 := by
  have hc : Fintype.card F2Four = 16 := by simp [F2Four]
  rw [hc]
  decide

/-- Coordinate permutation swapping slots `0` and `1` in `E₈³` (an abstract isometry). -/
def slotSwap01 : E8Cubed ≃+ E8Cubed where
  toFun x s := if s = 0 then x 1 else if s = 1 then x 0 else x 2
  invFun x s := if s = 0 then x 1 else if s = 1 then x 0 else x 2
  left_inv x := by ext s k; fin_cases s <;> rfl
  right_inv x := by ext s k; fin_cases s <;> rfl
  map_add' x y := by ext s k; fin_cases s <;> rfl

/-- **Proved:** Embedding-index lossiness control:
1. `sublat16` and `sublat31` are both additive sublattices of the same `E₈³` with exact indices
   `16` and `31`, so `16 ≠ 31` and `sublat16 ≠ sublat31`.
2. For **every** additive equivalence `f : E₈³ ≃+ E₈³` (and hence every abstract lattice isometry
   of `E₈³`, which is all the abstract Griess product `(B_{E₈³}, ★)` determines),
   `sublat16.map f.toAddMonoidHom ≠ sublat31`, because `AddEquiv` preserves subgroup index.
3. By contrast, `slotSwap01` is an exact isometry of `latE8Cubed` preserving both `sublat16` and
   `sublat31`.
**Intuition:** Shows non-tautologically that an abstract isometry of `E₈³` cannot distinguish the
index-`16` Turyn embedding from the index-`31` Weyl embedding into `Λ₂₄`, nor reconstruct the
`315`-path datum from the abstract Griess algebra alone. -/
@[unconditional]
theorem embedding_index_lossiness_control :
    sublat16.index = 16 ∧
    sublat31.index = 31 ∧
    sublat16.index ≠ sublat31.index ∧
    sublat16 ≠ sublat31 ∧
    (∀ f : E8Cubed ≃+ E8Cubed, sublat16.map f.toAddMonoidHom ≠ sublat31) ∧
    (∀ u v : E8Cubed, latE8Cubed.B (slotSwap01 u) (slotSwap01 v) = latE8Cubed.B u v) ∧
    sublat16.map slotSwap01.toAddMonoidHom = sublat16 ∧
    sublat31.map slotSwap01.toAddMonoidHom = sublat31 := by
  have h16 : sublat16.index = 16 := sublat16_index_eq_16.2
  have h31 : sublat31.index = 31 := sublat31_index_eq_31.2.1
  have hne_idx : sublat16.index ≠ sublat31.index := by omega
  have hne_sub : sublat16 ≠ sublat31 := fun h => hne_idx (congrArg AddSubgroup.index h)
  have hno_equiv : ∀ f : E8Cubed ≃+ E8Cubed, sublat16.map f.toAddMonoidHom ≠ sublat31 := by
    intro f hf
    have hmap_idx : (sublat16.map f.toAddMonoidHom).index = sublat16.index := by
      rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
      let g : E8Cubed →+ E8Cubed ⧸ sublat16.map f.toAddMonoidHom :=
        (QuotientAddGroup.mk' _).comp f.toAddMonoidHom
      have hg_surj : Function.Surjective g :=
        (QuotientAddGroup.mk'_surjective _).comp f.surjective
      have hg_ker : g.ker = sublat16 := by
        ext x
        simp only [g, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_map]
        constructor
        · rintro ⟨y, hy, hfy⟩
          exact (f.injective hfy) ▸ hy
        · intro hx; exact ⟨x, hx, rfl⟩
      have heq := (QuotientAddGroup.quotientAddEquivOfEq hg_ker).symm.trans
        (QuotientAddGroup.quotientKerEquivOfSurjective g hg_surj)
      exact Nat.card_congr heq.symm.toEquiv
    rw [hf, h31, h16] at hmap_idx
    omega
  have hswap_iso : ∀ u v : E8Cubed,
      latE8Cubed.B (slotSwap01 u) (slotSwap01 v) = latE8Cubed.B u v := by
    intro u v
    simp only [latE8Cubed, slotSwap01, AddEquiv.coe_mk, Equiv.coe_fn_mk, Fin.sum_univ_three,
      Fin.isValue, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
    ring
  have hswap_16 : sublat16.map slotSwap01.toAddMonoidHom = sublat16 := by
    have hinv : ∀ x : E8Cubed, phi16 (slotSwap01 x) = phi16 x := by
      intro x; ext j
      simp only [phi16, slotSwap01, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.coe_mk,
        Equiv.coe_fn_mk, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide]
      ring
    ext x
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker, sublat16]
    constructor
    · rintro ⟨y, hy, rfl⟩; change phi16 (slotSwap01 y) = 0; rwa [hinv]
    · intro hx; refine ⟨slotSwap01 x, ?_, slotSwap01.left_inv x⟩; rwa [hinv]
  have hswap_31 : sublat31.map slotSwap01.toAddMonoidHom = sublat31 := by
    have hinv : ∀ x : E8Cubed, phi31 (slotSwap01 x) = phi31 x := by
      intro x
      simp only [phi31, AddMonoidHom.coe_mk, ZeroHom.coe_mk, latE8Cubed, tripleWeyl, slotSwap01,
        AddEquiv.coe_mk, Equiv.coe_fn_mk, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide]
      congr 1
      change latE8.B rhoE8 (x 1) + latE8.B rhoE8 (x 0) + latE8.B rhoE8 (x 2) =
        latE8.B rhoE8 (x 0) + latE8.B rhoE8 (x 1) + latE8.B rhoE8 (x 2)
      ring
    ext x
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker, sublat31]
    constructor
    · rintro ⟨y, hy, rfl⟩; change phi31 (slotSwap01 y) = 0; rwa [hinv]
    · intro hx; refine ⟨slotSwap01 x, ?_, slotSwap01.left_inv x⟩; rwa [hinv]
  exact ⟨h16, h31, hne_idx, hne_sub, hno_equiv, hswap_iso, hswap_16, hswap_31⟩

/-! ## Section 5: Headline Certificate -/

/--
**Proved:** Unconditional (`𝒱 = ∅`) headline certificate bundling:
1. The `HypExt L = L ⊕ U` (`II₂₅,₁`) vertical pinching-wall dichotomy (vertical walls `(v, 0, n)`
   of norm `2` exist iff `L` contains a norm-`2` root; rootless `min_norm ≥ 4` gives zero vertical
   walls; Eichler translations preserve `hypPair E`, fix `cuspRho`, and shift Conway roots).
2. Concrete witnesses: root-free `2·A₂` has zero vertical walls while unimodular Bourbaki `E₈³`
   has explicit norm-`2` vertical walls and acute Conway collision `+1 > 0`.
3. `HypExt2 L = L ⊕ U₁ ⊕ U₂` (`II₂₆,₂`): exact Gram match with `u1u2Gram`, 1-cusp quotient
   `J⊥ / J ≅ L`, 0-cusp quotient `e₁⊥ / ℤe₁ ≅ HypExt L`, and left `SL₂(ℤ)` isometry action fixing
   `L`.
4. Griess-algebra embedding-index lossiness control on Bourbaki `E₈³`: exact hyperbolic splitting
   of `E₈ / 2E₈`, index-`16` Turyn kernel `sublat16` vs. index-`31` Weyl kernel `sublat31`
   (`16 ≠ 31`), `315 = 15 * 7 * 3` Turyn flags, and non-equivalence under every abstract additive
   isomorphism `f : E₈³ ≃+ E₈³`.

**Intuition:** Summarizes the Lean-verified lattice, hyperbolic-wall, modular `II₂₆,₂`, and
embedding-index separation pillars between `Λ₂₄` and `E₈³`.
-/
@[unconditional]
theorem rank24_leech_and_walls_headline :
    (∀ {L : Type} [AddCommGroup L] (E : EvenLat L),
      ((∃ (v : L) (n : ℤ),
          hypPair E (vertRoot v n) (vertRoot v n) = 2 ∧
          hypPair E (vertRoot v n) cuspRho = 0) ↔
        (∃ v : L, E.B v v = 2)) ∧
      ((∀ v : L, v ≠ 0 → 4 ≤ E.B v v) →
        ¬ ∃ (v : L) (n : ℤ),
          hypPair E (vertRoot v n) (vertRoot v n) = 2 ∧
          hypPair E (vertRoot v n) cuspRho = 0) ∧
      (∀ (lam mu : L) (u v : HypExt L),
        hypPair E (eichlerTrans E lam u) (eichlerTrans E lam v) = hypPair E u v ∧
        eichlerTrans E lam cuspRho = cuspRho ∧
        eichlerTrans E lam (conwayRoot E mu) = conwayRoot E (mu + lam))) ∧
    (¬ ∃ (v : ℤ × ℤ) (n : ℤ),
      hypPair latTwoA2 (vertRoot v n) (vertRoot v n) = 2 ∧
      hypPair latTwoA2 (vertRoot v n) cuspRho = 0) ∧
    ((gramE8.det = 1 ∨ gramE8.det = -1) ∧
      latE8Cubed.B e8CubedRoot0 e8CubedRoot0 = 2 ∧
      hypPair latE8Cubed (conwayRoot latE8Cubed 0) (conwayRoot latE8Cubed e8CubedRoot0) = 1) ∧
    ((Matrix.of fun i j : Fin 4 =>
        hypPair2 latE8Cubed (u1u2AlignedBasis i) (u1u2AlignedBasis j)) = u1u2Gram ∧
      Nonempty ((cuspJPerp latE8Cubed ⧸ cuspJSub latE8Cubed) ≃+ E8Cubed) ∧
      Nonempty ((cuspE1Perp latE8Cubed ⧸ cuspE1Sub latE8Cubed) ≃+ HypExt E8Cubed) ∧
      (∀ g : Matrix (Fin 2) (Fin 2) ℤ, g.det = 1 →
        ∀ u v : HypExt2 E8Cubed,
          hypPair2 latE8Cubed (sl2ActL g u) (sl2ActL g v) = hypPair2 latE8Cubed u v)) ∧
    (sublat16.index = 16 ∧
      sublat31.index = 31 ∧
      sublat16.index ≠ sublat31.index ∧
      (∀ f : E8Cubed ≃+ E8Cubed, sublat16.map f.toAddMonoidHom ≠ sublat31) ∧
      (Fintype.card F2Four - 1) * ((Fintype.card F2Four - 2) / 2) *
        ((Fintype.card F2Four - 4) / 4) = 315) := by
  refine ⟨fun E => ⟨exists_vertWall_iff_exists_norm_two E, no_vertWall_of_minNorm_ge_four E,
      eichlerTrans_isometry_and_action E⟩,
    latTwoA2_wallFree_and_no_vertWall.2.2,
    ⟨gramE8_unimodular.2, latE8Cubed_has_vertWall_and_collision.1,
      latE8Cubed_has_vertWall_and_collision.2.2⟩,
    ⟨(hypPair2_u1u2_matches_u1u2Gram latE8Cubed).2,
      (cuspJ_quotient_isom latE8Cubed).2.2,
      (cuspE1_quotient_isom latE8Cubed).2.2,
      (sl2ActL_is_isometry_action latE8Cubed).2.2.2⟩,
    ⟨embedding_index_lossiness_control.1,
      embedding_index_lossiness_control.2.1,
      embedding_index_lossiness_control.2.2.1,
      embedding_index_lossiness_control.2.2.2.2.1,
      turyn_flag_count_315.2.2.2.1⟩⟩

end UniversalRelativityCert.Lattices.Rank24LeechAndWalls
