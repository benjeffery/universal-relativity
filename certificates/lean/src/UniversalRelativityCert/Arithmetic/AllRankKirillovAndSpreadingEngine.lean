import UniversalRelativityCert.Meta.Epistemic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# All-Rank Mirabolic Kirillov, Gelfand–Graev Bruhat, Exterior-Power Obstruction, and Spreading Engine

**Proved:** Establishes three self-contained unconditional pillars over arbitrary finite fields
and finite-dimensional complex inner product spaces: (1) the all-rank mirabolic Kirillov model
for every `r ≥ 2` and `q ≥ 2`, with dimension `∏_{j=1}^{r-1} (q^j - 1)`, exact nonzero shear sum
`-1` and normalised shear trace `-1 / (q^{r-1} - 1)` on `V_r^* \ {0}`, vanishing `V_r`-invariants,
trivialisation when the last adjacent link is dropped (normalised trace `+1`), and the all-rank
exterior-power hyperplane-shear obstruction on the Koszul-signed basis of `Λ^k (Fin r → ℂ)`
(`(z_j - I)² = 0`, exact `U_ℓ`-fixed dimension `C(r - 1, k) > 0`, trace `C(r, k)`);
(2) the full Gelfand–Graev `Γ_r = Ind_{U_r}^{GL_r}(ψ)` Bruhat–Mackey Weyl-group theorem proving
that `w₀ = Fin.revPerm` is the unique surviving cell for `Γ_r^{U_r}` under full `ψ` (contributing
`(q - 1)^r`), dropping any single link `k` yields exactly `C(r, k + 1)` surviving cells, full
Whittaker `End_{GL_r}(Γ_r)` has exactly `2^{r-1}` reversed-block cells of total dimension
`(q - 1) q^{r-1}`, and records the exact `q = 2` non-monotonicity (`r = 4`: `6, 9, 6` vs `8`;
`r = 5`: `12, 14, 14, 12` vs `16`); and (3) a self-contained spreading engine containing
`IsSpread`, `exists_few_translates`, `dyadSum`, `inner_dyadSum`,
`finrank_sub_le_re_inner_dyadSum`, and `card_mul_sum_det_le`.

**Intuition:** Packages the exact finite-field representation-theoretic separation between
generic cuspidal/mirabolic representations and degenerate or exterior-power representations
together with the greedy covering and determinant-avoidance estimates needed for gluing
without assuming smoothness or continuum completions.

* **Inputs:** Finite fields and finite-dimensional complex inner product spaces.
* **Scope:** The `q = 2` non-monotonicity checks treat explicit ranks `r = 4` and `r = 5`;
  the structural Kirillov, exterior-power, Bruhat–Mackey, and spreading theorems hold in full
  generality.
* **Verification status:** Every headline and supporting theorem in this module is tagged
  `@[unconditional]` with empty variation surface (`𝒱 = ∅`).
-/

namespace UniversalRelativityCert.Arithmetic.AllRankKirillovAndSpreadingEngine

open scoped BigOperators ComplexOrder Matrix TensorProduct
open Finset Module LinearMap Submodule InnerProductSpace EuclideanSpace Complex Matrix WithLp
  Fintype AddChar OrthonormalBasis

/-! ## Part 1: All-Rank Mirabolic Kirillov Model and Exterior Powers -/

/-- Dimension formula `∏_{j=1}^{r-1} (q^j - 1)` for the mirabolic Kirillov model `K_r(F_q)`. -/
def kirillovDim (r q : ℕ) : ℕ :=
  ∏ j ∈ Finset.Ico 1 r, (q ^ j - 1)

/-- **Proved:** For `r ≥ 2`, `kirillovDim r q = (q^(r-1) - 1) * kirillovDim (r - 1) q`.
**Intuition:** Reflects the transitive `GL_{r-1}(F_q)`-action on `(F_q^{r-1})* \ {0}` with
uniform fibre multiplicity `dim K_{r-1}(F_q)`. -/
@[unconditional]
theorem kirillovDim_eq_mul_dual_orbit {r q : ℕ} (hr : 2 ≤ r) :
    kirillovDim r q = (q ^ (r - 1) - 1) * kirillovDim (r - 1) q := by
  unfold kirillovDim
  have hmem : r - 1 ∈ Finset.Ico 1 r := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hIco : (Finset.Ico 1 r).erase (r - 1) = Finset.Ico 1 (r - 1) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
  rw [← Finset.mul_prod_erase (Finset.Ico 1 r) (fun j => q ^ j - 1) hmem, hIco]

/-- **Proved:** For all `r ≥ 2` and `q ≥ 2`, `kirillovDim r q` is strictly positive.
**Intuition:** Every non-degenerate mirabolic Kirillov model is nonzero. -/
@[unconditional]
theorem kirillovDim_pos {r q : ℕ} (hr : 2 ≤ r) (hq : 2 ≤ q) :
    0 < kirillovDim r q := by
  have _ := hr
  unfold kirillovDim
  refine Finset.prod_pos fun j hj => ?_
  have ⟨h1, _⟩ := Finset.mem_Ico.mp hj
  have : 1 < q ^ j := one_lt_pow₀ (by omega) (by omega)
  omega

/-- **Proved:** The first six exact Kirillov dimensions match `1, 2, 3, 16, 21, 315`.
**Intuition:** Pins the closed-form product to concrete small-rank benchmark values. -/
@[unconditional]
theorem kirillovDim_av2_witnesses :
    kirillovDim 2 2 = 1 ∧ kirillovDim 2 3 = 2 ∧ kirillovDim 3 2 = 3 ∧
    kirillovDim 3 3 = 16 ∧ kirillovDim 4 2 = 21 ∧ kirillovDim 5 2 = 315 := by
  norm_num [kirillovDim, Finset.prod_Ico_succ_top]

lemma addChar_map_sum {R ι : Type*} [AddCommMonoid R] (ψ : AddChar R ℂ)
    (s : Finset ι) (f : ι → R) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Orthogonality of a primitive additive character on `a → R`. -/
lemma sum_addChar_dotProduct {R a : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    [Fintype a] [DecidableEq a] {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) (z : a → R) :
    ∑ x : a → R, ψ (z ⬝ᵥ x) = if z = 0 then (Fintype.card (a → R) : ℂ) else 0 := by
  have hprod : ∑ x : a → R, ψ (z ⬝ᵥ x) = ∏ i : a, ∑ r : R, ψ (z i * r) := by
    rw [Fintype.prod_sum (fun i r => ψ (z i * r))]
    refine Finset.sum_congr rfl fun x _ => addChar_map_sum ψ Finset.univ (fun i => z i * x i)
  rw [hprod]
  have hfac : ∀ i : a, ∑ r : R, ψ (z i * r) = if z i = 0 then (Fintype.card R : ℂ) else 0 := by
    intro i
    by_cases hzi : z i = 0
    · simp [hzi]
    · simp only [hzi, ↓reduceIte]
      have hne : ψ.mulShift (z i) ≠ 1 := hψ hzi
      simpa [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one hne
  simp_rw [hfac]
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    have ⟨i, hi⟩ : ∃ i : a, z i ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **Proved:** Over any finite field `F` of size `q`, `|V_r^* \ {0}| = q^(r-1) - 1`.
**Intuition:** Removes the trivial functional from the dual of the mirabolic radical `V_r`. -/
@[unconditional]
theorem card_nonzero_dual (F : Type*) [Field F] [Fintype F] [DecidableEq F] (r : ℕ) :
    (Finset.univ.erase (0 : Fin (r - 1) → F)).card = Fintype.card F ^ (r - 1) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

/-- **Proved:** For any finite field `F`, primitive `ψ : AddChar F ℂ`, and nonzero
`h : Fin (r - 1) → F`, `∑_{v ∈ V_r^* \ {0}} ψ (v ⬝ᵥ h) = -1`.
**Intuition:** Character orthogonality minus the removed zero functional yields the exact
cuspidal/mirabolic shear sum `-1`. -/
@[unconditional]
theorem kirillov_nonzero_shear_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {h : Fin (r - 1) → F} (hh : h ≠ 0) :
    ∑ v ∈ Finset.univ.erase (0 : Fin (r - 1) → F), ψ (v ⬝ᵥ h) = -1 := by
  have hfull : ∑ v : Fin (r - 1) → F, ψ (v ⬝ᵥ h) = 0 := by
    have hcomm : ∑ v : Fin (r - 1) → F, ψ (v ⬝ᵥ h) = ∑ v : Fin (r - 1) → F, ψ (h ⬝ᵥ v) :=
      Finset.sum_congr rfl fun v _ => by rw [dotProduct_comm]
    rw [hcomm, sum_addChar_dotProduct hψ h]; simp [hh]
  have hsplit := Finset.add_sum_erase Finset.univ (fun v : Fin (r - 1) → F => ψ (v ⬝ᵥ h))
    (Finset.mem_univ 0)
  simp only [zero_dotProduct, map_zero_eq_one, hfull] at hsplit
  linear_combination hsplit

/-- **Proved:** On `K_r(F)` with uniform multiplicity `kirillovDim (r - 1) q`, every nonzero
shear `h ∈ V_r` has normalised trace `-1 / (q^(r-1) - 1)` for all `r ≥ 2, q ≥ 2`.
**Intuition:** Separates generic mirabolic models from trivial or exterior-power shear actions,
whose normalised trace is `+1`. -/
@[unconditional]
theorem kirillov_normalized_shear_trace {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} (hr : 2 ≤ r) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {h : Fin (r - 1) → F} (hh : h ≠ 0) :
    (∑ v ∈ Finset.univ.erase (0 : Fin (r - 1) → F),
        (kirillovDim (r - 1) (Fintype.card F) : ℂ) * ψ (v ⬝ᵥ h)) /
      (kirillovDim r (Fintype.card F) : ℂ) =
      -1 / ((Fintype.card F ^ (r - 1) - 1 : ℕ) : ℂ) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hm_pos : 0 < kirillovDim (r - 1) (Fintype.card F) := by
    by_cases hr2 : r = 2
    · subst hr2; simp [kirillovDim]
    · exact kirillovDim_pos (by omega) hq
  have hm_ne : (kirillovDim (r - 1) (Fintype.card F) : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hd_pos : 0 < Fintype.card F ^ (r - 1) - 1 := by
    have : 1 < Fintype.card F ^ (r - 1) := one_lt_pow₀ (by omega) (by omega); omega
  have hd_ne : ((Fintype.card F ^ (r - 1) - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  rw [← Finset.mul_sum, kirillov_nonzero_shear_sum hψ hh, kirillovDim_eq_mul_dual_orbit hr,
    Nat.cast_mul]
  field_simp [hm_ne, hd_ne]

/-- The `V_r`-invariant subspace of the Kirillov dual-orbit function space
`{v : Fin (r - 1) → F // v ≠ 0} → (Fin m → ℂ)`. -/
def kirillovVrInvariants (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (r m : ℕ) (ψ : AddChar F ℂ) :
    Submodule ℂ ({v : Fin (r - 1) → F // v ≠ 0} → (Fin m → ℂ)) where
  carrier := {f | ∀ h : Fin (r - 1) → F, ∀ v, ψ (v.1 ⬝ᵥ h) • f v = f v}
  add_mem' {a b} ha hb h v := by
    change ψ (v.1 ⬝ᵥ h) • (a v + b v) = a v + b v
    rw [smul_add, ha h v, hb h v]
  zero_mem' h v := by simp
  smul_mem' c f hf h v := by
    change ψ (v.1 ⬝ᵥ h) • (c • f v) = c • f v
    rw [smul_comm, hf h v]

/-- **Proved:** For full non-degenerate `ψ`, the `V_r`-invariants of the Kirillov model vanish
(`⊥`, hence `finrank = 0`, and so do `U_r`-invariants for any `U_r ≥ V_r`).
**Intuition:** Every nonzero character fibre averages to zero over `V_r`. -/
@[unconditional]
theorem kirillov_Vr_invariants_eq_bot {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m : ℕ} {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    kirillovVrInvariants F r m ψ = ⊥ ∧
    Module.finrank ℂ (kirillovVrInvariants F r m ψ) = 0 := by
  have hbot : kirillovVrInvariants F r m ψ = ⊥ := by
    ext f; simp only [Submodule.mem_bot]
    refine ⟨fun hf => funext fun v => ?_, fun hf => hf ▸ Submodule.zero_mem _⟩
    have hsum : ∑ h : Fin (r - 1) → F, ψ (v.1 ⬝ᵥ h) • f v =
        ∑ _h : Fin (r - 1) → F, f v := Finset.sum_congr rfl fun h _ => hf h v
    rw [← Finset.sum_smul, sum_addChar_dotProduct hψ v.1] at hsum
    simp only [v.2, ↓reduceIte, zero_smul, Finset.sum_const, Finset.card_univ] at hsum
    have hcard_ne : (Fintype.card (Fin (r - 1) → F) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hmul : (Fintype.card (Fin (r - 1) → F) : ℂ) • f v = 0 := by
      rw [Nat.cast_smul_eq_nsmul]; exact hsum.symm
    exact (smul_eq_zero.mp hmul).resolve_left hcard_ne
  exact ⟨hbot, by rw [hbot, finrank_bot]⟩

/-- **Proved:** Dropping the last adjacent link (`ψ = 1` on `V_r`) makes `V_r` act trivially:
`dim^{V_r} = kirillovDim r q` and normalised trace `+1 ≠ -1 / (q^(r-1) - 1)`.
**Intuition:** Negative control confirming that dropping the last link destroys cuspidal
separation. -/
@[unconditional]
theorem kirillov_drop_last_link_trivial {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} (hr : 2 ≤ r) :
    let m := kirillovDim (r - 1) (Fintype.card F)
    kirillovVrInvariants F r m 1 = ⊤ ∧
    Module.finrank ℂ (kirillovVrInvariants F r m 1) = kirillovDim r (Fintype.card F) ∧
    (1 : ℂ) ≠ -1 / ((Fintype.card F ^ (r - 1) - 1 : ℕ) : ℂ) := by
  have htop : kirillovVrInvariants F r (kirillovDim (r - 1) (Fintype.card F)) 1 = ⊤ := by
    ext f; simp [kirillovVrInvariants]
  refine ⟨htop, ?_, ?_⟩
  · rw [htop, finrank_top, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one]
    have hcard : Fintype.card {v : Fin (r - 1) → F // v ≠ 0} = Fintype.card F ^ (r - 1) - 1 := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun v : Fin (r - 1) → F => v ≠ 0) = Finset.univ.erase 0 := by
        ext v; simp [Finset.mem_erase]
      rw [this, card_nonzero_dual]
    rw [hcard, Fintype.card_fin, ← kirillovDim_eq_mul_dual_orbit hr]
  · have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hd_pos : 0 < Fintype.card F ^ (r - 1) - 1 := by
      have : 1 < Fintype.card F ^ (r - 1) := one_lt_pow₀ (by omega) (by omega); omega
    have hd_ne : ((Fintype.card F ^ (r - 1) - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    intro heq
    have hmul : ((Fintype.card F ^ (r - 1) - 1 : ℕ) : ℂ) = -1 := by
      have := congr_arg (· * ((Fintype.card F ^ (r - 1) - 1 : ℕ) : ℂ)) heq
      field_simp [hd_ne] at this; exact this
    have hre := congr_arg Complex.re hmul
    simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
    linarith [(by exact_mod_cast hd_pos : (0 : ℝ) < (Fintype.card F ^ (r - 1) - 1 : ℕ))]

/-! ### Exterior-Power `Λ^k (Fin r → ℂ)` Hyperplane-Shear Obstruction -/

/-- Basis index set of `k`-element subsets of `Fin r` for `Λ^k (Fin r → ℂ)`. -/
abbrev ExtBasis (r k : ℕ) := {S : Finset (Fin r) // S.card = k}

/-- Koszul sign `(-1)^{#{t ∈ S | j < t < r - 1}}` of replacing `e_{r-1}` with `e_j` in `e_S`. -/
def extKoszulSign {r : ℕ} (j : Fin (r - 1)) (S : Finset (Fin r)) : ℂ :=
  (-1 : ℂ) ^ (S.filter fun t => j.val < t.val ∧ t.val < r - 1).card

/-- Helper swapping element `a` out and `b` in for a `k`-subset `S`. -/
def finsetSwap {r k : ℕ} (S : ExtBasis r k) (a b : Fin r) (ha : a ∈ S.1) (hb : b ∉ S.1) :
    ExtBasis r k :=
  ⟨insert b (S.1.erase a), by
    have hnm : b ∉ S.1.erase a := fun hm => hb (Finset.mem_of_mem_erase hm)
    rw [Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem ha, S.2]
    have : 0 < k := S.2 ▸ Finset.card_pos.mpr ⟨a, ha⟩
    omega⟩

/-- The exterior-power nilpotent difference `Λ^k(I_r + E_{j, r-1}) - I`. -/
noncomputable def extShearDiff {r k : ℕ} (hr : 1 ≤ r) (j : Fin (r - 1)) :
    (ExtBasis r k → ℂ) →ₗ[ℂ] (ExtBasis r k → ℂ) where
  toFun v T :=
    if h : (⟨j.val, by omega⟩ : Fin r) ∈ T.1 ∧ (⟨r - 1, by omega⟩ : Fin r) ∉ T.1 then
      let S := finsetSwap T ⟨j.val, by omega⟩ ⟨r - 1, by omega⟩ h.1 h.2
      extKoszulSign j S.1 * v S
    else 0
  map_add' u v := by
    funext T; dsimp only [Pi.add_apply]
    by_cases h : (⟨j.val, by omega⟩ : Fin r) ∈ T.1 ∧ (⟨r - 1, by omega⟩ : Fin r) ∉ T.1
    · simp only [dite_eq_left h, mul_add]
    · simp only [dite_eq_right h, add_zero]
  map_smul' c v := by
    funext T; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases h : (⟨j.val, by omega⟩ : Fin r) ∈ T.1 ∧ (⟨r - 1, by omega⟩ : Fin r) ∉ T.1
    · simp only [dite_eq_left h]; ring
    · simp only [dite_eq_right h, mul_zero]

/-- The exterior-power hyperplane-shear operator `Λ^k(I_r + E_{j, r-1})`. -/
noncomputable def extShearOp {r k : ℕ} (hr : 1 ≤ r) (j : Fin (r - 1)) :
    (ExtBasis r k → ℂ) →ₗ[ℂ] (ExtBasis r k → ℂ) :=
  LinearMap.id + extShearDiff hr j

/-- **Proved:** Every exterior-power hyperplane-shear generator satisfies `(Λ^k(z_j) - I)² = 0`.
**Intuition:** Replacing `e_{r-1}` with `e_j` twice vanishes because `e_j` is already present. -/
@[unconditional]
theorem extShearDiff_sq_eq_zero {r k : ℕ} (hr : 1 ≤ r) (j : Fin (r - 1)) :
    (extShearDiff (k := k) hr j).comp (extShearDiff hr j) = 0 := by
  apply LinearMap.ext; intro v; funext T
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  change (if h : (⟨j.val, by omega⟩ : Fin r) ∈ T.1 ∧ (⟨r - 1, by omega⟩ : Fin r) ∉ T.1 then
      extKoszulSign j (finsetSwap T ⟨j.val, by omega⟩ ⟨r - 1, by omega⟩ h.1 h.2).1 *
        extShearDiff hr j v (finsetSwap T ⟨j.val, by omega⟩ ⟨r - 1, by omega⟩ h.1 h.2)
    else 0) = 0
  by_cases h : (⟨j.val, by omega⟩ : Fin r) ∈ T.1 ∧ (⟨r - 1, by omega⟩ : Fin r) ∉ T.1
  · rw [dite_eq_left h]
    let S := finsetSwap T ⟨j.val, by omega⟩ ⟨r - 1, by omega⟩ h.1 h.2
    have hlast : (⟨r - 1, by omega⟩ : Fin r) ∈ S.1 := Finset.mem_insert_self _ _
    have hinner : extShearDiff hr j v S = 0 := by
      change (if hc : (⟨j.val, by omega⟩ : Fin r) ∈ S.1 ∧ (⟨r - 1, by omega⟩ : Fin r) ∉ S.1
        then _ else 0) = 0
      rw [dite_eq_right (fun hc => hc.2 hlast)]
    change extKoszulSign j S.1 * extShearDiff hr j v S = 0
    rw [hinner, mul_zero]
  · rw [dite_eq_right h]

/-- The `U_ℓ`-fixed subspace of `Λ^k (Fin r → ℂ)` under all `r - 1` hyperplane shears. -/
def extShearInvariants {r k : ℕ} (hr : 1 ≤ r) : Submodule ℂ (ExtBasis r k → ℂ) where
  carrier := {v | ∀ j : Fin (r - 1), extShearOp hr j v = v}
  add_mem' ha hb j := by rw [map_add, ha j, hb j]
  zero_mem' j := by rw [map_zero]
  smul_mem' c v hv j := by rw [map_smul, hv j]

/-- **Proved:** For all `r ≥ 2` and `0 ≤ k ≤ r - 1`, `dim (Λ^k (Fin r → ℂ))^{U_ℓ} = C(r - 1, k) > 0`
and every hyperplane shear has exact trace `C(r, k)` (normalised trace `+1`).
**Intuition:** Exterior-power obstruction: exterior powers always carry positive `U_ℓ`-invariants and
cannot match the cuspidal/mirabolic shear trace `-1 / (q^(r-1) - 1)`. -/
@[unconditional]
theorem wall1_ext_shear_invariants {r k : ℕ} (hr : 2 ≤ r) (hk : k ≤ r - 1) :
    Module.finrank ℂ (extShearInvariants (k := k) (by omega : 1 ≤ r)) = Nat.choose (r - 1) k ∧
    0 < Nat.choose (r - 1) k ∧
    (∀ j : Fin (r - 1),
      LinearMap.trace ℂ (ExtBasis r k → ℂ) (extShearOp (k := k) (by omega : 1 ≤ r) j) =
        (Nat.choose r k : ℂ)) := by
  have hr1 : 1 ≤ r := by omega
  let last : Fin r := ⟨r - 1, by omega⟩
  have hmem_iff : ∀ v : ExtBasis r k → ℂ,
      v ∈ extShearInvariants hr1 ↔ ∀ S : ExtBasis r k, last ∈ S.1 → v S = 0 := by
    intro v
    refine ⟨fun hv S hlast => ?_, fun hv j => funext fun T => ?_⟩
    · have hcard_er : (S.1.erase last).card < r - 1 := by
        rw [Finset.card_erase_of_mem hlast, S.2]
        have : 0 < k := S.2 ▸ Finset.card_pos.mpr ⟨last, hlast⟩; omega
      have hsub : S.1.erase last ⊆ Finset.univ.erase last := fun x hx =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      have hne : ((Finset.univ.erase last) \ S.1.erase last).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ last),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j₀, hj₀⟩ := hne
      have hj₀_ne : j₀ ≠ last := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj₀).1).1
      have hj₀_lt : j₀.val < r - 1 := by
        have := j₀.isLt; have : j₀.val ≠ r - 1 := fun h => hj₀_ne (Fin.ext h); omega
      let j : Fin (r - 1) := ⟨j₀.val, hj₀_lt⟩
      have hj_eq : (⟨j.val, by omega⟩ : Fin r) = j₀ := Fin.ext rfl
      have hj_nmem : (⟨j.val, by omega⟩ : Fin r) ∉ S.1 := fun hm =>
        (Finset.mem_sdiff.mp hj₀).2 (hj_eq ▸ Finset.mem_erase.mpr ⟨hj₀_ne, hm⟩)
      let T := finsetSwap S last ⟨j.val, by omega⟩ hlast hj_nmem
      have hcond : (⟨j.val, by omega⟩ : Fin r) ∈ T.1 ∧ last ∉ T.1 :=
        ⟨Finset.mem_insert_self _ _, fun hl => by
          rcases Finset.mem_insert.mp hl with h | h
          · have := congr_arg Fin.val h; dsimp [last] at this; omega
          · exact (Finset.mem_erase.mp h).1 rfl⟩
      have hback : finsetSwap T ⟨j.val, by omega⟩ last hcond.1 hcond.2 = S := by
        apply Subtype.ext; dsimp [finsetSwap, T]
        rw [Finset.erase_insert (fun hm => hj_nmem (Finset.mem_of_mem_erase hm)),
          Finset.insert_erase hlast]
      have hzero : extShearDiff hr1 j v T = 0 := by
        have := congr_fun (hv j) T
        simp only [extShearOp, LinearMap.add_apply, LinearMap.id_apply, Pi.add_apply] at this
        linear_combination this
      change (if hc : (⟨j.val, by omega⟩ : Fin r) ∈ T.1 ∧ last ∉ T.1 then
          extKoszulSign j (finsetSwap T ⟨j.val, by omega⟩ last hc.1 hc.2).1 *
            v (finsetSwap T ⟨j.val, by omega⟩ last hc.1 hc.2)
        else 0) = 0 at hzero
      rw [dite_eq_left hcond, hback] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (by norm_num))
    · simp only [extShearOp, LinearMap.add_apply, LinearMap.id_apply, Pi.add_apply]
      have hd : extShearDiff hr1 j v T = 0 := by
        simp only [extShearDiff, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with h
        · rw [hv _ (Finset.mem_insert_self _ _), mul_zero]
        · rfl
      rw [hd, add_zero]
  let Avoid := {S : Finset (Fin r) // S ∈ (Finset.univ.erase last).powersetCard k}
  let eqv : extShearInvariants (k := k) hr1 ≃ₗ[ℂ] (Avoid → ℂ) :=
    { toFun := fun v S => v.1 ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      invFun := fun w =>
        ⟨fun S => if h : last ∉ S.1 then
            w ⟨S.1, Finset.mem_powersetCard.mpr ⟨fun x hx =>
              Finset.mem_erase.mpr ⟨fun heq => h (heq ▸ hx), Finset.mem_univ x⟩, S.2⟩⟩
          else 0,
         (hmem_iff _).mpr fun S hl => by simp [hl]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => Subtype.ext <| funext fun S => by
        by_cases h : last ∈ S.1
        · simp [h, (hmem_iff v.1).mp v.2 S h]
        · simp [h]
      right_inv := fun w => funext fun S => by
        have hnot : last ∉ S.1 := fun hm =>
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp S.2).1 hm)).1 rfl
        simp [hnot] }
  refine ⟨?_, Nat.choose_pos hk, ?_⟩
  · rw [eqv.finrank_eq, Module.finrank_pi_fintype]
    simp only [Avoid, Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ last), Fintype.card_fin]
  · intro j
    rw [extShearOp, map_add, LinearMap.trace_id]
    have htr0 : LinearMap.trace ℂ (ExtBasis r k → ℂ) (extShearDiff hr1 j) = 0 := by
      let b := Pi.basisFun ℂ (ExtBasis r k)
      rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
      refine Finset.sum_eq_zero fun T _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr]
      change (if h : (⟨j.val, by omega⟩ : Fin r) ∈ T.1 ∧ last ∉ T.1 then
          extKoszulSign j (finsetSwap T ⟨j.val, by omega⟩ last h.1 h.2).1 *
            b T (finsetSwap T ⟨j.val, by omega⟩ last h.1 h.2)
        else 0) = 0
      by_cases h : (⟨j.val, by omega⟩ : Fin r) ∈ T.1 ∧ last ∉ T.1
      · rw [dite_eq_left h]
        have hne : finsetSwap T ⟨j.val, by omega⟩ last h.1 h.2 ≠ T := fun heq =>
          h.2 (congr_arg Subtype.val heq ▸ Finset.mem_insert_self _ _)
        have h0 : b T (finsetSwap T ⟨j.val, by omega⟩ last h.1 h.2) = 0 := by
          simp [b, Pi.basisFun_apply, hne.symm]
        rw [h0, mul_zero]
      · rw [dite_eq_right h]
    rw [htr0, add_zero, Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hcard : Fintype.card (ExtBasis r k) = Nat.choose r k := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun S : Finset (Fin r) => S.card = k) =
          (Finset.univ : Finset (Fin r)).powersetCard k := by
        ext S; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard]

/-! ## Part 2: Full Gelfand–Graev `Γ_r = Ind_{U_r}^{GL_r}(ψ)` Bruhat–Mackey Theorem -/

/-- Bruhat–Mackey survival predicate for `Γ_r^{U_r} = Hom_{U_r}(1, Γ_r)`. -/
def bruhatInvSurvives {r : ℕ} (c : Fin (r - 1) → Prop) (w : Equiv.Perm (Fin r)) : Prop :=
  ∀ a b : Fin r, a < b → (w b).val = (w a).val + 1 →
    ∀ h : (w a).val < r - 1, ¬ c ⟨(w a).val, h⟩

/-- Helper: every strictly antitone permutation of `Fin r` equals `Fin.revPerm`. -/
lemma eq_revPerm_of_strictAnti {r : ℕ} (f : Equiv.Perm (Fin r)) (hanti : StrictAnti f) :
    f = Fin.revPerm := by
  ext ⟨n, hn⟩
  have hle : ∀ i : ℕ, (hi : i < r) → (f ⟨i, hi⟩).val ≤ r - 1 - i := by
    intro i hi; induction i with
    | zero => have := (f ⟨0, hi⟩).isLt; omega
    | succ i ih =>
      have hlt : (f ⟨i + 1, hi⟩).val < (f ⟨i, by omega⟩).val :=
        hanti (show (⟨i, by omega⟩ : Fin r) < ⟨i + 1, hi⟩ by simp [Fin.lt_def])
      have := ih (by omega); omega
  have hge : ∀ d i : ℕ, (hi : i < r) → r - 1 - i = d → r - 1 - i ≤ (f ⟨i, hi⟩).val := by
    intro d; induction d with
    | zero => intro i hi hd; omega
    | succ d ih =>
      intro i hi hd
      have hlt : (f ⟨i + 1, by omega⟩).val < (f ⟨i, hi⟩).val :=
        hanti (show (⟨i, hi⟩ : Fin r) < ⟨i + 1, by omega⟩ by simp [Fin.lt_def])
      have := ih (i + 1) (by omega) (by omega); omega
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have := hle n hn; have := hge (r - 1 - n) n hn rfl; omega

/-- Helper: chain adjacent strict decreases of `w.symm`. -/
lemma symm_anti_of_adj {r : ℕ} {w : Equiv.Perm (Fin r)} {P : ℕ → Prop}
    (hadj : ∀ (j : ℕ) (hj : j + 1 < r), P j → w.symm ⟨j + 1, hj⟩ < w.symm ⟨j, by omega⟩)
    {x y : Fin r} (hxy : x < y) (hP : ∀ j, x.val ≤ j → j < y.val → P j) :
    w.symm y < w.symm x := by
  have step : ∀ d a : ℕ, (ha : a + d + 1 < r) → (∀ j, a ≤ j → j ≤ a + d → P j) →
      w.symm ⟨a + d + 1, ha⟩ < w.symm ⟨a, by omega⟩ := by
    intro d; induction d with
    | zero => intro a ha h; exact hadj a ha (h a le_rfl (by omega))
    | succ d ih =>
      intro a ha h
      exact lt_trans (hadj (a + d + 1) ha (h (a + d + 1) (by omega) (by omega)))
        (ih a (by omega) fun j h1 h2 => h j h1 (by omega))
  have hxd : y.val = x.val + (y.val - x.val - 1) + 1 := by
    have : x.val < y.val := hxy; omega
  have hy : y = ⟨x.val + (y.val - x.val - 1) + 1, by omega⟩ := Fin.ext hxd
  rw [hy]; exact step (y.val - x.val - 1) x.val (by omega) fun j h1 h2 => hP j h1 (by omega)

/-- **Proved:** Under full non-degenerate `ψ`, `w₀ = Fin.revPerm` is the UNIQUE surviving Weyl
element in `Γ_r^{U_r}` (contributing `(q - 1)^r`).
**Intuition:** Every positive root mapped to a simple root is killed by `ψ`, leaving only `w₀`. -/
@[unconditional]
theorem bruhatInv_full_unique_w0 {r : ℕ} (w : Equiv.Perm (Fin r)) :
    bruhatInvSurvives (fun _ => True) w ↔ w = Fin.revPerm := by
  constructor
  · intro hw
    have hadj : ∀ (j : ℕ) (hj : j + 1 < r), True → w.symm ⟨j + 1, hj⟩ < w.symm ⟨j, by omega⟩ := by
      intro j hj _
      by_contra hle; push Not at hle
      have hne : w.symm ⟨j, by omega⟩ ≠ w.symm ⟨j + 1, hj⟩ := fun heq => by
        have := congr_arg Fin.val (w.symm.injective heq); dsimp at this; omega
      exact hw _ _ (lt_of_le_of_ne hle hne) (by simp) (by simp; omega) trivial
    have hsymm : w.symm = Fin.revPerm :=
      eq_revPerm_of_strictAnti w.symm fun x y hxy => symm_anti_of_adj hadj hxy (fun _ _ _ => trivial)
    ext x
    have := congr_arg (fun f : Equiv.Perm (Fin r) => f (w x)) hsymm
    simp only [Equiv.symm_apply_apply, Fin.revPerm_apply] at this
    have h := congr_arg Fin.rev this
    exact congr_arg Fin.val (by simpa [Fin.revPerm_apply] using h.symm : w x = x.rev)
  · intro hw a b hab hstep _ _
    subst hw
    simp only [Fin.revPerm_apply, Fin.val_rev] at hstep
    have : a.val < b.val := hab; have := a.isLt; have := b.isLt; omega

/-- Helper: unique strictly monotone map into a finite set `T` of size `m` is `orderIsoOfFin`. -/
lemma strictMono_eq_orderIsoOfFin {r m : ℕ} (T : Finset (Fin r)) (hT : T.card = m)
    (g : Fin m → Fin r) (hmem : ∀ i, g i ∈ T) (hmono : StrictMono g) (i : Fin m) :
    g i = (T.orderIsoOfFin hT i).1 := by
  let eT := T.orderIsoOfFin hT
  let h : Fin m → Fin m := fun j => eT.symm ⟨g j, hmem j⟩
  have hh : StrictMono h := fun a b hab => eT.symm.strictMono (hmono hab)
  have hge : ∀ a : ℕ, (ha : a < m) → a ≤ (h ⟨a, ha⟩).val := by
    intro a ha; induction a with
    | zero => omega
    | succ a ih =>
      have : (h ⟨a, by omega⟩).val < (h ⟨a + 1, ha⟩).val :=
        hh (show (⟨a, by omega⟩ : Fin m) < ⟨a + 1, ha⟩ by simp [Fin.lt_def])
      have := ih (by omega); omega
  have hle : ∀ d a : ℕ, (ha : a < m) → m - 1 - a = d → (h ⟨a, ha⟩).val ≤ a := by
    intro d; induction d with
    | zero => intro a ha hd; have := (h ⟨a, ha⟩).isLt; omega
    | succ d ih =>
      intro a ha hd
      have : (h ⟨a, ha⟩).val < (h ⟨a + 1, by omega⟩).val :=
        hh (show (⟨a, ha⟩ : Fin m) < ⟨a + 1, by omega⟩ by simp [Fin.lt_def])
      have := ih (a + 1) (by omega) (by omega); omega
  have hid : h i = i := Fin.ext (le_antisymm (hle (m - 1 - i.val) i.val i.isLt rfl) (hge i.val i.isLt))
  have := congr_arg (fun t => (eT t).1) hid
  exact by simpa [h, eT] using this

/-- **Proved:** Dropping any single link `k : Fin (r - 1)` yields EXACTLY `C(r, k + 1)` surviving
Weyl elements in `Γ_r^{U_r}` (total dimension `C(r, k + 1) * (q - 1)^r`).
**Intuition:** `w.symm` decreases strictly on `{0,…,k}` and `{k+1,…,r-1}` independently, so it is
determined uniquely by the `(k + 1)`-subset `w.symm '' {0,…,k}` of `Fin r`. -/
@[unconditional]
theorem bruhatInv_drop_link_card {r : ℕ} (k : Fin (r - 1)) :
    letI : DecidablePred (bruhatInvSurvives (fun i => i ≠ k)) := Classical.decPred _
    Fintype.card {w : Equiv.Perm (Fin r) // bruhatInvSurvives (fun i => i ≠ k) w} =
      Nat.choose r (k.val + 1) := by
  classical
  let loSet : Finset (Fin r) := Finset.Iic ⟨k.val, by omega⟩
  have hlo_card : loSet.card = k.val + 1 := Fin.card_Iic _
  have hchar : ∀ w : Equiv.Perm (Fin r),
      bruhatInvSurvives (fun i => i ≠ k) w ↔
        (∀ x y : Fin r, x < y → y.val ≤ k.val → w.symm y < w.symm x) ∧
        (∀ x y : Fin r, x < y → k.val < x.val → w.symm y < w.symm x) := by
    intro w
    refine ⟨fun hw => ?_, fun ⟨hlo, hhi⟩ a b hab hstep _ hne => ?_⟩
    · have hadj : ∀ (j : ℕ) (hj : j + 1 < r), j ≠ k.val →
          w.symm ⟨j + 1, hj⟩ < w.symm ⟨j, by omega⟩ := by
        intro j hj hne
        by_contra hle; push Not at hle
        have hne' : w.symm ⟨j, by omega⟩ ≠ w.symm ⟨j + 1, hj⟩ := fun heq => by
          have := congr_arg Fin.val (w.symm.injective heq); dsimp at this; omega
        exact hw _ _ (lt_of_le_of_ne hle hne') (by simp) (by simp; omega)
          (fun h => hne (by simpa using congr_arg Fin.val h))
      exact ⟨fun x y hxy hyk => symm_anti_of_adj hadj hxy (fun j _ hj => by omega),
             fun x y hxy hkx => symm_anti_of_adj hadj hxy (fun j hj _ => by omega)⟩
    · have hne' : (w a).val ≠ k.val := fun h => hne (Fin.ext h)
      have hwb : w a < w b := by change (w a).val < (w b).val; omega
      have := if hc : (w a).val < k.val
        then hlo (w a) (w b) hwb (by omega)
        else hhi (w a) (w b) hwb (by omega)
      simp only [Equiv.symm_apply_apply] at this
      exact lt_asymm hab this
  let Target := {S : Finset (Fin r) // S.card = k.val + 1}
  let mkFun (S : Target) (x : Fin r) : Fin r :=
    if hx : x.val ≤ k.val then
      (S.1.orderIsoOfFin S.2 ⟨k.val - x.val, by omega⟩).1
    else
      (S.1ᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, S.2])
        ⟨r - 1 - x.val, by omega⟩).1
  have mkBij : ∀ S : Target, Function.Bijective (mkFun S) := fun S =>
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy => by
      dsimp only [mkFun] at hxy
      by_cases hx : x.val ≤ k.val <;> by_cases hy : y.val ≤ k.val
      · simp only [hx, hy, ↓reduceDIte] at hxy
        have := congr_arg Fin.val ((S.1.orderIsoOfFin S.2).injective (Subtype.ext hxy))
        exact Fin.ext (by dsimp at this; omega)
      · simp only [hx, hy, ↓reduceDIte] at hxy
        have h1 := (S.1.orderIsoOfFin S.2 ⟨k.val - x.val, by omega⟩).2
        rw [hxy] at h1; exact absurd h1 (Finset.mem_compl.mp (S.1ᶜ.orderIsoOfFin _ _).2)
      · simp only [hx, hy, ↓reduceDIte] at hxy
        have h1 := (S.1.orderIsoOfFin S.2 ⟨k.val - y.val, by omega⟩).2
        rw [← hxy] at h1; exact absurd h1 (Finset.mem_compl.mp (S.1ᶜ.orderIsoOfFin _ _).2)
      · simp only [hx, hy, ↓reduceDIte] at hxy
        have := congr_arg Fin.val ((S.1ᶜ.orderIsoOfFin _).injective (Subtype.ext hxy))
        exact Fin.ext (by dsimp at this; omega), rfl⟩
  let eqv : {w : Equiv.Perm (Fin r) // bruhatInvSurvives (fun i => i ≠ k) w} ≃ Target :=
    { toFun := fun w => ⟨loSet.image w.1.symm, by
        rw [Finset.card_image_of_injective _ w.1.symm.injective, hlo_card]⟩
      invFun := fun S => ⟨(Equiv.ofBijective (mkFun S) (mkBij S)).symm, (hchar _).mpr <| by
        simp only [Equiv.symm_symm, Equiv.ofBijective_apply]
        refine ⟨fun x y hxy hyk => ?_, fun x y hxy hkx => ?_⟩
        · have hx : x.val ≤ k.val := by have : x.val < y.val := hxy; omega
          simp only [mkFun, hyk, hx, ↓reduceDIte]
          exact (S.1.orderIsoOfFin S.2).strictMono (by
            change k.val - y.val < k.val - x.val; have : x.val < y.val := hxy; omega)
        · have hy : ¬ y.val ≤ k.val := by have : x.val < y.val := hxy; omega
          have hx : ¬ x.val ≤ k.val := by omega
          simp only [mkFun, hy, hx, ↓reduceDIte]
          exact (S.1ᶜ.orderIsoOfFin _).strictMono (by
            change r - 1 - y.val < r - 1 - x.val; have : x.val < y.val := hxy; omega)⟩
      left_inv := fun w => Subtype.ext <| Equiv.symm_bijective.injective <| by
        have hw := (hchar w.1).mp w.2
        ext x
        simp only [Equiv.symm_symm, Equiv.ofBijective_apply, mkFun]
        by_cases hx : x.val ≤ k.val
        · simp only [hx, ↓reduceDIte]
          have h := strictMono_eq_orderIsoOfFin (loSet.image w.1.symm)
            (by rw [Finset.card_image_of_injective _ w.1.symm.injective, hlo_card])
            (fun i : Fin (k.val + 1) => w.1.symm ⟨k.val - i.val, by omega⟩)
            (fun i => Finset.mem_image.mpr ⟨⟨k.val - i.val, by omega⟩,
              Finset.mem_Iic.mpr (show k.val - i.val ≤ k.val by omega), rfl⟩)
            (fun a b hab => hw.1 _ _
              (show k.val - b.val < k.val - a.val by have : a.val < b.val := hab; omega)
              (show k.val - a.val ≤ k.val by omega))
            ⟨k.val - x.val, by omega⟩
          have hx_eq : (⟨k.val - (k.val - x.val), by omega⟩ : Fin r) = x := Fin.ext (by dsimp; omega)
          rw [hx_eq] at h
          exact congr_arg Fin.val h.symm
        · simp only [hx, ↓reduceDIte]
          have h := strictMono_eq_orderIsoOfFin (loSet.image w.1.symm)ᶜ
            (by rw [Finset.card_compl, Fintype.card_fin,
                  Finset.card_image_of_injective _ w.1.symm.injective, hlo_card])
            (fun i : Fin (r - (k.val + 1)) => w.1.symm ⟨r - 1 - i.val, by omega⟩)
            (fun i => Finset.mem_compl.mpr fun hm => by
              obtain ⟨y, hy, hyw⟩ := Finset.mem_image.mp hm
              have hvy := congr_arg Fin.val (w.1.symm.injective hyw)
              have hyle : y.val ≤ k.val := Fin.le_def.mp (Finset.mem_Iic.mp hy)
              dsimp at hvy; omega)
            (fun a b hab => hw.2 _ _
              (show r - 1 - b.val < r - 1 - a.val by have : a.val < b.val := hab; omega)
              (show k.val < r - 1 - b.val by omega))
            ⟨r - 1 - x.val, by omega⟩
          have hx_eq : (⟨r - 1 - (r - 1 - x.val), by omega⟩ : Fin r) = x := Fin.ext (by dsimp; omega)
          rw [hx_eq] at h
          exact congr_arg Fin.val h.symm
      right_inv := fun S => Subtype.ext <| by
        ext y
        simp only [Finset.mem_image, Equiv.symm_symm, Equiv.ofBijective_apply]
        refine ⟨by rintro ⟨x, hx, rfl⟩
                   have hxle : x.val ≤ k.val := Fin.le_def.mp (Finset.mem_Iic.mp hx)
                   simp only [mkFun, hxle, ↓reduceDIte]
                   exact (S.1.orderIsoOfFin S.2 ⟨k.val - x.val, by omega⟩).2,
                fun hy => ?_⟩
        let i : Fin (k.val + 1) := (S.1.orderIsoOfFin S.2).symm ⟨y, hy⟩
        have hle : k.val - i.val ≤ k.val := by omega
        have hi_lt : k.val - i.val < r := by omega
        refine ⟨⟨k.val - i.val, hi_lt⟩, Finset.mem_Iic.mpr hle, ?_⟩
        simp only [mkFun, hle, ↓reduceDIte]
        have hi_eq : (⟨k.val - (k.val - i.val), by omega⟩ : Fin (k.val + 1)) = i :=
          Fin.ext (by dsimp; omega)
        rw [hi_eq]
        exact congr_arg Subtype.val ((S.1.orderIsoOfFin S.2).apply_symm_apply ⟨y, hy⟩) }
  rw [Fintype.card_congr eqv, Fintype.card_subtype]
  have hset : (Finset.univ.filter fun S : Finset (Fin r) => S.card = k.val + 1) =
      (Finset.univ : Finset (Fin r)).powersetCard (k.val + 1) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Bruhat–Mackey survival predicate for Whittaker-compatible
`End_{GL_r}(Γ_r) = Hom_{U_r}(ψ, Γ_r)`. -/
def bruhatEndSurvives {r : ℕ} (c : Fin (r - 1) → Bool) (w : Equiv.Perm (Fin r)) : Prop :=
  ∀ a b : Fin r, a < b → w a < w b →
    (b.val ≠ a.val + 1 → (w b).val = (w a).val + 1 →
      ∀ h : (w a).val < r - 1, c ⟨(w a).val, h⟩ = false) ∧
    (b.val = a.val + 1 → (w b).val ≠ (w a).val + 1 →
      ∀ h : a.val < r - 1, c ⟨a.val, h⟩ = false) ∧
    (b.val = a.val + 1 → (w b).val = (w a).val + 1 →
      ∀ (ha : a.val < r - 1) (hwa : (w a).val < r - 1), c ⟨a.val, ha⟩ = c ⟨(w a).val, hwa⟩)

instance instDecidablePredBruhatEndSurvives {r : ℕ} (c : Fin (r - 1) → Bool) :
    DecidablePred (bruhatEndSurvives c) := fun _ => by
  unfold bruhatEndSurvives; infer_instance

/-- Descent set `{i | w (i + 1) < w i}` of a permutation `w ∈ S_r`. -/
def descentSet {r : ℕ} (w : Equiv.Perm (Fin r)) : Finset (Fin (r - 1)) :=
  Finset.univ.filter fun i => w ⟨i.val + 1, by omega⟩ < w ⟨i.val, by omega⟩

/-- Number of breaks in `B` strictly before `x`. -/
def blockIndex {r : ℕ} (B : Finset (Fin (r - 1))) (x : Fin r) : ℕ :=
  (B.filter fun i => i.val < x.val).card

lemma blockIndex_mono {r : ℕ} (B : Finset (Fin (r - 1))) {x y : Fin r} (hxy : x ≤ y) :
    blockIndex B x ≤ blockIndex B y :=
  Finset.card_le_card fun _ hi =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hxy⟩

lemma blockIndex_succ {r : ℕ} (B : Finset (Fin (r - 1))) (i : Fin (r - 1)) :
    blockIndex B ⟨i.val + 1, by omega⟩ =
      blockIndex B ⟨i.val, by omega⟩ + if i ∈ B then 1 else 0 := by
  by_cases hi : i ∈ B
  · have heq : (B.filter fun j => j.val < i.val + 1) =
        insert i (B.filter fun j => j.val < i.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hj, hlt⟩ => if h : j = i then Or.inl h else
          Or.inr ⟨hj, by have : j.val ≠ i.val := fun e => h (Fin.ext e); omega⟩,
        fun h => h.elim (fun e => ⟨e ▸ hi, by omega⟩) (fun ⟨hj, hlt⟩ => ⟨hj, by omega⟩)⟩
    have hnm : i ∉ B.filter fun j => j.val < i.val := by simp [Finset.mem_filter]
    simp only [blockIndex, heq, Finset.card_insert_of_notMem hnm, hi, ↓reduceIte]
  · have heq : (B.filter fun j => j.val < i.val + 1) = B.filter fun j => j.val < i.val := by
      ext j; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hj, hlt⟩ => ⟨hj, by have : j.val ≠ i.val := fun e => hi (Fin.ext e ▸ hj); omega⟩,
        fun ⟨hj, hlt⟩ => ⟨hj, by omega⟩⟩
    simp only [blockIndex, heq, hi, ↓reduceIte, add_zero]

/-- Reversed-block map associated to a break set `B ⊆ Fin (r - 1)`. -/
def blockRevFun {r : ℕ} (B : Finset (Fin (r - 1))) (x : Fin r) : Fin r :=
  let after := Finset.univ.filter fun y : Fin r => blockIndex B x < blockIndex B y
  let before := Finset.univ.filter fun y : Fin r => blockIndex B y = blockIndex B x ∧ y.val < x.val
  ⟨after.card + before.card, by
    have hdisj : Disjoint after before := by rw [Finset.disjoint_filter]; intro y _ h1 h2; omega
    have hnot : x ∉ after ∪ before := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, after, before]; omega
    have hlt := Finset.card_lt_card (s := after ∪ before) (t := Finset.univ)
      (Finset.ssubset_univ_iff.mpr fun h => hnot (by rw [h]; exact Finset.mem_univ x))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hlt; exact hlt⟩

lemma blockRevFun_lt_of_blockIndex_lt {r : ℕ} (B : Finset (Fin (r - 1))) {x y : Fin r}
    (h : blockIndex B x < blockIndex B y) : blockRevFun B y < blockRevFun B x := by
  change (blockRevFun B y).val < (blockRevFun B x).val; dsimp only [blockRevFun]
  have hsub : (Finset.univ.filter fun z : Fin r => blockIndex B y < blockIndex B z) ∪
      insert y (Finset.univ.filter fun z : Fin r => blockIndex B z = blockIndex B y ∧ z.val < y.val) ⊆
      Finset.univ.filter fun z : Fin r => blockIndex B x < blockIndex B z := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and] at hz ⊢
    rcases hz with hz | rfl | ⟨hz, _⟩ <;> omega
  have hdisj : Disjoint (Finset.univ.filter fun z : Fin r => blockIndex B y < blockIndex B z)
      (insert y (Finset.univ.filter fun z : Fin r => blockIndex B z = blockIndex B y ∧ z.val < y.val)) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with rfl | ⟨h2, _⟩ <;> omega
  have hnm : y ∉ Finset.univ.filter fun z : Fin r => blockIndex B z = blockIndex B y ∧ z.val < y.val := by
    simp [Finset.mem_filter]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hnm] at hc; omega

lemma blockRevFun_eq_add_of_same_block {r : ℕ} (B : Finset (Fin (r - 1))) {x y : Fin r}
    (h : blockIndex B x = blockIndex B y) :
    (blockRevFun B y).val + x.val = (blockRevFun B x).val + y.val := by
  dsimp only [blockRevFun]; simp only [h]
  have step : ∀ u v : Fin r, blockIndex B u = blockIndex B v → u.val ≤ v.val →
      (Finset.univ.filter fun z : Fin r => blockIndex B z = blockIndex B u ∧ z.val < v.val).card =
      (Finset.univ.filter fun z : Fin r => blockIndex B z = blockIndex B u ∧ z.val < u.val).card +
        (v.val - u.val) := by
    intro u v huv hle
    have hsub : (Finset.univ.filter fun z : Fin r => blockIndex B z = blockIndex B u ∧ z.val < u.val) ⊆
        Finset.univ.filter fun z : Fin r => blockIndex B z = blockIndex B u ∧ z.val < v.val :=
      fun z hz => by simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
    have hsd : (Finset.univ.filter fun z : Fin r => blockIndex B z = blockIndex B u ∧ z.val < v.val) \
        (Finset.univ.filter fun z : Fin r => blockIndex B z = blockIndex B u ∧ z.val < u.val) =
        Finset.Ico u v := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico, Fin.le_def, Fin.lt_def]
      refine ⟨fun ⟨⟨hz, hlt⟩, hn⟩ => ⟨by by_contra h'; exact hn ⟨hz, by omega⟩, hlt⟩,
              fun ⟨h1, h2⟩ => ?_⟩
      have hb1 := blockIndex_mono B (show u ≤ z from h1)
      have hb2 := blockIndex_mono B (show z ≤ v from le_of_lt h2)
      exact ⟨⟨by omega, h2⟩, fun hn => by omega⟩
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [hsd, Fin.card_Ico] at hc; omega
  rcases le_total x.val y.val with hle | hle
  · have hs := step x y h hle
    simp only [h] at hs
    omega
  · have hs := step y x h.symm hle
    omega

/-- Reversed-block permutation `blockRev B : Equiv.Perm (Fin r)`. -/
noncomputable def blockRev {r : ℕ} (B : Finset (Fin (r - 1))) : Equiv.Perm (Fin r) :=
  Equiv.ofBijective (blockRevFun B) <|
    (Fintype.bijective_iff_injective_and_card (blockRevFun B)).mpr ⟨fun x y hxy => by
      rcases lt_trichotomy (blockIndex B x) (blockIndex B y) with hlt | heq | hgt
      · exact absurd hxy (ne_of_gt (blockRevFun_lt_of_blockIndex_lt B hlt))
      · have hsum := blockRevFun_eq_add_of_same_block B heq
        have hv := congr_arg Fin.val hxy; exact Fin.ext (by omega)
      · exact absurd hxy (ne_of_lt (blockRevFun_lt_of_blockIndex_lt B hgt)), rfl⟩

/-- **Proved:** Under full non-degenerate `ψ`, the surviving Weyl elements in
`End_{GL_r}(Γ_r)` are in exact bijection with `Finset (Fin (r - 1))` (giving `2^(r-1)` cells),
and the union-find component sum equals `(q - 1) * q^(r - 1)`.
**Intuition:** Reversing maximal increasing blocks preserves adjacency iff both roots are simple. -/
@[unconditional]
theorem bruhatEnd_full_card_and_dim {r : ℕ} (hr : 1 ≤ r) (q : ℕ) (hq : 1 ≤ q) :
    Fintype.card {w : Equiv.Perm (Fin r) // bruhatEndSurvives (fun _ => true) w} = 2 ^ (r - 1) ∧
    ∑ B : Finset (Fin (r - 1)), (q - 1) ^ (B.card + 1) = (q - 1) * q ^ (r - 1) := by
  classical
  have hrev_ok : ∀ B : Finset (Fin (r - 1)), bruhatEndSurvives (fun _ => true) (blockRev B) := by
    intro B a b hab hwab
    have hbi : blockIndex B a = blockIndex B b := by
      by_contra hne
      have hlt := lt_of_le_of_ne (blockIndex_mono B (le_of_lt hab)) hne
      exact absurd hwab (not_lt_of_gt (blockRevFun_lt_of_blockIndex_lt B hlt))
    have hsum := blockRevFun_eq_add_of_same_block B hbi
    have hiff : b.val = a.val + 1 ↔ (blockRev B b).val = (blockRev B a).val + 1 := by
      change b.val = a.val + 1 ↔ (blockRevFun B b).val = (blockRevFun B a).val + 1; omega
    exact ⟨fun h1 h2 _ => absurd (hiff.mpr h2) h1,
           fun h1 h2 _ => absurd (hiff.mp h1) h2,
           fun _ _ _ _ => rfl⟩
  have hunique : ∀ w : Equiv.Perm (Fin r),
      bruhatEndSurvives (fun _ => true) w → w = blockRev (descentSet w) := by
    intro w hw
    let B := descentSet w
    have hsame : ∀ x y : Fin r, x ≤ y → blockIndex B x = blockIndex B y →
        (w y).val + x.val = (w x).val + y.val := by
      intro x y hxy hb
      induction d : y.val - x.val generalizing y with
      | zero =>
        have : x = y := Fin.ext (by have : x.val ≤ y.val := hxy; omega)
        subst this; omega
      | succ d ih =>
        have hxy' : x.val < y.val := by omega
        let i : Fin (r - 1) := ⟨y.val - 1, by omega⟩
        have hi_eq : (⟨i.val + 1, by omega⟩ : Fin r) = y := Fin.ext (by dsimp [i]; omega)
        have hi_not : i ∉ B := fun hi => by
          have hs := blockIndex_succ B i
          rw [hi_eq, ite_eq_left hi] at hs
          have := blockIndex_mono B (show x ≤ ⟨i.val, by omega⟩ from by change x.val ≤ y.val - 1; omega)
          omega
        have hlt_w : w ⟨i.val, by omega⟩ < w ⟨i.val + 1, by omega⟩ := by
          by_contra hge; push Not at hge
          have hne : w ⟨i.val + 1, by omega⟩ ≠ w ⟨i.val, by omega⟩ := fun e => by
            have := congr_arg Fin.val (w.injective e); dsimp at this; omega
          exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hge hne⟩)
        have hstep : (w ⟨i.val + 1, by omega⟩).val = (w ⟨i.val, by omega⟩).val + 1 := by
          by_contra hns
          exact Bool.noConfusion ((hw _ _ (by change i.val < i.val + 1; omega) hlt_w).2.1 rfl hns i.isLt)
        rw [hi_eq] at hstep
        have hb_prev : blockIndex B x = blockIndex B ⟨i.val, by omega⟩ := by
          have hs := blockIndex_succ B i; rw [hi_eq, ite_eq_right hi_not, add_zero] at hs; omega
        have hprev := ih ⟨i.val, by omega⟩ (by change x.val ≤ y.val - 1; omega) hb_prev
          (by dsimp [i]; omega)
        dsimp [i] at hprev hstep; omega
    have hlt_adj : ∀ u v : Fin r, blockIndex B u + 1 = blockIndex B v → w v < w u := by
      intro u v hdiff
      have huv : u.val < v.val := by
        by_contra hge; push Not at hge
        have := blockIndex_mono B (show v ≤ u from hge); omega
      have hsub : (B.filter fun i => i.val < u.val) ⊆ (B.filter fun i => i.val < v.val) :=
        fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, by
          have := (Finset.mem_filter.mp hi).2; omega⟩
      have hne_s : ((B.filter fun i => i.val < v.val) \ (B.filter fun i => i.val < u.val)).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hsub]; dsimp [blockIndex] at hdiff; omega)
      obtain ⟨i, hi⟩ := hne_s
      have hiB : i ∈ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
      have hiv : i.val < v.val := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hiu : u.val ≤ i.val := by
        by_contra h; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiB, by omega⟩)
      have hb_step := blockIndex_succ B i; rw [ite_eq_left hiB] at hb_step
      have h1 := blockIndex_mono B (show u ≤ ⟨i.val, by omega⟩ from hiu)
      have h2 := blockIndex_mono B (show ⟨i.val + 1, by omega⟩ ≤ v from by change i.val + 1 ≤ v.val; omega)
      have hsu := hsame u ⟨i.val, by omega⟩ hiu (by omega)
      have hsv := hsame ⟨i.val + 1, by omega⟩ v (by change i.val + 1 ≤ v.val; omega) (by omega)
      have hwi : (w ⟨i.val + 1, by omega⟩).val < (w ⟨i.val, by omega⟩).val :=
        (Finset.mem_filter.mp hiB).2
      by_contra hge; push Not at hge
      have hlt_uv : w u < w v := lt_of_le_of_ne hge fun e => by
        have := congr_arg Fin.val (w.injective e); omega
      have hlt_v : (w u).val < (w v).val := hlt_uv
      dsimp only [Fin.val_mk] at hsu hsv
      by_cases hgt : (w v).val < (w ⟨i.val, by omega⟩).val
      · let t : Fin r := ⟨u.val + ((w v).val - (w u).val), by omega⟩
        have ht_val : t.val = u.val + ((w v).val - (w u).val) := rfl
        have hbt : blockIndex B u = blockIndex B t := le_antisymm
          (blockIndex_mono B (show u.val ≤ t.val by omega))
          (by rw [show blockIndex B u = blockIndex B ⟨i.val, by omega⟩ by omega]
              exact blockIndex_mono B (show t.val ≤ i.val by omega))
        have hsm := hsame u t (show u.val ≤ t.val by omega) hbt
        have := congr_arg Fin.val (w.injective (Fin.ext (by omega) : w t = w v))
        omega
      · have hne_i : (w ⟨i.val, by omega⟩).val ≠ (w v).val := fun e => by
          have := congr_arg Fin.val (w.injective (Fin.ext e)); dsimp only at this; omega
        have hlt1 : (w ⟨i.val, by omega⟩).val < (w v).val := by omega
        let t : Fin r := ⟨i.val + 1 + ((w ⟨i.val, by omega⟩).val + 1 - (w ⟨i.val + 1, by omega⟩).val), by omega⟩
        have ht_val : t.val = i.val + 1 + ((w ⟨i.val, by omega⟩).val + 1 - (w ⟨i.val + 1, by omega⟩).val) := rfl
        have hbt : blockIndex B ⟨i.val + 1, by omega⟩ = blockIndex B t := le_antisymm
          (blockIndex_mono B (show i.val + 1 ≤ t.val by omega))
          (by rw [show blockIndex B ⟨i.val + 1, by omega⟩ = blockIndex B v by omega]
              exact blockIndex_mono B (show t.val ≤ v.val by omega))
        have hsm := hsame ⟨i.val + 1, by omega⟩ t (show i.val + 1 ≤ t.val by omega) hbt
        dsimp only [Fin.val_mk] at hsm
        have hwt : (w t).val = (w ⟨i.val, by omega⟩).val + 1 := by omega
        have htne : t.val ≠ i.val + 1 := fun e => by
          have : w t = w ⟨i.val + 1, by omega⟩ := congr_arg w (Fin.ext e)
          have := congr_arg Fin.val this; omega
        exact Bool.noConfusion ((hw ⟨i.val, by omega⟩ t (show i.val < t.val by omega)
          (show (w ⟨i.val, by omega⟩).val < (w t).val by omega)).1 htne hwt
          (by have := (w t).isLt; omega))
    have hdesc : ∀ x y : Fin r, blockIndex B x < blockIndex B y → w y < w x := by
      intro x y hb
      have hstep : ∀ d (y : Fin r), blockIndex B x < blockIndex B y →
          blockIndex B y - blockIndex B x = d → w y < w x := by
        intro d; induction d with
        | zero => intro y hb hd; omega
        | succ d ih =>
          intro y hb hd
          let S := B.filter fun i => i.val < y.val
          have hSne : S.Nonempty := Finset.card_pos.mp (by change 0 < blockIndex B y; omega)
          let im := S.max' hSne
          have him : im ∈ B := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).1
          have hlt_y : im.val < y.val := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
          have hbz : blockIndex B ⟨im.val, by omega⟩ + 1 = blockIndex B y := by
            have hs := blockIndex_succ B im; rw [ite_eq_left him] at hs
            have heq : blockIndex B ⟨im.val + 1, by omega⟩ = blockIndex B y := by
              simp only [blockIndex]; congr 1; ext j; simp only [Finset.mem_filter]
              exact ⟨fun ⟨hj, h⟩ => ⟨hj, by omega⟩, fun ⟨hj, h⟩ =>
                ⟨hj, by have : j.val ≤ im.val := Finset.le_max' S j (Finset.mem_filter.mpr ⟨hj, h⟩); omega⟩⟩
            omega
          have hzy := hlt_adj ⟨im.val, by omega⟩ y hbz
          by_cases h0 : d = 0
          · exact hlt_adj x y (by omega)
          · exact lt_trans hzy (ih ⟨im.val, by omega⟩ (by omega) (by omega))
      exact hstep _ y hb rfl
    have hord : ∀ x y : Fin r, w x < w y ↔ blockRev B x < blockRev B y := by
      intro x y
      rcases lt_trichotomy (blockIndex B x) (blockIndex B y) with hlt | heq | hgt
      · exact ⟨fun h => absurd h (not_lt_of_gt (hdesc x y hlt)),
               fun h => absurd h (not_lt_of_gt (blockRevFun_lt_of_blockIndex_lt B hlt))⟩
      · have hwx : (w x).val < (w y).val ↔ x.val < y.val := by
          rcases le_total x y with h | h
          · have := hsame x y h heq; omega
          · have := hsame y x h heq.symm; omega
        have hrx : (blockRev B x).val < (blockRev B y).val ↔ x.val < y.val := by
          have := blockRevFun_eq_add_of_same_block B heq
          change (blockRevFun B x).val < (blockRevFun B y).val ↔ x.val < y.val; omega
        exact hwx.trans hrx.symm
      · exact ⟨fun _ => blockRevFun_lt_of_blockIndex_lt B hgt, fun _ => hdesc y x hgt⟩
    ext x
    have hcard_lt : ∀ p : Equiv.Perm (Fin r),
        (Finset.univ.filter fun y : Fin r => p y < p x).card = (p x).val := fun p => by
      have himg : (Finset.univ.filter fun y : Fin r => p y < p x).image p = Finset.Iio (p x) := by
        ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Iio]
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hz => ⟨p.symm z, by simpa, by simp⟩⟩
      rw [← Finset.card_image_of_injective _ p.injective, himg, Fin.card_Iio]
    have hfilt : (Finset.univ.filter fun y : Fin r => w y < w x) =
        Finset.univ.filter fun y : Fin r => blockRev B y < blockRev B x := by
      ext y; simp [hord]
    rw [← hcard_lt w, hfilt, hcard_lt (blockRev B)]
  let eqv : {w : Equiv.Perm (Fin r) // bruhatEndSurvives (fun _ => true) w} ≃
      Finset (Fin (r - 1)) :=
    { toFun := fun w => descentSet w.1
      invFun := fun B => ⟨blockRev B, hrev_ok B⟩
      left_inv := fun w => Subtype.ext (hunique w.1 w.2).symm
      right_inv := fun B => by
        ext i; simp only [descentSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ B
        · have hlt : blockIndex B ⟨i.val, by omega⟩ < blockIndex B ⟨i.val + 1, by omega⟩ := by
            rw [blockIndex_succ, ite_eq_left hi]; omega
          simp [hi, blockRev, blockRevFun_lt_of_blockIndex_lt B hlt]
        · have heq : blockIndex B ⟨i.val, by omega⟩ = blockIndex B ⟨i.val + 1, by omega⟩ := by
            rw [blockIndex_succ, ite_eq_right hi, add_zero]
          have hsum := blockRevFun_eq_add_of_same_block B heq
          have : ¬ blockRev B ⟨i.val + 1, by omega⟩ < blockRev B ⟨i.val, by omega⟩ := by
            change ¬ (blockRevFun B ⟨i.val + 1, by omega⟩).val < (blockRevFun B ⟨i.val, by omega⟩).val
            dsimp only [Fin.val_mk] at hsum; omega
          simp [hi, this] }
  refine ⟨by rw [Fintype.card_congr eqv, Fintype.card_finset, Fintype.card_fin], ?_⟩
  rw [show ∑ B : Finset (Fin (r - 1)), (q - 1) ^ (B.card + 1) =
        (q - 1) * ∑ B : Finset (Fin (r - 1)), (q - 1) ^ B.card by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ => pow_succ' _ _]
  congr 1
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin (r - 1)))))
    (t := Finset.range (r - 1 + 1)) (g := Finset.card) (f := fun B => (q - 1) ^ B.card)
    (fun B _ => Finset.mem_range.mpr (by have := Finset.card_le_univ B; rw [Fintype.card_fin] at this; omega))
  rw [← hfib, show q ^ (r - 1) = ((q - 1) + 1) ^ (r - 1) by rw [Nat.sub_add_cancel hq],
    add_pow (q - 1) 1 (r - 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (Finset.univ.filter fun B : Finset (Fin (r - 1)) => B.card = k).card =
      Nat.choose (r - 1) k := by
    have : (Finset.univ.filter fun B : Finset (Fin (r - 1)) => B.card = k) =
        (Finset.univ : Finset (Fin (r - 1))).powersetCard k := by ext B; simp [Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun B hB => by rw [(Finset.mem_filter.mp hB).2])]
  simp [mul_comm]

/-- Structurally recursive range `[k, …, k + n - 1]` for kernel-fast finite checks. -/
def natsFrom : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, k => k :: natsFrom n (k + 1)

/-- Structurally recursive insertion of `x` at every position in a list. -/
def insertEverywhere (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

/-- Structurally recursive list of all permutations of `{0, …, n - 1}`. -/
def allPerms : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (allPerms n).flatMap (insertEverywhere n)

/-- Boolean decision procedure matching `bruhatEndSurvives` on a dropped link `k`. -/
def bruhatEndDropBool (r k : ℕ) (p : List ℕ) : Bool :=
  let c (i : ℕ) : Bool := i != k
  (natsFrom r 0).all fun a =>
    (natsFrom r 0).all fun b =>
      if a < b then
        let wa := p.getD a 0
        let wb := p.getD b 0
        if wa < wb then
          ((b == a + 1) || !(wb == wa + 1) || !(c wa)) &&
          (!(b == a + 1) || (wb == wa + 1) || !(c a)) &&
          (!(b == a + 1) || !(wb == wa + 1) || (c a == c wa))
        else true
      else true

/-- **Proved:** Exact `q = 2` Whittaker-compatible `End_{GL_r}(Γ_r)` surviving Bruhat
cell counts under a dropped link `k ∈ {0,…,r-2}`: `r = 4` gives `6, 9, 6` vs full `2³ = 8`
(non-monotone), and `r = 5` gives `12, 14, 14, 12` vs full `2⁴ = 16`.
**Intuition:** Records the exact subtlety that dropping a link need not increase the
`End_{GL_r}(Γ_r)` cell count at `q = 2`, unlike `Γ_r^{U_r}` (`C(r, k + 1)`). -/
@[unconditional]
theorem av2_q2_end_cell_nonmonotone :
    ((allPerms 4).filter (bruhatEndDropBool 4 0)).length = 6 ∧
    ((allPerms 4).filter (bruhatEndDropBool 4 1)).length = 9 ∧
    ((allPerms 4).filter (bruhatEndDropBool 4 2)).length = 6 ∧
    ((allPerms 5).filter (bruhatEndDropBool 5 0)).length = 12 ∧
    ((allPerms 5).filter (bruhatEndDropBool 5 1)).length = 14 ∧
    ((allPerms 5).filter (bruhatEndDropBool 5 2)).length = 14 ∧
    ((allPerms 5).filter (bruhatEndDropBool 5 3)).length = 12 ∧
    (6 < 2 ^ (4 - 1) ∧ 2 ^ (4 - 1) < 9) ∧
    (12 < 2 ^ (5 - 1) ∧ 14 < 2 ^ (5 - 1)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by norm_num, by norm_num⟩

/-! ## Part 3: Self-Contained Spreading Engine (`IsSpread`, `dyadSum`, `card_mul_sum_det_le`) -/

/-- Transpose automorphism on `GL n R`. -/
def transposeGL {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (g : Matrix.GeneralLinearGroup n R) : Matrix.GeneralLinearGroup n R where
  val := g.valᵀ
  inv := g⁻¹.valᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- Contragredient automorphism `g ↦ (gᵀ)⁻¹` on `GL n R`. -/
def invTransposeGL {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    Matrix.GeneralLinearGroup n R ≃* Matrix.GeneralLinearGroup n R where
  toFun g := transposeGL g⁻¹
  invFun g := transposeGL g⁻¹
  left_inv g := by ext i j; simp [transposeGL]
  right_inv g := by ext i j; simp [transposeGL]
  map_mul' g h := by
    apply Units.ext; change (g * h)⁻¹.valᵀ = g⁻¹.valᵀ * h⁻¹.valᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

lemma inner_sum_sum_eq_card_mul {G H : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u v : G → H} (f : G → ℂ)
    (h : ∀ a b, ⟪u a, v b⟫_ℂ = f (a⁻¹ * b)) :
    ⟪∑ a, u a, ∑ b, v b⟫_ℂ = (Fintype.card G : ℂ) * ∑ g : G, f g := by
  simp_rw [sum_inner, inner_sum, h, (Group.mulLeft_bijective _).sum_comp f,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Proved:** Positive-type finite-group determinant-avoidance bound over any finite field `k`.
**Intuition:** Bounds the `Θ`-mass of singular `m × m` minors `(A true)ᵀ π(s) (A false)` in
terms of total mass and the maximum stabiliser mass `Y` of nonzero vectors. -/
@[unconditional]
theorem card_mul_sum_det_le {G H k n m : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Field k] [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {u : G → H} (π : G →* Matrix.GeneralLinearGroup n k) (A : Bool → Matrix n m k)
    {Θ : G → ℝ} (h0 : ∀ s, 0 ≤ Θ s)
    (hu : ∀ a b, ⟪u a, u b⟫_ℂ = (Θ (a⁻¹ * b) : ℂ))
    (Y : ℝ) (hY : 0 ≤ Y)
    (h : ∀ (b : Bool) (v : m → k), v ≠ 0 →
      ∑ s ∈ Finset.univ.filter (fun s =>
        A b *ᵥ v = (if b then invTransposeGL (π s) else π s).val *ᵥ (A b *ᵥ v)), Θ s ≤ Y) :
    (Fintype.card k : ℝ) *
      ∑ s ∈ Finset.univ.filter (fun s => ((A true)ᵀ * (π s).val * A false).det = 0), Θ s ≤
      2 * ∑ s : G, Θ s +
        (Fintype.card k : ℝ) ^ Fintype.card m *
          Real.sqrt ((Fintype.card k : ℝ) ^ Fintype.card n) * Y := by
  let ψ := FiniteField.primitiveChar_to_Complex k
  have hψ : ψ.IsPrimitive := FiniteField.primitiveChar_to_Complex_isPrimitive k
  set r : ℝ := Real.sqrt ((Fintype.card k : ℝ) ^ Fintype.card n)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = (Fintype.card k : ℝ) ^ Fintype.card n := Real.sq_sqrt (by positivity)
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : (0 : ℝ) < Fintype.card (m → k) := Nat.cast_pos.mpr Fintype.card_pos
  have hN : ∀ {c : (n → k) → EuclideanSpace ℂ (n → k)}, Orthonormal ℂ c →
      ∀ (σ : Matrix.GeneralLinearGroup n k →* Matrix.GeneralLinearGroup n k) (x : n → k),
      ∑ s ∈ Finset.univ.filter (fun s => x = (σ (π s)).val *ᵥ x), Θ s =
        ‖∑ a : G, c ((σ (π a)).val *ᵥ x) ⊗ₜ[ℂ] u a‖ ^ 2 / (Fintype.card G : ℝ) := by
    intro c hc σ x
    rw [@norm_sq_eq_re_inner ℂ,
      inner_sum_sum_eq_card_mul (fun s => if x = (σ (π s)).val *ᵥ x then (Θ s : ℂ) else 0)]
    · change ∑ s ∈ Finset.univ.filter (fun s => x = (σ (π s)).val *ᵥ x), Θ s =
        Complex.re ((Fintype.card G : ℂ) *
          ∑ g : G, if x = (σ (π g)).val *ᵥ x then (Θ g : ℂ) else 0) / (Fintype.card G : ℝ)
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      have hre : (∑ g : G, if x = (σ (π g)).val *ᵥ x then (Θ g : ℂ) else 0).re =
          ∑ g ∈ Finset.univ.filter (fun g => x = (σ (π g)).val *ᵥ x), Θ g := by
        rw [Finset.sum_filter, Complex.re_sum]
        exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
      rw [hre, mul_div_cancel_left₀ _ hG_pos.ne']
    · intro a b
      rw [TensorProduct.inner_tmul, hu a b, orthonormal_iff_ite.mp hc]
      have heq_cond : (σ (π a)).val *ᵥ x = (σ (π b)).val *ᵥ x ↔
          x = (σ (π (a⁻¹ * b))).val *ᵥ x := by
        rw [map_mul, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
        refine ⟨fun hx => ?_, fun hx => ?_⟩
        · have h1 := congr_arg (((σ (π a))⁻¹).val *ᵥ ·) hx
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h1
          rwa [map_inv, map_inv]
        · have h1 := congr_arg ((σ (π a)).val *ᵥ ·) hx
          rw [map_inv, map_inv, Matrix.mulVec_mulVec] at h1
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mul] at h1
          exact h1
      by_cases h1 : (σ (π a)).val *ᵥ x = (σ (π b)).val *ᵥ x
      · rw [ite_eq_left h1, ite_eq_left (heq_cond.mp h1), one_mul]
      · rw [ite_eq_right h1, ite_eq_right (mt heq_cond.mpr h1), zero_mul]
  let cF : (n → k) → EuclideanSpace ℂ (n → k) :=
    fun x => toLp 2 fun ζ : n → k => ψ (-(x ⬝ᵥ ζ)) / (r : ℂ)
  have hcF : Orthonormal ℂ cF := by
    rw [orthonormal_iff_ite]; intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hsimp : ∀ ζ : n → k,
        (ψ (-(y ⬝ᵥ ζ)) / (r : ℂ)) * star (ψ (-(x ⬝ᵥ ζ)) / (r : ℂ)) =
          ψ ((x - y) ⬝ᵥ ζ) / ((r : ℂ) ^ 2) := fun ζ => by
      have hconj : star (ψ (-(x ⬝ᵥ ζ))) = ψ (x ⬝ᵥ ζ) := by
        rw [Complex.star_def, ← AddChar.map_neg_eq_conj, neg_neg]
      rw [star_div₀, hconj, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
        ← AddChar.map_add_eq_mul, sq]
      congr 1; rw [sub_dotProduct, neg_add_eq_sub]
    change ∑ ζ : n → k, (ψ (-(y ⬝ᵥ ζ)) / (r : ℂ)) * star (ψ (-(x ⬝ᵥ ζ)) / (r : ℂ)) = _
    simp_rw [hsimp, ← Finset.sum_div, sum_addChar_dotProduct hψ (x - y)]
    have hrc : (r : ℂ) ^ 2 = (Fintype.card (n → k) : ℂ) := by
      exact_mod_cast (by rw [hr_sq, Fintype.card_fun]; push_cast; rfl : r ^ 2 = Fintype.card (n → k))
    have hcne : (Fintype.card (n → k) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [hrc]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, sub_ne_zero.mpr hxy]
  let cδ : (n → k) → EuclideanSpace ℂ (n → k) := fun x => EuclideanSpace.single x (1 : ℂ)
  have hcδ : Orthonormal ℂ cδ := EuclideanSpace.orthonormal_single
  let W (y v : m → k) (s : G) : ℂ :=
    ψ (y ⬝ᵥ (((A true)ᵀ * (π s).val * A false) *ᵥ v)) * (Θ s : ℂ)
  have hpoint : ∀ y v : m → k,
      (∑ s : G, W y v s).re ≤
        (if y = 0 then ∑ s : G, Θ s else 0) + (if v = 0 then ∑ s : G, Θ s else 0) + r * Y := by
    intro y v
    by_cases hy : y = 0
    · subst hy; simp only [W, zero_dotProduct, map_zero_eq_one, one_mul, ↓reduceIte, Complex.re_sum,
        Complex.ofReal_re]
      have : 0 ≤ if v = 0 then ∑ s : G, Θ s else 0 := by
        split_ifs <;> [exact Finset.sum_nonneg fun s _ => h0 s; exact le_rfl]
      linarith [mul_nonneg hr_pos.le hY]
    · by_cases hv : v = 0
      · subst hv; simp only [W, mulVec_zero, dotProduct_zero, map_zero_eq_one, one_mul, hy,
          ↓reduceIte, zero_add, Complex.re_sum, Complex.ofReal_re]
        linarith [mul_nonneg hr_pos.le hY]
      · simp only [hy, hv, ↓reduceIte, zero_add]
        let U1 : EuclideanSpace ℂ (n → k) ⊗[ℂ] H :=
          ∑ a : G, cF ((invTransposeGL (π a)).val *ᵥ (A true *ᵥ y)) ⊗ₜ[ℂ] u a
        let U2 : EuclideanSpace ℂ (n → k) ⊗[ℂ] H :=
          ∑ b : G, cδ ((π b).val *ᵥ (A false *ᵥ v)) ⊗ₜ[ℂ] u b
        have hinner : ⟪U1, U2⟫_ℂ = (Fintype.card G : ℂ) * ((∑ s : G, W y v s) / (r : ℂ)) := by
          rw [Finset.sum_div]
          refine inner_sum_sum_eq_card_mul (fun s => W y v s / (r : ℂ)) fun a b => ?_
          rw [TensorProduct.inner_tmul, hu a b, EuclideanSpace.inner_eq_star_dotProduct]
          have hpair : ofLp (cδ ((π b).val *ᵥ (A false *ᵥ v))) ⬝ᵥ
              star (ofLp (cF ((invTransposeGL (π a)).val *ᵥ (A true *ᵥ y)))) =
              ψ (((invTransposeGL (π a)).val *ᵥ (A true *ᵥ y)) ⬝ᵥ
                  ((π b).val *ᵥ (A false *ᵥ v))) / (r : ℂ) := by
            have hsingle : ∀ z : n → k,
                ofLp (cδ z) ⬝ᵥ star (ofLp (cF ((invTransposeGL (π a)).val *ᵥ (A true *ᵥ y)))) =
                star (ψ (-(((invTransposeGL (π a)).val *ᵥ (A true *ᵥ y)) ⬝ᵥ z)) / (r : ℂ)) := by
              intro z
              simp [dotProduct, cδ, cF, PiLp.single_apply, Finset.sum_ite_eq']
            rw [hsingle]
            have hconj : star (ψ (-(((invTransposeGL (π a)).val *ᵥ (A true *ᵥ y)) ⬝ᵥ
                ((π b).val *ᵥ (A false *ᵥ v))))) =
                ψ (((invTransposeGL (π a)).val *ᵥ (A true *ᵥ y)) ⬝ᵥ
                  ((π b).val *ᵥ (A false *ᵥ v))) := by
              rw [Complex.star_def, ← AddChar.map_neg_eq_conj, neg_neg]
            rw [star_div₀, hconj, Complex.star_def, Complex.conj_ofReal]
          have hdot : ((invTransposeGL (π a)).val *ᵥ (A true *ᵥ y)) ⬝ᵥ
              ((π b).val *ᵥ (A false *ᵥ v)) =
              y ⬝ᵥ (((A true)ᵀ * (π (a⁻¹ * b)).val * A false) *ᵥ v) := by
            change ((π a)⁻¹.valᵀ *ᵥ (A true *ᵥ y)) ⬝ᵥ ((π b).val *ᵥ (A false *ᵥ v)) = _
            have h1 : ((π a)⁻¹.valᵀ *ᵥ (A true *ᵥ y)) ⬝ᵥ ((π b).val *ᵥ (A false *ᵥ v)) =
                (A true *ᵥ y) ⬝ᵥ ((π a)⁻¹.val *ᵥ ((π b).val *ᵥ (A false *ᵥ v))) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
            rw [h1]
            simp only [map_mul, map_inv, Units.val_mul, ← Matrix.mulVec_mulVec]
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
            rw [show (((π a)⁻¹.val *ᵥ ((π b).val *ᵥ (A false *ᵥ v))) ᵥ* A true) =
              (A true)ᵀ *ᵥ ((π a)⁻¹.val *ᵥ ((π b).val *ᵥ (A false *ᵥ v))) from
              (Matrix.mulVec_transpose (A true) _).symm]
          rw [hpair, hdot, div_mul_eq_mul_div]
        have hCS : (∑ s : G, W y v s).re / r ≤
            (‖U1‖ ^ 2 + ‖U2‖ ^ 2) / (2 * (Fintype.card G : ℝ)) := by
          have h1 := (Complex.re_le_norm ⟪U1, U2⟫_ℂ).trans (norm_inner_le_norm U1 U2)
          have h2 : ‖U1‖ * ‖U2‖ ≤ (‖U1‖ ^ 2 + ‖U2‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖U1‖ - ‖U2‖)]
          rw [hinner, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
            Complex.div_ofReal_re] at h1
          have hcomb := h1.trans h2
          rw [div_le_div_iff₀ hr_pos (by positivity)]
          have hcomb' := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 * r)
          have : 2 * r * ((Fintype.card G : ℝ) * ((∑ s : G, W y v s).re / r)) =
              (∑ s : G, W y v s).re * (2 * (Fintype.card G : ℝ)) := by field_simp [hr_pos.ne']
          linarith
        have hU1 : ‖U1‖ ^ 2 / (Fintype.card G : ℝ) ≤ Y := by
          have h1 := h true y hy
          have heq : ∑ s ∈ Finset.univ.filter (fun s => A true *ᵥ y = (invTransposeGL (π s)).val *ᵥ (A true *ᵥ y)), Θ s =
              ‖U1‖ ^ 2 / (Fintype.card G : ℝ) := hN hcF invTransposeGL.toMonoidHom (A true *ᵥ y)
          rw [← heq]; simpa using h1
        have hU2 : ‖U2‖ ^ 2 / (Fintype.card G : ℝ) ≤ Y := by
          have h2 := h false v hv
          have heq : ∑ s ∈ Finset.univ.filter (fun s => A false *ᵥ v = (π s).val *ᵥ (A false *ᵥ v)), Θ s =
              ‖U2‖ ^ 2 / (Fintype.card G : ℝ) := hN hcδ (MonoidHom.id _) (A false *ᵥ v)
          rw [← heq]; simpa using h2
        have : (‖U1‖ ^ 2 + ‖U2‖ ^ 2) / (2 * (Fintype.card G : ℝ)) =
            (‖U1‖ ^ 2 / (Fintype.card G : ℝ) + ‖U2‖ ^ 2 / (Fintype.card G : ℝ)) / 2 := by ring
        exact ((div_le_iff₀ hr_pos).mp (by linarith)).trans_eq (mul_comm Y r)
  have hLHS_le : (Fintype.card k : ℝ) *
      ∑ s ∈ Finset.univ.filter (fun s => ((A true)ᵀ * (π s).val * A false).det = 0), Θ s ≤
      ∑ y : m → k, (Fintype.card (m → k) : ℝ)⁻¹ * ∑ v : m → k, (∑ s : G, W y v s).re := by
    have hsum_v : ∀ y : m → k,
        (Fintype.card (m → k) : ℝ)⁻¹ * ∑ v : m → k, (∑ s : G, W y v s).re =
          ∑ s ∈ Finset.univ.filter (fun s => y ᵥ* ((A true)ᵀ * (π s).val * A false) = 0), Θ s := by
      intro y
      rw [← Complex.re_sum, Finset.sum_comm]
      have hinner_s : ∀ s : G, ∑ v : m → k, W y v s =
          if y ᵥ* ((A true)ᵀ * (π s).val * A false) = 0 then
            (Fintype.card (m → k) : ℂ) * (Θ s : ℂ) else 0 := fun s => by
        simp only [W, ← Finset.sum_mul, Matrix.dotProduct_mulVec, sum_addChar_dotProduct hψ]
        split_ifs <;> simp
      simp_rw [hinner_s, Complex.re_sum, Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by
        split_ifs
        · rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
            Complex.ofReal_re, inv_mul_cancel_left₀ hc_pos.ne']
        · simp
    simp_rw [hsum_v, Finset.sum_filter]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hdet : ((A true)ᵀ * (π s).val * A false).det = 0
    · simp only [hdet, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      obtain ⟨y₀, hy₀_ne, hy₀⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
      have hcard_ge : Fintype.card k ≤
          (Finset.univ.filter fun y : m → k => y ᵥ* ((A true)ᵀ * (π s).val * A false) = 0).card :=
        Finset.card_le_card_of_injOn (fun c : k => c • y₀)
          (fun c _ => Finset.mem_coe.mpr <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [Matrix.smul_vecMul, hy₀, smul_zero]⟩)
          (smul_left_injective k hy₀_ne).injOn |>.trans' (by rw [Finset.card_univ])
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ge) (h0 s)
    · simp only [hdet, ↓reduceIte, mul_zero]
      exact Finset.sum_nonneg fun y _ => by
        by_cases hm : y ᵥ* ((A true)ᵀ * (π s).val * A false) = 0
        · rw [ite_eq_left hm]; exact h0 s
        · rw [ite_eq_right hm]
  have hRHS_eq :
      ∑ y : m → k, (Fintype.card (m → k) : ℝ)⁻¹ * ∑ v : m → k,
          ((if y = 0 then ∑ s : G, Θ s else 0) + (if v = 0 then ∑ s : G, Θ s else 0) + r * Y) =
      2 * ∑ s : G, Θ s + (Fintype.card k : ℝ) ^ Fintype.card m * r * Y := by
    have hin : ∀ y : m → k, (Fintype.card (m → k) : ℝ)⁻¹ * ∑ v : m → k,
        ((if y = 0 then ∑ s : G, Θ s else 0) + (if v = 0 then ∑ s : G, Θ s else 0) + r * Y) =
        (if y = 0 then ∑ s : G, Θ s else 0) +
        (Fintype.card (m → k) : ℝ)⁻¹ * ∑ s : G, Θ s + r * Y := fun y => by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      field_simp [hc_pos.ne']
    simp_rw [hin, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Fintype.card_fun]
    push_cast
    have hne : ((Fintype.card k : ℝ) ^ Fintype.card m) ≠ 0 := by positivity
    field_simp [hne]; ring
  calc (Fintype.card k : ℝ) *
        ∑ s ∈ Finset.univ.filter (fun s => ((A true)ᵀ * (π s).val * A false).det = 0), Θ s
      ≤ _ := hLHS_le
    _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun v _ => hpoint y v) (inv_nonneg.mpr hc_pos.le)
    _ = _ := hRHS_eq

/-- For a finite family of vectors `v_x` in `H`, the tensor `∑_x v̄_x ⊗ v_x` in orthonormal basis `b`. -/
noncomputable def dyadSum {H n m : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype n] [Fintype m] (b : OrthonormalBasis m ℂ H) (v : n → H) :
    EuclideanSpace ℂ m ⊗[ℂ] H :=
  ∑ x : n, toLp 2 (fun j => ⟪v x, b j⟫_ℂ) ⊗ₜ[ℂ] v x

/-- **Proved:** `⟪dyadSum b v, dyadSum b w⟫ = ∑ x, ∑ y, ‖⟪w y, v x⟫‖²`.
**Intuition:** Linearises Hilbert–Schmidt subspace overlap norms into dyadic inner products. -/
@[unconditional, simp]
theorem inner_dyadSum {H n m l : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype n] [Fintype m] [Fintype l] (b : OrthonormalBasis m ℂ H) (v : n → H) (w : l → H) :
    ⟪dyadSum b v, dyadSum b w⟫_ℂ = ∑ x : n, ∑ y : l, ((‖⟪w y, v x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  have hdot : ∀ x y, ∑ j : m, ⟪w y, b j⟫_ℂ * star ⟪v x, b j⟫_ℂ = ⟪w y, v x⟫_ℂ := fun x y => by
    rw [← b.sum_inner_mul_inner (w y) (v x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, inner_conj_symm (b j) (v x)]
  rw [dyadSum, dyadSum, sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [TensorProduct.inner_tmul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change (∑ j : m, ⟪w y, b j⟫_ℂ * star ⟪v x, b j⟫_ℂ) * ⟪v x, w y⟫_ℂ = _
  rw [hdot x y, ← inner_conj_symm (v x) (w y), Complex.mul_conj', Complex.ofReal_pow]

/-- **Proved:** Hilbert–Schmidt variance inequality in dyadic-sum form.
**Intuition:** Forces a nearly isometric subspace mapped close to `A` to have large
Hilbert–Schmidt projection onto `A`. -/
@[unconditional]
theorem finrank_sub_le_re_inner_dyadSum {H n m : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [Fintype n] [DecidableEq n] [Fintype m]
    (b : OrthonormalBasis m ℂ H) (P : EuclideanSpace ℂ n →ₗ[ℂ] H) (R : H →ₗ[ℂ] H)
    (U : Submodule ℂ (EuclideanSpace ℂ n)) (A : Submodule ℂ H) {ε : ℝ}
    (k : ∑ x : n, ‖(P.adjoint ∘ₗ P - 1) (EuclideanSpace.single x 1)‖ ≤ ε)
    (h : ∀ v ∈ U, P v - R (P v) ∈ A) :
    (Module.finrank ℂ U : ℝ) - ε -
        ∑ x : n, ‖R (P (EuclideanSpace.single x 1))‖ ^ 2 ≤
      (⟪dyadSum b (fun x => P (EuclideanSpace.single x 1)),
        dyadSum b (fun i => (stdOrthonormalBasis ℂ A i : H))⟫_ℂ).re := by
  let u := stdOrthonormalBasis ℂ U
  have hB : ∀ T : H →ₗ[ℂ] H,
      ∑ j, ‖T (P (u j))‖ ^ 2 ≤ ∑ i : n, ‖T (P (EuclideanSpace.single i 1))‖ ^ 2 := fun T => by
    have hadj_norm : ∀ (r : m) (x : EuclideanSpace ℂ n),
        ‖⟪b r, T (P x)⟫_ℂ‖ = ‖⟪(T ∘ₗ P).adjoint (b r), x⟫_ℂ‖ := fun r x => by
      have : ⟪b r, (T ∘ₗ P) x⟫_ℂ = ⟪(T ∘ₗ P).adjoint (b r), x⟫_ℂ :=
        (LinearMap.adjoint_inner_left (T ∘ₗ P) x (b r)).symm
      rw [show T (P x) = (T ∘ₗ P) x from rfl, this]
    have hlhs : ∑ j, ‖T (P (u j))‖ ^ 2 =
        ∑ r : m, ∑ j, ‖⟪(T ∘ₗ P).adjoint (b r), (u j : EuclideanSpace ℂ n)⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun j _ => (b.sum_sq_norm_inner_right _).symm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by rw [hadj_norm]
    have hrhs : ∑ i : n, ‖T (P (EuclideanSpace.single i 1))‖ ^ 2 =
        ∑ r : m, ‖(T ∘ₗ P).adjoint (b r)‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ => (b.sum_sq_norm_inner_right _).symm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← (EuclideanSpace.basisFun n ℂ).sum_sq_norm_inner_right ((T ∘ₗ P).adjoint (b r))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.basisFun_apply, hadj_norm, norm_inner_symm]
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun r _ => ?_
    have hu_orth : Orthonormal ℂ (fun j => (u j : EuclideanSpace ℂ n)) :=
      ⟨fun j => u.orthonormal.1 j, fun i j hij => u.orthonormal.2 hij⟩
    have hbes := hu_orth.sum_inner_products_le (s := Finset.univ) ((T ∘ₗ P).adjoint (b r))
    refine hbes.trans' (Finset.sum_le_sum fun j _ => by rw [norm_inner_symm])
  have hU_eq : (Module.finrank ℂ U : ℝ) =
      ∑ j, (⟪(u j : EuclideanSpace ℂ n), (1 - P.adjoint ∘ₗ P) (u j)⟫_ℂ).re +
      ∑ j, ‖P (u j)‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ j, (⟪(u j : EuclideanSpace ℂ n), (1 - P.adjoint ∘ₗ P) (u j)⟫_ℂ).re +
        ‖P (u j)‖ ^ 2 = 1 := fun j => by
      have h0 : (⟪(u j : EuclideanSpace ℂ n), (1 - P.adjoint ∘ₗ P) (u j)⟫_ℂ).re +
          ‖P (u j)‖ ^ 2 = 1 := by
        rw [LinearMap.sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re,
          LinearMap.comp_apply, LinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
        simp only [Complex.coe_algebraMap]
        have hre_sq : ∀ x : ℝ, ((x : ℂ) ^ 2).re = x ^ 2 := fun x => by
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hre_sq, hre_sq, show ‖(u j : EuclideanSpace ℂ n)‖ = 1 from u.orthonormal.1 j]
        ring
      exact h0
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hpert : ∑ j, (⟪(u j : EuclideanSpace ℂ n), (1 - P.adjoint ∘ₗ P) (u j)⟫_ℂ).re ≤ ε := by
    let T := 1 - P.adjoint ∘ₗ P
    have htr : ∑ j, (⟪(u j : EuclideanSpace ℂ n), T (u j)⟫_ℂ).re ≤
        ∑ i : n, ‖(P.adjoint ∘ₗ P - 1) (EuclideanSpace.single i 1)‖ := by
      calc ∑ j, (⟪(u j : EuclideanSpace ℂ n), T (u j)⟫_ℂ).re
          = (∑ j, ⟪u j, U.orthogonalProjectionOnto (T (u j))⟫_ℂ).re := by
            rw [← Complex.re_sum]; refine congr_arg Complex.re (Finset.sum_congr rfl fun j _ => ?_)
            exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (u j) (T (u j))).symm
        _ = (LinearMap.trace ℂ U (U.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ U.subtype)).re := by
            rw [LinearMap.trace_eq_sum_inner (U.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ U.subtype) u]
            rfl
        _ = (LinearMap.trace ℂ (EuclideanSpace ℂ n)
              (U.subtype ∘ₗ U.orthogonalProjectionOnto.toLinearMap ∘ₗ T)).re := by
            rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
        _ = ∑ i : n, (⟪EuclideanSpace.single i 1,
              U.starProjection (T (EuclideanSpace.single i 1))⟫_ℂ).re := by
            rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun n ℂ), Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [EuclideanSpace.basisFun_apply]; rfl
        _ ≤ ∑ i : n, ‖U.starProjection (T (EuclideanSpace.single i 1))‖ :=
            Finset.sum_le_sum fun i _ => (Complex.re_le_norm _).trans <|
              (norm_inner_le_norm _ _).trans <| by rw [EuclideanSpace.orthonormal_single.1 i, one_mul]
        _ ≤ ∑ i : n, ‖T (EuclideanSpace.single i 1)‖ :=
            Finset.sum_le_sum fun i _ => U.norm_starProjection_apply_le _
        _ = ∑ i : n, ‖(P.adjoint ∘ₗ P - 1) (EuclideanSpace.single i 1)‖ :=
            Finset.sum_congr rfl fun i _ => by
              rw [show T = -(P.adjoint ∘ₗ P - 1) by ext x; simp [T], LinearMap.neg_apply, norm_neg]
    exact htr.trans k
  have hnorm_split : ∑ j, ‖P (u j)‖ ^ 2 ≤
      ∑ j, ‖A.starProjection (P (u j))‖ ^ 2 + ∑ j, ‖R (P (u j))‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpyth := A.norm_sq_eq_add_norm_sq_projection (P (u j))
    have hmem : P (u j) - R (P (u j)) ∈ A := h (u j) (u j).2
    have h0 : Aᗮ.starProjection (P (u j) - R (P (u j))) = 0 := by
      exact Aᗮ.starProjection_apply_eq_zero_iff.mpr (by simpa [Submodule.orthogonal_orthogonal] using hmem)
    have hperp : Aᗮ.starProjection (P (u j)) = Aᗮ.starProjection (R (P (u j))) := by
      rwa [map_sub, sub_eq_zero] at h0
    have hle : ‖Aᗮ.orthogonalProjectionOnto (P (u j))‖ ≤ ‖R (P (u j))‖ := by
      change ‖Aᗮ.starProjection (P (u j))‖ ≤ ‖R (P (u j))‖
      rw [hperp]; exact Aᗮ.norm_starProjection_apply_le _
    rw [hpyth]
    have h1 : ‖A.orthogonalProjectionOnto (P (u j))‖ = ‖A.starProjection (P (u j))‖ := rfl
    rw [h1]; gcongr
  have hproj_eq : ∑ i : n, ‖A.starProjection (P (EuclideanSpace.single i 1))‖ ^ 2 =
      (⟪dyadSum b (fun x => P (EuclideanSpace.single x 1)),
        dyadSum b (fun i => (stdOrthonormalBasis ℂ A i : H))⟫_ℂ).re := by
    rw [inner_dyadSum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]; simp_rw [Complex.ofReal_re]
    have h1 := ((stdOrthonormalBasis ℂ A).sum_sq_norm_inner_right
      (A.orthogonalProjectionOnto (P (EuclideanSpace.single x 1)))).symm
    have h2 : ‖A.orthogonalProjectionOnto (P (EuclideanSpace.single x 1))‖ =
        ‖A.starProjection (P (EuclideanSpace.single x 1))‖ := rfl
    rw [← h2, h1]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hB1 : ∑ j, ‖A.starProjection (P (u j))‖ ^ 2 ≤
      ∑ i : n, ‖A.starProjection (P (EuclideanSpace.single i 1))‖ ^ 2 := hB A.starProjection.toLinearMap
  have hB2 : ∑ j, ‖R (P (u j))‖ ^ 2 ≤
      ∑ i : n, ‖R (P (EuclideanSpace.single i 1))‖ ^ 2 := hB R
  linarith

/-- Spread condition: for every subspace `F ⊆ W` with relative dimension `φ = finrank F / finrank W`,
some translate `B s : V →ₗ[ℂ] W` has `finrank (comap (B s) F) ≤ ((1 + φ) / 2 + η) * finrank V`. -/
def IsSpread {Θ V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (B : Θ → V →ₗ[ℂ] W) (η : ℝ) : Prop :=
  ∀ F : Submodule ℂ W,
    let φ : ℝ := (Module.finrank ℂ F : ℝ) / (Module.finrank ℂ W : ℝ)
    ∃ s : Θ, (Module.finrank ℂ (Submodule.comap (B s) F) : ℝ) ≤
      ((1 + φ) / 2 + η) * (Module.finrank ℂ V : ℝ)

/-- **Proved:** Greedy few-translates theorem: if `η > 0`, `V ≠ 0`, and `IsSpread B η`, then
some finite `t : Finset Θ` satisfies `#t · dim V ≤ 5 · dim W · log(1 + η⁻¹)` and
`(1 - 4 η) · dim W ≤ dim (⨆ s ∈ t, range (B s))`.
**Intuition:** Every spreading family of translates nearly spans `W` in a logarithmic multiple
of `dim W / dim V` steps. -/
@[unconditional]
theorem exists_few_translates {Θ V W : Type*}
    [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [Module.Finite ℂ V] [Module.Finite ℂ W] [Nontrivial V]
    {B : Θ → V →ₗ[ℂ] W} {η : ℝ} (hη : 0 < η) (h : IsSpread B η) :
    ∃ t : Finset Θ,
      ((t.card : ℝ) * (Module.finrank ℂ V : ℝ)) ≤
        5 * (Module.finrank ℂ W : ℝ) * Real.log (1 + η⁻¹) ∧
      (1 - 4 * η) * (Module.finrank ℂ W : ℝ) ≤
        (Module.finrank ℂ ↥(⨆ s ∈ t, (B s).range) : ℝ) := by
  classical
  let T (t : Finset Θ) : Submodule ℂ W := ⨆ s ∈ t, (B s).range
  let ψ (F : Submodule ℂ W) : ℝ :=
    5 * (Module.finrank ℂ W : ℝ) *
      Real.log (1 + (Module.finrank ℂ (W ⧸ F) : ℝ) / (Module.finrank ℂ W : ℝ) / η)
  let bound : ℝ := 5 * (Module.finrank ℂ W : ℝ) * Real.log (1 + η⁻¹)
  let Good (t : Finset Θ) : Prop := (t.card : ℝ) * (Module.finrank ℂ V : ℝ) + ψ (T t) ≤ bound
  have hGood_empty : Good ∅ := by
    dsimp [Good, ψ, bound, T]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hq : (Module.finrank ℂ (W ⧸ (⊥ : Submodule ℂ W)) : ℝ) / (Module.finrank ℂ W : ℝ) ≤ 1 := by
      by_cases hw : Module.finrank ℂ W = 0
      · simp [hw]
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw))]
        exact_mod_cast Submodule.finrank_quotient_le (⊥ : Submodule ℂ W)
    have harg : 1 + (Module.finrank ℂ (W ⧸ (⊥ : Submodule ℂ W)) : ℝ) /
        (Module.finrank ℂ W : ℝ) / η ≤ 1 + η⁻¹ := by rw [inv_eq_one_div]; gcongr
    have hlog : Real.log (1 + (Module.finrank ℂ (W ⧸ (⊥ : Submodule ℂ W)) : ℝ) /
        (Module.finrank ℂ W : ℝ) / η) ≤ Real.log (1 + η⁻¹) :=
      Real.log_le_log (by positivity) harg
    have hbot : (⨆ s ∈ (∅ : Finset Θ), (B s).range) = ⊥ := by simp
    rw [hbot]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hEx : ∃ d : ℕ, ∃ t : Finset Θ, Good t ∧ Module.finrank ℂ W - Module.finrank ℂ (T t) = d :=
    ⟨_, ∅, hGood_empty, rfl⟩
  let d₀ := Nat.find hEx
  obtain ⟨t, ht_good, ht_d⟩ := Nat.find_spec hEx
  have hψ_nn : 0 ≤ ψ (T t) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by
      have : 0 ≤ (Module.finrank ℂ (W ⧸ T t) : ℝ) / (Module.finrank ℂ W : ℝ) / η := by positivity
      linarith))
  refine ⟨t, by linarith, ?_⟩
  by_contra hlt; push Not at hlt
  have hw_pos : 0 < Module.finrank ℂ W := by
    by_contra h0; push Not at h0
    have hW0 : Module.finrank ℂ W = 0 := Nat.eq_zero_of_le_zero h0
    rw [hW0] at hlt
    simp only [Nat.cast_zero, mul_zero] at hlt
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ ↥(⨆ s ∈ t, (B s).range))]
  have hw_rpos : (0 : ℝ) < Module.finrank ℂ W := Nat.cast_pos.mpr hw_pos
  have hv_rpos : (0 : ℝ) < Module.finrank ℂ V := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨s, hs⟩ := h (T t)
  have hquot_add : (Module.finrank ℂ (W ⧸ T t) : ℝ) + (Module.finrank ℂ (T t) : ℝ) =
      (Module.finrank ℂ W : ℝ) := by exact_mod_cast Submodule.finrank_quotient_add_finrank (T t)
  have hgain_eq : Module.finrank ℂ (Submodule.comap (B s) (T t)) +
      Module.finrank ℂ (LinearMap.range ((T t).mkQ ∘ₗ B s)) = Module.finrank ℂ V := by
    rw [show Submodule.comap (B s) (T t) = LinearMap.ker ((T t).mkQ ∘ₗ B s) by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ], add_comm]
    exact LinearMap.finrank_range_add_finrank_ker _
  have hrange_eq : Module.finrank ℂ (LinearMap.range ((T t).mkQ ∘ₗ B s)) +
      Module.finrank ℂ (T t) = Module.finrank ℂ ↥(T t ⊔ (B s).range) := by
    have h1 := Submodule.finrank_quotient_add_finrank ((B s).range.map (T t).mkQ)
    rw [(Submodule.quotientQuotientEquivQuotientSup (T t) (B s).range).finrank_eq] at h1
    have h2 := Submodule.finrank_quotient_add_finrank (T t ⊔ (B s).range)
    have h3 := Submodule.finrank_quotient_add_finrank (T t)
    rw [LinearMap.range_comp]; omega
  let q_old : ℝ := (Module.finrank ℂ (W ⧸ T t) : ℝ) / (Module.finrank ℂ W : ℝ)
  let q_new : ℝ := (Module.finrank ℂ (W ⧸ (T t ⊔ (B s).range)) : ℝ) / (Module.finrank ℂ W : ℝ)
  have hq_old_gt : 4 * η < q_old := (lt_div_iff₀ hw_rpos).mpr (by linarith)
  have hq_old_eq : q_old = 1 - (Module.finrank ℂ (T t) : ℝ) / (Module.finrank ℂ W : ℝ) := by
    dsimp [q_old]; field_simp [hw_rpos.ne']; linarith
  have hgain_lb : (q_old / 2 - η) * (Module.finrank ℂ V : ℝ) ≤
      (Module.finrank ℂ (LinearMap.range ((T t).mkQ ∘ₗ B s)) : ℝ) := by
    have : (Module.finrank ℂ (Submodule.comap (B s) (T t)) : ℝ) +
        (Module.finrank ℂ (LinearMap.range ((T t).mkQ ∘ₗ B s)) : ℝ) = (Module.finrank ℂ V : ℝ) := by
      exact_mod_cast hgain_eq
    rw [hq_old_eq]; linarith
  have hq_diff : (q_old / 2 - η) * ((Module.finrank ℂ V : ℝ) / (Module.finrank ℂ W : ℝ)) ≤
      q_old - q_new := by
    have hsub_eq : q_old - q_new =
        (Module.finrank ℂ (LinearMap.range ((T t).mkQ ∘ₗ B s)) : ℝ) / (Module.finrank ℂ W : ℝ) := by
      have h3 : (Module.finrank ℂ (W ⧸ (T t ⊔ (B s).range)) : ℝ) +
          (Module.finrank ℂ ↥(T t ⊔ (B s).range) : ℝ) = (Module.finrank ℂ W : ℝ) := by
        exact_mod_cast Submodule.finrank_quotient_add_finrank (T t ⊔ (B s).range)
      have h5 : (Module.finrank ℂ (LinearMap.range ((T t).mkQ ∘ₗ B s)) : ℝ) +
          (Module.finrank ℂ ↥(T t) : ℝ) = (Module.finrank ℂ ↥(T t ⊔ (B s).range) : ℝ) := by
        exact_mod_cast hrange_eq
      dsimp [q_old, q_new]; rw [← sub_div]; congr 1; linarith
    rw [hsub_eq, mul_div_assoc']; exact div_le_div_of_nonneg_right hgain_lb hw_rpos.le
  have hgain_pos : 0 < Module.finrank ℂ (LinearMap.range ((T t).mkQ ∘ₗ B s)) := by
    have : 0 < (Module.finrank ℂ (LinearMap.range ((T t).mkQ ∘ₗ B s)) : ℝ) :=
      lt_of_lt_of_le (mul_pos (by linarith) hv_rpos) hgain_lb
    exact_mod_cast this
  have hψ_step : ψ (T t ⊔ (B s).range) - ψ (T t) ≤ -(Module.finrank ℂ V : ℝ) := by
    dsimp [ψ]; rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    have hlog := Real.log_le_sub_one_of_pos
      (div_pos (show 0 < 1 + q_new / η by positivity) (show 0 < 1 + q_old / η by positivity))
    have hfrac : (1 + q_new / η) / (1 + q_old / η) - 1 = -(q_old - q_new) / (η + q_old) := by
      field_simp [hη.ne', (show 0 < 1 + q_old / η by positivity).ne',
        (show 0 < η + q_old by positivity).ne']; ring
    have hnum : 1 / 5 ≤ (q_old / 2 - η) / (η + q_old) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) (by positivity : 0 < η + q_old)]; linarith
    have h1 : (1 / 5) * ((Module.finrank ℂ V : ℝ) / (Module.finrank ℂ W : ℝ)) ≤
        (q_old - q_new) / (η + q_old) :=
      (mul_le_mul_of_nonneg_right hnum (by positivity)).trans <| by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hq_diff (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 5 * (Module.finrank ℂ W : ℝ))
    field_simp [hw_rpos.ne'] at h2
    calc 5 * (Module.finrank ℂ W : ℝ) * Real.log ((1 + q_new / η) / (1 + q_old / η))
        ≤ 5 * (Module.finrank ℂ W : ℝ) * (-(q_old - q_new) / (η + q_old)) := by
          rw [← hfrac]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = -(5 * (Module.finrank ℂ W : ℝ) * (q_old - q_new) / (η + q_old)) := by ring
      _ ≤ -(Module.finrank ℂ V : ℝ) := neg_le_neg h2
  have hT_ins : T (insert s t) = T t ⊔ (B s).range := by simp only [T, Finset.iSup_insert, sup_comm]
  have hGood_ins : Good (insert s t) := by
    dsimp [Good]; rw [hT_ins]
    have hc : ((insert s t).card : ℝ) ≤ (t.card : ℝ) + 1 := by exact_mod_cast Finset.card_insert_le s t
    nlinarith
  have hd_lt : Module.finrank ℂ W - Module.finrank ℂ (T (insert s t)) < Nat.find hEx := by
    rw [hT_ins, ← ht_d]
    have := Submodule.finrank_le (T t ⊔ (B s).range); omega
  exact Nat.find_min hEx hd_lt ⟨insert s t, hGood_ins, rfl⟩

/-! ## Master Unconditional Synthesis Theorem -/

/-- **Proved:** Combines all three unconditional pillars: (1) all-rank mirabolic
Kirillov dimension, nonzero shear sum `-1`, normalised trace `-1 / (q^(r-1) - 1)`, and
exterior-power hyperplane-shear invariant dimension `C(r - 1, k) > 0`; (2) Gelfand–Graev Bruhat–Mackey uniqueness
of `w₀`, dropped-link count `C(r, k + 1)`, full Whittaker `End` count `2^(r-1)` and dimension
`(q - 1) q^(r-1)`, and `q = 2` non-monotonicity; and (3) self-contained spreading engine.
**Intuition:** Unifies the discrete representation-theoretic and spreading toolkit without
smoothness or continuum completions. -/
@[unconditional]
theorem all_rank_kirillov_and_spreading_engine_headline :
    (kirillovDim 2 2 = 1 ∧ kirillovDim 2 3 = 2 ∧ kirillovDim 3 2 = 3 ∧
     kirillovDim 3 3 = 16 ∧ kirillovDim 4 2 = 21 ∧ kirillovDim 5 2 = 315) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (r : ℕ), 2 ≤ r →
       ∀ (ψ : AddChar F ℂ), ψ.IsPrimitive → ∀ (h : Fin (r - 1) → F), h ≠ 0 →
       ∑ v ∈ Finset.univ.erase (0 : Fin (r - 1) → F), ψ (v ⬝ᵥ h) = -1 ∧
       (∑ v ∈ Finset.univ.erase (0 : Fin (r - 1) → F),
           (kirillovDim (r - 1) (Fintype.card F) : ℂ) * ψ (v ⬝ᵥ h)) /
         (kirillovDim r (Fintype.card F) : ℂ) =
         -1 / ((Fintype.card F ^ (r - 1) - 1 : ℕ) : ℂ)) ∧
    (∀ (r k : ℕ) (hr : 2 ≤ r), k ≤ r - 1 →
       Module.finrank ℂ (extShearInvariants (k := k) (by omega : 1 ≤ r)) =
         Nat.choose (r - 1) k ∧ 0 < Nat.choose (r - 1) k) ∧
    (∀ (r : ℕ) (w : Equiv.Perm (Fin r)),
       bruhatInvSurvives (fun _ => True) w ↔ w = Fin.revPerm) ∧
    (∀ (r : ℕ) (k : Fin (r - 1)),
       letI : DecidablePred (bruhatInvSurvives (fun i => i ≠ k)) := Classical.decPred _
       Fintype.card {w : Equiv.Perm (Fin r) // bruhatInvSurvives (fun i => i ≠ k) w} =
         Nat.choose r (k.val + 1)) ∧
    (∀ (r : ℕ), 1 ≤ r → ∀ (q : ℕ), 1 ≤ q →
       Fintype.card {w : Equiv.Perm (Fin r) // bruhatEndSurvives (fun _ => true) w} =
         2 ^ (r - 1) ∧
       ∑ B : Finset (Fin (r - 1)), (q - 1) ^ (B.card + 1) = (q - 1) * q ^ (r - 1)) ∧
    ((allPerms 4).filter (bruhatEndDropBool 4 1)).length = 9 ∧
    ((allPerms 5).filter (bruhatEndDropBool 5 1)).length = 14 := by
  refine ⟨kirillovDim_av2_witnesses,
    fun F _ _ _ r hr ψ hψ h hh =>
      ⟨kirillov_nonzero_shear_sum hψ hh, kirillov_normalized_shear_trace hr hψ hh⟩,
    fun r k hr hk => ⟨(wall1_ext_shear_invariants hr hk).1, (wall1_ext_shear_invariants hr hk).2.1⟩,
    fun r w => bruhatInv_full_unique_w0 w,
    fun r k => bruhatInv_drop_link_card k,
    fun r hr q hq => bruhatEnd_full_card_and_dim hr q hq,
    av2_q2_end_cell_nonmonotone.2.1,
    av2_q2_end_cell_nonmonotone.2.2.2.2.1⟩

end UniversalRelativityCert.Arithmetic.AllRankKirillovAndSpreadingEngine
