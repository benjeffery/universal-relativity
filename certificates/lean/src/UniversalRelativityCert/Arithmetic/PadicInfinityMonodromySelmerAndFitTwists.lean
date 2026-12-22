import UniversalRelativityCert.Meta.Epistemic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `p`-adic Infinity Monodromy, Selmer Euler Characteristic, and CRT Fit Twists

**Proved:** Establishes an unconditional (`@[unconditional]`, `𝒱 = ∅`, zero custom assumptions)
Lean 4.36.0 formalisation of the algebraic core anchored at finite-place infinities `∞_ℓ`:
1. **Weil–Deligne monodromy `(ρ, N)` at `∞_ℓ` (over any field `K`):**
   - `2×2` block `frob2 α β := Matrix.diagonal ![α, β]` and `nilpN2 := !![0, 1; 0, 0]`:
     `nilpN2 ^ 2 = 0`, `nilpN2 ≠ 0`, exact compatibility
     `frob2 α β * nilpN2 * frob2 α⁻¹ β⁻¹ = ℓ • nilpN2 ↔ α / β = ℓ`, and exact `N`-weight
     filtration `range N = ker N = span {e₀}`.
   - `3×3` Steinberg block `frob3 ℓ := Matrix.diagonal ![ℓ ^ 2, ℓ, 1]` and
     `nilpN3 := E₀₁ + E₁₂`: `nilpN3 ^ 2 ≠ 0`, `nilpN3 ^ 3 = 0`, `frob3 ℓ * frob3 ℓ⁻¹ = 1`
     (`ℓ ≠ 0`), `frob3 ℓ * nilpN3 * frob3 ℓ⁻¹ = ℓ • nilpN3`, and the full weight filtration.
   - Negative control: unramified `α = β ≠ 0` fails `F N F⁻¹ = ℓ • N` for every `ℓ ≠ 1`
     (hence every rational prime `ℓ`).
2. **Exact Greenberg / Poitou–Tate Selmer Euler characteristic (over any field `K`):**
   - For finite-dimensional `H1`, `Hloc`, `φ : H1 →ₗ[K] Hloc`, `L ≤ Hloc`, and any
     left-nondegenerate bilinear pairing `B : Hloc →ₗ[K] Hloc →ₗ[K] K`, proves
     `finrank L + finrank (localOrth B L) = finrank Hloc`,
     `finrank Sel + finrank Hloc = finrank SelDual + finrank H1 + finrank L` (and its `ℤ` form),
     the `ZMod p` cardinality form `#Sel * #Hloc = #SelDual * #H1 * #L`, and wrong-dimension
     negative controls (general, `ℚ²`, and `(ZMod 3)²`).
3. **CRT simultaneous fit-twist congruences and growing-rank `1 / m` sufficiency:**
   - Existence and uniqueness mod `∏ m_i` for pairwise-coprime positive moduli and prime powers,
     the `{2³, 3², 5, 7, 11}` witness (product `27720`), the non-coprime incompatible control
     (`x ≡ 1 [ZMOD 4] ∧ x ≡ 2 [ZMOD 6]`), the dropped-prime `m₀`-lift failure control, and
     `√x ≤ m → 0 ≤ C → err ≤ C * x ^ ε → err / m ≤ C * x ^ (ε - 1 / 2)` contrasted with fixed
     `m ∈ {1, 2}`.

**Intuition:** Isolates the unconditional local-to-global algebraic skeleton:
Frobenius–monodromy compatibility at `∞_ℓ`, dual Selmer dimension balance, compatible CRT lifts of
fit twists, and the `1 / m` error-decay threshold.

* **Scope:** Finite-dimensional linear algebra, `2×2`/`3×3` monodromy blocks, `ZMod p`
  cardinalities, finite CRT systems, and real-power decay bounds.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Arithmetic.PadicInfinityMonodromySelmerAndFitTwists

open Filter Matrix Submodule
open scoped BigOperators

/-!
## Section 1: Weil–Deligne Monodromy `(ρ, N)` at Finite-Place Infinities `∞_ℓ`
-/

section WeilDeligneMonodromy

variable {K : Type*} [Field K]

/--
**Proved:** The `2×2` diagonal Frobenius matrix `diag(α, β)` over `K`.
-/
def frob2 (α β : K) : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![α, β]

/--
**Proved:** The `2×2` nilpotent monodromy matrix `N₂ = E₀₁` over `K`.
-/
def nilpN2 : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]

/--
**Proved:** `frob2 α β * frob2 α⁻¹ β⁻¹ = 1` for nonzero `α, β ∈ K`.
-/
theorem frob2_mul_inv {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    frob2 α β * frob2 α⁻¹ β⁻¹ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [frob2, Matrix.mul_apply, hα, hβ]

/--
**Proved:** `nilpN2 ^ 2 = 0` and `nilpN2 ≠ 0` over any field `K`.
-/
theorem nilpN2_sq_eq_zero_and_ne_zero :
    (nilpN2 (K := K)) ^ 2 = 0 ∧ (nilpN2 (K := K)) ≠ 0 := by
  refine ⟨?_, fun h => by have := congrFun (congrFun h 0) 1; simp [nilpN2] at this⟩
  rw [pow_two]; ext i j
  fin_cases i <;> fin_cases j <;> simp [nilpN2, Matrix.mul_apply, Fin.sum_univ_two]

/--
**Proved:** Conjugation formula `frob2 α β * nilpN2 * frob2 α⁻¹ β⁻¹ = (α / β) • nilpN2`.
-/
theorem frob2_conj_nilpN2 (α β : K) :
    frob2 α β * nilpN2 * frob2 α⁻¹ β⁻¹ = (α / β) • nilpN2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [frob2, nilpN2, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]

/--
**Proved:** Exact Weil–Deligne compatibility on the `2×2` block over any field `K`:
`frob2 α β * nilpN2 * frob2 α⁻¹ β⁻¹ = ℓ • nilpN2 ↔ α / β = ℓ`.

**Intuition:** On a `2`-dimensional ramified inertia block, Frobenius rescales `N` by `ℓ` iff its
eigenvalue ratio equals `ℓ`.
-/
@[unconditional]
theorem frob2_nilpN2_compat_iff (α β ℓ : K) :
    frob2 α β * nilpN2 * frob2 α⁻¹ β⁻¹ = ℓ • nilpN2 ↔ α / β = ℓ := by
  rw [frob2_conj_nilpN2]
  exact ⟨fun h => by simpa [nilpN2] using congrFun (congrFun h 0) 1, fun h => by rw [h]⟩

/--
**Proved:** Exact `N`-weight filtration on the `2×2` block:
`range N₂ = span {e₀}`, `ker N₂ = span {e₀}`, and hence `range N₂ = ker N₂`.

**Intuition:** The unique `N`-invariant line `span {e₀}` is both image and kernel of `N₂`.
-/
@[unconditional]
theorem nilpN2_weight_filtration :
    LinearMap.range (Matrix.toLin' (nilpN2 (K := K))) = Submodule.span K {![1, 0]} ∧
    LinearMap.ker (Matrix.toLin' (nilpN2 (K := K))) = Submodule.span K {![1, 0]} ∧
    LinearMap.range (Matrix.toLin' (nilpN2 (K := K))) =
      LinearMap.ker (Matrix.toLin' (nilpN2 (K := K))) := by
  have hrange : LinearMap.range (Matrix.toLin' (nilpN2 (K := K))) =
      Submodule.span K {![1, 0]} := by
    ext v; rw [Submodule.mem_span_singleton]; constructor
    · rintro ⟨w, rfl⟩; refine ⟨w 1, ?_⟩
      ext i; fin_cases i <;> simp [nilpN2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rintro ⟨c, rfl⟩; refine ⟨![0, c], ?_⟩
      ext i; fin_cases i <;> simp [nilpN2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hker : LinearMap.ker (Matrix.toLin' (nilpN2 (K := K))) =
      Submodule.span K {![1, 0]} := by
    ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]; constructor
    · intro hv
      have h1 : v 1 = 0 := by
        simpa [nilpN2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
      refine ⟨v 0, ?_⟩; ext i; fin_cases i <;> simp [h1]
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;> simp [nilpN2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hrange, hker, hrange.trans hker.symm⟩

/--
**Proved:** The `3×3` Steinberg Frobenius matrix `diag(ℓ², ℓ, 1)` over `K`.
-/
def frob3 (ℓ : K) : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![ℓ ^ 2, ℓ, 1]

/--
**Proved:** The `3×3` Steinberg monodromy matrix `N₃ = E₀₁ + E₁₂` over `K`.
-/
def nilpN3 : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 0, 0, 1; 0, 0, 0]

/--
**Proved:** `nilpN3` equals the sum of elementary matrices `E₀₁ + E₁₂`.
-/
theorem nilpN3_eq_single_add :
    (nilpN3 (K := K)) =
      Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : K) +
      Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : K) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nilpN3, Matrix.single]

/--
**Proved:** `nilpN3 ^ 2 = E₀₂ ≠ 0` and `nilpN3 ^ 3 = 0` over any field `K`.
-/
theorem nilpN3_nilpotency :
    (nilpN3 (K := K)) ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] ∧
    (nilpN3 (K := K)) ^ 2 ≠ 0 ∧ (nilpN3 (K := K)) ^ 3 = 0 := by
  have hsq : (nilpN3 (K := K)) ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    rw [pow_two]; ext i j
    fin_cases i <;> fin_cases j <;> simp [nilpN3, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨hsq, fun h => by rw [hsq] at h; have := congrFun (congrFun h 0) 2; simp at this, ?_⟩
  rw [pow_succ, hsq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [nilpN3, Matrix.mul_apply, Fin.sum_univ_three]

/--
**Proved:** Exact Weil–Deligne compatibility on the `3×3` Steinberg block:
`frob3 ℓ * nilpN3 * frob3 ℓ⁻¹ = ℓ • nilpN3`.

**Intuition:** Eigenvalues `(ℓ², ℓ, 1)` shift adjacent Steinberg weight steps by exactly `ℓ`.
-/
@[unconditional]
theorem frob3_nilpN3_compat (ℓ : K) :
    frob3 ℓ * nilpN3 * frob3 ℓ⁻¹ = ℓ • nilpN3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [frob3, nilpN3, Matrix.mul_apply, Fin.sum_univ_three, pow_two]

/--
**Proved:** `frob3 ℓ * frob3 ℓ⁻¹ = 1` for nonzero `ℓ ∈ K`.
-/
theorem frob3_mul_inv {ℓ : K} (hℓ : ℓ ≠ 0) : frob3 ℓ * frob3 ℓ⁻¹ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [frob3, Matrix.mul_apply, Fin.sum_univ_three, pow_two, hℓ]
  field_simp [hℓ]

/--
**Proved:** Full `N`-weight filtration on the `3×3` Steinberg block:
`range (N₃²) = ker N₃ = span {e₀}` and `range N₃ = ker (N₃²) = span {e₀, e₁}`.
-/
@[unconditional]
theorem nilpN3_weight_filtration :
    LinearMap.range (Matrix.toLin' ((nilpN3 (K := K)) ^ 2)) = Submodule.span K {![1, 0, 0]} ∧
    LinearMap.ker (Matrix.toLin' (nilpN3 (K := K))) = Submodule.span K {![1, 0, 0]} ∧
    LinearMap.range (Matrix.toLin' (nilpN3 (K := K))) =
      Submodule.span K {![1, 0, 0], ![0, 1, 0]} ∧
    LinearMap.ker (Matrix.toLin' ((nilpN3 (K := K)) ^ 2)) =
      Submodule.span K {![1, 0, 0], ![0, 1, 0]} := by
  have hsq := (nilpN3_nilpotency (K := K)).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsq]; ext v; rw [Submodule.mem_span_singleton]; constructor
    · rintro ⟨w, rfl⟩; refine ⟨w 2, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rintro ⟨c, rfl⟩; refine ⟨![0, 0, c], ?_⟩
      ext i; fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]; constructor
    · intro hv
      have h1 : v 1 = 0 := by simpa [nilpN3, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 0
      have h2 : v 2 = 0 := by simpa [nilpN3, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 1
      refine ⟨v 0, ?_⟩; ext i; fin_cases i <;> simp [h1, h2]
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;> simp [nilpN3, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext v; rw [Submodule.mem_span_pair]; constructor
    · rintro ⟨w, rfl⟩; refine ⟨w 1, w 2, ?_⟩
      ext i; fin_cases i <;> simp [nilpN3, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rintro ⟨a, b, rfl⟩; refine ⟨![0, a, b], ?_⟩
      ext i; fin_cases i <;> simp [nilpN3, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [hsq]; ext v; rw [LinearMap.mem_ker, Submodule.mem_span_pair]; constructor
    · intro hv
      have h2 : v 2 = 0 := by simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 0
      refine ⟨v 0, v 1, ?_⟩; ext i; fin_cases i <;> simp [h2]
    · rintro ⟨a, b, rfl⟩
      ext i; fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/--
**Proved:** Unramified negative control: for `α ≠ 0` and `ℓ ≠ 1`,
`frob2 α α * nilpN2 * frob2 α⁻¹ α⁻¹ = nilpN2 ≠ ℓ • nilpN2`.

**Intuition:** Equal Frobenius eigenvalues cannot sustain nonzero monodromy at any `ℓ ≠ 1`.
-/
@[unconditional]
theorem frob2_unramified_negative_control {α ℓ : K} (hα : α ≠ 0) (hℓ : ℓ ≠ 1) :
    frob2 α α * nilpN2 * frob2 α⁻¹ α⁻¹ = nilpN2 ∧
    frob2 α α * nilpN2 * frob2 α⁻¹ α⁻¹ ≠ ℓ • nilpN2 := by
  have heq : frob2 α α * nilpN2 * frob2 α⁻¹ α⁻¹ = nilpN2 := by
    rw [frob2_conj_nilpN2, div_self hα, one_smul]
  refine ⟨heq, fun h => ?_⟩
  rw [heq] at h
  exact hℓ (by simpa [nilpN2] using (congrFun (congrFun h 0) 1).symm)

/--
**Proved:** Over `ℚ`, unramified `frob2 α α` (`α ≠ 0`) fails `F N F⁻¹ = ℓ • N` for every prime `ℓ`.
-/
@[unconditional]
theorem frob2_unramified_fails_for_all_primes {α : ℚ} (hα : α ≠ 0) {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    frob2 α α * nilpN2 * frob2 α⁻¹ α⁻¹ ≠ (ℓ : ℚ) • nilpN2 :=
  (frob2_unramified_negative_control hα (by exact_mod_cast hℓ.ne_one)).2

end WeilDeligneMonodromy

/-!
## Section 2: Exact Greenberg / Poitou–Tate Selmer Euler Characteristic
-/

section SelmerEulerCharacteristic

variable {K H1 Hloc : Type*} [Field K]
variable [AddCommGroup H1] [Module K H1] [FiniteDimensional K H1]
variable [AddCommGroup Hloc] [Module K Hloc] [FiniteDimensional K Hloc]

/--
**Proved:** The Selmer subspace `Sel := φ⁻¹(L) ≤ H1`.
-/
def selmerSubmodule (φ : H1 →ₗ[K] Hloc) (L : Submodule K Hloc) : Submodule K H1 :=
  Submodule.comap φ L

/--
**Proved:** The left-orthogonal complement `L^⊥ := {y ∈ Hloc | ∀ v ∈ L, B y v = 0}`.
-/
def localOrth (B : Hloc →ₗ[K] Hloc →ₗ[K] K) (L : Submodule K Hloc) : Submodule K Hloc where
  carrier := {y : Hloc | ∀ v ∈ L, B y v = 0}
  add_mem' {a b} ha hb v hv := by simp [ha v hv, hb v hv]
  zero_mem' v _ := by simp
  smul_mem' c {a} ha v hv := by simp [ha v hv]

/--
**Proved:** Dual restriction map `W →ₗ[K] Dual K H1`, sending `y` to `x ↦ B y (φ x)`.
-/
def dualSelmerMap (φ : H1 →ₗ[K] Hloc) (B : Hloc →ₗ[K] Hloc →ₗ[K] K) (W : Submodule K Hloc) :
    W →ₗ[K] Module.Dual K H1 where
  toFun y := (B y.1).comp φ
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

/--
**Proved:** The dual Selmer subspace `SelDual := ker (φ^* ∘ L⊥.subtype) ≤ localOrth B L`.
-/
def selmerDualSubmodule (φ : H1 →ₗ[K] Hloc) (B : Hloc →ₗ[K] Hloc →ₗ[K] K)
    (L : Submodule K Hloc) : Submodule K (localOrth B L) :=
  LinearMap.ker (dualSelmerMap φ B (localOrth B L))

/--
**Proved:** Left nondegeneracy on finite-dimensional `Hloc` induces `Hloc ≃ₗ[K] Dual K Hloc`.
-/
noncomputable def pairingToDualEquiv (B : Hloc →ₗ[K] Hloc →ₗ[K] K)
    (hB : ∀ x : Hloc, (∀ y : Hloc, B x y = 0) → x = 0) :
    Hloc ≃ₗ[K] Module.Dual K Hloc := by
  have hinj : Function.Injective B := fun x₁ x₂ h => sub_eq_zero.mp <| hB (x₁ - x₂) fun y => by
    simpa [map_sub] using sub_eq_zero.mpr (LinearMap.congr_fun h y)
  have hdim := (Subspace.dual_finrank_eq (K := K) (V := Hloc)).symm
  exact LinearEquiv.ofBijective B
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/--
**Proved:** Helper identifying `localOrth B P` linearly with `Dual K (Hloc ⧸ P)`.
-/
private theorem finrank_localOrth_eq_finrank_quot (B : Hloc →ₗ[K] Hloc →ₗ[K] K)
    (hB : ∀ x : Hloc, (∀ y : Hloc, B x y = 0) → x = 0) (P : Submodule K Hloc) :
    Module.finrank K (localOrth B P) = Module.finrank K (Hloc ⧸ P) := by
  let e := pairingToDualEquiv B hB
  let f : localOrth B P →ₗ[K] Module.Dual K (Hloc ⧸ P) :=
    { toFun := fun y => P.liftQ (B y.1) (fun v hv => y.2 v hv)
      map_add' := fun y₁ y₂ => LinearMap.ext fun q => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P q
        change B (y₁.1 + y₂.1) v = B y₁.1 v + B y₂.1 v; simp
      map_smul' := fun c y => LinearMap.ext fun q => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P q
        change B (c • y.1) v = c • B y.1 v; simp }
  have hbij : Function.Bijective f := by
    refine ⟨fun y₁ y₂ h => Subtype.ext <| e.injective <| LinearMap.ext fun v =>
      LinearMap.congr_fun h (P.mkQ v), fun g => ?_⟩
    let y : Hloc := e.symm (g.comp P.mkQ)
    have hBy : ∀ v : Hloc, B y v = g (P.mkQ v) := fun v =>
      LinearMap.congr_fun (e.apply_symm_apply (g.comp P.mkQ)) v
    have hy : y ∈ localOrth B P := fun v hv => by
      rw [hBy, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hv, map_zero]
    refine ⟨⟨y, hy⟩, LinearMap.ext fun q => ?_⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P q
    exact hBy v
  exact (LinearEquiv.ofBijective f hbij).finrank_eq.trans
    (Subspace.dual_finrank_eq (K := K) (V := Hloc ⧸ P))

/--
**Proved:** Exact orthogonal-complement dimension law `finrank L + finrank L^⊥ = finrank Hloc`.
-/
@[unconditional]
theorem finrank_add_finrank_localOrth (B : Hloc →ₗ[K] Hloc →ₗ[K] K)
    (hB : ∀ x : Hloc, (∀ y : Hloc, B x y = 0) → x = 0) (L : Submodule K Hloc) :
    Module.finrank K L + Module.finrank K (localOrth B L) = Module.finrank K Hloc := by
  rw [finrank_localOrth_eq_finrank_quot B hB L, add_comm]
  exact Submodule.finrank_quotient_add_finrank L

/--
**Proved:** Exact Poitou–Tate / Greenberg Selmer Euler characteristic in `ℕ` over any field `K`:
`finrank Sel + finrank Hloc = finrank SelDual + finrank H1 + finrank L`.

**Intuition:** Each dimension added to `L` shifts `dim Sel - dim SelDual` by exactly `+1`.
-/
@[unconditional]
theorem selmer_euler_characteristic_nat (φ : H1 →ₗ[K] Hloc) (B : Hloc →ₗ[K] Hloc →ₗ[K] K)
    (hB : ∀ x : Hloc, (∀ y : Hloc, B x y = 0) → x = 0) (L : Submodule K Hloc) :
    Module.finrank K (selmerSubmodule φ L) + Module.finrank K Hloc =
      Module.finrank K (selmerDualSubmodule φ B L) + Module.finrank K H1 + Module.finrank K L := by
  let ψ : H1 →ₗ[K] Hloc ⧸ L := L.mkQ.comp φ
  have hkerψ : LinearMap.ker ψ = selmerSubmodule φ L := by
    ext x; simp [ψ, selmerSubmodule, Submodule.Quotient.mk_eq_zero]
  have hrn : Module.finrank K (LinearMap.range ψ) + Module.finrank K (selmerSubmodule φ L) =
      Module.finrank K H1 := by rw [← hkerψ]; exact LinearMap.finrank_range_add_finrank_ker ψ
  have hquotL := Submodule.finrank_quotient_add_finrank L
  have hquotCok := Submodule.finrank_quotient_add_finrank (LinearMap.range ψ)
  let P : Submodule K Hloc := L ⊔ LinearMap.range φ
  have hdualEq : Module.finrank K (selmerDualSubmodule φ B L) = Module.finrank K (localOrth B P) := by
    let g : selmerDualSubmodule φ B L →ₗ[K] localOrth B P :=
      { toFun := fun y => ⟨y.1.1, fun v hv => by
          rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, ⟨x, rfl⟩, rfl⟩
          have hφx : B y.1.1 (φ x) = 0 := LinearMap.congr_fun y.2 x
          rw [map_add, y.1.2 a ha, hφx, add_zero]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hbij : Function.Bijective g :=
      ⟨fun _ _ h => Subtype.ext <| Subtype.ext <| congrArg (Subtype.val : localOrth B P → Hloc) h,
       fun y => ⟨⟨⟨y.1, fun v hv => y.2 v (Submodule.mem_sup_left hv)⟩,
         LinearMap.ext fun x => y.2 (φ x) (Submodule.mem_sup_right ⟨x, rfl⟩)⟩, rfl⟩⟩
    exact (LinearEquiv.ofBijective g hbij).finrank_eq
  have hquotP : Module.finrank K (Hloc ⧸ P) = Module.finrank K ((Hloc ⧸ L) ⧸ LinearMap.range ψ) := by
    have hmap : P = Submodule.comap L.mkQ (LinearMap.range ψ) := by
      ext v; simp only [P, ψ, Submodule.mem_comap, LinearMap.mem_range, LinearMap.comp_apply,
        Submodule.mem_sup]
      constructor
      · rintro ⟨a, ha, b, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, by
          change L.mkQ (φ x) = L.mkQ a + L.mkQ (φ x)
          rw [Submodule.mkQ_apply L a, (Submodule.Quotient.mk_eq_zero L).mpr ha, zero_add]⟩
      · rintro ⟨x, hx⟩
        have hsub : v - φ x ∈ L := (Submodule.Quotient.mk_eq_zero L).mp
          (by change L.mkQ (v - φ x) = 0; rw [map_sub, hx, sub_self])
        exact ⟨v - φ x, hsub, φ x, ⟨x, rfl⟩, sub_add_cancel v (φ x)⟩
    let qm : (Hloc ⧸ P) →ₗ[K] ((Hloc ⧸ L) ⧸ LinearMap.range ψ) :=
      P.liftQ ((LinearMap.range ψ).mkQ.comp L.mkQ) (fun v hv => by
        rw [hmap] at hv
        exact (Submodule.Quotient.mk_eq_zero (LinearMap.range ψ)).mpr hv)
    have hbij : Function.Bijective qm := by
      refine ⟨fun a b hab => ?_, fun c => ?_⟩
      · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective P a
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P b
        have hzero : (LinearMap.range ψ).mkQ (L.mkQ (u - v)) = 0 := by
          rw [map_sub, map_sub]; exact sub_eq_zero.mpr hab
        have hmem : u - v ∈ P := by
          rw [hmap]; exact (Submodule.Quotient.mk_eq_zero (LinearMap.range ψ)).mp hzero
        exact (Submodule.Quotient.eq P).mpr hmem
      · obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range ψ) c
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective L q
        exact ⟨P.mkQ v, rfl⟩
    exact (LinearEquiv.ofBijective qm hbij).finrank_eq
  rw [hdualEq, finrank_localOrth_eq_finrank_quot B hB P, hquotP]
  omega

/--
**Proved:** Exact `ℤ`-valued Greenberg / Poitou–Tate Selmer Euler characteristic.
-/
@[unconditional]
theorem selmer_euler_characteristic_int (φ : H1 →ₗ[K] Hloc) (B : Hloc →ₗ[K] Hloc →ₗ[K] K)
    (hB : ∀ x : Hloc, (∀ y : Hloc, B x y = 0) → x = 0) (L : Submodule K Hloc) :
    (Module.finrank K (selmerSubmodule φ L) : ℤ) -
      Module.finrank K (selmerDualSubmodule φ B L) =
    (Module.finrank K H1 : ℤ) - Module.finrank K Hloc + Module.finrank K L := by
  have h := selmer_euler_characteristic_nat φ B hB L; omega

/--
**Proved:** Finite-cardinality form over `ZMod p`: `#Sel * #Hloc = #SelDual * #H1 * #L`.
-/
@[unconditional]
theorem selmer_euler_characteristic_card_zmod {p : ℕ} [Fact p.Prime]
    {V1 Vloc : Type*} [AddCommGroup V1] [Module (ZMod p) V1] [Fintype V1]
    [AddCommGroup Vloc] [Module (ZMod p) Vloc] [Fintype Vloc]
    (φ : V1 →ₗ[ZMod p] Vloc) (B : Vloc →ₗ[ZMod p] Vloc →ₗ[ZMod p] ZMod p)
    (hB : ∀ x : Vloc, (∀ y : Vloc, B x y = 0) → x = 0) (L : Submodule (ZMod p) Vloc)
    [Fintype (selmerSubmodule φ L)] [Fintype (selmerDualSubmodule φ B L)] [Fintype L] :
    Fintype.card (selmerSubmodule φ L) * Fintype.card Vloc =
      Fintype.card (selmerDualSubmodule φ B L) * Fintype.card V1 * Fintype.card L := by
  have h := selmer_euler_characteristic_nat φ B hB L
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := selmerSubmodule φ L),
      Module.card_eq_pow_finrank (K := ZMod p) (V := Vloc),
      Module.card_eq_pow_finrank (K := ZMod p) (V := selmerDualSubmodule φ B L),
      Module.card_eq_pow_finrank (K := ZMod p) (V := V1),
      Module.card_eq_pow_finrank (K := ZMod p) (V := L),
      ZMod.card p, ← pow_add, ← pow_add, ← pow_add]
  congr 1

omit [FiniteDimensional K H1] in
/--
**Proved:** Negative control: when `φ = 0` and `W ≤ Hloc` satisfies
`finrank W ≠ finrank (localOrth B L)`, the Euler characteristic identity fails.

**Intuition:** Replacing `L^⊥` by a subspace of wrong dimension breaks Poitou–Tate balance.
-/
@[unconditional]
theorem selmer_wrong_dual_dim_breaks_euler (B : Hloc →ₗ[K] Hloc →ₗ[K] K)
    (hB : ∀ x : Hloc, (∀ y : Hloc, B x y = 0) → x = 0) (L W : Submodule K Hloc)
    (hW : Module.finrank K W ≠ Module.finrank K (localOrth B L)) :
    Module.finrank K (selmerSubmodule (0 : H1 →ₗ[K] Hloc) L) + Module.finrank K Hloc ≠
      Module.finrank K (LinearMap.ker (dualSelmerMap (0 : H1 →ₗ[K] Hloc) B W)) +
        Module.finrank K H1 + Module.finrank K L := by
  have hsel : selmerSubmodule (0 : H1 →ₗ[K] Hloc) L = ⊤ := by ext x; simp [selmerSubmodule]
  have hker : LinearMap.ker (dualSelmerMap (0 : H1 →ₗ[K] Hloc) B W) = ⊤ := by
    ext y; change dualSelmerMap (0 : H1 →ₗ[K] Hloc) B W y = 0 ↔ True; simp [dualSelmerMap]
  have horth := finrank_add_finrank_localOrth B hB L
  rw [hsel, hker, finrank_top, finrank_top]; omega

/--
**Proved:** Concrete `2`-dimensional negative control over `ℚ` (`W = ⊥`, `1 + 2 ≠ 0 + 1 + 1`).
-/
@[unconditional]
theorem selmer_wrong_dual_concrete_q :
    let B : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
      LinearMap.mk₂ ℚ (fun x y => x 0 * y 0 + x 1 * y 1)
        (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
        (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    let L : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {![1, 0]}
    Module.finrank ℚ (selmerSubmodule (0 : ℚ →ₗ[ℚ] (Fin 2 → ℚ)) L) +
      Module.finrank ℚ (Fin 2 → ℚ) ≠
    Module.finrank ℚ (LinearMap.ker (dualSelmerMap (0 : ℚ →ₗ[ℚ] (Fin 2 → ℚ)) B ⊥)) +
      Module.finrank ℚ ℚ + Module.finrank ℚ L := by
  intro B L
  have hB : ∀ x : Fin 2 → ℚ, (∀ y : Fin 2 → ℚ, B x y = 0) → x = 0 := fun x hx => by
    ext i; fin_cases i
    · simpa [B] using hx ![1, 0]
    · simpa [B] using hx ![0, 1]
  have hL : Module.finrank ℚ L = 1 :=
    finrank_span_singleton (fun h => by have := congrFun h 0; norm_num at this)
  have horth := finrank_add_finrank_localOrth B hB L
  exact selmer_wrong_dual_dim_breaks_euler B hB L ⊥ (by simp [finrank_bot] at horth ⊢; omega)

/--
**Proved:** Concrete `2`-dimensional negative control over `ZMod 3` (`W = ⊥`, `1 + 2 ≠ 0 + 1 + 1`).
-/
@[unconditional]
theorem selmer_wrong_dual_concrete_zmod3 :
    let B : (Fin 2 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      LinearMap.mk₂ (ZMod 3) (fun x y => x 0 * y 0 + x 1 * y 1)
        (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
        (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    let L : Submodule (ZMod 3) (Fin 2 → ZMod 3) := Submodule.span (ZMod 3) {![1, 0]}
    Module.finrank (ZMod 3) (selmerSubmodule (0 : ZMod 3 →ₗ[ZMod 3] (Fin 2 → ZMod 3)) L) +
      Module.finrank (ZMod 3) (Fin 2 → ZMod 3) ≠
    Module.finrank (ZMod 3)
      (LinearMap.ker (dualSelmerMap (0 : ZMod 3 →ₗ[ZMod 3] (Fin 2 → ZMod 3)) B ⊥)) +
      Module.finrank (ZMod 3) (ZMod 3) + Module.finrank (ZMod 3) L := by
  intro B L
  have hB : ∀ x : Fin 2 → ZMod 3, (∀ y : Fin 2 → ZMod 3, B x y = 0) → x = 0 := fun x hx => by
    ext i; fin_cases i
    · simpa [B] using hx ![1, 0]
    · simpa [B] using hx ![0, 1]
  have hL : Module.finrank (ZMod 3) L = 1 :=
    finrank_span_singleton (fun h => by have h0 := congrFun h 0; revert h0; decide)
  have horth := finrank_add_finrank_localOrth B hB L
  exact selmer_wrong_dual_dim_breaks_euler B hB L ⊥ (by simp [finrank_bot] at horth ⊢; omega)

end SelmerEulerCharacteristic

/-!
## Section 3: CRT Simultaneous Fit-Twist Congruences & Growing-Rank `1 / m` Sufficiency
-/

section CRTFitTwists

/--
**Proved:** Head modulus is coprime to the product of the tail moduli.
-/
theorem coprime_head_prod_tail {k : ℕ} (m : Fin (k + 1) → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    Nat.Coprime (m 0) (∏ i : Fin k, m i.succ) :=
  Nat.Coprime.prod_right fun i _ => hcop (Fin.succ_ne_zero i).symm

/--
**Proved:** Unconditional CRT existence and uniqueness modulo `∏ i, m i` for any positive
pairwise-coprime family `m : Fin k → ℕ`.

**Intuition:** Compatible local congruence constraints across pairwise-coprime prime powers
assemble uniquely into one global fit twist modulo the product modulus.
-/
@[unconditional]
theorem crt_pos_exists_and_unique {k : ℕ} (m : Fin k → ℕ) (θ : Fin k → ℤ)
    (hpos : ∀ i, 0 < m i) (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    (∃ t : ℤ, ∀ i : Fin k, t ≡ θ i [ZMOD (m i : ℤ)]) ∧
    (∀ t₁ t₂ : ℤ, (∀ i : Fin k, t₁ ≡ t₂ [ZMOD (m i : ℤ)]) →
      t₁ ≡ t₂ [ZMOD (∏ i : Fin k, m i : ℕ)]) := by
  induction k with
  | zero =>
    exact ⟨⟨0, fun i => Fin.elim0 i⟩, fun _ _ _ => by simp [Int.modEq_iff_dvd]⟩
  | succ k ih =>
    have hcop_tail : Pairwise (fun i j : Fin k => Nat.Coprime (m i.succ) (m j.succ)) :=
      fun _ _ hij => hcop ((Fin.succ_injective k).ne hij)
    obtain ⟨⟨t_tail, ht_tail⟩, huniq_tail⟩ :=
      ih (fun i => m i.succ) (fun i => θ i.succ) (fun i => hpos i.succ) hcop_tail
    have hhead : Nat.Coprime (m 0) (∏ i : Fin k, m i.succ) := coprime_head_prod_tail m hcop
    let M : ℕ := ∏ i : Fin k, m i.succ
    have hMpos : 0 < M := Finset.prod_pos fun i _ => hpos i.succ
    constructor
    · let c := Nat.chineseRemainder hhead (θ 0 % (m 0 : ℤ)).toNat (t_tail % (M : ℤ)).toNat
      refine ⟨(c.1 : ℤ), fun i => Fin.cases ?_ (fun j => ?_) i⟩
      · have h0 : (c.1 : ℤ) ≡ ((θ 0 % (m 0 : ℤ)).toNat : ℤ) [ZMOD (m 0 : ℤ)] := by
          exact_mod_cast c.2.1
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (hpos 0).ne'))] at h0
        exact h0.trans (Int.mod_modEq (θ 0) (m 0 : ℤ))
      · have hM : (c.1 : ℤ) ≡ ((t_tail % (M : ℤ)).toNat : ℤ) [ZMOD (M : ℤ)] := by
          exact_mod_cast c.2.2
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hMpos.ne'))] at hM
        have hdiv : (m j.succ : ℤ) ∣ (M : ℤ) := by
          exact_mod_cast Finset.dvd_prod_of_mem (fun i => m i.succ) (Finset.mem_univ j)
        exact ((hM.trans (Int.mod_modEq t_tail (M : ℤ))).of_dvd hdiv).trans (ht_tail j)
    · intro t₁ t₂ h
      have h0 : (m 0 : ℤ) ∣ (t₂ - t₁) := Int.modEq_iff_dvd.mp (h 0)
      have ht : (M : ℤ) ∣ (t₂ - t₁) :=
        Int.modEq_iff_dvd.mp (huniq_tail t₁ t₂ fun j => h j.succ)
      rw [Int.modEq_iff_dvd, Fin.prod_univ_succ]; push_cast
      have hcopZ : IsCoprime (m 0 : ℤ) (M : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using hhead)
      simpa [M] using hcopZ.mul_dvd h0 ht

/--
**Proved:** Prime-power CRT corollary: for pairwise distinct primes `p i` and exponents `e i`,
simultaneous congruences `t ≡ θ i [ZMOD p i ^ e i]` have a unique solution modulo `∏ p i ^ e i`.
-/
@[unconditional]
theorem crt_prime_powers_exists_and_unique {k : ℕ} (p e : Fin k → ℕ) (θ : Fin k → ℤ)
    (hp : ∀ i, Nat.Prime (p i)) (hdistinct : Function.Injective p) :
    (∃ t : ℤ, ∀ i : Fin k, t ≡ θ i [ZMOD ((p i ^ e i : ℕ) : ℤ)]) ∧
    (∀ t₁ t₂ : ℤ, (∀ i : Fin k, t₁ ≡ t₂ [ZMOD ((p i ^ e i : ℕ) : ℤ)]) →
      t₁ ≡ t₂ [ZMOD (∏ i : Fin k, p i ^ e i : ℕ)]) :=
  crt_pos_exists_and_unique (fun i => p i ^ e i) θ (fun i => pow_pos (hp i).pos (e i))
    fun i j hij => ((Nat.coprime_primes (hp i) (hp j)).mpr (hdistinct.ne hij)).pow (e i) (e j)

/--
**Proved:** Concrete CRT witness on `{2³, 3², 5, 7, 11}` (product `27720`):
`12347 ≡ ![3, 8, 2, 6, 5] [ZMOD ![8, 9, 5, 7, 11]]`, uniquely modulo `27720`.
-/
@[unconditional]
theorem crt_witness_27720 :
    let m : Fin 5 → ℕ := ![8, 9, 5, 7, 11]
    let θ : Fin 5 → ℤ := ![3, 8, 2, 6, 5]
    (∏ i : Fin 5, m i = 27720) ∧
    (∀ i : Fin 5, (12347 : ℤ) ≡ θ i [ZMOD (m i : ℤ)]) ∧
    (∀ t₁ t₂ : ℤ, (∀ i : Fin 5, t₁ ≡ t₂ [ZMOD (m i : ℤ)]) → t₁ ≡ t₂ [ZMOD (27720 : ℤ)]) := by
  intro m θ
  have hprod : ∏ i : Fin 5, m i = 27720 := by simp [m, Fin.prod_univ_five]
  have hcop : Pairwise (fun i j : Fin 5 => Nat.Coprime (m i) (m j)) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [m] <;> decide
  have hpos : ∀ i : Fin 5, 0 < m i := fun i => by fin_cases i <;> simp [m]
  have hcheck : ∀ i : Fin 5, (12347 : ℤ) ≡ θ i [ZMOD (m i : ℤ)] := fun i => by
    fin_cases i <;> simp [m, θ, Int.ModEq]
  exact ⟨hprod, hcheck, fun t₁ t₂ h => by
    have := (crt_pos_exists_and_unique m θ hpos hcop).2 t₁ t₂ h; rwa [hprod] at this⟩

/--
**Proved:** Non-coprime negative control: `x ≡ 1 [ZMOD 4] ∧ x ≡ 2 [ZMOD 6]` has no integer solution.
-/
@[unconditional]
theorem crt_noncoprime_incompatible :
    ¬ ∃ x : ℤ, x ≡ 1 [ZMOD 4] ∧ x ≡ 2 [ZMOD 6] := by
  rintro ⟨x, h4, h6⟩
  have h12 : (1 : ℤ) ≡ 2 [ZMOD 2] :=
    (h4.of_dvd (by norm_num)).symm.trans (h6.of_dvd (by norm_num))
  norm_num [Int.ModEq] at h12

/--
**Proved:** Dropped-prime reciprocity-failure control: dropping `m 0` leaves `m 0` integer lifts
that all match `θ` on every remaining modulus yet are pairwise incongruent mod `m 0` (and mod `∏ m`).

**Intuition:** Omitting one prime-power factor leaves `m 0` lifts violating reciprocity at `m 0`.
-/
@[unconditional]
theorem crt_dropped_prime_leaves_m0_distinct_lifts {k : ℕ} (m : Fin (k + 1) → ℕ)
    (θ : Fin (k + 1) → ℤ) (hpos : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    ∃ lifts : Fin (m 0) → ℤ,
      (∀ r : Fin (m 0), ∀ i : Fin k, lifts r ≡ θ i.succ [ZMOD (m i.succ : ℤ)]) ∧
      (∀ r : Fin (m 0), lifts r ≡ (r.1 : ℤ) [ZMOD (m 0 : ℤ)]) ∧
      (∀ r s : Fin (m 0), r ≠ s → ¬ (lifts r ≡ lifts s [ZMOD (m 0 : ℤ)])) ∧
      (∀ r s : Fin (m 0), r ≠ s → ¬ (lifts r ≡ lifts s [ZMOD (∏ i : Fin (k + 1), m i : ℕ)])) := by
  have hEx : ∀ r : Fin (m 0), ∃ t : ℤ, t ≡ (r.1 : ℤ) [ZMOD (m 0 : ℤ)] ∧
      ∀ i : Fin k, t ≡ θ i.succ [ZMOD (m i.succ : ℤ)] := fun r => by
    obtain ⟨t, ht⟩ := (crt_pos_exists_and_unique m (Fin.cases (r.1 : ℤ) fun i => θ i.succ) hpos hcop).1
    exact ⟨t, ht 0, fun i => ht i.succ⟩
  choose lifts h0 htail using hEx
  have hne0 : ∀ r s : Fin (m 0), r ≠ s → ¬ (lifts r ≡ lifts s [ZMOD (m 0 : ℤ)]) := by
    intro r s hrs hcong
    have hnat : r.1 ≡ s.1 [MOD m 0] := by
      exact_mod_cast (h0 r).symm.trans (hcong.trans (h0 s))
    change r.1 % m 0 = s.1 % m 0 at hnat
    rw [Nat.mod_eq_of_lt r.2, Nat.mod_eq_of_lt s.2] at hnat
    exact hrs (Fin.ext hnat)
  exact ⟨lifts, htail, h0, hne0, fun r s hrs hcong => hne0 r s hrs <|
    hcong.of_dvd (by exact_mod_cast Finset.dvd_prod_of_mem m (Finset.mem_univ (0 : Fin (k + 1))))⟩

/--
**Proved:** Growing-rank sufficiency: `√x ≤ m → 0 ≤ C → err ≤ C * x ^ ε → err / m ≤ C * x ^ (ε - 1 / 2)`.
-/
@[unconditional]
theorem growing_rank_sufficiency {x m C ε err : ℝ}
    (hx : 0 < x) (hm : Real.sqrt x ≤ m) (hC : 0 ≤ C) (herr : err ≤ C * x ^ ε) :
    err / m ≤ C * x ^ (ε - 1 / 2) := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  calc err / m ≤ (C * x ^ ε) / m := div_le_div_of_nonneg_right herr (lt_of_lt_of_le hsq hm).le
    _ ≤ (C * x ^ ε) / Real.sqrt x :=
        div_le_div_of_nonneg_left (mul_nonneg hC (Real.rpow_nonneg hx.le ε)) hsq hm
    _ = C * x ^ (ε - 1 / 2) := by rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hx]

/--
**Proved:** Growing-rank bound `C * x ^ (ε - 1 / 2) → 0` for `ε < 1 / 2`, contrasted with fixed
rank `m ∈ {1, 2}` where `(C / 2) * x ^ ε ≤ (C * x ^ ε) / m → +∞` for `C, ε > 0`.
-/
@[unconditional]
theorem growing_rank_vs_fixed_rank_asymptotics :
    (∀ {C ε : ℝ}, ε < 1 / 2 → Tendsto (fun x : ℝ => C * x ^ (ε - 1 / 2)) atTop (nhds 0)) ∧
    (∀ {C ε m : ℝ}, 0 < C → (m = 1 ∨ m = 2) →
      ∀ x : ℝ, 0 < x → (C / 2) * x ^ ε ≤ (C * x ^ ε) / m) ∧
    (∀ {C ε : ℝ}, 0 < C → 0 < ε → Tendsto (fun x : ℝ => (C / 2) * x ^ ε) atTop atTop) := by
  have hrpow : ∀ {δ : ℝ}, 0 < δ → Tendsto (fun x : ℝ => x ^ δ) atTop atTop := by
    intro δ hδ
    rw [Filter.tendsto_atTop_atTop]; intro M
    refine ⟨max 1 ((max M 0) ^ δ⁻¹), fun x hx => ?_⟩
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (le_max_right M 0) _) (le_trans (le_max_right _ _) hx) hδ.le
    rw [← Real.rpow_mul (le_max_right M 0), inv_mul_cancel₀ hδ.ne', Real.rpow_one] at h2
    exact (le_max_left M 0).trans h2
  refine ⟨?_, ?_, ?_⟩
  · intro C ε hε
    have hpos : 0 < 1 / 2 - ε := by linarith
    have ht : Tendsto (fun x : ℝ => x ^ (-(1 / 2 - ε))) atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp (hrpow hpos)).congr' <| by
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx; exact (Real.rpow_neg hx _).symm
    rw [show (fun x : ℝ => C * x ^ (ε - 1 / 2)) = (fun x : ℝ => C * x ^ (-(1 / 2 - ε))) by ext x; ring_nf]
    simpa using ht.const_mul C
  · intro C ε m hC hm x hx
    rcases hm with rfl | rfl <;> linarith [mul_pos hC (Real.rpow_pos_of_pos hx ε)]
  · intro C ε hC hε
    exact Tendsto.const_mul_atTop (by positivity) (hrpow hε)

end CRTFitTwists

/-!
## Section 4: Unconditional Headline Theorem
-/

/--
**Proved:** Consolidated unconditional (`@[unconditional]`, `𝒱 = ∅`) headline theorem uniting
Weil–Deligne monodromy `(ρ, N)` at `∞_ℓ` (`2×2`, `3×3` Steinberg, unramified control), the exact
Greenberg / Poitou–Tate Selmer Euler characteristic over any field `K`, CRT fit-twist existence
and uniqueness (plus `{2³, 3², 5, 7, 11}` witness and non-coprime control), and growing-rank
`1 / m` sufficiency contrasted with fixed `m ∈ {1, 2}`.

**Intuition:** Packages the complete unconditional algebraic skeleton in one kernel-checked
theorem using only Lean's standard kernel rules.

* **Scope:** Finite-dimensional linear algebra, `2×2`/`3×3` monodromy blocks, finite CRT
  systems, and real-power decay bounds.
-/
@[unconditional]
theorem padic_infinity_monodromy_selmer_and_fit_twists_headline :
    (∀ {K : Type*} [Field K] (α β ℓ : K),
      (nilpN2 (K := K)) ^ 2 = 0 ∧ (nilpN2 (K := K)) ≠ 0 ∧
      (frob2 α β * nilpN2 * frob2 α⁻¹ β⁻¹ = ℓ • nilpN2 ↔ α / β = ℓ) ∧
      LinearMap.range (Matrix.toLin' (nilpN2 (K := K))) =
        LinearMap.ker (Matrix.toLin' (nilpN2 (K := K)))) ∧
    (∀ {K : Type*} [Field K] {ℓ : K}, ℓ ≠ 0 →
      (nilpN3 (K := K)) ^ 2 ≠ 0 ∧ (nilpN3 (K := K)) ^ 3 = 0 ∧
      frob3 ℓ * frob3 ℓ⁻¹ = 1 ∧ frob3 ℓ * nilpN3 * frob3 ℓ⁻¹ = ℓ • nilpN3) ∧
    (∀ {K : Type*} [Field K] {α ℓ : K}, α ≠ 0 → ℓ ≠ 1 →
      frob2 α α * nilpN2 * frob2 α⁻¹ α⁻¹ = nilpN2 ∧
      frob2 α α * nilpN2 * frob2 α⁻¹ α⁻¹ ≠ ℓ • nilpN2) ∧
    (∀ {K H1 Hloc : Type*} [Field K]
      [AddCommGroup H1] [Module K H1] [FiniteDimensional K H1]
      [AddCommGroup Hloc] [Module K Hloc] [FiniteDimensional K Hloc]
      (φ : H1 →ₗ[K] Hloc) (B : Hloc →ₗ[K] Hloc →ₗ[K] K),
      (∀ x : Hloc, (∀ y : Hloc, B x y = 0) → x = 0) → ∀ (L : Submodule K Hloc),
      Module.finrank K L + Module.finrank K (localOrth B L) = Module.finrank K Hloc ∧
      Module.finrank K (selmerSubmodule φ L) + Module.finrank K Hloc =
        Module.finrank K (selmerDualSubmodule φ B L) + Module.finrank K H1 + Module.finrank K L) ∧
    (∀ {k : ℕ} (m : Fin k → ℕ) (θ : Fin k → ℤ),
      (∀ i, 0 < m i) → Pairwise (fun i j => Nat.Coprime (m i) (m j)) →
      (∃ t : ℤ, ∀ i : Fin k, t ≡ θ i [ZMOD (m i : ℤ)]) ∧
      (∀ t₁ t₂ : ℤ, (∀ i : Fin k, t₁ ≡ t₂ [ZMOD (m i : ℤ)]) →
        t₁ ≡ t₂ [ZMOD (∏ i : Fin k, m i : ℕ)])) ∧
    (∏ i : Fin 5, (![8, 9, 5, 7, 11] : Fin 5 → ℕ) i = 27720 ∧
      (∀ i : Fin 5, (12347 : ℤ) ≡ (![3, 8, 2, 6, 5] : Fin 5 → ℤ) i
        [ZMOD ((![8, 9, 5, 7, 11] : Fin 5 → ℕ) i : ℤ)])) ∧
    (¬ ∃ x : ℤ, x ≡ 1 [ZMOD 4] ∧ x ≡ 2 [ZMOD 6]) ∧
    (∀ {x m C ε err : ℝ}, 0 < x → Real.sqrt x ≤ m → 0 ≤ C → err ≤ C * x ^ ε →
      err / m ≤ C * x ^ (ε - 1 / 2)) ∧
    (∀ {C ε : ℝ}, 0 < C → 0 < ε → Tendsto (fun x : ℝ => (C / 2) * x ^ ε) atTop atTop) :=
  ⟨fun α β ℓ => ⟨nilpN2_sq_eq_zero_and_ne_zero.1, nilpN2_sq_eq_zero_and_ne_zero.2,
      frob2_nilpN2_compat_iff α β ℓ, nilpN2_weight_filtration.2.2⟩,
   fun hℓ => ⟨nilpN3_nilpotency.2.1, nilpN3_nilpotency.2.2, frob3_mul_inv hℓ, frob3_nilpN3_compat _⟩,
   fun hα hℓ => frob2_unramified_negative_control hα hℓ,
   fun φ B hB L => ⟨finrank_add_finrank_localOrth B hB L, selmer_euler_characteristic_nat φ B hB L⟩,
   fun m θ hpos hcop => crt_pos_exists_and_unique m θ hpos hcop,
   ⟨crt_witness_27720.1, crt_witness_27720.2.1⟩,
   crt_noncoprime_incompatible,
   fun hx hm hC herr => growing_rank_sufficiency hx hm hC herr,
   fun hC hε => growing_rank_vs_fixed_rank_asymptotics.2.2 hC hε⟩

end UniversalRelativityCert.Arithmetic.PadicInfinityMonodromySelmerAndFitTwists
