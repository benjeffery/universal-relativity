import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.FoundingObject.RelativeCentreAndModularLattice

/-!
# Complex Ball `B³`, Full Circle Family `dS₃`, Real-Form Bifurcation & Spontaneous Julia Circle

**Proved:** Unconditional (`𝒱 = ∅`) formalization of the full complex projective frame family
`Herm₂(ℂ)` of exact signature `(1, 3)` (`B³ ⊔ S² ⊔ dS₃`), its real-form bifurcation against
the split modular space `M₂(ℝ)` of signature `(2, 2)` inside `M₂(ℂ)`, and the spontaneous
emergence of a unique repelling Julia circle from non-invertible scaled covers `w ↦ c w^n`
without setting any external scale:
1. **`Herm₂(ℂ)` of signature `(1, 3)` (`B³ ⊔ S² ⊔ dS₃`), `GL₂(ℂ)` congruence & `SU(2)`:**
   proves `hermMat t x y z` is Hermitian with determinant `t² - x² - y² - z²`, `congAct g H =
   g H gᴴ` preserves Hermiticity and scales `det` by `|det g|²`, rank-1 `M` (`det M = 0`)
   collapses `B³` onto `S²`, `Stab_{SL₂(ℂ)}(1) = SU(2)` at the shared centre `O = 1 ∈ B³`,
   every sheared/scaled circle `|w - c| = R` is the exact null locus of `circleHerm c R`
   (`det = -R² < 0`), `nullHerm ψ` loses complex-scale phase whereas `det2 ψ₁ ψ₂` retains
   chiral phase `c²` (witnessed at `c = 1 + i`), and `detBC` characterizes both great circles
   around `O = 1` (`R² = 1 + |c|²`) and the real-line equatorial slice `Sym₂(ℝ)` (`y = 0`).
2. **Common complexification `M₂(ℂ)` & real-form bifurcation:** embeds the split `(2, 2)` form
   `realSplitMat t z x y` into `M₂(ℂ)` with determinant `(t² + z²) - (x² + y²)`, and proves
   that `Herm₂(ℂ) ∩ M₂(ℝ) = Sym₂(ℝ)` (signature `(1, 2)`).
3. **Spontaneous Julia-circle emergence (`n = 1` vs. `n ≥ 2`), commuting lock & cardioid:**
   for any `c ∈ ℂ \ {0}`, shows invertible `n = 1` (`w ↦ c w`) never selects a unique circle
   radius, whereas every non-invertible `n ≥ 2` (`w ↦ c w^n`) spawns the unique positive fixed
   radius `juliaRadius c n = ‖c‖ ^ (-1 / (n - 1))`, contracting `0 < R < R_*`, expanding
   `R > R_*`, remaining strictly non-injective on `|w| = R_*` while ramified at `0`, shifting
   covariantly under `w ↦ λ w`, locking commuting prime covers `f_{c₁,m}, f_{c₂,n}` onto one
   common Julia radius, and breaking circle preservation on the sheared circle `|w - 1| = 1`
   via the cardioid cross-ratio witness `-(3 + 4i)/5` (`Im = -4/5 ≠ 0`).

**Intuition:** Separates the invertible frame space `ℙ(Herm₂(ℂ)) = B³ ⊔ S² ⊔ dS₃` (all shears,
radii, and shared centres) from the strictly non-invertible branched cover dynamics, showing
that non-invertibility spontaneously creates a covariant, shared Julia-circle scale without
fixing any ruler and sits in a different real form of `M₂(ℂ)` from the `(2, 2)` Type IV base.

* **Scope:** Treats `2 × 2` Hermitian and complex matrices, `ℂ×` scaled power maps, and
  four-point complex cross-ratios.
* **Verification status:** All theorems are unconditional (`𝒱 = ∅`) from `[propext,
  Classical.choice, Quot.sound]`. The construction retains the family of frames and scales.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.FoundingObject.ComplexBallAndCircleFamily

open Matrix
open UniversalRelativityCert.FoundingObject.RelativeCentreAndModularLattice

/-! ## Section 1: `Herm₂(ℂ)` Signature `(1, 3)`, Congruence, `SU(2)` & Circle Family -/

/-- General `2 × 2` Hermitian matrix parametrized by Minkowski coordinates `(t, x, y, z)`. -/
def hermMat (t x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((t + z : ℝ) : ℂ), (x : ℂ) - (y : ℂ) * Complex.I;
     (x : ℂ) + (y : ℂ) * Complex.I, ((t - z : ℝ) : ℂ)]

/-- Congruence action `g H gᴴ` of `M₂(ℂ)` on `2 × 2` matrices. -/
def congAct (g H : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  g * H * gᴴ

/-- Polarized determinant bilinear form `detBC A B = det(A + B) - det A - det B` on `M₂(ℂ)`. -/
def detBC (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (A + B).det - A.det - B.det

/-- Hermitian matrix representing the circle `|w - c| = R` on `ℂP¹`. -/
def circleHerm (c : ℂ) (R : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, -c; -star c, ((Complex.normSq c - R ^ 2 : ℝ) : ℂ)]

/-- The real-line circle `H₀ = !![0, -i; i, 0]` (`Im(w) = 0`) in `Herm₂(ℂ)`. -/
def realCircleHerm : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- Null rank-`1` Hermitian matrix `ψ ψᴴ` on `S² = ℂP¹`. -/
def nullHerm (ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- Antisymmetric `SL₂(ℂ)`-invariant spinor pair bracket `ψ₁ 0 * ψ₂ 1 - ψ₁ 1 * ψ₂ 0`. -/
def det2 (ψ₁ ψ₂ : Fin 2 → ℂ) : ℂ :=
  ψ₁ 0 * ψ₂ 1 - ψ₁ 1 * ψ₂ 0

/-- **Proved:** Every `hermMat t x y z` is Hermitian (`Hᴴ = H`) and has determinant
`t² - x² - y² - z²`, establishing exact signature `(1, 3)` on `Herm₂(ℂ)`.
**Intuition:** Splits `ℙ(Herm₂(ℂ))` into the shared-centre ball `B³` (`det > 0`), the Riemann
sphere `S²` (`det = 0`), and the full circle family `dS₃` (`det < 0`). -/
@[unconditional]
theorem hermMat_hermitian_and_det (t x y z : ℝ) :
    (hermMat t x y z)ᴴ = hermMat t x y z ∧
    (hermMat t x y z).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermMat, Matrix.conjTranspose_apply]
    ring
  · simp only [hermMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    linear_combination (y : ℂ) ^ 2 * Complex.I_sq

/-- **Proved:** Congruence `congAct g H = g H gᴴ` preserves Hermiticity and scales the
determinant by `|det g|²` (so invertible `g` preserves all three strata, while singular `M`
with `det M = 0` collapses every `H ∈ B³` onto the boundary sphere `det = 0`).
**Intuition:** `PGL₂(ℂ)` acts as frame changes preserving `B³`, `S²`, `dS₃`, whereas the
non-invertible monoid `det M = 0` collapses the interior ball onto `S²`. -/
@[unconditional]
theorem congAct_hermitian_det_and_collapse (g H : Matrix (Fin 2) (Fin 2) ℂ) :
    (Hᴴ = H → (congAct g H)ᴴ = congAct g H) ∧
    (congAct g H).det = (Complex.normSq g.det : ℂ) * H.det ∧
    (g.det = 0 → (congAct g H).det = 0) := by
  have hdet : (congAct g H).det = (Complex.normSq g.det : ℂ) * H.det := by
    unfold congAct
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    have hconj : g.det * star g.det = (Complex.normSq g.det : ℂ) := Complex.mul_conj g.det
    calc g.det * H.det * star g.det = (g.det * star g.det) * H.det := by ring
      _ = (Complex.normSq g.det : ℂ) * H.det := by rw [hconj]
  refine ⟨fun hH => by simp [congAct, Matrix.conjTranspose_mul, hH, Matrix.mul_assoc], hdet, ?_⟩
  intro hg0
  rw [hdet, hg0, Complex.normSq_zero, Complex.ofReal_zero, zero_mul]

/-- **Proved:** The congruence stabilizer of the shared centre `O = 1 ∈ B³` is the unitary
group `g gᴴ = 1`, and for `g ∈ SL₂(ℂ)` this is equivalent to the `SU(2)` entry relations
`g 0 0 = star (g 1 1) ∧ g 0 1 = -star (g 1 0)`.
**Intuition:** Identifies the exact rotational symmetry group `SU(2)` fixing a shared centre
inside the 3-ball `B³`. -/
@[unconditional]
theorem stab_centre_eq_SU2 (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (congAct g 1 = 1 ↔ g * gᴴ = 1) ∧
    (g.det = 1 → (g * gᴴ = 1 ↔ g 0 0 = star (g 1 1) ∧ g 0 1 = -star (g 1 0))) := by
  constructor
  · simp [congAct]
  · intro hdet
    have hinv : g * !![g 1 1, -g 0 1; -g 1 0, g 0 0] = 1 := by
      have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        simpa [Matrix.det_fin_two] using hdet
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hd
      · ring
      · ring
      · linear_combination hd
    have hleft : !![g 1 1, -g 0 1; -g 1 0, g 0 0] * g = 1 := by
      have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        simpa [Matrix.det_fin_two] using hdet
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hd
      · ring
      · ring
      · linear_combination hd
    constructor
    · intro hgu
      have heq : gᴴ = !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
        calc gᴴ = 1 * gᴴ := (Matrix.one_mul _).symm
          _ = (!![g 1 1, -g 0 1; -g 1 0, g 0 0] * g) * gᴴ := by rw [hleft]
          _ = !![g 1 1, -g 0 1; -g 1 0, g 0 0] * (g * gᴴ) := Matrix.mul_assoc _ _ _
          _ = !![g 1 1, -g 0 1; -g 1 0, g 0 0] * 1 := by rw [hgu]
          _ = !![g 1 1, -g 0 1; -g 1 0, g 0 0] := Matrix.mul_one _
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) heq
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) heq
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10
      exact ⟨by simpa using congrArg star h00, by simpa using congrArg star h10⟩
    · rintro ⟨h00, h01⟩
      have h11 : star (g 1 1) = g 0 0 := h00.symm
      have h10 : star (g 1 0) = -g 0 1 := by
        have := congrArg Neg.neg h01
        simpa using this.symm
      have heq : gᴴ = !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
        ext i j
        fin_cases i <;> fin_cases j
        · change star (g 0 0) = g 1 1
          rw [h00, star_star]
        · change star (g 1 0) = -g 0 1
          exact h10
        · change star (g 0 1) = -g 1 0
          rw [h01, star_neg, star_star]
        · change star (g 1 1) = g 0 0
          exact h11
      rw [heq]
      exact hinv

/-- **Proved:** Every circle matrix `circleHerm c R` is Hermitian with determinant `-R²`, and
its null locus on `![w, 1]` is precisely the Euclidean circle `|w - c|² = R²`.
**Intuition:** Encodes the full 3-parameter family of all sheared (`c ∈ ℂ`) and scaled
(`R > 0`) circles on the Riemann sphere inside the negative stratum `dS₃ ⊂ ℙ(Herm₂(ℂ))`. -/
@[unconditional]
theorem circleHerm_properties (c : ℂ) (R : ℝ) (w : ℂ) :
    (circleHerm c R)ᴴ = circleHerm c R ∧
    (circleHerm c R).det = (-(R ^ 2) : ℂ) ∧
    (star ![w, 1] ⬝ᵥ (circleHerm c R).mulVec ![w, 1] = 0 ↔ Complex.normSq (w - c) = R ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [circleHerm, Matrix.conjTranspose_apply]
  · simp only [circleHerm, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hns : c * star c = (Complex.normSq c : ℂ) := Complex.mul_conj c
    push_cast
    linear_combination -hns
  · have hform : star ![w, 1] ⬝ᵥ (circleHerm c R).mulVec ![w, 1] =
        ((Complex.normSq (w - c) - R ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, circleHerm, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val',
        star_one, one_mul, mul_one]
      apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
    rw [hform]
    constructor
    · intro h
      have hreal : Complex.normSq (w - c) - R ^ 2 = 0 := by exact_mod_cast h
      linarith
    · intro h
      have hreal : Complex.normSq (w - c) - R ^ 2 = 0 := by linarith
      simp [hreal]

/-- **Proved:** `nullHerm ψ` is Hermitian of determinant `0` and transforms by `congAct g`,
losing the phase of `c ∈ ℂ×`, whereas the pair bracket `det2 ψ₁ ψ₂` transforms by `g.det` and
retains the chiral phase `c²` (explicitly non-real at `c = 1 + i`).
**Intuition:** Shows the `ℂ×` scaling asymmetry between single null points on `S²` and
antisymmetric spinor pairs. -/
@[unconditional]
theorem nullHerm_and_det2_scaling (g : Matrix (Fin 2) (Fin 2) ℂ) (ψ ψ₁ ψ₂ : Fin 2 → ℂ)
    (c : ℂ) :
    (nullHerm ψ)ᴴ = nullHerm ψ ∧
    (nullHerm ψ).det = 0 ∧
    congAct g (nullHerm ψ) = nullHerm (g.mulVec ψ) ∧
    nullHerm (c • ψ) = (Complex.normSq c : ℂ) • nullHerm ψ ∧
    det2 (g.mulVec ψ₁) (g.mulVec ψ₂) = g.det * det2 ψ₁ ψ₂ ∧
    det2 (c • ψ₁) (c • ψ₂) = c ^ 2 * det2 ψ₁ ψ₂ ∧
    det2 ((1 + Complex.I) • ![1, 0]) ((1 + Complex.I) • ![0, 1]) = 2 * Complex.I := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp [nullHerm, Matrix.conjTranspose_apply, mul_comm]
  · simp [nullHerm, Matrix.det_fin_two]; ring
  · ext i j
    simp only [congAct, nullHerm, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']
    ring
  · ext i j
    simp only [nullHerm, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      star_mul']
    have hc : c * star c = (Complex.normSq c : ℂ) := Complex.mul_conj c
    calc c * ψ i * (star c * star (ψ j)) = (c * star c) * (ψ i * star (ψ j)) := by ring
      _ = (Complex.normSq c : ℂ) * (ψ i * star (ψ j)) := by rw [hc]
  · simp [det2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring
  · simp [det2]; ring
  · simp [det2]; linear_combination Complex.I_sq

/-- **Proved:** Exact shared-centre incidence: a circle `circleHerm c R` is a great circle
centred at `O = 1 ∈ B³` iff `R² = 1 + |c|²`, and `hermMat t x y z` is orthogonal to the
real-line circle `realCircleHerm` iff `y = 0` (the signature-`(1, 2)` slice `Sym₂(ℝ)`).
**Intuition:** Links every circle in `dS₃` directly to its orthogonal shared-centre plane in
`B³`, recovering our real `(1, 2)` founding slice as the orthogonal complement of `C₀`. -/
@[unconditional]
theorem detBC_shared_centre_and_real_slice (c : ℂ) (R t x y z : ℝ) :
    (detBC (circleHerm c R) 1 = 0 ↔ R ^ 2 = 1 + Complex.normSq c) ∧
    (detBC realCircleHerm (hermMat t x y z) = 0 ↔ y = 0) := by
  constructor
  · have hcalc : detBC (circleHerm c R) 1 = ((1 + Complex.normSq c - R ^ 2 : ℝ) : ℂ) := by
      simp only [detBC, circleHerm, Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      push_cast
      ring
    rw [hcalc]
    constructor
    · intro h
      have hreal : 1 + Complex.normSq c - R ^ 2 = 0 := by exact_mod_cast h
      linarith
    · intro h
      have hreal : 1 + Complex.normSq c - R ^ 2 = 0 := by linarith
      simp [hreal]
  · have hcalc : detBC realCircleHerm (hermMat t x y z) = ((-2 * y : ℝ) : ℂ) := by
      simp only [detBC, realCircleHerm, hermMat, Matrix.det_fin_two, Matrix.add_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      apply Complex.ext <;> simp <;> ring
    rw [hcalc]
    constructor
    · intro h
      have hreal : -2 * y = 0 := by exact_mod_cast h
      linarith
    · intro h; simp [h]

/-! ## Section 2: Common Complexification `M₂(ℂ)` & Real-Form Bifurcation `(1, 3)` vs. `(2, 2)` -/

/-- Embedding of the split real `(2, 2)` matrix parametrization into `M₂(ℂ)`. -/
def realSplitMat (t z x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((t + x : ℝ) : ℂ), ((y - z : ℝ) : ℂ);
     ((y + z : ℝ) : ℂ), ((t - x : ℝ) : ℂ)]

/-- **Proved:** Inside `(M₂(ℂ), det)`, the real split form `realSplitMat` has exact signature
`(2, 2)` (matching `M2R_complex_scaling_signature_2_2`), while `Herm₂(ℂ)` has exact signature
`(1, 3)` and their intersection `Herm₂(ℂ) ∩ M₂(ℝ)` is precisely the real symmetric space
`Sym₂(ℝ)` of signature `(1, 2)`.
**Intuition:** Shows the full complex frame space `(1, 3)` and the modular Type IV base `(2, 2)`
are two distinct real forms of the same complex space `M₂(ℂ)` meeting along our real `(1, 2)`
founding space. -/
@[unconditional]
theorem real_form_bifurcation (t z x y : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (realSplitMat t z x y).det = (((t ^ 2 + z ^ 2) - (x ^ 2 + y ^ 2) : ℝ) : ℂ) ∧
    ((realSplitMat t z x y).det = ((Matrix.det !![t + x, y - z; y + z, t - x] : ℝ) : ℂ)) ∧
    ((Mᴴ = M ∧ ∀ i j : Fin 2, (M i j).im = 0) ↔
      (Mᵀ = M ∧ ∀ i j : Fin 2, (M i j).im = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [realSplitMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  · rw [M2R_complex_scaling_signature_2_2]
    simp only [realSplitMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  · have hstar_eq : ∀ w : ℂ, w.im = 0 → star w = w := fun w hw => by
      apply Complex.ext <;> simp [hw]
    constructor
    · rintro ⟨hH, hreal⟩
      refine ⟨?_, hreal⟩
      ext i j
      have hij := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N i j) hH
      simp only [Matrix.conjTranspose_apply, hstar_eq (M j i) (hreal j i)] at hij
      exact hij
    · rintro ⟨hT, hreal⟩
      refine ⟨?_, hreal⟩
      ext i j
      have hij := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N i j) hT
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at hij ⊢
      rw [hstar_eq (M j i) (hreal j i)]
      exact hij

/-! ## Section 3: Spontaneous Julia-Circle Emergence, Commuting Lock & Cardioid Witness -/

/-- Scaled non-invertible power map `f_{c, n}(w) = c * w ^ n` on `ℂ` with arbitrary `c ≠ 0`. -/
def scaledPow (c : ℂ) (n : ℕ) (w : ℂ) : ℂ := c * w ^ n

/-- Spontaneous Julia-circle radius `R_* = ‖c‖ ^ (-1 / (n - 1))` for `c ≠ 0` and `n ≥ 2`. -/
noncomputable def juliaRadius (c : ℂ) (n : ℕ) : ℝ :=
  ‖c‖ ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ))

/-- Complex projective cross-ratio of four points in `ℂ`. -/
noncomputable def crossRatioC (z₁ z₂ z₃ z₄ : ℂ) : ℂ :=
  ((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))

/-- **Proved:** For any nonzero `c : ℂ`, an invertible scaling `n = 1` (`w ↦ c w`) can never
single out a unique positive circle radius: either `‖c‖ ≠ 1` (no fixed circle) or `‖c‖ = 1`
(every positive circle is fixed).
**Intuition:** Invertible maps cannot break scale invariance to pick an invariant circle. -/
@[unconditional]
theorem invertible_no_unique_julia_radius {c : ℂ} (hc : c ≠ 0) :
    (‖c‖ ≠ 1 → ∀ R : ℝ, 0 < R → ‖c‖ * R ≠ R) ∧
    (‖c‖ = 1 → ∀ R : ℝ, 0 < R → ‖c‖ * R = R) ∧
    ¬ ∃! R : ℝ, 0 < R ∧ ‖c‖ * R = R := by
  have _ := hc
  refine ⟨fun hne R hR heq => hne (by nlinarith), fun h1 R _ => by rw [h1, one_mul], ?_⟩
  rintro ⟨R, ⟨hR, heq⟩, huniq⟩
  have h1 : ‖c‖ = 1 := by nlinarith
  have h2 := huniq (2 * R) ⟨by linarith, by rw [h1, one_mul]⟩
  linarith

private lemma norm_mul_juliaRadius_pow {c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    0 < juliaRadius c n ∧ ‖c‖ * (juliaRadius c n) ^ n = juliaRadius c n := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hm_pos_nat : 0 < n - 1 := by omega
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm_pos_nat
  have hRpos : 0 < juliaRadius c n := Real.rpow_pos_of_pos hcpos _
  refine ⟨hRpos, ?_⟩
  have hpow : (juliaRadius c n) ^ (n - 1) = ‖c‖⁻¹ := by
    unfold juliaRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hcpos)]
    have hexp : -(1 : ℝ) / ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) = -1 :=
      div_mul_cancel₀ _ (ne_of_gt hm_pos)
    rw [hexp, Real.rpow_neg_one]
  have hpow_succ : ∀ r : ℝ, r ^ n = r ^ (n - 1) * r := fun r => by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [hpow_succ, ← mul_assoc, hpow, mul_inv_cancel₀ (ne_of_gt hcpos), one_mul]

/-- **Proved:** For every `c ∈ ℂ \ {0}` and every non-invertible degree `n ≥ 2`, `w ↦ c w^n`
spontaneously selects the unique positive fixed radius `R_* = juliaRadius c n`, strictly
contracts every `0 < R < R_*`, strictly expands every `R > R_*`, preserves `|w| = R_*` while
remaining non-injective there (`R_*` and `R_* e^{2πi/n}` collide), and has ramified pole `0`.
**Intuition:** Without choosing any scale constant, non-invertibility forces a unique
inviolate Julia circle separating the shrinking basin of `0` from the expanding basin of `∞`. -/
@[unconditional]
theorem spontaneous_julia_circle {c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    0 < juliaRadius c n ∧
    ‖c‖ * (juliaRadius c n) ^ n = juliaRadius c n ∧
    (∀ R : ℝ, 0 < R → (‖c‖ * R ^ n = R ↔ R = juliaRadius c n)) ∧
    (∀ R : ℝ, 0 < R → R < juliaRadius c n → ‖c‖ * R ^ n < R) ∧
    (∀ R : ℝ, juliaRadius c n < R → R < ‖c‖ * R ^ n) ∧
    (∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧ ‖w₁‖ = juliaRadius c n ∧ ‖w₂‖ = juliaRadius c n ∧
      ‖scaledPow c n w₁‖ = juliaRadius c n ∧ scaledPow c n w₁ = scaledPow c n w₂) ∧
    (∀ w : ℂ, scaledPow c n w = 0 ↔ w = 0) := by
  obtain ⟨hRstar_pos, hfix⟩ := norm_mul_juliaRadius_pow hc hn
  have hm_pos : 0 < n - 1 := by omega
  have hpow_succ : ∀ r : ℝ, r ^ n = r ^ (n - 1) * r := fun r => by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  have hnorm_eq : ‖c‖ = (juliaRadius c n)⁻¹ ^ (n - 1) := by
    have h1 : ‖c‖ * (juliaRadius c n) ^ (n - 1) = 1 := by
      have : (‖c‖ * (juliaRadius c n) ^ (n - 1)) * juliaRadius c n = 1 * juliaRadius c n := by
        rw [mul_assoc, ← hpow_succ, one_mul, hfix]
      exact mul_right_cancel₀ (ne_of_gt hRstar_pos) this
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left h1
  have hlt : ∀ R : ℝ, 0 < R → R < juliaRadius c n → ‖c‖ * R ^ n < R := by
    intro R hR hltR
    have hratio_lt : R / juliaRadius c n < 1 := (div_lt_one hRstar_pos).mpr hltR
    have hratio_pos : 0 < R / juliaRadius c n := div_pos hR hRstar_pos
    have hpow_lt : (R / juliaRadius c n) ^ (n - 1) < 1 :=
      pow_lt_one₀ (le_of_lt hratio_pos) hratio_lt (by omega)
    have hrewrite : ‖c‖ * R ^ n = (R / juliaRadius c n) ^ (n - 1) * R := by
      rw [hnorm_eq, hpow_succ R, div_pow, inv_pow]
      ring
    rw [hrewrite]
    nlinarith
  have hgt : ∀ R : ℝ, juliaRadius c n < R → R < ‖c‖ * R ^ n := by
    intro R hgtR
    have hR : 0 < R := lt_trans hRstar_pos hgtR
    have hratio_gt : 1 < R / juliaRadius c n := (one_lt_div hRstar_pos).mpr hgtR
    have hpow_gt : 1 < (R / juliaRadius c n) ^ (n - 1) := one_lt_pow₀ hratio_gt (by omega)
    have hrewrite : ‖c‖ * R ^ n = (R / juliaRadius c n) ^ (n - 1) * R := by
      rw [hnorm_eq, hpow_succ R, div_pow, inv_pow]
      ring
    rw [hrewrite]
    nlinarith
  have huniq : ∀ R : ℝ, 0 < R → (‖c‖ * R ^ n = R ↔ R = juliaRadius c n) := by
    intro R hR
    constructor
    · intro heq
      rcases lt_trichotomy R (juliaRadius c n) with h1 | h2 | h3
      · exfalso; linarith [hlt R hR h1]
      · exact h2
      · exfalso; linarith [hgt R h3]
    · rintro rfl; exact hfix
  let θ : ℝ := 2 * Real.pi / (n : ℝ)
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hζ_pow : ζ ^ n = 1 := by
    change (Complex.exp ((θ : ℂ) * Complex.I)) ^ n = 1
    rw [← Complex.exp_nat_mul]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (n : ℂ) * ((θ : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
      dsimp only [θ]
      push_cast
      field_simp [hnC]
    rw [harg]
    exact Complex.exp_two_pi_mul_I
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    have hre : Real.cos θ = 1 := by
      have h := congrArg Complex.re h1
      change (Complex.exp ((θ : ℂ) * Complex.I)).re = 1 at h
      rwa [Complex.exp_ofReal_mul_I_re] at h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
    have hθ_le : θ ≤ Real.pi := by
      dsimp only [θ]
      have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_iff₀ hn_pos]
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos θ < 1 := by
      calc Real.cos θ < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_le⟩ hθ_pos
        _ = 1 := Real.cos_zero
    linarith
  have hnoninj : ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧ ‖w₁‖ = juliaRadius c n ∧ ‖w₂‖ = juliaRadius c n ∧
      ‖scaledPow c n w₁‖ = juliaRadius c n ∧ scaledPow c n w₁ = scaledPow c n w₂ := by
    refine ⟨(juliaRadius c n : ℂ), (juliaRadius c n : ℂ) * ζ, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have hRc : (juliaRadius c n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hRstar_pos)
      exact hζ_ne_one (by apply mul_left_cancel₀ hRc; simpa using h.symm)
    · rw [Complex.norm_real, Real.norm_of_nonneg hRstar_pos.le]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRstar_pos.le, hζ_norm, mul_one]
    · unfold scaledPow
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hRstar_pos.le, hfix]
    · unfold scaledPow
      rw [mul_pow, hζ_pow, mul_one]
  refine ⟨hRstar_pos, hfix, huniq, hlt, hgt, hnoninj, ?_⟩
  intro w
  simp [scaledPow, hc, pow_eq_zero_iff (by omega : n ≠ 0)]

/-- **Proved:** Conjugating `scaledPow c n` by any complex dilation `w ↦ λ w` (`λ ≠ 0`) yields
`scaledPow (c * (λ^(n-1))⁻¹) n`, whose Julia radius scales covariantly to `‖λ‖ * juliaRadius c n`.
**Intuition:** The emergent Julia scale is purely relative to the complex frame, never tied to
an external ruler. -/
@[unconditional]
theorem julia_radius_dilation_covariant {lam c : ℂ} (hlam : lam ≠ 0) (hc : c ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (w : ℂ) :
    lam * scaledPow c n (lam⁻¹ * w) = scaledPow (c * (lam ^ (n - 1))⁻¹) n w ∧
    juliaRadius (c * (lam ^ (n - 1))⁻¹) n = ‖lam‖ * juliaRadius c n := by
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  constructor
  · unfold scaledPow
    have hpow_succ : ∀ z : ℂ, z ^ n = z ^ (n - 1) * z := fun z => by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [mul_pow, inv_pow, hpow_succ lam]
    field_simp [hlam]
  · unfold juliaRadius
    rw [norm_mul, norm_inv, norm_pow,
      Real.mul_rpow hc_pos.le (inv_nonneg.mpr (pow_nonneg hlam_pos.le _)),
      Real.inv_rpow (pow_nonneg hlam_pos.le _),
      ← Real.rpow_natCast ‖lam‖ (n - 1),
      ← Real.rpow_mul hlam_pos.le]
    have hexp : ((n - 1 : ℕ) : ℝ) * (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ)) = -1 :=
      mul_div_cancel₀ _ (ne_of_gt hm_pos)
    rw [hexp, Real.rpow_neg_one, inv_inv, mul_comm]

/-- **Proved:** If two non-invertible scaled covers `scaledPow c₁ m` and `scaledPow c₂ n`
(`c₁, c₂ ≠ 0`, `m, n ≥ 2`) commute everywhere on `ℂ`, then `c₁ c₂^m = c₂ c₁^n`,
`‖c₁‖^(n-1) = ‖c₂‖^(m-1)`, and their spontaneous Julia circles coincide:
`juliaRadius c₁ m = juliaRadius c₂ n`.
**Intuition:** Every commuting prime-cover tower automatically locks onto a single shared
inviolate Julia circle with no external scale adjustment. -/
@[unconditional]
theorem commuting_covers_share_julia_radius {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcomm : ∀ w : ℂ, scaledPow c₁ m (scaledPow c₂ n w) = scaledPow c₂ n (scaledPow c₁ m w)) :
    c₁ * c₂ ^ m = c₂ * c₁ ^ n ∧
    ‖c₁‖ ^ (n - 1) = ‖c₂‖ ^ (m - 1) ∧
    juliaRadius c₁ m = juliaRadius c₂ n := by
  have heq : c₁ * c₂ ^ m = c₂ * c₁ ^ n := by
    have h1 := hcomm 1
    simpa [scaledPow] using h1
  have hnorm : ‖c₁‖ * ‖c₂‖ ^ m = ‖c₂‖ * ‖c₁‖ ^ n := by
    have := congrArg (fun z : ℂ => ‖z‖) heq
    simpa [norm_mul, norm_pow] using this
  have hpos₁ : 0 < ‖c₁‖ := norm_pos_iff.mpr hc₁
  have hpos₂ : 0 < ‖c₂‖ := norm_pos_iff.mpr hc₂
  have hm_split : m = (m - 1) + 1 := by omega
  have hn_split : n = (n - 1) + 1 := by omega
  have hrel : ‖c₁‖ ^ (n - 1) = ‖c₂‖ ^ (m - 1) := by
    have h1 : (‖c₁‖ * ‖c₂‖) * ‖c₂‖ ^ (m - 1) = (‖c₁‖ * ‖c₂‖) * ‖c₁‖ ^ (n - 1) := by
      calc (‖c₁‖ * ‖c₂‖) * ‖c₂‖ ^ (m - 1)
          = ‖c₁‖ * (‖c₂‖ ^ (m - 1) * ‖c₂‖) := by ring
        _ = ‖c₁‖ * ‖c₂‖ ^ m := by
            congr 1; conv_rhs => rw [hm_split, pow_succ]
        _ = ‖c₂‖ * ‖c₁‖ ^ n := hnorm
        _ = ‖c₂‖ * (‖c₁‖ ^ (n - 1) * ‖c₁‖) := by
            congr 1; conv_lhs => rw [hn_split, pow_succ]
        _ = (‖c₁‖ * ‖c₂‖) * ‖c₁‖ ^ (n - 1) := by ring
    exact (mul_left_cancel₀ (mul_ne_zero (ne_of_gt hpos₁) (ne_of_gt hpos₂)) h1).symm
  have hrad : juliaRadius c₁ m = juliaRadius c₂ n := by
    have hfix₂ : ‖c₁‖ * (juliaRadius c₂ n) ^ m = juliaRadius c₂ n := by
      have hm_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hn_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hlog : Real.log ‖c₁‖ * ((n - 1 : ℕ) : ℝ) = Real.log ‖c₂‖ * ((m - 1 : ℕ) : ℝ) := by
        have := congrArg Real.log hrel
        simpa [Real.log_pow, mul_comm] using this
      have hpow_eq : (juliaRadius c₂ n) ^ (m - 1) = ‖c₁‖⁻¹ := by
        unfold juliaRadius
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos₂.le, Real.rpow_def_of_pos hpos₂,
          show ‖c₁‖⁻¹ = Real.exp (-Real.log ‖c₁‖) by rw [Real.exp_neg, Real.exp_log hpos₁]]
        congr 1
        have hdiv : Real.log ‖c₂‖ * (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ)) =
            -Real.log ‖c₁‖ := by
          field_simp [ne_of_gt hn_pos]
          linarith
        exact hdiv
      rw [hm_split, pow_succ, ← mul_assoc, hpow_eq, mul_inv_cancel₀ (ne_of_gt hpos₁), one_mul]
    have ⟨_, _, huniq, _⟩ := spontaneous_julia_circle hc₁ hm
    have hR₂_pos : 0 < juliaRadius c₂ n := (spontaneous_julia_circle hc₂ hn).1
    exact ((huniq (juliaRadius c₂ n) hR₂_pos).mp hfix₂).symm
  exact ⟨heq, hrel, hrad⟩

/-- **Proved:** Cardioid circle-breaking witness: the four points `(0, 2, 1 + i, 1 - i)` all lie
on the sheared circle `|w - 1| = 1` with real cross-ratio (`Im = 0`), while their images
`(0, 4, 2i, -2i)` under `w ↦ w²` have cross-ratio `-(3 + 4i)/5` with imaginary part `-4/5 ≠ 0`.
**Intuition:** Proves that non-invertible covers break out of the circle family `dS₃` (mapping
a sheared circle to a cardioid), separating them sharply from `PGL₂(ℂ)` frame transformations. -/
@[unconditional]
theorem cardioid_breaks_circle_preservation :
    (Complex.normSq ((0 : ℂ) - 1) = 1 ∧ Complex.normSq ((2 : ℂ) - 1) = 1 ∧
      Complex.normSq ((1 + Complex.I) - 1) = 1 ∧ Complex.normSq ((1 - Complex.I) - 1) = 1) ∧
    (crossRatioC 0 2 (1 + Complex.I) (1 - Complex.I)).im = 0 ∧
    ((0 : ℂ) ^ 2 = 0 ∧ (2 : ℂ) ^ 2 = 4 ∧
      (1 + Complex.I) ^ 2 = 2 * Complex.I ∧ (1 - Complex.I) ^ 2 = -2 * Complex.I) ∧
    crossRatioC 0 4 (2 * Complex.I) (-2 * Complex.I) = -(3 + 4 * Complex.I) / 5 ∧
    (crossRatioC 0 4 (2 * Complex.I) (-2 * Complex.I)).im = -4 / 5 := by
  have hcr1 : crossRatioC 0 2 (1 + Complex.I) (1 - Complex.I) = -1 := by
    unfold crossRatioC
    have hd : (0 - (1 - Complex.I)) * (2 - (1 + Complex.I)) ≠ 0 := by
      intro h
      rcases mul_eq_zero.mp h with h1 | h2
      · have hre := congrArg Complex.re h1; norm_num at hre
      · have hre := congrArg Complex.re h2; norm_num at hre
    apply (div_eq_iff hd).mpr
    apply Complex.ext <;> simp <;> ring
  have hcr2 : crossRatioC 0 4 (2 * Complex.I) (-2 * Complex.I) = -(3 + 4 * Complex.I) / 5 := by
    unfold crossRatioC
    have hd : (0 - (-2 * Complex.I)) * (4 - 2 * Complex.I) ≠ 0 := by
      intro h
      rcases mul_eq_zero.mp h with h1 | h2
      · have := congrArg Complex.im h1; simp at this
      · have := congrArg Complex.re h2; norm_num at this
    apply (div_eq_iff hd).mpr
    apply Complex.ext <;> simp <;> ring
  refine ⟨⟨by simp [Complex.normSq_apply], by norm_num [Complex.normSq_apply],
      by simp [Complex.normSq_apply], by simp [Complex.normSq_apply]⟩,
    by rw [hcr1]; simp,
    ⟨by ring, by norm_num,
      by
        apply Complex.ext
        · simp [pow_two]
        · simp [pow_two]; norm_num,
      by
        apply Complex.ext
        · simp [pow_two]
        · simp [pow_two]; norm_num⟩,
    hcr2,
    by rw [hcr2]; simp⟩

/-! ## Section 4: Headline Bundled Certificate -/

/-- **Proved:** Unconditional (`𝒱 = ∅`) headline certificate bundling `Herm₂(ℂ)` signature
`(1, 3)` (`B³ ⊔ S² ⊔ dS₃`), `SU(2)` shared-centre stabilizer, circle family `circleHerm c R`,
spinor phase asymmetry, real-form bifurcation vs. `M₂(ℝ)` `(2, 2)`, spontaneous Julia-circle
emergence (`n = 1` vs. `n ≥ 2`), dilation covariance, commuting-cover lock, and the cardioid
circle-breaking witness.
**Intuition:** Summarizes the complete complex frame space and how non-invertibility
spontaneously generates a shared, covariant circle scale without fixing any external ruler. -/
@[unconditional]
theorem complex_ball_and_circle_family_headline :
    (∀ t x y z : ℝ,
      (hermMat t x y z)ᴴ = hermMat t x y z ∧
      (hermMat t x y z).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ)) ∧
    (∀ g H : Matrix (Fin 2) (Fin 2) ℂ,
      (congAct g H).det = (Complex.normSq g.det : ℂ) * H.det ∧
      (g.det = 0 → (congAct g H).det = 0)) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) ℂ,
      g.det = 1 → (congAct g 1 = 1 ↔ g 0 0 = star (g 1 1) ∧ g 0 1 = -star (g 1 0))) ∧
    (∀ (c : ℂ) (R w : ℝ),
      (circleHerm c R).det = (-(R ^ 2) : ℂ) ∧
      (detBC (circleHerm c R) 1 = 0 ↔ R ^ 2 = 1 + Complex.normSq c) ∧
      (star ![(w : ℂ), 1] ⬝ᵥ (circleHerm c R).mulVec ![(w : ℂ), 1] = 0 ↔
        Complex.normSq ((w : ℂ) - c) = R ^ 2)) ∧
    (∀ (t z x y : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ),
      (realSplitMat t z x y).det = (((t ^ 2 + z ^ 2) - (x ^ 2 + y ^ 2) : ℝ) : ℂ) ∧
      ((Mᴴ = M ∧ ∀ i j : Fin 2, (M i j).im = 0) ↔
        (Mᵀ = M ∧ ∀ i j : Fin 2, (M i j).im = 0))) ∧
    (∀ c : ℂ, c ≠ 0 → ¬ ∃! R : ℝ, 0 < R ∧ ‖c‖ * R = R) ∧
    (∀ (c : ℂ), c ≠ 0 → ∀ n : ℕ, 2 ≤ n →
      0 < juliaRadius c n ∧
      (∀ R : ℝ, 0 < R → (‖c‖ * R ^ n = R ↔ R = juliaRadius c n)) ∧
      (∀ R : ℝ, 0 < R → R < juliaRadius c n → ‖c‖ * R ^ n < R) ∧
      (∀ R : ℝ, juliaRadius c n < R → R < ‖c‖ * R ^ n)) ∧
    (∀ (c₁ c₂ : ℂ), c₁ ≠ 0 → c₂ ≠ 0 → ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
      (∀ w : ℂ, scaledPow c₁ m (scaledPow c₂ n w) = scaledPow c₂ n (scaledPow c₁ m w)) →
      juliaRadius c₁ m = juliaRadius c₂ n) ∧
    (crossRatioC 0 2 (1 + Complex.I) (1 - Complex.I)).im = 0 ∧
    (crossRatioC 0 4 (2 * Complex.I) (-2 * Complex.I)).im = -4 / 5 :=
  ⟨hermMat_hermitian_and_det,
   fun g H => ⟨(congAct_hermitian_det_and_collapse g H).2.1,
     (congAct_hermitian_det_and_collapse g H).2.2⟩,
   fun g hg => (stab_centre_eq_SU2 g).1.trans ((stab_centre_eq_SU2 g).2 hg),
   fun c R w => ⟨(circleHerm_properties c R w).2.1,
     (detBC_shared_centre_and_real_slice c R 0 0 0 0).1,
     (circleHerm_properties c R w).2.2⟩,
   fun t z x y M => ⟨(real_form_bifurcation t z x y M).1,
     (real_form_bifurcation t z x y M).2.2⟩,
   fun _ hc => (invertible_no_unique_julia_radius hc).2.2,
   fun _ hc _ hn => ⟨(spontaneous_julia_circle hc hn).1,
     (spontaneous_julia_circle hc hn).2.2.1,
     (spontaneous_julia_circle hc hn).2.2.2.1,
     (spontaneous_julia_circle hc hn).2.2.2.2.1⟩,
   fun _ _ hc₁ hc₂ _ _ hm hn hcomm => (commuting_covers_share_julia_radius hc₁ hc₂ hm hn hcomm).2.2,
   cardioid_breaks_circle_preservation.2.1,
   cardioid_breaks_circle_preservation.2.2.2.2⟩

end UniversalRelativityCert.FoundingObject.ComplexBallAndCircleFamily
