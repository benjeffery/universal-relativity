import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Totient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# Free `J`-Antipodal Spinor Bundle Gap, Kramers Symmetry, and Symmetrized Weights

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the free `J`-antipodal spinor bundle,
its exact quaternionic `SU(2)` symmetry and topological mass gap without any background section,
Kramers' orthogonality and antipodal-averaging maximal-mass theorem, squarefree multiplicative vs.
additive symmetrized weights, and the explicit `D°(30)` (`w = 1`) ground-state witness
`E_{free,0} = 2 - √2 < 1 = λ_{odd,0}`:
1. **Free `J`-Antipodal Spinor Algebra, Obstruction & `SU(2)` Symmetry:**
   On `Spinor := ℂ × ℂ` with `jLift (a, b) := (-star b, star a)` and `spinNormSq`, proves
   `jLift_sq` (`jLift (jLift u) = -u`), `jLift_fixed_eq_zero`, and
   `jLift_half_selection_obstruction` (for `u ≠ 0` and `v = jLift u`, `jLift v = -u ≠ u`,
   showing why `Ψ (ι d) = jLift (Ψ d)` requires choosing a half-selection `V₊` when `J² = -I`).
   Proves `su2Mat_mem_su2`, `su2_eq_su2Mat`, and `su2_commutes_with_jLift`: every
   `g : Matrix (Fin 2) (Fin 2) ℂ` with `gᴴ * g = 1` and `g.det = 1` equals `su2Mat a b` with
   `normSq a + normSq b = 1`, commutes with `jLift`, and preserves `spinNormSq`.
2. **Unconditional Free-Bundle Topological Mass Gap:**
   For any nonempty finite type `V`, any connected graph `adj` with positive edge weights `w`,
   any fixed-point-free involution `ι`, and any half-selection `V₊` (`∀ d, ι d ∈ V₊ ↔ d ∉ V₊`),
   proves `free_bundle_energy_pos`: every nonzero `Ψ : V → Spinor` satisfying
   `∀ d ∈ V₊, Ψ (ι d) = jLift (Ψ d)` has strictly positive `bundleEnergy w adj Ψ`, with no
   background section `s` required. Proves `bundleEnergy_su2_invariant` for all `g ∈ SU(2)`.
3. **Exact Kramers Theorem & Kramers-Averaged Maximal Mass `M_rest² = 1`:**
   Proves abstract `kramers_orthogonal` for any anti-unitary operator `Θ` on `Fin n → ℂ` with
   `Θ² = -I`. Constructs the concrete realization `kramersOp V₊ ι` on `V → ℂ`, proves
   anti-linearity, anti-unitarity, `kramersOp_sq`, `kramersOp_orthogonal`, and
   `kramersOp_normSq`, and deduces that the Kramers-averaged probability distribution `pAvg`
   satisfies `pAvg (ι d) = pAvg d`, `∑ d, pAvg d = 1`, `meanBloch pAvg s = 0`, and
   `mRestSq pAvg s = 1` for every antipodal section (`∀ d, blochVec (s (ι d)) = -blochVec (s d)`).
4. **Multiplicative vs. Additive Symmetrized Weights on Squarefree `N`:**
   Proves `totient_mul_div_of_squarefree` and `wSym_constant_of_squarefree`: for every squarefree
   `N` and divisor `d ∣ N`, `wSym β N d = (Nat.totient N : ℝ) / (N : ℝ) ^ β` is constant
   (and for exponent `2 * β`, `wBeta (2 * β) d * wBeta (2 * β) (N / d) = φ(N) / N^(2*β)`).
   Proves `wAdd_antipodal_symmetric` and `wAdd_d30_beta2_nonconstant`: on `D°(30)` at `β = 2`,
   `wAdd (wBeta 2) 30 2 = 257 / 1800 ≠ 59 / 450 = wAdd (wBeta 2) 30 3`.
5. **Explicit `D°(30)` `w = 1` Witness (`E_{free,0} = 2 - √2 < 1 = λ_{odd,0}`):**
   On the `6`-cycle `hexAdj` with `hexInv j = j + 3 mod 6` and `hexHalf = {0, 1, 2}`, links
   `bundleEnergy` identically to the `3`-site Dirichlet path Laplacian `hexFreeLap`, verifies
   the explicit ground state `hexGroundΨ` has eigenvalue `2 - √2`, proves the sharp global
   Rayleigh lower bound with exact `4`-real-dimensional eigenspace characterization, proves
   `2 - √2 < 1`, and certifies the scalar odd-parity mode `hexOddMode` with eigenvalue `1`.

**Intuition:** Dropping any external background section turns the `J`-antipodal spinor bundle
into a quaternionic `SU(2)`-symmetric system whose mass gap is enforced purely by connectivity
and `J`-twist, while Kramers degeneracy symmetrizes antipodal weights to restore maximal Bloch
rest mass `M_rest² = 1` and lowers the `D°(30)` (`w = 1`) ground-state energy from `1` to
`2 - √2`.

* **Scope:** Treats `ℂ²` spinors (`Spinor := ℂ × ℂ`), finite connected weighted graphs,
  finite-dimensional complex spaces `Fin n → ℂ` and `V → ℂ`, squarefree natural numbers `N`,
  and the `D°(30)` `6`-cycle with the explicit half-selection `hexHalf = {0, 1, 2}`. Because
  `jLift² = -I`, the bundle condition `Ψ (ι d) = jLift (Ψ d)` depends on a chosen half-selection
  `V₊`; changing `V₊` changes which edges cross the `J`-seam.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations. Interpreting `bundleEnergy`, `kramersOp`, `pAvg`, `mRestSq`,
  and `hexFreeLap` as physical rest mass, time reversal, and `D°(30)` spectrum is an interpretive
  correspondence, not a premise of any proof here.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Arithmetic.FreeAntipodalSpinorGapAndKramers

open Complex Matrix
open scoped BigOperators ComplexConjugate

-- ## Section 1: Spinor Algebra, `J`-Obstruction & `SU(2)` Symmetry

/-- Two-component complex spinor space `ℂ × ℂ`. -/
abbrev Spinor := ℂ × ℂ

/-- Standard Hermitian inner product `⟨u, v⟩ = star u.1 * v.1 + star u.2 * v.2`. -/
def hInner (u v : Spinor) : ℂ :=
  star u.1 * v.1 + star u.2 * v.2

/-- Squared Hermitian norm `‖u‖² = |u.1|² + |u.2|²` as a real number. -/
def spinNormSq (u : Spinor) : ℝ :=
  Complex.normSq u.1 + Complex.normSq u.2

/-- Quaternionic antipodal spinor lift `J (a, b) = (-star b, star a)`. -/
def jLift (u : Spinor) : Spinor :=
  (-star u.2, star u.1)

/-- Bloch vector `b(s) = (2 Re(a b̄), 2 Im(ā b), |a|² - |b|²) ∈ ℝ³`. -/
def blochVec (s : Spinor) : Fin 3 → ℝ :=
  ![2 * (s.1 * star s.2).re, 2 * (star s.1 * s.2).im,
    Complex.normSq s.1 - Complex.normSq s.2]

/-- Rank-1 outer-product matrix `|s⟩⟨s| = [[a ā, a b̄], [b ā, b b̄]]`. -/
def rank1Proj (s : Spinor) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![s.1 * star s.1, s.1 * star s.2], ![s.2 * star s.1, s.2 * star s.2]]

/-- Mixed spinor density matrix `ρ = ∑ d, p d • |s d⟩⟨s d|` over a finite type `V`. -/
def skyInf {V : Type*} [Fintype V] (p : V → ℝ) (s : V → Spinor) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ d : V, (p d : ℂ) • rank1Proj (s d)

/-- Mean Bloch vector `B = ∑ d, p d • blochVec (s d)` over a finite type `V`. -/
def meanBloch {V : Type*} [Fintype V] (p : V → ℝ) (s : V → Spinor) : Fin 3 → ℝ :=
  ∑ d : V, p d • blochVec (s d)

/-- Invariant rest-mass-squared `m² = 1 - ∑ k, B_k²` over a finite type `V`. -/
def mRestSq {V : Type*} [Fintype V] (p : V → ℝ) (s : V → Spinor) : ℝ :=
  1 - ∑ k : Fin 3, meanBloch p s k ^ 2

/-- Explicit `SU(2)` matrix parameterization `[[a, -star b], [b, star a]]`. -/
def su2Mat (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![a, -star b], ![b, star a]]

/-- Action of a `2 × 2` complex matrix `g` on `Spinor := ℂ × ℂ`, matching `g.mulVec ![u.1, u.2]`. -/
def matAct (g : Matrix (Fin 2) (Fin 2) ℂ) (u : Spinor) : Spinor :=
  (g 0 0 * u.1 + g 0 1 * u.2, g 1 0 * u.1 + g 1 1 * u.2)

private lemma mul_star_eq_normSq_c (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  simpa [Complex.star_def] using Complex.mul_conj z

private lemma star_mul_eq_normSq_c (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, mul_star_eq_normSq_c]

private lemma spinNormSq_nonneg (u : Spinor) : 0 ≤ spinNormSq u :=
  add_nonneg (Complex.normSq_nonneg u.1) (Complex.normSq_nonneg u.2)

private lemma spinNormSq_eq_zero_iff (u : Spinor) : spinNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    simp only [spinNormSq] at h
    have h1 : Complex.normSq u.1 = 0 := by
      linarith [Complex.normSq_nonneg u.1, Complex.normSq_nonneg u.2]
    have h2 : Complex.normSq u.2 = 0 := by
      linarith [Complex.normSq_nonneg u.1, Complex.normSq_nonneg u.2]
    exact Prod.ext (Complex.normSq_eq_zero.mp h1) (Complex.normSq_eq_zero.mp h2)
  · rintro rfl
    simp [spinNormSq]

private lemma matAct_sub (g : Matrix (Fin 2) (Fin 2) ℂ) (u v : Spinor) :
    matAct g (u - v) = matAct g u - matAct g v := by
  ext <;> simp [matAct] <;> ring

private lemma spinNormSq_jLift (u : Spinor) : spinNormSq (jLift u) = spinNormSq u := by
  simp only [spinNormSq, jLift, Complex.normSq_neg, Complex.star_def, Complex.normSq_conj]
  ring

private lemma jLift_sub (u v : Spinor) : jLift (u - v) = jLift u - jLift v := by
  ext <;> simp [jLift]
  ring

private lemma spinNormSq_real_smul (r : ℝ) (u : Spinor) :
    spinNormSq (r • u) = r ^ 2 * spinNormSq u := by
  simp only [spinNormSq, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.normSq_mul,
    Complex.normSq_ofReal]
  ring

/--
**Proved:** The quaternionic antipodal lift squares to minus the identity: `jLift (jLift u) = -u`
for every spinor `u : ℂ × ℂ`.

**Intuition:** Applying the antipodal lift twice rotates a spinor by `2π`, flipping its sign.
-/
@[unconditional]
theorem jLift_sq (u : Spinor) : jLift (jLift u) = -u := by
  ext <;> simp [jLift]

/--
**Proved:** The only fixed point of `jLift` in `ℂ × ℂ` is the zero spinor:
`jLift u = u → u = 0`.

**Intuition:** No nonzero spinor is invariant under the antipodal lift `J` with `J² = -I`.
-/
@[unconditional]
theorem jLift_fixed_eq_zero {u : Spinor} (h : jLift u = u) : u = 0 := by
  have h1 : -star u.2 = u.1 := congrArg Prod.fst h
  have h2 : star u.1 = u.2 := congrArg Prod.snd h
  have hneg : -u.1 = u.1 := by
    calc -u.1 = -star (star u.1) := by rw [star_star]
      _ = -star u.2 := by rw [h2]
      _ = u.1 := h1
  have hu1 : u.1 = 0 := by linear_combination -hneg / 2
  have hu2 : u.2 = 0 := by simpa [hu1] using h2.symm
  exact Prod.ext hu1 hu2

/--
**Proved:** For any nonzero spinor `u` and `v = jLift u`, we have `jLift v = -u` and `u ≠ jLift v`.

**Intuition:** Because `J² = -I`, enforcing `Ψ (ι d) = J Ψ (d)` simultaneously on both members of
an antipodal pair is inconsistent for nonzero spinors, forcing a half-selection `V₊`.
-/
@[unconditional]
theorem jLift_half_selection_obstruction {u v : Spinor} (hu : u ≠ 0) (hv : v = jLift u) :
    jLift v = -u ∧ u ≠ jLift v := by
  have hsq : jLift v = -u := by rw [hv, jLift_sq]
  refine ⟨hsq, ?_⟩
  intro heq
  rw [hsq] at heq
  apply hu
  have h1 : u.1 = 0 := by
    have := congrArg Prod.fst heq
    simp only [Prod.fst_neg] at this
    linear_combination this / 2
  have h2 : u.2 = 0 := by
    have := congrArg Prod.snd heq
    simp only [Prod.snd_neg] at this
    linear_combination this / 2
  exact Prod.ext h1 h2

/--
**Proved:** For all `a, b : ℂ` with `Complex.normSq a + Complex.normSq b = 1`, the matrix
`su2Mat a b = ![![a, -star b], ![b, star a]]` satisfies `(su2Mat a b)ᴴ * su2Mat a b = 1` and
`(su2Mat a b).det = 1`.

**Intuition:** Unit quaternions `|a|² + |b|² = 1` embed identically into `SU(2)`.
-/
@[unconditional]
theorem su2Mat_mem_su2 {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) :
    (su2Mat a b)ᴴ * su2Mat a b = 1 ∧ (su2Mat a b).det = 1 := by
  have hC : star a * a + star b * b = 1 := by
    rw [star_mul_eq_normSq_c, star_mul_eq_normSq_c]
    exact_mod_cast h
  have hC' : a * star a + b * star b = 1 := by
    rw [mul_star_eq_normSq_c, mul_star_eq_normSq_c]
    exact_mod_cast h
  simp only [Complex.star_def] at hC hC'
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · linear_combination hC
    · ring
    · ring
    · linear_combination hC'
  · simp [su2Mat, Matrix.det_fin_two]
    linear_combination hC'

/--
**Proved:** Every `2 × 2` complex matrix `g` satisfying `gᴴ * g = 1` and `g.det = 1` equals
`su2Mat (g 0 0) (g 1 0)` with `Complex.normSq (g 0 0) + Complex.normSq (g 1 0) = 1`.

**Intuition:** The unit-quaternion chart covers all of `SU(2)` globally without restriction.
-/
@[unconditional]
theorem su2_eq_su2Mat {g : Matrix (Fin 2) (Fin 2) ℂ} (hu : gᴴ * g = 1) (hd : g.det = 1) :
    g = su2Mat (g 0 0) (g 1 0) ∧ Complex.normSq (g 0 0) + Complex.normSq (g 1 0) = 1 := by
  let adj : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![g 1 1, -g 0 1], ![-g 1 0, g 0 0]]
  have hgadj : g * adj = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [adj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.isValue,
        ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]
    · rw [Matrix.det_fin_two] at hd; linear_combination hd
    · ring
    · ring
    · rw [Matrix.det_fin_two] at hd; linear_combination hd
  have hconj_eq_adj : gᴴ = adj := by
    calc gᴴ = gᴴ * 1 := (Matrix.mul_one _).symm
      _ = gᴴ * (g * adj) := by rw [hgadj]
      _ = (gᴴ * g) * adj := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * adj := by rw [hu]
      _ = adj := Matrix.one_mul _
  have h01 : star (g 1 0) = -g 0 1 := by
    have := congrArg (fun M => M 0 1) hconj_eq_adj
    simpa [adj, Matrix.conjTranspose_apply] using this
  have h11 : star (g 0 0) = g 1 1 := by
    have := congrArg (fun M => M 1 1) hconj_eq_adj
    simp only [adj, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    have := congrArg star this
    simpa only [star_star] using this.symm
  have h01' : g 0 1 = -star (g 1 0) := by linear_combination h01
  have hmat : g = su2Mat (g 0 0) (g 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat, h01', h11]
  have hnormC : ((Complex.normSq (g 0 0) + Complex.normSq (g 1 0) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_add, ← mul_star_eq_normSq_c, ← mul_star_eq_normSq_c]
    rw [Matrix.det_fin_two, h01', ← h11] at hd
    linear_combination hd
  exact ⟨hmat, by exact_mod_cast hnormC⟩

/--
**Proved:** Every `SU(2)` matrix `su2Mat a b` with `Complex.normSq a + Complex.normSq b = 1`
commutes with `jLift` and preserves `spinNormSq`.

**Intuition:** Global `SU(2)` rotations preserve both the quaternionic structure `J` and the
spinor norm, producing exact quaternionic (`4`-real-dimensional) multiplet symmetry.
-/
@[unconditional]
theorem su2Mat_commutes_with_jLift {a b : ℂ}
    (h : Complex.normSq a + Complex.normSq b = 1) (u : Spinor) :
    matAct (su2Mat a b) (jLift u) = jLift (matAct (su2Mat a b) u) ∧
      spinNormSq (matAct (su2Mat a b) u) = spinNormSq u := by
  constructor
  · ext <;> simp [matAct, su2Mat, jLift]
    ring
  · have hC :
        ((spinNormSq (matAct (su2Mat a b) u) : ℝ) : ℂ) = ((spinNormSq u : ℝ) : ℂ) := by
      simp only [spinNormSq, matAct, su2Mat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.ofReal_add, ← mul_star_eq_normSq_c,
        star_add, star_mul, star_neg, star_star]
      have hnormC : a * star a + b * star b = 1 := by
        rw [mul_star_eq_normSq_c, mul_star_eq_normSq_c]
        exact_mod_cast h
      calc
        (a * u.1 + -star b * u.2) * (star u.1 * star a + star u.2 * -b) +
            (b * u.1 + star a * u.2) * (star u.1 * star b + star u.2 * a)
            = (a * star a + b * star b) * (u.1 * star u.1 + u.2 * star u.2) := by ring
        _ = 1 * (u.1 * star u.1 + u.2 * star u.2) := by rw [hnormC]
        _ = u.1 * star u.1 + u.2 * star u.2 := one_mul _
    exact_mod_cast hC

/--
**Proved:** For every `g : Matrix (Fin 2) (Fin 2) ℂ` satisfying `gᴴ * g = 1` and `g.det = 1`,
`g` commutes with `jLift` and preserves `spinNormSq` on every spinor `u : ℂ × ℂ`.

**Intuition:** Every element of `SU(2)` is a symmetry of the `J`-antipodal spinor fiber.
-/
@[unconditional]
theorem su2_commutes_with_jLift {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : gᴴ * g = 1) (hd : g.det = 1) (u : Spinor) :
    matAct g (jLift u) = jLift (matAct g u) ∧ spinNormSq (matAct g u) = spinNormSq u := by
  obtain ⟨hg, hn⟩ := su2_eq_su2Mat hu hd
  rw [hg]
  exact su2Mat_commutes_with_jLift hn u

-- ## Section 2: Unconditional Free-Bundle Topological Mass Gap

/-- Edge-weighted Dirichlet energy of a spinor configuration `Ψ : V → Spinor` on a finite graph:
`E(Ψ) = ∑ u, ∑ v, if adj u v then w u v * spinNormSq (Ψ u - Ψ v) else 0`. -/
def bundleEnergy {V : Type*} [Fintype V] (w : V → V → ℝ) (adj : V → V → Prop)
    [DecidableRel adj] (Ψ : V → Spinor) : ℝ :=
  ∑ u : V, ∑ v : V, if adj u v then w u v * spinNormSq (Ψ u - Ψ v) else 0

/--
**Proved:** On any nonempty finite connected graph `(V, adj)` with positive edge weights `w`,
fixed-point-free involution `ι`, and half-selection `V₊` (`∀ d, ι d ∈ V₊ ↔ d ∉ V₊`), every
nonzero spinor section `Ψ : V → Spinor` satisfying `∀ d ∈ V₊, Ψ (ι d) = jLift (Ψ d)` has strictly
positive energy `0 < bundleEnergy w adj Ψ`. No background section `s` is required.

**Intuition:** Connectivity forces a zero-energy state to be constant, and the `J`-antipodal
condition forces that constant to be a fixed point of `J`, hence zero.
-/
@[unconditional]
theorem free_bundle_energy_pos {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} {adj : V → V → Prop} [DecidableRel adj]
    {Vp : Finset V} {ι : V → V}
    (hconn : ∀ u v : V, Relation.ReflTransGen adj u v)
    (hw : ∀ u v : V, adj u v → 0 < w u v)
    (hhalf : ∀ d : V, ι d ∈ Vp ↔ d ∉ Vp)
    {Ψ : V → Spinor}
    (hΨ : ∀ d ∈ Vp, Ψ (ι d) = jLift (Ψ d))
    (hne : Ψ ≠ 0) :
    0 < bundleEnergy w adj Ψ := by
  have hterm_nonneg : ∀ u v : V,
      0 ≤ (if adj u v then w u v * spinNormSq (Ψ u - Ψ v) else 0) := by
    intro u v
    split_ifs with h
    · exact mul_nonneg (hw u v h).le (spinNormSq_nonneg _)
    · exact le_rfl
  have hnonneg : 0 ≤ bundleEnergy w adj Ψ :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hterm_nonneg u v
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hzero' : ∑ u : V, ∑ v : V, (if adj u v then w u v * spinNormSq (Ψ u - Ψ v) else 0) = 0 :=
    hzero.symm
  have hedge : ∀ u v : V, adj u v → Ψ u = Ψ v := by
    intro u v huv
    have hu0 : ∑ v' : V, (if adj u v' then w u v' * spinNormSq (Ψ u - Ψ v') else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => Finset.sum_nonneg fun v' _ =>
        hterm_nonneg u' v')).mp hzero' u (Finset.mem_univ u)
    have hv0 : (if adj u v then w u v * spinNormSq (Ψ u - Ψ v) else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun v' _ => hterm_nonneg u v')).mp hu0 v (Finset.mem_univ v)
    simp only [huv, ↓reduceIte, mul_eq_zero] at hv0
    have hns : spinNormSq (Ψ u - Ψ v) = 0 := hv0.resolve_left (ne_of_gt (hw u v huv))
    exact sub_eq_zero.mp ((spinNormSq_eq_zero_iff _).mp hns)
  have hconst : ∀ u v : V, Ψ u = Ψ v := by
    intro u v
    induction hconn u v with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hedge _ _ hstep)
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  have ⟨d, hd⟩ : ∃ d : V, d ∈ Vp := by
    by_cases hx : x ∈ Vp
    · exact ⟨x, hx⟩
    · exact ⟨ι x, (hhalf x).mpr hx⟩
  have hfix : jLift (Ψ d) = Ψ d := by
    rw [← hΨ d hd]
    exact hconst (ι d) d
  have hzero_d : Ψ d = 0 := jLift_fixed_eq_zero hfix
  apply hne
  funext u
  rw [hconst u d, hzero_d]
  rfl

/--
**Proved:** For every `g : Matrix (Fin 2) (Fin 2) ℂ` with `gᴴ * g = 1` and `g.det = 1`, acting
pointwise by `matAct g` preserves both the `J`-antipodal bundle condition
`∀ d ∈ V₊, Ψ (ι d) = jLift (Ψ d)` and the energy `bundleEnergy w adj Ψ`.

**Intuition:** Global `SU(2)` rotations are exact symmetries of the free `J`-antipodal bundle.
-/
@[unconditional]
theorem bundleEnergy_su2_invariant {V : Type*} [Fintype V]
    (w : V → V → ℝ) (adj : V → V → Prop) [DecidableRel adj]
    {g : Matrix (Fin 2) (Fin 2) ℂ} (hu : gᴴ * g = 1) (hd : g.det = 1)
    {Vp : Finset V} {ι : V → V} (Ψ : V → Spinor) :
    ((∀ d ∈ Vp, Ψ (ι d) = jLift (Ψ d)) →
      ∀ d ∈ Vp, matAct g (Ψ (ι d)) = jLift (matAct g (Ψ d))) ∧
    bundleEnergy w adj (fun v => matAct g (Ψ v)) = bundleEnergy w adj Ψ := by
  constructor
  · intro hΨ d hmem
    rw [hΨ d hmem]
    exact (su2_commutes_with_jLift hu hd (Ψ d)).1
  · simp only [bundleEnergy]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rw [← matAct_sub, (su2_commutes_with_jLift hu hd (Ψ u - Ψ v)).2]
    · rfl

-- ## Section 3: Exact Kramers Theorem & Kramers-Averaged Maximal Mass `M_rest² = 1`

/-- Standard Hermitian inner product on `Fin n → ℂ`: `∑ j, star (φ j) * ψ j`. -/
def vecInner {n : ℕ} (φ ψ : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, star (φ j) * ψ j

/-- Standard Hermitian inner product on `V → ℂ` for a finite type `V`. -/
def hInnerV {V : Type*} [Fintype V] (φ ψ : V → ℂ) : ℂ :=
  ∑ d : V, star (φ d) * ψ d

/--
**Proved:** Kramers orthogonality theorem: for any operator `Θ : (Fin n → ℂ) → (Fin n → ℂ)`
satisfying `vecInner (Θ a) (Θ b) = star (vecInner a b)` (anti-unitarity) and `Θ (Θ a) = -a`
(`Θ² = -I`), every vector `φ` is orthogonal to `Θ φ`: `vecInner φ (Θ φ) = 0`.

**Intuition:** An anti-unitary involution squaring to `-1` pairs every state with a strictly
orthogonal Kramers partner, enforcing even degeneracy.
-/
@[unconditional]
theorem kramers_orthogonal {n : ℕ} {Θ : (Fin n → ℂ) → (Fin n → ℂ)}
    (h_antiunit : ∀ a b : Fin n → ℂ, vecInner (Θ a) (Θ b) = star (vecInner a b))
    (h_sq : ∀ a : Fin n → ℂ, Θ (Θ a) = -a)
    (φ : Fin n → ℂ) :
    vecInner φ (Θ φ) = 0 := by
  have hsymm : star (vecInner (Θ φ) φ) = vecInner φ (Θ φ) := by
    simp only [vecInner, star_sum, star_mul, star_star]
  have hneg : vecInner (Θ φ) (-φ) = -vecInner (Θ φ) φ := by
    simp only [vecInner, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hself : vecInner φ (Θ φ) = -vecInner φ (Θ φ) := by
    calc vecInner φ (Θ φ)
        = star (star (vecInner φ (Θ φ))) := (star_star _).symm
      _ = star (vecInner (Θ φ) (Θ (Θ φ))) := by rw [← h_antiunit φ (Θ φ)]
      _ = star (vecInner (Θ φ) (-φ)) := by rw [h_sq φ]
      _ = star (-vecInner (Θ φ) φ) := by rw [hneg]
      _ = -star (vecInner (Θ φ) φ) := star_neg _
      _ = -vecInner φ (Θ φ) := by rw [hsymm]
  linear_combination hself / 2

/-- Concrete Kramers anti-unitary operator on `V → ℂ` associated with a half-selection `V₊` and a
fixed-point-free involution `ι`. -/
def kramersOp {V : Type*} [DecidableEq V] (Vp : Finset V) (ι : V → V)
    (φ : V → ℂ) (d : V) : ℂ :=
  if d ∈ Vp then -star (φ (ι d)) else star (φ (ι d))

/--
**Proved:** The concrete operator `kramersOp V₊ ι` is anti-linear over `ℂ`:
`kramersOp V₊ ι (c • φ + ψ) = star c • kramersOp V₊ ι φ + kramersOp V₊ ι ψ`.

**Intuition:** Complex conjugation twisted by an antipodal sign flips scalar coefficients to
their conjugates.
-/
@[unconditional]
theorem kramersOp_antilinear {V : Type*} [DecidableEq V]
    (Vp : Finset V) (ι : V → V) (c : ℂ) (φ ψ : V → ℂ) :
    kramersOp Vp ι (c • φ + ψ) = star c • kramersOp Vp ι φ + kramersOp Vp ι ψ := by
  funext d
  simp only [kramersOp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul]
  split_ifs <;> ring

/--
**Proved:** For any finite type `V`, involution `ι`, and half-selection `V₊`, the operator
`kramersOp V₊ ι` is anti-unitary:
`hInnerV (kramersOp V₊ ι φ) (kramersOp V₊ ι ψ) = star (hInnerV φ ψ)`.

**Intuition:** Pointwise sign flips square to `1` and the involution reindexes the finite sum.
-/
@[unconditional]
theorem kramersOp_antiunitary {V : Type*} [Fintype V] [DecidableEq V]
    (Vp : Finset V) {ι : V → V} (hι : ∀ d : V, ι (ι d) = d) (φ ψ : V → ℂ) :
    hInnerV (kramersOp Vp ι φ) (kramersOp Vp ι ψ) = star (hInnerV φ ψ) := by
  let e : V ≃ V := ⟨ι, ι, hι, hι⟩
  calc hInnerV (kramersOp Vp ι φ) (kramersOp Vp ι ψ)
      = ∑ d : V, star (star (φ (ι d)) * ψ (ι d)) := by
          simp only [hInnerV, kramersOp]
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs <;> simp [star_neg, star_mul, mul_comm]
    _ = ∑ d : V, star (star (φ (e d)) * ψ (e d)) := rfl
    _ = ∑ d : V, star (star (φ d) * ψ d) :=
          Equiv.sum_comp e (fun x => star (star (φ x) * ψ x))
    _ = star (hInnerV φ ψ) := by simp [hInnerV, star_sum]

/--
**Proved:** For any involution `ι` and half-selection `V₊` satisfying `∀ d, ι d ∈ V₊ ↔ d ∉ V₊`,
the operator `kramersOp V₊ ι` squares to `-id`:
`kramersOp V₊ ι (kramersOp V₊ ι φ) = -φ`.

**Intuition:** Every site swaps into its opposite half-selection under `ι`, accumulating exactly
one minus sign across two applications.
-/
@[unconditional]
theorem kramersOp_sq {V : Type*} [DecidableEq V]
    {Vp : Finset V} {ι : V → V}
    (hι : ∀ d : V, ι (ι d) = d)
    (hhalf : ∀ d : V, ι d ∈ Vp ↔ d ∉ Vp)
    (φ : V → ℂ) :
    kramersOp Vp ι (kramersOp Vp ι φ) = -φ := by
  funext d
  simp only [kramersOp, Pi.neg_apply]
  by_cases hd : d ∈ Vp
  · have hιd : ι d ∉ Vp := fun h => ((hhalf d).mp h) hd
    simp [hd, hιd, hι d]
  · have hιd : ι d ∈ Vp := (hhalf d).mpr hd
    simp [hd, hιd, hι d]

/--
**Proved:** On any finite type `V` with involution `ι` and half-selection `V₊`, every state
`φ : V → ℂ` is orthogonal to its Kramers partner: `hInnerV φ (kramersOp V₊ ι φ) = 0`.

**Intuition:** The concrete antipodal conjugation on `ℂ^V` realizes Kramers' theorem directly.
-/
@[unconditional]
theorem kramersOp_orthogonal {V : Type*} [Fintype V] [DecidableEq V]
    {Vp : Finset V} {ι : V → V}
    (hι : ∀ d : V, ι (ι d) = d)
    (hhalf : ∀ d : V, ι d ∈ Vp ↔ d ∉ Vp)
    (φ : V → ℂ) :
    hInnerV φ (kramersOp Vp ι φ) = 0 := by
  have hsymm : star (hInnerV (kramersOp Vp ι φ) φ) = hInnerV φ (kramersOp Vp ι φ) := by
    simp only [hInnerV, star_sum, star_mul, star_star]
  have hneg : hInnerV (kramersOp Vp ι φ) (-φ) = -hInnerV (kramersOp Vp ι φ) φ := by
    simp only [hInnerV, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hself : hInnerV φ (kramersOp Vp ι φ) = -hInnerV φ (kramersOp Vp ι φ) := by
    calc hInnerV φ (kramersOp Vp ι φ)
        = star (star (hInnerV φ (kramersOp Vp ι φ))) := (star_star _).symm
      _ = star (hInnerV (kramersOp Vp ι φ) (kramersOp Vp ι (kramersOp Vp ι φ))) := by
            rw [← kramersOp_antiunitary Vp hι φ (kramersOp Vp ι φ)]
      _ = star (hInnerV (kramersOp Vp ι φ) (-φ)) := by rw [kramersOp_sq hι hhalf φ]
      _ = star (-hInnerV (kramersOp Vp ι φ) φ) := by rw [hneg]
      _ = -star (hInnerV (kramersOp Vp ι φ) φ) := star_neg _
      _ = -hInnerV φ (kramersOp Vp ι φ) := by rw [hsymm]
  linear_combination hself / 2

/--
**Proved:** Pointwise squared amplitudes satisfy
`Complex.normSq (kramersOp V₊ ι φ d) = Complex.normSq (φ (ι d))` at every vertex `d : V`.

**Intuition:** Applying the Kramers operator transports the probability density across the
antipodal involution `ι`.
-/
@[unconditional]
theorem kramersOp_normSq {V : Type*} [DecidableEq V]
    (Vp : Finset V) (ι : V → V) (φ : V → ℂ) (d : V) :
    Complex.normSq (kramersOp Vp ι φ d) = Complex.normSq (φ (ι d)) := by
  simp only [kramersOp]
  split_ifs <;> simp [Complex.normSq_neg, Complex.normSq_conj]

/-- Kramers-averaged probability distribution over `V` formed from a state `φ : V → ℂ` and its
Kramers partner `kramersOp V₊ ι φ`. -/
noncomputable def pAvg {V : Type*} [Fintype V] [DecidableEq V]
    (Vp : Finset V) (ι : V → V) (φ : V → ℂ) (d : V) : ℝ :=
  (Complex.normSq (φ d) + Complex.normSq (kramersOp Vp ι φ d)) /
    (2 * ∑ k : V, Complex.normSq (φ k))

/--
**Proved:** For any nonzero state `φ : V → ℂ`, any involution `ι`, and any half-selection `V₊`,
the Kramers-averaged distribution `pAvg V₊ ι φ` is nonnegative, `ι`-symmetric, and normalized to
sum `1`; moreover, for every antipodal section `s : V → Spinor` with
`∀ d, blochVec (s (ι d)) = -blochVec (s d)`, the mean Bloch vector vanishes and
`mRestSq (pAvg V₊ ι φ) s = 1`.

**Intuition:** Averaging over a Kramers doublet restores exact antipodal weight balance, driving
the mean Bloch vector to zero and saturating the maximal rest-mass bound `M_rest² = 1`.
-/
@[unconditional]
theorem pAvg_symmetric_and_mRestSq_one {V : Type*} [Fintype V] [DecidableEq V]
    {Vp : Finset V} {ι : V → V}
    (hι : ∀ d : V, ι (ι d) = d)
    {φ : V → ℂ} (hφ : φ ≠ 0) :
    (∀ d : V, 0 ≤ pAvg Vp ι φ d) ∧
    (∀ d : V, pAvg Vp ι φ (ι d) = pAvg Vp ι φ d) ∧
    (∑ d : V, pAvg Vp ι φ d = 1) ∧
    (∀ s : V → Spinor, (∀ d : V, blochVec (s (ι d)) = -blochVec (s d)) →
      meanBloch (pAvg Vp ι φ) s = 0 ∧ mRestSq (pAvg Vp ι φ) s = 1) := by
  let e : V ≃ V := ⟨ι, ι, hι, hι⟩
  have hsum_pos : 0 < ∑ k : V, Complex.normSq (φ k) := by
    have ⟨d₀, hd₀⟩ : ∃ d₀ : V, φ d₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ (funext h)
    have hpos_d₀ : 0 < Complex.normSq (φ d₀) := Complex.normSq_pos.mpr hd₀
    have hle : Complex.normSq (φ d₀) ≤ ∑ k : V, Complex.normSq (φ k) :=
      Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (φ k)) (Finset.mem_univ d₀)
    linarith
  have hnonneg : ∀ d : V, 0 ≤ pAvg Vp ι φ d := fun d =>
    div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by linarith)
  have hsym : ∀ d : V, pAvg Vp ι φ (ι d) = pAvg Vp ι φ d := by
    intro d
    simp only [pAvg, kramersOp_normSq, hι d, add_comm]
  have hsum_one : ∑ d : V, pAvg Vp ι φ d = 1 := by
    simp only [pAvg, kramersOp_normSq, ← Finset.sum_div, Finset.sum_add_distrib]
    have hreindex : ∑ d : V, Complex.normSq (φ (ι d)) = ∑ d : V, Complex.normSq (φ d) :=
      Equiv.sum_comp e (fun x => Complex.normSq (φ x))
    rw [hreindex]
    have hden : 2 * ∑ k : V, Complex.normSq (φ k) ≠ 0 := by linarith
    field_simp [hden]
    ring
  refine ⟨hnonneg, hsym, hsum_one, ?_⟩
  intro s hs
  have hmean : meanBloch (pAvg Vp ι φ) s = 0 := by
    funext k
    have hswap :
        ∑ d : V, pAvg Vp ι φ d * blochVec (s d) k =
          -∑ d : V, pAvg Vp ι φ d * blochVec (s d) k := by
      calc ∑ d : V, pAvg Vp ι φ d * blochVec (s d) k
          = ∑ d : V, pAvg Vp ι φ (e d) * blochVec (s (e d)) k :=
              (Equiv.sum_comp e (fun x => pAvg Vp ι φ x * blochVec (s x) k)).symm
        _ = ∑ d : V, pAvg Vp ι φ d * (-blochVec (s d) k) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              change pAvg Vp ι φ (ι d) * blochVec (s (ι d)) k =
                pAvg Vp ι φ d * (-blochVec (s d) k)
              rw [hsym d, hs d, Pi.neg_apply]
        _ = -∑ d : V, pAvg Vp ι φ d * blochVec (s d) k := by
              simp only [mul_neg, Finset.sum_neg_distrib]
    simp only [meanBloch, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linarith
  exact ⟨hmean, by simp [mRestSq, hmean]⟩

-- ## Section 4: Multiplicative vs. Additive Symmetrized Weights on Squarefree `N`

/-- Power-weighted totient factor `w_β(d) = φ(d) / d^β`. -/
noncomputable def wBeta (β d : ℕ) : ℝ :=
  (Nat.totient d : ℝ) / (d : ℝ) ^ β

/-- Multiplicatively symmetrized weight `wSym β N d = w_β(d) * w_β(N / d)`. -/
noncomputable def wSym (β N d : ℕ) : ℝ :=
  wBeta β d * wBeta β (N / d)

/-- Additively symmetrized weight `wAdd w N d = (w d + w (N / d)) / 2`. -/
noncomputable def wAdd (w : ℕ → ℝ) (N d : ℕ) : ℝ :=
  (w d + w (N / d)) / 2

/--
**Proved:** For every squarefree natural number `N` and divisor `d ∣ N`,
`Nat.totient d * Nat.totient (N / d) = Nat.totient N`.

**Intuition:** Every divisor of a squarefree integer is coprime to its complementary divisor, so
Euler's totient factors across antipodal pairs `(d, N / d)`.
-/
@[unconditional]
theorem totient_mul_div_of_squarefree {N d : ℕ} (hsq : Squarefree N) (hd : d ∣ N) :
    Nat.totient d * Nat.totient (N / d) = Nat.totient N := by
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd
  have hcop : Nat.Coprime d (N / d) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg_d : Nat.gcd d (N / d) ∣ d := Nat.gcd_dvd_left d (N / d)
    have hg_nd : Nat.gcd d (N / d) ∣ N / d := Nat.gcd_dvd_right d (N / d)
    have hg2 : Nat.gcd d (N / d) * Nat.gcd d (N / d) ∣ N :=
      calc Nat.gcd d (N / d) * Nat.gcd d (N / d)
          ∣ d * (N / d) := Nat.mul_dvd_mul hg_d hg_nd
        _ = N := hmul
    exact Nat.isUnit_iff.mp (hsq _ hg2)
  rw [← Nat.totient_mul hcop, hmul]

/--
**Proved:** For every squarefree `N`, divisor `d ∣ N`, and exponent `β : ℕ`, the
multiplicatively symmetrized weight is independent of `d`:
`wSym β N d = (Nat.totient N : ℝ) / (N : ℝ) ^ β`.

**Intuition:** Multiplicative antipodal pairing of `w_β(d) = φ(d) / d^β` collapses to a constant
across all divisors of any squarefree `N`.
-/
@[unconditional]
theorem wSym_constant_of_squarefree {N d β : ℕ} (hsq : Squarefree N) (hd : d ∣ N) :
    wSym β N d = (Nat.totient N : ℝ) / (N : ℝ) ^ β := by
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd
  have htot : (Nat.totient d : ℝ) * (Nat.totient (N / d) : ℝ) = (Nat.totient N : ℝ) := by
    exact_mod_cast totient_mul_div_of_squarefree hsq hd
  have hpow : (d : ℝ) ^ β * ((N / d : ℕ) : ℝ) ^ β = (N : ℝ) ^ β := by
    rw [← mul_pow]
    exact_mod_cast congrArg (fun k : ℕ => k ^ β) hmul
  simp only [wSym, wBeta]
  rw [div_mul_div_comm, htot, hpow]

/--
**Proved:** Specializing `wSym_constant_of_squarefree` to exponent `2 * β` gives
`wBeta (2 * β) d * wBeta (2 * β) (N / d) = (Nat.totient N : ℝ) / (N : ℝ) ^ (2 * β)` identically
for all divisors `d ∣ N` of any squarefree `N`.

**Intuition:** Using `φ(d) / d^(2β)` (the squared amplitude convention) produces the same
constant collapse with denominator `N^(2β)`.
-/
@[unconditional]
theorem wSym_two_beta_constant_of_squarefree {N d β : ℕ} (hsq : Squarefree N) (hd : d ∣ N) :
    wBeta (2 * β) d * wBeta (2 * β) (N / d) = (Nat.totient N : ℝ) / (N : ℝ) ^ (2 * β) :=
  wSym_constant_of_squarefree hsq hd

/--
**Proved:** For any weight function `w : ℕ → ℝ`, nonzero `N : ℕ`, and divisor `d ∣ N`, the
additively symmetrized weight satisfies `wAdd w N (N / d) = wAdd w N d`.

**Intuition:** Additive antipodal averaging is manifestly symmetric under the involution
`d ↦ N / d`.
-/
@[unconditional]
theorem wAdd_antipodal_symmetric (w : ℕ → ℝ) {N d : ℕ} (hN : N ≠ 0) (hd : d ∣ N) :
    wAdd w N (N / d) = wAdd w N d := by
  have hd_pos : 0 < d := by
    rcases hd with ⟨k, hk⟩
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    exact hN (by simpa [hd0] using hk)
  have hdiv : N / (N / d) = d := by
    have hq_pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd) hd_pos
    have hmul : (N / d) * d = N := Nat.div_mul_cancel hd
    calc N / (N / d) = ((N / d) * d) / (N / d) := by rw [hmul]
      _ = d := Nat.mul_div_right d hq_pos
  simp only [wAdd, hdiv, add_comm]

/--
**Proved:** On `D°(30)` at `β = 2`, the additively symmetrized weight satisfies
`wAdd (wBeta 2) 30 2 = 257 / 1800`, `wAdd (wBeta 2) 30 3 = 59 / 450`, and is strictly
non-constant across divisors (`257 / 1800 ≠ 59 / 450`).

**Intuition:** Unlike multiplicative pairing, additive antipodal averaging retains nontrivial
divisor-scale variation on `D°(30)`.
-/
@[unconditional]
theorem wAdd_d30_beta2_nonconstant :
    wAdd (wBeta 2) 30 2 = 257 / 1800 ∧
    wAdd (wBeta 2) 30 3 = 59 / 450 ∧
    wAdd (wBeta 2) 30 2 ≠ wAdd (wBeta 2) 30 3 := by
  have h2 : Nat.totient 2 = 1 := by decide
  have h15 : Nat.totient 15 = 8 := by decide
  have h3 : Nat.totient 3 = 2 := by decide
  have h10 : Nat.totient 10 = 4 := by decide
  have hw2 : wAdd (wBeta 2) 30 2 = 257 / 1800 := by
    norm_num [wAdd, wBeta, h2, h15]
  have hw3 : wAdd (wBeta 2) 30 3 = 59 / 450 := by
    norm_num [wAdd, wBeta, h3, h10]
  refine ⟨hw2, hw3, ?_⟩
  rw [hw2, hw3]
  norm_num

-- ## Section 5: Explicit `D°(30)` `w = 1` Witness: `E_{free,0} = 2 - √2 < 1 = λ_{odd,0}`

/-- Adjacency relation of the `6`-cycle `D°(30)` indexed by `Fin 6`. -/
def hexAdj (u v : Fin 6) : Prop :=
  v.val = (u.val + 1) % 6 ∨ u.val = (v.val + 1) % 6

instance : DecidableRel hexAdj := fun u v => by
  unfold hexAdj
  infer_instance

/-- Antipodal involution `j ↦ j + 3 mod 6` on `Fin 6`. -/
def hexInv (u : Fin 6) : Fin 6 :=
  ⟨(u.val + 3) % 6, Nat.mod_lt _ (by omega)⟩

/-- Half-selection `V₊ = {0, 1, 2}` on the `6`-cycle `Fin 6`. -/
def hexHalf : Finset (Fin 6) := {0, 1, 2}

/-- Lifts a `3`-spinor vector `u : Fin 3 → Spinor` on `hexHalf` to a `J`-antipodal section on
`Fin 6`. -/
def hexLift (u : Fin 3 → Spinor) : Fin 6 → Spinor
  | 0 => u 0
  | 1 => u 1
  | 2 => u 2
  | 3 => jLift (u 0)
  | 4 => jLift (u 1)
  | 5 => jLift (u 2)

/-- Reduced `3`-site Dirichlet path Laplacian induced by the free `J`-antipodal bundle energy on
`Fin 6` with `hexHalf = {0, 1, 2}`. -/
noncomputable def hexFreeLap (u : Fin 3 → Spinor) : Fin 3 → Spinor
  | 0 => (2 : ℝ) • u 0 - u 1
  | 1 => (2 : ℝ) • u 1 - u 0 - u 2
  | 2 => (2 : ℝ) • u 2 - u 1

/-- Explicit ground-state triple `((1, 0), (√2, 0), (1, 0))` on `hexHalf`. -/
noncomputable def hexGroundU : Fin 3 → Spinor
  | 0 => (1, 0)
  | 1 => ((Real.sqrt 2 : ℂ), 0)
  | 2 => (1, 0)

/-- Explicit `J`-antipodal ground-state section on `Fin 6` with energy eigenvalue `2 - √2`. -/
noncomputable def hexGroundΨ : Fin 6 → Spinor :=
  hexLift hexGroundU

/-- Explicit odd-parity scalar eigenmode `(2, 1, -1, -2, -1, 1)` on the `6`-cycle `Fin 6` with
unit-weight Laplacian eigenvalue `λ_{odd,0} = 1`. -/
def hexOddMode : Fin 6 → ℝ
  | 0 => 2
  | 1 => 1
  | 2 => -1
  | 3 => -2
  | 4 => -1
  | 5 => 1

private lemma spinNormSq_parallelogram (a b : Spinor) :
    spinNormSq (a - b) + spinNormSq (a + b) = 2 * spinNormSq a + 2 * spinNormSq b := by
  simp only [spinNormSq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  ring

private lemma hexLift_of_antipodal {Ψ : Fin 6 → Spinor}
    (hΨ : ∀ d ∈ hexHalf, Ψ (hexInv d) = jLift (Ψ d)) :
    Ψ = hexLift (fun j : Fin 3 => Ψ ⟨j.val, by omega⟩) := by
  have h0 : Ψ 3 = jLift (Ψ 0) := hΨ 0 (by decide)
  have h1 : Ψ 4 = jLift (Ψ 1) := hΨ 1 (by decide)
  have h2 : Ψ 5 = jLift (Ψ 2) := hΨ 2 (by decide)
  funext v
  fin_cases v <;> simp [hexLift, h0, h1, h2]

private lemma hex_bundleEnergy_eq (u : Fin 3 → Spinor) :
    (1 / 2 : ℝ) * bundleEnergy (fun _ _ => 1) hexAdj (hexLift u) =
      2 * (spinNormSq (u 0 - u 1) + spinNormSq (u 1 - u 2) +
        spinNormSq (u 0) + spinNormSq (u 2)) := by
  have hpar :
      spinNormSq (u 2 - jLift (u 0)) + spinNormSq (jLift (u 2) - u 0) =
        2 * spinNormSq (u 2) + 2 * spinNormSq (u 0) := by
    have hswap : spinNormSq (jLift (u 2) - u 0) = spinNormSq (u 2 + jLift (u 0)) := by
      calc spinNormSq (jLift (u 2) - u 0)
          = spinNormSq (jLift (jLift (u 2) - u 0)) := (spinNormSq_jLift _).symm
        _ = spinNormSq (-u 2 - jLift (u 0)) := by rw [jLift_sub, jLift_sq]
        _ = spinNormSq (u 2 + jLift (u 0)) := by
              simp only [spinNormSq, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
                Prod.fst_add, Prod.snd_add, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
                Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im]
              ring
    rw [hswap, spinNormSq_parallelogram, spinNormSq_jLift]
  have hsym_sub : ∀ a b : Spinor, spinNormSq (a - b) = spinNormSq (b - a) := by
    intro a b
    simp only [spinNormSq, Prod.fst_sub, Prod.snd_sub, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
    ring
  have hj_sub : ∀ a b : Spinor, spinNormSq (jLift a - jLift b) = spinNormSq (a - b) := by
    intro a b
    rw [← jLift_sub, spinNormSq_jLift]
  have hsum :
      bundleEnergy (fun _ _ => 1) hexAdj (hexLift u) =
        2 * (spinNormSq (u 0 - u 1) + spinNormSq (u 1 - u 2) +
          spinNormSq (u 2 - jLift (u 0)) + spinNormSq (jLift (u 0) - jLift (u 1)) +
          spinNormSq (jLift (u 1) - jLift (u 2)) + spinNormSq (jLift (u 2) - u 0)) := by
    simp only [bundleEnergy, Fin.sum_univ_six, hexAdj, hexLift, one_mul]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    rw [hsym_sub (u 1) (u 0), hsym_sub (u 2) (u 1), hsym_sub (jLift (u 0)) (u 2),
      hsym_sub (jLift (u 1)) (jLift (u 0)), hsym_sub (jLift (u 2)) (jLift (u 1)),
      hsym_sub (u 0) (jLift (u 2))]
    ring
  rw [hsum, hj_sub (u 0) (u 1), hj_sub (u 1) (u 2)]
  linarith [hpar]

private lemma hex_normSq_eq (u : Fin 3 → Spinor) :
    ∑ v : Fin 6, spinNormSq (hexLift u v) =
      2 * (spinNormSq (u 0) + spinNormSq (u 1) + spinNormSq (u 2)) := by
  simp only [Fin.sum_univ_six, hexLift, spinNormSq_jLift]
  ring

private lemma hex_rayleigh_defect (u : Fin 3 → Spinor) :
    Real.sqrt 2 *
        ((1 / 2 : ℝ) * bundleEnergy (fun _ _ => 1) hexAdj (hexLift u) -
          (2 - Real.sqrt 2) * ∑ v : Fin 6, spinNormSq (hexLift u v)) =
      2 * (spinNormSq (Real.sqrt 2 • u 0 - u 1) + spinNormSq (Real.sqrt 2 • u 2 - u 1)) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq' : Real.sqrt 2 * Real.sqrt 2 = 2 := by nlinarith
  rw [hex_bundleEnergy_eq, hex_normSq_eq]
  have hL :
      Real.sqrt 2 *
          (2 * (spinNormSq (u 0 - u 1) + spinNormSq (u 1 - u 2) +
              spinNormSq (u 0) + spinNormSq (u 2)) -
            (2 - Real.sqrt 2) * (2 * (spinNormSq (u 0) + spinNormSq (u 1) + spinNormSq (u 2)))) =
        4 * (spinNormSq (u 0) + spinNormSq (u 1) + spinNormSq (u 2)) -
          2 * Real.sqrt 2 *
            (2 * ((u 0).1.re * (u 1).1.re + (u 0).1.im * (u 1).1.im +
                (u 0).2.re * (u 1).2.re + (u 0).2.im * (u 1).2.im) +
              2 * ((u 2).1.re * (u 1).1.re + (u 2).1.im * (u 1).1.im +
                (u 2).2.re * (u 1).2.re + (u 2).2.im * (u 1).2.im)) := by
    simp only [spinNormSq, Prod.fst_sub, Prod.snd_sub, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
    nlinarith [hsq']
  have hR :
      2 * (spinNormSq (Real.sqrt 2 • u 0 - u 1) + spinNormSq (Real.sqrt 2 • u 2 - u 1)) =
        4 * (spinNormSq (u 0) + spinNormSq (u 1) + spinNormSq (u 2)) -
          2 * Real.sqrt 2 *
            (2 * ((u 0).1.re * (u 1).1.re + (u 0).1.im * (u 1).1.im +
                (u 0).2.re * (u 1).2.re + (u 0).2.im * (u 1).2.im) +
              2 * ((u 2).1.re * (u 1).1.re + (u 2).1.im * (u 1).1.im +
                (u 2).2.re * (u 1).2.re + (u 2).2.im * (u 1).2.im)) := by
    simp only [spinNormSq, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      Complex.real_smul, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hsq']
  rw [hL, hR]

/--
**Proved:** On the `6`-cycle `D°(30)` (`hexAdj`, `hexInv`, `hexHalf = {0, 1, 2}`) with unit edge
weights `w = 1`, `hexGroundΨ` is a nonzero `J`-antipodal section with `hexFreeLap` eigenvalue
`2 - √2`, achieves the sharp global Rayleigh lower bound over all `J`-antipodal sections with
exact `4`-real-dimensional eigenspace `{u | u 2 = u 0 ∧ u 1 = √2 • u 0}`, satisfies
`2 - √2 < 1`, and is strictly below the nonzero odd-parity scalar eigenmode `hexOddMode` with
eigenvalue `λ_{odd,0} = 1`.

**Intuition:** On `D°(30)` at `w = 1`, the free `J`-antipodal spinor bundle has exact ground-state
energy `E_{free,0} = 2 - √2 ≈ 0.5858` (fourfold real-degenerate), strictly below the lowest
odd-parity scalar mode `λ_{odd,0} = 1`.
-/
@[unconditional]
theorem d30_free_ground_state_lt_odd :
    (∀ d ∈ hexHalf, hexGroundΨ (hexInv d) = jLift (hexGroundΨ d)) ∧
    hexGroundΨ ≠ 0 ∧
    (∀ j : Fin 3, hexFreeLap hexGroundU j = (2 - Real.sqrt 2 : ℝ) • hexGroundU j) ∧
    (1 / 2 : ℝ) * bundleEnergy (fun _ _ => 1) hexAdj hexGroundΨ =
      (2 - Real.sqrt 2) * ∑ v : Fin 6, spinNormSq (hexGroundΨ v) ∧
    (∀ Ψ : Fin 6 → Spinor, (∀ d ∈ hexHalf, Ψ (hexInv d) = jLift (Ψ d)) →
      (2 - Real.sqrt 2) * ∑ v : Fin 6, spinNormSq (Ψ v) ≤
        (1 / 2 : ℝ) * bundleEnergy (fun _ _ => 1) hexAdj Ψ) ∧
    (∀ u : Fin 3 → Spinor,
      (1 / 2 : ℝ) * bundleEnergy (fun _ _ => 1) hexAdj (hexLift u) =
        (2 - Real.sqrt 2) * ∑ v : Fin 6, spinNormSq (hexLift u v) ↔
      u 2 = u 0 ∧ u 1 = Real.sqrt 2 • u 0) ∧
    2 - Real.sqrt 2 < 1 ∧
    (hexOddMode ≠ 0 ∧
      (∀ j : Fin 6, hexOddMode (hexInv j) = -hexOddMode j) ∧
      (∀ j : Fin 6, (∑ k : Fin 6, if hexAdj j k then hexOddMode j - hexOddMode k else 0) =
        1 * hexOddMode j)) := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hanti : ∀ d ∈ hexHalf, hexGroundΨ (hexInv d) = jLift (hexGroundΨ d) := by
    intro d hd
    fin_cases d <;> simp_all [hexHalf, hexGroundΨ, hexLift, hexInv]
  have hne : hexGroundΨ ≠ 0 := by
    intro h
    have h0 : hexGroundΨ 0 = 0 := congrFun h 0
    have h10 : (1 : ℂ) = 0 := congrArg Prod.fst h0
    norm_num at h10
  have heig : ∀ j : Fin 3, hexFreeLap hexGroundU j = (2 - Real.sqrt 2 : ℝ) • hexGroundU j := by
    intro j
    fin_cases j
    · apply Prod.ext <;> apply Complex.ext <;>
        simp [hexFreeLap, hexGroundU, Complex.real_smul]
    · apply Prod.ext <;> apply Complex.ext <;>
        simp [hexFreeLap, hexGroundU, Complex.real_smul]
      nlinarith [hsq2]
    · apply Prod.ext <;> apply Complex.ext <;>
        simp [hexFreeLap, hexGroundU, Complex.real_smul]
  have hray_eq :
      (1 / 2 : ℝ) * bundleEnergy (fun _ _ => 1) hexAdj hexGroundΨ =
        (2 - Real.sqrt 2) * ∑ v : Fin 6, spinNormSq (hexGroundΨ v) := by
    have hdef := hex_rayleigh_defect hexGroundU
    have hz1 : Real.sqrt 2 • hexGroundU 0 - hexGroundU 1 = 0 := by
      apply Prod.ext <;> simp [hexGroundU, Complex.real_smul]
    have hz2 : Real.sqrt 2 • hexGroundU 2 - hexGroundU 1 = 0 := by
      apply Prod.ext <;> simp [hexGroundU, Complex.real_smul]
    rw [hz1, hz2] at hdef
    simp only [spinNormSq, Prod.fst_zero, Prod.snd_zero, Complex.normSq_zero, add_zero,
      mul_zero] at hdef
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdef).resolve_left (ne_of_gt hsqrt_pos))
  have hlower :
      ∀ Ψ : Fin 6 → Spinor, (∀ d ∈ hexHalf, Ψ (hexInv d) = jLift (Ψ d)) →
        (2 - Real.sqrt 2) * ∑ v : Fin 6, spinNormSq (Ψ v) ≤
          (1 / 2 : ℝ) * bundleEnergy (fun _ _ => 1) hexAdj Ψ := by
    intro Ψ hΨ
    let u : Fin 3 → Spinor := fun j => Ψ ⟨j.val, by omega⟩
    have hΨu : Ψ = hexLift u := hexLift_of_antipodal hΨ
    rw [hΨu]
    have hdef := hex_rayleigh_defect u
    have hge : 0 ≤ Real.sqrt 2 *
        ((1 / 2 : ℝ) * bundleEnergy (fun _ _ => 1) hexAdj (hexLift u) -
          (2 - Real.sqrt 2) * ∑ v : Fin 6, spinNormSq (hexLift u v)) := by
      rw [hdef]
      exact mul_nonneg (by norm_num) (add_nonneg (spinNormSq_nonneg _) (spinNormSq_nonneg _))
    nlinarith [hsqrt_pos]
  have hchar :
      ∀ u : Fin 3 → Spinor,
        (1 / 2 : ℝ) * bundleEnergy (fun _ _ => 1) hexAdj (hexLift u) =
          (2 - Real.sqrt 2) * ∑ v : Fin 6, spinNormSq (hexLift u v) ↔
        u 2 = u 0 ∧ u 1 = Real.sqrt 2 • u 0 := by
    intro u
    have hdef := hex_rayleigh_defect u
    constructor
    · intro heq
      rw [heq, sub_self, mul_zero] at hdef
      have hsum0 :
          spinNormSq (Real.sqrt 2 • u 0 - u 1) + spinNormSq (Real.sqrt 2 • u 2 - u 1) = 0 := by
        linarith
      have h01 : spinNormSq (Real.sqrt 2 • u 0 - u 1) = 0 := by
        linarith [spinNormSq_nonneg (Real.sqrt 2 • u 0 - u 1),
          spinNormSq_nonneg (Real.sqrt 2 • u 2 - u 1)]
      have h21 : spinNormSq (Real.sqrt 2 • u 2 - u 1) = 0 := by
        linarith [spinNormSq_nonneg (Real.sqrt 2 • u 0 - u 1),
          spinNormSq_nonneg (Real.sqrt 2 • u 2 - u 1)]
      have he1 : Real.sqrt 2 • u 0 = u 1 :=
        sub_eq_zero.mp ((spinNormSq_eq_zero_iff _).mp h01)
      have he2 : Real.sqrt 2 • u 2 = u 1 :=
        sub_eq_zero.mp ((spinNormSq_eq_zero_iff _).mp h21)
      refine ⟨?_, he1.symm⟩
      have hdiff : Real.sqrt 2 • (u 2 - u 0) = 0 := by
        rw [smul_sub, he2, he1, sub_self]
      have hzero : u 2 - u 0 = 0 := by
        have hns := congrArg spinNormSq hdiff
        rw [spinNormSq_real_smul, show spinNormSq (0 : Spinor) = 0 by simp [spinNormSq]] at hns
        have : spinNormSq (u 2 - u 0) = 0 := by
          have h2 : Real.sqrt 2 ^ 2 = 2 := by nlinarith [hsq2]
          rw [h2] at hns
          linarith
        exact (spinNormSq_eq_zero_iff _).mp this
      exact sub_eq_zero.mp hzero
    · rintro ⟨hu2, hu1⟩
      rw [hu1, hu2, sub_self, show spinNormSq (0 : Spinor) = 0 by simp [spinNormSq]] at hdef
      simp only [add_zero, mul_zero] at hdef
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdef).resolve_left (ne_of_gt hsqrt_pos))
  have hlt : 2 - Real.sqrt 2 < 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hodd_ne : hexOddMode ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num [hexOddMode] at this
  have hodd_anti : ∀ j : Fin 6, hexOddMode (hexInv j) = -hexOddMode j := by
    intro j
    fin_cases j <;> norm_num [hexOddMode, hexInv]
  have hodd_eig :
      ∀ j : Fin 6, (∑ k : Fin 6, if hexAdj j k then hexOddMode j - hexOddMode k else 0) =
        1 * hexOddMode j := by
    intro j
    fin_cases j <;> norm_num [Fin.sum_univ_six, hexAdj, hexOddMode]
  exact ⟨hanti, hne, heig, hray_eq, hlower, hchar, hlt, ⟨hodd_ne, hodd_anti, hodd_eig⟩⟩

-- ## Section 6: Headline Bundled Certificate

/--
**Proved:** Unconditional (`𝒱 = ∅`) headline certificate uniting the free `J`-antipodal spinor
bundle, quaternionic `SU(2)` symmetry, topological mass gap on any finite connected weighted
graph, Kramers orthogonality (`Θ² = -I`) and Kramers-averaged zero Bloch centre (`M_rest² = 1`),
squarefree multiplicative constant vs. additive non-constant weights on `D°(30)`, and the explicit
`D°(30)` (`w = 1`) ground-state witness `E_{free,0} = 2 - √2 < 1 = λ_{odd,0}`.

**Intuition:** Shows that connectivity and the `J² = -I` antipodal twist alone enforce a strictly
positive, `SU(2)`-invariant, Kramers-degenerate mass gap with maximal Bloch rest mass `M_rest² = 1`
and distinct additive divisor weights on `D°(30)`.
-/
@[unconditional]
theorem free_antipodal_spinor_gap_and_kramers_headline :
    (∀ u : Spinor, jLift (jLift u) = -u) ∧
    (∀ (u v : Spinor), u ≠ 0 → v = jLift u → jLift v = -u ∧ u ≠ jLift v) ∧
    (∀ (g : Matrix (Fin 2) (Fin 2) ℂ), gᴴ * g = 1 → g.det = 1 →
      ∀ u : Spinor, matAct g (jLift u) = jLift (matAct g u) ∧
        spinNormSq (matAct g u) = spinNormSq u) ∧
    (∀ (V : Type) [Fintype V] [Nonempty V] (w : V → V → ℝ) (adj : V → V → Prop)
      [DecidableRel adj] (Vp : Finset V) (ι : V → V),
      (∀ u v : V, Relation.ReflTransGen adj u v) →
      (∀ u v : V, adj u v → 0 < w u v) →
      (∀ d : V, ι d ∈ Vp ↔ d ∉ Vp) →
      ∀ Ψ : V → Spinor, (∀ d ∈ Vp, Ψ (ι d) = jLift (Ψ d)) → Ψ ≠ 0 →
        0 < bundleEnergy w adj Ψ) ∧
    (∀ (n : ℕ) (Θ : (Fin n → ℂ) → (Fin n → ℂ)),
      (∀ a b : Fin n → ℂ, vecInner (Θ a) (Θ b) = star (vecInner a b)) →
      (∀ a : Fin n → ℂ, Θ (Θ a) = -a) →
      ∀ φ : Fin n → ℂ, vecInner φ (Θ φ) = 0) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (Vp : Finset V) (ι : V → V),
      (∀ d : V, ι (ι d) = d) →
      (∀ d : V, ι d ∈ Vp ↔ d ∉ Vp) →
      (∀ φ : V → ℂ, kramersOp Vp ι (kramersOp Vp ι φ) = -φ ∧
        hInnerV φ (kramersOp Vp ι φ) = 0) ∧
      (∀ (φ : V → ℂ), φ ≠ 0 →
        (∀ d : V, pAvg Vp ι φ (ι d) = pAvg Vp ι φ d) ∧
        (∑ d : V, pAvg Vp ι φ d = 1) ∧
        (∀ s : V → Spinor, (∀ d : V, blochVec (s (ι d)) = -blochVec (s d)) →
          meanBloch (pAvg Vp ι φ) s = 0 ∧ mRestSq (pAvg Vp ι φ) s = 1))) ∧
    ((∀ {N d β : ℕ}, Squarefree N → d ∣ N →
        wSym β N d = (Nat.totient N : ℝ) / (N : ℝ) ^ β) ∧
      (∀ (w : ℕ → ℝ) {N d : ℕ}, N ≠ 0 → d ∣ N → wAdd w N (N / d) = wAdd w N d) ∧
      wAdd (wBeta 2) 30 2 = 257 / 1800 ∧
      wAdd (wBeta 2) 30 3 = 59 / 450 ∧
      wAdd (wBeta 2) 30 2 ≠ wAdd (wBeta 2) 30 3) ∧
    (∀ Ψ : Fin 6 → Spinor, (∀ d ∈ hexHalf, Ψ (hexInv d) = jLift (Ψ d)) →
      (2 - Real.sqrt 2) * ∑ v : Fin 6, spinNormSq (Ψ v) ≤
        (1 / 2 : ℝ) * bundleEnergy (fun _ _ => 1) hexAdj Ψ) ∧
    2 - Real.sqrt 2 < 1 :=
  ⟨jLift_sq,
   fun _ _ hu hv => jLift_half_selection_obstruction hu hv,
   fun _ hu hd u => su2_commutes_with_jLift hu hd u,
   fun _ _ _ _ _ _ _ _ hconn hw hhalf _ hΨ hne =>
     free_bundle_energy_pos hconn hw hhalf hΨ hne,
   fun _ _ hau hsq φ => kramers_orthogonal hau hsq φ,
   fun _ _ _ Vp _ hι hhalf =>
     ⟨fun φ => ⟨kramersOp_sq hι hhalf φ, kramersOp_orthogonal hι hhalf φ⟩,
      fun _ hφ =>
        let ⟨_, hsym, hsum, hbloch⟩ := pAvg_symmetric_and_mRestSq_one (Vp := Vp) hι hφ
        ⟨hsym, hsum, hbloch⟩⟩,
   ⟨fun hsq hd => wSym_constant_of_squarefree hsq hd,
    wAdd_antipodal_symmetric,
    wAdd_d30_beta2_nonconstant⟩,
   d30_free_ground_state_lt_odd.2.2.2.2.1,
   d30_free_ground_state_lt_odd.2.2.2.2.2.2.1⟩

end UniversalRelativityCert.Arithmetic.FreeAntipodalSpinorGapAndKramers
