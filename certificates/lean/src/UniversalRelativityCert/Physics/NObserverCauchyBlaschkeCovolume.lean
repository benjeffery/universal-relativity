import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# `n`-Observer Cauchy–Blaschke Determinants, Symplectic `(2g + 1)`-Lattice, and `K_n` Bianchi Tower

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalisation of three exact algebraic towers:
1. **Exact `n`-observer Cauchy–Blaschke determinants (all `n : ℕ`):**
   Proves the multiplicative Cauchy determinant identity over any field `K` via triangular
   row/column elimination (no division by `u_i` or `v_j`). Specialises to the origin-frame
   Szegő–Pick matrix `S_n(a) i j = (1 - a i * star (a j))⁻¹` and the normalised Gram matrix
   `Ŝ_n(a) i j = √((1 - ‖a i‖²)(1 - ‖a j‖²)) / (1 - a i * star (a j))` for all `a : Fin n → ℂ`
   with `‖a i‖ < 1`, establishing `det S_n`, `det Ŝ_n`, positivity for injective `a`, vanishing
   on duplicate observers, recursive `Fin.snoc` steps, the Möbius origin-frame cocycle vs.
   strict `PSU(1,1)`-invariance of `det Ŝ_n`, and the outside-disk negative control
   `a₀ = 6/5 + (1/5)i` (`‖a₀‖² = 37/25 > 1`, `det S₁ = -25/12 < 0`).
2. **All-`g` `(2g + 1)`-observer symplectic homology lattice and Heisenberg–Weyl relation:**
   Defines `EvenWeightSub n = {v : Fin n → ZMod 2 // ∑ i, v i = 0}` with alternating dot-product
   pairing `ω(u, v) = ∑ i, u i * v i`. Proves `ω(u, u) = 0`, `ω(u, v) = ω(v, u)`, and trivial
   radical on `V_{2g+1}` for all `g : ℕ`, contrasted with even `2g` (`g ≥ 1`) where the nonzero
   constant-`1` vector lies in the radical. Proves `Sp_{2g}(ℤ)` transvection invariance
   (`ω_ℤ(T_v x, T_v y) = ω_ℤ(x, y)` and inverse `T_v⁻¹(x) = x - ω_ℤ(x, v) • v`), discrete Heisenberg
   cardinality `|Heis_p(2g)| = p^(2g+1)`, and the exact Weyl commutator `[T_a, W_b] = ζ^(a·b) • id`
   and phase-space relation `[U_{a,b}, U_{a',b'}] = ζ^(a·b' - b·a') • id` over `ℂ`.
3. **All-`n` `K_n` non-abelian tetrahedral Bianchi cocycle:**
   For any group `G`, any `n : ℕ`, and any `B : Fin n → Fin n → G` with `B b a = (B a b)⁻¹`,
   defines `Hol_{ijk} = B_{ik} * B_{kj} * B_{ji}` (under the `B_{b←a}` convention)
   and proves `Hol_{ijk} * (B_{ij} * Hol_{jlk} * B_{ij}⁻¹) * Hol_{ilj} * Hol_{ikl} = 1` for all
   `i, j, k, l : Fin n`, its radial-gauge form, tetrahedron counts `C(n, 4)` (`1, 5, 15`), the
   `H₀ = I` `SL₂(ℂ)` specialisation (`B_{0←1} = B₁⁻¹`), and three non-commuting negative controls.

**Intuition:** Unifies three arbitrary-rank invariants of `n`-observer configurations:
hyperbolic Blaschke covolumes on the unit disk, odd-cardinality nondegenerate symplectic
branch-cut lattices driving discrete theta-Weyl algebras, and non-abelian `K_n` face-holonomy
closure with exact basepoint transport.

* **Scope:** Covers all finite `n : ℕ` on the open unit disk `𝔻 ⊂ ℂ`, all `g : ℕ` for
  the `𝔽₂` symplectic lattice and `Sp_{2g}(ℤ)` transvections, all `p ≥ 1` with `ζ^p = 1` in `ℂ`
  for the Heisenberg–Weyl relations, and all `n : ℕ` and groups `G` for the `K_n` Bianchi cocycle.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations. Physical interpretations require founder derivation.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Physics.NObserverCauchyBlaschkeCovolume

open scoped BigOperators Matrix

/-!
## Section 1: Exact `n`-Observer Cauchy–Blaschke Determinants
-/

/-- General multiplicative Cauchy matrix `M_{ij} = (1 - u_i v_j)⁻¹` over a field `K`. -/
def cauchyMat {K : Type*} [Field K] {n : ℕ} (u v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => (1 - u i * v j)⁻¹

/-- Upper-triangular pairwise product `∏_{i < j} (u_i - u_j)(v_i - v_j)`. -/
def cauchyPairProd {K : Type*} [Field K] {n : ℕ} (u v : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), ((u i - u j) * (v i - v j))

/-- Full Cauchy denominator product `∏_{i, j} (1 - u_i v_j)`. -/
def cauchyDenProd {K : Type*} [Field K] {n : ℕ} (u v : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j : Fin n, (1 - u i * v j)

private lemma filter_gt_castSucc {n : ℕ} (i : Fin n) :
    Finset.univ.filter (fun j : Fin (n + 1) => i.castSucc < j) =
      insert (Fin.last n) ((Finset.univ.filter (fun j : Fin n => i < j)).image Fin.castSucc) := by
  ext j; refine Fin.lastCases ?_ ?_ j
  · simp [Fin.castSucc_lt_last]
  · intro k; simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]

private lemma cauchyPairProd_succ {K : Type*} [Field K] {n : ℕ} (u v : Fin (n + 1) → K) :
    cauchyPairProd u v =
      cauchyPairProd (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) *
        ∏ i : Fin n, ((u i.castSucc - u (Fin.last n)) * (v i.castSucc - v (Fin.last n))) := by
  unfold cauchyPairProd; rw [Fin.prod_univ_castSucc]
  have hempty : Finset.univ.filter (fun j : Fin (n + 1) => Fin.last n < j) = ∅ := by
    ext j; simp [not_lt.mpr (Fin.le_last j)]
  rw [hempty, Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [filter_gt_castSucc i, Finset.prod_insert (by simp [Fin.castSucc_ne_last]),
    Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective n h)]
  simp [mul_comm]

private lemma cauchyDenProd_succ {K : Type*} [Field K] {n : ℕ} (u v : Fin (n + 1) → K) :
    cauchyDenProd u v =
      cauchyDenProd (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) *
        (∏ i : Fin n, (1 - u i.castSucc * v (Fin.last n))) *
        (∏ j : Fin (n + 1), (1 - u (Fin.last n) * v j)) := by
  unfold cauchyDenProd; rw [Fin.prod_univ_castSucc]; congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Fin.prod_univ_castSucc (fun j => 1 - u i.castSucc * v j)

/--
**Proved:** Unconditional multiplicative Cauchy determinant identity over any field `K` and
all `n : ℕ`: if `1 - u i * v j ≠ 0` for all `i, j`, then
`det (fun i j => (1 - u i * v j)⁻¹) = (∏_{i < j} (u i - u j)(v i - v j)) / (∏_{i, j} (1 - u i * v j))`.

**Intuition:** Proved by subtracting the last row and column via triangular unit-determinant
factors, avoiding any division by `u_i` or `v_j`.
-/
@[unconditional]
theorem det_cauchyMat {K : Type*} [Field K] :
    ∀ {n : ℕ} (u v : Fin n → K), (∀ i j, 1 - u i * v j ≠ 0) →
      (cauchyMat u v).det = cauchyPairProd u v / cauchyDenProd u v
  | 0, _, _, _ => by simp [cauchyPairProd, cauchyDenProd]
  | n + 1, u, v, hne => by
    let last : Fin (n + 1) := Fin.last n
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      fun i j => if i = j then 1 else if j = last then -1 else 0
    let R : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      fun i j => if i = j then 1 else if i = last then -1 else 0
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.diagonal (fun j => 1 - u last * v j)
    have hL_det : L.det = 1 := by
      have htri : L.IsUpperTriangular := fun i j hij => by
        have hlt : j < i := hij
        have hjlast : j ≠ last := by intro h; exact not_lt_of_ge (h ▸ Fin.le_last i) hlt
        simp [L, ne_of_gt hlt, hjlast]
      rw [Matrix.det_of_isUpperTriangular htri]; simp [L]
    have hR_det : R.det = 1 := by
      have htri : R.IsLowerTriangular := fun i j hij => by
        have hlt : i < j := hij
        have hilast : i ≠ last := by intro h; exact not_lt_of_ge (h ▸ Fin.le_last j) hlt
        simp [R, ne_of_lt hlt, hilast]
      rw [Matrix.det_of_isLowerTriangular R htri]; simp [R]
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) K := L * (cauchyMat u v * D) * R
    have hLM : ∀ i j : Fin (n + 1),
        (L * (cauchyMat u v * D)) i j =
          if i = last then 1 else (u i - u last) * v j / (1 - u i * v j) := by
      intro i j; rw [Matrix.mul_apply]
      have hD_ent : ∀ k, (cauchyMat u v * D) k j = (1 - u k * v j)⁻¹ * (1 - u last * v j) :=
        fun k => by simp [D, cauchyMat, Matrix.mul_diagonal]
      by_cases hi : i = last
      · subst hi
        rw [Finset.sum_eq_single last (fun k _ hk => by simp [L, hk, Ne.symm hk]) (by simp),
          hD_ent, inv_mul_cancel₀ (hne last j)]
        simp [L]
      · have hpair : ∑ k : Fin (n + 1), L i k * (cauchyMat u v * D) k j =
            ∑ k ∈ ({i, last} : Finset (Fin (n + 1))), L i k * (cauchyMat u v * D) k j := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [L, Ne.symm hk.1, hk.2]
        rw [hpair, Finset.sum_pair hi]
        simp only [L, ↓reduceIte, hi, one_mul, neg_mul, hD_ent i, hD_ent last]
        rw [inv_mul_cancel₀ (hne last j)]
        field_simp [hne i j]; ring
    have hA_ent : ∀ i j : Fin (n + 1),
        A i j =
          if i = last then if j = last then 1 else 0
          else if j = last then (u i - u last) * v last / (1 - u i * v last)
          else (u i - u last) * (v j - v last) / (1 - u i * v last) * (1 - u i * v j)⁻¹ := by
      intro i j; show ((L * (cauchyMat u v * D)) * R) i j = _; rw [Matrix.mul_apply]
      by_cases hj : j = last
      · subst hj
        rw [Finset.sum_eq_single last (fun k _ hk => by simp [R, hk]) (by simp), hLM i last]
        by_cases hi : i = last <;> simp [hi, R]
      · have hpair : ∑ k : Fin (n + 1), (L * (cauchyMat u v * D)) i k * R k j =
            ∑ k ∈ ({j, last} : Finset (Fin (n + 1))),
              (L * (cauchyMat u v * D)) i k * R k j := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [R, hk.1, hk.2]
        rw [hpair, Finset.sum_pair hj]
        simp only [R, ↓reduceIte, Ne.symm hj, mul_one, mul_neg, hLM i j, hLM i last]
        by_cases hi : i = last
        · simp [hi, hj]
        · simp only [hi, hj, ↓reduceIte]; field_simp [hne i j, hne i last]; ring
    have hA_det_sub : A.det = (A.submatrix Fin.castSucc Fin.castSucc).det := by
      rw [Matrix.det_succ_row A last, Finset.sum_eq_single last]
      · have hsign : (-1 : K) ^ (last.val + last.val) = 1 := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        have hval : A last last = 1 := by simp [hA_ent]
        have hsa : last.succAbove = Fin.castSucc := Fin.succAbove_last
        rw [hsign, hval, hsa, one_mul, one_mul]
      · intro j _ hj; simp [hA_ent, hj]
      · simp
    let DL : Matrix (Fin n) (Fin n) K :=
      Matrix.diagonal (fun i => (u i.castSucc - u last) / (1 - u i.castSucc * v last))
    let DR : Matrix (Fin n) (Fin n) K := Matrix.diagonal (fun j => v j.castSucc - v last)
    have hsub_eq : A.submatrix Fin.castSucc Fin.castSucc =
        DL * cauchyMat (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) * DR := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        DL, DR, cauchyMat, Function.comp_apply, hA_ent i.castSucc j.castSucc]
      rw [ite_eq_right (show i.castSucc ≠ last from Fin.castSucc_ne_last i),
        ite_eq_right (show j.castSucc ≠ last from Fin.castSucc_ne_last j)]
      ring
    have hA_lhs : A.det = (cauchyMat u v).det * ∏ j : Fin (n + 1), (1 - u last * v j) := by
      simp [A, hL_det, hR_det, D, Matrix.det_diagonal]
    have hA_rhs : A.det =
        (∏ i : Fin n, (u i.castSucc - u last) / (1 - u i.castSucc * v last)) *
          (cauchyMat (u ∘ Fin.castSucc) (v ∘ Fin.castSucc)).det *
          (∏ j : Fin n, (v j.castSucc - v last)) := by
      rw [hA_det_sub, hsub_eq, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_diagonal, Matrix.det_diagonal]
    have hcomb := hA_lhs.symm.trans hA_rhs
    rw [det_cauchyMat (u ∘ Fin.castSucc) (v ∘ Fin.castSucc)
          (fun i j => hne i.castSucc j.castSucc),
        Finset.prod_div_distrib] at hcomb
    have hrow : ∏ i : Fin n, (1 - u i.castSucc * v last) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hne i.castSucc last)
    have hcol : ∏ j : Fin (n + 1), (1 - u last * v j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => hne last j)
    have hprev : cauchyDenProd (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ =>
        Finset.prod_ne_zero_iff.mpr (fun j _ => hne i.castSucc j.castSucc))
    rw [cauchyPairProd_succ, cauchyDenProd_succ, Finset.prod_mul_distrib,
      eq_div_iff (mul_ne_zero (mul_ne_zero hprev hrow) hcol)]
    have hmul : (cauchyMat u v).det * (∏ j, (1 - u last * v j)) *
        (∏ i : Fin n, (1 - u i.castSucc * v last)) *
        cauchyDenProd (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) =
        (∏ i : Fin n, (u i.castSucc - u last)) *
          cauchyPairProd (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) *
          (∏ j : Fin n, (v j.castSucc - v last)) := by
      have hc : (∏ x : Fin n, (1 - v last * u x.castSucc)) =
          ∏ x : Fin n, (1 - u x.castSucc * v last) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hcomb]; field_simp [hrow, hprev]; rw [hc]; ring
    linear_combination hmul

/-- Squared Blaschke pseudo-hyperbolic distance `r(z, w)² = ‖(z - w) / (1 - z * star w)‖²`. -/
noncomputable def blaschkeR2 (z w : ℂ) : ℝ := ‖(z - w) / (1 - z * star w)‖ ^ 2

/-- Upper-triangular product `∏_{i < j} r(a_i, a_j)²` of pairwise squared Blaschke distances. -/
noncomputable def blaschkeProd {n : ℕ} (a : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), blaschkeR2 (a i) (a j)

/-- Origin-frame Szegő–Pick matrix `S_n(a) i j = (1 - a_i * conj(a_j))⁻¹`. -/
noncomputable def szegoMatrix {n : ℕ} (a : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (1 - a i * star (a j))⁻¹

/-- Unit-normalised Gram matrix `Ŝ_n(a) i j = √((1 - ‖a_i‖²)(1 - ‖a_j‖²)) / (1 - a_i * conj(a_j))`. -/
noncomputable def szegoNormMatrix {n : ℕ} (a : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((Real.sqrt ((1 - ‖a i‖ ^ 2) * (1 - ‖a j‖ ^ 2)) : ℝ) : ℂ) / (1 - a i * star (a j))

/-- Disk automorphism `φ_w(z) = (z - w) / (1 - conj(w) * z)`. -/
noncomputable def mobiusPhi (w z : ℂ) : ℂ := (z - w) / (1 - star w * z)

private lemma one_sub_mul_star_ne_zero {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1 - z * star w ≠ 0 := by
  intro h
  have hnorm : ‖z * star w‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_mul, norm_star] at hnorm
  nlinarith [norm_nonneg z, norm_nonneg w]

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [show star z = starRingEnd ℂ z from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma mobius_szego_kernel {w z₁ z₂ : ℂ} (hw : ‖w‖ < 1) (h1 : ‖z₁‖ < 1) (h2 : ‖z₂‖ < 1) :
    1 - mobiusPhi w z₁ * star (mobiusPhi w z₂) =
      (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 - z₁ * star z₂)) /
        ((1 - star w * z₁) * (1 - w * star z₂)) := by
  have d1 : 1 - star w * z₁ ≠ 0 := by simpa [mul_comm] using one_sub_mul_star_ne_zero h1 hw
  have d1' : 1 - z₁ * star w ≠ 0 := one_sub_mul_star_ne_zero h1 hw
  have d2 : 1 - w * star z₂ ≠ 0 := one_sub_mul_star_ne_zero hw h2
  have hst : star (mobiusPhi w z₂) = (star z₂ - star w) / (1 - w * star z₂) := by
    simp [mobiusPhi]
  rw [hst, mobiusPhi, Complex.ofReal_sub, Complex.ofReal_one, ← mul_star_eq_norm_sq w]
  field_simp [d1, d1', d2]; ring

private lemma mobiusPhi_mem_disk {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    ‖mobiusPhi w z‖ < 1 := by
  have hpos_w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hpos_z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hd : 1 - star w * z ≠ 0 := by simpa [mul_comm] using one_sub_mul_star_ne_zero hz hw
  have hL : 1 - mobiusPhi w z * star (mobiusPhi w z) =
      ((1 - ‖mobiusPhi w z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_star_eq_norm_sq]; push_cast; rfl
  have hden : (1 - star w * z) * (1 - w * star z) = ((‖1 - star w * z‖ ^ 2 : ℝ) : ℂ) := by
    have : star (1 - star w * z) = 1 - w * star z := by simp [mul_comm]
    rw [← this, mul_star_eq_norm_sq]
  have hR : (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 - z * star z)) /
      ((1 - star w * z) * (1 - w * star z)) =
      (((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star w * z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_star_eq_norm_sq, hden]; push_cast; rfl
  have hre : 1 - ‖mobiusPhi w z‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star w * z‖ ^ 2 := by
    exact_mod_cast (hL.symm.trans ((mobius_szego_kernel hw hz hz).trans hR))
  have hsub : 0 < 1 - ‖mobiusPhi w z‖ ^ 2 := by
    rw [hre]; exact div_pos (mul_pos hpos_w hpos_z) (sq_pos_of_pos (norm_pos_iff.mpr hd))
  nlinarith [norm_nonneg (mobiusPhi w z)]

private lemma hermitian_offdiag_prod {n : ℕ} (g : Fin n → Fin n → ℂ)
    (hherm : ∀ i j, g j i = star (g i j)) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g i j) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), ((‖g i j‖ ^ 2 : ℝ) : ℂ) := by
  have hsplit : ∀ i : Fin n, Finset.univ.erase i =
      Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i) := fun i => by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim (ne_of_gt) (ne_of_lt)⟩
  have hdisj : ∀ i : Fin n,
      Disjoint (Finset.univ.filter (fun j => i < j)) (Finset.univ.filter (fun j => j < i)) :=
    fun i => Finset.disjoint_left.mpr fun j h1 h2 =>
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  calc
    ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g i j
        = (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), g i j) *
            (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => j < i), g i j) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hsplit i, Finset.prod_union (hdisj i)]
    _ = (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), g i j) *
          (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), g j i) := by
          congr 1; rw [Finset.prod_sigma', Finset.prod_sigma']
          exact Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩)
            (fun p hp => by simpa using hp)
            (fun p₁ _ p₂ _ h => by
              cases p₁; cases p₂; simp only [Sigma.mk.injEq] at h
              cases h.1; cases h.2; rfl)
            (fun q hq => ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩)
            (fun _ _ => rfl)
    _ = ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), ((‖g i j‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => by rw [hherm i j, mul_star_eq_norm_sq]

/--
**Proved:** Exact `n`-observer Cauchy–Blaschke determinant formula for the origin-frame
Szegő–Pick matrix `S_n(a)` for all `n : ℕ` and all `a : Fin n → ℂ` with `‖a i‖ < 1`.

**Intuition:** Specialises `det_cauchyMat` to `u = a`, `v = conj ∘ a` and pairs Hermitian
off-diagonal entries into squared Blaschke distances.
-/
@[unconditional]
theorem det_szegoMatrix {n : ℕ} (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    (szegoMatrix a).det =
      (∏ i : Fin n, (((1 - ‖a i‖ ^ 2)⁻¹ : ℝ) : ℂ)) * (blaschkeProd a : ℂ) := by
  have hc := det_cauchyMat a (fun j => star (a j))
    (fun i j => one_sub_mul_star_ne_zero (ha i) (ha j))
  change (cauchyMat a (fun j => star (a j))).det = _; rw [hc]
  have hnum : cauchyPairProd a (fun j => star (a j)) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), ((‖a i - a j‖ ^ 2 : ℝ) : ℂ) := by
    unfold cauchyPairProd
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
      rw [← star_sub, mul_star_eq_norm_sq]
  have hden : cauchyDenProd a (fun j => star (a j)) =
      (∏ i : Fin n, ((1 - ‖a i‖ ^ 2 : ℝ) : ℂ)) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
          ((‖1 - a i * star (a j)‖ ^ 2 : ℝ) : ℂ) := by
    unfold cauchyDenProd
    have hdiag : ∀ i : Fin n, ∏ j : Fin n, (1 - a i * star (a j)) =
        ((1 - ‖a i‖ ^ 2 : ℝ) : ℂ) * ∏ j ∈ Finset.univ.erase i, (1 - a i * star (a j)) := fun i => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_star_eq_norm_sq]
      push_cast; rfl
    simp_rw [hdiag, Finset.prod_mul_distrib]
    exact congrArg _ (hermitian_offdiag_prod (fun i j => 1 - a i * star (a j))
      (fun i j => by simp [mul_comm]))
  have hbp : (blaschkeProd a : ℂ) =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), ((‖a i - a j‖ ^ 2 : ℝ) : ℂ)) /
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
          ((‖1 - a i * star (a j)‖ ^ 2 : ℝ) : ℂ)) := by
    unfold blaschkeProd blaschkeR2; push_cast; rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => by
      rw [norm_div, Complex.ofReal_div, div_pow]
  have hdiag_inv : (∏ i : Fin n, (((1 - ‖a i‖ ^ 2)⁻¹ : ℝ) : ℂ)) =
      (∏ i : Fin n, ((1 - ‖a i‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => by push_cast; rfl
  rw [hnum, hden, hbp, hdiag_inv]; ring

/--
**Proved:** Exact `n`-observer Blaschke determinant formula for the unit-normalised Gram matrix
`Ŝ_n(a)` for all `n : ℕ` and all `a : Fin n → ℂ` with `‖a i‖ < 1`.

**Intuition:** Symmetric diagonal scaling by `√(1 - ‖a_i‖²)` cancels every origin-frame factor.
-/
@[unconditional]
theorem det_szegoNormMatrix {n : ℕ} (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    (szegoNormMatrix a).det = (blaschkeProd a : ℂ) := by
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => ((Real.sqrt (1 - ‖a i‖ ^ 2) : ℝ) : ℂ))
  have hfac : szegoNormMatrix a = D * szegoMatrix a * D := by
    ext i j
    simp only [szegoNormMatrix, szegoMatrix, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [Real.sqrt_mul (by nlinarith [ha i, norm_nonneg (a i)])]; push_cast; ring
  have hDsq : D.det * D.det = ∏ i : Fin n, ((1 - ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact_mod_cast Real.mul_self_sqrt (by nlinarith [ha i, norm_nonneg (a i)])
  have hcancel : (∏ i : Fin n, ((1 - ‖a i‖ ^ 2 : ℝ) : ℂ)) *
      (∏ i : Fin n, (((1 - ‖a i‖ ^ 2)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    exact_mod_cast mul_inv_cancel₀ (by nlinarith [ha i, norm_nonneg (a i)] : 1 - ‖a i‖ ^ 2 ≠ 0)
  rw [hfac, Matrix.det_mul, Matrix.det_mul, det_szegoMatrix a ha]
  calc
    (D.det * ((∏ i : Fin n, (((1 - ‖a i‖ ^ 2)⁻¹ : ℝ) : ℂ)) * (blaschkeProd a : ℂ))) * D.det
        = (D.det * D.det) * (∏ i : Fin n, (((1 - ‖a i‖ ^ 2)⁻¹ : ℝ) : ℂ)) *
            (blaschkeProd a : ℂ) := by ring
    _ = (blaschkeProd a : ℂ) := by rw [hDsq, hcancel, one_mul]

/--
**Proved:** Strict positivity of `det S_n(a)` and `det Ŝ_n(a)` for injective in-disk observers,
and vanishing `det S_n(a) = det Ŝ_n(a) = 0` when two distinct observers coincide.

**Intuition:** Separates distinct in-disk configurations from observer collisions.
-/
@[unconditional]
theorem det_szego_pos_and_dup_zero {n : ℕ} (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ < 1) :
    (Function.Injective a → 0 < (szegoMatrix a).det.re ∧ 0 < (szegoNormMatrix a).det.re) ∧
    ((∃ i j : Fin n, i ≠ j ∧ a i = a j) →
      (szegoMatrix a).det = 0 ∧ (szegoNormMatrix a).det = 0) := by
  have hbp_pos : Function.Injective a → 0 < blaschkeProd a := fun hinj =>
    Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => by
      have hij : i < j := (Finset.mem_filter.mp hj).2
      exact sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero
        (sub_ne_zero.mpr (hinj.ne (ne_of_lt hij)))
        (one_sub_mul_star_ne_zero (ha i) (ha j))))
  constructor
  · intro hinj
    refine ⟨?_, ?_⟩
    · rw [det_szegoMatrix a ha, ← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_pos (Finset.prod_pos fun i _ =>
        inv_pos.mpr (by nlinarith [ha i, norm_nonneg (a i)])) (hbp_pos hinj)
    · rw [det_szegoNormMatrix a ha, Complex.ofReal_re]; exact hbp_pos hinj
  · rintro ⟨i, j, hij, heq⟩
    exact ⟨Matrix.det_zero_of_row_eq hij (by ext k; simp [szegoMatrix, heq]),
      Matrix.det_zero_of_row_eq hij (by ext k; simp [szegoNormMatrix, heq])⟩

private lemma blaschkeProd_snoc {n : ℕ} (a : Fin n → ℂ) (b : ℂ) :
    blaschkeProd (Fin.snoc a b) = blaschkeProd a * ∏ i : Fin n, blaschkeR2 (a i) b := by
  unfold blaschkeProd; rw [Fin.prod_univ_castSucc]
  have hempty : Finset.univ.filter (fun j : Fin (n + 1) => Fin.last n < j) = ∅ := by
    ext j; simp [not_lt.mpr (Fin.le_last j)]
  rw [hempty, Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [filter_gt_castSucc i, Finset.prod_insert (by simp [Fin.castSucc_ne_last]),
    Finset.prod_image (fun x _ y _ h => Fin.castSucc_injective n h)]
  simp [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]

/--
**Proved:** Exact recursive `(n+1)`-observer step for both `det S_{n+1}(Fin.snoc a b)` and
`det Ŝ_{n+1}(Fin.snoc a b)` on all in-disk `a : Fin n → ℂ` and `b : ℂ`.

**Intuition:** Adding observer `b` multiplies `det Ŝ_n` by the pairwise Blaschke product to `b`,
and `det S_n` additionally by `(1 - ‖b‖²)⁻¹`.
-/
@[unconditional]
theorem det_szego_snoc_step {n : ℕ} (a : Fin n → ℂ) (b : ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (hb : ‖b‖ < 1) :
    (szegoMatrix (Fin.snoc a b)).det =
        (szegoMatrix a).det * (((1 - ‖b‖ ^ 2)⁻¹ : ℝ) : ℂ) *
          ∏ i : Fin n, (blaschkeR2 (a i) b : ℂ) ∧
      (szegoNormMatrix (Fin.snoc a b)).det =
        (szegoNormMatrix a).det * ∏ i : Fin n, (blaschkeR2 (a i) b : ℂ) := by
  let ab : Fin (n + 1) → ℂ := Fin.snoc a b
  have hab : ∀ i : Fin (n + 1), ‖ab i‖ < 1 := fun i =>
    Fin.lastCases (motive := fun i => ‖ab i‖ < 1)
      (by simpa [ab, Fin.snoc_last] using hb)
      (fun k => by simpa [ab, Fin.snoc_castSucc] using ha k) i
  change (szegoMatrix ab).det = _ ∧ (szegoNormMatrix ab).det = _
  constructor
  · rw [det_szegoMatrix ab hab, det_szegoMatrix a ha, blaschkeProd_snoc]
    have hdp : (∏ i : Fin (n + 1), (((1 - ‖ab i‖ ^ 2)⁻¹ : ℝ) : ℂ)) =
        (∏ i : Fin n, (((1 - ‖a i‖ ^ 2)⁻¹ : ℝ) : ℂ)) * (((1 - ‖b‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [Fin.prod_univ_castSucc]
      simp [ab, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hdp]; push_cast; ring
  · rw [det_szegoNormMatrix ab hab, det_szegoNormMatrix a ha, blaschkeProd_snoc]; push_cast; rfl

/--
**Proved:** Exact Möbius origin-frame cocycle for `det S_n(φ_w ∘ a)` contrasted with strict
`PSU(1,1)`-invariance `det Ŝ_n(φ_w ∘ a) = det Ŝ_n(a)` for all `n : ℕ`, `‖w‖ < 1`, and
`∀ i, ‖a i‖ < 1`.

**Intuition:** Origin shifts rescale `S_n` by a diagonal congruence while leaving `det Ŝ_n`
strictly unchanged.
-/
@[unconditional]
theorem det_szego_mobius_cocycle_and_invariance {n : ℕ} (a : Fin n → ℂ) (w : ℂ)
    (ha : ∀ i, ‖a i‖ < 1) (hw : ‖w‖ < 1) :
    (szegoMatrix (mobiusPhi w ∘ a)).det =
        (szegoMatrix a).det *
          ∏ i : Fin n, (((‖1 - star w * a i‖ ^ 2 / (1 - ‖w‖ ^ 2) : ℝ) : ℂ)) ∧
      (szegoNormMatrix (mobiusPhi w ∘ a)).det = (szegoNormMatrix a).det := by
  let s : ℂ := ((Real.sqrt (1 - ‖w‖ ^ 2) : ℝ) : ℂ)
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (1 - star w * a i) / s)
  let Ds : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (1 - w * star (a i)) / s)
  have hw_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hs_sq : s * s = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
    change ((Real.sqrt (1 - ‖w‖ ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - ‖w‖ ^ 2) : ℝ) : ℂ) = _
    exact_mod_cast Real.mul_self_sqrt hw_pos.le
  have hs_ne : s ≠ 0 := by
    change ((Real.sqrt (1 - ‖w‖ ^ 2) : ℝ) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.mpr hw_pos).ne'
  have hsw : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw_pos.ne'
  have hcongr : szegoMatrix (mobiusPhi w ∘ a) = D * szegoMatrix a * Ds := by
    ext i j
    simp only [szegoMatrix, Function.comp_apply, D, Ds, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [mobius_szego_kernel hw (ha i) (ha j), inv_div]
    field_simp [hsw, hs_ne, one_sub_mul_star_ne_zero (ha i) (ha j)]
    rw [pow_two, hs_sq]
  have hdet_S : (szegoMatrix (mobiusPhi w ∘ a)).det =
      (szegoMatrix a).det *
        ∏ i : Fin n, (((‖1 - star w * a i‖ ^ 2 / (1 - ‖w‖ ^ 2) : ℝ) : ℂ)) := by
    rw [hcongr, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    have hprod : (∏ i : Fin n, (1 - star w * a i) / s) * (∏ i : Fin n, (1 - w * star (a i)) / s) =
        ∏ i : Fin n, (((‖1 - star w * a i‖ ^ 2 / (1 - ‖w‖ ^ 2) : ℝ) : ℂ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hst : star (1 - star w * a i) = 1 - w * star (a i) := by simp [mul_comm]
      rw [div_mul_div_comm, ← hst, mul_star_eq_norm_sq, hs_sq]; push_cast; rfl
    rw [← hprod]; ring
  have hdet_Shat : (szegoNormMatrix (mobiusPhi w ∘ a)).det = (szegoNormMatrix a).det := by
    have hma : ∀ i, ‖mobiusPhi w (a i)‖ < 1 := fun i => mobiusPhi_mem_disk hw (ha i)
    rw [det_szegoNormMatrix (mobiusPhi w ∘ a) hma, det_szegoNormMatrix a ha]
    refine congrArg (fun r : ℝ => (r : ℂ)) ?_
    unfold blaschkeProd
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    unfold blaschkeR2; simp only [Function.comp_apply]
    have di : 1 - star w * a i ≠ 0 := by simpa [mul_comm] using one_sub_mul_star_ne_zero (ha i) hw
    have di' : 1 - a i * star w ≠ 0 := one_sub_mul_star_ne_zero (ha i) hw
    have dj : 1 - star w * a j ≠ 0 := by simpa [mul_comm] using one_sub_mul_star_ne_zero (ha j) hw
    have dj_r : 1 - a j * star w ≠ 0 := one_sub_mul_star_ne_zero (ha j) hw
    have dj' : 1 - w * star (a j) ≠ 0 := one_sub_mul_star_ne_zero hw (ha j)
    have hdiff : mobiusPhi w (a i) - mobiusPhi w (a j) =
        ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (a i - a j) / ((1 - star w * a i) * (1 - star w * a j)) := by
      unfold mobiusPhi; rw [Complex.ofReal_sub, Complex.ofReal_one, ← mul_star_eq_norm_sq w]
      field_simp [di, di', dj, dj_r]; ring
    have hrat : (mobiusPhi w (a i) - mobiusPhi w (a j)) /
        (1 - mobiusPhi w (a i) * star (mobiusPhi w (a j))) =
        ((a i - a j) / (1 - a i * star (a j))) * ((1 - w * star (a j)) / (1 - star w * a j)) := by
      rw [hdiff, mobius_szego_kernel hw (ha i) (ha j)]
      field_simp [hsw, di, di', dj, dj_r, dj', one_sub_mul_star_ne_zero (ha i) (ha j)]
    have hnorm_eq : ‖1 - w * star (a j)‖ = ‖1 - star w * a j‖ := by
      have : star (1 - star w * a j) = 1 - w * star (a j) := by simp [mul_comm]
      rw [← this, norm_star]
    rw [hrat, norm_mul, norm_div, norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr dj),
      mul_one]
  exact ⟨hdet_S, hdet_Shat⟩

/--
**Proved:** Explicit outside-disk negative control: `a₀ = 6/5 + (1/5)i` has `‖a₀‖² = 37/25 > 1`
and `det S₁ ![a₀] = -25/12 < 0`.

**Intuition:** Provides an explicit outside-disk control point breaking positivity.
-/
@[unconditional]
theorem outside_disk_negative_control :
    let a0 : ℂ := ⟨6 / 5, 1 / 5⟩
    ‖a0‖ ^ 2 = 37 / 25 ∧ 1 < ‖a0‖ ^ 2 ∧
      (szegoMatrix ![a0]).det = (-25 / 12 : ℂ) ∧ (szegoMatrix ![a0]).det.re < 0 := by
  intro a0
  have hn2 : ‖a0‖ ^ 2 = 37 / 25 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [a0]; norm_num
  have hdet : (szegoMatrix ![a0]).det = (-25 / 12 : ℂ) := by
    rw [Matrix.det_fin_one, szegoMatrix, Matrix.cons_val_zero, mul_star_eq_norm_sq, hn2]; norm_num
  exact ⟨hn2, by linarith, hdet, by rw [hdet]; norm_num⟩

/-!
## Section 2: All-`g` `(2g + 1)`-Observer Symplectic Homology Lattice & Heisenberg–Weyl Algebra
-/

/-- Even-weight subspace `V_n = {v : Fin n → ZMod 2 // ∑ i, v i = 0}`. -/
def EvenWeightSub (n : ℕ) : Type := {v : Fin n → ZMod 2 // ∑ i : Fin n, v i = 0}

/-- Alternating `𝔽₂` dot-product pairing `ω(u, v) = ∑ i, u_i v_i` on `EvenWeightSub n`. -/
def omegaF2 {n : ℕ} (u v : EvenWeightSub n) : ZMod 2 := ∑ i : Fin n, u.1 i * v.1 i

/-- Standard interleaved Darboux symplectic matrix `J_{2g}` over `ℤ`. -/
def darbouxJ (g : ℕ) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ :=
  fun i j =>
    if i.val % 2 = 0 ∧ j.val = i.val + 1 then 1
    else if i.val % 2 = 1 ∧ i.val = j.val + 1 then -1
    else 0

/-- Standard symplectic pairing `ω_ℤ(x, y) = xᵀ J_{2g} y` on `ℤ^{2g}`. -/
def omegaZ (g : ℕ) (x y : Fin (2 * g) → ℤ) : ℤ :=
  dotProduct x (Matrix.mulVec (darbouxJ g) y)

/-- Symplectic transvection `T_v(x) = x + ω_ℤ(x, v) • v` in `Sp_{2g}(ℤ)`. -/
def sympTransvection (g : ℕ) (v x : Fin (2 * g) → ℤ) : Fin (2 * g) → ℤ :=
  x + omegaZ g x v • v

/-- Inverse symplectic transvection `T_v⁻¹(x) = x - ω_ℤ(x, v) • v`. -/
def sympTransvectionInv (g : ℕ) (v x : Fin (2 * g) → ℤ) : Fin (2 * g) → ℤ :=
  x - omegaZ g x v • v

/--
**Proved:** For every `g : ℕ`, `omegaF2` on `V_{2g+1}` is alternating, symmetric, and has
trivial radical; for every `g ≥ 1`, `V_{2g}` contains the nonzero constant-`1` vector in its
radical.

**Intuition:** Odd cardinality excludes the constant-`1` vector from `V_{2g+1}`, making the
branch-cut intersection pairing nondegenerate at every genus `g ≥ 1`.
-/
@[unconditional]
theorem evenWeightSub_odd_nondeg_vs_even_radical :
    (∀ n (u v : EvenWeightSub n), omegaF2 u u = 0 ∧ omegaF2 u v = omegaF2 v u) ∧
    (∀ g : ℕ, ∀ u : EvenWeightSub (2 * g + 1),
      (∀ v : EvenWeightSub (2 * g + 1), omegaF2 u v = 0) → u.1 = 0) ∧
    (∀ g : ℕ, 1 ≤ g → ∃ u : EvenWeightSub (2 * g), u.1 ≠ 0 ∧
      ∀ v : EvenWeightSub (2 * g), omegaF2 u v = 0) := by
  refine ⟨fun n u v => ⟨by
      unfold omegaF2; have hsq : ∀ x : ZMod 2, x * x = x := by decide
      simp_rw [hsq]; exact u.2,
    Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩, ?_, ?_⟩
  · intro g u hrad
    have hconst : ∀ i j : Fin (2 * g + 1), u.1 i = u.1 j := by
      intro i j; by_cases hij : i = j
      · rw [hij]
      · let e : Fin (2 * g + 1) → ZMod 2 := fun k => if k = i then 1 else if k = j then 1 else 0
        have he_sub : ∀ f : Fin (2 * g + 1) → ZMod 2,
            ∑ k : Fin (2 * g + 1), f k * e k = f i + f j := fun f => by
          rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset _)) (fun k _ hk => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              simp [e, hk.1, hk.2]),
            Finset.sum_pair hij]
          simp [e, Ne.symm hij]
        have he : ∑ k : Fin (2 * g + 1), e k = 0 := by
          have := he_sub (fun _ => 1); simp only [one_mul] at this; rw [this]; decide
        have hz : u.1 i + u.1 j = 0 := by rw [← he_sub u.1]; exact hrad ⟨e, he⟩
        exact (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) (u.1 i) (u.1 j) hz
    funext i
    have hs : ∑ k : Fin (2 * g + 1), u.1 k = ((2 * g + 1 : ℕ) : ZMod 2) * u.1 i := by
      simp_rw [fun k => hconst k i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [u.2, show ((2 * g + 1 : ℕ) : ZMod 2) = 1 by
      push_cast; simp [show (2 : ZMod 2) = 0 by decide], one_mul] at hs
    exact hs.symm
  · intro g hg
    have hsum1 : ∑ _i : Fin (2 * g), (1 : ZMod 2) = 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; simp [show (2 : ZMod 2) = 0 by decide]
    exact ⟨⟨fun _ => 1, hsum1⟩,
      fun h => one_ne_zero (congr_fun h ⟨0, by omega⟩),
      fun v => by unfold omegaF2; simp [v.2]⟩

/--
**Proved:** For every `g : ℕ` and all `v, x, y : Fin (2 * g) → ℤ`, `omegaZ` is alternating and
skew-symmetric, and `sympTransvection g v` preserves `omegaZ` with inverse
`sympTransvectionInv g v`.

**Intuition:** Skew-symmetry forces `ω_ℤ(v, v) = 0`, so every transvection lies in `Sp_{2g}(ℤ)`.
-/
@[unconditional]
theorem sp_transvection_preserves_omegaZ (g : ℕ) (v x y : Fin (2 * g) → ℤ) :
    omegaZ g v v = 0 ∧
      omegaZ g x y = -omegaZ g y x ∧
      omegaZ g (sympTransvection g v x) (sympTransvection g v y) = omegaZ g x y ∧
      sympTransvectionInv g v (sympTransvection g v x) = x := by
  have hJ_skew : (darbouxJ g)ᵀ = -darbouxJ g := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, darbouxJ]
    by_cases h1 : j.val % 2 = 0 ∧ i.val = j.val + 1
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left ⟨by omega, h1.2⟩]; norm_num
    · by_cases h2 : j.val % 2 = 1 ∧ j.val = i.val + 1
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left ⟨by omega, h2.2⟩]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega)]
        norm_num
  have hskew : ∀ a b : Fin (2 * g) → ℤ, omegaZ g a b = -omegaZ g b a := fun a b => by
    unfold omegaZ
    have ht : dotProduct a (Matrix.mulVec (darbouxJ g) b) =
        dotProduct (Matrix.mulVec (darbouxJ g)ᵀ a) b := by
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
      exact Finset.sum_comm
    rw [ht, hJ_skew, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  have hvv : omegaZ g v v = 0 := by linarith [hskew v v]
  have hadd_l : ∀ a b c, omegaZ g (a + b) c = omegaZ g a c + omegaZ g b c :=
    fun a b c => by simp [omegaZ, add_dotProduct]
  have hadd_r : ∀ a b c, omegaZ g a (b + c) = omegaZ g a b + omegaZ g a c :=
    fun a b c => by simp [omegaZ, Matrix.mulVec_add, dotProduct_add]
  have hsmul_l : ∀ (k : ℤ) a b, omegaZ g (k • a) b = k * omegaZ g a b :=
    fun k a b => by unfold omegaZ; exact smul_dotProduct k a (Matrix.mulVec (darbouxJ g) b)
  have hsmul_r : ∀ (k : ℤ) a b, omegaZ g a (k • b) = k * omegaZ g a b :=
    fun k a b => by
      unfold omegaZ; rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hpres : omegaZ g (sympTransvection g v x) (sympTransvection g v y) = omegaZ g x y := by
    unfold sympTransvection
    rw [hadd_l, hadd_r, hadd_r, hsmul_l, hsmul_r, hsmul_l, hsmul_r, hvv, hskew v y]; ring
  have hinv : sympTransvectionInv g v (sympTransvection g v x) = x := by
    unfold sympTransvectionInv sympTransvection
    rw [hadd_l, hsmul_l, hvv]; ext i; simp
  exact ⟨hvv, hskew x y, hpres, hinv⟩

/-- Underlying set of the order-`p^(2g+1)` discrete Heisenberg–theta group `Heis_p(2g)`. -/
abbrev HeisGroup (p g : ℕ) : Type := (Fin g → ZMod p) × (Fin g → ZMod p) × ZMod p

/-- Shift operator `(T_a ψ) x = ψ (x + a)` on `(Fin g → ZMod p) → ℂ`. -/
def shiftOp {p g : ℕ} (a : Fin g → ZMod p) (ψ : (Fin g → ZMod p) → ℂ) :
    (Fin g → ZMod p) → ℂ := fun x => ψ (x + a)

/-- Clock operator `(W_b ψ) x = ζ^(∑ i, (b i * x i).val) * ψ x` on `(Fin g → ZMod p) → ℂ`. -/
def clockOp {p g : ℕ} (ζ : ℂ) (b : Fin g → ZMod p) (ψ : (Fin g → ZMod p) → ℂ) :
    (Fin g → ZMod p) → ℂ := fun x => ζ ^ (∑ i : Fin g, (b i * x i).val) * ψ x

private lemma zmod_pow_add {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : ζ ^ p = 1) (u v : ZMod p) :
    ζ ^ (u + v).val = ζ ^ u.val * ζ ^ v.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.div_add_mod (u.val + v.val) p, pow_add, pow_mul, hζ, one_pow, one_mul]

/--
**Proved:** For every `p ≥ 1`, `g : ℕ`, and `p`-th root of unity `ζ : ℂ` (`ζ ^ p = 1`):
`Fintype.card (HeisGroup p g) = p ^ (2 * g + 1)`, `T_a (W_b ψ) = ζ ^ (a · b) • W_b (T_a ψ)`,
and `U_{a,b} (U_{a',b'} ψ) = ζ ^ (a · b' - b · a') • U_{a',b'} (U_{a,b} ψ)`.

**Intuition:** Captures the exact order-`p^(2g+1)` discrete Heisenberg–theta Weyl algebra on the
`p^g`-dimensional theta space over `ℂ`.
-/
@[unconditional]
theorem heisenberg_weyl_card_and_commutator (p g : ℕ) [NeZero p] (ζ : ℂ) (hζ : ζ ^ p = 1) :
    Fintype.card (HeisGroup p g) = p ^ (2 * g + 1) ∧
    (∀ (a b : Fin g → ZMod p) (ψ : (Fin g → ZMod p) → ℂ) (x : Fin g → ZMod p),
      shiftOp a (clockOp ζ b ψ) x =
        ζ ^ (∑ i : Fin g, a i * b i).val * clockOp ζ b (shiftOp a ψ) x) ∧
    (∀ (a b a' b' : Fin g → ZMod p) (ψ : (Fin g → ZMod p) → ℂ) (x : Fin g → ZMod p),
      shiftOp a (clockOp ζ b (shiftOp a' (clockOp ζ b' ψ))) x =
        ζ ^ ((∑ i : Fin g, a i * b' i) - (∑ i : Fin g, b i * a' i)).val *
          shiftOp a' (clockOp ζ b' (shiftOp a (clockOp ζ b ψ))) x) := by
  have hcard : Fintype.card (HeisGroup p g) = p ^ (2 * g + 1) := by
    simp [HeisGroup, Fintype.card_prod, ZMod.card, two_mul, pow_add, pow_one, mul_assoc]
  have hsum_pow : ∀ (f : Fin g → ZMod p) (t : Finset (Fin g)),
      ζ ^ (∑ i ∈ t, f i).val = ∏ i ∈ t, ζ ^ (f i).val := fun f t => by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t' hj ih =>
      rw [Finset.sum_insert hj, zmod_pow_add hζ, Finset.prod_insert hj, ih]
  have hval_sum : ∀ f : Fin g → ZMod p,
      ζ ^ (∑ i : Fin g, (f i).val) = ζ ^ (∑ i : Fin g, f i).val := fun f => by
    rw [hsum_pow f Finset.univ]
    induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
    | empty => simp
    | @insert j t' hj ih => rw [Finset.sum_insert hj, pow_add, Finset.prod_insert hj, ih]
  have hweyl : ∀ (a b : Fin g → ZMod p) (ψ : (Fin g → ZMod p) → ℂ) (x : Fin g → ZMod p),
      shiftOp a (clockOp ζ b ψ) x =
        ζ ^ (∑ i : Fin g, a i * b i).val * clockOp ζ b (shiftOp a ψ) x := fun a b ψ x => by
    simp only [shiftOp, clockOp, Pi.add_apply]; rw [hval_sum, hval_sum]
    have hsplit : ∑ i : Fin g, b i * (x i + a i) =
        (∑ i : Fin g, a i * b i) + ∑ i : Fin g, b i * x i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, zmod_pow_add hζ, mul_assoc]
  have hgen : ∀ (a b a' b' : Fin g → ZMod p) (ψ : (Fin g → ZMod p) → ℂ) (x : Fin g → ZMod p),
      shiftOp a (clockOp ζ b (shiftOp a' (clockOp ζ b' ψ))) x =
        ζ ^ ((∑ i : Fin g, a i * b' i) - (∑ i : Fin g, b i * a' i)).val *
          shiftOp a' (clockOp ζ b' (shiftOp a (clockOp ζ b ψ))) x := fun a b a' b' ψ x => by
    simp only [shiftOp, clockOp, Pi.add_apply]; rw [hval_sum, hval_sum, hval_sum, hval_sum]
    have hexp : (∑ i : Fin g, b i * (x i + a i)) +
        ∑ i : Fin g, b' i * (x i + a i + a' i) =
      ((∑ i : Fin g, a i * b' i) - ∑ i : Fin g, b i * a' i) +
        ((∑ i : Fin g, b' i * (x i + a' i)) +
          ∑ i : Fin g, b i * (x i + a' i + a i)) := by
      have s1 : ∑ i : Fin g, (b i * (x i + a i) + b' i * (x i + a i + a' i)) =
          ∑ i : Fin g, (a i * b' i - b i * a' i +
            (b' i * (x i + a' i) + b i * (x i + a' i + a i))) :=
        Finset.sum_congr rfl fun i _ => by ring
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at s1
      exact s1
    have hact : x + a + a' = x + a' + a := by ext i; simp only [Pi.add_apply]; ring
    rw [hact, ← mul_assoc, ← zmod_pow_add hζ, hexp, zmod_pow_add hζ, zmod_pow_add hζ]; ring
  exact ⟨hcard, hweyl, hgen⟩

/-!
## Section 3: All-`n` `K_n` Non-Abelian Tetrahedral Bianchi Cocycle
-/

/-- Triangular face holonomy `Hol_{ijk} = B_{i←k} * B_{k←j} * B_{j←i}` under the `B_{b←a}` convention. -/
def faceHol {G : Type*} [Group G] {n : ℕ} (B : Fin n → Fin n → G) (i j k : Fin n) : G :=
  B i k * B k j * B j i

/--
**Proved:** Unconditional all-`n` `K_n` non-abelian tetrahedral Bianchi cocycle: for any group `G`,
any `n : ℕ`, any `B : Fin n → Fin n → G` with `B b a = (B a b)⁻¹`, and all `i, j, k, l : Fin n`:
`Hol_{ijk} * (B_{ij} * Hol_{jlk} * B_{ij}⁻¹) * Hol_{ilj} * Hol_{ikl} = 1`.

**Intuition:** Every 4-vertex tetrahedron in `K_n` closes identically once the opposite face
`Hol_{jlk}` is parallel-transported back to vertex `i` via `B_{i←j}`.
-/
@[unconditional]
theorem kn_tetrahedron_bianchi {G : Type*} [Group G] {n : ℕ}
    (B : Fin n → Fin n → G) (hinv : ∀ a b, B b a = (B a b)⁻¹) (i j k l : Fin n) :
    faceHol B i j k * (B i j * faceHol B j l k * (B i j)⁻¹) *
      faceHol B i l j * faceHol B i k l = 1 := by
  unfold faceHol
  simp only [hinv i j, hinv i k, hinv i l, hinv j k, hinv j l, hinv k l]
  group

/--
**Proved:** Radial-gauge form of the all-`n` `K_n` Bianchi cocycle for any vertex gauge
`b : Fin n → G`, setting `T_{a→c} = b_c⁻¹ * B_{c←a} * b_a` and `U_{ijk} = b_i⁻¹ * Hol_{ijk} * b_i`.

**Intuition:** Vertex gauge transformations preserve the Bianchi cocycle with `T_{j→i}` replacing
`B_{i←j}`.
-/
@[unconditional]
theorem kn_tetrahedron_bianchi_radial_gauge {G : Type*} [Group G] {n : ℕ}
    (B : Fin n → Fin n → G) (b : Fin n → G) (hinv : ∀ a c, B c a = (B a c)⁻¹)
    (i j k l : Fin n) :
    let T := fun a c => (b c)⁻¹ * B c a * b a
    let U := fun p q r => (b p)⁻¹ * faceHol B p q r * b p
    U i j k * (T j i * U j l k * T i j) * U i l j * U i k l = 1 := by
  dsimp only
  have hred :
      ((b i)⁻¹ * faceHol B i j k * b i) *
        (((b i)⁻¹ * B i j * b j) * ((b j)⁻¹ * faceHol B j l k * b j) *
          ((b j)⁻¹ * B j i * b i)) *
        ((b i)⁻¹ * faceHol B i l j * b i) * ((b i)⁻¹ * faceHol B i k l * b i) =
      (b i)⁻¹ * (faceHol B i j k * (B i j * faceHol B j l k * B j i) *
        faceHol B i l j * faceHol B i k l) * b i := by group
  rw [hred, hinv i j, kn_tetrahedron_bianchi B hinv i j k l]; group

/--
**Proved:** Exact `K_n` tetrahedron count `(Finset.univ.powersetCard 4).card = n.choose 4`,
instantiated at `n = 4, 5, 6` (`1, 5, 15`).

**Intuition:** Counts all 4-observer tetrahedra on `K_n`.
-/
@[unconditional]
theorem kn_tetrahedron_counts (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).powersetCard 4).card = n.choose 4 ∧
      Nat.choose 4 4 = 1 ∧ Nat.choose 5 4 = 5 ∧ Nat.choose 6 4 = 15 := by
  refine ⟨by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin], ?_, ?_, ?_⟩ <;>
    decide

noncomputable def avBoost1 : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![2, 0; 0, (2 : ℂ)⁻¹], by simp [Matrix.det_fin_two]⟩
noncomputable def avBoost1Inv : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![(2 : ℂ)⁻¹, 0; 0, 2], by simp [Matrix.det_fin_two]⟩
noncomputable def avBoost2 : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![(5 : ℂ) / 4, 3 / 4; 3 / 4, 5 / 4], by simp [Matrix.det_fin_two]; norm_num⟩
noncomputable def avBoost2Inv : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![(5 : ℂ) / 4, -(3 / 4); -(3 / 4), 5 / 4], by simp [Matrix.det_fin_two]; norm_num⟩

/-- Origin-anchored `SL₂(ℂ)` edge-boost witness (`B_{0←1} = avBoost1⁻¹`, `B_{2←1} = avBoost2`). -/
noncomputable def avWitnessSL2 (i j : Fin 4) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  if i = 0 ∧ j = 1 then avBoost1⁻¹
  else if i = 1 ∧ j = 0 then avBoost1
  else if i = 1 ∧ j = 2 then avBoost2⁻¹
  else if i = 2 ∧ j = 1 then avBoost2
  else 1

/--
**Proved:** Explicit `H₀ = I` (`B_{0←1} = B₁⁻¹`) `SL₂(ℂ)` specialisation recovering
`Hol_{012} * (B₁⁻¹ * Hol_{132} * B₁) * Hol_{031} * Hol_{023} = 1`, together with three
non-commuting negative controls: wrong conjugation, omitted conjugation, and transposed cyclic
order all yield `≠ 1`.

**Intuition:** Confirms both the transport direction and the cyclic face ordering are essential.
-/
@[unconditional]
theorem sl2c_origin_bianchi_and_negative_controls :
    (∀ (B : Fin 4 → Fin 4 → Matrix.SpecialLinearGroup (Fin 2) ℂ)
        (B1 : Matrix.SpecialLinearGroup (Fin 2) ℂ),
      (∀ a b, B b a = (B a b)⁻¹) → B 0 1 = B1⁻¹ →
      faceHol B 0 1 2 * (B1⁻¹ * faceHol B 1 3 2 * B1) *
        faceHol B 0 3 1 * faceHol B 0 2 3 = 1) ∧
    (faceHol avWitnessSL2 0 1 2 * (avBoost1⁻¹ * faceHol avWitnessSL2 1 3 2 * avBoost1) *
      faceHol avWitnessSL2 0 3 1 * faceHol avWitnessSL2 0 2 3 = 1) ∧
    (faceHol avWitnessSL2 0 1 2 * (avBoost1 * faceHol avWitnessSL2 1 3 2 * avBoost1⁻¹) *
      faceHol avWitnessSL2 0 3 1 * faceHol avWitnessSL2 0 2 3 ≠ 1) ∧
    (faceHol avWitnessSL2 0 1 2 * faceHol avWitnessSL2 1 3 2 *
      faceHol avWitnessSL2 0 3 1 * faceHol avWitnessSL2 0 2 3 ≠ 1) ∧
    (faceHol avWitnessSL2 0 1 2 * faceHol avWitnessSL2 0 2 3 *
      faceHol avWitnessSL2 0 3 1 * (avBoost1⁻¹ * faceHol avWitnessSL2 1 3 2 * avBoost1) ≠ 1) := by
  have horig : ∀ (B : Fin 4 → Fin 4 → Matrix.SpecialLinearGroup (Fin 2) ℂ)
      (B1 : Matrix.SpecialLinearGroup (Fin 2) ℂ),
      (∀ a b, B b a = (B a b)⁻¹) → B 0 1 = B1⁻¹ →
      faceHol B 0 1 2 * (B1⁻¹ * faceHol B 1 3 2 * B1) *
        faceHol B 0 3 1 * faceHol B 0 2 3 = 1 :=
    fun B B1 hinv h01 => by simpa [h01] using kn_tetrahedron_bianchi B hinv 0 1 2 3
  have hb1 : avBoost1⁻¹ = avBoost1Inv := inv_eq_of_mul_eq_one_right <| Subtype.ext <| by
    ext i j; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
      Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [avBoost1, avBoost1Inv]
  have hb2 : avBoost2⁻¹ = avBoost2Inv := inv_eq_of_mul_eq_one_right <| Subtype.ext <| by
    ext i j; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
      Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [avBoost2, avBoost2Inv] <;> norm_num
  have hinv : ∀ a b, avWitnessSL2 b a = (avWitnessSL2 a b)⁻¹ :=
    fun a b => by fin_cases a <;> fin_cases b <;> simp [avWitnessSL2]
  have hwrong : faceHol avWitnessSL2 0 1 2 * (avBoost1 * faceHol avWitnessSL2 1 3 2 * avBoost1⁻¹) *
      faceHol avWitnessSL2 0 3 1 * faceHol avWitnessSL2 0 2 3 ≠ 1 := fun heq => by
    have hsim : faceHol avWitnessSL2 0 1 2 * (avBoost1 * faceHol avWitnessSL2 1 3 2 * avBoost1⁻¹) *
        faceHol avWitnessSL2 0 3 1 * faceHol avWitnessSL2 0 2 3 =
        avBoost2 * (avBoost1 * (avBoost1 * (avBoost2Inv * (avBoost1Inv * avBoost1Inv)))) := by
      simp [faceHol, avWitnessSL2, hb1, hb2, mul_assoc]
    rw [hsim] at heq
    have h01 := congr_arg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ => g.1 0 1) heq
    change (avBoost2.1 * (avBoost1.1 * (avBoost1.1 *
      (avBoost2Inv.1 * (avBoost1Inv.1 * avBoost1Inv.1))))) 0 1 = 0 at h01
    simp only [avBoost1, avBoost1Inv, avBoost2, avBoost2Inv, Matrix.mul_apply,
      Fin.sum_univ_two] at h01; norm_num at h01
  have hdrop : faceHol avWitnessSL2 0 1 2 * faceHol avWitnessSL2 1 3 2 *
      faceHol avWitnessSL2 0 3 1 * faceHol avWitnessSL2 0 2 3 ≠ 1 := fun heq => by
    have hsim : faceHol avWitnessSL2 0 1 2 * faceHol avWitnessSL2 1 3 2 *
        faceHol avWitnessSL2 0 3 1 * faceHol avWitnessSL2 0 2 3 =
        avBoost2 * (avBoost1 * (avBoost2Inv * avBoost1Inv)) := by
      simp [faceHol, avWitnessSL2, hb1, hb2, mul_assoc]
    rw [hsim] at heq
    have h01 := congr_arg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ => g.1 0 1) heq
    change (avBoost2.1 * (avBoost1.1 * (avBoost2Inv.1 * avBoost1Inv.1))) 0 1 = 0 at h01
    simp only [avBoost1, avBoost1Inv, avBoost2, avBoost2Inv, Matrix.mul_apply,
      Fin.sum_univ_two] at h01; norm_num at h01
  have hord : faceHol avWitnessSL2 0 1 2 * faceHol avWitnessSL2 0 2 3 *
      faceHol avWitnessSL2 0 3 1 * (avBoost1⁻¹ * faceHol avWitnessSL2 1 3 2 * avBoost1) ≠ 1 :=
    fun heq => by
      have hsim : faceHol avWitnessSL2 0 1 2 * faceHol avWitnessSL2 0 2 3 *
          faceHol avWitnessSL2 0 3 1 * (avBoost1⁻¹ * faceHol avWitnessSL2 1 3 2 * avBoost1) =
          avBoost2 * (avBoost1 * (avBoost1Inv * (avBoost1Inv * (avBoost2Inv * avBoost1)))) := by
        simp [faceHol, avWitnessSL2, hb1, hb2, mul_assoc]
      rw [hsim] at heq
      have h01 := congr_arg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ => g.1 0 1) heq
      change (avBoost2.1 * (avBoost1.1 * (avBoost1Inv.1 *
        (avBoost1Inv.1 * (avBoost2Inv.1 * avBoost1.1))))) 0 1 = 0 at h01
      simp only [avBoost1, avBoost1Inv, avBoost2, avBoost2Inv, Matrix.mul_apply,
        Fin.sum_univ_two] at h01; norm_num at h01
  exact ⟨horig, horig avWitnessSL2 avBoost1 hinv (by simp [avWitnessSL2]), hwrong, hdrop, hord⟩

/-!
## Section 4: Headline Conjunction
-/

/--
**Proved:** Unconditional (`𝒱 = ∅`) headline conjunction uniting exact `n`-observer
Cauchy–Blaschke determinants (`det S_n`, `det Ŝ_n`, Möbius cocycle vs. invariance, outside-disk
control), the all-`g` `(2g+1)`-observer symplectic homology lattice vs. even-`2g` radical,
`Sp_{2g}(ℤ)` transvections, the order-`p^(2g+1)` Heisenberg–Weyl relation over `ℂ`, and the
all-`n` `K_n` non-abelian tetrahedral Bianchi cocycle with its `SL₂(ℂ)` negative control.

**Intuition:** Packages the Lean-verified unconditional core of all three towers into one theorem.
-/
@[unconditional]
theorem n_observer_cauchy_blaschke_covolume_headline :
    ((∀ {n : ℕ} (a : Fin n → ℂ), (∀ i, ‖a i‖ < 1) →
        (szegoMatrix a).det =
          (∏ i : Fin n, (((1 - ‖a i‖ ^ 2)⁻¹ : ℝ) : ℂ)) * (blaschkeProd a : ℂ) ∧
        (szegoNormMatrix a).det = (blaschkeProd a : ℂ)) ∧
      (∀ {n : ℕ} (a : Fin n → ℂ) (w : ℂ), (∀ i, ‖a i‖ < 1) → ‖w‖ < 1 →
        (szegoMatrix (mobiusPhi w ∘ a)).det =
          (szegoMatrix a).det *
            ∏ i : Fin n, (((‖1 - star w * a i‖ ^ 2 / (1 - ‖w‖ ^ 2) : ℝ) : ℂ)) ∧
        (szegoNormMatrix (mobiusPhi w ∘ a)).det = (szegoNormMatrix a).det) ∧
      ((szegoMatrix ![⟨6 / 5, 1 / 5⟩]).det = (-25 / 12 : ℂ))) ∧
    ((∀ g : ℕ, ∀ u : EvenWeightSub (2 * g + 1),
        (∀ v : EvenWeightSub (2 * g + 1), omegaF2 u v = 0) → u.1 = 0) ∧
      (∀ g : ℕ, 1 ≤ g → ∃ u : EvenWeightSub (2 * g), u.1 ≠ 0 ∧
        ∀ v : EvenWeightSub (2 * g), omegaF2 u v = 0) ∧
      (∀ g : ℕ, ∀ v x y : Fin (2 * g) → ℤ,
        omegaZ g (sympTransvection g v x) (sympTransvection g v y) = omegaZ g x y) ∧
      (∀ p g : ℕ, ∀ [NeZero p], ∀ ζ : ℂ, ζ ^ p = 1 →
        Fintype.card (HeisGroup p g) = p ^ (2 * g + 1) ∧
        (∀ (a b : Fin g → ZMod p) (ψ : (Fin g → ZMod p) → ℂ) (x : Fin g → ZMod p),
          shiftOp a (clockOp ζ b ψ) x =
            ζ ^ (∑ i : Fin g, a i * b i).val * clockOp ζ b (shiftOp a ψ) x))) ∧
    ((∀ {G : Type*} [Group G] {n : ℕ} (B : Fin n → Fin n → G),
        (∀ a b, B b a = (B a b)⁻¹) → ∀ i j k l : Fin n,
        faceHol B i j k * (B i j * faceHol B j l k * (B i j)⁻¹) *
          faceHol B i l j * faceHol B i k l = 1) ∧
      (faceHol avWitnessSL2 0 1 2 * (avBoost1 * faceHol avWitnessSL2 1 3 2 * avBoost1⁻¹) *
        faceHol avWitnessSL2 0 3 1 * faceHol avWitnessSL2 0 2 3 ≠ 1)) :=
  ⟨⟨fun a ha => ⟨det_szegoMatrix a ha, det_szegoNormMatrix a ha⟩,
    fun a w ha hw => det_szego_mobius_cocycle_and_invariance a w ha hw,
    outside_disk_negative_control.2.2.1⟩,
    ⟨evenWeightSub_odd_nondeg_vs_even_radical.2.1,
     evenWeightSub_odd_nondeg_vs_even_radical.2.2,
     fun g v x y => (sp_transvection_preserves_omegaZ g v x y).2.2.1,
     fun p g _ ζ hζ =>
       ⟨(heisenberg_weyl_card_and_commutator p g ζ hζ).1,
        (heisenberg_weyl_card_and_commutator p g ζ hζ).2.1⟩⟩,
    ⟨fun B hinv i j k l => kn_tetrahedron_bianchi B hinv i j k l,
     sl2c_origin_bianchi_and_negative_controls.2.2.1⟩⟩

end UniversalRelativityCert.Physics.NObserverCauchyBlaschkeCovolume
