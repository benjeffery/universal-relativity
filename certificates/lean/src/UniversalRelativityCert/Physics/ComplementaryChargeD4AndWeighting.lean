import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Physics.E8LatticeCore

/-!
# Complementary Arithmetic Charge, 16-Cell Orbit, `D₄^inv ⊕ D₄^rel ⊂ E₈` & Weighting Obstruction

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the complementary arithmetic
charge construction, complete 3-exchange projector `Ω = W₀ W₁ W₅ = 2 P_ex - I`, 8-point 16-cell
orbit `𝒪 = G_ex · q₃`, orthogonal sublattice `D₄^inv ⊕ D₄^rel ⊂ E₈`, and the universal
arithmetic weighting obstruction:
1. **5 Position Weights & Complementary Endpoint Comparisons:**
   Defines `B₀..B₃`, `c₁`, `c₂`, `r_C`, `r_A`, `sixY_B_2x`, `blVec = 3(B - L)`, and the 5 rational
   position weights `u : Fin 5 → (Fin 8 → ℚ)` in `2×`-scaled `E₈` (`⟨u, v⟩ = (∑ i, u i * v i)/4`).
   Verifies `u k - u (k+1) = B k`, `∑ u k = 0`, `⟨u i, u j⟩ = δ_{ij} - 1/5`, equal-weight colour
   centre `c = (u₀ + u₂ + u₃)/3`, endpoints `q₃ = u₁ - c` and `q₁₁ = u₄ - c` orthogonal to
   `c₁, c₂` with squared norm `4/3`, and `sixY_B_2x = 5(u₁ + u₄) = 3(q₃ + q₁₁)`.
2. **Complete 3-Exchange `Ω = W₀ W₁ W₅ = 2 P_ex - I`, Electric Charge & `z = -1` Census:**
   Constructs the 3 colour-preserving orthogonal exchange pairs `(x_k, y_k)` and their rational
   double reflections `W_k = s_{y_k} s_{x_k} ∈ SO(8, ℚ)` fixing `c₁, c₂`. Proves involutivity,
   pairwise commutativity, orthogonality (`W_k W_kᵀ = I`), determinant `1` (via explicit integer
   eigenbases), projector laws for `P_ex = (1/8) ∑ g` (`P_ex² = P_ex`, `P_exᵀ = P_ex`,
   `tr(P_ex) = 4`), `Ω = 2 P_ex - I`, `Ω² = I`, `Q_em = q₃ + Ω q₃`, `Q'_em = q₁₁ + Ω q₁₁`,
   `Q_em + Q'_em = (1/3) blVec`, `Q_em - Q'_em = r_A + r_C`, `sixY_B_2x + Ω(sixY_B_2x) = blVec`,
   the orthogonal norm split `⟨Q_em/2, Q_em/2⟩ = 1/3`, `⟨q₃ - Q_em/2, q₃ - Q_em/2⟩ = 1`,
   `⟨Q_em/2, q₃ - Q_em/2⟩ = 0`, `⟨Q_em, Q_em⟩ = 4/3`, `⟨Y_PS, Y_PS⟩ = 5/6`, and the exact
   `3 ⟨Q_em, r⟩` charge census `(8, 24, 24, 16, 24, 24, 8)` across all `128` `z = -1` roots of `E₈`.
3. **8-Point 16-Cell Orbit `𝒪 = G_ex · q₃` & `D₄^inv ⊕ D₄^rel ⊂ E₈`:**
   Enumerates the 8 distinct points `orb8 : Fin 8 → (Fin 8 → ℚ)` of `G_ex · q₃`, proves the
   unordered pair squared-distance histogram is `{2: 24, 4: 4}`, proves all 4 antipodal pairs sum to
   `Q_em`, and proves the centred vertices `orb8 i - Q_em/2` form 4 mutually orthogonal opposite
   pairs of squared norm `1`. Exhibits the exact `24`-root systems `d4RelRoots` and `d4InvRoots`
   inside `Φ(E₈)` with Bourbaki `D₄` simple roots (`det = 4`), proving `d4RelRoots` coincides with
   the `24` squared-distance-`2` edge differences of `orb8` with `Ω = -1`, `d4InvRoots` coincides
   with all `24` `G_ex`-fixed roots across all `240` roots of `E₈` (containing `c₁, c₂`), and all
   `24 × 24 = 576` inner products between `d4RelRoots` and `d4InvRoots` vanish identically.
4. **Arithmetic Weighting Obstruction:**
   Proves universally over all `w₀, w₂, w₃ ∈ ℚ` with `w₀ + w₂ + w₃ = 1` that
   `q_w - q₃ = -(w₀ - 1/3)(c₁ + c₂) - (w₂ - 1/3) c₂` is `Ω`-invariant,
   `Q_w = Q_em + 2(q_w - q₃)`, `⟨Q_w, c₁⟩ = 2(w₂ - w₀)`, `⟨Q_w, c₂⟩ = 2(w₃ - w₂)`, and hence
   `⟨Q_w, c₁⟩ = 0 ∧ ⟨Q_w, c₂⟩ = 0 ↔ w₀ = 1/3 ∧ w₂ = 1/3 ∧ w₃ = 1/3`.

**Intuition:** Shows that averaging the colour-preserving 3-exchange involution `Ω` converts the
equal-weight weak endpoint comparisons `(q₃, q₁₁)` into the complementary electric-charge pair
`(Q_em, Q'_em)` with exact `D₄^inv ⊕ D₄^rel` cross-polytope geometry, while proving that any
unequal arithmetic weighting of the three colour positions breaks colour orthogonality.

* **Scope:** All proofs operate on the `240`-root `2×`-scaled `E₈` lattice model in
  `Fin 8 → ℤ`, rational `8 × 8` orthogonal matrices, and exact inner products over `ℤ`/`ℚ`.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations (`[propext, Classical.choice, Quot.sound]`). Interpreting
  `Q_em`, `Q'_em`, `Y_PS`, `blVec`, the 16-cell orbit, and equal-weight colour averaging as
  physical electric charge and electroweak structure remains prospective and requires derivation
  from the founding datum.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Physics.ComplementaryChargeD4AndWeighting

open scoped BigOperators Matrix

/-! ## Section 1: `E₈` Base Model, 5 Position Weights & Complementary Endpoint Comparisons -/

export UniversalRelativityCert.Physics.E8LatticeCore (ip4)

/-- Standard rational dot product on `Fin 8 → ℚ` (equals `4 * ⟨·, ·⟩` in `2×`-scaled `E₈`). -/
def ip4q (u v : Fin 8 → ℚ) : ℚ := ∑ i : Fin 8, u i * v i

/-- Normalized rational `E₈` inner product `⟨u, v⟩ = ip4q u v / 4`. -/
def ipE8 (u v : Fin 8 → ℚ) : ℚ := ip4q u v / 4

/-- Cast an integer `Fin 8` vector to `ℚ`. -/
def toQ (v : Fin 8 → ℤ) : Fin 8 → ℚ := fun i => (v i : ℚ)

export UniversalRelativityCert.Physics.E8LatticeCore
  (D8Idx HalfIdx E8RootIdx d8Vec2 halfVec2 rootVec2 isE8Root2 signOf B)

/-- First `A₂` colour simple root `c₁ = B 0 + B 1`. -/
def c1 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, -2, 0, -2]

/-- Second `A₂` colour simple root `c₂ = B 2`. -/
def c2 : Fin 8 → ℤ := ![0, 0, 0, 0, -2, 2, 0, 0]

export UniversalRelativityCert.Physics.E8LatticeCore (rC rA)

/-- Unscaled `A₄(B)` hypercharge vector `6 Y_B` in `2×`-scaled coordinates. -/
def sixYB2 : Fin 8 → ℚ := ![0, 0, 0, 6, -4, -4, 6, 4]

/-- Unscaled `3(B - L)` vector in `2×`-scaled coordinates. -/
def blVec : Fin 8 → ℚ := ![-3, 3, -3, 3, 1, 1, 3, -1]

/-- Exact `z = -1` predicate using the top-level `rA` and `rC`. -/
def zNeg (α : E8RootIdx) : Prop := signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = -1

instance : DecidablePred zNeg := fun α =>
  inferInstanceAs (Decidable (signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = -1))

/-- The `5` position weights `u₀..u₄` of `A₄(B)` in `2×`-scaled `E₈` coordinates. -/
def u : Fin 5 → (Fin 8 → ℚ)
  | 0 => ![0, 0, 0, -2 / 5, -2 / 5, -2 / 5, -2 / 5, -8 / 5]
  | 1 => ![0, 0, 0, -2 / 5, -2 / 5, -2 / 5,  8 / 5,  2 / 5]
  | 2 => ![0, 0, 0, -2 / 5, -2 / 5,  8 / 5, -2 / 5,  2 / 5]
  | 3 => ![0, 0, 0, -2 / 5,  8 / 5, -2 / 5, -2 / 5,  2 / 5]
  | 4 => ![0, 0, 0,  8 / 5, -2 / 5, -2 / 5, -2 / 5,  2 / 5]

/-- Equal-weight colour centre `c = (u₀ + u₂ + u₃) / 3`. -/
def center : Fin 8 → ℚ := (1 / 3 : ℚ) • (u 0 + u 2 + u 3)

/-- First complementary endpoint comparison `q₃ = u₁ - center`. -/
def q3 : Fin 8 → ℚ := u 1 - center

/-- Second complementary endpoint comparison `q₁₁ = u₄ - center`. -/
def q11 : Fin 8 → ℚ := u 4 - center

/-- Expected closed-form vector for `q₃`. -/
def q3Exp : Fin 8 → ℚ := ![0, 0, 0, 0, -2 / 3, -2 / 3, 2, 2 / 3]

/-- Expected closed-form vector for `q₁₁`. -/
def q11Exp : Fin 8 → ℚ := ![0, 0, 0, 2, -2 / 3, -2 / 3, 0, 2 / 3]

/--
**Proved:** The `5` position weights `u : Fin 5 → (Fin 8 → ℚ)` satisfy `u k - u (k+1) = B k`,
`∑ k, u k = 0`, and `ipE8 (u i) (u j) = (if i = j then 1 else 0) - 1/5`. The equal-weight
comparisons satisfy `q₃ = q3Exp`, `q₁₁ = q11Exp`, both are orthogonal to `c₁, c₂` with squared
norm `4/3`, and `sixYB2 = 5 • (u 1 + u 4) = 3 • (q₃ + q₁₁)`.

**Intuition:** Expresses the `A₄(B)` weak-hypercharge direction canonically as the sum of two
colour-orthogonal endpoint comparisons relative to the equal-weight colour barycentre.
-/
@[unconditional]
theorem position_weights_and_endpoints :
    (∀ k : Fin 4, u k.castSucc - u k.succ = toQ (B k)) ∧
    (∑ k : Fin 5, u k) = 0 ∧
    (∀ i j : Fin 5, ipE8 (u i) (u j) = (if i = j then 1 else 0) - 1 / 5) ∧
    q3 = q3Exp ∧
    q11 = q11Exp ∧
    ipE8 q3 (toQ c1) = 0 ∧ ipE8 q3 (toQ c2) = 0 ∧
    ipE8 q11 (toQ c1) = 0 ∧ ipE8 q11 (toQ c2) = 0 ∧
    ipE8 q3 q3 = 4 / 3 ∧ ipE8 q11 q11 = 4 / 3 ∧
    sixYB2 = (5 : ℚ) • (u 1 + u 4) ∧
    sixYB2 = (3 : ℚ) • (q3 + q11) := by
  have hq3 : q3 = q3Exp := by
    funext i; fin_cases i <;> simp [q3, center, u, q3Exp] <;> norm_num
  have hq11 : q11 = q11Exp := by
    funext i; fin_cases i <;> simp [q11, center, u, q11Exp] <;> norm_num
  refine ⟨?_, ?_, ?_, hq3, hq11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; funext i; fin_cases k <;> fin_cases i <;> simp [u, toQ, B] <;> norm_num
  · funext i; fin_cases i <;> simp [Fin.sum_univ_five, u] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ipE8, ip4q, Fin.sum_univ_eight, u] <;> norm_num
  · rw [hq3]; simp [ipE8, ip4q, Fin.sum_univ_eight, q3Exp, toQ, c1]; norm_num
  · rw [hq3]; simp [ipE8, ip4q, Fin.sum_univ_eight, q3Exp, toQ, c2]
  · rw [hq11]; simp [ipE8, ip4q, Fin.sum_univ_eight, q11Exp, toQ, c1]; norm_num
  · rw [hq11]; simp [ipE8, ip4q, Fin.sum_univ_eight, q11Exp, toQ, c2]
  · rw [hq3]; simp [ipE8, ip4q, Fin.sum_univ_eight, q3Exp]; norm_num
  · rw [hq11]; simp [ipE8, ip4q, Fin.sum_univ_eight, q11Exp]; norm_num
  · funext i; fin_cases i <;> simp [sixYB2, u] <;> norm_num
  · rw [hq3, hq11]; funext i; fin_cases i <;> simp [sixYB2, q3Exp, q11Exp] <;> norm_num

/-! ## Section 2: Complete 3-Exchange `Ω = W₀ W₁ W₅ = 2 P_ex - I`, Electric Charge & `z = -1` Census -/

/-- The `3` colour-preserving orthogonal exchange root pairs (`Pairs 0, 1, 5`). -/
def exPairs : Fin 3 → (Fin 8 → ℤ) × (Fin 8 → ℤ)
  | 0 => (![-2, 0, 0, 0, 0, 0, -2, 0], ![1, 1, -1, 1, -1, -1, -1, 1])
  | 1 => (![-1, -1, -1, 1, -1, -1, -1, 1], ![0, 2, 0, 0, 0, 0, -2, 0])
  | 2 => (![-1, 1, 1, 1, -1, -1, -1, 1], ![0, 0, -2, 0, 0, 0, -2, 0])

export UniversalRelativityCert.Physics.E8LatticeCore (reflMat)

/-- Colour-preserving double reflection `W_k = s_{y_k} ∘ s_{x_k}` for `k ∈ {0, 1, 2}` (`Pairs 0, 1, 5`). -/
def Wmat (k : Fin 3) : Matrix (Fin 8) (Fin 8) ℚ :=
  reflMat (exPairs k).2 * reflMat (exPairs k).1

/-- Integer matrix `4 * Wmat k` for fast exact matrix proofs. -/
private def Wmat4 (k : Fin 3) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    (if i = j then 4 else 0) - (exPairs k).1 i * (exPairs k).1 j - (exPairs k).2 i * (exPairs k).2 j

private theorem Wmat_eq_quarter (k : Fin 3) :
    Wmat k = (1 / 4 : ℚ) • (Wmat4 k).map (Int.cast : ℤ → ℚ) := by
  have horth : ip4 (exPairs k).2 (exPairs k).1 = 0 := by fin_cases k <;> decide
  have hsum : ∑ m : Fin 8, ((exPairs k).2 m : ℚ) * ((exPairs k).1 m : ℚ) = 0 := by
    exact_mod_cast horth
  ext i j
  simp only [Wmat, Matrix.mul_apply, reflMat, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply,
    Wmat4, smul_eq_mul]
  have hexp : ∀ m : Fin 8,
      ((if i = m then (1 : ℚ) else 0) - ((exPairs k).2 i : ℚ) * ((exPairs k).2 m : ℚ) / 4) *
      ((if m = j then (1 : ℚ) else 0) - ((exPairs k).1 m : ℚ) * ((exPairs k).1 j : ℚ) / 4) =
      (if i = m then (if m = j then (1 : ℚ) else 0) else 0) -
      (if i = m then ((exPairs k).1 i : ℚ) * ((exPairs k).1 j : ℚ) / 4 else 0) -
      (if m = j then ((exPairs k).2 i : ℚ) * ((exPairs k).2 j : ℚ) / 4 else 0) +
      (((exPairs k).2 i : ℚ) * ((exPairs k).1 j : ℚ) / 16) *
        (((exPairs k).2 m : ℚ) * ((exPairs k).1 m : ℚ)) := by
    intro m
    by_cases him : i = m <;> by_cases hmj : m = j
    · subst him; subst hmj; simp; ring
    · subst him; simp [hmj]; ring
    · subst hmj; simp [him]; ring
    · simp [him, hmj]; ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, hsum]
  by_cases h : i = j <;> simp [h] <;> ring

private theorem mat_map_int_mul (A B : Matrix (Fin 8) (Fin 8) ℤ) :
    (A.map (Int.cast : ℤ → ℚ)) * (B.map (Int.cast : ℤ → ℚ)) =
    (A * B).map (Int.cast : ℤ → ℚ) := by
  ext i j; simp [Matrix.mul_apply]

/-- Explicit integer eigenbasis matrix diagonalizing `Wmat k` with eigenvalues `(-1,-1,1,1,1,1,1,1)`. -/
private def eigP : Fin 3 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 => !![-2,  1,  0,  0,  0,  0, -1,  0;
             0,  1,  1, -1,  1,  1,  2, -1;
             0, -1,  1,  0,  0,  0,  0,  0;
             0,  1,  0,  1,  0,  0,  0,  0;
             0, -1,  0,  0,  1,  0,  0,  0;
             0, -1,  0,  0,  0,  1,  0,  0;
            -2, -1,  0,  0,  0,  0,  1,  0;
             0,  1,  0,  0,  0,  0,  0,  1]
  | 1 => !![-1,  0, -1,  1, -1, -1, -2,  1;
            -1,  2,  0,  0,  0,  0,  1,  0;
            -1,  0,  1,  0,  0,  0,  0,  0;
             1,  0,  0,  1,  0,  0,  0,  0;
            -1,  0,  0,  0,  1,  0,  0,  0;
            -1,  0,  0,  0,  0,  1,  0,  0;
            -1, -2,  0,  0,  0,  0,  1,  0;
             1,  0,  0,  0,  0,  0,  0,  1]
  | 2 => !![-1,  0,  1,  1, -1, -1, -2,  1;
             1,  0,  1,  0,  0,  0,  0,  0;
             1, -2,  0,  0,  0,  0, -1,  0;
             1,  0,  0,  1,  0,  0,  0,  0;
            -1,  0,  0,  0,  1,  0,  0,  0;
            -1,  0,  0,  0,  0,  1,  0,  0;
            -1, -2,  0,  0,  0,  0,  1,  0;
             1,  0,  0,  0,  0,  0,  0,  1]

/-- Integer matrix `8 * (eigP k)⁻¹` for certifying `det (eigP k) ≠ 0` without `8!`. -/
private def eigQ8 : Fin 3 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 => !![-2,  0,  0,  0,  0,  0, -2,  0;
             1,  1, -1,  1, -1, -1, -1,  1;
             1,  1,  7,  1, -1, -1, -1,  1;
            -1, -1,  1,  7,  1,  1,  1, -1;
             1,  1, -1,  1,  7, -1, -1,  1;
             1,  1, -1,  1, -1,  7, -1,  1;
            -3,  1, -1,  1, -1, -1,  3,  1;
            -1, -1,  1, -1,  1,  1,  1,  7]
  | 1 => !![-1, -1, -1,  1, -1, -1, -1,  1;
             0,  2,  0,  0,  0,  0, -2,  0;
            -1, -1,  7,  1, -1, -1, -1,  1;
             1,  1,  1,  7,  1,  1,  1, -1;
            -1, -1, -1,  1,  7, -1, -1,  1;
            -1, -1, -1,  1, -1,  7, -1,  1;
            -1,  3, -1,  1, -1, -1,  3,  1;
             1,  1,  1, -1,  1,  1,  1,  7]
  | 2 => !![-1,  1,  1,  1, -1, -1, -1,  1;
             0,  0, -2,  0,  0,  0, -2,  0;
             1,  7, -1, -1,  1,  1,  1, -1;
             1, -1, -1,  7,  1,  1,  1, -1;
            -1,  1,  1,  1,  7, -1, -1,  1;
            -1,  1,  1,  1, -1,  7, -1,  1;
            -1,  1, -3,  1, -1, -1,  3,  1;
             1, -1, -1, -1,  1,  1,  1,  7]

private theorem Wmat_det_eq_one (k : Fin 3) : (Wmat k).det = 1 := by
  let Dq : Matrix (Fin 8) (Fin 8) ℚ := Matrix.diagonal ![-1, -1, 1, 1, 1, 1, 1, 1]
  let Dz : Matrix (Fin 8) (Fin 8) ℤ := Matrix.diagonal ![-4, -4, 4, 4, 4, 4, 4, 4]
  let Pq : Matrix (Fin 8) (Fin 8) ℚ := (eigP k).map (Int.cast : ℤ → ℚ)
  let Qq : Matrix (Fin 8) (Fin 8) ℚ := (eigQ8 k).map (Int.cast : ℤ → ℚ)
  have hPQ : eigP k * eigQ8 k = (8 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
    ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  have hPdet_ne : Pq.det ≠ 0 := by
    have hmul : (Pq * Qq).det = ((8 : ℤ) ^ 8 : ℚ) := by
      change (((eigP k).map (Int.cast : ℤ → ℚ)) * ((eigQ8 k).map (Int.cast : ℤ → ℚ))).det = _
      rw [mat_map_int_mul, hPQ]
      have hsc : ((8 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)).map (Int.cast : ℤ → ℚ) =
          (8 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases h : i = j <;> simp [h]
      rw [hsc, Matrix.det_smul, Matrix.det_one]
      norm_num
    rw [Matrix.det_mul] at hmul
    intro h0; rw [h0, zero_mul] at hmul; norm_num at hmul
  have hdiagZ : Wmat4 k * eigP k = eigP k * Dz := by
    ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  have hdiagQ : Wmat k * Pq = Pq * Dq := by
    rw [Wmat_eq_quarter k, Matrix.smul_mul]
    change (1 / 4 : ℚ) • (((Wmat4 k).map (Int.cast : ℤ → ℚ)) * ((eigP k).map (Int.cast : ℤ → ℚ))) =
      ((eigP k).map (Int.cast : ℤ → ℚ)) * Dq
    rw [mat_map_int_mul, hdiagZ, ← mat_map_int_mul, ← Matrix.mul_smul]
    congr 1; ext i j
    simp only [Dz, Dq, Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; fin_cases i <;> norm_num
    · simp [h]
  have hdet_eq : (Wmat k).det * Pq.det = Pq.det * Dq.det := by
    rw [← Matrix.det_mul, hdiagQ, Matrix.det_mul]
  have hDdet : Dq.det = 1 := by
    simp [Dq, Matrix.det_diagonal, Fin.prod_univ_eight]
  rw [hDdet, mul_one] at hdet_eq
  exact mul_right_cancel₀ hPdet_ne (by simpa [one_mul] using hdet_eq)

/-- The `8` group words indexed by `b : Fin 3 → Bool` (`W₀^{b₀} W₁^{b₁} W₅^{b₂}`). -/
def gexWord (b : Fin 3 → Bool) : Matrix (Fin 8) (Fin 8) ℚ :=
  (if b 0 then Wmat 0 else 1) * (if b 1 then Wmat 1 else 1) * (if b 2 then Wmat 2 else 1)

private def gexWordZ (b : Fin 3 → Bool) : Matrix (Fin 8) (Fin 8) ℤ :=
  (if b 0 then Wmat4 0 else (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) *
  (if b 1 then Wmat4 1 else (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) *
  (if b 2 then Wmat4 2 else (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ))

private theorem gexWord_eq_scale (b : Fin 3 → Bool) :
    gexWord b = (1 / 64 : ℚ) • (gexWordZ b).map (Int.cast : ℤ → ℚ) := by
  have h1 : (1 : Matrix (Fin 8) (Fin 8) ℚ) =
      (1 / 4 : ℚ) • ((4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)).map (Int.cast : ℤ → ℚ) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h]
  have hf : ∀ (k : Fin 3) (c : Bool),
      (if c then Wmat k else 1) =
      (1 / 4 : ℚ) • (if c then Wmat4 k else (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)).map (Int.cast : ℤ → ℚ) := by
    intro k c; cases c
    · simpa using h1
    · simpa using Wmat_eq_quarter k
  simp only [gexWord, gexWordZ, hf 0, hf 1, hf 2, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mat_map_int_mul]
  norm_num

/-- Complete 3-exchange group average projector `P_ex = (1/8) ∑_{g ∈ G_ex} g`. -/
def Pex : Matrix (Fin 8) (Fin 8) ℚ :=
  (1 / 8 : ℚ) • ∑ b : Fin 3 → Bool, gexWord b

/-- Complete 3-exchange involution `Ω = W₀ W₁ W₅`. -/
def Omega : Matrix (Fin 8) (Fin 8) ℚ := Wmat 0 * Wmat 1 * Wmat 2

/-- Integer matrix `512 * Pex = (4I + Wmat4 0)(4I + Wmat4 1)(4I + Wmat4 2)` for fast proofs. -/
private def Pex512 : Matrix (Fin 8) (Fin 8) ℤ :=
  ((4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) + Wmat4 0) *
  ((4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) + Wmat4 1) *
  ((4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) + Wmat4 2)

private theorem Pex_eq_scale : Pex = (1 / 512 : ℚ) • Pex512.map (Int.cast : ℤ → ℚ) := by
  have hsum : (∑ b : Fin 3 → Bool, gexWordZ b) = Pex512 := by
    have hfac : ∀ (f : Fin 3 → Bool → Matrix (Fin 8) (Fin 8) ℤ),
        (∑ b : Fin 3 → Bool, f 0 (b 0) * f 1 (b 1) * f 2 (b 2)) =
        (f 0 false + f 0 true) * (f 1 false + f 1 true) * (f 2 false + f 2 true) := by
      intro f
      let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
        { toFun := fun t i => match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
          invFun := fun b => (b 0, b 1, b 2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun b => by funext i; fin_cases i <;> rfl }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
      simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
      noncomm_ring
    simpa only [gexWordZ, Pex512, ↓reduceIte, Bool.false_eq_true] using
      hfac (fun k c => if c then Wmat4 k else (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ))
  have hsumQ : (∑ b : Fin 3 → Bool, gexWord b) = (1 / 64 : ℚ) • Pex512.map (Int.cast : ℤ → ℚ) := by
    simp_rw [gexWord_eq_scale, ← Finset.smul_sum]
    congr 1; ext i j
    simp [Matrix.sum_apply, ← hsum]
  rw [Pex, hsumQ, smul_smul]; norm_num

/-- Explicit integer matrix `2 * Omega` for instantaneous exact proofs. -/
private def Omega2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1,  1,  0,  0,  0, -1,  0;
     -1, -1, -1,  0,  0,  0,  1,  0;
      1, -1, -1,  0,  0,  0, -1,  0;
      0,  0,  0,  1,  1,  1,  0, -1;
      0,  0,  0,  1,  1, -1,  0,  1;
      0,  0,  0,  1, -1,  1,  0,  1;
     -1,  1, -1,  0,  0,  0, -1,  0;
      0,  0,  0, -1,  1,  1,  0,  1]

private theorem Omega_eq_scale :
    Omega = (1 / 2 : ℚ) • Omega2.map (Int.cast : ℤ → ℚ) := by
  have hz : Wmat4 0 * Wmat4 1 * Wmat4 2 = (32 : ℤ) • Omega2 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hraw : Omega = (1 / 64 : ℚ) • (Wmat4 0 * Wmat4 1 * Wmat4 2).map (Int.cast : ℤ → ℚ) := by
    simp only [Omega, Wmat_eq_quarter, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mat_map_int_mul]
    norm_num
  rw [hraw, hz]; ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  ring

/-- Complementary electric-charge vector `Q_em = ![-1, 1, -1, -1, -1/3, -1/3, 1, 1/3]`. -/
def Qem : Fin 8 → ℚ := ![-1, 1, -1, -1, -1 / 3, -1 / 3, 1, 1 / 3]

/-- Complementary partner charge vector `Q'_em = ![0, 0, 0, 2, 2/3, 2/3, 0, -2/3]`. -/
def QemPrime : Fin 8 → ℚ := ![0, 0, 0, 2, 2 / 3, 2 / 3, 0, -2 / 3]

/-- Integer vector `3 * Qem` used for exact integer pairing on `E₈` roots. -/
def threeQem : Fin 8 → ℤ := ![-3, 3, -3, -3, -1, -1, 3, 1]

/-- Pati-Salam hypercharge vector `Y_PS = (1/2) r_A + (1/6) blVec`. -/
def YPS : Fin 8 → ℚ := (1 / 2 : ℚ) • toQ rA + (1 / 6 : ℚ) • blVec

/--
**Proved:** The three double reflections `W₀, W₁, W₅` are commuting orthogonal involutions in
`SO(8, ℚ)` fixing `c₁` and `c₂`. The average projector satisfies `P_ex² = P_ex`, `P_exᵀ = P_ex`,
`tr(P_ex) = 4`, `Ω = 2 P_ex - I`, and `Ω² = I`. The charge vectors satisfy
`q₃ + Ω q₃ = Q_em`, `q₁₁ + Ω q₁₁ = Q'_em`, `Q_em + Q'_em = (1/3) blVec`,
`Q_em - Q'_em = r_A + r_C`, `sixYB2 + Ω sixYB2 = blVec`, the orthogonal norm split
`⟨Q_em/2, Q_em/2⟩ = 1/3`, `⟨q₃ - Q_em/2, q₃ - Q_em/2⟩ = 1`, `⟨Q_em/2, q₃ - Q_em/2⟩ = 0`,
`⟨Q_em, Q_em⟩ = 4/3`, and `⟨Y_PS, Y_PS⟩ = 5/6`.

**Intuition:** Shows that the complete 3-exchange involution `Ω = 2 P_ex - I` splits the `8`-dim
Cartan space into two orthogonal `4`-dim eigenspaces and projects `(q₃, q₁₁)` onto `(Q_em, Q'_em)`.
-/
@[unconditional]
theorem exchange_omega_projector_and_charges :
    (∀ k : Fin 3, Wmat k * Wmat k = 1) ∧
    (∀ j k : Fin 3, Wmat j * Wmat k = Wmat k * Wmat j) ∧
    (∀ k : Fin 3, Wmat k * (Wmat k)ᵀ = 1) ∧
    (∀ k : Fin 3, (Wmat k).det = 1) ∧
    (∀ k : Fin 3, (Wmat k).mulVec (toQ c1) = toQ c1 ∧ (Wmat k).mulVec (toQ c2) = toQ c2) ∧
    Pex * Pex = Pex ∧
    Pexᵀ = Pex ∧
    Pex.trace = 4 ∧
    Omega = (2 : ℚ) • Pex - 1 ∧
    Omega * Omega = 1 ∧
    q3 + Omega.mulVec q3 = Qem ∧
    q11 + Omega.mulVec q11 = QemPrime ∧
    Qem + QemPrime = (1 / 3 : ℚ) • blVec ∧
    Qem - QemPrime = toQ rA + toQ rC ∧
    sixYB2 + Omega.mulVec sixYB2 = blVec ∧
    ipE8 ((1 / 2 : ℚ) • Qem) ((1 / 2 : ℚ) • Qem) = 1 / 3 ∧
    ipE8 (q3 - (1 / 2 : ℚ) • Qem) (q3 - (1 / 2 : ℚ) • Qem) = 1 ∧
    ipE8 ((1 / 2 : ℚ) • Qem) (q3 - (1 / 2 : ℚ) • Qem) = 0 ∧
    ipE8 Qem Qem = 4 / 3 ∧
    ipE8 YPS YPS = 5 / 6 := by
  have hinv : ∀ k : Fin 3, Wmat k * Wmat k = 1 := by
    intro k
    rw [Wmat_eq_quarter k, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mat_map_int_mul]
    have hz : Wmat4 k * Wmat4 k = (16 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
      ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
    rw [hz]; ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h]; norm_num
  have hcomm : ∀ j k : Fin 3, Wmat j * Wmat k = Wmat k * Wmat j := by
    intro j k
    rw [Wmat_eq_quarter j, Wmat_eq_quarter k, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, mat_map_int_mul, mat_map_int_mul]
    have hz : Wmat4 j * Wmat4 k = Wmat4 k * Wmat4 j := by
      ext a b; fin_cases j <;> fin_cases k <;> fin_cases a <;> fin_cases b <;> decide
    rw [hz, smul_smul]
  have hsym : ∀ k : Fin 3, (Wmat k)ᵀ = Wmat k := by
    intro k; rw [Wmat_eq_quarter k, Matrix.transpose_smul]
    have hz : (Wmat4 k)ᵀ = Wmat4 k := by
      ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
    congr 1; ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    exact_mod_cast congrFun (congrFun hz i) j
  have horth : ∀ k : Fin 3, Wmat k * (Wmat k)ᵀ = 1 := fun k => by rw [hsym k, hinv k]
  have hfix : ∀ k : Fin 3,
      (Wmat k).mulVec (toQ c1) = toQ c1 ∧ (Wmat k).mulVec (toQ c2) = toQ c2 := by
    intro k; constructor
    · rw [Wmat_eq_quarter k, Matrix.smul_mulVec]
      have hz : (Wmat4 k).mulVec c1 = (4 : ℤ) • c1 := by
        funext i; fin_cases k <;> fin_cases i <;> decide
      funext i
      have hi : ((Wmat4 k).mulVec c1 i : ℚ) = (4 : ℚ) * (c1 i : ℚ) := by
        exact_mod_cast congrFun hz i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, toQ] at hi ⊢
      push_cast at hi ⊢; linarith
    · rw [Wmat_eq_quarter k, Matrix.smul_mulVec]
      have hz : (Wmat4 k).mulVec c2 = (4 : ℤ) • c2 := by
        funext i; fin_cases k <;> fin_cases i <;> decide
      funext i
      have hi : ((Wmat4 k).mulVec c2 i : ℚ) = (4 : ℚ) * (c2 i : ℚ) := by
        exact_mod_cast congrFun hz i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, toQ] at hi ⊢
      push_cast at hi ⊢; linarith
  have hPidem : Pex * Pex = Pex := by
    rw [Pex_eq_scale, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mat_map_int_mul]
    have hz : Pex512 * Pex512 = (512 : ℤ) • Pex512 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [hz]; ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    ring
  have hPsym : Pexᵀ = Pex := by
    rw [Pex_eq_scale, Matrix.transpose_smul]
    have hz : Pex512ᵀ = Pex512 := by ext i j; fin_cases i <;> fin_cases j <;> decide
    congr 1; ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    exact_mod_cast congrFun (congrFun hz i) j
  have hPtr : Pex.trace = 4 := by
    rw [Pex_eq_scale, Matrix.trace_smul]
    have hz : Pex512.trace = 2048 := by decide
    have htr : (Pex512.map (Int.cast : ℤ → ℚ)).trace = (2048 : ℚ) := by
      have : (Pex512.map (Int.cast : ℤ → ℚ)).trace = (Pex512.trace : ℚ) := by
        simp [Matrix.trace, Matrix.diag]
      rw [this, hz]; norm_num
    rw [htr]; norm_num
  have hOmEq : Omega = (2 : ℚ) • Pex - 1 := by
    rw [Omega_eq_scale, Pex_eq_scale]
    have hz : (128 : ℤ) • Omega2 =
        Pex512 - (256 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    ext i j
    have hij : (128 : ℚ) * (Omega2 i j : ℚ) =
        (Pex512 i j : ℚ) - (256 : ℚ) * ((1 : Matrix (Fin 8) (Fin 8) ℤ) i j : ℚ) := by
      exact_mod_cast congrFun (congrFun hz i) j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul] at hij ⊢
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, Int.cast_one, mul_one] at hij ⊢; linarith
    · simp only [h, ↓reduceIte, Int.cast_zero, mul_zero, sub_zero] at hij ⊢; linarith
  have hOmSq : Omega * Omega = 1 := by
    rw [hOmEq, sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, hPidem]
    norm_num
    module
  have hOmQ3 : q3 + Omega.mulVec q3 = Qem := by
    have hq3e : q3 = q3Exp := (position_weights_and_endpoints).2.2.2.1
    rw [hq3e, Omega_eq_scale, Matrix.smul_mulVec]
    funext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Omega2, q3Exp, Qem] <;>
      norm_num
  have hOmQ11 : q11 + Omega.mulVec q11 = QemPrime := by
    have hq11e : q11 = q11Exp := (position_weights_and_endpoints).2.2.2.2.1
    rw [hq11e, Omega_eq_scale, Matrix.smul_mulVec]
    funext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Omega2, q11Exp, QemPrime] <;>
      norm_num
  have hsixY : sixYB2 + Omega.mulVec sixYB2 = blVec := by
    rw [Omega_eq_scale, Matrix.smul_mulVec]
    funext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Omega2, sixYB2, blVec] <;>
      norm_num
  refine ⟨hinv, hcomm, horth, Wmat_det_eq_one, hfix, hPidem, hPsym, hPtr, hOmEq, hOmSq,
    hOmQ3, hOmQ11, ?_, ?_, hsixY, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [Qem, QemPrime, blVec] <;> norm_num
  · funext i; fin_cases i <;> simp [Qem, QemPrime, toQ, rA, rC] <;> norm_num
  · simp [ipE8, ip4q, Fin.sum_univ_eight, Qem]; norm_num
  · rw [position_weights_and_endpoints.2.2.2.1]
    simp [ipE8, ip4q, Fin.sum_univ_eight, q3Exp, Qem]; norm_num
  · rw [position_weights_and_endpoints.2.2.2.1]
    simp [ipE8, ip4q, Fin.sum_univ_eight, q3Exp, Qem]; norm_num
  · simp [ipE8, ip4q, Fin.sum_univ_eight, Qem]; norm_num
  · simp [ipE8, ip4q, Fin.sum_univ_eight, YPS, toQ, rA, blVec]; norm_num

/-! ### Exact `Q_em` charge census on all `128` `z = -1` roots of `E₈` -/

private def halfParamEquiv : HalfIdx ≃ (Bool × Bool) × Bool × Bool × Bool × Bool × Bool where
  toFun s := ((s.1 0, s.1 2), s.1 1, s.1 3, s.1 4, s.1 5, s.1 6)
  invFun t :=
    let b0 := t.1.1; let b2 := t.1.2
    let b1 := t.2.1; let b3 := t.2.2.1; let b4 := t.2.2.2.1
    let b5 := t.2.2.2.2.1; let b6 := t.2.2.2.2.2
    let p : ℕ :=
      (if b0 then 1 else 0) + (if b2 then 1 else 0) +
      (if b1 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0) +
      (if b5 then 1 else 0) + (if b6 then 1 else 0)
    let b7 : Bool := decide (p % 2 = 1)
    let s : Fin 8 → Bool
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7
    ⟨s, by
      have hc : (Finset.univ.filter fun k : Fin 8 => s k = true).card =
          p + (if b7 then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_eight]
        simp only [s, p]; omega
      rw [hc]
      by_cases h : p % 2 = 1 <;> simp [b7, h] <;> omega⟩
  left_inv s := by
    apply Subtype.ext; funext k
    have hc : (Finset.univ.filter fun j : Fin 8 => s.1 j = true).card =
        (if s.1 0 then 1 else 0) + (if s.1 1 then 1 else 0) + (if s.1 2 then 1 else 0) +
        (if s.1 3 then 1 else 0) + (if s.1 4 then 1 else 0) + (if s.1 5 then 1 else 0) +
        (if s.1 6 then 1 else 0) + (if s.1 7 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_eight]
    have hev := s.2
    rw [hc] at hev
    fin_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change decide (_ % 2 = 1) = s.1 7
      set p0 :=
        (if s.1 0 then 1 else 0) + (if s.1 2 then 1 else 0) +
        (if s.1 1 then 1 else 0) + (if s.1 3 then 1 else 0) + (if s.1 4 then 1 else 0) +
        (if s.1 5 then 1 else 0) + (if s.1 6 then 1 else 0)
      have hev' : (p0 + (if s.1 7 then 1 else 0)) % 2 = 0 := by
        have hp : p0 = (if s.1 0 then 1 else 0) + (if s.1 1 then 1 else 0) +
            (if s.1 2 then 1 else 0) + (if s.1 3 then 1 else 0) + (if s.1 4 then 1 else 0) +
            (if s.1 5 then 1 else 0) + (if s.1 6 then 1 else 0) := by dsimp [p0]; omega
        rw [hp]; exact hev
      change decide (p0 % 2 = 1) = s.1 7
      cases h7 : s.1 7
      · rw [h7] at hev'; rw [decide_eq_false_iff_not]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hev'; omega
      · rw [h7] at hev'; rw [decide_eq_true_iff]
        simp only [↓reduceIte] at hev'; omega
  right_inv t := by
    rcases t with ⟨⟨b0, b2⟩, b1, b3, b4, b5, b6⟩; rfl

private def rest2 (p : Bool × Bool) : ℕ :=
  (if p.1 then 1 else 0) + (if p.2 then 1 else 0)

private theorem sum_rest2 {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    (∑ p : Bool × Bool, f (rest2 p)) = f 0 + f 1 + f 1 + f 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  simp only [rest2, ↓reduceIte, Bool.false_eq_true, Fintype.sum_bool]
  abel

private def halfFromParam (m : ℕ) (b1 b3 b4 b5 b6 : Bool) : ℕ × Bool :=
  let p := m + (if b1 then 1 else 0) + (if b3 then 1 else 0) +
    (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0)
  let b7 := decide (p % 2 = 1)
  (p + (if b7 then 1 else 0), b7)

private theorem sum_halfParam {α : Type*} [AddCommMonoid α]
    (f : ℕ → Bool → Bool → Bool → Bool → Bool → α) :
    (∑ t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool,
      f (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) =
    (∑ x : Bool × Bool × Bool × Bool × Bool, f 0 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) +
    (∑ x : Bool × Bool × Bool × Bool × Bool, f 1 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) +
    (∑ x : Bool × Bool × Bool × Bool × Bool, f 1 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) +
    (∑ x : Bool × Bool × Bool × Bool × Bool, f 2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  rw [Fintype.sum_prod_type]
  exact sum_rest2 fun m => ∑ x : Bool × Bool × Bool × Bool × Bool, f m x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

private theorem halfParamEquiv_card (t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool) :
    (Finset.univ.filter fun k : Fin 8 => (halfParamEquiv.symm t).1 k = true).card =
      (halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).1 := by
  rcases t with ⟨⟨b0, b2⟩, b1, b3, b4, b5, b6⟩
  rw [Finset.card_filter, Fin.sum_univ_eight]
  simp only [halfParamEquiv, Equiv.coe_fn_symm_mk, halfFromParam, rest2]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

private theorem halfParamEquiv_b7 (t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool) :
    (halfParamEquiv.symm t).1 7 =
      (halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).2 := rfl

open UniversalRelativityCert.Physics.E8LatticeCore (card_pair_lt_8)

private theorem ip4_d8Vec2 (v : Fin 8 → ℤ) (x : D8Idx) :
    ip4 v (d8Vec2 x) =
      v x.1.1.1 * (if x.2.1 then -2 else 2) + v x.1.1.2 * (if x.2.2 then -2 else 2) := by
  rcases x with ⟨⟨⟨i, j⟩, hij⟩, si, sj⟩
  have hne : i ≠ j := ne_of_lt hij
  simp only [ip4, d8Vec2]
  have hsum : ∀ k : Fin 8,
      v k * (if k = i then (if si then (-2 : ℤ) else 2)
             else if k = j then (if sj then (-2 : ℤ) else 2) else 0) =
      (if k = i then v i * (if si then (-2 : ℤ) else 2) else 0) +
      (if k = j then v j * (if sj then (-2 : ℤ) else 2) else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [hne]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

open UniversalRelativityCert.Physics.E8LatticeCore
  (signOf_rC_d8 signOf_rA_d8 signOf_rC_half signOf_rA_half)

private theorem ip4_threeQem_half (s : HalfIdx) :
    ip4 threeQem (halfVec2 s) =
      -4 + 2 * (3 * (if s.1 0 then (1 : ℤ) else 0) + 3 * (if s.1 2 then 1 else 0) +
                (-3) * (if s.1 1 then 1 else 0) + 3 * (if s.1 3 then 1 else 0) +
                1 * (if s.1 4 then 1 else 0) + 1 * (if s.1 5 then 1 else 0) +
                (-3) * (if s.1 6 then 1 else 0) + (-1) * (if s.1 7 then 1 else 0)) := by
  have hpt : ∀ k : Fin 8,
      threeQem k * (if s.1 k then (-1 : ℤ) else 1) =
      threeQem k * (1 - 2 * (if s.1 k then (1 : ℤ) else 0)) := by
    intro k; cases s.1 k <;> norm_num
  simp only [ip4, halfVec2, hpt, Fin.sum_univ_eight]
  simp only [threeQem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem threeQem_dvd_four (α : E8RootIdx) : (4 : ℤ) ∣ ip4 threeQem (rootVec2 α) := by
  cases α with
  | inl x =>
    rw [rootVec2, Sum.elim_inl, ip4_d8Vec2]
    have h1 : ∀ k : Fin 8, threeQem k % 2 = 1 ∨ threeQem k % 2 = -1 := by decide
    have hmod : ∀ (k : Fin 8) (b : Bool),
        (threeQem k * (if b then (-2 : ℤ) else 2)) % 4 = 2 := by
      intro k b; fin_cases k <;> cases b <;> decide
    have ha := hmod x.1.1.1 x.2.1
    have hb := hmod x.1.1.2 x.2.2
    omega
  | inr s =>
    rw [rootVec2, Sum.elim_inr, ip4_threeQem_half]
    have hc : (Finset.univ.filter fun k : Fin 8 => s.1 k = true).card =
        (if s.1 0 then 1 else 0) + (if s.1 1 then 1 else 0) + (if s.1 2 then 1 else 0) +
        (if s.1 3 then 1 else 0) + (if s.1 4 then 1 else 0) + (if s.1 5 then 1 else 0) +
        (if s.1 6 then 1 else 0) + (if s.1 7 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_eight]
    have hs2z : ((Finset.univ.filter fun k : Fin 8 => s.1 k = true).card : ℤ) % 2 = 0 := by
      exact_mod_cast s.2
    rw [hc] at hs2z
    push_cast at hs2z
    omega

private theorem qem_pairing_eq_threeQem (α : E8RootIdx) :
    (3 : ℚ) * ipE8 Qem (toQ (rootVec2 α)) = ((ip4 threeQem (rootVec2 α) / 4 : ℤ) : ℚ) := by
  have hdvd : (4 : ℤ) ∣ ip4 threeQem (rootVec2 α) := threeQem_dvd_four α
  have h3q : (3 : ℚ) • Qem = toQ threeQem := by
    funext i; fin_cases i <;> simp [Qem, toQ, threeQem] <;> norm_num
  have hnum : (3 : ℚ) * ip4q Qem (toQ (rootVec2 α)) = ((ip4 threeQem (rootVec2 α) : ℤ) : ℚ) := by
    have : (3 : ℚ) * ip4q Qem (toQ (rootVec2 α)) = ip4q ((3 : ℚ) • Qem) (toQ (rootVec2 α)) := by
      simp [ip4q, Finset.mul_sum]; congr 1; ext i; ring
    rw [this, h3q]
    simp [ip4q, ip4, toQ]
  rw [ipE8, ← mul_div_assoc, hnum]
  rcases hdvd with ⟨m, hm⟩
  rw [hm]
  have hdiv : (4 * m) / 4 = m := by omega
  rw [hdiv]; push_cast; ring

private def d8ZNegQemSum (q : ℤ) : ℕ :=
  ∑ p : { p : Fin 8 × Fin 8 // p.1 < p.2 },
    ∑ sb : Bool × Bool,
      let sa : ℤ :=
        if (((p.1.1 = 1 || p.1.1 = 7) = (p.1.2 = 1 || p.1.2 = 7)) ≠ (sb.1 = sb.2))
        then 1 else -1
      let sc : ℤ :=
        if ((p.1.1 = 3 || p.1.1 = 6) = (p.1.2 = 3 || p.1.2 = 6))
        then 1 else -1
      let qv : ℤ :=
        (threeQem p.1.1 * (if sb.1 then -2 else 2) + threeQem p.1.2 * (if sb.2 then -2 else 2)) / 4
      if sa * sc = -1 ∧ qv = q then 1 else 0

private def d8ZNegQemVals : Bool :=
  decide (d8ZNegQemSum (-3) = 6 ∧ d8ZNegQemSum (-2) = 12 ∧ d8ZNegQemSum (-1) = 6 ∧
    d8ZNegQemSum 0 = 8 ∧ d8ZNegQemSum 1 = 6 ∧ d8ZNegQemSum 2 = 12 ∧ d8ZNegQemSum 3 = 6)

private theorem d8ZNegQemVals_eq_true : d8ZNegQemVals = true := by decide

private theorem zNeg_d8_qem_count (q : ℤ)
    (hq : q ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ)) :
    (Finset.univ.filter fun x : D8Idx =>
      zNeg (Sum.inl x) ∧ ip4 threeQem (d8Vec2 x) / 4 = q).card =
    match q with
    | -3 => 6 | -2 => 12 | -1 => 6 | 0 => 8 | 1 => 6 | 2 => 12 | 3 => 6 | _ => 0 := by
  have heq : (Finset.univ.filter fun x : D8Idx =>
      zNeg (Sum.inl x) ∧ ip4 threeQem (d8Vec2 x) / 4 = q).card = d8ZNegQemSum q := by
    rw [Finset.card_filter]
    change (∑ x : { p : Fin 8 × Fin 8 // p.1 < p.2 } × Bool × Bool, _) = d8ZNegQemSum q
    rw [Fintype.sum_prod_type]
    simp only [d8ZNegQemSum, zNeg, rootVec2, Sum.elim_inl, signOf_rA_d8, signOf_rC_d8, ip4_d8Vec2]
  rw [heq]
  have hv := d8ZNegQemVals_eq_true
  simp only [d8ZNegQemVals, decide_eq_true_eq] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]

private def halfZNegQemSum (q : ℤ) : ℕ :=
  ∑ t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool,
    let hb := halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
    let qv : ℤ :=
      (-4 + 2 * (3 * (rest2 t.1 : ℤ) + (-3) * (if t.2.1 then 1 else 0) +
                 3 * (if t.2.2.1 then 1 else 0) + (if t.2.2.2.1 then 1 else 0) +
                 (if t.2.2.2.2.1 then 1 else 0) + (-3) * (if t.2.2.2.2.2 then 1 else 0) +
                 (-1) * (if hb.2 then 1 else 0))) / 4
    if ((if (hb.1 / 2 + (if t.2.1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
         then (1 : ℤ) else -1) *
        (if t.2.2.1 = t.2.2.2.2.2 then (1 : ℤ) else -1)) = -1 ∧ qv = q
    then 1 else 0

private def halfZNegQemVals : Bool :=
  decide (halfZNegQemSum (-3) = 2 ∧ halfZNegQemSum (-2) = 12 ∧ halfZNegQemSum (-1) = 18 ∧
    halfZNegQemSum 0 = 8 ∧ halfZNegQemSum 1 = 18 ∧ halfZNegQemSum 2 = 12 ∧ halfZNegQemSum 3 = 2)

private theorem halfZNegQemVals_eq_true : halfZNegQemVals = true := by
  have hrow : ∀ q : ℤ, halfZNegQemSum q =
      (let f m b1 b3 b4 b5 b6 :=
        let hb := halfFromParam m b1 b3 b4 b5 b6
        let qv : ℤ :=
          (-4 + 2 * (3 * (m : ℤ) + (-3) * (if b1 then 1 else 0) +
                     3 * (if b3 then 1 else 0) + (if b4 then 1 else 0) +
                     (if b5 then 1 else 0) + (-3) * (if b6 then 1 else 0) +
                     (-1) * (if hb.2 then 1 else 0))) / 4
        if ((if (hb.1 / 2 + (if b1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
             then (1 : ℤ) else -1) *
            (if b3 = b6 then (1 : ℤ) else -1)) = -1 ∧ qv = q
        then (1 : ℕ) else 0
       (∑ x : Bool × Bool × Bool × Bool × Bool, f 0 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) +
       (∑ x : Bool × Bool × Bool × Bool × Bool, f 1 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) +
       (∑ x : Bool × Bool × Bool × Bool × Bool, f 1 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) +
       (∑ x : Bool × Bool × Bool × Bool × Bool, f 2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) := by
    intro q
    exact sum_halfParam fun m b1 b3 b4 b5 b6 =>
      let hb := halfFromParam m b1 b3 b4 b5 b6
      let qv : ℤ :=
        (-4 + 2 * (3 * (m : ℤ) + (-3) * (if b1 then 1 else 0) +
                   3 * (if b3 then 1 else 0) + (if b4 then 1 else 0) +
                   (if b5 then 1 else 0) + (-3) * (if b6 then 1 else 0) +
                   (-1) * (if hb.2 then 1 else 0))) / 4
      if ((if (hb.1 / 2 + (if b1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
           then (1 : ℤ) else -1) *
          (if b3 = b6 then (1 : ℤ) else -1)) = -1 ∧ qv = q
      then (1 : ℕ) else 0
  simp only [halfZNegQemVals, decide_eq_true_eq, hrow]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem zNeg_half_qem_count (q : ℤ)
    (hq : q ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ)) :
    (Finset.univ.filter fun s : HalfIdx =>
      zNeg (Sum.inr s) ∧ ip4 threeQem (halfVec2 s) / 4 = q).card =
    match q with
    | -3 => 2 | -2 => 12 | -1 => 18 | 0 => 8 | 1 => 18 | 2 => 12 | 3 => 2 | _ => 0 := by
  rw [Finset.card_filter]
  have htr :
      (∑ s : HalfIdx,
        if zNeg (Sum.inr s) ∧ ip4 threeQem (halfVec2 s) / 4 = q
        then (1 : ℕ) else 0) = halfZNegQemSum q := by
    unfold halfZNegQemSum
    symm
    refine Fintype.sum_equiv halfParamEquiv.symm _ _ fun t => ?_
    have h1 := signOf_rA_half (halfParamEquiv.symm t)
    have h2 := signOf_rC_half (halfParamEquiv.symm t)
    have h3 := ip4_threeQem_half (halfParamEquiv.symm t)
    rw [halfParamEquiv_b7] at h1 h3
    rw [halfParamEquiv_card] at h1
    have hrest :
        3 * (if t.1.1 then (1 : ℤ) else 0) + 3 * (if t.1.2 then 1 else 0) =
        3 * (rest2 t.1 : ℤ) := by
      rcases t.1 with ⟨b0, b2⟩; cases b0 <;> cases b2 <;> norm_num [rest2]
    have h0 : (halfParamEquiv.symm t).1 0 = t.1.1 := rfl
    have h2' : (halfParamEquiv.symm t).1 2 = t.1.2 := rfl
    have h1' : (halfParamEquiv.symm t).1 1 = t.2.1 := rfl
    have h3' : (halfParamEquiv.symm t).1 3 = t.2.2.1 := rfl
    have h4' : (halfParamEquiv.symm t).1 4 = t.2.2.2.1 := rfl
    have h5' : (halfParamEquiv.symm t).1 5 = t.2.2.2.2.1 := rfl
    have h6' : (halfParamEquiv.symm t).1 6 = t.2.2.2.2.2 := rfl
    refine if_congr ?_ rfl rfl
    change _ ↔ signOf rA (halfVec2 (halfParamEquiv.symm t)) *
        signOf rC (halfVec2 (halfParamEquiv.symm t)) = -1 ∧
      ip4 threeQem (halfVec2 (halfParamEquiv.symm t)) / 4 = q
    rw [h1, h2, h3, h0, h2', h1', h3', h4', h5', h6']
    have hqeq :
        (-4 + 2 * (3 * (if t.1.1 then (1 : ℤ) else 0) + 3 * (if t.1.2 then 1 else 0) +
                   (-3) * (if t.2.1 then 1 else 0) + 3 * (if t.2.2.1 then 1 else 0) +
                   1 * (if t.2.2.2.1 then 1 else 0) + 1 * (if t.2.2.2.2.1 then 1 else 0) +
                   (-3) * (if t.2.2.2.2.2 then 1 else 0) +
                   (-1) * (if (halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).2 then 1 else 0))) / 4 =
        (-4 + 2 * (3 * (rest2 t.1 : ℤ) + (-3) * (if t.2.1 then 1 else 0) +
                   3 * (if t.2.2.1 then 1 else 0) + (if t.2.2.2.1 then 1 else 0) +
                   (if t.2.2.2.2.1 then 1 else 0) + (-3) * (if t.2.2.2.2.2 then 1 else 0) +
                   (-1) * (if (halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2).2 then 1 else 0))) / 4 := by
      congr 1; linarith
    rw [hqeq]
  rw [htr]
  have hv := halfZNegQemVals_eq_true
  simp only [halfZNegQemVals, decide_eq_true_eq] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]

/--
**Proved:** Across all `240` roots of `E₈`, there are exactly `128` roots with
`z = signOf rA * signOf rC = -1`. On every root `α : E8RootIdx`, `3 * ⟨Q_em, α⟩` equals the exact
integer `ip4 threeQem (rootVec2 α) / 4`, and the counts on the `128` `z = -1` roots for
`3 * ⟨Q_em, r⟩ ∈ {-3, -2, -1, 0, 1, 2, 3}` are `(8, 24, 24, 16, 24, 24, 8)` (sum `128`).

**Intuition:** Reproduces the exact electric-charge spectrum `{-1, -2/3, -1/3, 0, 1/3, 2/3, 1}`
of a generation on the `z = -1` sector of `E₈`.
-/
@[unconditional]
theorem qem_charge_census_z_neg :
    Fintype.card E8RootIdx = 240 ∧
    (Finset.univ.filter zNeg).card = 128 ∧
    (∀ α : E8RootIdx,
      (3 : ℚ) * ipE8 Qem (toQ (rootVec2 α)) = ((ip4 threeQem (rootVec2 α) / 4 : ℤ) : ℚ)) ∧
    (Finset.univ.filter fun α : E8RootIdx => zNeg α ∧ (3 : ℚ) * ipE8 Qem (toQ (rootVec2 α)) = -3).card = 8 ∧
    (Finset.univ.filter fun α : E8RootIdx => zNeg α ∧ (3 : ℚ) * ipE8 Qem (toQ (rootVec2 α)) = -2).card = 24 ∧
    (Finset.univ.filter fun α : E8RootIdx => zNeg α ∧ (3 : ℚ) * ipE8 Qem (toQ (rootVec2 α)) = -1).card = 24 ∧
    (Finset.univ.filter fun α : E8RootIdx => zNeg α ∧ (3 : ℚ) * ipE8 Qem (toQ (rootVec2 α)) =  0).card = 16 ∧
    (Finset.univ.filter fun α : E8RootIdx => zNeg α ∧ (3 : ℚ) * ipE8 Qem (toQ (rootVec2 α)) =  1).card = 24 ∧
    (Finset.univ.filter fun α : E8RootIdx => zNeg α ∧ (3 : ℚ) * ipE8 Qem (toQ (rootVec2 α)) =  2).card = 24 ∧
    (Finset.univ.filter fun α : E8RootIdx => zNeg α ∧ (3 : ℚ) * ipE8 Qem (toQ (rootVec2 α)) =  3).card = 8 ∧
    8 + 24 + 24 + 16 + 24 + 24 + 8 = 128 := by
  have hd8card : Fintype.card D8Idx = 112 := by simp [D8Idx, Fintype.card_prod, card_pair_lt_8]
  have hhalfcard : Fintype.card HalfIdx = 128 := by
    rw [Fintype.card_congr halfParamEquiv]; simp [Fintype.card_prod]
  have he8card : Fintype.card E8RootIdx = 240 := by
    change Fintype.card (D8Idx ⊕ HalfIdx) = 240; rw [Fintype.card_sum, hd8card, hhalfcard]
  have hzneg_card : (Finset.univ.filter zNeg).card = 128 := by
    have hsplit : (Finset.univ.filter zNeg).card =
        (Finset.univ.filter fun x : D8Idx => zNeg (Sum.inl x)).card +
        (Finset.univ.filter fun s : HalfIdx => zNeg (Sum.inr s)).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
      exact Fintype.sum_sum_type _
    have hd8 : (Finset.univ.filter fun x : D8Idx => zNeg (Sum.inl x)).card = 56 := by
      rw [Finset.card_filter]
      change (∑ x : { p : Fin 8 × Fin 8 // p.1 < p.2 } × Bool × Bool, _) = 56
      rw [Fintype.sum_prod_type]
      simp only [zNeg, rootVec2, Sum.elim_inl, signOf_rA_d8, signOf_rC_d8,
        Fintype.sum_prod_type, Fintype.sum_bool]
      decide
    have hhalf : (Finset.univ.filter fun s : HalfIdx => zNeg (Sum.inr s)).card = 72 := by
      rw [Finset.card_filter]
      have htr : (∑ s : HalfIdx, if zNeg (Sum.inr s) then (1 : ℕ) else 0) =
          ∑ t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool,
            let hb := halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
            if ((if (hb.1 / 2 + (if t.2.1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
                 then (1 : ℤ) else -1) *
                (if t.2.2.1 = t.2.2.2.2.2 then (1 : ℤ) else -1)) = -1
            then (1 : ℕ) else 0 := by
        symm; refine Fintype.sum_equiv halfParamEquiv.symm _ _ fun t => ?_
        have h1 := signOf_rA_half (halfParamEquiv.symm t)
        have h2 := signOf_rC_half (halfParamEquiv.symm t)
        rw [halfParamEquiv_b7] at h1; rw [halfParamEquiv_card] at h1
        refine if_congr ?_ rfl rfl
        change _ ↔ signOf rA (halfVec2 (halfParamEquiv.symm t)) *
          signOf rC (halfVec2 (halfParamEquiv.symm t)) = -1
        rw [h1, h2]; rfl
      rw [htr, sum_halfParam fun m b1 b3 b4 b5 b6 =>
        let hb := halfFromParam m b1 b3 b4 b5 b6
        if ((if (hb.1 / 2 + (if b1 then 1 else 0) + (if hb.2 then 1 else 0)) % 2 = 1
             then (1 : ℤ) else -1) *
            (if b3 = b6 then (1 : ℤ) else -1)) = -1
        then (1 : ℕ) else 0]
      decide
    rw [hsplit, hd8, hhalf]
  have hcount : ∀ q : ℤ, q ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ) →
      (Finset.univ.filter fun α : E8RootIdx =>
        zNeg α ∧ (3 : ℚ) * ipE8 Qem (toQ (rootVec2 α)) = (q : ℚ)).card =
      (Finset.univ.filter fun x : D8Idx =>
        zNeg (Sum.inl x) ∧ ip4 threeQem (d8Vec2 x) / 4 = q).card +
      (Finset.univ.filter fun s : HalfIdx =>
        zNeg (Sum.inr s) ∧ ip4 threeQem (halfVec2 s) / 4 = q).card := by
    intro q _
    have hfilt : (Finset.univ.filter fun α : E8RootIdx =>
        zNeg α ∧ (3 : ℚ) * ipE8 Qem (toQ (rootVec2 α)) = (q : ℚ)) =
        (Finset.univ.filter fun α : E8RootIdx =>
          zNeg α ∧ ip4 threeQem (rootVec2 α) / 4 = q) := by
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, qem_pairing_eq_threeQem]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by exact_mod_cast h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by exact_mod_cast h2⟩⟩
    rw [hfilt, Finset.card_filter, Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_sum_type _
  refine ⟨he8card, hzneg_card, qem_pairing_eq_threeQem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · have := hcount (-3) (by decide); rw [zNeg_d8_qem_count (-3) (by decide), zNeg_half_qem_count (-3) (by decide)] at this; simpa using this
  · have := hcount (-2) (by decide); rw [zNeg_d8_qem_count (-2) (by decide), zNeg_half_qem_count (-2) (by decide)] at this; simpa using this
  · have := hcount (-1) (by decide); rw [zNeg_d8_qem_count (-1) (by decide), zNeg_half_qem_count (-1) (by decide)] at this; simpa using this
  · have := hcount 0 (by decide); rw [zNeg_d8_qem_count 0 (by decide), zNeg_half_qem_count 0 (by decide)] at this; simpa using this
  · have := hcount 1 (by decide); rw [zNeg_d8_qem_count 1 (by decide), zNeg_half_qem_count 1 (by decide)] at this; simpa using this
  · have := hcount 2 (by decide); rw [zNeg_d8_qem_count 2 (by decide), zNeg_half_qem_count 2 (by decide)] at this; simpa using this
  · have := hcount 3 (by decide); rw [zNeg_d8_qem_count 3 (by decide), zNeg_half_qem_count 3 (by decide)] at this; simpa using this

/-! ## Section 3: 8-Point 16-Cell Orbit `𝒪 = G_ex · q₃` & `D₄^inv ⊕ D₄^rel ⊂ E₈` -/

/-- Binary encoding `Fin 8 → (Fin 3 → Bool)` for enumerating the `8` elements of `G_ex`. -/
def bits3 (k : Fin 8) : Fin 3 → Bool
  | 0 => decide (k.val / 4 = 1)
  | 1 => decide ((k.val / 2) % 2 = 1)
  | 2 => decide (k.val % 2 = 1)

/-- The `8`-point `G_ex`-orbit `𝒪 = G_ex · q₃`. -/
def orb8 (k : Fin 8) : Fin 8 → ℚ := (gexWord (bits3 k)).mulVec q3

/-- Explicit coordinate table of `orb8` for fast exact checks. -/
private def orb8Exp : Fin 8 → (Fin 8 → ℚ)
  | 0 => ![ 0,  0,  0,  0, -2 / 3, -2 / 3,  2,  2 / 3]
  | 1 => ![ 0,  0, -2,  0, -2 / 3, -2 / 3,  0,  2 / 3]
  | 2 => ![ 0,  2,  0,  0, -2 / 3, -2 / 3,  0,  2 / 3]
  | 3 => ![ 1,  1, -1, -1,  1 / 3,  1 / 3,  1, -1 / 3]
  | 4 => ![-2,  0,  0,  0, -2 / 3, -2 / 3,  0,  2 / 3]
  | 5 => ![-1, -1, -1, -1,  1 / 3,  1 / 3,  1, -1 / 3]
  | 6 => ![-1,  1,  1, -1,  1 / 3,  1 / 3,  1, -1 / 3]
  | 7 => ![-1,  1, -1, -1,  1 / 3,  1 / 3, -1, -1 / 3]

/-- Explicit integer table of `3 * orb8` for fast exact `ℤ` `decide` checks. -/
private def orb8Int3 : Fin 8 → (Fin 8 → ℤ)
  | 0 => ![ 0,  0,  0,  0, -2, -2,  6,  2]
  | 1 => ![ 0,  0, -6,  0, -2, -2,  0,  2]
  | 2 => ![ 0,  6,  0,  0, -2, -2,  0,  2]
  | 3 => ![ 3,  3, -3, -3,  1,  1,  3, -1]
  | 4 => ![-6,  0,  0,  0, -2, -2,  0,  2]
  | 5 => ![-3, -3, -3, -3,  1,  1,  3, -1]
  | 6 => ![-3,  3,  3, -3,  1,  1,  3, -1]
  | 7 => ![-3,  3, -3, -3,  1,  1, -3, -1]

private theorem orb8Exp_eq_third (k : Fin 8) :
    orb8Exp k = (1 / 3 : ℚ) • toQ (orb8Int3 k) := by
  funext c; fin_cases k <;> fin_cases c <;> simp [orb8Exp, orb8Int3, toQ] <;> norm_num

private theorem Wmat_mulVec_int3 (k : Fin 3) (v w : Fin 8 → ℤ)
    (h : (Wmat4 k).mulVec v = (4 : ℤ) • w) :
    (Wmat k).mulVec ((1 / 3 : ℚ) • toQ v) = (1 / 3 : ℚ) • toQ w := by
  rw [Wmat_eq_quarter k, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_comm]
  congr 1; funext i
  have hi : (((Wmat4 k).mulVec v i) : ℚ) = ((4 * w i : ℤ) : ℚ) := by
    exact_mod_cast congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, toQ] at hi ⊢
  push_cast at hi ⊢; linarith

private theorem orb8_eq_exp : ∀ k : Fin 8, orb8 k = orb8Exp k := by
  have h0 : orb8 0 = orb8Exp 0 := by
    rw [orb8, position_weights_and_endpoints.2.2.2.1]
    simp [bits3, gexWord, q3Exp, orb8Exp]
  have hW : ∀ (k : Fin 3) (a b : Fin 8),
      (Wmat4 k).mulVec (orb8Int3 a) = (4 : ℤ) • orb8Int3 b →
      (Wmat k).mulVec (orb8Exp a) = orb8Exp b := by
    intro k a b hz
    rw [orb8Exp_eq_third a, orb8Exp_eq_third b]
    exact Wmat_mulVec_int3 k (orb8Int3 a) (orb8Int3 b) hz
  have h1 : orb8 1 = orb8Exp 1 := by
    have : orb8 1 = (Wmat 2).mulVec (orb8Exp 0) := by
      rw [orb8, ← h0, orb8]; simp [bits3, gexWord]
    rw [this]; exact hW 2 0 1 (by funext i; fin_cases i <;> decide)
  have h2 : orb8 2 = orb8Exp 2 := by
    have : orb8 2 = (Wmat 1).mulVec (orb8Exp 0) := by
      rw [orb8, ← h0, orb8]; simp [bits3, gexWord]
    rw [this]; exact hW 1 0 2 (by funext i; fin_cases i <;> decide)
  have h3 : orb8 3 = orb8Exp 3 := by
    have : orb8 3 = (Wmat 1).mulVec (orb8Exp 1) := by
      rw [orb8, ← h1, orb8]; simp [bits3, gexWord, ← Matrix.mulVec_mulVec]
    rw [this]; exact hW 1 1 3 (by funext i; fin_cases i <;> decide)
  have h4 : orb8 4 = orb8Exp 4 := by
    have : orb8 4 = (Wmat 0).mulVec (orb8Exp 0) := by
      rw [orb8, ← h0, orb8]; simp [bits3, gexWord]
    rw [this]; exact hW 0 0 4 (by funext i; fin_cases i <;> decide)
  have h5 : orb8 5 = orb8Exp 5 := by
    have : orb8 5 = (Wmat 0).mulVec (orb8Exp 1) := by
      rw [orb8, ← h1, orb8]; simp [bits3, gexWord, ← Matrix.mulVec_mulVec]
    rw [this]; exact hW 0 1 5 (by funext i; fin_cases i <;> decide)
  have h6 : orb8 6 = orb8Exp 6 := by
    have : orb8 6 = (Wmat 0).mulVec (orb8Exp 2) := by
      rw [orb8, ← h2, orb8]; simp [bits3, gexWord, ← Matrix.mulVec_mulVec]
    rw [this]; exact hW 0 2 6 (by funext i; fin_cases i <;> decide)
  have h7 : orb8 7 = orb8Exp 7 := by
    have : orb8 7 = (Wmat 0).mulVec (orb8Exp 3) := by
      rw [orb8, ← h3, orb8]; simp [bits3, gexWord, ← Matrix.mulVec_mulVec]
    rw [this]; exact hW 0 3 7 (by funext i; fin_cases i <;> decide)
  intro k; fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

/-- Squared `E₈` distance between two rational vectors. -/
def sqDistE8 (u v : Fin 8 → ℚ) : ℚ := ipE8 (u - v) (u - v)

/-- Centred 16-cell vertex `orb8 k - (1/2) • Q_em`. -/
def orb8Centred (k : Fin 8) : Fin 8 → ℚ := orb8 k - (1 / 2 : ℚ) • Qem

/--
**Proved:** The orbit `orb8 = G_ex · q₃` consists of `8` distinct points. Among the `28`
unordered pairs `(i, j)` with `i < j`, exactly `24` have squared distance `2` and `4` have
squared distance `4`, and all `4` antipodal pairs satisfy `orb8 i + orb8 j = Q_em`. The centred
vectors `orb8Centred k = orb8 k - (1/2) • Q_em` all have squared norm `1`, satisfy
`orb8Centred (7 - k) = -orb8Centred k`, and the `4` axes `k = 0, 1, 2, 3` are pairwise
orthogonal.

**Intuition:** Proves that the `G_ex`-orbit of the colour-orthogonal endpoint comparison `q₃` is
an exact regular `16`-cell (cross-polytope) centred at `Q_em / 2`.
-/
@[unconditional]
theorem orbit_16cell_geometry :
    Function.Injective orb8 ∧
    (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ sqDistE8 (orb8 p.1) (orb8 p.2) = 2).card = 24 ∧
    (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ sqDistE8 (orb8 p.1) (orb8 p.2) = 4).card = 4 ∧
    (∀ i j : Fin 8, i < j → sqDistE8 (orb8 i) (orb8 j) = 4 → orb8 i + orb8 j = Qem) ∧
    (∀ k : Fin 8, ipE8 (orb8Centred k) (orb8Centred k) = 1) ∧
    (∀ k : Fin 8, orb8Centred k.rev = -orb8Centred k) ∧
    (∀ i j : Fin 4, i ≠ j →
      ipE8 (orb8Centred (Fin.castLE (by omega) i)) (orb8Centred (Fin.castLE (by omega) j)) = 0) := by
  have heq : orb8 = orb8Exp := funext orb8_eq_exp
  have hsq : ∀ i j : Fin 8,
      sqDistE8 (orb8Exp i) (orb8Exp j) =
        if i = j then 0 else if i.val + j.val = 7 then 4 else 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [sqDistE8, ipE8, ip4q, Fin.sum_univ_eight, orb8Exp] <;> norm_num
  have hinj : Function.Injective orb8 := by
    intro i j hij
    rw [heq] at hij
    by_contra hne
    have h0 : sqDistE8 (orb8Exp i) (orb8Exp j) = 0 := by
      rw [hij]; simp [sqDistE8, ipE8, ip4q]
    rw [hsq] at h0
    simp [hne] at h0
    split_ifs at h0 <;> norm_num at h0
  have hd2 : (Finset.univ.filter fun p : Fin 8 × Fin 8 =>
      p.1 < p.2 ∧ sqDistE8 (orb8 p.1) (orb8 p.2) = 2).card = 24 := by
    rw [heq]; simp_rw [hsq]; decide
  have hd4 : (Finset.univ.filter fun p : Fin 8 × Fin 8 =>
      p.1 < p.2 ∧ sqDistE8 (orb8 p.1) (orb8 p.2) = 4).card = 4 := by
    rw [heq]; simp_rw [hsq]; decide
  have hantip : ∀ i j : Fin 8, i < j → sqDistE8 (orb8 i) (orb8 j) = 4 → orb8 i + orb8 j = Qem := by
    intro i j hij hd
    rw [heq] at hd ⊢
    rw [hsq] at hd
    have hne : i ≠ j := ne_of_lt hij
    simp only [hne, ↓reduceIte] at hd
    have hsum7 : i.val + j.val = 7 := by
      by_contra hns; simp [hns] at hd
    have hall : ∀ a b : Fin 8, a.val + b.val = 7 →
        ∀ c : Fin 8, orb8Int3 a c + orb8Int3 b c = threeQem c := by decide
    rw [orb8Exp_eq_third, orb8Exp_eq_third]
    funext c
    have hc : ((orb8Int3 i c + orb8Int3 j c : ℤ) : ℚ) = (threeQem c : ℚ) := by
      exact_mod_cast hall i j hsum7 c
    have hq3 : (3 : ℚ) * Qem c = (threeQem c : ℚ) := by
      fin_cases c <;> simp [Qem, threeQem] <;> norm_num
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toQ] at hc ⊢
    push_cast at hc ⊢; linarith
  have hnorm : ∀ k : Fin 8, ipE8 (orb8Centred k) (orb8Centred k) = 1 := by
    intro k; simp only [orb8Centred, heq]
    fin_cases k <;> simp [ipE8, ip4q, Fin.sum_univ_eight, orb8Exp, Qem] <;> norm_num
  have hrev : ∀ k : Fin 8, orb8Centred k.rev = -orb8Centred k := by
    intro k; simp only [orb8Centred, heq]
    funext c; fin_cases k <;> fin_cases c <;> simp [Fin.rev, orb8Exp, Qem] <;> norm_num
  have horth : ∀ i j : Fin 4, i ≠ j →
      ipE8 (orb8Centred (Fin.castLE (by omega) i)) (orb8Centred (Fin.castLE (by omega) j)) = 0 := by
    intro i j hij; simp only [orb8Centred, heq]
    fin_cases i <;> fin_cases j <;> first
      | (exfalso; exact hij rfl)
      | (simp [ipE8, ip4q, Fin.sum_univ_eight, orb8Exp, Qem]; norm_num)
  exact ⟨hinj, hd2, hd4, hantip, hnorm, hrev, horth⟩

/-- Standard Bourbaki `D₄` Cartan matrix (index `1` is the central node). -/
def D4Cartan : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 2, -1,  0,  0;
     -1,  2, -1, -1;
      0, -1,  2,  0;
      0, -1,  0,  2]

/-- Verbatim Bourbaki `D₄^rel` simple roots (`2×`-scaled, index `1` is central node). -/
def d4relSimple : Fin 4 → (Fin 8 → ℤ)
  | 0 => ![0, 0, 2, 0, 0, 0, 2, 0]
  | 1 => ![0, 2, 0, 0, 0, 0, -2, 0]
  | 2 => ![1, -1, -1, -1, 1, 1, 1, -1]
  | 3 => ![1, -1, -1, 1, -1, -1, 1, 1]

/-- Verbatim Bourbaki `D₄^inv` simple roots (`2×`-scaled, index `1` is central node). -/
def d4invSimple : Fin 4 → (Fin 8 → ℤ)
  | 0 => ![0, 0, 0, 0, 2, -2, 0, 0]
  | 1 => ![0, 0, 0, 0, 0, 2, 0, 2]
  | 2 => ![0, 0, 0, 2, 0, 0, 0, -2]
  | 3 => ![1, -1, 1, -1, -1, -1, -1, -1]

/-- Exact sorted list of all `24` roots of `D₄^rel ⊂ Φ(E₈)`. -/
def d4RelRoots : List (Fin 8 → ℤ) := [
  ![-2, -2, 0, 0, 0, 0, 0, 0],
  ![-2, 0, 0, 0, 0, 0, -2, 0],
  ![-2, 0, 2, 0, 0, 0, 0, 0],
  ![-1, -1, -1, -1, 1, 1, -1, -1],
  ![-1, -1, -1, 1, -1, -1, -1, 1],
  ![-1, -1, 1, -1, 1, 1, 1, -1],
  ![-1, -1, 1, 1, -1, -1, 1, 1],
  ![-1, 1, 1, -1, 1, 1, -1, -1],
  ![-1, 1, 1, 1, -1, -1, -1, 1],
  ![0, -2, -2, 0, 0, 0, 0, 0],
  ![0, -2, 0, 0, 0, 0, 2, 0],
  ![0, 0, -2, 0, 0, 0, -2, 0],
  ![0, 0, 2, 0, 0, 0, 2, 0],
  ![0, 2, 0, 0, 0, 0, -2, 0],
  ![0, 2, 2, 0, 0, 0, 0, 0],
  ![1, -1, -1, -1, 1, 1, 1, -1],
  ![1, -1, -1, 1, -1, -1, 1, 1],
  ![1, 1, -1, -1, 1, 1, -1, -1],
  ![1, 1, -1, 1, -1, -1, -1, 1],
  ![1, 1, 1, -1, 1, 1, 1, -1],
  ![1, 1, 1, 1, -1, -1, 1, 1],
  ![2, 0, -2, 0, 0, 0, 0, 0],
  ![2, 0, 0, 0, 0, 0, 2, 0],
  ![2, 2, 0, 0, 0, 0, 0, 0]
]

/-- Exact sorted list of all `24` roots of `D₄^inv ⊂ Φ(E₈)`. -/
def d4InvRoots : List (Fin 8 → ℤ) := [
  ![-1, 1, -1, -1, -1, -1, 1, -1],
  ![-1, 1, -1, -1, -1, 1, 1, 1],
  ![-1, 1, -1, -1, 1, -1, 1, 1],
  ![-1, 1, -1, 1, -1, 1, 1, -1],
  ![-1, 1, -1, 1, 1, -1, 1, -1],
  ![-1, 1, -1, 1, 1, 1, 1, 1],
  ![0, 0, 0, -2, -2, 0, 0, 0],
  ![0, 0, 0, -2, 0, -2, 0, 0],
  ![0, 0, 0, -2, 0, 0, 0, 2],
  ![0, 0, 0, 0, -2, 0, 0, -2],
  ![0, 0, 0, 0, -2, 2, 0, 0],
  ![0, 0, 0, 0, 0, -2, 0, -2],
  ![0, 0, 0, 0, 0, 2, 0, 2],
  ![0, 0, 0, 0, 2, -2, 0, 0],
  ![0, 0, 0, 0, 2, 0, 0, 2],
  ![0, 0, 0, 2, 0, 0, 0, -2],
  ![0, 0, 0, 2, 0, 2, 0, 0],
  ![0, 0, 0, 2, 2, 0, 0, 0],
  ![1, -1, 1, -1, -1, -1, -1, -1],
  ![1, -1, 1, -1, -1, 1, -1, 1],
  ![1, -1, 1, -1, 1, -1, -1, 1],
  ![1, -1, 1, 1, -1, 1, -1, -1],
  ![1, -1, 1, 1, 1, -1, -1, -1],
  ![1, -1, 1, 1, 1, 1, -1, 1]
]

/-- Fast decidable predicate characterizing all `240` `2×`-scaled `E₈` roots directly on vectors. -/
private def isE8VecBool (v : Fin 8 → ℤ) : Bool :=
  let s2 := ∑ i : Fin 8, v i * v i
  let all2 := ∀ i : Fin 8, v i = 0 ∨ v i = 2 ∨ v i = -2
  let all1 := ∀ i : Fin 8, v i = 1 ∨ v i = -1
  let negCnt := (Finset.univ.filter fun i : Fin 8 => v i = -1).card
  decide (s2 = 8 ∧ (all2 ∨ (all1 ∧ negCnt % 2 = 0)))

private theorem isE8Root2_of_bool (v : Fin 8 → ℤ) (hv : isE8VecBool v = true) : isE8Root2 v := by
  simp only [isE8VecBool, decide_eq_true_eq] at hv
  rcases hv with ⟨hs2, h2 | ⟨h1, hev⟩⟩
  · have hpos : (Finset.univ.filter fun i : Fin 8 => v i ≠ 0).card = 2 := by
      have hsum : (∑ i : Fin 8, v i * v i) =
          4 * ((Finset.univ.filter fun i : Fin 8 => v i ≠ 0).card : ℤ) := by
        rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases h2 i with h | h | h <;> simp [h]
      omega
    obtain ⟨i, j, hij, hset⟩ := Finset.card_eq_two.mp hpos
    by_cases hlt : i < j
    · refine ⟨Sum.inl ⟨⟨(i, j), hlt⟩, decide (v i = -2), decide (v j = -2)⟩, ?_⟩
      funext k; simp only [rootVec2, Sum.elim_inl, d8Vec2]
      by_cases hki : k = i
      · subst hki; have hmem : k ∈ ({k, j} : Finset (Fin 8)) := by simp
        rw [← hset] at hmem; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases h2 k with h | h | h
        · exact absurd h hmem
        · simp [h]
        · simp [h]
      · by_cases hkj : k = j
        · subst hkj; have hmem : k ∈ ({i, k} : Finset (Fin 8)) := by simp
          rw [← hset] at hmem; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases h2 k with h | h | h
          · exact absurd h hmem
          · simp [hki, h]
          · simp [hki, h]
        · have hnot : k ∉ ({i, j} : Finset (Fin 8)) := by simp [hki, hkj]
          rw [← hset] at hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          simp [hki, hkj, hnot]
    · have hlt' : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
      refine ⟨Sum.inl ⟨⟨(j, i), hlt'⟩, decide (v j = -2), decide (v i = -2)⟩, ?_⟩
      funext k; simp only [rootVec2, Sum.elim_inl, d8Vec2]
      by_cases hkj : k = j
      · subst hkj; have hmem : k ∈ ({i, k} : Finset (Fin 8)) := by simp
        rw [← hset] at hmem; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases h2 k with h | h | h
        · exact absurd h hmem
        · simp [h]
        · simp [h]
      · by_cases hki : k = i
        · subst hki; have hmem : k ∈ ({k, j} : Finset (Fin 8)) := by simp
          rw [← hset] at hmem; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases h2 k with h | h | h
          · exact absurd h hmem
          · simp [hkj, h]
          · simp [hkj, h]
        · have hnot : k ∉ ({i, j} : Finset (Fin 8)) := by simp [hki, hkj]
          rw [← hset] at hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          simp [hkj, hki, hnot]
  · refine ⟨Sum.inr ⟨fun i => decide (v i = -1), ?_⟩, ?_⟩
    · have hfeq : (Finset.univ.filter fun i : Fin 8 => decide (v i = -1) = true) =
          (Finset.univ.filter fun i : Fin 8 => v i = -1) := by ext i; simp
      rw [hfeq]; exact hev
    · funext k; simp only [rootVec2, Sum.elim_inr, halfVec2]
      rcases h1 k with h | h <;> simp [h]

/-- Predicate asserting a root vector is fixed by all three generators `W₀, W₁, W₅`. -/
def isGexFixedVec (v : Fin 8 → ℤ) : Prop :=
  ∀ k : Fin 3, (Wmat k).mulVec (toQ v) = toQ v

/-- Integer characterization of `isGexFixedVec`: orthogonal to all `6` exchange roots. -/
def isGexFixedInt (v : Fin 8 → ℤ) : Prop :=
  v 0 + v 6 = 0 ∧ v 1 - v 6 = 0 ∧ v 2 + v 6 = 0 ∧ v 3 - v 4 - v 5 + v 7 = 0

instance : DecidablePred isGexFixedInt := fun v =>
  inferInstanceAs (Decidable (v 0 + v 6 = 0 ∧ v 1 - v 6 = 0 ∧ v 2 + v 6 = 0 ∧ v 3 - v 4 - v 5 + v 7 = 0))

private theorem isGexFixed_iff_int (v : Fin 8 → ℤ) :
    isGexFixedVec v ↔ isGexFixedInt v := by
  have hlin : isGexFixedVec v ↔ ∀ k : Fin 3, (Wmat4 k).mulVec v = (4 : ℤ) • v := by
    constructor
    · intro h k; funext i
      have hi := congrFun (h k) i
      rw [Wmat_eq_quarter k, Matrix.smul_mulVec] at hi
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, toQ] at hi ⊢
      have : ((∑ j : Fin 8, Wmat4 k i j * v j : ℤ) : ℚ) = ((4 * v i : ℤ) : ℚ) := by
        push_cast; linarith
      exact_mod_cast this
    · intro h k; funext i
      rw [Wmat_eq_quarter k, Matrix.smul_mulVec]
      have hi : ((Wmat4 k).mulVec v i : ℚ) = ((4 * v i : ℤ) : ℚ) := by
        exact_mod_cast congrFun (h k) i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, toQ] at hi ⊢
      push_cast at hi ⊢; linarith
  rw [hlin]
  constructor
  · intro h
    have h00 := congrFun (h 0) 0
    have h11 := congrFun (h 1) 1
    have h22 := congrFun (h 2) 2
    have h03 := congrFun (h 0) 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Wmat4, exPairs,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h00 h11 h22 h03
    norm_num at h00 h11 h22 h03
    simp only [isGexFixedInt]
    omega
  · rintro ⟨a0, a1, a2, a3⟩ k; funext i
    fin_cases k <;> fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Wmat4, exPairs,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num <;>
      omega

private theorem gexFixed_d8_card :
    (Finset.univ.filter fun x : D8Idx => isGexFixedInt (d8Vec2 x)).card = 12 := by
  have hiff : ∀ x : D8Idx, isGexFixedInt (d8Vec2 x) ↔
      let c (k : Fin 8) : ℤ :=
        (if k = x.1.1.1 then (if x.2.1 then -2 else 2)
         else if k = x.1.1.2 then (if x.2.2 then -2 else 2) else 0)
      c 0 + c 6 = 0 ∧ c 1 - c 6 = 0 ∧ c 2 + c 6 = 0 ∧ c 3 - c 4 - c 5 + c 7 = 0 := fun _ => Iff.rfl
  rw [Finset.card_filter]
  change (∑ x : { p : Fin 8 × Fin 8 // p.1 < p.2 } × Bool × Bool, _) = 12
  rw [Fintype.sum_prod_type]
  simp only [hiff, Fintype.sum_prod_type, Fintype.sum_bool]
  decide

private def gexFixedHalfSum : ℕ :=
  ∑ t : (Bool × Bool) × Bool × Bool × Bool × Bool × Bool,
    let hb := halfFromParam (rest2 t.1) t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
    if t.1.1 = !t.2.2.2.2.2 ∧ t.2.1 = t.2.2.2.2.2 ∧ t.1.2 = !t.2.2.2.2.2 ∧
       (if t.2.2.1 then (-1 : ℤ) else 1) - (if t.2.2.2.1 then -1 else 1) -
         (if t.2.2.2.2.1 then -1 else 1) + (if hb.2 then -1 else 1) = 0
    then 1 else 0

private theorem gexFixed_half_card :
    (Finset.univ.filter fun s : HalfIdx => isGexFixedInt (halfVec2 s)).card = 12 := by
  have hiff : ∀ s : HalfIdx, isGexFixedInt (halfVec2 s) ↔
      s.1 0 = !s.1 6 ∧ s.1 1 = s.1 6 ∧ s.1 2 = !s.1 6 ∧
      (if s.1 3 then (-1 : ℤ) else 1) - (if s.1 4 then -1 else 1) -
        (if s.1 5 then -1 else 1) + (if s.1 7 then -1 else 1) = 0 := by
    intro s; simp only [isGexFixedInt, halfVec2]
    cases s.1 0 <;> cases s.1 1 <;> cases s.1 2 <;> cases s.1 3 <;>
      cases s.1 4 <;> cases s.1 5 <;> cases s.1 6 <;> cases s.1 7 <;> decide
  rw [Finset.card_filter]
  have htr : (∑ s : HalfIdx, if isGexFixedInt (halfVec2 s) then (1 : ℕ) else 0) =
      gexFixedHalfSum := by
    unfold gexFixedHalfSum
    symm; refine Fintype.sum_equiv halfParamEquiv.symm _ _ fun t => ?_
    have h := hiff (halfParamEquiv.symm t)
    rw [halfParamEquiv_b7] at h
    exact if_congr h.symm rfl rfl
  rw [htr]
  have hval : gexFixedHalfSum = 12 := by
    unfold gexFixedHalfSum
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    decide
  exact hval

/--
**Proved:** Both Bourbaki simple-root systems `d4relSimple` and `d4invSimple` lie in `Φ(E₈)` with
Cartan matrix `D4Cartan` (`det = 4`). The lists `d4RelRoots` and `d4InvRoots` each contain `24`
distinct roots of `Φ(E₈)`. Every root of `d4RelRoots` is an exact edge difference `orb8 i - orb8 j`
of squared distance `2` and satisfies `Ω r = -r`. Every root of `d4InvRoots` is fixed by
`W₀, W₁, W₅`, the exact count of `G_ex`-fixed roots across all `240` roots of `E₈` is `24`,
`c₁, c₂ ∈ d4InvRoots` (while `r_A, r_C ∉ d4InvRoots`), and all `24 × 24 = 576` inner products
between `d4RelRoots` and `d4InvRoots` vanish identically.

**Intuition:** Exhibits the exact orthogonal decomposition `D₄^inv ⊕ D₄^rel ⊂ E₈` splitting the
colour-bearing `G_ex`-fixed sector from the 16-cell edge-root sector.
-/
@[unconditional]
theorem d4_inv_oplus_d4_rel_in_e8 :
    D4Cartan.det = 4 ∧
    (∀ i : Fin 4, isE8Root2 (d4relSimple i) ∧ isE8Root2 (d4invSimple i)) ∧
    Matrix.of (fun i j : Fin 4 => ip4 (d4relSimple i) (d4relSimple j) / 4) = D4Cartan ∧
    Matrix.of (fun i j : Fin 4 => ip4 (d4invSimple i) (d4invSimple j) / 4) = D4Cartan ∧
    d4RelRoots.Nodup ∧ d4RelRoots.length = 24 ∧
    d4InvRoots.Nodup ∧ d4InvRoots.length = 24 ∧
    (∀ r ∈ d4RelRoots, isE8Root2 r) ∧
    (∀ r ∈ d4InvRoots, isE8Root2 r) ∧
    (∀ r ∈ d4RelRoots, ∃ i j : Fin 8, sqDistE8 (orb8 i) (orb8 j) = 2 ∧ orb8 i - orb8 j = toQ r) ∧
    (∀ i j : Fin 8, sqDistE8 (orb8 i) (orb8 j) = 2 → ∃ r ∈ d4RelRoots, orb8 i - orb8 j = toQ r) ∧
    (∀ r ∈ d4RelRoots, Omega.mulVec (toQ r) = -toQ r) ∧
    (∀ r ∈ d4InvRoots, isGexFixedVec r) ∧
    (Finset.univ.filter fun α : E8RootIdx => isGexFixedInt (rootVec2 α)).card = 24 ∧
    (∀ α : E8RootIdx, isGexFixedVec (rootVec2 α) ↔ isGexFixedInt (rootVec2 α)) ∧
    c1 ∈ d4InvRoots ∧ c2 ∈ d4InvRoots ∧
    rA ∉ d4InvRoots ∧ rC ∉ d4InvRoots ∧
    (∀ a ∈ d4RelRoots, ∀ b ∈ d4InvRoots, ip4 a b = 0) ∧
    d4RelRoots.length * d4InvRoots.length = 576 := by
  have hdet : D4Cartan.det = 4 := by
    simp [D4Cartan, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have hrelE8 : ∀ r ∈ d4RelRoots, isE8Root2 r := fun r hr =>
    isE8Root2_of_bool r (by
      have h : ∀ v ∈ d4RelRoots, isE8VecBool v = true := by decide
      exact h r hr)
  have hinvE8 : ∀ r ∈ d4InvRoots, isE8Root2 r := fun r hr =>
    isE8Root2_of_bool r (by
      have h : ∀ v ∈ d4InvRoots, isE8VecBool v = true := by decide
      exact h r hr)
  have hsimE8 : ∀ i : Fin 4, isE8Root2 (d4relSimple i) ∧ isE8Root2 (d4invSimple i) := fun i =>
    ⟨isE8Root2_of_bool _ (by fin_cases i <;> decide),
     isE8Root2_of_bool _ (by fin_cases i <;> decide)⟩
  have hcartR : Matrix.of (fun i j : Fin 4 => ip4 (d4relSimple i) (d4relSimple j) / 4) = D4Cartan := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hcartI : Matrix.of (fun i j : Fin 4 => ip4 (d4invSimple i) (d4invSimple j) / 4) = D4Cartan := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have heq : orb8 = orb8Exp := funext orb8_eq_exp
  have hsq : ∀ i j : Fin 8,
      sqDistE8 (orb8Exp i) (orb8Exp j) =
        if i = j then 0 else if i.val + j.val = 7 then 4 else 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [sqDistE8, ipE8, ip4q, Fin.sum_univ_eight, orb8Exp] <;> norm_num
  have hedge_sub : ∀ r ∈ d4RelRoots,
      ∃ i j : Fin 8, sqDistE8 (orb8 i) (orb8 j) = 2 ∧ orb8 i - orb8 j = toQ r := by
    have hZ : ∀ v ∈ d4RelRoots,
        ∃ i j : Fin 8, i ≠ j ∧ i.val + j.val ≠ 7 ∧
        ∀ c : Fin 8, orb8Int3 i c - orb8Int3 j c = 3 * v c := by decide
    intro r hr
    obtain ⟨i, j, h1, h2, h3⟩ := hZ r hr
    refine ⟨i, j, by rw [heq, hsq]; simp [h1, h2], ?_⟩
    rw [heq, orb8Exp_eq_third, orb8Exp_eq_third]
    funext c
    have hc : ((orb8Int3 i c - orb8Int3 j c : ℤ) : ℚ) = ((3 * r c : ℤ) : ℚ) := by
      exact_mod_cast h3 c
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toQ] at hc ⊢
    push_cast at hc ⊢; linarith
  have hedge_sup : ∀ i j : Fin 8, sqDistE8 (orb8 i) (orb8 j) = 2 →
      ∃ r ∈ d4RelRoots, orb8 i - orb8 j = toQ r := by
    intro i j hij
    rw [heq] at hij ⊢
    rw [hsq] at hij
    have hne : i ≠ j := by intro h; subst h; simp at hij
    have hns : i.val + j.val ≠ 7 := by intro h; simp [hne, h] at hij
    have hZ : ∀ a b : Fin 8, a ≠ b → a.val + b.val ≠ 7 →
        ∃ r ∈ d4RelRoots, ∀ c : Fin 8, orb8Int3 a c - orb8Int3 b c = 3 * r c := by decide
    obtain ⟨r, hr, hrc⟩ := hZ i j hne hns
    refine ⟨r, hr, ?_⟩
    rw [orb8Exp_eq_third, orb8Exp_eq_third]
    funext c
    have hc : ((orb8Int3 i c - orb8Int3 j c : ℤ) : ℚ) = ((3 * r c : ℤ) : ℚ) := by
      exact_mod_cast hrc c
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toQ] at hc ⊢
    push_cast at hc ⊢; linarith
  have hOmRel : ∀ r ∈ d4RelRoots, Omega.mulVec (toQ r) = -toQ r := by
    have hz : ∀ r ∈ d4RelRoots, Omega2.mulVec r = (-2 : ℤ) • r := by decide
    intro r hr
    rw [Omega_eq_scale, Matrix.smul_mulVec]
    funext i
    have hi : ((Omega2.mulVec r i) : ℚ) = (-2 : ℚ) * (r i : ℚ) := by
      exact_mod_cast congrFun (hz r hr) i
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.map_apply, toQ] at hi ⊢
    push_cast at hi ⊢; linarith
  have hinvFix : ∀ r ∈ d4InvRoots, isGexFixedVec r := by
    have hz : ∀ r ∈ d4InvRoots, isGexFixedInt r := by decide
    intro r hr; exact (isGexFixed_iff_int r).mpr (hz r hr)
  have hfixCard : (Finset.univ.filter fun α : E8RootIdx => isGexFixedInt (rootVec2 α)).card = 24 := by
    let f : E8RootIdx → ℕ := fun α => if isGexFixedInt (rootVec2 α) then 1 else 0
    have hsplit : (∑ α : E8RootIdx, f α) =
        (∑ x : D8Idx, f (Sum.inl x)) + (∑ s : HalfIdx, f (Sum.inr s)) :=
      Fintype.sum_sum_type f
    have hd : (∑ x : D8Idx, f (Sum.inl x)) = 12 := by
      rw [← gexFixed_d8_card, Finset.card_filter]
      exact Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
    have hh : (∑ s : HalfIdx, f (Sum.inr s)) = 12 := by
      rw [← gexFixed_half_card, Finset.card_filter]
      exact Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
    rw [Finset.card_filter]
    change (∑ α : E8RootIdx, f α) = 24
    rw [hsplit, hd, hh]
  exact ⟨hdet, hsimE8, hcartR, hcartI, by decide, by decide, by decide, by decide,
    hrelE8, hinvE8, hedge_sub, hedge_sup, hOmRel, hinvFix, hfixCard,
    fun α => isGexFixed_iff_int (rootVec2 α),
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Section 4: Arithmetic Weighting Obstruction -/

/--
**Proved:** For the colour triple `{u₀, u₂, u₃}`, the differences satisfy `u₀ - u₃ = c₁ + c₂`
and `u₂ - u₃ = c₂`, and `Ω` fixes both `c₁` and `c₂`. For **every** triple `w₀, w₂, w₃ : ℚ` with
`w₀ + w₂ + w₃ = 1`, setting `c_w = w₀ u₀ + w₂ u₂ + w₃ u₃`, `q_w = u₁ - c_w`, and
`Q_w = q_w + Ω q_w`, we have:
- `q_w - q₃ = -(w₀ - 1/3) • (c₁ + c₂) - (w₂ - 1/3) • c₂`,
- `Ω (q_w - q₃) = q_w - q₃`,
- `Q_w = Q_em + 2 • (q_w - q₃)`,
- `⟨Q_w, c₁⟩ = 2 * (w₂ - w₀)` and `⟨Q_w, c₂⟩ = 2 * (w₃ - w₂)`,
- `⟨Q_w, c₁⟩ = 0 ∧ ⟨Q_w, c₂⟩ = 0 ↔ w₀ = 1/3 ∧ w₂ = 1/3 ∧ w₃ = 1/3`.

**Intuition:** Proves universally that equal weighting `(1/3, 1/3, 1/3)` of the three colour
positions is uniquely forced by exact colour orthogonality of the resulting electric charge.
-/
@[unconditional]
theorem arithmetic_weighting_obstruction :
    u 0 - u 3 = toQ c1 + toQ c2 ∧
    u 2 - u 3 = toQ c2 ∧
    Omega.mulVec (toQ c1) = toQ c1 ∧
    Omega.mulVec (toQ c2) = toQ c2 ∧
    ∀ w0 w2 w3 : ℚ, w0 + w2 + w3 = 1 →
      let cw := w0 • u 0 + w2 • u 2 + w3 • u 3
      let qw := u 1 - cw
      let Qw := qw + Omega.mulVec qw
      qw - q3 = -(w0 - 1 / 3) • (toQ c1 + toQ c2) - (w2 - 1 / 3) • toQ c2 ∧
      Omega.mulVec (qw - q3) = qw - q3 ∧
      Qw = Qem + (2 : ℚ) • (qw - q3) ∧
      ipE8 Qw (toQ c1) = 2 * (w2 - w0) ∧
      ipE8 Qw (toQ c2) = 2 * (w3 - w2) ∧
      (ipE8 Qw (toQ c1) = 0 ∧ ipE8 Qw (toQ c2) = 0 ↔
        w0 = 1 / 3 ∧ w2 = 1 / 3 ∧ w3 = 1 / 3) := by
  have hu03 : u 0 - u 3 = toQ c1 + toQ c2 := by
    funext i; fin_cases i <;> simp [u, toQ, c1, c2] <;> norm_num
  have hu23 : u 2 - u 3 = toQ c2 := by
    funext i; fin_cases i <;> simp [u, toQ, c2] <;> norm_num
  have hOmc1 : Omega.mulVec (toQ c1) = toQ c1 := by
    have hf := (exchange_omega_projector_and_charges).2.2.2.2.1
    rw [Omega, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (hf 2).1, (hf 1).1, (hf 0).1]
  have hOmc2 : Omega.mulVec (toQ c2) = toQ c2 := by
    have hf := (exchange_omega_projector_and_charges).2.2.2.2.1
    rw [Omega, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (hf 2).2, (hf 1).2, (hf 0).2]
  have hOmQ3 : q3 + Omega.mulVec q3 = Qem :=
    (exchange_omega_projector_and_charges).2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hu03, hu23, hOmc1, hOmc2, ?_⟩
  intro w0 w2 w3 hsum
  dsimp only
  have hshift :
      (u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3)) - q3 =
      -(w0 - 1 / 3) • (toQ c1 + toQ c2) - (w2 - 1 / 3) • toQ c2 := by
    rw [← hu03, ← hu23]
    funext i
    simp only [q3, center, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hw3 : w3 = 1 - w0 - w2 := by linarith
    rw [hw3]; ring
  have hOmShift :
      Omega.mulVec ((u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3)) - q3) =
      (u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3)) - q3 := by
    rw [hshift, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_add, hOmc1, hOmc2]
  have hQw :
      (u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3)) +
        Omega.mulVec (u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3)) =
      Qem + (2 : ℚ) • ((u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3)) - q3) := by
    set d := (u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3)) - q3 with hd
    have hsplit : u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3) = q3 + d := by rw [hd]; abel
    rw [hsplit, Matrix.mulVec_add, hOmShift]
    calc (q3 + d) + (Omega.mulVec q3 + d)
        = (q3 + Omega.mulVec q3) + (2 : ℚ) • d := by module
      _ = Qem + (2 : ℚ) • d := by rw [hOmQ3]
  have hQc1 :
      ipE8 ((u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3)) +
            Omega.mulVec (u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3))) (toQ c1) =
      2 * (w2 - w0) := by
    rw [hQw, hshift]
    simp [ipE8, ip4q, Fin.sum_univ_eight, Qem, toQ, c1, c2]
    ring
  have hQc2 :
      ipE8 ((u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3)) +
            Omega.mulVec (u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3))) (toQ c2) =
      2 * (w3 - w2) := by
    rw [hQw, hshift]
    simp [ipE8, ip4q, Fin.sum_univ_eight, Qem, toQ, c1, c2]
    linarith
  have hiff :
      (ipE8 ((u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3)) +
             Omega.mulVec (u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3))) (toQ c1) = 0 ∧
       ipE8 ((u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3)) +
             Omega.mulVec (u 1 - (w0 • u 0 + w2 • u 2 + w3 • u 3))) (toQ c2) = 0) ↔
      w0 = 1 / 3 ∧ w2 = 1 / 3 ∧ w3 = 1 / 3 := by
    rw [hQc1, hQc2]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h2, h3⟩; exact ⟨by linarith, by linarith⟩
  exact ⟨hshift, hOmShift, hQw, hQc1, hQc2, hiff⟩

/-! ## Headline Bundled Theorem -/

/--
**Proved:** Unconditional (`𝒱 = ∅`) headline certificate bundling all four results:
1. the `5` position weights and equal-weight colour-orthogonal endpoint comparisons `(q₃, q₁₁)`,
2. the complete 3-exchange `Ω = W₀ W₁ W₅ = 2 P_ex - I`, complementary charges `(Q_em, Q'_em)`,
   orthogonal norm split, `Y_PS` norm `5/6`, and exact `z = -1` charge census `(8,24,24,16,24,24,8)`,
3. the `8`-point 16-cell orbit `𝒪 = G_ex · q₃` and orthogonal sublattice `D₄^inv ⊕ D₄^rel ⊂ E₈`,
4. the universal arithmetic weighting obstruction (`⟨Q_w, c₁⟩ = ⟨Q_w, c₂⟩ = 0` iff
   `w₀ = w₂ = w₃ = 1/3`).

**Intuition:** Packages the complete complementary arithmetic charge, 16-cell/`D₄²` geometry, and
equal-weight uniqueness certificate as a single unconditional Lean theorem.
-/
@[unconditional]
theorem complementary_charge_d4_and_weighting_headline :
    (∀ i j : Fin 5, ipE8 (u i) (u j) = (if i = j then 1 else 0) - 1 / 5) ∧
    (q3 = q3Exp ∧ q11 = q11Exp ∧ sixYB2 = (3 : ℚ) • (q3 + q11)) ∧
    (Pex * Pex = Pex ∧ Pexᵀ = Pex ∧ Pex.trace = 4 ∧ Omega = (2 : ℚ) • Pex - 1 ∧
      Omega * Omega = 1) ∧
    (q3 + Omega.mulVec q3 = Qem ∧ q11 + Omega.mulVec q11 = QemPrime ∧
      Qem + QemPrime = (1 / 3 : ℚ) • blVec ∧ Qem - QemPrime = toQ rA + toQ rC ∧
      ipE8 Qem Qem = 4 / 3 ∧ ipE8 YPS YPS = 5 / 6) ∧
    ((Finset.univ.filter zNeg).card = 128 ∧
      (Finset.univ.filter fun α : E8RootIdx => zNeg α ∧ (3 : ℚ) * ipE8 Qem (toQ (rootVec2 α)) = 0).card = 16) ∧
    (Function.Injective orb8 ∧
      (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ sqDistE8 (orb8 p.1) (orb8 p.2) = 2).card = 24 ∧
      (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ sqDistE8 (orb8 p.1) (orb8 p.2) = 4).card = 4) ∧
    (D4Cartan.det = 4 ∧ d4RelRoots.length = 24 ∧ d4InvRoots.length = 24 ∧
      (Finset.univ.filter fun α : E8RootIdx => isGexFixedInt (rootVec2 α)).card = 24 ∧
      ∀ a ∈ d4RelRoots, ∀ b ∈ d4InvRoots, ip4 a b = 0) ∧
    (∀ w0 w2 w3 : ℚ, w0 + w2 + w3 = 1 →
      let cw := w0 • u 0 + w2 • u 2 + w3 • u 3
      let qw := u 1 - cw
      let Qw := qw + Omega.mulVec qw
      ipE8 Qw (toQ c1) = 0 ∧ ipE8 Qw (toQ c2) = 0 ↔
        w0 = 1 / 3 ∧ w2 = 1 / 3 ∧ w3 = 1 / 3) := by
  have h1 := position_weights_and_endpoints
  have h2 := exchange_omega_projector_and_charges
  have h3 := qem_charge_census_z_neg
  have h4 := orbit_16cell_geometry
  have h5 := d4_inv_oplus_d4_rel_in_e8
  have h6 := arithmetic_weighting_obstruction
  exact ⟨h1.2.2.1,
    ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨h2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨h3.2.1, h3.2.2.2.2.2.2.1⟩,
    ⟨h4.1, h4.2.1, h4.2.2.1⟩,
    ⟨h5.1, h5.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    fun w0 w2 w3 hs => (h6.2.2.2.2 w0 w2 w3 hs).2.2.2.2.2⟩

end UniversalRelativityCert.Physics.ComplementaryChargeD4AndWeighting
