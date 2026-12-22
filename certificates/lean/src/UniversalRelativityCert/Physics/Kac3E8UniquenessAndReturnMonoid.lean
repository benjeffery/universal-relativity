import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Physics.E8LorentzAndSMCentralizerDescent

set_option autoImplicit false

/-!
# Complete Kac Order-3 `E₈` Classification, Uniqueness & Return-Monoid Comparison

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of three exact packages:
1. **Complete Kac Order-3 Classification of `E₈`:** Defines the sequential affine `Ẽ₈`
   simple roots `α₀..α₈` (`0-1-2-3-4-5-6-7`, branch `5-8`) and exact Kac marks
   `a = ![1, 2, 3, 4, 5, 6, 4, 2, 3]` (`∑ a_i = 30`, `∑ a_i α_i = 0`, `det C_fin = 1`,
   `C_aff * a = 0`). Exhaustively classifies ALL `s : Fin 9 → ℕ` with `∑ a_i s_i = 3`:
   there are `5` solutions total (`1` non-primitive `(3, 0, …, 0)` with `gcd = 3` and
   **EXACTLY `4` primitive** solutions `K1..K4`). Using the exact fundamental coweights
   `ω₂^∨, ω₈^∨, ω₁^∨, ω₇^∨` in `2×`-scaled `R8` coordinates, verifies directly on all `240`
   roots of `e8Roots` (reused from `E8LorentzAndSMCentralizerDescent`):
   - `K1` (`s₂ = 1`, `E₆ × A₂`): `78 / 81 / 81` (`72 + 6`, `dim 𝔤₀ = 86`),
   - `K2` (`s₈ = 1`, `A₈ = SU(9)`): `72 / 84 / 84` (`dim 𝔤₀ = 80`),
   - `K3` (`s₀ = s₁ = 1`, `E₇ × U(1)`): `126 / 57 / 57` (`56 + 1`, `dim 𝔤₀ = 134`),
   - `K4` (`s₀ = s₇ = 1`, `D₇ × U(1)`): `84 / 78 / 78` (`64 + 14`, `dim 𝔤₀ = 92`),
   plus the Dynkin node-deletion distinction separating `s₂ = 1` (`E₆ × A₂`) from `s₈ = 1`
   (`A₈`), and the general no-`D₄`-star theorem ruling out `SO(10) ⊂ A_n`.
2. **Chiral `SO(10)`/`SU(5)` Index & Cubic Anomalies Across All 4 Kac-3 Gradings:**
   Encodes the exact irrep decompositions of `𝔤₁` for `K1..K4` and computes exact cubic
   weight-sum anomalies directly over `e8Roots`:
   - `K1` (`E₆ × A₂`): `SO(10)` `3×16 + 3×10 + 3×1` (net `+3`), `SU(5)`
     `3×10 + 3×5 + 6×5̄ + 6×1` (`N₁₀ - N₁₀̄ = +3`, `N₅̄ - N₅ = +3`, `A(SU(5)³) = 0`),
     `E₆³ = SO(10)³ = mixed = 0`, and `A(SU(3)_F³) = +27 ≠ 0` on `(27, 3)` (`-27` on `𝔤₂`).
   - `K2` (`SU(9)`): `Λ³(9) = 4×10 + 1×10̄ + 6×5 + 4×1` (`N₁₀ - N₁₀̄ = +3`,
     `N₅̄ - N₅ = -6 ≠ +3`, `A(SU(5)³) = +9`, `A(SU(9)³) = +9`), independently verified
     via the exact `9`-dim weight-cube sum `∑_{i<j<k} (h_i + h_j + h_k)³ = -54 = -6 × 9`.
   - `K3` (`E₇ × U(1)`): `SO(10)` `1×16 + 1×16̄ + 2×10 + 5×1` (net `0`), `∑ Q = 54`,
     `∑ Q³ = 48`.
   - `K4` (`SO(14) × U(1)`): `SO(10)` `2×16 + 2×16̄ + 1×10 + 4×1` (net `0`), `∑ Q = 36`,
     `∑ Q³ = -48`.
   Proves uniqueness: among all `4` primitive Kac-3 gradings of `E₈`, **only `K1`** is
   simultaneously chiral (`N₁₀ - N₁₀̄ = N₅̄ - N₅ ≠ 0`) and `SU(5)³`-anomaly-free, forcing
   `N_g = 3`.
3. **Free Return Monoid `{L, R}*` vs. `SL₂(ℤ)` / `SO⁺(1, 2)` & Non-Invertible `{A₀, A₁}*`:**
   Proves **all-length** injectivity (`Function.Injective evalLR`), `det = 1`, non-negative
   entries, and `tr ≥ 2` (hence zero elliptic elements) for every word in `{L, R}*`.
   Proves the inversion-collapse and braid relations `R⁻¹ L R⁻¹ = L R⁻¹ L = S`,
   `S² = -I`, `U³ = (U')³ = -I`, `tr U = 1` for `U = S R`, `U' = R S`. On the `sl₂(ℤ)`
   basis `(H, E, F)`, proves the Killing Gram matrix has `det G = -2` and
   `charpoly = (X - 2)(X - 1)(X + 1)` (signature `(2, 1)`), every `w ∈ {L, R}*` fixes
   `X_w = 2w - tr(w)I` with `tr(X_w²) = 2(tr(w)² - 4) ≥ 0` (null or spacelike, never
   timelike), while `U = S R` fixes the **timelike** vector `X_U = H + 2E - 2F`
   (`tr(X_U²) = -6 < 0`, while `-H + 2E - 2F` is fixed by `U' = R S`, not `U`). Finally
   proves **all-length** injectivity and `det = 2^{|w|}` for the non-invertible binary-shift
   monoid `{A₀, A₁}*`.

**Intuition:** Every primitive inner order-3 grading of `E₈` is exhaustively accounted for,
isolating `K1 = E₆ × A₂` as the unique chiral `SU(5)³`-anomaly-free 3-generation grading
(while flagging `SU(3)_F³ = +27`); independently, the bare non-invertible return monoid
`{L, R}*` is strictly free and hyperbolic/parabolic (`tr ≥ 2`, non-timelike adjoint axis),
so elliptic order-3 torsion `U = S R` (`tr = 1`, timelike axis) arises only after adjoining
inversion to reach `SL₂(ℤ)`.

* **Scope:** Kernel proofs cover all `s : Fin 9 → ℕ` with `∑ a_i s_i = 3`, the full
  `240`-root `E₈` lattice in `2×`-scaled `R8` coordinates, exact cubic weight sums for
  `K1..K4`, the `A_n` no-`D₄`-star theorem, and all-length words `w : List Bool` in
  `{L, R}*` and `{A₀, A₁}*`. Selecting `E₈` as the ambient root system, adjoining matrix
  inversion to `{L, R}*` to obtain `SL₂(ℤ)` and elliptic torsion `U = S R`, choosing
  chirality `𝔤₁` vs. `𝔤₂`, and resolving `A(SU(3)_F³) = +27` remain external to this
  certificate.
-/

namespace UniversalRelativityCert.Physics.Kac3E8UniquenessAndReturnMonoid

open scoped BigOperators Matrix
open Polynomial
open UniversalRelativityCert.Physics.E8LorentzAndSMCentralizerDescent

/-!
## Section 0: Fast `240`-Root Slicing Helpers
-/

/--
Exact `E₈` inner product `ip4 u v / 4` on `2×`-scaled `ℤ⁸` coordinates.
-/
def ipE8 (u v : R8) : ℤ := ip4 u v / 4

private lemma list_split4 (l : List R8) (n : ℕ) :
    l = l.take n ++ ((l.drop n).take n ++ ((l.drop (2 * n)).take n ++ l.drop (3 * n))) := by
  have h1 : (l.drop (2 * n)).take n ++ l.drop (3 * n) = l.drop (2 * n) := by
    have : l.drop (3 * n) = (l.drop (2 * n)).drop n := by rw [List.drop_drop]; congr 1; omega
    rw [this, List.take_append_drop]
  have h2 : (l.drop n).take n ++ l.drop (2 * n) = l.drop n := by
    have : l.drop (2 * n) = (l.drop n).drop n := by rw [List.drop_drop]; congr 1; omega
    rw [this, List.take_append_drop]
  rw [h1, h2, List.take_append_drop]

private lemma e8_countP_eq_slices (p : R8 → Bool) :
    e8Roots.countP p =
      (d8Roots.take 28).countP p + ((d8Roots.drop 28).take 28).countP p +
      ((d8Roots.drop 56).take 28).countP p + (d8Roots.drop 84).countP p +
      ((halfRoots.take 32).countP p + ((halfRoots.drop 32).take 32).countP p +
      ((halfRoots.drop 64).take 32).countP p + (halfRoots.drop 96).countP p) := by
  have hd := list_split4 d8Roots 28
  have hh := list_split4 halfRoots 32
  norm_num at hd hh
  show (d8Roots ++ halfRoots).countP p = _
  rw [List.countP_append]
  conv_lhs => rw [hd, hh]
  simp only [List.countP_append]; omega

private lemma e8_all_eq_slices (p : R8 → Bool)
    (hd0 : (d8Roots.take 28).all p = true) (hd1 : ((d8Roots.drop 28).take 28).all p = true)
    (hd2 : ((d8Roots.drop 56).take 28).all p = true) (hd3 : (d8Roots.drop 84).all p = true)
    (hh0 : (halfRoots.take 32).all p = true) (hh1 : ((halfRoots.drop 32).take 32).all p = true)
    (hh2 : ((halfRoots.drop 64).take 32).all p = true) (hh3 : (halfRoots.drop 96).all p = true) :
    e8Roots.all p = true := by
  have hd := list_split4 d8Roots 28
  have hh := list_split4 halfRoots 32
  norm_num at hd hh
  show (d8Roots ++ halfRoots).all p = true
  rw [List.all_append, hd, hh]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨hd0, hd1, hd2, hd3⟩, ⟨hh0, hh1, hh2, hh3⟩⟩

private lemma e8_sum_eq_slices (f : R8 → ℤ) :
    (e8Roots.map f).sum =
      ((d8Roots.take 28).map f).sum + (((d8Roots.drop 28).take 28).map f).sum +
      (((d8Roots.drop 56).take 28).map f).sum + ((d8Roots.drop 84).map f).sum +
      (((halfRoots.take 32).map f).sum + (((halfRoots.drop 32).take 32).map f).sum +
      (((halfRoots.drop 64).take 32).map f).sum + ((halfRoots.drop 96).map f).sum) := by
  have hd := list_split4 d8Roots 28
  have hh := list_split4 halfRoots 32
  norm_num at hd hh
  show ((d8Roots ++ halfRoots).map f).sum = _
  rw [List.map_append, List.sum_append]
  conv_lhs => rw [hd, hh]
  simp only [List.map_append, List.sum_append]; omega

/-!
## Section 1: Complete Kac Order-3 Classification of `E₈`
-/

/--
Exact sequential affine `Ẽ₈` Kac marks `a = (1, 2, 3, 4, 5, 6, 4, 2, 3)`.
-/
def kacMark : Fin 9 → ℕ := ![1, 2, 3, 4, 5, 6, 4, 2, 3]

/--
Sequential affine `Ẽ₈` simple roots (`0-1-2-3-4-5-6-7`, branch `5-8`) in `2×`-scaled `ℤ⁸`.
-/
def affineE8Alpha : Fin 9 → R8
  | 0 => ⟨-2, 0, 0, 0, 0, 0, 0, -2⟩
  | 1 => ⟨0, 0, 0, 0, 0, 0, -2, 2⟩
  | 2 => ⟨0, 0, 0, 0, 0, -2, 2, 0⟩
  | 3 => ⟨0, 0, 0, 0, -2, 2, 0, 0⟩
  | 4 => ⟨0, 0, 0, -2, 2, 0, 0, 0⟩
  | 5 => ⟨0, 0, -2, 2, 0, 0, 0, 0⟩
  | 6 => ⟨0, -2, 2, 0, 0, 0, 0, 0⟩
  | 7 => ⟨1, 1, -1, -1, -1, -1, -1, -1⟩
  | 8 => ⟨0, 2, 2, 0, 0, 0, 0, 0⟩

/--
Exact fundamental coweights `ω₁^∨, ω₂^∨, ω₇^∨, ω₈^∨` in `2×`-scaled `ℤ⁸`.
-/
def omegaV1 : R8 := ⟨2, 0, 0, 0, 0, 0, 0, 2⟩
def omegaV2 : R8 := ⟨4, 0, 0, 0, 0, 0, 2, 2⟩
def omegaV7 : R8 := ⟨4, 0, 0, 0, 0, 0, 0, 0⟩
def omegaV8 : R8 := ⟨5, 1, 1, 1, 1, 1, 1, 1⟩

/--
The `5` non-negative integer solutions to `∑ i, kacMark i * s i = 3`.
-/
def kac3Triv : Fin 9 → ℕ := ![3, 0, 0, 0, 0, 0, 0, 0, 0]
def kac3K1 : Fin 9 → ℕ := ![0, 0, 1, 0, 0, 0, 0, 0, 0]
def kac3K2 : Fin 9 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 1]
def kac3K3 : Fin 9 → ℕ := ![1, 1, 0, 0, 0, 0, 0, 0, 0]
def kac3K4 : Fin 9 → ℕ := ![1, 0, 0, 0, 0, 0, 0, 1, 0]

/--
Primitivity predicate (`gcd (s 0, …, s 8) = 1`) for Kac tuples.
-/
def IsPrimitiveKac (s : Fin 9 → ℕ) : Prop :=
  ∀ d : ℕ, (∀ i : Fin 9, d ∣ s i) → d = 1

/--
Finite `E₈` Cartan matrix `C_{ij} = ⟨α_{i+1}, α_{j+1}⟩`.
-/
def e8CartanFin : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j => ipE8 (affineE8Alpha i.succ) (affineE8Alpha j.succ)

/--
Affine `Ẽ₈` Cartan matrix `C^aff_{ij} = ⟨α_i, α_j⟩`.
-/
def e8CartanAff : Matrix (Fin 9) (Fin 9) ℤ :=
  fun i j => ipE8 (affineE8Alpha i) (affineE8Alpha j)

/--
Exact mod-3 grading slice `𝔤_r` of `e8Roots` induced by a coweight `w`.
-/
def kacGrade3Slice (w : R8) (r : ℤ) : List R8 :=
  e8Roots.filter (fun α => ipE8 w α % 3 == r)

private def e8CartanL : Matrix (Fin 8) (Fin 8) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     -1/2, 1, 0, 0, 0, 0, 0, 0;
     0, -2/3, 1, 0, 0, 0, 0, 0;
     0, 0, -3/4, 1, 0, 0, 0, 0;
     0, 0, 0, -4/5, 1, 0, 0, 0;
     0, 0, 0, 0, -5/6, 1, 0, 0;
     0, 0, 0, 0, 0, -6/7, 1, 0;
     0, 0, 0, 0, -5/6, -5/7, -5/8, 1]

private def e8CartanU : Matrix (Fin 8) (Fin 8) ℚ :=
  !![2, -1, 0, 0, 0, 0, 0, 0;
     0, 3/2, -1, 0, 0, 0, 0, 0;
     0, 0, 4/3, -1, 0, 0, 0, 0;
     0, 0, 0, 5/4, -1, 0, 0, 0;
     0, 0, 0, 0, 6/5, -1, 0, -1;
     0, 0, 0, 0, 0, 7/6, -1, -5/6;
     0, 0, 0, 0, 0, 0, 8/7, -5/7;
     0, 0, 0, 0, 0, 0, 0, 1/8]

/--
**Proved:** Exact affine `Ẽ₈` Coxeter sum `30`, null relation `∑ a_i α_i = 0`, finite
Cartan determinant `1`, affine Cartan determinant `0`, and fundamental coweight dualities
`⟨ω_k^∨, α_j⟩ ≡ s_j (mod 3)`.

**Intuition:** Certifies that the explicit `2×`-scaled simple roots and coweights realize
the affine `Ẽ₈` Kac diagram faithfully.
-/
@[unconditional]
theorem affine_e8_marks_null_relation_and_coweights :
    (∑ i : Fin 9, kacMark i = 30) ∧
    (∀ i : Fin 9, ∑ j : Fin 9, e8CartanAff i j * (kacMark j : ℤ) = 0) ∧
    (∑ i : Fin 9, (kacMark i : ℤ) * (affineE8Alpha i).x0 = 0 ∧
     ∑ i : Fin 9, (kacMark i : ℤ) * (affineE8Alpha i).x1 = 0 ∧
     ∑ i : Fin 9, (kacMark i : ℤ) * (affineE8Alpha i).x2 = 0 ∧
     ∑ i : Fin 9, (kacMark i : ℤ) * (affineE8Alpha i).x3 = 0 ∧
     ∑ i : Fin 9, (kacMark i : ℤ) * (affineE8Alpha i).x4 = 0 ∧
     ∑ i : Fin 9, (kacMark i : ℤ) * (affineE8Alpha i).x5 = 0 ∧
     ∑ i : Fin 9, (kacMark i : ℤ) * (affineE8Alpha i).x6 = 0 ∧
     ∑ i : Fin 9, (kacMark i : ℤ) * (affineE8Alpha i).x7 = 0) ∧
    (∀ i : Fin 9, ipE8 (affineE8Alpha i) (affineE8Alpha i) = 2) ∧
    e8CartanFin.det = 1 ∧
    e8CartanAff.det = 0 ∧
    (∀ i : Fin 9, ipE8 omegaV2 (affineE8Alpha i) % 3 = (kac3K1 i : ℤ) % 3) ∧
    (∀ i : Fin 9, ipE8 omegaV8 (affineE8Alpha i) % 3 = (kac3K2 i : ℤ) % 3) ∧
    (∀ i : Fin 9, ipE8 omegaV1 (affineE8Alpha i) % 3 = (kac3K3 i : ℤ) % 3) ∧
    (∀ i : Fin 9, ipE8 omegaV7 (affineE8Alpha i) % 3 = (kac3K4 i : ℤ) % 3) := by
  have hdetFin : e8CartanFin.det = 1 := by
    have hLU : e8CartanFin.map (Int.cast : ℤ → ℚ) = e8CartanL * e8CartanU := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [e8CartanFin, e8CartanL, e8CartanU, Matrix.mul_apply, Fin.sum_univ_eight,
          ipE8, ip4, affineE8Alpha] <;> norm_num
    have hLtri : e8CartanL.IsLowerTriangular := by
      intro i j hij
      have hlt : i.val < j.val := hij
      fin_cases i <;> fin_cases j <;>
        first | (exfalso; dsimp only at hlt; omega) | rfl
    have hUtri : e8CartanU.IsUpperTriangular := by
      intro i j hij
      have hlt : j.val < i.val := hij
      fin_cases i <;> fin_cases j <;>
        first | (exfalso; dsimp only at hlt; omega) | rfl
    have hdetL : e8CartanL.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular _ hLtri, Fin.prod_univ_eight]
      change (1 : ℚ) * 1 * 1 * 1 * 1 * 1 * 1 * 1 = 1
      norm_num
    have hdetU : e8CartanU.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hUtri, Fin.prod_univ_eight]
      change (2 : ℚ) * (3 / 2) * (4 / 3) * (5 / 4) * (6 / 5) * (7 / 6) * (8 / 7) * (1 / 8) = 1
      norm_num
    have hq : ((e8CartanFin.det : ℤ) : ℚ) = 1 := by
      have hcast : ((Int.castRingHom ℚ).mapMatrix e8CartanFin).det =
          (Int.castRingHom ℚ) e8CartanFin.det :=
        ((Int.castRingHom ℚ).map_det e8CartanFin).symm
      rw [show ((e8CartanFin.det : ℤ) : ℚ) = (Int.castRingHom ℚ) e8CartanFin.det from rfl,
        ← hcast, show (Int.castRingHom ℚ).mapMatrix e8CartanFin =
          e8CartanFin.map (Int.cast : ℤ → ℚ) from rfl,
        hLU, Matrix.det_mul, hdetL, hdetU, one_mul]
    exact_mod_cast hq
  have hnull : ∀ i : Fin 9, ∑ j : Fin 9, e8CartanAff i j * (kacMark j : ℤ) = 0 := by
    intro i
    rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
    fin_cases i <;>
      simp [e8CartanAff, kacMark, ipE8, ip4, affineE8Alpha]
  have hdetAff : e8CartanAff.det = 0 := by
    have hmul : e8CartanAff.mulVec (fun j => (kacMark j : ℤ)) = 0 := by
      ext i; exact hnull i
    by_contra hne
    have h0 := congrArg (e8CartanAff.adjugate.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    have hk0 : (e8CartanAff.det • fun j => (kacMark j : ℤ)) 0 = 0 := congrFun h0 0
    simp only [Pi.smul_apply, smul_eq_mul, kacMark, Matrix.cons_val_zero, Nat.cast_one,
      mul_one] at hk0
    exact hne hk0
  exact ⟨by decide, hnull,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    fun i => by fin_cases i <;> decide,
    hdetFin, hdetAff,
    fun i => by fin_cases i <;> decide,
    fun i => by fin_cases i <;> decide,
    fun i => by fin_cases i <;> decide,
    fun i => by fin_cases i <;> decide⟩

/--
**Proved:** Exhaustive classification of ALL `s : Fin 9 → ℕ` satisfying `∑ i, kacMark i * s i = 3`:
there are exactly `5` solutions (`kac3Triv`, `kac3K1`, `kac3K2`, `kac3K3`, `kac3K4`), and
adding primitivity (`gcd = 1`) eliminates `kac3Triv = (3, 0, …, 0)` and leaves **EXACTLY `4`**
primitive solutions `{K1, K2, K3, K4}`.

**Intuition:** Every inner order-3 automorphism of `E₈` is conjugate to one of exactly four
Kac diagrams: `K1 (s₂=1, E₆×A₂)`, `K2 (s₈=1, A₈)`, `K3 (s₀=s₁=1, E₇×U(1))`, `K4 (s₀=s₇=1, D₇×U(1))`.
-/
@[unconditional]
theorem kac3_exhaustive_classification (s : Fin 9 → ℕ) :
    ((∑ i : Fin 9, kacMark i * s i = 3) ↔
      s = kac3Triv ∨ s = kac3K1 ∨ s = kac3K2 ∨ s = kac3K3 ∨ s = kac3K4) ∧
    ((∑ i : Fin 9, kacMark i * s i = 3 ∧ IsPrimitiveKac s) ↔
      s = kac3K1 ∨ s = kac3K2 ∨ s = kac3K3 ∨ s = kac3K4) := by
  have hall : (∑ i : Fin 9, kacMark i * s i = 3) ↔
      s = kac3Triv ∨ s = kac3K1 ∨ s = kac3K2 ∨ s = kac3K3 ∨ s = kac3K4 := by
    constructor
    · intro hsum
      have hexp : s 0 + (2 * s 1 + (3 * s 2 + (4 * s 3 + (5 * s 4 + (6 * s 5 +
          (4 * s 6 + (2 * s 7 + 3 * s 8))))))) = 3 := by
        simpa [Fin.sum_univ_succ, kacMark] using hsum
      have h3 : s 3 = 0 := by omega
      have h4 : s 4 = 0 := by omega
      have h5 : s 5 = 0 := by omega
      have h6 : s 6 = 0 := by omega
      have h2_le : s 2 ≤ 1 := by omega
      have h8_le : s 8 ≤ 1 := by omega
      have h1_le : s 1 ≤ 1 := by omega
      have h7_le : s 7 ≤ 1 := by omega
      interval_cases h2 : s 2 <;> interval_cases h8 : s 8 <;>
        interval_cases h1 : s 1 <;> interval_cases h7 : s 7
      · exact Or.inl (by funext i; fin_cases i <;> dsimp [kac3Triv] <;> omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (by funext i; fin_cases i <;> dsimp [kac3K4] <;> omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (by funext i; fin_cases i <;> dsimp [kac3K3] <;> omega))))
      · omega
      · exact Or.inr (Or.inr (Or.inl
          (by funext i; fin_cases i <;> dsimp [kac3K2] <;> omega)))
      · omega
      · omega
      · omega
      · exact Or.inr (Or.inl
          (by funext i; fin_cases i <;> dsimp [kac3K1] <;> omega))
      all_goals omega
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
  have htriv_not_prim : ¬ IsPrimitiveKac kac3Triv := by
    intro h
    have h3 : (3 : ℕ) = 1 := h 3 (fun i => by fin_cases i <;> decide)
    omega
  have hpK1 : IsPrimitiveKac kac3K1 := fun d hd => Nat.dvd_one.mp (hd 2)
  have hpK2 : IsPrimitiveKac kac3K2 := fun d hd => Nat.dvd_one.mp (hd 8)
  have hpK3 : IsPrimitiveKac kac3K3 := fun d hd => Nat.dvd_one.mp (hd 0)
  have hpK4 : IsPrimitiveKac kac3K4 := fun d hd => Nat.dvd_one.mp (hd 0)
  refine ⟨hall, ?_⟩
  constructor
  · rintro ⟨hs, hp⟩
    rcases hall.mp hs with rfl | rfl | rfl | rfl | rfl
    · exact absurd hp htriv_not_prim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨hall.mpr (Or.inr (Or.inl rfl)), hpK1⟩
    · exact ⟨hall.mpr (Or.inr (Or.inr (Or.inl rfl))), hpK2⟩
    · exact ⟨hall.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hpK3⟩
    · exact ⟨hall.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hpK4⟩

/--
**Proved:** All `5` Kac-3 coefficient tuples (`kac3Triv`, `kac3K1`, `kac3K2`, `kac3K3`,
`kac3K4`) are pairwise distinct functions `Fin 9 → ℕ`.

**Intuition:** Guarantees no two listed Kac-3 solutions collapse to the same diagram.
-/
@[unconditional]
theorem kac3_five_solutions_distinct :
    kac3Triv ≠ kac3K1 ∧ kac3Triv ≠ kac3K2 ∧ kac3Triv ≠ kac3K3 ∧ kac3Triv ≠ kac3K4 ∧
    kac3K1 ≠ kac3K2 ∧ kac3K1 ≠ kac3K3 ∧ kac3K1 ≠ kac3K4 ∧
    kac3K2 ≠ kac3K3 ∧ kac3K2 ≠ kac3K4 ∧ kac3K3 ≠ kac3K4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrFun h 0; simp [kac3Triv, kac3K1] at this
  · intro h; have := congrFun h 0; simp [kac3Triv, kac3K2] at this
  · intro h; have := congrFun h 0; simp [kac3Triv, kac3K3] at this
  · intro h; have := congrFun h 0; simp [kac3Triv, kac3K4] at this
  · intro h; have := congrFun h 2; simp [kac3K1, kac3K2] at this
  · intro h; have := congrFun h 2; simp [kac3K1, kac3K3] at this
  · intro h; have := congrFun h 2; simp [kac3K1, kac3K4] at this
  · intro h; have := congrFun h 8; simp [kac3K2, kac3K3] at this
  · intro h; have := congrFun h 8; simp [kac3K2, kac3K4] at this
  · intro h; have := congrFun h 1; simp [kac3K3, kac3K4] at this

/--
**Proved:** Exact `240`-root grade `(𝔤₀, 𝔤₁, 𝔤₂)` counts, `dim 𝔤₀`, `E₆ × A₂` split,
`K3`/`K4` `U(1)` splits, Dynkin node-deletion distinction (`s₂ = 1` vs. `s₈ = 1`), and
`e8Roots` length / negation closure reused directly from `e8_roots_240_valid`.

**Intuition:** Verifies the root counts `78/81/81`, `72/84/84`, `126/57/57`, and `84/78/78`
across all `240` `E₈` roots and separates the branched `E₆ × A₂` diagram from the path `A₈`.
-/
@[unconditional]
theorem kac3_four_gradings_root_counts_240 :
    (∀ α ∈ e8Roots, 4 ∣ ip4 omegaV2 α ∧ 4 ∣ ip4 omegaV8 α ∧
      4 ∣ ip4 omegaV1 α ∧ 4 ∣ ip4 omegaV7 α) ∧
    (kacGrade3Slice omegaV2 0).length = 78 ∧
    (kacGrade3Slice omegaV2 1).length = 81 ∧
    (kacGrade3Slice omegaV2 2).length = 81 ∧
    (kacGrade3Slice omegaV2 0).length + 8 = 86 ∧
    e8Roots.countP (fun α => ip4 (affineE8Alpha 0) α == 0 && ip4 (affineE8Alpha 1) α == 0) = 72 ∧
    e8Roots.countP (fun α => ipE8 omegaV2 α % 3 == 0 &&
      !(ip4 (affineE8Alpha 0) α == 0 && ip4 (affineE8Alpha 1) α == 0)) = 6 ∧
    (kacGrade3Slice omegaV8 0).length = 72 ∧
    (kacGrade3Slice omegaV8 1).length = 84 ∧
    (kacGrade3Slice omegaV8 2).length = 84 ∧
    (kacGrade3Slice omegaV8 0).length + 8 = 80 ∧
    (kacGrade3Slice omegaV1 0).length = 126 ∧
    (kacGrade3Slice omegaV1 1).length = 57 ∧
    (kacGrade3Slice omegaV1 2).length = 57 ∧
    (kacGrade3Slice omegaV1 0).length + 8 = 134 ∧
    e8Roots.countP (fun α => ipE8 omegaV1 α == 1) = 56 ∧
    e8Roots.countP (fun α => ipE8 omegaV1 α == -2) = 1 ∧
    (kacGrade3Slice omegaV7 0).length = 84 ∧
    (kacGrade3Slice omegaV7 1).length = 78 ∧
    (kacGrade3Slice omegaV7 2).length = 78 ∧
    (kacGrade3Slice omegaV7 0).length + 8 = 92 ∧
    e8Roots.countP (fun α => ipE8 omegaV7 α == 1) = 64 ∧
    e8Roots.countP (fun α => ipE8 omegaV7 α == -2) = 14 ∧
    (e8CartanAff.submatrix (fun i : Fin 8 => if i.val < 2 then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)
      (fun j : Fin 8 => if j.val < 2 then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩) |>
      fun M => (Finset.univ.filter (fun j : Fin 8 => M 4 j = -1)).card = 3) ∧
    (∀ i : Fin 8, (Finset.univ.filter (fun j : Fin 8 =>
      e8CartanAff ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = -1)).card ≤ 2) ∧
    (e8Roots.length = 240 ∧ ∀ α ∈ e8Roots, neg8 α ∈ e8Roots) := by
  have hint_all : e8Roots.all (fun α =>
      ip4 omegaV2 α % 4 == 0 && ip4 omegaV8 α % 4 == 0 &&
      ip4 omegaV1 α % 4 == 0 && ip4 omegaV7 α % 4 == 0) = true :=
    e8_all_eq_slices _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hint : ∀ α ∈ e8Roots, 4 ∣ ip4 omegaV2 α ∧ 4 ∣ ip4 omegaV8 α ∧
      4 ∣ ip4 omegaV1 α ∧ 4 ∣ ip4 omegaV7 α := by
    intro α hα
    have h := List.all_eq_true.mp hint_all α hα
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨Int.dvd_of_emod_eq_zero h.1.1.1, Int.dvd_of_emod_eq_zero h.1.1.2,
      Int.dvd_of_emod_eq_zero h.1.2, Int.dvd_of_emod_eq_zero h.2⟩
  have hk1_0 : (kacGrade3Slice omegaV2 0).length = 78 := by
    unfold kacGrade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hk1_1 : (kacGrade3Slice omegaV2 1).length = 81 := by
    unfold kacGrade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hk1_2 : (kacGrade3Slice omegaV2 2).length = 81 := by
    unfold kacGrade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hk2_0 : (kacGrade3Slice omegaV8 0).length = 72 := by
    unfold kacGrade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hk2_1 : (kacGrade3Slice omegaV8 1).length = 84 := by
    unfold kacGrade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hk2_2 : (kacGrade3Slice omegaV8 2).length = 84 := by
    unfold kacGrade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hk3_0 : (kacGrade3Slice omegaV1 0).length = 126 := by
    unfold kacGrade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hk3_1 : (kacGrade3Slice omegaV1 1).length = 57 := by
    unfold kacGrade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hk3_2 : (kacGrade3Slice omegaV1 2).length = 57 := by
    unfold kacGrade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hk4_0 : (kacGrade3Slice omegaV7 0).length = 84 := by
    unfold kacGrade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hk4_1 : (kacGrade3Slice omegaV7 1).length = 78 := by
    unfold kacGrade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hk4_2 : (kacGrade3Slice omegaV7 2).length = 78 := by
    unfold kacGrade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  exact ⟨hint, hk1_0, hk1_1, hk1_2, by rw [hk1_0],
    by rw [e8_countP_eq_slices]; decide, by rw [e8_countP_eq_slices]; decide,
    hk2_0, hk2_1, hk2_2, by rw [hk2_0],
    hk3_0, hk3_1, hk3_2, by rw [hk3_0],
    by rw [e8_countP_eq_slices]; decide, by rw [e8_countP_eq_slices]; decide,
    hk4_0, hk4_1, hk4_2, by rw [hk4_0],
    by rw [e8_countP_eq_slices]; decide, by rw [e8_countP_eq_slices]; decide,
    by decide, by decide, ⟨e8_roots_240_valid.2.2.1, e8_roots_240_valid.2.2.2.2.2⟩⟩

/-!
## Section 2: Chiral `SO(10)`/`SU(5)` Index, Cubic Anomalies & Uniqueness Across `K1..K4`
-/

/--
Exact `SO(10)` and `SU(5)` irrep multiplicity ledger for `𝔤₁` of each Kac-3 grading.
-/
structure Kac3Spectrum where
  so10_n16 : ℕ
  so10_n16bar : ℕ
  so10_n10 : ℕ
  so10_n1 : ℕ
  su5_n10 : ℕ
  su5_n10bar : ℕ
  su5_n5 : ℕ
  su5_n5bar : ℕ
  su5_n1 : ℕ
  deriving DecidableEq, Repr

/--
`K1` (`E₆ × A₂`): `SO(10) = 3×16 + 3×10 + 3×1`, `SU(5) = 3×10 + 3×5 + 6×5̄ + 6×1`.
-/
def specK1 : Kac3Spectrum := ⟨3, 0, 3, 3, 3, 0, 3, 6, 6⟩

/--
`K2` (`A₈ = SU(9)`): `Λ³(9) → SU(5) = 4×10 + 1×10̄ + 6×5 + 4×1` (no `SO(10) ⊂ A₈`).
-/
def specK2 : Kac3Spectrum := ⟨0, 0, 0, 0, 4, 1, 6, 0, 4⟩

/--
`K3` (`E₇ × U(1)`): `SO(10) = 1×16 + 1×16̄ + 2×10 + 5×1`, `SU(5) = 1×10 + 1×10̄ + 3×5 + 3×5̄ + 7×1`.
-/
def specK3 : Kac3Spectrum := ⟨1, 1, 2, 5, 1, 1, 3, 3, 7⟩

/--
`K4` (`D₇ × U(1)`): `SO(10) = 2×16 + 2×16̄ + 1×10 + 4×1`, `SU(5) = 2×10 + 2×10̄ + 3×5 + 3×5̄ + 8×1`.
-/
def specK4 : Kac3Spectrum := ⟨2, 2, 1, 4, 2, 2, 3, 3, 8⟩

/--
Net chiral `SO(10)` index `N₁₆ - N₁₆̄`.
-/
def Kac3Spectrum.so10ChiralIdx (s : Kac3Spectrum) : ℤ := (s.so10_n16 : ℤ) - (s.so10_n16bar : ℤ)

/--
Net chiral `SU(5)` `10`-plet index `N₁₀ - N₁₀̄`.
-/
def Kac3Spectrum.su5Idx10 (s : Kac3Spectrum) : ℤ := (s.su5_n10 : ℤ) - (s.su5_n10bar : ℤ)

/--
Net chiral `SU(5)` `5̄`-plet index `N₅̄ - N₅`.
-/
def Kac3Spectrum.su5Idx5bar (s : Kac3Spectrum) : ℤ := (s.su5_n5bar : ℤ) - (s.su5_n5 : ℤ)

/--
Exact `SU(5)³` cubic anomaly coefficient `(N₁₀ - N₁₀̄) + (N₅ - N₅̄)`.
-/
def Kac3Spectrum.su5CubicAnom (s : Kac3Spectrum) : ℤ := s.su5Idx10 - s.su5Idx5bar

/--
Total dimension accounted for by the `SU(5)` decomposition.
-/
def Kac3Spectrum.su5Dim (s : Kac3Spectrum) : ℕ :=
  10 * (s.su5_n10 + s.su5_n10bar) + 5 * (s.su5_n5 + s.su5_n5bar) + s.su5_n1

/--
Total dimension accounted for by the `SO(10)` decomposition.
-/
def Kac3Spectrum.so10Dim (s : Kac3Spectrum) : ℕ :=
  16 * (s.so10_n16 + s.so10_n16bar) + 10 * s.so10_n10 + s.so10_n1

/--
Chiral & `SU(5)³`-anomaly-free SM generation predicate.
-/
def IsChiralSU5AnomalyFree (s : Kac3Spectrum) : Prop :=
  s.su5Idx10 ≠ 0 ∧ s.su5Idx10 = s.su5Idx5bar ∧ s.su5CubicAnom = 0

/--
Exact `A_k` cubic anomaly weight sum `∑_{α ∈ 𝔤_r(w)} ⟨α, b₀ + 2 b₁⟩³` (`= -6 · A(A_k³)`).
-/
def e8GradeCubeSum (w b0 b1 : R8) (r : ℤ) : ℤ :=
  let h := add8 b0 (smul8 2 b1)
  (e8Roots.map (fun α => if ipE8 w α % 3 == r then (ipE8 α h) ^ 3 else 0)).sum

/--
Exact `U(1)` linear / cubic charge sum `∑_{α ∈ 𝔤_r(w)} ⟨α, w⟩^p`.
-/
def e8GradeChargePowSum (w : R8) (r : ℤ) (p : ℕ) : ℤ :=
  (e8Roots.map (fun α => if ipE8 w α % 3 == r then (ipE8 w α) ^ p else 0)).sum

/--
**Proved:** General root-system obstruction ruling out any `D₄`-star (hence `D₅ = SO(10)`)
as a root subsystem of `A_n = {e_i - e_j | i ≠ j ∈ Fin (n+1)}` for **every** `n : ℕ`.

**Intuition:** Every negative neighbor of `e_i - e_j` either starts at `j` or ends at `i`;
among three such neighbors, pigeonhole forces two into the same class, giving inner product
`+1 ≠ 0` instead of `0`.
-/
@[unconditional]
theorem an_has_no_d4_star (n : ℕ) :
    let ipA (p q : Fin n × Fin n) : ℤ :=
      (if p.1 = q.1 then 1 else 0) - (if p.1 = q.2 then 1 else 0) -
      (if p.2 = q.1 then 1 else 0) + (if p.2 = q.2 then 1 else 0)
    ¬ ∃ c a b d : Fin n × Fin n,
      c.1 ≠ c.2 ∧ a.1 ≠ a.2 ∧ b.1 ≠ b.2 ∧ d.1 ≠ d.2 ∧
      ipA c a = -1 ∧ ipA c b = -1 ∧ ipA c d = -1 ∧
      ipA a b = 0 ∧ ipA a d = 0 ∧ ipA b d = 0 := by
  dsimp only
  rintro ⟨c, a, b, d, hc, ha, hb, hd, hca, hcb, hcd, hab, had, hbd⟩
  have hnb : ∀ x : Fin n × Fin n, x.1 ≠ x.2 →
      ((if c.1 = x.1 then (1 : ℤ) else 0) - (if c.1 = x.2 then 1 else 0) -
       (if c.2 = x.1 then 1 else 0) + (if c.2 = x.2 then 1 else 0)) = -1 →
      (x.1 = c.2 ∧ x.2 ≠ c.1) ∨ (x.2 = c.1 ∧ x.1 ≠ c.2) := by
    intro x hx h
    by_cases h1 : c.1 = x.1 <;> by_cases h2 : c.1 = x.2 <;>
      by_cases h3 : c.2 = x.1 <;> by_cases h4 : c.2 = x.2 <;>
      simp_all
    · intro he; exact h3 he.symm
    · intro he; exact h2 he.symm
  have hclash : ∀ x y : Fin n × Fin n, x.1 ≠ x.2 → y.1 ≠ y.2 →
      ((if x.1 = y.1 then (1 : ℤ) else 0) - (if x.1 = y.2 then 1 else 0) -
       (if x.2 = y.1 then 1 else 0) + (if x.2 = y.2 then 1 else 0)) = 0 →
      ¬ ((x.1 = c.2 ∧ x.2 ≠ c.1) ∧ (y.1 = c.2 ∧ y.2 ≠ c.1)) ∧
      ¬ ((x.2 = c.1 ∧ x.1 ≠ c.2) ∧ (y.2 = c.1 ∧ y.1 ≠ c.2)) := by
    intro x y hx hy hxy
    constructor
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      rw [hx1, hy1] at hxy
      by_cases h1 : c.2 = y.2 <;> by_cases h2 : x.2 = c.2 <;> by_cases h3 : x.2 = y.2 <;>
        simp_all
    · rintro ⟨⟨hx2, hx1⟩, ⟨hy2, hy1⟩⟩
      rw [hx2, hy2] at hxy
      by_cases h1 : x.1 = c.1 <;> by_cases h2 : c.1 = y.1 <;> by_cases h3 : x.1 = y.1 <;>
        simp_all
  have ca := hnb a ha hca
  have cb := hnb b hb hcb
  have cd := hnb d hd hcd
  have ab := hclash a b ha hb hab
  have ad := hclash a d ha hd had
  have bd := hclash b d hb hd hbd
  rcases ca with ca | ca <;> rcases cb with cb | cb <;> rcases cd with cd | cd
  · exact ab.1 ⟨ca, cb⟩
  · exact ab.1 ⟨ca, cb⟩
  · exact ad.1 ⟨ca, cd⟩
  · exact bd.2 ⟨cb, cd⟩
  · exact bd.1 ⟨cb, cd⟩
  · exact ad.2 ⟨ca, cd⟩
  · exact ab.2 ⟨ca, cb⟩
  · exact ab.2 ⟨ca, cb⟩

private lemma triple_sum_ord_eq_dist (f : Fin 9 → Fin 9 → Fin 9 → ℤ)
    (hs12 : ∀ a b c, f a b c = f b a c)
    (hs23 : ∀ a b c, f a b c = f a c b) :
    6 * (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i < j ∧ j < k then f i j k else 0) =
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0) := by
  have h13 : ∀ a b c, f a b c = f c b a := fun a b c => by
    rw [hs12, hs23, hs12]
  have h231 : ∀ a b c, f a b c = f b c a := fun a b c => by
    rw [hs12, hs23]
  have h312 : ∀ a b c, f a b c = f c a b := fun a b c => by
    rw [hs23, hs12]
  have hsplit : ∀ i j k : Fin 9,
      (if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0) =
      (if i < j ∧ j < k then f i j k else 0) +
      (if i < k ∧ k < j then f i j k else 0) +
      (if j < i ∧ i < k then f i j k else 0) +
      (if j < k ∧ k < i then f i j k else 0) +
      (if k < i ∧ i < j then f i j k else 0) +
      (if k < j ∧ j < i then f i j k else 0) := by
    intro i j k
    have hnat : ∀ (a b c : ℕ) (x : ℤ),
        (if a ≠ b ∧ a ≠ c ∧ b ≠ c then x else 0) =
        (if a < b ∧ b < c then x else 0) +
        (if a < c ∧ c < b then x else 0) +
        (if b < a ∧ a < c then x else 0) +
        (if b < c ∧ c < a then x else 0) +
        (if c < a ∧ a < b then x else 0) +
        (if c < b ∧ b < a then x else 0) := by
      intro a b c x
      by_cases hab : a = b
      · subst hab; simp [show ¬(a < c ∧ c < a) by omega]
      · by_cases hac : a = c
        · subst hac; simp [show ¬(a < b ∧ b < a) by omega]
        · by_cases hbc : b = c
          · subst hbc; simp [show ¬(b < a ∧ a < b) by omega]
          · simp only [ne_eq, hab, hac, hbc, not_false_eq_true, and_self, ite_true]
            rcases lt_or_gt_of_ne hab with h1 | h1 <;>
              rcases lt_or_gt_of_ne hac with h2 | h2 <;>
              rcases lt_or_gt_of_ne hbc with h3 | h3
            · simp [h1, h2, h3, show ¬(b < a) by omega, show ¬(c < b) by omega,
                show ¬(c < a) by omega]
            · simp [h1, h2, h3, show ¬(b < a) by omega, show ¬(b < c) by omega,
                show ¬(c < a) by omega]
            · omega
            · simp [h1, h2, h3, show ¬(b < a) by omega, show ¬(a < c) by omega,
                show ¬(b < c) by omega]
            · simp [h1, h2, h3, show ¬(a < b) by omega, show ¬(c < b) by omega,
                show ¬(c < a) by omega]
            · omega
            · simp [h1, h2, h3, show ¬(a < b) by omega, show ¬(a < c) by omega,
                show ¬(c < b) by omega]
            · simp [h1, h2, h3, show ¬(a < b) by omega, show ¬(a < c) by omega,
                show ¬(b < c) by omega]
    simpa only [Fin.lt_def, ne_eq, Fin.ext_iff] using hnat i.val j.val k.val (f i j k)
  have hsum :
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0) =
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if i < j ∧ j < k then f i j k else 0) +
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if i < k ∧ k < j then f i j k else 0) +
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if j < i ∧ i < k then f i j k else 0) +
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if j < k ∧ k < i then f i j k else 0) +
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if k < i ∧ i < j then f i j k else 0) +
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if k < j ∧ j < i then f i j k else 0) := by
    simp only [hsplit, Finset.sum_add_distrib]
  have e2 : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if i < k ∧ k < j then f i j k else 0) =
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if i < j ∧ j < k then f i j k else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hs23]
  have e3 : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if j < i ∧ i < k then f i j k else 0) =
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if i < j ∧ j < k then f i j k else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [hs12]
  have e4 : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if j < k ∧ k < i then f i j k else 0) =
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if i < j ∧ j < k then f i j k else 0) := by
    rw [Finset.sum_comm]
    trans (∑ j : Fin 9, ∑ k : Fin 9, ∑ i : Fin 9, if j < k ∧ k < i then f i j k else 0)
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun i _ => by rw [h231 i j k]
  have e5 : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if k < i ∧ i < j then f i j k else 0) =
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if i < j ∧ j < k then f i j k else 0) := by
    trans (∑ i : Fin 9, ∑ k : Fin 9, ∑ j : Fin 9, if k < i ∧ i < j then f i j k else 0)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by rw [h312 i j k]
  have e6 : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if k < j ∧ j < i then f i j k else 0) =
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9, if i < j ∧ j < k then f i j k else 0) := by
    trans (∑ i : Fin 9, ∑ k : Fin 9, ∑ j : Fin 9, if k < j ∧ j < i then f i j k else 0)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      trans (∑ k : Fin 9, ∑ j : Fin 9, ∑ i : Fin 9, if k < j ∧ j < i then f i j k else 0)
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => by rw [h13 i j k]
  rw [hsum, e2, e3, e4, e5, e6]; ring

/--
**Proved:** Exact `9`-dimensional weight-cube identity for `Λ³(9)` of `SU(9)`:
`∑_{0 ≤ i < j < k < 9} (h_i + h_j + h_k)³ = -54 = -6 × 9` on `h = (1, 1, -2, 0, …, 0)`,
giving `A(SU(9)³) = +9`. More generally, for every `h : Fin 9 → ℤ` with `∑ h_i = 0`,
`∑_{i<j<k} (h_i + h_j + h_k)³ = 9 * ∑_i h_i³`.

**Intuition:** Independently confirms the cubic anomaly `A(Λ³(9)) = +9` directly from the
traceless Cartan weights of `SU(9)`.
-/
@[unconditional]
theorem su9_lambda3_weight_cube_anomaly_9 :
    let h9 : Fin 9 → ℤ := ![1, 1, -2, 0, 0, 0, 0, 0, 0]
    (∑ i : Fin 9, h9 i = 0) ∧
    (∑ i : Fin 9, h9 i ^ 3 = -6) ∧
    (∑ t ∈ (Finset.univ : Finset (Fin 9 × Fin 9 × Fin 9)).filter
        (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2),
        (h9 t.1 + h9 t.2.1 + h9 t.2.2) ^ 3 = -54) ∧
    ((-54 : ℤ) / (-6) = 9) ∧
    (∀ h : Fin 9 → ℤ, ∑ i : Fin 9, h i = 0 →
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i < j ∧ j < k then (h i + h j + h k) ^ 3 else 0) =
      9 * ∑ i : Fin 9, h i ^ 3) := by
  have hgen : ∀ h : Fin 9 → ℤ, ∑ i : Fin 9, h i = 0 →
      (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i < j ∧ j < k then (h i + h j + h k) ^ 3 else 0) =
      9 * ∑ i : Fin 9, h i ^ 3 := by
    intro h hsum
    set s3 : ℤ := ∑ i : Fin 9, h i ^ 3
    have hcard1 : ∀ i : Fin 9, (Finset.univ.erase i).card = 8 := fun i => by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hcard2 : ∀ i j : Fin 9, i ≠ j → ((Finset.univ.erase i).erase j).card = 7 :=
      fun i j hij => by
        have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [Finset.card_erase_of_mem hj, hcard1 i]
    have hne_sum : ∀ i : Fin 9, ∑ j : Fin 9, (if i ≠ j then h j else 0) = -h i := by
      intro i
      have h1 : (∑ j : Fin 9, if i ≠ j then h j else 0) + h i = ∑ j : Fin 9, h j := by
        have hsplit : ∀ j : Fin 9,
            (if i ≠ j then h j else 0) + (if i = j then h j else 0) = h j :=
          fun j => by by_cases h' : i = j <;> simp [h']
        calc (∑ j : Fin 9, if i ≠ j then h j else 0) + h i
            = (∑ j : Fin 9, if i ≠ j then h j else 0) +
              ∑ j : Fin 9, (if i = j then h j else 0) := by simp
          _ = ∑ j : Fin 9, ((if i ≠ j then h j else 0) + (if i = j then h j else 0)) := by
              rw [← Finset.sum_add_distrib]
          _ = ∑ j : Fin 9, h j := Finset.sum_congr rfl fun j _ => hsplit j
      linarith
    have hne2_sum : ∀ i j : Fin 9, i ≠ j →
        ∑ k : Fin 9, (if i ≠ k ∧ j ≠ k then h k else 0) = -(h i + h j) := by
      intro i j hij
      have h1 : (∑ k : Fin 9, if i ≠ k ∧ j ≠ k then h k else 0) + h i + h j =
          ∑ k : Fin 9, h k := by
        have hsplit : ∀ k : Fin 9,
            (if i ≠ k ∧ j ≠ k then h k else 0) + (if i = k then h k else 0) +
            (if j = k then h k else 0) = h k := fun k => by
          by_cases hi : i = k <;> by_cases hj : j = k
          · exact absurd (hi.trans hj.symm) hij
          · simp [hi, hj]
          · simp [hi, hj]
          · simp [hi, hj]
        calc (∑ k : Fin 9, if i ≠ k ∧ j ≠ k then h k else 0) + h i + h j
            = (∑ k : Fin 9, if i ≠ k ∧ j ≠ k then h k else 0) +
              (∑ k : Fin 9, if i = k then h k else 0) +
              (∑ k : Fin 9, if j = k then h k else 0) := by simp
          _ = ∑ k : Fin 9, ((if i ≠ k ∧ j ≠ k then h k else 0) +
              (if i = k then h k else 0) + (if j = k then h k else 0)) := by
              simp only [← Finset.sum_add_distrib]
          _ = ∑ k : Fin 9, h k := Finset.sum_congr rfl fun k _ => hsplit k
      linarith
    have h_a3 : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then h i ^ 3 else 0) = 56 * s3 := by
      have hinner : ∀ i : Fin 9,
          (∑ j : Fin 9, ∑ k : Fin 9, if i ≠ j ∧ i ≠ k ∧ j ≠ k then h i ^ 3 else 0) =
          56 * h i ^ 3 := by
        intro i
        have hjk : ∀ j : Fin 9,
            (∑ k : Fin 9, if i ≠ j ∧ i ≠ k ∧ j ≠ k then h i ^ 3 else 0) =
            if i ≠ j then (7 : ℤ) * h i ^ 3 else 0 := by
          intro j
          by_cases hij : i ≠ j
          · have hset : Finset.univ.filter (fun k : Fin 9 => i ≠ j ∧ i ≠ k ∧ j ≠ k) =
                (Finset.univ.erase i).erase j := by
              ext k; simp [hij, ne_comm, and_comm]
            rw [← Finset.sum_filter, hset, Finset.sum_const, hcard2 i j hij, nsmul_eq_mul]
            simp [hij]
          · simp [hij]
        simp only [hjk]
        have hset1 : Finset.univ.filter (fun j : Fin 9 => i ≠ j) = Finset.univ.erase i := by
          ext j; simp [ne_comm]
        rw [← Finset.sum_filter, hset1, Finset.sum_const, hcard1 i, nsmul_eq_mul]
        ring
      simp only [hinner, ← Finset.mul_sum, s3]
    have h_a2b : (∑ i : Fin 9, ∑ j : Fin 9, (if i ≠ j then h i ^ 2 * h j else 0)) = -s3 := by
      have hinner : ∀ i : Fin 9,
          (∑ j : Fin 9, if i ≠ j then h i ^ 2 * h j else 0) = -h i ^ 3 := by
        intro i
        have : (∑ j : Fin 9, if i ≠ j then h i ^ 2 * h j else 0) =
            h i ^ 2 * (∑ j : Fin 9, if i ≠ j then h j else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [this, hne_sum i]; ring
      simp only [hinner, Finset.sum_neg_distrib, s3]
    have h_ab2 : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then h i ^ 2 * h j else 0) = -7 * s3 := by
      have hinner : ∀ i j : Fin 9,
          (∑ k : Fin 9, if i ≠ j ∧ i ≠ k ∧ j ≠ k then h i ^ 2 * h j else 0) =
          7 * (if i ≠ j then h i ^ 2 * h j else 0) := by
        intro i j
        by_cases hij : i ≠ j
        · have hset : Finset.univ.filter (fun k : Fin 9 => i ≠ j ∧ i ≠ k ∧ j ≠ k) =
              (Finset.univ.erase i).erase j := by
            ext k; simp [hij, ne_comm, and_comm]
          rw [← Finset.sum_filter, hset, Finset.sum_const, hcard2 i j hij, nsmul_eq_mul]
          simp [hij]
        · simp [hij]
      simp only [hinner, ← Finset.mul_sum, h_a2b]; ring
    have h_abc : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then h i * h j * h k else 0) = 2 * s3 := by
      have hinner : ∀ i j : Fin 9,
          (∑ k : Fin 9, if i ≠ j ∧ i ≠ k ∧ j ≠ k then h i * h j * h k else 0) =
          -(if i ≠ j then h i ^ 2 * h j else 0) - (if i ≠ j then h j ^ 2 * h i else 0) := by
        intro i j
        by_cases hij : i ≠ j
        · have hmul : (∑ k : Fin 9, if i ≠ j ∧ i ≠ k ∧ j ≠ k then h i * h j * h k else 0) =
              h i * h j * (∑ k : Fin 9, if i ≠ k ∧ j ≠ k then h k else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by by_cases hk : i ≠ k ∧ j ≠ k <;> simp [hij, hk]
          rw [hmul, hne2_sum i j hij]; simp [hij]; ring
        · simp [hij]
      have hswap : (∑ i : Fin 9, ∑ j : Fin 9, if i ≠ j then h j ^ 2 * h i else 0) = -s3 := by
        rw [Finset.sum_comm]
        have : (∑ j : Fin 9, ∑ i : Fin 9, if i ≠ j then h j ^ 2 * h i else 0) =
            (∑ j : Fin 9, ∑ i : Fin 9, if j ≠ i then h j ^ 2 * h i else 0) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by simp [ne_comm]
        rw [this, h_a2b]
      simp only [hinner, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h_a2b, hswap]; ring
    have hperm_j : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then h j ^ 3 else 0) = 56 * s3 := by
      rw [Finset.sum_comm]
      have : (∑ j : Fin 9, ∑ i : Fin 9, ∑ k : Fin 9,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then h j ^ 3 else 0) =
        (∑ j : Fin 9, ∑ i : Fin 9, ∑ k : Fin 9,
          if j ≠ i ∧ j ≠ k ∧ i ≠ k then h j ^ 3 else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => by simp [ne_comm, and_comm]
      rw [this, h_a3]
    have hperm_k : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then h k ^ 3 else 0) = 56 * s3 := by
      trans (∑ i : Fin 9, ∑ k : Fin 9, ∑ j : Fin 9,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then h k ^ 3 else 0)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        have : (∑ k : Fin 9, ∑ i : Fin 9, ∑ j : Fin 9,
            if i ≠ j ∧ i ≠ k ∧ j ≠ k then h k ^ 3 else 0) =
          (∑ k : Fin 9, ∑ i : Fin 9, ∑ j : Fin 9,
            if k ≠ i ∧ k ≠ j ∧ i ≠ j then h k ^ 3 else 0) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by simp [ne_comm, and_comm, and_assoc]
        rw [this, h_a3]
    have hpair_eq : ∀ (g : Fin 9 → Fin 9 → ℤ),
        (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then g i j else 0) =
        (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then g i k else 0) := by
      intro g
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        simp [ne_comm, and_left_comm]
    have h_ik2 : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then h i ^ 2 * h k else 0) = -7 * s3 := by
      rw [← hpair_eq (fun i j => h i ^ 2 * h j), h_ab2]
    have h_ji2 : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then h j ^ 2 * h i else 0) = -7 * s3 := by
      rw [Finset.sum_comm]
      have : (∑ j : Fin 9, ∑ i : Fin 9, ∑ k : Fin 9,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then h j ^ 2 * h i else 0) =
        (∑ j : Fin 9, ∑ i : Fin 9, ∑ k : Fin 9,
          if j ≠ i ∧ j ≠ k ∧ i ≠ k then h j ^ 2 * h i else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => by simp [ne_comm, and_comm]
      rw [this, h_ab2]
    have h_jk2 : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then h j ^ 2 * h k else 0) = -7 * s3 := by
      rw [Finset.sum_comm]
      have : (∑ j : Fin 9, ∑ i : Fin 9, ∑ k : Fin 9,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then h j ^ 2 * h k else 0) =
        (∑ j : Fin 9, ∑ i : Fin 9, ∑ k : Fin 9,
          if j ≠ i ∧ j ≠ k ∧ i ≠ k then h j ^ 2 * h k else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => by simp [ne_comm, and_comm]
      rw [this, ← hpair_eq (fun j i => h j ^ 2 * h i), h_ab2]
    have h_ki2 : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then h k ^ 2 * h i else 0) = -7 * s3 := by
      trans (∑ i : Fin 9, ∑ k : Fin 9, ∑ j : Fin 9,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then h k ^ 2 * h i else 0)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        have : (∑ k : Fin 9, ∑ i : Fin 9, ∑ j : Fin 9,
            if i ≠ j ∧ i ≠ k ∧ j ≠ k then h k ^ 2 * h i else 0) =
          (∑ k : Fin 9, ∑ i : Fin 9, ∑ j : Fin 9,
            if k ≠ i ∧ k ≠ j ∧ i ≠ j then h k ^ 2 * h i else 0) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by simp [ne_comm, and_comm, and_assoc]
        rw [this, h_ab2]
    have h_kj2 : (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then h k ^ 2 * h j else 0) = -7 * s3 := by
      trans (∑ i : Fin 9, ∑ k : Fin 9, ∑ j : Fin 9,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then h k ^ 2 * h j else 0)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        have : (∑ k : Fin 9, ∑ i : Fin 9, ∑ j : Fin 9,
            if i ≠ j ∧ i ≠ k ∧ j ≠ k then h k ^ 2 * h j else 0) =
          (∑ k : Fin 9, ∑ i : Fin 9, ∑ j : Fin 9,
            if k ≠ i ∧ k ≠ j ∧ i ≠ j then h k ^ 2 * h j else 0) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by simp [ne_comm, and_comm, and_assoc]
        rw [this, ← hpair_eq (fun k i => h k ^ 2 * h i), h_ab2]
    have h6 : 6 * (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        if i < j ∧ j < k then (h i + h j + h k) ^ 3 else 0) = 54 * s3 := by
      rw [triple_sum_ord_eq_dist (fun a b c => (h a + h b + h c) ^ 3)
        (fun a b c => by ring) (fun a b c => by ring)]
      have hexp : ∀ i j k : Fin 9,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (h i + h j + h k) ^ 3 else 0) =
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then h i ^ 3 else 0) +
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then h j ^ 3 else 0) +
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then h k ^ 3 else 0) +
          3 * (if i ≠ j ∧ i ≠ k ∧ j ≠ k then h i ^ 2 * h j else 0) +
          3 * (if i ≠ j ∧ i ≠ k ∧ j ≠ k then h i ^ 2 * h k else 0) +
          3 * (if i ≠ j ∧ i ≠ k ∧ j ≠ k then h j ^ 2 * h i else 0) +
          3 * (if i ≠ j ∧ i ≠ k ∧ j ≠ k then h j ^ 2 * h k else 0) +
          3 * (if i ≠ j ∧ i ≠ k ∧ j ≠ k then h k ^ 2 * h i else 0) +
          3 * (if i ≠ j ∧ i ≠ k ∧ j ≠ k then h k ^ 2 * h j else 0) +
          6 * (if i ≠ j ∧ i ≠ k ∧ j ≠ k then h i * h j * h k else 0) := by
        intro i j k; split_ifs <;> ring
      simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
        h_a3, hperm_j, hperm_k, h_ab2, h_ik2, h_ji2, h_jk2, h_ki2, h_kj2, h_abc]
      ring
    linarith
  have hsum9 : ∑ i : Fin 9, (![1, 1, -2, 0, 0, 0, 0, 0, 0] : Fin 9 → ℤ) i = 0 := by decide
  have hs3_9 : ∑ i : Fin 9, (![1, 1, -2, 0, 0, 0, 0, 0, 0] : Fin 9 → ℤ) i ^ 3 = -6 := by decide
  have hcube9 : (∑ t ∈ (Finset.univ : Finset (Fin 9 × Fin 9 × Fin 9)).filter
      (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2),
      ((![1, 1, -2, 0, 0, 0, 0, 0, 0] : Fin 9 → ℤ) t.1 +
       (![1, 1, -2, 0, 0, 0, 0, 0, 0] : Fin 9 → ℤ) t.2.1 +
       (![1, 1, -2, 0, 0, 0, 0, 0, 0] : Fin 9 → ℤ) t.2.2) ^ 3) = -54 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    trans (∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
      if i < j ∧ j < k then
        ((![1, 1, -2, 0, 0, 0, 0, 0, 0] : Fin 9 → ℤ) i +
         (![1, 1, -2, 0, 0, 0, 0, 0, 0] : Fin 9 → ℤ) j +
         (![1, 1, -2, 0, 0, 0, 0, 0, 0] : Fin 9 → ℤ) k) ^ 3 else 0)
    · exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
    · rw [hgen _ hsum9, hs3_9]; norm_num
  exact ⟨hsum9, hs3_9, hcube9, by norm_num, hgen⟩

/--
**Proved:** Exact direct-on-`e8Roots` cubic anomalies across `K1..K4`:
- `K1` (`E₆ × A₂`): `SU(5)³ = 0`, `E₆³ = 0` on diagonal Cartan directions, and
  `A(SU(3)_F³) = +27 ≠ 0` on `𝔤₁` (`-27` on `𝔤₂`);
- `K2` (`SU(9)`): `A(SU(5)³) = A(SU(9)³) = +9` directly from `e8Roots`;
- `K3` (`E₇ × U(1)`): `SU(5)³ = 0`, `∑ Q = 54`, `∑ Q³ = 48`;
- `K4` (`SO(14) × U(1)`): `SU(5)³ = 0`, `∑ Q = 36`, `∑ Q³ = -48`.

**Intuition:** Measures every cubic anomaly directly on the `240` `E₈` roots, exposing both
`SU(5)³` cancellation in `K1` and the non-zero flavor anomaly `A(SU(3)_F³) = +27`.
-/
@[unconditional]
theorem kac3_direct_e8_cubic_anomalies :
    e8GradeCubeSum omegaV2 (affineE8Alpha 3) (affineE8Alpha 4) 1 = 0 ∧
    e8GradeCubeSum omegaV2 (affineE8Alpha 5) (affineE8Alpha 6) 1 = 0 ∧
    e8GradeCubeSum omegaV2 (affineE8Alpha 6) (affineE8Alpha 7) 1 = 0 ∧
    e8GradeCubeSum omegaV2 (affineE8Alpha 0) (affineE8Alpha 1) 1 = -162 ∧
    e8GradeCubeSum omegaV2 (affineE8Alpha 0) (affineE8Alpha 1) 1 / (-6) = 27 ∧
    e8GradeCubeSum omegaV2 (affineE8Alpha 0) (affineE8Alpha 1) 2 / (-6) = -27 ∧
    e8GradeCubeSum omegaV8 (affineE8Alpha 0) (affineE8Alpha 1) 1 = -54 ∧
    e8GradeCubeSum omegaV8 (affineE8Alpha 0) (affineE8Alpha 1) 1 / (-6) = 9 ∧
    e8GradeCubeSum omegaV1 (affineE8Alpha 3) (affineE8Alpha 4) 1 = 0 ∧
    e8GradeChargePowSum omegaV1 1 1 = 54 ∧
    e8GradeChargePowSum omegaV1 1 3 = 48 ∧
    e8GradeCubeSum omegaV7 (affineE8Alpha 3) (affineE8Alpha 4) 1 = 0 ∧
    e8GradeChargePowSum omegaV7 1 1 = 36 ∧
    e8GradeChargePowSum omegaV7 1 3 = -48 := by
  have h1 : e8GradeCubeSum omegaV2 (affineE8Alpha 3) (affineE8Alpha 4) 1 = 0 := by
    unfold e8GradeCubeSum; rw [e8_sum_eq_slices]; decide
  have h2 : e8GradeCubeSum omegaV2 (affineE8Alpha 5) (affineE8Alpha 6) 1 = 0 := by
    unfold e8GradeCubeSum; rw [e8_sum_eq_slices]; decide
  have h3 : e8GradeCubeSum omegaV2 (affineE8Alpha 6) (affineE8Alpha 7) 1 = 0 := by
    unfold e8GradeCubeSum; rw [e8_sum_eq_slices]; decide
  have h4 : e8GradeCubeSum omegaV2 (affineE8Alpha 0) (affineE8Alpha 1) 1 = -162 := by
    unfold e8GradeCubeSum; rw [e8_sum_eq_slices]; decide
  have h5 : e8GradeCubeSum omegaV2 (affineE8Alpha 0) (affineE8Alpha 1) 2 = 162 := by
    unfold e8GradeCubeSum; rw [e8_sum_eq_slices]; decide
  have h6 : e8GradeCubeSum omegaV8 (affineE8Alpha 0) (affineE8Alpha 1) 1 = -54 := by
    unfold e8GradeCubeSum; rw [e8_sum_eq_slices]; decide
  have h7 : e8GradeCubeSum omegaV1 (affineE8Alpha 3) (affineE8Alpha 4) 1 = 0 := by
    unfold e8GradeCubeSum; rw [e8_sum_eq_slices]; decide
  have h8 : e8GradeChargePowSum omegaV1 1 1 = 54 := by
    unfold e8GradeChargePowSum; rw [e8_sum_eq_slices]; decide
  have h9 : e8GradeChargePowSum omegaV1 1 3 = 48 := by
    unfold e8GradeChargePowSum; rw [e8_sum_eq_slices]; decide
  have h10 : e8GradeCubeSum omegaV7 (affineE8Alpha 3) (affineE8Alpha 4) 1 = 0 := by
    unfold e8GradeCubeSum; rw [e8_sum_eq_slices]; decide
  have h11 : e8GradeChargePowSum omegaV7 1 1 = 36 := by
    unfold e8GradeChargePowSum; rw [e8_sum_eq_slices]; decide
  have h12 : e8GradeChargePowSum omegaV7 1 3 = -48 := by
    unfold e8GradeChargePowSum; rw [e8_sum_eq_slices]; decide
  exact ⟨h1, h2, h3, h4, by rw [h4]; norm_num, by rw [h5]; norm_num,
    h6, by rw [h6]; norm_num, h7, h8, h9, h10, h11, h12⟩

/--
**Proved:** Uniqueness theorem across ALL `4` primitive Kac-3 gradings of `E₈`:
dimension checks match `81, 84, 57, 78`; **ONLY `K1` (`E₆ × A₂`)** is simultaneously chiral
(`N₁₀ - N₁₀̄ = N₅̄ - N₅ ≠ 0`) and `SU(5)³`-anomaly-free, forcing `N_g = 3` (with
`A(SU(3)_F³) = +27 ≠ 0` verified separately in `kac3_direct_e8_cubic_anomalies`).

**Intuition:** `K2` fails `SU(5)³` (`+9 ≠ 0`) and `N₅̄ - N₅ = -6 ≠ +3`; `K3` and `K4` are
strictly vector-like (`N₁₆ - N₁₆̄ = 0`); `K1` is uniquely chiral and `SU(5)³`-free.
-/
@[unconditional]
theorem kac3_unique_chiral_anomaly_free_3gen :
    (specK1.so10Dim = 81 ∧ specK1.su5Dim = 81 ∧
     specK2.su5Dim = 84 ∧
     specK3.so10Dim = 57 ∧ specK3.su5Dim = 57 ∧
     specK4.so10Dim = 78 ∧ specK4.su5Dim = 78) ∧
    (specK1.so10ChiralIdx = 3 ∧ specK1.su5Idx10 = 3 ∧ specK1.su5Idx5bar = 3 ∧
     specK1.su5CubicAnom = 0) ∧
    (specK2.su5Idx10 = 3 ∧ specK2.su5Idx5bar = -6 ∧ specK2.su5CubicAnom = 9) ∧
    (specK3.so10ChiralIdx = 0 ∧ specK3.su5Idx10 = 0 ∧ specK3.su5CubicAnom = 0) ∧
    (specK4.so10ChiralIdx = 0 ∧ specK4.su5Idx10 = 0 ∧ specK4.su5CubicAnom = 0) ∧
    (∀ s : Fin 9 → ℕ, ∑ i : Fin 9, kacMark i * s i = 3 → IsPrimitiveKac s →
      let sp := if s = kac3K1 then specK1 else if s = kac3K2 then specK2
                else if s = kac3K3 then specK3 else specK4
      IsChiralSU5AnomalyFree sp ↔ s = kac3K1) := by
  have h1 : IsChiralSU5AnomalyFree specK1 := by unfold IsChiralSU5AnomalyFree; decide
  have h2 : ¬ IsChiralSU5AnomalyFree specK2 := by unfold IsChiralSU5AnomalyFree; decide
  have h3 : ¬ IsChiralSU5AnomalyFree specK3 := by unfold IsChiralSU5AnomalyFree; decide
  have h4 : ¬ IsChiralSU5AnomalyFree specK4 := by unfold IsChiralSU5AnomalyFree; decide
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ :=
    kac3_five_solutions_distinct.2.2.2.2
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro s hsum hprim
  rcases (kac3_exhaustive_classification s).2.mp ⟨hsum, hprim⟩ with rfl | rfl | rfl | rfl
  · simp [h1]
  · simp [hd12.symm, h2]
  · simp [hd13.symm, hd23.symm, h3]
  · simp [hd14.symm, hd24.symm, hd34.symm, h4]

/-!
## Section 3: Return Monoid `{L, R}*` vs. `SL₂(ℤ)` / `SO⁺(1, 2)` & `{A₀, A₁}*`
-/

/--
Canonical `2 × 2` integer generators `I, L, R, L⁻¹, R⁻¹, S, U = S R, U' = R S`.
-/
def matI : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]
def matL : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]
def matR : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
def matLinv : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 1]
def matRinv : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]
def matS : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
def matU : Matrix (Fin 2) (Fin 2) ℤ := matS * matR
def matUp : Matrix (Fin 2) (Fin 2) ℤ := matR * matS

/--
Truly non-invertible binary-shift generators `A₀, A₁` (`det = 2`).
-/
def matA0 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 1]
def matA1 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 0, 1]

/--
Evaluate a word `w : List Bool` (`false ↦ L`, `true ↦ R`) in `{L, R}*`.
-/
def evalLR : List Bool → Matrix (Fin 2) (Fin 2) ℤ
  | [] => matI
  | false :: ws => matL * evalLR ws
  | true :: ws => matR * evalLR ws

/--
Evaluate a word `w : List Bool` (`false ↦ A₀`, `true ↦ A₁`) in `{A₀, A₁}*`.
-/
def evalA : List Bool → Matrix (Fin 2) (Fin 2) ℤ
  | [] => matI
  | false :: ws => matA0 * evalA ws
  | true :: ws => matA1 * evalA ws

/--
Binary value encoded by a word `w : List Bool` (MSB/leftmost-first under left multiplication).
-/
def valA : List Bool → ℤ
  | [] => 0
  | false :: ws => 2 * valA ws
  | true :: ws => 2 * valA ws + 1

/--
Standard `sl₂(ℤ)` basis `(H, E, F)`.
-/
def sl2Basis : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![1, 0; 0, -1]
  | 1 => !![0, 1; 0, 0]
  | 2 => !![0, 0; 1, 0]

/--
Exact Killing/trace Gram matrix `G_{ij} = tr(X_i X_j)` on `(H, E, F)`.
-/
def killingGram : Matrix (Fin 3) (Fin 3) ℤ := !![2, 0, 0; 0, 0, 1; 0, 1, 0]

/--
Adjoint `3 × 3` matrix of `g ∈ SL₂(ℤ)` on `(H, E, F)`: `Ad(g)(X) = g X adjugate(g)`.
-/
def adMat (g : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j =>
    let C := g * sl2Basis j * g.adjugate
    match i with
    | 0 => C 0 0
    | 1 => C 0 1
    | 2 => C 1 0

/--
Centralizing traceless element `X_g = 2 g - tr(g) I ∈ sl₂(ℤ)`.
-/
def axisOf (g : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  2 • g - g.trace • matI

/--
Timelike fixed vector `X_U = H + 2E - 2F` for `U = S R`.
-/
def matXU : Matrix (Fin 2) (Fin 2) ℤ := sl2Basis 0 + 2 • sl2Basis 1 - 2 • sl2Basis 2

/--
Timelike fixed vector `X_{U'} = -H + 2E - 2F` for `U' = R S`.
-/
def matXUp : Matrix (Fin 2) (Fin 2) ℤ := -sl2Basis 0 + 2 • sl2Basis 1 - 2 • sl2Basis 2

/--
**Proved:** Every word `w ∈ {L, R}*` satisfies `det(evalLR w) = 1`, has all four entries
non-negative, and has both row sums at least `1`.

**Intuition:** Left multiplication by `L` and `R` preserves the positive cone of `SL₂(ℤ_{≥0})`.
-/
@[unconditional]
theorem evalLR_det_nonneg_rowsums (w : List Bool) :
    let M := evalLR w
    M.det = 1 ∧
    0 ≤ M 0 0 ∧ 0 ≤ M 0 1 ∧ 0 ≤ M 1 0 ∧ 0 ≤ M 1 1 ∧
    1 ≤ M 0 0 + M 0 1 ∧ 1 ≤ M 1 0 + M 1 1 := by
  induction w with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [evalLR, matI]
  | cons b ws ih =>
    obtain ⟨hdet, h00, h01, h10, h11, hr0, hr1⟩ := ih
    cases b
    · have hm : evalLR (false :: ws) = matL * evalLR ws := rfl
      have hd : (matL * evalLR ws).det = 1 := by rw [Matrix.det_mul, hdet]; decide
      refine ⟨by rw [hm]; exact hd, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [hm, matL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
    · have hm : evalLR (true :: ws) = matR * evalLR ws := rfl
      have hd : (matR * evalLR ws).det = 1 := by rw [Matrix.det_mul, hdet]; decide
      refine ⟨by rw [hm]; exact hd, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [hm, matR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; omega)

private lemma evalLR_rowsum_cmp (b : Bool) (ws : List Bool) :
    let M := evalLR (b :: ws)
    (b = false → M 0 0 + M 0 1 < M 1 0 + M 1 1) ∧
    (b = true → M 1 0 + M 1 1 < M 0 0 + M 0 1) := by
  obtain ⟨_, _, _, _, _, hr0, hr1⟩ := evalLR_det_nonneg_rowsums ws
  cases b <;> constructor <;> intro hb <;> cases hb
  · simp only [evalLR, matL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  · simp only [evalLR, matR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; omega

/--
**Proved:** **All-length** freeness of the non-invertible return monoid `{L, R}*`:
`evalLR : List Bool → Matrix (Fin 2) (Fin 2) ℤ` is injective on ALL finite words, with
`evalLR (u ++ v) = evalLR u * evalLR v`.

**Intuition:** Left-multiplying a positive `SL₂(ℤ_{≥0})` matrix by `L` strictly makes the
bottom row sum larger, while `R` strictly makes the top row sum larger, uniquely peeling
off the leftmost letter by Euclidean descent at every length.
-/
@[unconditional]
theorem evalLR_free_monoid_all_length :
    (∀ u v : List Bool, evalLR (u ++ v) = evalLR u * evalLR v) ∧
    Function.Injective evalLR := by
  have hmul : ∀ u v : List Bool, evalLR (u ++ v) = evalLR u * evalLR v := by
    intro u v
    induction u with
    | nil =>
      have hI : matI = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
      simp [evalLR, hI]
    | cons b us ih => cases b <;> simp [evalLR, ih, Matrix.mul_assoc]
  have hinj : Function.Injective evalLR := by
    intro u
    induction u with
    | nil =>
      intro v hv
      cases v with
      | nil => rfl
      | cons b vs =>
        have hI : (evalLR []).trace = 2 ∧
            (evalLR []) 0 0 + (evalLR []) 0 1 = (evalLR []) 1 0 + (evalLR []) 1 1 := by
          simp [evalLR, matI]
        rw [hv] at hI
        have hc := evalLR_rowsum_cmp b vs
        cases b
        · have := hc.1 rfl; omega
        · have := hc.2 rfl; omega
    | cons b1 us ih =>
      intro v hv
      cases v with
      | nil =>
        have hI : (evalLR []) 0 0 + (evalLR []) 0 1 = (evalLR []) 1 0 + (evalLR []) 1 1 := by
          simp [evalLR, matI]
        rw [← hv] at hI
        have hc := evalLR_rowsum_cmp b1 us
        cases b1
        · have := hc.1 rfl; omega
        · have := hc.2 rfl; omega
      | cons b2 vs =>
        have hbeq : b1 = b2 := by
          have c1 := evalLR_rowsum_cmp b1 us
          have c2 := evalLR_rowsum_cmp b2 vs
          cases b1 <;> cases b2
          · rfl
          · have h1 := c1.1 rfl; have h2 := c2.2 rfl; rw [hv] at h1; omega
          · have h1 := c1.2 rfl; have h2 := c2.1 rfl; rw [hv] at h1; omega
          · rfl
        subst hbeq
        congr 1
        apply ih
        cases b1
        · have h := congrArg (matLinv * ·) hv
          have hLI : matLinv * matL = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
          simpa [evalLR, ← Matrix.mul_assoc, hLI] using h
        · have h := congrArg (matRinv * ·) hv
          have hRI : matRinv * matR = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
          simpa [evalLR, ← Matrix.mul_assoc, hRI] using h
  exact ⟨hmul, hinj⟩

/--
**Proved:** **All-length** no-torsion theorem: every word `w ∈ {L, R}*` satisfies
`(evalLR w).trace ≥ 2`. Consequently, NO element of `{L, R}*` is elliptic
(`-1 ≤ trace ≤ 1`).

**Intuition:** Since `a d - b c = 1` with non-negative integers forces `a ≥ 1` and `d ≥ 1`,
the bare monoid `{L, R}*` consists solely of parabolic and hyperbolic elements.
-/
@[unconditional]
theorem evalLR_trace_ge_two_no_elliptic (w : List Bool) :
    2 ≤ (evalLR w).trace ∧ ¬ (-1 ≤ (evalLR w).trace ∧ (evalLR w).trace ≤ 1) := by
  obtain ⟨hdet, h00, h01, h10, h11, _, _⟩ := evalLR_det_nonneg_rowsums w
  have hd : (evalLR w) 0 0 * (evalLR w) 1 1 - (evalLR w) 0 1 * (evalLR w) 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hprod : 1 ≤ (evalLR w) 0 0 * (evalLR w) 1 1 := by nlinarith
  have hp0 : 1 ≤ (evalLR w) 0 0 := by nlinarith
  have hp1 : 1 ≤ (evalLR w) 1 1 := by nlinarith
  have htr : (evalLR w).trace = (evalLR w) 0 0 + (evalLR w) 1 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  exact ⟨by omega, by omega⟩

/--
**Proved:** Exact inversion-collapse, braid relation, elliptic order-2/3 torsion
(`S² = -I`, `U³ = (U')³ = -I`, `U² ≠ -I`, `tr U = tr U' = 1`), and absence of `S, U, U'`
from `{L, R}*`.

**Intuition:** Adjoining inversion to `{L, R}*` collapses positive words into the elliptic
generators `S` and `U = S R`, none of which lie inside the bare return monoid.
-/
@[unconditional]
theorem sl2z_inversion_collapse_and_braid :
    matRinv * matL * matRinv = matS ∧
    matL * matRinv * matL = matS ∧
    (-matS) * matRinv * matS = matL ∧
    matS ^ 2 = -matI ∧
    matU = !![0, -1; 1, 1] ∧
    matUp = !![1, -1; 1, 0] ∧
    matU ^ 2 ≠ -matI ∧
    matU ^ 3 = -matI ∧
    matUp ^ 3 = -matI ∧
    matU.trace = 1 ∧
    matUp.trace = 1 ∧
    (∀ w : List Bool, evalLR w ≠ matS ∧ evalLR w ≠ matU ∧ evalLR w ≠ matUp) := by
  have hs_ne : ∀ w : List Bool, evalLR w ≠ matS := fun w h => by
    have ht := (evalLR_trace_ge_two_no_elliptic w).1
    rw [h] at ht; simp [matS, Matrix.trace, Fin.sum_univ_two] at ht
  have hu_ne : ∀ w : List Bool, evalLR w ≠ matU := fun w h => by
    have ht := (evalLR_trace_ge_two_no_elliptic w).1
    rw [h] at ht; simp [matU, matS, matR, Matrix.trace, Fin.sum_univ_two] at ht
  have hup_ne : ∀ w : List Bool, evalLR w ≠ matUp := fun w h => by
    have ht := (evalLR_trace_ge_two_no_elliptic w).1
    rw [h] at ht; simp [matUp, matS, matR, Matrix.trace, Fin.sum_univ_two] at ht
  exact ⟨by decide, by decide, by decide,
    by rw [pow_two]; decide,
    by decide, by decide,
    by rw [pow_two]; decide,
    by rw [pow_succ, pow_two]; decide,
    by rw [pow_succ, pow_two]; decide,
    by decide, by decide,
    fun w => ⟨hs_ne w, hu_ne w, hup_ne w⟩⟩

/--
**Proved:** Exact adjoint `SO⁺(1, 2)` Killing-form dichotomy:
1. `killingGram i j = tr(sl2Basis i * sl2Basis j)`, `det = -2`, `charpoly = (X-2)(X-1)(X+1)`
   (signature `(2, 1)`).
2. `adMat g` preserves `killingGram` with `det = +1` for `L, R, S, U, U'`.
3. Every `w ∈ {L, R}*` fixes traceless `X_w = 2 w - tr(w) I` with
   `tr(X_w²) = 2 (tr(w)² - 4) ≥ 0` (null or spacelike, never timelike).
4. `U = S R` has `charpoly(Ad U) = X³ - 1`, `Ad(U) ≠ 1`, `Ad(U)³ = 1`, and fixes
   **timelike** `X_U = H + 2E - 2F` (`tr(X_U²) = -6 < 0`), while `X_{U'} = -H + 2E - 2F`
   is fixed by `U' = R S` and **not** by `U = S R`.

**Intuition:** Every word of `{L, R}*` acts on the `(2, 1)` Minkowski space `sl₂(ℝ)` with a
non-timelike invariant axis, whereas `U = S R` rotates around a timelike order-3 axis.
-/
@[unconditional]
theorem adjoint_so12_killing_dichotomy :
    (∀ i j : Fin 3, killingGram i j = (sl2Basis i * sl2Basis j).trace) ∧
    killingGram.det = -2 ∧
    killingGram.charpoly = (X - C 2) * (X - C 1) * (X + C 1) ∧
    (∀ g ∈ [matL, matR, matS, matU, matUp],
      (adMat g).det = 1 ∧ (adMat g).transpose * killingGram * adMat g = killingGram) ∧
    (∀ w : List Bool,
      let g := evalLR w
      let Xw := axisOf g
      Xw.trace = 0 ∧ g * Xw = Xw * g ∧
      (Xw * Xw).trace = 2 * (g.trace ^ 2 - 4) ∧
      0 ≤ (Xw * Xw).trace) ∧
    ((adMat matU).charpoly = X ^ 3 - 1 ∧
     adMat matU ≠ 1 ∧ (adMat matU) ^ 3 = 1 ∧
     matXU.trace = 0 ∧ matU * matXU = matXU * matU ∧ (matXU * matXU).trace = -6 ∧
     matXUp.trace = 0 ∧ matUp * matXUp = matXUp * matUp ∧ matU * matXUp ≠ matXUp * matU) := by
  have hcpG : killingGram.charpoly = (X - C 2) * (X - C 1) * (X + C 1) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, ite_true, ite_false,
      Fin.reduceEq]
    have e00 : killingGram 0 0 = 2 := rfl
    have e01 : killingGram 0 1 = 0 := rfl
    have e02 : killingGram 0 2 = 0 := rfl
    have e10 : killingGram 1 0 = 0 := rfl
    have e11 : killingGram 1 1 = 0 := rfl
    have e12 : killingGram 1 2 = 1 := rfl
    have e20 : killingGram 2 0 = 0 := rfl
    have e21 : killingGram 2 1 = 1 := rfl
    have e22 : killingGram 2 2 = 0 := rfl
    rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
    simp only [map_zero, map_one, map_ofNat]
    ring
  have hAU : adMat matU = !![-1, 0, -1; 0, 0, -1; 2, -1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hcpU : (adMat matU).charpoly = X ^ 3 - 1 := by
    rw [hAU, Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, ite_true, ite_false,
      Fin.reduceEq]
    have e00 : (!![-1, 0, -1; 0, 0, -1; 2, -1, 1] : Matrix (Fin 3) (Fin 3) ℤ) 0 0 = -1 := rfl
    have e01 : (!![-1, 0, -1; 0, 0, -1; 2, -1, 1] : Matrix (Fin 3) (Fin 3) ℤ) 0 1 = 0 := rfl
    have e02 : (!![-1, 0, -1; 0, 0, -1; 2, -1, 1] : Matrix (Fin 3) (Fin 3) ℤ) 0 2 = -1 := rfl
    have e10 : (!![-1, 0, -1; 0, 0, -1; 2, -1, 1] : Matrix (Fin 3) (Fin 3) ℤ) 1 0 = 0 := rfl
    have e11 : (!![-1, 0, -1; 0, 0, -1; 2, -1, 1] : Matrix (Fin 3) (Fin 3) ℤ) 1 1 = 0 := rfl
    have e12 : (!![-1, 0, -1; 0, 0, -1; 2, -1, 1] : Matrix (Fin 3) (Fin 3) ℤ) 1 2 = -1 := rfl
    have e20 : (!![-1, 0, -1; 0, 0, -1; 2, -1, 1] : Matrix (Fin 3) (Fin 3) ℤ) 2 0 = 2 := rfl
    have e21 : (!![-1, 0, -1; 0, 0, -1; 2, -1, 1] : Matrix (Fin 3) (Fin 3) ℤ) 2 1 = -1 := rfl
    have e22 : (!![-1, 0, -1; 0, 0, -1; 2, -1, 1] : Matrix (Fin 3) (Fin 3) ℤ) 2 2 = 1 := rfl
    rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
    simp only [map_zero, map_one, map_neg, map_ofNat]
    ring
  have haxis : ∀ w : List Bool,
      (axisOf (evalLR w)).trace = 0 ∧
      evalLR w * axisOf (evalLR w) = axisOf (evalLR w) * evalLR w ∧
      (axisOf (evalLR w) * axisOf (evalLR w)).trace = 2 * ((evalLR w).trace ^ 2 - 4) ∧
      0 ≤ (axisOf (evalLR w) * axisOf (evalLR w)).trace := by
    intro w
    obtain ⟨hdet, _⟩ := evalLR_det_nonneg_rowsums w
    have hd : (evalLR w) 0 0 * (evalLR w) 1 1 - (evalLR w) 0 1 * (evalLR w) 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet
    have htr_ge := (evalLR_trace_ge_two_no_elliptic w).1
    have hax : ∀ (i j : Fin 2),
        axisOf (evalLR w) i j =
          2 * evalLR w i j - (evalLR w 0 0 + evalLR w 1 1) * (if i = j then 1 else 0) := by
      intro i j
      have hI1 : matI = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
      rw [axisOf, hI1, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Matrix.trace, Fin.sum_univ_two,
        Matrix.diag_apply, Matrix.diag_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
    have htr0 : (axisOf (evalLR w)).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hax, ite_true]
      ring
    have hcomm : evalLR w * axisOf (evalLR w) = axisOf (evalLR w) * evalLR w := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, hax,
          Fin.reduceEq, ite_true, ite_false]; ring)
    have hsq : (axisOf (evalLR w) * axisOf (evalLR w)).trace = 2 * ((evalLR w).trace ^ 2 - 4) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hax,
        Fin.reduceEq, ite_true, ite_false]
      nlinarith
    have hnn : 0 ≤ (axisOf (evalLR w) * axisOf (evalLR w)).trace := by
      rw [hsq]; nlinarith
    exact ⟨htr0, hcomm, hsq, hnn⟩
  have hgens : ∀ g ∈ [matL, matR, matS, matU, matUp],
      (adMat g).det = 1 ∧ (adMat g).transpose * killingGram * adMat g = killingGram := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide,
    by decide, hcpG, hgens, haxis,
    ⟨hcpU, by decide, by rw [pow_succ, pow_two]; decide,
     by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/--
**Proved:** **All-length** closed form, non-invertibility (`det = 2 ^ w.length`), and
injectivity of the binary-shift monoid `{A₀, A₁}*`.

**Intuition:** Every non-empty word in `{A₀, A₁}*` strictly scales determinants by powers of
`2` while encoding the exact binary word in the upper-right entry.
-/
@[unconditional]
theorem evalA_free_noninvertible_all_length :
    (∀ w : List Bool, evalA w = !![(2 : ℤ) ^ w.length, valA w; 0, 1]) ∧
    (∀ w : List Bool, (evalA w).det = (2 : ℤ) ^ w.length) ∧
    (∀ w : List Bool, w ≠ [] → (evalA w).det ≠ 1 ∧ (evalA w).det ≠ -1) ∧
    Function.Injective evalA := by
  have hcf : ∀ w : List Bool, evalA w = !![(2 : ℤ) ^ w.length, valA w; 0, 1] := by
    intro w
    induction w with
    | nil => simp [evalA, matI, valA]
    | cons b ws ih =>
      have hA0_00 : matA0 0 0 = 2 := rfl
      have hA0_01 : matA0 0 1 = 0 := rfl
      have hA0_10 : matA0 1 0 = 0 := rfl
      have hA0_11 : matA0 1 1 = 1 := rfl
      have hA1_00 : matA1 0 0 = 2 := rfl
      have hA1_01 : matA1 0 1 = 1 := rfl
      have hA1_10 : matA1 1 0 = 0 := rfl
      have hA1_11 : matA1 1 1 = 1 := rfl
      cases b
      · ext i j
        fin_cases i <;> fin_cases j <;>
          (simp only [evalA, ih, valA, List.length_cons, pow_succ', Matrix.mul_apply,
            Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, hA0_00, hA0_01, hA0_10, hA0_11,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      · ext i j
        fin_cases i <;> fin_cases j <;>
          (simp only [evalA, ih, valA, List.length_cons, pow_succ', Matrix.mul_apply,
            Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, hA1_00, hA1_01, hA1_10, hA1_11,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  have hdet : ∀ w : List Bool, (evalA w).det = (2 : ℤ) ^ w.length := fun w => by
    rw [hcf w, Matrix.det_fin_two]; simp
  have hnoninv : ∀ w : List Bool, w ≠ [] → (evalA w).det ≠ 1 ∧ (evalA w).det ≠ -1 := by
    intro w hw
    rw [hdet w]
    have hpos : 1 ≤ w.length := List.length_pos_of_ne_nil hw
    have hge2 : (2 : ℤ) ≤ (2 : ℤ) ^ w.length := by
      calc (2 : ℤ) = 2 ^ 1 := by ring
        _ ≤ 2 ^ w.length := pow_le_pow_right₀ (by norm_num) hpos
    exact ⟨by omega, by omega⟩
  have hinj_aux : ∀ u v : List Bool, u.length = v.length → valA u = valA v → u = v := by
    intro u
    induction u with
    | nil => intro v hl _; exact (List.eq_nil_of_length_eq_zero hl.symm).symm
    | cons b1 us ih =>
      intro v hl hv
      cases v with
      | nil => simp at hl
      | cons b2 vs =>
        have hlen : us.length = vs.length := by simp at hl; omega
        cases b1 <;> cases b2 <;> simp only [valA] at hv
        · congr 1; exact ih vs hlen (by omega)
        · omega
        · omega
        · congr 1; exact ih vs hlen (by omega)
  have hinj : Function.Injective evalA := by
    intro u v h
    rw [hcf u, hcf v] at h
    have h00 : (2 : ℤ) ^ u.length = (2 : ℤ) ^ v.length := congrFun (congrFun h 0) 0
    have h01 : valA u = valA v := congrFun (congrFun h 0) 1
    have hlen : u.length = v.length := by
      have h00n : (2 : ℕ) ^ u.length = 2 ^ v.length := by exact_mod_cast h00
      exact Nat.pow_right_injective (by norm_num) h00n
    exact hinj_aux u v hlen h01
  exact ⟨hcf, hdet, hnoninv, hinj⟩

/-!
## Section 4: Master Headline Theorem
-/

/--
**Proved:** Unconditional (`𝒱 = ∅`) synthesis theorem bundling:
1. Complete Kac order-3 classification of `E₈` (`5` total, **exactly `4` primitive**
   `K1..K4`) and exact `240`-root counts (`78/81/81`, `72/84/84`, `126/57/57`, `84/78/78`).
2. Uniqueness of `K1` (`E₆ × A₂`) as the sole chiral `SU(5)³`-anomaly-free grading
   (`N_g = 3`), with direct `e8Roots` anomalies `A(SU(3)_F³) = +27 ≠ 0` and
   `K2` `A(SU(5)³) = A(SU(9)³) = +9`.
3. All-length freeness and `tr ≥ 2` no-torsion theorem for `{L, R}*`, inversion-collapse
   and braid relation `R⁻¹ L R⁻¹ = L R⁻¹ L = S`, `U³ = -I`, `SO⁺(1, 2)` Killing-form
   dichotomy (non-timelike axes for all `w ∈ {L, R}*` vs. timelike `X_U = H + 2E - 2F`
   with `tr(X_U²) = -6` for `U = S R`), and all-length freeness/`det = 2^{|w|}` for
   `{A₀, A₁}*`.

**Intuition:** Unifies the exhaustive `E₈` order-3 uniqueness proof (`K1 = E₆ × A₂`,
`SU(3)_F³ = +27` flagged) with the exact algebraic gap between the bare free return monoid
`{L, R}*` and elliptic `SL₂(ℤ)` torsion.
-/
@[unconditional]
theorem kac3_e8_uniqueness_and_return_monoid_headline :
    ((∀ s : Fin 9 → ℕ, (∑ i : Fin 9, kacMark i * s i = 3 ∧ IsPrimitiveKac s) ↔
        s = kac3K1 ∨ s = kac3K2 ∨ s = kac3K3 ∨ s = kac3K4) ∧
     (kacGrade3Slice omegaV2 0).length = 78 ∧ (kacGrade3Slice omegaV2 1).length = 81 ∧
     (kacGrade3Slice omegaV8 0).length = 72 ∧ (kacGrade3Slice omegaV8 1).length = 84 ∧
     (kacGrade3Slice omegaV1 0).length = 126 ∧ (kacGrade3Slice omegaV1 1).length = 57 ∧
     (kacGrade3Slice omegaV7 0).length = 84 ∧ (kacGrade3Slice omegaV7 1).length = 78) ∧
    (e8GradeCubeSum omegaV2 (affineE8Alpha 3) (affineE8Alpha 4) 1 = 0 ∧
     e8GradeCubeSum omegaV2 (affineE8Alpha 0) (affineE8Alpha 1) 1 / (-6) = 27 ∧
     e8GradeCubeSum omegaV8 (affineE8Alpha 0) (affineE8Alpha 1) 1 / (-6) = 9 ∧
     (∀ s : Fin 9 → ℕ, ∑ i : Fin 9, kacMark i * s i = 3 → IsPrimitiveKac s →
       let sp := if s = kac3K1 then specK1 else if s = kac3K2 then specK2
                 else if s = kac3K3 then specK3 else specK4
       IsChiralSU5AnomalyFree sp ↔ s = kac3K1)) ∧
    (Function.Injective evalLR ∧
     (∀ w : List Bool, 2 ≤ (evalLR w).trace) ∧
     (matRinv * matL * matRinv = matS ∧ matL * matRinv * matL = matS ∧
      matS ^ 2 = -matI ∧ matU ^ 3 = -matI ∧ matU.trace = 1) ∧
     (killingGram.det = -2 ∧
      killingGram.charpoly = (X - C 2) * (X - C 1) * (X + C 1) ∧
      (∀ w : List Bool, 0 ≤ (axisOf (evalLR w) * axisOf (evalLR w)).trace) ∧
      matU * matXU = matXU * matU ∧ (matXU * matXU).trace = -6) ∧
     (Function.Injective evalA ∧ ∀ w : List Bool, (evalA w).det = (2 : ℤ) ^ w.length)) := by
  obtain ⟨_, hk1_0, hk1_1, _, _, _, _, hk2_0, hk2_1, _, _,
    hk3_0, hk3_1, _, _, _, _, hk4_0, hk4_1, _⟩ := kac3_four_gradings_root_counts_240
  obtain ⟨hsu5, _, _, _, hsu3f, _, _, hsu9, _⟩ := kac3_direct_e8_cubic_anomalies
  obtain ⟨_, _, _, _, _, huniq⟩ := kac3_unique_chiral_anomaly_free_3gen
  obtain ⟨_, hlr_inj⟩ := evalLR_free_monoid_all_length
  obtain ⟨hb1, hb2, _, hS2, _, _, _, hU3, _, hUtr, _⟩ := sl2z_inversion_collapse_and_braid
  obtain ⟨_, hGdet, hGcp, _, haxis, _, _, _, _, hUcomm, hUneg, _⟩ := adjoint_so12_killing_dichotomy
  obtain ⟨_, ha_det, _, ha_inj⟩ := evalA_free_noninvertible_all_length
  exact ⟨⟨fun s => (kac3_exhaustive_classification s).2,
      hk1_0, hk1_1, hk2_0, hk2_1, hk3_0, hk3_1, hk4_0, hk4_1⟩,
    ⟨hsu5, hsu3f, hsu9, huniq⟩,
    ⟨hlr_inj, fun w => (evalLR_trace_ge_two_no_elliptic w).1,
     ⟨hb1, hb2, hS2, hU3, hUtr⟩,
     ⟨hGdet, hGcp, fun w => (haxis w).2.2.2, hUcomm, hUneg⟩,
     ⟨ha_inj, ha_det⟩⟩⟩

end UniversalRelativityCert.Physics.Kac3E8UniquenessAndReturnMonoid
