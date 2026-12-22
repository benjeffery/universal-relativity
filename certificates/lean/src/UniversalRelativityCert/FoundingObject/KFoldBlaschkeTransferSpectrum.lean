import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# General `k`-Fold Blaschke Ruelle Transfer Spectrum via Euler–Lagrange Interpolation

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalisation of the exact Euler–Lagrange divided-
difference identities, the `k`-fold Blaschke root-sum recurrence, the exact Ruelle transfer
spectrum on all monomials `0 ≤ m ≤ k + 1`, the derivative-weight identification, and explicit
negative controls over any field `K` (plus a concrete `k = 2` witness over `ℂ`):
1. **Euler–Lagrange Divided-Difference Identities (all `k : ℕ`, any field `K`):** For pairwise
   distinct nodes `w : Fin (k + 1) → K`, defines `Pprime w i = ∏ j ≠ i, (w i - w j)` and
   `eulerSum w j = ∑ i, w i ^ j / Pprime w i`, proving `eulerSum w j = 0` for all `j < k` and
   `eulerSum w k = 1` directly from `Lagrange.eq_interpolate`.
2. **Exact Recurrence on `P_{k,q,z}(w) = w^(k+1) + q z w^k - q w - z` (all `k ≥ 1`):** Given
   `z ≠ 0` and `k + 1` distinct roots `w` of `P_{k,q,z}`, proves `w i ≠ 0`, the negative-one
   sum `eulerSumNeg1 w = z⁻¹`, the linear recurrence
   `eulerSum w (k + t) + q z eulerSum w (k + t - 1) - q eulerSum w t - z eulerSum w (t - 1) = 0`
   for all `t ≥ 1`, the closed form `eulerSum w (k + t) = (-q * z) ^ t` for all `t < k`, and the
   exact boundary sum `eulerSum w (2 * k) = (-q * z) ^ k + q`.
3. **General `k`-Fold Blaschke Ruelle Transfer Spectrum (all `k ≥ 1`, `0 ≤ m ≤ k + 1`):** Defines
   the nodal transfer action `transferK w q z m`, identifies its nodal weight with the exact
   Blaschke derivative weight `z / (w i * BkDerivK q k (w i))` whenever `1 - q * w i ^ k ≠ 0`,
   and proves `transferK w q z 0 = 1`, `transferK w q z m = (-q) ^ m * z ^ m` for all
   `1 ≤ m ≤ k`, the refinement intertwining specialisation
   `transferK w (r ^ k) z k = (-1) ^ k * r ^ (k * k) * z ^ k`, and
   `transferK w q z (k + 1) = (1 - q ^ 2) * z + (-q) ^ (k + 1) * z ^ (k + 1)`.
4. **Negative Controls:** Verifies the flat-clock degeneration (`q = 0`: vanishing on
   `1 ≤ m ≤ k` and `transferK w 0 z (k + 1) = z`), and constructs three explicit distinct roots
   of `P_{2,1/2,1}` in `ℂ` demonstrating `transferK w (1 / 2) 1 1 = -1 / 2 ≠ 0`.

**Intuition:** Lagrange interpolation converts the `k + 1` preimage weights of the degree-`k + 1`
finite Blaschke map `B_{q,k}(w) = w (w^k - q) / (1 - q w^k)` into a pure linear recurrence,
locking every low monomial `1 ≤ m ≤ k` into an exact eigenmode with eigenvalue `(-q)^m` while
exposing the non-eigenmode mixing term `(1 - q^2) z` at degree `k + 1`.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.FoundingObject.KFoldBlaschkeTransferSpectrum

open Polynomial

/-!
## Section 1: Euler–Lagrange Divided-Difference Identities
-/

/-- Nodal derivative factor `P'(w i) = ∏_{j ≠ i} (w i - w j)` for `k + 1` nodes `w`.
-/
def Pprime {K : Type*} [Field K] {k : ℕ} (w : Fin (k + 1) → K) (i : Fin (k + 1)) : K :=
  ∏ j ∈ Finset.univ.erase i, (w i - w j)

/-- Exact Euler–Lagrange divided-difference sum `S_j = ∑_i w_i^j / P'(w_i)`.
-/
def eulerSum {K : Type*} [Field K] {k : ℕ} (w : Fin (k + 1) → K) (j : ℕ) : K :=
  ∑ i : Fin (k + 1), w i ^ j / Pprime w i

/-- Exact negative-one divided-difference sum `S_{-1} = ∑_i w_i⁻¹ / P'(w_i)`.
-/
def eulerSumNeg1 {K : Type*} [Field K] {k : ℕ} (w : Fin (k + 1) → K) : K :=
  ∑ i : Fin (k + 1), (w i)⁻¹ / Pprime w i

/-- Pairwise distinct nodes have non-vanishing nodal derivative factor `Pprime w i ≠ 0`.
-/
lemma Pprime_ne_zero {K : Type*} [Field K] {k : ℕ} {w : Fin (k + 1) → K}
    (hw : Function.Injective w) (i : Fin (k + 1)) : Pprime w i ≠ 0 := by
  unfold Pprime
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j hj
  have hij : j ≠ i := (Finset.mem_erase.mp hj).1
  exact sub_ne_zero.mpr (hw.ne hij.symm)

/-- The `k`-th coefficient of the `i`-th Lagrange basis polynomial equals `(Pprime w i)⁻¹`.
-/
lemma coeff_lagrange_basis_eq {K : Type*} [Field K] {k : ℕ} {w : Fin (k + 1) → K}
    (hw : Function.Injective w) (i : Fin (k + 1)) :
    (Lagrange.basis Finset.univ w i).coeff k = (Pprime w i)⁻¹ := by
  have hdeg : (Lagrange.basis Finset.univ w i).natDegree = k := by
    simpa [Fintype.card_fin] using
      Lagrange.natDegree_basis hw.injOn (Finset.mem_univ i)
  have hlc : (Lagrange.basis Finset.univ w i).leadingCoeff = (Pprime w i)⁻¹ := by
    simpa [Pprime] using
      Lagrange.leadingCoeff_basis hw.injOn (Finset.mem_univ i)
  rw [← hlc, leadingCoeff, hdeg]

/-- Coefficient extraction from Lagrange interpolation recovers `eulerSum w j` for all `j ≤ k`.
-/
lemma coeff_X_pow_eq_eulerSum {K : Type*} [Field K] {k : ℕ} {w : Fin (k + 1) → K}
    (hw : Function.Injective w) {j : ℕ} (hj : j ≤ k) :
    ((X : K[X]) ^ j).coeff k = eulerSum w j := by
  have hdeg : ((X : K[X]) ^ j).degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_fin, degree_X_pow]
    exact_mod_cast Nat.lt_succ_of_le hj
  have hinterp :
      (X : K[X]) ^ j =
        Lagrange.interpolate Finset.univ w (fun i => ((X : K[X]) ^ j).eval (w i)) :=
    Lagrange.eq_interpolate hw.injOn hdeg
  conv_lhs => rw [hinterp]
  simp only [Lagrange.interpolate_apply, eval_pow, eval_X]
  change lcoeff K k (∑ i : Fin (k + 1), C (w i ^ j) * Lagrange.basis Finset.univ w i) = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [coeff_lagrange_basis_eq hw i, div_eq_mul_inv]

/-- Exact Euler–Lagrange vanishing identity: `∑_i w_i^j / P'(w_i) = 0` for all `j < k`.

**Proved:** For any field `K`, any `k : ℕ`, any injective node map `w : Fin (k + 1) → K`, and
any `j < k`, `eulerSum w j = 0`.

**Intuition:** Interpolating `X^j` (strictly below degree `k`) across `k + 1` distinct nodes
produces a polynomial whose degree-`k` coefficient vanishes identically.
-/
@[unconditional]
theorem eulerSum_lt_eq_zero {K : Type*} [Field K] {k : ℕ} {w : Fin (k + 1) → K}
    (hw : Function.Injective w) {j : ℕ} (hj : j < k) : eulerSum w j = 0 := by
  rw [← coeff_X_pow_eq_eulerSum hw hj.le, coeff_X_pow]
  simp [hj.ne']

/-- Exact Euler–Lagrange normalisation identity: `∑_i w_i^k / P'(w_i) = 1`.

**Proved:** For any field `K`, any `k : ℕ`, and any injective node map `w : Fin (k + 1) → K`,
`eulerSum w k = 1`.

**Intuition:** Interpolating the monic degree-`k` monomial `X^k` across `k + 1` distinct nodes
recovers leading coefficient `1` as the divided-difference sum `∑_i w_i^k / P'(w_i)`.
-/
@[unconditional]
theorem eulerSum_eq_one {K : Type*} [Field K] {k : ℕ} {w : Fin (k + 1) → K}
    (hw : Function.Injective w) : eulerSum w k = 1 := by
  rw [← coeff_X_pow_eq_eulerSum hw le_rfl, coeff_X_pow_self]

/-!
## Section 2: Exact Recurrence on `P_{k,q,z}(w) = w^(k+1) + q z w^k - q w - z`
-/

/-- The preimage characteristic polynomial `P_{k,q,z}(w) = w^(k+1) + q z w^k - q w - z`.
-/
def Ppoly {K : Type*} [CommRing K] (k : ℕ) (q z w : K) : K :=
  w ^ (k + 1) + q * z * w ^ k - q * w - z

/-- When `k ≥ 1` and `z ≠ 0`, no root of `P_{k,q,z}` vanishes.
-/
lemma root_ne_zero {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q z x : K}
    (hz : z ≠ 0) (hroot : Ppoly k q z x = 0) : x ≠ 0 := by
  intro hx
  subst hx
  unfold Ppoly at hroot
  have hk0 : k ≠ 0 := by omega
  have h1 : (0 : K) ^ (k + 1) = 0 := zero_pow (Nat.succ_ne_zero k)
  have h2 : (0 : K) ^ k = 0 := zero_pow hk0
  rw [h1, h2] at hroot
  apply hz
  linear_combination -hroot

/-- Exact negative-one divided-difference sum `∑_i w_i⁻¹ / P'(w_i) = z⁻¹` for all `k ≥ 1`.

**Proved:** For any field `K`, any `k ≥ 1`, any `q z : K` with `z ≠ 0`, and any injective family
`w : Fin (k + 1) → K` of roots of `Ppoly k q z`, `eulerSumNeg1 w = z⁻¹`.

**Intuition:** Clearing the constant term of `P_{k,q,z}` expresses `z w_i⁻¹` in terms of
monomials of degree `k`, `k - 1`, and `0`, reducing the sum directly to `eulerSum w k = 1`.
-/
@[unconditional]
theorem eulerSum_neg_one {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w) (hz : z ≠ 0)
    (hroot : ∀ i, Ppoly k q z (w i) = 0) : eulerSumNeg1 w = z⁻¹ := by
  have hmul : z * eulerSumNeg1 w = 1 := by
    have hstep : z * eulerSumNeg1 w =
        eulerSum w k + q * z * eulerSum w (k - 1) - q * eulerSum w 0 := by
      unfold eulerSumNeg1 eulerSum
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hwi : w i ≠ 0 := root_ne_zero hk hz (hroot i)
      have hr : w i ^ (k + 1) + q * z * w i ^ k - q * w i - z = 0 := hroot i
      have hpowk : w i ^ k = w i ^ (k - 1) * w i := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      have hpowk1 : w i ^ (k + 1) = w i ^ k * w i := pow_succ (w i) k
      have hinv : z * (w i)⁻¹ = w i ^ k + q * z * w i ^ (k - 1) - q := by
        have hz_eq : z = (w i ^ k + q * z * w i ^ (k - 1) - q) * w i := by
          have hqzk : q * z * w i ^ k = q * z * (w i ^ (k - 1) * w i) := by rw [← hpowk]
          rw [hpowk1, hqzk] at hr
          linear_combination -hr
        conv_lhs => rw [hz_eq]
        field_simp [hwi]
      calc
        z * ((w i)⁻¹ / Pprime w i) = (z * (w i)⁻¹) / Pprime w i := by ring
        _ = (w i ^ k + q * z * w i ^ (k - 1) - q) / Pprime w i := by rw [hinv]
        _ = w i ^ k / Pprime w i + q * z * (w i ^ (k - 1) / Pprime w i)
            - q * (w i ^ 0 / Pprime w i) := by
              simp only [pow_zero]
              ring
    rw [hstep, eulerSum_eq_one hw, eulerSum_lt_eq_zero hw (by omega : k - 1 < k),
        eulerSum_lt_eq_zero hw (by omega : 0 < k)]
    ring
  calc
    eulerSumNeg1 w = z⁻¹ * (z * eulerSumNeg1 w) := by field_simp [hz]
    _ = z⁻¹ * 1 := by rw [hmul]
    _ = z⁻¹ := mul_one _

/-- Exact four-term linear recurrence for Euler–Lagrange sums on roots of `P_{k,q,z}`.

**Proved:** For any field `K`, any `k : ℕ`, any `q z : K`, any root family `w : Fin (k + 1) → K`
of `Ppoly k q z`, and any `t ≥ 1`,
`eulerSum w (k + t) + q * z * eulerSum w (k + t - 1) - q * eulerSum w t - z * eulerSum w (t - 1) = 0`.

**Intuition:** Multiplying the defining relation `P_{k,q,z}(w_i) = 0` by `w_i^(t - 1) / P'(w_i)`
and summing over all `k + 1` roots propagates the characteristic equation to all divided moments.
-/
@[unconditional]
theorem eulerSum_recurrence {K : Type*} [Field K] {k : ℕ} {q z : K}
    {w : Fin (k + 1) → K} (hroot : ∀ i, Ppoly k q z (w i) = 0) {t : ℕ} (ht : 1 ≤ t) :
    eulerSum w (k + t) + q * z * eulerSum w (k + t - 1)
      - q * eulerSum w t - z * eulerSum w (t - 1) = 0 := by
  unfold eulerSum
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero ?_
  intro i _
  have hr : w i ^ (k + 1) + q * z * w i ^ k - q * w i - z = 0 := hroot i
  have h1 : w i ^ (k + t) = w i ^ (k + 1) * w i ^ (t - 1) := by
    rw [← pow_add]; congr 1; omega
  have h2 : w i ^ (k + t - 1) = w i ^ k * w i ^ (t - 1) := by
    rw [← pow_add]; congr 1; omega
  have h3 : w i ^ t = w i * w i ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
    ring
  have hnum : w i ^ (k + t) + q * z * w i ^ (k + t - 1)
      - q * w i ^ t - z * w i ^ (t - 1) = 0 := by
    rw [h1, h2, h3]
    linear_combination w i ^ (t - 1) * hr
  calc
    w i ^ (k + t) / Pprime w i
        + q * z * (w i ^ (k + t - 1) / Pprime w i)
        - q * (w i ^ t / Pprime w i)
        - z * (w i ^ (t - 1) / Pprime w i)
      = (w i ^ (k + t) + q * z * w i ^ (k + t - 1)
          - q * w i ^ t - z * w i ^ (t - 1)) / Pprime w i := by ring
    _ = 0 / Pprime w i := by rw [hnum]
    _ = 0 := zero_div _

/-- Closed-form Euler–Lagrange power sums in the pure geometric window `t < k`.

**Proved:** For any field `K`, any `k : ℕ`, any `q z : K`, any injective root family
`w : Fin (k + 1) → K` of `Ppoly k q z`, and any `t < k`, `eulerSum w (k + t) = (-q * z) ^ t`.

**Intuition:** Because the lower terms `S_t` and `S_{t-1}` vanish identically for `t < k`, the
four-term recurrence collapses to pure geometric multiplication by `-q * z`.
-/
@[unconditional]
theorem eulerSum_pow_closed_form {K : Type*} [Field K] {k : ℕ} {q z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w)
    (hroot : ∀ i, Ppoly k q z (w i) = 0) :
    ∀ t : ℕ, t < k → eulerSum w (k + t) = (-q * z) ^ t
  | 0, _ => by
      simp [eulerSum_eq_one hw]
  | t + 1, ht => by
      have hrec := eulerSum_recurrence hroot (show 1 ≤ t + 1 by omega)
      have hsub : k + (t + 1) - 1 = k + t := by omega
      have hsubt : t + 1 - 1 = t := by omega
      rw [hsub, hsubt] at hrec
      have hih := eulerSum_pow_closed_form hw hroot t (by omega)
      have hz1 : eulerSum w (t + 1) = 0 := eulerSum_lt_eq_zero hw ht
      have hz0 : eulerSum w t = 0 := eulerSum_lt_eq_zero hw (by omega)
      rw [hih, hz1, hz0] at hrec
      have hstep : eulerSum w (k + (t + 1)) = (-q * z) * (-q * z) ^ t := by
        linear_combination hrec
      rw [hstep, pow_succ']

/-- Exact boundary Euler–Lagrange sum `S_{2k} = (-q * z)^k + q` for all `k ≥ 1`.

**Proved:** For any field `K`, any `k ≥ 1`, any `q z : K`, and any injective root family
`w : Fin (k + 1) → K` of `Ppoly k q z`, `eulerSum w (2 * k) = (-q * z) ^ k + q`.

**Intuition:** At `t = k`, the normalisation term `q * S_k = q` enters the recurrence for the
first time, adding `+q` to the pure geometric power `(-q * z)^k`.
-/
@[unconditional]
theorem eulerSum_2k_exact {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w)
    (hroot : ∀ i, Ppoly k q z (w i) = 0) :
    eulerSum w (2 * k) = (-q * z) ^ k + q := by
  have hrec := eulerSum_recurrence hroot hk
  have h2k : k + k = 2 * k := by omega
  have hsub : 2 * k - 1 = k + (k - 1) := by omega
  rw [h2k, hsub] at hrec
  rw [eulerSum_pow_closed_form hw hroot (k - 1) (by omega),
      eulerSum_eq_one hw,
      eulerSum_lt_eq_zero hw (by omega : k - 1 < k)] at hrec
  have hpow : (-q * z) * (-q * z) ^ (k - 1) = (-q * z) ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  linear_combination hrec + hpow

/-!
## Section 3: General `k`-Fold Blaschke Ruelle Transfer Spectrum
-/

/-- Explicit derivative of the degree-`k + 1` finite Blaschke product
`B_{q,k}(w) = w (w^k - q) / (1 - q w^k)`.
-/
def BkDerivK {K : Type*} [Field K] (q : K) (k : ℕ) (w : K) : K :=
  (((k : K) + 1) * w ^ k - q - q * w ^ (2 * k) - ((k : K) - 1) * q ^ 2 * w ^ k) /
    (1 - q * w ^ k) ^ 2

/-- Nodal Ruelle transfer operator action on the monomial `w^m` at image point `z`:
`∑_i (z (1 - q w_i^k) / (w_i P'(w_i))) * w_i^m`.
-/
def transferK {K : Type*} [Field K] {k : ℕ} (w : Fin (k + 1) → K) (q z : K) (m : ℕ) : K :=
  ∑ i : Fin (k + 1), (z * (1 - q * w i ^ k) / (w i * Pprime w i)) * w i ^ m

/-- Polynomial factorisation `P_{k,q,z}(X) = ∏_i (X - w_i)` for `k + 1` distinct roots.
-/
lemma Ppoly_eq_prod {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w)
    (hroot : ∀ i, Ppoly k q z (w i) = 0) :
    (X ^ (k + 1) + C (q * z) * X ^ k - C q * X - C z : K[X]) =
      ∏ i : Fin (k + 1), (X - C (w i)) := by
  let Q : K[X] := X ^ (k + 1) + C (q * z) * X ^ k - C q * X - C z
  let R : K[X] := ∏ i : Fin (k + 1), (X - C (w i))
  have hQ_coeff : Q.coeff (k + 1) = 1 := by
    have hk0 : k ≠ 0 := by omega
    simp only [Q, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    simp [hk0]
  have hQ_deg : Q.natDegree ≤ k + 1 := by
    refine le_trans (natDegree_sub_le _ _) ?_
    refine max_le ?_ (by simp)
    refine le_trans (natDegree_sub_le _ _) ?_
    refine max_le ?_ (by
      exact le_trans (natDegree_C_mul_le _ _) (by simp))
    refine le_trans (natDegree_add_le _ _) ?_
    refine max_le (by simp) ?_
    exact le_trans (natDegree_C_mul_le _ _) (by simp)
  have hR_monic : R.Monic := monic_prod_X_sub_C w Finset.univ
  have hR_deg : R.natDegree = k + 1 := by
    simp [R, Fintype.card_fin]
  have hR_coeff : R.coeff (k + 1) = 1 := by
    rw [← hR_deg]
    exact hR_monic.coeff_natDegree
  have hdiff_deg : (Q - R).degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_fin]
    have hle : (Q - R).natDegree ≤ k := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [coeff_sub]
      by_cases hmk : m = k + 1
      · subst hmk; rw [hQ_coeff, hR_coeff, sub_self]
      · have hgt : k + 1 < m := by omega
        have h1 : Q.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg hgt)
        have h2 : R.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h1, h2, sub_self]
    by_cases hzero : Q - R = 0
    · rw [hzero, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hzero]
      exact_mod_cast Nat.lt_succ_of_le hle
  have hdiff_eval : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), (Q - R).eval (w i) = 0 := by
    intro i _
    have hQi : Q.eval (w i) = 0 := by
      simpa [Q, Ppoly, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hroot i
    have hRi : R.eval (w i) = 0 := by
      simp only [R, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [eval_sub, hQi, hRi, sub_self]
  have hinterp := Lagrange.eq_interpolate_of_eval_eq (fun _ => (0 : K)) hw.injOn hdiff_deg hdiff_eval
  have hzero : Q - R = 0 := by
    simpa [Lagrange.interpolate_apply] using hinterp
  exact sub_eq_zero.mp hzero

/-- Exact derivative identity `P'_{k,q,z}(w_i) = Pprime w i` at every distinct root `w_i`.
-/
lemma Ppoly_deriv_eq_Pprime {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w)
    (hroot : ∀ i, Ppoly k q z (w i) = 0) (i : Fin (k + 1)) :
    ((k : K) + 1) * w i ^ k + (k : K) * q * z * w i ^ (k - 1) - q = Pprime w i := by
  have hfac := Ppoly_eq_prod hk hw hroot
  have hderiv := congr_arg (fun p : K[X] => (derivative p).eval (w i)) hfac
  have hlhs :
      (derivative (X ^ (k + 1) + C (q * z) * X ^ k - C q * X - C z : K[X])).eval (w i) =
        ((k : K) + 1) * w i ^ k + (k : K) * q * z * w i ^ (k - 1) - q := by
    simp only [map_sub, map_add, derivative_C_mul, derivative_X_pow, derivative_X,
      derivative_C, mul_one, sub_zero, eval_sub, eval_add, eval_mul, eval_pow,
      eval_C, eval_X, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hrhs : (derivative (∏ j : Fin (k + 1), (X - C (w j)))).eval (w i) = Pprime w i := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => X - C (w j)) (Finset.mem_univ i)]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_prod, sub_self,
      zero_mul, add_zero]
    rfl
  rw [hlhs, hrhs] at hderiv
  exact hderiv

/-- Nodal weight identification: `z (1 - q w_i^k) / (w_i P'(w_i)) = z / (w_i B'_{q,k}(w_i))`.

**Proved:** For any field `K`, any `k ≥ 1`, any `q z : K` with `z ≠ 0`, any injective root family
`w : Fin (k + 1) → K` of `Ppoly k q z`, and any node `i` with `1 - q * w i ^ k ≠ 0`,
`z * (1 - q * w i ^ k) / (w i * Pprime w i) = z / (w i * BkDerivK q k (w i))`.

**Intuition:** At every preimage `w_i` solving `B_{q,k}(w_i) = z`, the Blaschke derivative
`B'_{q,k}(w_i)` equals `P'(w_i) / (1 - q w_i^k)`, so the nodal Lagrange weight matches the
standard Ruelle transfer weight `z / (w_i B'_{q,k}(w_i))`.
-/
@[unconditional]
theorem transferK_weight_eq {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w) (hz : z ≠ 0)
    (hroot : ∀ i, Ppoly k q z (w i) = 0) (i : Fin (k + 1))
    (hden : 1 - q * w i ^ k ≠ 0) :
    z * (1 - q * w i ^ k) / (w i * Pprime w i) = z / (w i * BkDerivK q k (w i)) := by
  have hwi : w i ≠ 0 := root_ne_zero hk hz (hroot i)
  have hP' : Pprime w i ≠ 0 := Pprime_ne_zero hw i
  have hder : BkDerivK q k (w i) = Pprime w i / (1 - q * w i ^ k) := by
    rw [← Ppoly_deriv_eq_Pprime hk hw hroot i]
    unfold BkDerivK
    have hr : w i ^ (k + 1) + q * z * w i ^ k - q * w i - z = 0 := hroot i
    have hpowk : w i ^ k = w i ^ (k - 1) * w i := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hpowk1 : w i ^ (k + 1) = w i ^ k * w i := pow_succ (w i) k
    have hpow2k : w i ^ (2 * k) = w i ^ k * w i ^ k := by
      rw [← pow_add]; congr 1; omega
    have hzw : z * (1 - q * w i ^ k) = w i * (w i ^ k - q) := by
      rw [hpowk1] at hr
      linear_combination -hr
    have hnum :
        (((k : K) + 1) * w i ^ k - q - q * w i ^ (2 * k) - ((k : K) - 1) * q ^ 2 * w i ^ k) =
          (((k : K) + 1) * w i ^ k + (k : K) * q * z * w i ^ (k - 1) - q) *
            (1 - q * w i ^ k) := by
      have hterm :
          (k : K) * q * z * w i ^ (k - 1) * (1 - q * w i ^ k) =
            (k : K) * q * (w i ^ k - q) * w i ^ k := by
        calc
          (k : K) * q * z * w i ^ (k - 1) * (1 - q * w i ^ k)
            = (k : K) * q * w i ^ (k - 1) * (z * (1 - q * w i ^ k)) := by ring
          _ = (k : K) * q * w i ^ (k - 1) * (w i * (w i ^ k - q)) := by rw [hzw]
          _ = (k : K) * q * (w i ^ (k - 1) * w i) * (w i ^ k - q) := by ring
          _ = (k : K) * q * (w i ^ k - q) * w i ^ k := by rw [← hpowk]; ring
      rw [hpow2k]
      linear_combination -hterm
    rw [hnum]
    field_simp [hden]
  rw [hder]
  field_simp [hwi, hP', hden]

/-- Constant mode invariance: `transferK w q z 0 = 1` for all `k ≥ 1`.

**Proved:** For any field `K`, any `k ≥ 1`, any `q z : K` with `z ≠ 0`, and any injective root
family `w : Fin (k + 1) → K` of `Ppoly k q z`, `transferK w q z 0 = 1`.

**Intuition:** The Ruelle transfer operator preserves the constant function `1`, reflecting
conservation of total probability mass across the `k + 1` preimages of `z`.
-/
@[unconditional]
theorem transferK_zero {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w) (hz : z ≠ 0)
    (hroot : ∀ i, Ppoly k q z (w i) = 0) : transferK w q z 0 = 1 := by
  have hsplit : transferK w q z 0 = z * (eulerSumNeg1 w - q * eulerSum w (k - 1)) := by
    unfold transferK eulerSumNeg1 eulerSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hwi : w i ≠ 0 := root_ne_zero hk hz (hroot i)
    have hP' : Pprime w i ≠ 0 := Pprime_ne_zero hw i
    have hpowk : w i ^ k = w i ^ (k - 1) * w i := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpowk, pow_zero, mul_one]
    field_simp [hwi, hP']
  rw [hsplit, eulerSum_neg_one hk hw hz hroot, eulerSum_lt_eq_zero hw (by omega : k - 1 < k)]
  field_simp [hz]
  ring

/-- Reduction of positive monomial transfer actions to two Euler–Lagrange sums.
-/
lemma transferK_pos_eq {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w) (hz : z ≠ 0)
    (hroot : ∀ i, Ppoly k q z (w i) = 0) {m : ℕ} (hm : 1 ≤ m) :
    transferK w q z m = z * (eulerSum w (m - 1) - q * eulerSum w (k + (m - 1))) := by
  unfold transferK eulerSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hwi : w i ≠ 0 := root_ne_zero hk hz (hroot i)
  have hP' : Pprime w i ≠ 0 := Pprime_ne_zero hw i
  have hpowm : w i ^ m = w i ^ (m - 1) * w i := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hpowkm : w i ^ k * w i ^ (m - 1) = w i ^ (k + (m - 1)) := by
    rw [← pow_add]
  rw [hpowm, ← hpowkm]
  field_simp [hwi, hP']

/-- Exact `k`-fold Blaschke Ruelle eigenmode law for all `1 ≤ m ≤ k`.

**Proved:** For any field `K`, any `k ≥ 1`, any `q z : K` with `z ≠ 0`, any injective root family
`w : Fin (k + 1) → K` of `Ppoly k q z`, and any `m` with `1 ≤ m ≤ k`,
`transferK w q z m = (-q) ^ m * z ^ m`.

**Intuition:** Every low monomial `w^m` (`1 ≤ m ≤ k`) is an exact eigenfunction of the `k`-fold
Blaschke Ruelle transfer operator with eigenvalue `(-q)^m`, completing the general-`k` transfer
spectrum formula.
-/
@[unconditional]
theorem transferK_eigenmode {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w) (hz : z ≠ 0)
    (hroot : ∀ i, Ppoly k q z (w i) = 0) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    transferK w q z m = (-q) ^ m * z ^ m := by
  rw [transferK_pos_eq hk hw hz hroot hm1]
  rw [eulerSum_lt_eq_zero hw (by omega : m - 1 < k),
      eulerSum_pow_closed_form hw hroot (m - 1) (by omega)]
  have hstep : z * (0 - q * (-q * z) ^ (m - 1)) = (-q * z) ^ m := by
    calc
      z * (0 - q * (-q * z) ^ (m - 1)) = (-q * z) * (-q * z) ^ (m - 1) := by ring
      _ = (-q * z) ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm1]
  rw [hstep, mul_pow]

/-- Refinement intertwining eigenvalue at `m = k` and `q = r^k`.

**Proved:** For any field `K`, any `k ≥ 1`, any `r z : K` with `z ≠ 0`, and any injective root
family `w : Fin (k + 1) → K` of `Ppoly k (r ^ k) z`,
`transferK w (r ^ k) z k = (-1) ^ k * r ^ (k * k) * z ^ k`.

**Intuition:** Under `k`-fold refinement `q = r^k`, the top pure eigenmode `w^k` contracts by
`(-1)^k r^{k²}`, matching the leading eigenvalue `-r^{k²}` of the semiconjugated map `B̃_{r^k,k}`
evaluated at `w^k`.
-/
@[unconditional]
theorem transferK_k_intertwine {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {r z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w) (hz : z ≠ 0)
    (hroot : ∀ i, Ppoly k (r ^ k) z (w i) = 0) :
    transferK w (r ^ k) z k = (-1) ^ k * r ^ (k * k) * z ^ k := by
  rw [transferK_eigenmode hk hw hz hroot hk le_rfl]
  rw [show -r ^ k = (-1 : K) * r ^ k by ring, mul_pow, ← pow_mul]

/-- Exact first non-eigenmode transfer action at degree `m = k + 1`.

**Proved:** For any field `K`, any `k ≥ 1`, any `q z : K` with `z ≠ 0`, and any injective root
family `w : Fin (k + 1) → K` of `Ppoly k q z`,
`transferK w q z (k + 1) = (1 - q ^ 2) * z + (-q) ^ (k + 1) * z ^ (k + 1)`.

**Intuition:** At degree `k + 1`, the transfer operator ceases to be diagonal on monomials,
coupling `z^(k + 1)` back to `z` with exact off-diagonal coefficient `1 - q^2`.
-/
@[unconditional]
theorem transferK_k_plus_one {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w) (hz : z ≠ 0)
    (hroot : ∀ i, Ppoly k q z (w i) = 0) :
    transferK w q z (k + 1) = (1 - q ^ 2) * z + (-q) ^ (k + 1) * z ^ (k + 1) := by
  rw [transferK_pos_eq hk hw hz hroot (show 1 ≤ k + 1 by omega)]
  have hsub : k + 1 - 1 = k := by omega
  have h2k : k + k = 2 * k := by omega
  rw [hsub, h2k, eulerSum_eq_one hw, eulerSum_2k_exact hk hw hroot]
  rw [show (-q) ^ (k + 1) * z ^ (k + 1) = (-q * z) ^ (k + 1) by rw [mul_pow],
      pow_succ']
  ring

/-!
## Section 4: Negative Controls and Concrete `k = 2` Witness over `ℂ`
-/

/-- Flat-clock negative control (`q = 0`): all modes `1 ≤ m ≤ k` vanish identically.

**Proved:** For any field `K`, any `k ≥ 1`, any `z ≠ 0`, any injective root family
`w : Fin (k + 1) → K` of `Ppoly k 0 z`, and any `1 ≤ m ≤ k`, `transferK w 0 z m = 0`.

**Intuition:** When the clock deformation parameter `q` vanishes, every low-degree eigenmode
collapses to zero, exposing the nilpotent flat-clock transfer spectrum.
-/
@[unconditional]
theorem transferK_flat_eigenmode {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w) (hz : z ≠ 0)
    (hroot : ∀ i, Ppoly k 0 z (w i) = 0) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    transferK w 0 z m = 0 := by
  rw [transferK_eigenmode hk hw hz hroot hm1 hmk]
  simp [zero_pow (by omega : m ≠ 0)]

/-- Flat-clock negative control (`q = 0`): at degree `k + 1`, `transferK w 0 z (k + 1) = z`.

**Proved:** For any field `K`, any `k ≥ 1`, any `z ≠ 0`, and any injective root family
`w : Fin (k + 1) → K` of `Ppoly k 0 z`, `transferK w 0 z (k + 1) = z`.

**Intuition:** Under the flat map `w ↦ w^(k + 1)`, the monomial `w^(k + 1)` pushes forward
directly to `z` with unit weight and zero diagonal term.
-/
@[unconditional]
theorem transferK_flat_k_plus_one {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w) (hz : z ≠ 0)
    (hroot : ∀ i, Ppoly k 0 z (w i) = 0) :
    transferK w 0 z (k + 1) = z := by
  rw [transferK_k_plus_one hk hw hz hroot]
  simp [zero_pow (Nat.succ_ne_zero k)]

/-- Explicit concrete `k = 2` root triple of `P_{2, 1/2, 1}(w) = (w - 1)(w² + (3/2) w + 1)` in `ℂ`.
-/
noncomputable def witnessRootsK2 : Fin 3 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => ⟨(-3 : ℝ) / 4, Real.sqrt 7 / 4⟩
  | ⟨2, _⟩ => ⟨(-3 : ℝ) / 4, -(Real.sqrt 7 / 4)⟩

/-- Concrete non-zero intermediate-mode witness at `k = 2, q = 1 / 2, z = 1` over `ℂ`.

**Proved:** Over `ℂ`, the explicit triple `witnessRootsK2` is injective, consists of roots of
`Ppoly 2 (1 / 2) 1`, satisfies `transferK witnessRootsK2 (1 / 2) 1 1 = -(1 / 2)`, and hence
`transferK witnessRootsK2 (1 / 2) 1 1 ≠ 0`.

**Intuition:** Unlike the pure power map, the `k = 2` Blaschke transfer operator has a nonzero
intermediate mode `m = 1` (`1 ≤ m < k`) with eigenvalue `-q = -1/2`.
-/
@[unconditional]
theorem transferK_k2_nonzero_witness :
    Function.Injective witnessRootsK2 ∧
    (∀ i, Ppoly 2 (1 / 2 : ℂ) 1 (witnessRootsK2 i) = 0) ∧
    transferK witnessRootsK2 (1 / 2 : ℂ) 1 1 = -(1 / 2 : ℂ) ∧
    transferK witnessRootsK2 (1 / 2 : ℂ) 1 1 ≠ 0 := by
  have hsq : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hinj : Function.Injective witnessRootsK2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [witnessRootsK2] at hij ⊢
    · exfalso; have h := congr_arg Complex.re hij; norm_num at h
    · exfalso; have h := congr_arg Complex.re hij; norm_num at h
    · exfalso; have h := congr_arg Complex.re hij; norm_num at h
    · exfalso; have h := congr_arg Complex.im hij; linarith
    · exfalso; have h := congr_arg Complex.re hij; norm_num at h
    · exfalso; have h := congr_arg Complex.im hij; linarith
  have hroot : ∀ i : Fin 3, Ppoly 2 (1 / 2 : ℂ) 1 (witnessRootsK2 i) = 0 := by
    intro i
    fin_cases i
    · unfold Ppoly witnessRootsK2; norm_num
    · unfold Ppoly witnessRootsK2
      apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;> nlinarith [hsq]
    · unfold Ppoly witnessRootsK2
      apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;> nlinarith [hsq]
  have heig : transferK witnessRootsK2 (1 / 2 : ℂ) 1 1 = -(1 / 2 : ℂ) := by
    rw [transferK_eigenmode (by omega : 1 ≤ 2) hinj one_ne_zero hroot
        (by omega : 1 ≤ 1) (by omega : 1 ≤ 2)]
    norm_num
  have hne : transferK witnessRootsK2 (1 / 2 : ℂ) 1 1 ≠ 0 := by
    rw [heig]; norm_num
  exact ⟨hinj, hroot, heig, hne⟩

/-!
## Section 5: Headline Theorem
-/

/-- Headline theorem packaging the general `k`-fold Blaschke Ruelle transfer spectrum.

**Proved:** For any field `K`, any `k ≥ 1`, any `q z : K` with `z ≠ 0`, and any injective root
family `w : Fin (k + 1) → K` of `Ppoly k q z`, establishes simultaneously:
1. the Euler–Lagrange identities `eulerSum w j = 0` (`j < k`), `eulerSum w k = 1`, and
   `eulerSumNeg1 w = z⁻¹`;
2. the power-sum formulas `eulerSum w (k + t) = (-q * z) ^ t` (`t < k`) and
   `eulerSum w (2 * k) = (-q * z) ^ k + q`;
3. the Ruelle transfer spectrum `transferK w q z 0 = 1`,
   `transferK w q z m = (-q) ^ m * z ^ m` (`1 ≤ m ≤ k`), and
   `transferK w q z (k + 1) = (1 - q ^ 2) * z + (-q) ^ (k + 1) * z ^ (k + 1)`.

**Intuition:** Combines Euler–Lagrange interpolation, the preimage recurrence, and the exact
monomial action into a single unconditional characterisation of the `k`-fold Blaschke transfer
operator across all degrees `k ≥ 1`.
-/
@[unconditional]
theorem kfold_blaschke_transfer_spectrum_headline
    {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) {q z : K}
    {w : Fin (k + 1) → K} (hw : Function.Injective w) (hz : z ≠ 0)
    (hroot : ∀ i, Ppoly k q z (w i) = 0) :
    (∀ j < k, eulerSum w j = 0) ∧
    eulerSum w k = 1 ∧
    eulerSumNeg1 w = z⁻¹ ∧
    (∀ t < k, eulerSum w (k + t) = (-q * z) ^ t) ∧
    eulerSum w (2 * k) = (-q * z) ^ k + q ∧
    transferK w q z 0 = 1 ∧
    (∀ m, 1 ≤ m → m ≤ k → transferK w q z m = (-q) ^ m * z ^ m) ∧
    transferK w q z (k + 1) = (1 - q ^ 2) * z + (-q) ^ (k + 1) * z ^ (k + 1) :=
  ⟨fun _ hj => eulerSum_lt_eq_zero hw hj,
   eulerSum_eq_one hw,
   eulerSum_neg_one hk hw hz hroot,
   fun t ht => eulerSum_pow_closed_form hw hroot t ht,
   eulerSum_2k_exact hk hw hroot,
   transferK_zero hk hw hz hroot,
   fun _ hm1 hmk => transferK_eigenmode hk hw hz hroot hm1 hmk,
   transferK_k_plus_one hk hw hz hroot⟩

end UniversalRelativityCert.FoundingObject.KFoldBlaschkeTransferSpectrum
