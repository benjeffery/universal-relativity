import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Arithmetic.FiniteModularThermalTime
import UniversalRelativityCert.Arithmetic.TypeIII1RatioSetHSMIFloorAnd2DPeierls

/-!
# Constructive Araki–Woods / Powers Type `III₁` Infinite Restricted Tensor Product

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the constructive infinite
restricted tensor product (ITPFI) of non-commuting `M₂(ℂ)` GNS switches, its global modular
unitary group, modular conjugation, commutant swap, the vacuum-overlap dichotomy, density of the
modular eigenvalue ratios of the chosen two-prime product state, a single-prime ratio-set negative
control, and the unique golden-ratio self-similar Boltzmann switch.
1. **Local `M₂(ℂ)` GNS switch & modular eigenbasis (`local_gns_switch_orthonormal_eigenbasis`):**
   for every `0 < lam < 1`, the faithful state `localStateProb lam = ![1/(1+lam), lam/(1+lam)]`
   induces an explicit Hilbert–Schmidt orthonormal basis `localONB lam : Fin 4 → M₂(ℂ)` starting
   with the cyclic-separating vacuum `localVacuum lam = ρ^{1/2}` such that `modFlow` acts
   diagonally with eigenvalues `(1, 1, exp(-i t log lam), exp(+i t log lam))`, Hermitian
   conjugation `X ↦ Xᴴ` swaps `2 ↔ 3`, commutes with `modFlow`, and satisfies Tomita's identity
   `localTomitaS lam (A * Ω) = Aᴴ * Ω`.
2. **Completed infinite restricted tensor product Hilbert space (`hinf_orthonormal_basis_and_infinite_dim`):**
   `HInf := lp (fun _ : (ℕ →₀ Fin 4) => ℂ) 2` carries Mathlib's complete `InnerProductSpace ℂ`
   structure, an infinite orthonormal basis `basisVec α` with global vacuum `globalVac = basisVec 0`,
   and finite-support elementary tensors `elemTensor lam S v` obeying support-extension invariance
   and the exact von Neumann product inner product `⟨⨂ v_k, ⨂ w_k⟩ = ∏_{k ∈ S} ⟨v_k, w_k⟩_F`.
3. **Global modular flow, conjugation, local algebra & commutant (`global_modular_group_conjugation_and_commutant`):**
   defines `globalModU lam t`, `globalModJ`, `siteLeftOp lam k A`, and `siteRightOp lam k B` on
   all of `HInf`; proves the 1-parameter unitary group law, anti-unitary involution law,
   `J Δ^{it} = Δ^{it} J`, full left–right commutativity across all site pairs `(k, j)`, exact
   Tomita–Takesaki swap `J L_k(A) J = R_k(Aᴴ)`, spatial implementation
   `Δ^{it} L_k(A) Δ^{-it} = L_k(σ_t(A))`, vacuum expectation `= state`, and exact finite-cylinder
   KMS detailed balance.
4. **Vacuum-overlap dichotomy (`araki_woods_type_i_vs_non_type_i_dichotomy`):**
   proves that `Summable lam` bounds the vacuum overlap product uniformly below by
   `exp(-∑' k, lam k) > 0` (supercritical witness `1/(k+2)²` with floor `exp(-2)`), whereas
   `∑_{k < N} lam k → +∞` forces `vacuumOverlapProd lam N → 0` (harmonic critical witness
   `1/(k+2)`).
5. **Two-prime ratio density vs. single-prime control (`araki_woods_two_prime_type_iii1_vs_single_prime_control`):**
   for the alternating `{1/2, 1/3}` product state the vacuum overlap tends to `0` and every
   `2^a * 3^b` (`a, b : ℤ`) is an exact modular eigenvalue ratio on `FockConfig`, so the ratio set
   of this state is dense in `(0, ∞)`; for the constant `{1/2}` product state the overlap also
   tends to `0` yet the ratios stay inside `2^ℤ` and `3` is not in their closure.
6. **Golden-ratio self-similar switch (`golden_ratio_self_similar_switch_and_type_iii_control`):**
   proves `φ⁻¹ = (√5 - 1) / 2` is the unique `lam > 0` with `localStateProb lam 0 = lam`, yet the
   homogeneous `φ⁻¹` product state has ratios inside `φ^ℤ` and `2` is not in their closure.

**Intuition:** Constructs the completed GNS Hilbert space of coupled non-commuting thermal
switches and isolates the arithmetic conditions under which the chosen product state's modular
ratios are discrete or dense.

* **Scope:** The construction gives the restricted tensor product `HInf`, its modular group and
  conjugation, the local algebras `M_loc` and `M'_loc`, and the vacuum overlaps and modular
  eigenvalue ratios of the specified states.
* **Verification status:** All theorems are unconditional (`𝒱 = ∅`) from standard Lean kernel
  foundations. The product state `twoThreeSeq` uses independent sites with alternating ratios `1/2`
  and `1/3`.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor

open scoped BigOperators Matrix ComplexConjugate lp
open Filter Topology
open UniversalRelativityCert.Arithmetic.FiniteModularThermalTime
  (state modFlowC modFlow three_phase_harmonic_and_square_bounds)
open UniversalRelativityCert.Arithmetic.TypeIII1RatioSetHSMIFloorAnd2DPeierls
  (frobInner ratio_set_2_3_dense_in_pos two_zpow_gap_from_three)

/-! ## Section 1: Local `M₂(ℂ)` GNS Switch & Orthonormal Modular Eigenbasis -/

/-- Faithful diagonal state probabilities `p₀ = 1 / (1 + lam)`, `p₁ = lam / (1 + lam)`. -/
noncomputable def localStateProb (lam : ℝ) : Fin 2 → ℝ :=
  ![1 / (1 + lam), lam / (1 + lam)]

/-- Strict positivity of `localStateProb lam` for `lam > 0`. -/
lemma localStateProb_pos {lam : ℝ} (hlam : 0 < lam) (i : Fin 2) :
    0 < localStateProb lam i := by
  fin_cases i
  · simp only [localStateProb]; exact div_pos (by linarith) (by linarith)
  · simp only [localStateProb]; exact div_pos (by linarith) (by linarith)

/-- Normalization `p₀ + p₁ = 1` for `lam > 0`. -/
lemma localStateProb_sum_one {lam : ℝ} (hlam : 0 < lam) :
    ∑ i : Fin 2, localStateProb lam i = 1 := by
  have hden : 1 + lam ≠ 0 := by linarith
  simp only [Fin.sum_univ_two, localStateProb, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hden]

/-- Eigenvalue ratio `p₁ / p₀ = lam` for `lam > 0`. -/
lemma localStateProb_ratio {lam : ℝ} (hlam : 0 < lam) :
    localStateProb lam 1 / localStateProb lam 0 = lam := by
  have hden : 1 + lam ≠ 0 := by linarith
  simp only [localStateProb, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hden]

/-- Cyclic-separating GNS vacuum vector `Ω_lam = ρ_lam^{1/2}` in `M₂(ℂ)`. -/
noncomputable def localVacuum (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ),
                    ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ)]

/-- Orthonormal Hilbert–Schmidt eigenbasis of `modFlow (localStateProb lam) t` in `M₂(ℂ)`:
`0 ↦ Ω_lam`, `1 ↦ diag(√p₁, -√p₀)`, `2 ↦ E₀₁`, `3 ↦ E₁₀`. -/
noncomputable def localONB (lam : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => localVacuum lam
  | 1 => Matrix.diagonal ![((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ),
                           -((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ)]
  | 2 => !![0, 1; 0, 0]
  | 3 => !![0, 0; 1, 0]

/-- Local modular eigenvalue ratio on `Fin 4`: `0,1 ↦ 1`, `2 ↦ lam⁻¹`, `3 ↦ lam`. -/
noncomputable def siteRatio (lam : ℝ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => lam⁻¹
  | 3 => lam

/-- Local modular flow phase on `Fin 4`: `0,1 ↦ 1`, `2 ↦ exp(-i t log lam)`, `3 ↦ exp(+i t log lam)`. -/
noncomputable def sitePhase (lam t : ℝ) : Fin 4 → ℂ
  | 0 => 1
  | 1 => 1
  | 2 => Complex.exp (-(t : ℂ) * Complex.I * (Real.log lam : ℂ))
  | 3 => Complex.exp ((t : ℂ) * Complex.I * (Real.log lam : ℂ))

/-- Local index involution corresponding to `X ↦ Xᴴ` on `localONB`: `0↔0, 1↔1, 2↔3`. -/
def flipFin4 : Equiv.Perm (Fin 4) where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 2
  invFun
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 2
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by fin_cases a <;> rfl

lemma flipFin4_apply_zero : flipFin4 0 = 0 := rfl

lemma flipFin4_invol (a : Fin 4) : flipFin4 (flipFin4 a) = a := by
  fin_cases a <;> rfl

/-- Local Tomita operator `S_lam(X) = J Δ^{1/2}(X) = modFlowC (localStateProb lam) (-1/2) (Xᴴ)`
satisfying `S_lam (A * Ω_lam) = Aᴴ * Ω_lam` and `S_lam² = id`. -/
noncomputable def localTomitaS (lam : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  modFlowC (localStateProb lam) (-1 / 2 : ℂ) (Xᴴ)

/-- Helper: real-to-complex square root multiplication. -/
private lemma sqrt_mul_self_complex {r : ℝ} (hr : 0 ≤ r) :
    ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]

/-- Exact relation between `sitePhase` and `Complex.exp (i t log (siteRatio lam a))`. -/
lemma sitePhase_eq_exp_log_ratio {lam : ℝ} (t : ℝ) (a : Fin 4) :
    sitePhase lam t a =
      Complex.exp ((t : ℂ) * Complex.I * (Real.log (siteRatio lam a) : ℂ)) := by
  fin_cases a
  · simp [sitePhase, siteRatio]
  · simp [sitePhase, siteRatio]
  · simp only [sitePhase, siteRatio, Real.log_inv, Complex.ofReal_neg]
    congr 1; ring
  · simp [sitePhase, siteRatio]

/-- Unit modulus `‖sitePhase lam t a‖ = 1`. -/
lemma norm_sitePhase (lam t : ℝ) (a : Fin 4) : ‖sitePhase lam t a‖ = 1 := by
  fin_cases a
  · simp [sitePhase]
  · simp [sitePhase]
  · simp only [sitePhase]
    have h : -(t : ℂ) * Complex.I * (Real.log lam : ℂ) = ((-t * Real.log lam : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  · simp only [sitePhase]
    have h : (t : ℂ) * Complex.I * (Real.log lam : ℂ) = ((t * Real.log lam : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Group law for `sitePhase`. -/
lemma sitePhase_add (lam s t : ℝ) (a : Fin 4) :
    sitePhase lam (s + t) a = sitePhase lam s a * sitePhase lam t a := by
  fin_cases a
  · simp [sitePhase]
  · simp [sitePhase]
  · simp only [sitePhase, ← Complex.exp_add]; congr 1; push_cast; ring
  · simp only [sitePhase, ← Complex.exp_add]; congr 1; push_cast; ring

/-- `sitePhase lam 0 a = 1`. -/
lemma sitePhase_zero (lam : ℝ) (a : Fin 4) : sitePhase lam 0 a = 1 := by
  fin_cases a <;> simp [sitePhase]

/-- `star (sitePhase lam t a) = sitePhase lam (-t) a`. -/
lemma star_sitePhase (lam t : ℝ) (a : Fin 4) :
    star (sitePhase lam t a) = sitePhase lam (-t) a := by
  fin_cases a
  · simp [sitePhase]
  · simp [sitePhase]
  · simp only [sitePhase, Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [mul_comm]
  · simp only [sitePhase, Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [mul_comm]

/-- Symmetry `star (sitePhase lam t (flipFin4 a)) = sitePhase lam t a`. -/
lemma star_sitePhase_flip (lam t : ℝ) (a : Fin 4) :
    star (sitePhase lam t (flipFin4 a)) = sitePhase lam t a := by
  fin_cases a
  · simp [sitePhase, flipFin4]
  · simp [sitePhase, flipFin4]
  · change (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I * (Real.log lam : ℂ))) =
      Complex.exp (-(t : ℂ) * Complex.I * (Real.log lam : ℂ))
    rw [← Complex.exp_conj]; congr 1; simp
  · change (starRingEnd ℂ) (Complex.exp (-(t : ℂ) * Complex.I * (Real.log lam : ℂ))) =
      Complex.exp ((t : ℂ) * Complex.I * (Real.log lam : ℂ))
    rw [← Complex.exp_conj]; congr 1; simp

/-- Helper: `((Real.sqrt (1 / (1 + lam))) : ℂ) ^ 2 = ((1 / (1 + lam)) : ℂ)` and sum = 1. -/
private lemma sqrt_prob_identities {lam : ℝ} (hlam : 0 < lam) :
    ((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) * ((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) =
      ((1 / (1 + lam) : ℝ) : ℂ) ∧
    ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) * ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) =
      ((lam / (1 + lam) : ℝ) : ℂ) ∧
    ((1 / (1 + lam) : ℝ) : ℂ) + ((lam / (1 + lam) : ℝ) : ℂ) = 1 := by
  have hp0 : 0 ≤ 1 / (1 + lam) := le_of_lt (by positivity)
  have hp1 : 0 ≤ lam / (1 + lam) := le_of_lt (by positivity)
  have hden : 1 + lam ≠ 0 := by linarith
  refine ⟨sqrt_mul_self_complex hp0, sqrt_mul_self_complex hp1, ?_⟩
  exact_mod_cast (by field_simp [hden] : 1 / (1 + lam) + lam / (1 + lam) = 1)

/-- Exact orthonormality of `localONB lam`. -/
lemma localONB_orthonormal {lam : ℝ} (hlam : 0 < lam) (a b : Fin 4) :
    frobInner (localONB lam a) (localONB lam b) = if a = b then 1 else 0 := by
  obtain ⟨hs0, hs1, hsum⟩ := sqrt_prob_identities hlam
  have hcomb : ((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) * ((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) +
      ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) * ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) = 1 := by
    rw [hs0, hs1, hsum]
  have hsq_comb : ((Real.sqrt (1 + lam)⁻¹ : ℝ) : ℂ) ^ 2 +
      ((Real.sqrt (lam * (1 + lam)⁻¹) : ℝ) : ℂ) ^ 2 = 1 := by
    simpa only [one_div, div_eq_mul_inv, one_mul, sq] using hcomb
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.isValue,
      frobInner, localONB, localVacuum, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Complex.star_def, Complex.conj_ofReal, map_zero, map_one,
      zero_mul, mul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
      map_neg, mul_one,
      (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)),
      (by decide : ¬((0 : Fin 4) = 1)), (by decide : ¬((0 : Fin 4) = 2)), (by decide : ¬((0 : Fin 4) = 3)),
      (by decide : ¬((1 : Fin 4) = 0)), (by decide : ¬((1 : Fin 4) = 2)), (by decide : ¬((1 : Fin 4) = 3)),
      (by decide : ¬((2 : Fin 4) = 0)), (by decide : ¬((2 : Fin 4) = 1)), (by decide : ¬((2 : Fin 4) = 3)),
      (by decide : ¬((3 : Fin 4) = 0)), (by decide : ¬((3 : Fin 4) = 1)), (by decide : ¬((3 : Fin 4) = 2))]
  all_goals first | rfl | (ring_nf; exact hsq_comb) | (ring_nf; linear_combination hsq_comb) | ring

/-- Exact completeness expansion of any `X : M₂(ℂ)` in `localONB lam`. -/
lemma localONB_complete {lam : ℝ} (hlam : 0 < lam) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a : Fin 4, frobInner (localONB lam a) X • localONB lam a = X := by
  obtain ⟨hs0, hs1, hsum⟩ := sqrt_prob_identities hlam
  have hs0' : ((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) ^ 2 = ((1 / (1 + lam) : ℝ) : ℂ) := by
    rw [sq]; exact hs0
  have hs1' : ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) ^ 2 = ((lam / (1 + lam) : ℝ) : ℂ) := by
    rw [sq]; exact hs1
  have hcoeff : ((Real.sqrt (1 + lam)⁻¹ : ℝ) : ℂ) ^ 2 +
      ((Real.sqrt (lam * (1 + lam)⁻¹) : ℝ) : ℂ) ^ 2 = 1 := by
    have h := (show ((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) *
        ((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) +
        ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) *
        ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) = 1 by rw [hs0, hs1, hsum])
    simpa only [one_div, div_eq_mul_inv, one_mul, sq] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, frobInner, localONB, localVacuum, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Complex.star_def, Complex.conj_ofReal, map_zero, map_one, map_neg,
      ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, neg_mul, mul_neg,
      one_mul, mul_one, (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0))]
  · have hsum_s : ((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) ^ 2 +
        ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) ^ 2 = 1 := by
      rw [hs0', hs1', hsum]
    calc (((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) * X 0 0 +
            ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) * X 1 1) *
            ((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) +
          (((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) * X 0 0 +
            -(((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) * X 1 1)) *
            ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ)
        = (((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) ^ 2 +
            ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) ^ 2) * X 0 0 := by ring
      _ = X 0 0 := by rw [hsum_s, one_mul]
  · have hsum_s : ((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) ^ 2 +
        ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) ^ 2 = 1 := by
      rw [hs0', hs1', hsum]
    calc (((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) * X 0 0 +
            ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) * X 1 1) *
            ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) +
          -((((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) * X 0 0 +
            -(((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) * X 1 1)) *
            ((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ))
        = (((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) ^ 2 +
            ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) ^ 2) * X 1 1 := by ring
      _ = X 1 1 := by rw [hsum_s, one_mul]

/-- Helper: `log (localStateProb lam 0) - log (localStateProb lam 1) = -log lam`. -/
private lemma log_prob_diff01 {lam : ℝ} (hlam : 0 < lam) :
    Real.log (localStateProb lam 0) - Real.log (localStateProb lam 1) = -Real.log lam := by
  have h0 := localStateProb_pos hlam 0
  have h1 := localStateProb_pos hlam 1
  have hr := localStateProb_ratio hlam
  rw [← Real.log_div (ne_of_gt h0) (ne_of_gt h1)]
  have hinv : localStateProb lam 0 / localStateProb lam 1 = lam⁻¹ := by
    rw [← inv_div, hr]
  rw [hinv, Real.log_inv]

/-- Helper: `log (localStateProb lam 1) - log (localStateProb lam 0) = log lam`. -/
private lemma log_prob_diff10 {lam : ℝ} (hlam : 0 < lam) :
    Real.log (localStateProb lam 1) - Real.log (localStateProb lam 0) = Real.log lam := by
  linarith [log_prob_diff01 hlam]

/-- Exact diagonal action of `modFlow (localStateProb lam) t` on `localONB lam`. -/
lemma localONB_modFlow {lam : ℝ} (hlam : 0 < lam) (t : ℝ) (a : Fin 4) :
    modFlow (localStateProb lam) t (localONB lam a) = sitePhase lam t a • localONB lam a := by
  have h01 : ((Real.log (localStateProb lam 0) : ℝ) : ℂ) - ((Real.log (localStateProb lam 1) : ℝ) : ℂ) =
      -((Real.log lam : ℝ) : ℂ) := by
    exact_mod_cast log_prob_diff01 hlam
  have h10 : ((Real.log (localStateProb lam 1) : ℝ) : ℂ) - ((Real.log (localStateProb lam 0) : ℝ) : ℂ) =
      ((Real.log lam : ℝ) : ℂ) := by
    exact_mod_cast log_prob_diff10 hlam
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [modFlow, modFlowC, localONB, localVacuum, sitePhase, h01, h10]

/-- Hermitian conjugation acts on `localONB lam` as `flipFin4`. -/
lemma localONB_conjTranspose (lam : ℝ) (a : Fin 4) :
    (localONB lam a)ᴴ = localONB lam (flipFin4 a) := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [localONB, localVacuum, flipFin4]

/-- Exact Parseval identity for `frobInner` in `localONB lam`. -/
lemma frobInner_parseval {lam : ℝ} (hlam : 0 < lam) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a : Fin 4, star (frobInner (localONB lam a) X) * frobInner (localONB lam a) Y =
      frobInner X Y := by
  have hX := localONB_complete hlam X
  have hY := localONB_complete hlam Y
  have hlin : ∀ (Z : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 4 → ℂ),
      frobInner Z (∑ b : Fin 4, c b • localONB lam b) =
        ∑ b : Fin 4, c b * frobInner Z (localONB lam b) := by
    intro Z c
    simp only [frobInner, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
  have hconj : ∀ (c : Fin 4 → ℂ) (Z : Matrix (Fin 2) (Fin 2) ℂ),
      frobInner (∑ a : Fin 4, c a • localONB lam a) Z =
        ∑ a : Fin 4, star (c a) * frobInner (localONB lam a) Z := by
    intro c Z
    simp only [frobInner, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  conv_rhs => rw [← hX, ← hY]
  rw [hconj]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hlin]
  simp only [localONB_orthonormal hlam, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/--
**Proved:** Complete local `M₂(ℂ)` GNS switch package for every `lam > 0`:
1. `localStateProb lam` is strictly positive, sums to `1`, and has ratio `p₁ / p₀ = lam`;
2. `localONB lam` is Hilbert–Schmidt orthonormal and complete on `M₂(ℂ)`;
3. `⟨Ω_lam, A Ω_lam⟩_F = state (localStateProb lam) A`;
4. `modFlow (localStateProb lam) t` acts diagonally on `localONB lam` with eigenvalues
   `sitePhase lam t a` and fixes `Ω_lam`;
5. Hermitian conjugation `X ↦ Xᴴ` implements `flipFin4`, fixes `Ω_lam`, commutes with `modFlow`,
   and `localTomitaS lam (A * Ω_lam) = Aᴴ * Ω_lam` with `(localTomitaS lam)² = id`.

**Intuition:** Packages a single non-commuting thermal qubit as a modular building block ready
for infinite restricted tensor products.
-/
@[unconditional]
theorem local_gns_switch_orthonormal_eigenbasis {lam : ℝ} (hlam : 0 < lam) :
    ((∀ i : Fin 2, 0 < localStateProb lam i) ∧
      ∑ i : Fin 2, localStateProb lam i = 1 ∧
      localStateProb lam 1 / localStateProb lam 0 = lam) ∧
    (∀ a b : Fin 4, frobInner (localONB lam a) (localONB lam b) = if a = b then 1 else 0) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      ∑ a : Fin 4, frobInner (localONB lam a) X • localONB lam a = X) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      frobInner (localVacuum lam) (A * localVacuum lam) = state (localStateProb lam) A) ∧
    (∀ (t : ℝ) (a : Fin 4),
      modFlow (localStateProb lam) t (localONB lam a) = sitePhase lam t a • localONB lam a) ∧
    (∀ (a : Fin 4), (localONB lam a)ᴴ = localONB lam (flipFin4 a)) ∧
    (∀ (t : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      (modFlow (localStateProb lam) t X)ᴴ = modFlow (localStateProb lam) t (Xᴴ)) ∧
    (∀ A X : Matrix (Fin 2) (Fin 2) ℂ,
      localTomitaS lam (A * localVacuum lam) = Aᴴ * localVacuum lam ∧
      localTomitaS lam (localTomitaS lam X) = X) := by
  have hp0 : 0 < 1 / (1 + lam) := by positivity
  have hp1 : 0 < lam / (1 + lam) := by positivity
  have hs0 : ((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) * ((Real.sqrt (1 / (1 + lam)) : ℝ) : ℂ) =
      ((1 / (1 + lam) : ℝ) : ℂ) := sqrt_mul_self_complex (le_of_lt hp0)
  have hs1 : ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) * ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) =
      ((lam / (1 + lam) : ℝ) : ℂ) := sqrt_mul_self_complex (le_of_lt hp1)
  have hvac : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      frobInner (localVacuum lam) (A * localVacuum lam) = state (localStateProb lam) A := by
    intro A
    simp only [frobInner, localVacuum, state, localStateProb, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal,
      ↓reduceIte, (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)),
      map_zero, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination A 0 0 * hs0 + A 1 1 * hs1
  have hJcomm : ∀ (t : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      (modFlow (localStateProb lam) t X)ᴴ = modFlow (localStateProb lam) t (Xᴴ) := by
    intro t X
    ext i j
    simp only [modFlow, modFlowC, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
      Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have harg : (t : ℂ) * -Complex.I *
        ((Real.log (localStateProb lam j) - Real.log (localStateProb lam i) : ℝ) : ℂ) =
        (t : ℂ) * Complex.I *
        ((Real.log (localStateProb lam i) - Real.log (localStateProb lam j) : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, mul_comm]
  have htom : ∀ A X : Matrix (Fin 2) (Fin 2) ℂ,
      localTomitaS lam (A * localVacuum lam) = Aᴴ * localVacuum lam ∧
      localTomitaS lam (localTomitaS lam X) = X := by
    have hsq0 : ((Real.sqrt lam : ℝ) : ℂ) * ((Real.sqrt lam : ℝ) : ℂ) = (lam : ℂ) :=
      sqrt_mul_self_complex (le_of_lt hlam)
    have hexp_half : ∀ r : ℝ, 0 < r →
        Complex.exp ((1 / 2 : ℂ) * (Real.log r : ℂ)) = ((Real.sqrt r : ℝ) : ℂ) := by
      intro r hr
      have hre : Real.exp (1 / 2 * Real.log r) = Real.sqrt r := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]; ring_nf
      rw [show (1 / 2 : ℂ) * (Real.log r : ℂ) = ((1 / 2 * Real.log r : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, hre]
    have hsqrt_div : Real.sqrt (lam / (1 + lam)) / Real.sqrt (1 / (1 + lam)) = Real.sqrt lam := by
      rw [← Real.sqrt_div (le_of_lt hp1)]
      congr 1; field_simp [show 1 + lam ≠ 0 by linarith]
    have hsqrt_div_inv : Real.sqrt (1 / (1 + lam)) / Real.sqrt (lam / (1 + lam)) = (Real.sqrt lam)⁻¹ := by
      rw [← inv_div, hsqrt_div]
    have h01 : ((Real.log (localStateProb lam 0) : ℝ) : ℂ) - ((Real.log (localStateProb lam 1) : ℝ) : ℂ) =
        -((Real.log lam : ℝ) : ℂ) := by
      exact_mod_cast log_prob_diff01 hlam
    have h10 : ((Real.log (localStateProb lam 1) : ℝ) : ℂ) - ((Real.log (localStateProb lam 0) : ℝ) : ℂ) =
        ((Real.log lam : ℝ) : ℂ) := by
      exact_mod_cast log_prob_diff10 hlam
    have hexp_pos_half : Complex.exp ((2 : ℂ)⁻¹ * (Real.log lam : ℂ)) = ((Real.sqrt lam : ℝ) : ℂ) := by
      simpa [one_div] using hexp_half lam hlam
    have hexp_neg_half : Complex.exp (-((2 : ℂ)⁻¹ * (Real.log lam : ℂ))) = (((Real.sqrt lam)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.exp_neg, hexp_pos_half, Complex.ofReal_inv]
    have hmul_01 : Real.sqrt lam * Real.sqrt (1 + lam)⁻¹ = Real.sqrt (lam / (1 + lam)) := by
      rw [← Real.sqrt_mul (le_of_lt hlam), div_eq_mul_inv]
    have hmul_10 : (Real.sqrt lam)⁻¹ * Real.sqrt (lam / (1 + lam)) = Real.sqrt (1 + lam)⁻¹ := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (le_of_lt hlam))]
      congr 1; field_simp [ne_of_gt hlam, show 1 + lam ≠ 0 by linarith]
    have hcancel_exp : ∀ z : ℝ,
        Complex.exp ((-1 / 2 : ℂ) * (z : ℂ)) *
          star (Complex.exp ((-1 / 2 : ℂ) * ((-z : ℝ) : ℂ))) = 1 := fun z => by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_div₀, map_neg, map_one, map_ofNat,
        Complex.conj_ofReal, ← Complex.exp_add]
      have harg : (-1 / 2 : ℂ) * (z : ℂ) + (-1 / 2 : ℂ) * ((-z : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [harg, Complex.exp_zero]
    have hmul_01_c : ((Real.sqrt lam : ℝ) : ℂ) * ((Real.sqrt (1 + lam) : ℝ) : ℂ)⁻¹ =
        ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) := by
      have h : Real.sqrt lam * (Real.sqrt (1 + lam))⁻¹ = Real.sqrt (lam / (1 + lam)) := by
        rw [← Real.sqrt_inv]; exact hmul_01
      exact_mod_cast h
    have hmul_10_c : ((Real.sqrt lam : ℝ) : ℂ)⁻¹ * ((Real.sqrt (lam / (1 + lam)) : ℝ) : ℂ) =
        ((Real.sqrt (1 + lam) : ℝ) : ℂ)⁻¹ := by
      have h : (Real.sqrt lam)⁻¹ * Real.sqrt (lam / (1 + lam)) = (Real.sqrt (1 + lam))⁻¹ := by
        rw [← Real.sqrt_inv (1 + lam)]; exact hmul_10
      exact_mod_cast h
    intro A X
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [localTomitaS, modFlowC, localVacuum, Matrix.conjTranspose_apply,
          Matrix.mul_apply, Fin.sum_univ_two]
      · rw [h01]
        have he : Complex.exp ((-1 / 2 : ℂ) * -((Real.log lam : ℝ) : ℂ)) =
            ((Real.sqrt lam : ℝ) : ℂ) := by
          rw [show (-1 / 2 : ℂ) * -((Real.log lam : ℝ) : ℂ) =
            (2 : ℂ)⁻¹ * (Real.log lam : ℂ) by ring]
          exact hexp_pos_half
        rw [he]
        linear_combination ((starRingEnd ℂ) (A 1 0)) * hmul_01_c
      · rw [h10]
        have he : Complex.exp ((-1 / 2 : ℂ) * ((Real.log lam : ℝ) : ℂ)) =
            ((Real.sqrt lam : ℝ) : ℂ)⁻¹ := by
          rw [show (-1 / 2 : ℂ) * ((Real.log lam : ℝ) : ℂ) =
            -((2 : ℂ)⁻¹ * (Real.log lam : ℂ)) by ring]
          simpa [Complex.ofReal_inv] using hexp_neg_half
        rw [he]
        linear_combination ((starRingEnd ℂ) (A 0 1)) * hmul_10_c
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [localTomitaS, modFlowC, Matrix.conjTranspose_apply, mul_comm]
      · rw [h01, h10]
        have h := hcancel_exp (-Real.log lam)
        push_cast at h
        calc Complex.exp ((-1 / 2 : ℂ) * -((Real.log lam : ℝ) : ℂ)) *
                (X 0 1 * (starRingEnd ℂ) (Complex.exp ((-1 / 2 : ℂ) * ((Real.log lam : ℝ) : ℂ))))
            = (Complex.exp ((-1 / 2 : ℂ) * -((Real.log lam : ℝ) : ℂ)) *
                star (Complex.exp ((-1 / 2 : ℂ) * -(-((Real.log lam : ℝ) : ℂ))))) * X 0 1 := by
              rw [neg_neg, Complex.star_def]; ring
          _ = X 0 1 := by rw [h, one_mul]
      · rw [h01, h10]
        have h := hcancel_exp (Real.log lam)
        push_cast at h
        calc Complex.exp ((-1 / 2 : ℂ) * ((Real.log lam : ℝ) : ℂ)) *
                (X 1 0 * (starRingEnd ℂ) (Complex.exp ((-1 / 2 : ℂ) * -((Real.log lam : ℝ) : ℂ))))
            = (Complex.exp ((-1 / 2 : ℂ) * ((Real.log lam : ℝ) : ℂ)) *
                star (Complex.exp ((-1 / 2 : ℂ) * -((Real.log lam : ℝ) : ℂ)))) * X 1 0 := by
              rw [Complex.star_def]; ring
          _ = X 1 0 := by rw [h, one_mul]
  exact ⟨⟨localStateProb_pos hlam, localStateProb_sum_one hlam, localStateProb_ratio hlam⟩,
    localONB_orthonormal hlam, localONB_complete hlam, hvac,
    localONB_modFlow hlam, localONB_conjTranspose lam, hJcomm, htom⟩

/-! ## Section 2: Completed Infinite Restricted Tensor Product Hilbert Space `HInf` -/

/-- Finitely supported occupation configurations `α : ℕ →₀ Fin 4` (with `0` = local vacuum). -/
abbrev FockConfig := ℕ →₀ Fin 4

/-- Completed infinite restricted tensor product Hilbert space
`ℋ_∞ = ⊗'_{k ∈ ℕ} (M₂(ℂ), Ω_k) ≅ ℓ²(ℕ →₀ Fin 4, ℂ)`. -/
noncomputable abbrev HInf := lp (fun _ : FockConfig => ℂ) 2

/-- Helper: evaluation of a finite sum of `FockConfig` elements at `k : ℕ`. -/
private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → FockConfig) (k : ℕ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- Helper: `Memℓp f 2` from pointwise norm domination by `g` with `Memℓp g 2`. -/
private lemma memℓp2_of_norm_le {f g : FockConfig → ℂ} (hg : Memℓp g 2)
    (hle : ∀ α, ‖f α‖ ≤ ‖g α‖) : Memℓp f 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp] at hg ⊢
  exact Summable.of_nonneg_of_le (fun α => Real.rpow_nonneg (norm_nonneg _) _)
    (fun α => Real.rpow_le_rpow (norm_nonneg _) (hle α) (le_of_lt hp)) hg

/-- Helper: `Memℓp` of `ψ` precomposed with a bijection `e : Equiv.Perm FockConfig`. -/
private lemma memℓp2_comp_perm (ψ : HInf) (e : Equiv.Perm FockConfig) :
    Memℓp (fun α => ψ (e α)) 2 := by
  have h : Memℓp (ψ : FockConfig → ℂ) 2 := lp.memℓp ψ
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h ⊢
  exact e.summable_iff.mpr h

/-- Canonical orthonormal basis vector `|α⟩ ∈ HInf`. -/
noncomputable def basisVec (α : FockConfig) : HInf :=
  lp.single 2 α (1 : ℂ)

/-- Global vacuum vector `Ω_∞ = |0⟩ ∈ HInf`. -/
noncomputable def globalVac : HInf :=
  basisVec 0

/-- `FockConfig` is infinite (injective embedding `k ↦ single k 1`). -/
instance : Infinite FockConfig :=
  Infinite.of_injective (fun k : ℕ => Finsupp.single k (1 : Fin 4)) fun j k h => by
    by_contra hjk
    have hv := congrArg (fun f : FockConfig => f j) h
    simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by exact hjk : j ≠ k)] at hv

/-- Inner product of `basisVec` vectors is the Kronecker delta. -/
lemma inner_basisVec (α β : FockConfig) :
    inner ℂ (basisVec α) (basisVec β) = if α = β then 1 else 0 := by
  rw [lp.inner_eq_tsum]
  have hterm : ∀ γ : FockConfig,
      inner ℂ (basisVec α γ) (basisVec β γ) = if γ = α ∧ α = β then 1 else 0 := fun γ => by
    simp only [basisVec, lp.single_apply]
    by_cases h1 : γ = α <;> by_cases h2 : γ = β
    · subst h1; simp [h2]
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  simp only [hterm]
  by_cases hab : α = β
  · subst hab; simp
  · simp [hab]

/-- Finite set of configurations supported inside a finite set `S : Finset ℕ`. -/
noncomputable def configsOn (S : Finset ℕ) : Finset FockConfig :=
  (Fintype.piFinset fun _ : S => (Finset.univ : Finset (Fin 4))).image
    fun f => S.attach.sum fun x => Finsupp.single x.1 (f x)

/-- Specification of membership in `configsOn S`: `α ∈ configsOn S ↔ α.support ⊆ S`. -/
lemma mem_configsOn_iff (S : Finset ℕ) (α : FockConfig) :
    α ∈ configsOn S ↔ α.support ⊆ S := by
  classical
  unfold configsOn
  simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_univ, implies_true, true_and]
  constructor
  · rintro ⟨f, rfl⟩ k hk
    rw [Finsupp.mem_support_iff] at hk
    by_contra hkS
    have hzero : (∑ x ∈ S.attach, Finsupp.single x.1 (f x)) k = 0 := by
      rw [finsupp_sum_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      exact Finsupp.single_eq_of_ne (fun heq => hkS (heq ▸ x.2))
    exact hk hzero
  · intro hsub
    refine ⟨fun x => α x.1, ?_⟩
    ext k
    rw [finsupp_sum_apply]
    by_cases hk : k ∈ S
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [Finsupp.single_eq_same]
      · intro x _ hne
        exact Finsupp.single_eq_of_ne fun heq => hne (Subtype.ext heq.symm)
      · intro hnot; exact absurd (Finset.mem_attach S ⟨k, hk⟩) hnot
    · have hk0 : α k = 0 := by
        by_contra hne
        exact hk (hsub (Finsupp.mem_support_iff.mpr hne))
      rw [hk0]
      have hsum0 : ∑ i ∈ S.attach, (Finsupp.single (↑i) (α ↑i)) k = 0 :=
        Finset.sum_eq_zero fun x _ => by
          have hne : x.1 ≠ k := fun heq => hk (heq ▸ x.2)
          rw [Finsupp.single_apply, ite_eq_right hne]
      exact congrArg Fin.val hsum0

/-- Finite-support elementary tensor `⨂_{k ∈ S} v_k ⊗ ⨂_{k ∉ S} Ω_k` in `HInf`. -/
noncomputable def elemTensor (lam : ℕ → ℝ) (S : Finset ℕ)
    (v : ℕ → Matrix (Fin 2) (Fin 2) ℂ) : HInf :=
  ∑ α ∈ configsOn S, (∏ k ∈ S, frobInner (localONB (lam k) (α k)) (v k)) • basisVec α

/-- Coordinate evaluation of `elemTensor`. -/
lemma elemTensor_apply (lam : ℕ → ℝ) (S : Finset ℕ)
    (v : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (α : FockConfig) :
    elemTensor lam S v α =
      if α.support ⊆ S then ∏ k ∈ S, frobInner (localONB (lam k) (α k)) (v k) else 0 := by
  classical
  have heval : ∀ (T : Finset FockConfig) (c : FockConfig → ℂ),
      (∑ β ∈ T, c β • basisVec β) α = if α ∈ T then c α else 0 := by
    intro T c
    induction T using Finset.induction_on with
    | empty => simp
    | insert β T hnot ih =>
      rw [Finset.sum_insert hnot, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ih]
      simp only [basisVec, lp.single_apply, Finset.mem_insert]
      by_cases h : α = β
      · subst h; simp [hnot]
      · simp [h]
  rw [elemTensor, heval]
  by_cases h : α.support ⊆ S
  · simp [h, (mem_configsOn_iff S α).mpr h]
  · simp [h, mt (mem_configsOn_iff S α).mp h]

/-- Support-extension invariance: inserting a fresh site `q ∉ S` in its vacuum state `Ω_q`
leaves `elemTensor` strictly unchanged in `HInf`. -/
lemma elemTensor_insert_vac {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    (S : Finset ℕ) {q : ℕ} (hq : q ∉ S) (v : ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    elemTensor lam (insert q S) (Function.update v q (localVacuum (lam q))) =
      elemTensor lam S v := by
  ext α
  rw [elemTensor_apply, elemTensor_apply]
  by_cases hsub : α.support ⊆ S
  · have hsub' : α.support ⊆ insert q S := hsub.trans (Finset.subset_insert q S)
    have hq0 : α q = 0 := by
      by_contra hne
      exact hq (hsub (Finsupp.mem_support_iff.mpr hne))
    simp only [hsub, hsub', ↓reduceIte, Finset.prod_insert hq, Function.update_self, hq0]
    have hvac : frobInner (localONB (lam q) 0) (localVacuum (lam q)) = 1 := by
      simpa [localONB] using localONB_orthonormal (hlam q) 0 0
    rw [hvac, one_mul]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkq : k ≠ q := fun heq => hq (heq ▸ hk)
    rw [Function.update_of_ne hkq]
  · by_cases hsub' : α.support ⊆ insert q S
    · have hqne : α q ≠ 0 := by
        intro hq0
        apply hsub
        intro k hk
        have hmem := hsub' hk
        rcases Finset.mem_insert.mp hmem with rfl | hS
        · exact absurd hq0 (Finsupp.mem_support_iff.mp hk)
        · exact hS
      simp only [hsub, hsub', ↓reduceIte, Finset.prod_insert hq, Function.update_self]
      have hzero : frobInner (localONB (lam q) (α q)) (localVacuum (lam q)) = 0 := by
        have h := localONB_orthonormal (hlam q) (α q) 0
        simpa [localONB, hqne] using h
      rw [hzero, zero_mul]
    · simp [hsub, hsub']

/--
**Proved:** Infinite-dimensional completed Hilbert space `HInf = lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2`:
`basisVec` is an orthonormal basis on an infinite index set, `elemTensor` is invariant under
inserting fresh sites in their local vacuum `Ω_q`, and elementary tensors obey the exact
von Neumann product inner product `⟨⨂ v_k, ⨂ w_k⟩ = ∏_{k ∈ S} ⟨v_k, w_k⟩_F`.

**Intuition:** Realizes the completed infinite restricted tensor product Hilbert space
`⊗'_k (M₂(ℂ), Ω_k)` directly inside Mathlib's `ℓ²` space.
-/
@[unconditional]
theorem hinf_orthonormal_basis_and_infinite_dim {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) :
    Infinite FockConfig ∧
    (∀ α β : FockConfig, inner ℂ (basisVec α) (basisVec β) = if α = β then 1 else 0) ∧
    (∀ (S : Finset ℕ) (q : ℕ), q ∉ S → ∀ v : ℕ → Matrix (Fin 2) (Fin 2) ℂ,
      elemTensor lam (insert q S) (Function.update v q (localVacuum (lam q))) =
        elemTensor lam S v) ∧
    (∀ (S : Finset ℕ) (v w : ℕ → Matrix (Fin 2) (Fin 2) ℂ),
      inner ℂ (elemTensor lam S v) (elemTensor lam S w) =
        ∏ k ∈ S, frobInner (v k) (w k)) := by
  refine ⟨inferInstance, inner_basisVec,
    fun S q hq v => elemTensor_insert_vac hlam S hq v, ?_⟩
  intro S v w
  have hinner_elem :
      inner ℂ (elemTensor lam S v) (elemTensor lam S w) =
        ∑ α ∈ configsOn S,
          ∏ k ∈ S, star (frobInner (localONB (lam k) (α k)) (v k)) *
            frobInner (localONB (lam k) (α k)) (w k) := by
    rw [lp.inner_eq_tsum]
    rw [tsum_eq_sum (s := configsOn S)]
    · refine Finset.sum_congr rfl fun α hα => ?_
      have hsub := (mem_configsOn_iff S α).mp hα
      rw [elemTensor_apply, elemTensor_apply]
      simp only [hsub, ↓reduceIte, RCLike.inner_apply', map_prod, Finset.prod_mul_distrib]
      rfl
    · intro α hα
      have hnsub : ¬ α.support ⊆ S := mt (mem_configsOn_iff S α).mpr hα
      rw [elemTensor_apply, elemTensor_apply]
      simp [hnsub]
  rw [hinner_elem]
  -- Evaluate the sum over configsOn S as a product of 4-term Parseval sums
  classical
  have hprod_sum :
      ∏ k ∈ S, ∑ a : Fin 4,
          star (frobInner (localONB (lam k) a) (v k)) * frobInner (localONB (lam k) a) (w k) =
        ∑ f ∈ Fintype.piFinset (fun _ : S => (Finset.univ : Finset (Fin 4))),
          ∏ x ∈ S.attach,
            star (frobInner (localONB (lam x.1) (f x)) (v x.1)) *
              frobInner (localONB (lam x.1) (f x)) (w x.1) := by
    rw [← Finset.prod_attach S]
    exact Fintype.prod_sum (fun (x : S) (a : Fin 4) =>
      star (frobInner (localONB (lam x.1) a) (v x.1)) *
        frobInner (localONB (lam x.1) a) (w x.1))
  calc ∑ α ∈ configsOn S,
        ∏ k ∈ S, star (frobInner (localONB (lam k) (α k)) (v k)) *
          frobInner (localONB (lam k) (α k)) (w k)
      = ∑ f ∈ Fintype.piFinset (fun _ : S => (Finset.univ : Finset (Fin 4))),
          ∏ x ∈ S.attach,
            star (frobInner (localONB (lam x.1) (f x)) (v x.1)) *
              frobInner (localONB (lam x.1) (f x)) (w x.1) := by
        have hinj : Set.InjOn
            (fun f : S → Fin 4 => S.attach.sum fun x => Finsupp.single x.1 (f x))
            ↑(Fintype.piFinset (fun _ : S => (Finset.univ : Finset (Fin 4)))) := by
          intro f _ g _ hfg
          funext x
          have h := congrArg (fun α : FockConfig => α x.1) hfg
          simp only [finsupp_sum_apply] at h
          have hval : ∀ hfun : S → Fin 4,
              (∑ y ∈ S.attach, Finsupp.single y.1 (hfun y) x.1) = hfun x := fun hfun => by
            rw [Finset.sum_eq_single x]
            · simp [Finsupp.single_eq_same]
            · intro y _ hy; exact Finsupp.single_eq_of_ne fun heq => hy (Subtype.ext heq.symm)
            · intro hn; exact absurd (Finset.mem_attach S x) hn
          rwa [hval f, hval g] at h
        unfold configsOn
        symm
        refine Finset.sum_nbij (fun f => S.attach.sum fun x => Finsupp.single x.1 (f x)) ?_ ?_ ?_ ?_
        · intro f hf
          exact Finset.mem_image_of_mem _ (Finset.mem_coe.mp hf)
        · exact hinj
        · intro α hα
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hα) with ⟨f, hf, rfl⟩
          exact ⟨f, Finset.mem_coe.mpr hf, rfl⟩
        · intro f _
          rw [← Finset.prod_attach S]
          refine Finset.prod_congr rfl fun x _ => ?_
          have hfx : (∑ y ∈ S.attach, Finsupp.single y.1 (f y)) x.1 = f x := by
            rw [finsupp_sum_apply, Finset.sum_eq_single x]
            · simp [Finsupp.single_eq_same]
            · intro y _ hy; exact Finsupp.single_eq_of_ne fun heq => hy (Subtype.ext heq.symm)
            · intro hn; exact absurd (Finset.mem_attach S x) hn
          simp [hfx]
    _ = ∏ k ∈ S, ∑ a : Fin 4,
          star (frobInner (localONB (lam k) a) (v k)) * frobInner (localONB (lam k) a) (w k) :=
        hprod_sum.symm
    _ = ∏ k ∈ S, frobInner (v k) (w k) :=
        Finset.prod_congr rfl fun k _ => frobInner_parseval (hlam k) (v k) (w k)

/-! ## Section 3: Global Modular Unitary Group, Conjugation, Local Algebras & Commutant -/

/-- Global modular eigenvalue ratio `∏_{k ∈ α.support} siteRatio (lam k) (α k)`. -/
noncomputable def globalModRatio (lam : ℕ → ℝ) (α : FockConfig) : ℝ :=
  ∏ k ∈ α.support, siteRatio (lam k) (α k)

/-- Global modular phase `∏_{k ∈ α.support} sitePhase (lam k) t (α k)`. -/
noncomputable def globalModPhase (lam : ℕ → ℝ) (t : ℝ) (α : FockConfig) : ℂ :=
  ∏ k ∈ α.support, sitePhase (lam k) t (α k)

/-- Extension of `globalModPhase` to any superset `S ⊇ α.support`. -/
lemma globalModPhase_eq_prod_superset (lam : ℕ → ℝ) (t : ℝ) (α : FockConfig)
    {S : Finset ℕ} (hsub : α.support ⊆ S) :
    globalModPhase lam t α = ∏ k ∈ S, sitePhase (lam k) t (α k) := by
  unfold globalModPhase
  exact Finset.prod_subset hsub fun k _ hk => by
    have h0 : α k = 0 := Finsupp.notMem_support_iff.mp hk
    rw [h0]; rfl

/-- Positivity of `siteRatio lam a` for `lam > 0`. -/
private lemma siteRatio_pos {lam : ℝ} (hlam : 0 < lam) (a : Fin 4) : 0 < siteRatio lam a := by
  fin_cases a <;> simp [siteRatio, hlam]

/-- Positivity of `globalModRatio lam α` when `∀ k, 0 < lam k`. -/
lemma globalModRatio_pos {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) (α : FockConfig) :
    0 < globalModRatio lam α := by
  unfold globalModRatio
  exact Finset.prod_pos fun k _ => siteRatio_pos (hlam k) (α k)

/-- Exact phase-ratio relation `globalModPhase lam t α = exp(i t log(globalModRatio lam α))`. -/
lemma globalModPhase_eq_exp_log_ratio {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    (t : ℝ) (α : FockConfig) :
    globalModPhase lam t α =
      Complex.exp ((t : ℂ) * Complex.I * (Real.log (globalModRatio lam α) : ℂ)) := by
  unfold globalModPhase globalModRatio
  rw [Real.log_prod]
  · simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun k _ => sitePhase_eq_exp_log_ratio t (α k)
  · intro k _
    exact ne_of_gt (siteRatio_pos (hlam k) (α k))

lemma norm_globalModPhase (lam : ℕ → ℝ) (t : ℝ) (α : FockConfig) :
    ‖globalModPhase lam t α‖ = 1 := by
  unfold globalModPhase
  rw [norm_prod]
  exact Finset.prod_eq_one fun k _ => norm_sitePhase (lam k) t (α k)

lemma globalModPhase_zero (lam : ℕ → ℝ) (α : FockConfig) :
    globalModPhase lam 0 α = 1 := by
  unfold globalModPhase
  exact Finset.prod_eq_one fun k _ => sitePhase_zero (lam k) (α k)

lemma globalModPhase_add (lam : ℕ → ℝ) (s t : ℝ) (α : FockConfig) :
    globalModPhase lam (s + t) α = globalModPhase lam s α * globalModPhase lam t α := by
  unfold globalModPhase
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => sitePhase_add (lam k) s t (α k)

lemma star_globalModPhase (lam : ℕ → ℝ) (t : ℝ) (α : FockConfig) :
    star (globalModPhase lam t α) = globalModPhase lam (-t) α := by
  unfold globalModPhase
  rw [star_prod]
  exact Finset.prod_congr rfl fun k _ => star_sitePhase (lam k) t (α k)

/-- Global modular unitary operator `Δ_∞^{it}` on all of `HInf`. -/
noncomputable def globalModU (lam : ℕ → ℝ) (t : ℝ) (ψ : HInf) : HInf :=
  ⟨fun α => globalModPhase lam t α * ψ α,
    memℓp2_of_norm_le (lp.memℓp ψ) fun α => by
      rw [norm_mul, norm_globalModPhase, one_mul]⟩

/-- Global index involution `flipConfig` acting site-by-site via `flipFin4`. -/
noncomputable def flipConfig : Equiv.Perm FockConfig where
  toFun α := α.mapRange flipFin4 flipFin4_apply_zero
  invFun α := α.mapRange flipFin4 flipFin4_apply_zero
  left_inv α := by ext k; simp [flipFin4_invol]
  right_inv α := by ext k; simp [flipFin4_invol]

lemma flipConfig_zero : flipConfig 0 = 0 := by ext k; simp [flipConfig]

private lemma flipFin4_ne_zero_iff (a : Fin 4) : flipFin4 a ≠ 0 ↔ a ≠ 0 := by
  fin_cases a <;> decide

lemma flipConfig_support (α : FockConfig) : (flipConfig α).support = α.support := by
  ext k
  simp only [Finsupp.mem_support_iff, flipConfig, Equiv.coe_fn_mk, Finsupp.mapRange_apply]
  exact flipFin4_ne_zero_iff (α k)

lemma flipConfig_invol (α : FockConfig) : flipConfig (flipConfig α) = α := by
  ext k; simp [flipConfig, flipFin4_invol]

lemma star_globalModPhase_flip (lam : ℕ → ℝ) (t : ℝ) (α : FockConfig) :
    star (globalModPhase lam t (flipConfig α)) = globalModPhase lam t α := by
  unfold globalModPhase
  rw [flipConfig_support, star_prod]
  exact Finset.prod_congr rfl fun k _ => by
    simp only [flipConfig, Equiv.coe_fn_mk, Finsupp.mapRange_apply]
    exact star_sitePhase_flip (lam k) t (α k)

/-- Global anti-unitary modular conjugation `J_∞` on all of `HInf`. -/
noncomputable def globalModJ (ψ : HInf) : HInf :=
  ⟨fun α => star (ψ (flipConfig α)),
    memℓp2_of_norm_le (memℓp2_comp_perm ψ flipConfig) fun α => by simp⟩

/-- Site involution swapping `a ↔ b` at site `k` and leaving all other sites fixed. -/
noncomputable def swapSite (k : ℕ) (a b : Fin 4) : Equiv.Perm FockConfig where
  toFun α := α.update k (Equiv.swap a b (α k))
  invFun α := α.update k (Equiv.swap a b (α k))
  left_inv α := by
    ext j
    by_cases h : j = k
    · subst h; simp [Finsupp.update_apply]
    · simp [Finsupp.update_apply]
  right_inv α := by
    ext j
    by_cases h : j = k
    · subst h; simp [Finsupp.update_apply]
    · simp [Finsupp.update_apply]

/-- Partial-isometry shift operator at site `k`: `(shiftAt k a b ψ) α = if α k = a then ψ (α[k↦b]) else 0`. -/
noncomputable def shiftAt (k : ℕ) (a b : Fin 4) (ψ : HInf) : HInf :=
  ⟨fun α => if α k = a then ψ (swapSite k a b α) else 0,
    memℓp2_of_norm_le (memℓp2_comp_perm ψ (swapSite k a b)) fun α => by
      split_ifs <;> simp⟩

lemma shiftAt_apply (k : ℕ) (a b : Fin 4) (ψ : HInf) (α : FockConfig) :
    shiftAt k a b ψ α = if α k = a then ψ (α.update k b) else 0 := by
  change (if α k = a then ψ (swapSite k a b α) else 0) = _
  split_ifs with h
  · simp [swapSite, h]
  · rfl

/-- General bounded local site operator acting on `HInf` via a `4 × 4` matrix `M` at site `k`. -/
noncomputable def siteOp (M : Fin 4 → Fin 4 → ℂ) (k : ℕ) (ψ : HInf) : HInf :=
  ∑ a : Fin 4, ∑ b : Fin 4, M a b • shiftAt k a b ψ

lemma siteOp_apply (M : Fin 4 → Fin 4 → ℂ) (k : ℕ) (ψ : HInf) (α : FockConfig) :
    siteOp M k ψ α = ∑ b : Fin 4, M (α k) b * ψ (α.update k b) := by
  have hsum : (siteOp M k ψ) α =
      ∑ a : Fin 4, ∑ b : Fin 4, M a b * (if α k = a then ψ (α.update k b) else 0) := by
    simp only [siteOp, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      shiftAt_apply]
  rw [hsum]
  rw [Finset.sum_eq_single (α k)]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
  · intro hn; exact absurd (Finset.mem_univ (α k)) hn

/-- Matrix elements of left multiplication `X ↦ A * X` in `localONB lam`. -/
noncomputable def leftMat (lam : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 4) : ℂ :=
  frobInner (localONB lam a) (A * localONB lam b)

/-- Matrix elements of right multiplication `X ↦ X * B` in `localONB lam`. -/
noncomputable def rightMat (lam : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 4) : ℂ :=
  frobInner (localONB lam a) (localONB lam b * B)

/-- Left local operator `L_k(A)` on all of `HInf`. -/
noncomputable def siteLeftOp (lam : ℕ → ℝ) (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : HInf → HInf :=
  siteOp (leftMat (lam k) A) k

/-- Right (commutant) local operator `R_k(B)` on all of `HInf`. -/
noncomputable def siteRightOp (lam : ℕ → ℝ) (k : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) : HInf → HInf :=
  siteOp (rightMat (lam k) B) k

/-- Local conjugation intertwines `leftMat lam A` and `rightMat lam Aᴴ`. -/
lemma star_leftMat_flip {lam : ℝ} (A : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 4) :
    star (leftMat lam A (flipFin4 a) (flipFin4 b)) = rightMat lam Aᴴ a b := by
  unfold leftMat rightMat frobInner
  simp only [← localONB_conjTranspose]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm ((localONB lam b) * Aᴴ) (localONB lam a)ᴴ]

/-- Helper: `modFlow p t` preserves `frobInner`. -/
private lemma frobInner_modFlow_inv {n : ℕ} (p : Fin n → ℝ) (t : ℝ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    frobInner (modFlow p t X) (modFlow p t Y) = frobInner X Y := by
  have haut := UniversalRelativityCert.Arithmetic.FiniteModularThermalTime.modFlow_group_aut_and_invariance
    p 0 t
  unfold frobInner
  rw [← (haut X Y).2.2.2.1, ← (haut Xᴴ Y).2.2.1]
  unfold modFlow modFlowC Matrix.trace Matrix.diag
  exact Finset.sum_congr rfl fun i _ => by simp

/-- Helper: `frobInner` pulls scalars out of the second argument. -/
private lemma frobInner_smul_right {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    frobInner X (c • Y) = c * frobInner X Y := by
  simp [frobInner, Matrix.trace_smul, smul_eq_mul]

/-- Helper: `frobInner` pulls conjugated scalars out of the first argument. -/
private lemma frobInner_smul_left {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    frobInner (c • X) Y = star c * frobInner X Y := by
  simp [frobInner, Matrix.conjTranspose_smul, Matrix.trace_smul, smul_eq_mul]

/-- Local left-right matrix-element commutativity from associativity and `localONB_complete`. -/
private lemma leftMat_mul_rightMat {lam : ℝ} (hlam : 0 < lam)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (a c : Fin 4) :
    ∑ b : Fin 4, leftMat lam A a b * rightMat lam B b c =
      ∑ b : Fin 4, rightMat lam B a b * leftMat lam A b c := by
  have hlin_l : ∀ (Z : Matrix (Fin 2) (Fin 2) ℂ) (f : Fin 4 → ℂ),
      frobInner Z (A * ∑ b : Fin 4, f b • localONB lam b) =
        ∑ b : Fin 4, frobInner Z (A * localONB lam b) * f b := fun Z f => by
    simp only [Matrix.mul_sum, frobInner, Matrix.trace_sum, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, mul_comm]
  have hlin_r : ∀ (Z : Matrix (Fin 2) (Fin 2) ℂ) (f : Fin 4 → ℂ),
      frobInner Z ((∑ b : Fin 4, f b • localONB lam b) * B) =
        ∑ b : Fin 4, frobInner Z (localONB lam b * B) * f b := fun Z f => by
    simp only [Matrix.sum_mul, Matrix.mul_sum, frobInner, Matrix.trace_sum, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  have h1 : ∑ b : Fin 4, leftMat lam A a b * rightMat lam B b c =
      frobInner (localONB lam a) (A * (localONB lam c * B)) := by
    unfold leftMat rightMat
    rw [← hlin_l (localONB lam a) (fun b => frobInner (localONB lam b) (localONB lam c * B)),
      localONB_complete hlam]
  have h2 : ∑ b : Fin 4, rightMat lam B a b * leftMat lam A b c =
      frobInner (localONB lam a) ((A * localONB lam c) * B) := by
    unfold leftMat rightMat
    rw [← hlin_r (localONB lam a) (fun b => frobInner (localONB lam b) (A * localONB lam c)),
      localONB_complete hlam]
  rw [h1, h2, Matrix.mul_assoc]

/-- Modular phase ratio transformation of `leftMat lam A`. -/
lemma leftMat_modFlow {lam : ℝ} (hlam : 0 < lam) (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (a b : Fin 4) :
    leftMat lam (modFlow (localStateProb lam) t A) a b =
      sitePhase lam t a * leftMat lam A a b * star (sitePhase lam t b) := by
  have haut := UniversalRelativityCert.Arithmetic.FiniteModularThermalTime.modFlow_group_aut_and_invariance
    (localStateProb lam)
  have h1 := localONB_modFlow hlam t a
  have h2 := localONB_modFlow hlam (-t) b
  have hcancel : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      modFlow (localStateProb lam) t (modFlow (localStateProb lam) (-t) X) = X := by
    intro X
    have h := (haut t (-t) X 0).2.1
    rw [add_neg_cancel] at h
    exact h.symm.trans (haut 0 0 X 0).1
  unfold leftMat
  calc frobInner (localONB lam a) (modFlow (localStateProb lam) t A * localONB lam b)
      = frobInner (localONB lam a)
          (modFlow (localStateProb lam) t A *
            modFlow (localStateProb lam) t (modFlow (localStateProb lam) (-t) (localONB lam b))) := by
        rw [hcancel]
    _ = frobInner (localONB lam a)
          (modFlow (localStateProb lam) t (A * modFlow (localStateProb lam) (-t) (localONB lam b))) := by
        rw [(haut 0 t A (modFlow (localStateProb lam) (-t) (localONB lam b))).2.2.1]
    _ = frobInner (modFlow (localStateProb lam) (-t) (localONB lam a))
          (A * modFlow (localStateProb lam) (-t) (localONB lam b)) := by
        rw [← frobInner_modFlow_inv (localStateProb lam) t
          (modFlow (localStateProb lam) (-t) (localONB lam a)) _, hcancel]
    _ = frobInner (sitePhase lam (-t) a • localONB lam a)
          (A * (sitePhase lam (-t) b • localONB lam b)) := by
        rw [localONB_modFlow hlam (-t) a, localONB_modFlow hlam (-t) b]
    _ = star (sitePhase lam (-t) a) *
          (sitePhase lam (-t) b * frobInner (localONB lam a) (A * localONB lam b)) := by
        rw [Matrix.mul_smul, frobInner_smul_left, frobInner_smul_right]
    _ = sitePhase lam t a * frobInner (localONB lam a) (A * localONB lam b) *
          star (sitePhase lam t b) := by
        rw [star_sitePhase, neg_neg, ← star_sitePhase]
        ring

/--
**Proved:** Complete global modular flow, conjugation, local algebra `M_loc`, commutant
`M'_loc`, and finite-cylinder KMS package on all of `HInf`:
1. `globalModU lam` is a 1-parameter unitary group fixing `globalVac` with exact eigenbasis
   `globalModU lam t (basisVec α) = globalModPhase lam t α • basisVec α`;
2. `globalModJ` is an anti-unitary involution fixing `globalVac` and commuting with `globalModU`;
3. `siteLeftOp lam k A` commutes with `siteRightOp lam j B` for all `k, j : ℕ` and `A, B`;
4. `globalModJ (siteLeftOp lam k A (globalModJ ψ)) = siteRightOp lam k Aᴴ ψ`;
5. `globalModU lam t (siteLeftOp lam k A (globalModU lam (-t) ψ)) = siteLeftOp lam k (modFlow (localStateProb (lam k)) t A) ψ`;
6. `⟨Ω_∞, L_k(A) Ω_∞⟩ = state (localStateProb (lam k)) A` and finite-cylinder KMS holds on every `S : Finset ℕ`.

**Intuition:** Every structural relation of Tomita–Takesaki modular theory holds constructively on
the entire infinite-dimensional Hilbert space `HInf`.
-/
@[unconditional]
theorem global_modular_group_conjugation_and_commutant {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) :
    (∀ (s t : ℝ) (ψ φ : HInf) (α : FockConfig),
      globalModU lam 0 ψ = ψ ∧
      globalModU lam (s + t) ψ = globalModU lam s (globalModU lam t ψ) ∧
      inner ℂ (globalModU lam t ψ) (globalModU lam t φ) = inner ℂ ψ φ ∧
      globalModU lam t globalVac = globalVac ∧
      globalModU lam t (basisVec α) = globalModPhase lam t α • basisVec α) ∧
    (∀ (t : ℝ) (c : ℂ) (ψ φ : HInf),
      globalModJ (globalModJ ψ) = ψ ∧
      globalModJ (c • ψ) = star c • globalModJ ψ ∧
      inner ℂ (globalModJ ψ) (globalModJ φ) = star (inner ℂ ψ φ) ∧
      globalModJ globalVac = globalVac ∧
      globalModJ (globalModU lam t ψ) = globalModU lam t (globalModJ ψ)) ∧
    (∀ (k j : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) (ψ : HInf),
      siteLeftOp lam k A (siteRightOp lam j B ψ) =
        siteRightOp lam j B (siteLeftOp lam k A ψ)) ∧
    (∀ (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : HInf),
      globalModJ (siteLeftOp lam k A (globalModJ ψ)) = siteRightOp lam k Aᴴ ψ) ∧
    (∀ (k : ℕ) (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : HInf),
      globalModU lam t (siteLeftOp lam k A (globalModU lam (-t) ψ)) =
        siteLeftOp lam k (modFlow (localStateProb (lam k)) t A) ψ) ∧
    (∀ (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ),
      inner ℂ globalVac (siteLeftOp lam k A globalVac) = state (localStateProb (lam k)) A) ∧
    (∀ (S : Finset ℕ) (A B : ℕ → Matrix (Fin 2) (Fin 2) ℂ),
      ∏ k ∈ S, state (localStateProb (lam k))
          (A k * modFlowC (localStateProb (lam k)) 1 (B k)) =
        ∏ k ∈ S, state (localStateProb (lam k)) (B k * A k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. globalModU
    intro s t ψ φ α
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext β; change globalModPhase lam 0 β * ψ β = ψ β; rw [globalModPhase_zero, one_mul]
    · ext β
      change globalModPhase lam (s + t) β * ψ β = globalModPhase lam s β * (globalModPhase lam t β * ψ β)
      rw [globalModPhase_add, mul_assoc]
    · rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun β => ?_
      have hunit : star (globalModPhase lam t β) * globalModPhase lam t β = 1 := by
        rw [star_globalModPhase, ← globalModPhase_add, neg_add_cancel, globalModPhase_zero]
      simp only [globalModU, RCLike.inner_apply', map_mul, Complex.star_def] at hunit ⊢
      linear_combination (φ β * starRingEnd ℂ (ψ β)) * hunit
    · ext β
      change globalModPhase lam t β * basisVec 0 β = basisVec 0 β
      simp only [basisVec, lp.single_apply]
      by_cases h : β = 0
      · subst h; simp [globalModPhase]
      · simp [h]
    · ext β
      change globalModPhase lam t β * basisVec α β = (globalModPhase lam t α • basisVec α) β
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec, lp.single_apply]
      by_cases h : β = α
      · subst h; simp
      · simp [h]
  · -- 2. globalModJ
    intro t c ψ φ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext α; change star (star (ψ (flipConfig (flipConfig α)))) = ψ α
      rw [flipConfig_invol, star_star]
    · ext α; change star ((c • ψ) (flipConfig α)) = star c * star (ψ (flipConfig α))
      simp [star_mul']
    · rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      have hconj_tsum : star (∑' α : FockConfig, inner ℂ (ψ α) (φ α)) =
          ∑' α : FockConfig, star (inner ℂ (ψ α) (φ α)) :=
        (Complex.conjCLE.map_tsum (f := fun α : FockConfig => inner ℂ (ψ α) (φ α)))
      rw [hconj_tsum, ← flipConfig.tsum_eq (fun α => inner ℂ (globalModJ ψ α) (globalModJ φ α))]
      refine tsum_congr fun α => ?_
      simp only [globalModJ, flipConfig_invol, RCLike.inner_apply', Complex.star_def, map_mul,
        starRingEnd_self_apply]
    · ext α
      change star (basisVec 0 (flipConfig α)) = basisVec 0 α
      simp only [basisVec, lp.single_apply]
      by_cases h : α = 0
      · subst h; simp [flipConfig_zero]
      · have hf : flipConfig α ≠ 0 := fun heq => h (by rw [← flipConfig_invol α, heq, flipConfig_zero])
        simp [h, hf]
    · ext α
      change star (globalModPhase lam t (flipConfig α) * ψ (flipConfig α)) =
        globalModPhase lam t α * star (ψ (flipConfig α))
      rw [star_mul', star_globalModPhase_flip, mul_comm]
  · -- 3. commutativity of siteLeftOp and siteRightOp
    intro k j A B ψ
    ext α
    simp only [siteLeftOp, siteRightOp, siteOp_apply]
    by_cases hkj : k = j
    · subst hkj
      have hself : ∀ b : Fin 4, (α.update k b) k = b := fun b => by simp [Finsupp.update_apply]
      have hupd : ∀ b c : Fin 4, (α.update k b).update k c = α.update k c := fun b c => by
        ext i; by_cases h : i = k <;> simp [Finsupp.update_apply, h]
      simp only [hself, hupd]
      let f : FockConfig → ℂ := (ψ : FockConfig → ℂ)
      change ∑ b : Fin 4, leftMat (lam k) A (α k) b *
            ∑ c : Fin 4, rightMat (lam k) B b c * f (α.update k c) =
          ∑ c : Fin 4, rightMat (lam k) B (α k) c *
            ∑ b : Fin 4, leftMat (lam k) A c b * f (α.update k b)
      have hswap : ∀ (M N : Fin 4 → Fin 4 → ℂ),
          ∑ b : Fin 4, M (α k) b * ∑ c : Fin 4, N b c * f (α.update k c) =
            ∑ c : Fin 4, (∑ b : Fin 4, M (α k) b * N b c) * f (α.update k c) := fun M N => by
        calc ∑ b : Fin 4, M (α k) b * ∑ c : Fin 4, N b c * f (α.update k c)
            = ∑ b : Fin 4, ∑ c : Fin 4, M (α k) b * N b c * f (α.update k c) :=
              Finset.sum_congr rfl fun b _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
          _ = ∑ c : Fin 4, ∑ b : Fin 4, M (α k) b * N b c * f (α.update k c) :=
              Finset.sum_comm
          _ = ∑ c : Fin 4, (∑ b : Fin 4, M (α k) b * N b c) * f (α.update k c) :=
              Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
      rw [hswap (leftMat (lam k) A) (rightMat (lam k) B),
        hswap (rightMat (lam k) B) (leftMat (lam k) A)]
      exact Finset.sum_congr rfl fun c _ => by
        rw [leftMat_mul_rightMat (hlam k) A B (α k) c]
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
      have hu1 : (α.update k b) j = α j := by simp [Finsupp.update_apply, Ne.symm hkj]
      have hu2 : (α.update j c) k = α k := by simp [Finsupp.update_apply, hkj]
      have hcomm : (α.update k b).update j c = (α.update j c).update k b := by
        ext i
        by_cases hik : i = k
        · subst hik; simp [Finsupp.update_apply, hkj]
        · by_cases hij : i = j
          · subst hij; simp [Finsupp.update_apply, Ne.symm hkj]
          · simp [Finsupp.update_apply, hik, hij]
      rw [hu1, hu2, hcomm]; ring
  · -- 4. Tomita-Takesaki swap J L_k(A) J = R_k(Aᴴ)
    intro k A ψ
    ext α
    change star (siteLeftOp lam k A (globalModJ ψ) (flipConfig α)) =
      siteRightOp lam k Aᴴ ψ α
    simp only [siteLeftOp, siteRightOp, siteOp_apply, star_sum, star_mul']
    refine (Fintype.sum_equiv flipFin4 _ _ (fun b => ?_)).symm
    have hfk : (flipConfig α) k = flipFin4 (α k) := by
      simp [flipConfig, Finsupp.mapRange_apply]
    have hup : flipConfig ((flipConfig α).update k (flipFin4 b)) = α.update k b := by
      ext j
      by_cases h : j = k
      · subst h; simp [flipConfig, Finsupp.update_apply, flipFin4_invol]
      · simp [flipConfig, Finsupp.update_apply, h, flipFin4_invol]
    rw [hfk, show globalModJ ψ ((flipConfig α).update k (flipFin4 b)) =
      star (ψ (flipConfig ((flipConfig α).update k (flipFin4 b)))) from rfl,
      star_star, hup, star_leftMat_flip]
  · -- 5. Spatial implementation of modular flow
    intro k t A ψ
    ext α
    change globalModPhase lam t α *
        siteLeftOp lam k A (globalModU lam (-t) ψ) α =
      siteLeftOp lam k (modFlow (localStateProb (lam k)) t A) ψ α
    simp only [siteLeftOp, siteOp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change globalModPhase lam t α * (leftMat (lam k) A (α k) b *
        (globalModPhase lam (-t) (α.update k b) * ψ (α.update k b))) = _
    let S : Finset ℕ := insert k α.support
    have hsub1 : α.support ⊆ S := Finset.subset_insert k α.support
    have hsub2 : (α.update k b).support ⊆ S := by
      intro j hj
      by_cases h : j = k
      · subst h; exact Finset.mem_insert_self j α.support
      · exact Finset.mem_insert_of_mem (by
          rw [Finsupp.mem_support_iff] at hj ⊢
          simpa [Finsupp.update_apply, h] using hj)
    have hph1 := globalModPhase_eq_prod_superset lam t α hsub1
    have hph2 := globalModPhase_eq_prod_superset lam (-t) (α.update k b) hsub2
    have hcancel : globalModPhase lam t α * globalModPhase lam (-t) (α.update k b) =
        sitePhase (lam k) t (α k) * star (sitePhase (lam k) t b) := by
      have hS_eq : S = insert k (α.support.erase k) := by
        ext j; simp only [S, Finset.mem_insert, Finset.mem_erase]; tauto
      have hnotmem : k ∉ α.support.erase k := Finset.notMem_erase k α.support
      rw [hph1, hph2, hS_eq, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem]
      have hrest :
          (∏ j ∈ α.support.erase k, sitePhase (lam j) t (α j)) *
            (∏ j ∈ α.support.erase k, sitePhase (lam j) (-t) ((α.update k b) j)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun j hj => by
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          simp only [Finsupp.update_apply, hjk, ↓reduceIte, ← sitePhase_add, add_neg_cancel,
            sitePhase_zero]
      have hself : (α.update k b) k = b := by simp [Finsupp.update_apply]
      rw [hself, ← star_sitePhase]
      calc (sitePhase (lam k) t (α k) * ∏ j ∈ α.support.erase k, sitePhase (lam j) t (α j)) *
            (star (sitePhase (lam k) t b) *
              ∏ j ∈ α.support.erase k, sitePhase (lam j) (-t) ((α.update k b) j))
          = (sitePhase (lam k) t (α k) * star (sitePhase (lam k) t b)) *
              ((∏ j ∈ α.support.erase k, sitePhase (lam j) t (α j)) *
                (∏ j ∈ α.support.erase k, sitePhase (lam j) (-t) ((α.update k b) j))) := by ring
        _ = sitePhase (lam k) t (α k) * star (sitePhase (lam k) t b) := by rw [hrest, mul_one]
    rw [leftMat_modFlow (hlam k) t A (α k) b]
    calc globalModPhase lam t α * (leftMat (lam k) A (α k) b *
            (globalModPhase lam (-t) (α.update k b) * ψ (α.update k b)))
        = (globalModPhase lam t α * globalModPhase lam (-t) (α.update k b)) *
            leftMat (lam k) A (α k) b * ψ (α.update k b) := by ring
      _ = (sitePhase (lam k) t (α k) * leftMat (lam k) A (α k) b * star (sitePhase (lam k) t b)) *
            ψ (α.update k b) := by rw [hcancel]; ring
  · -- 6. Vacuum expectation = state
    intro k A
    rw [lp.inner_eq_tsum, tsum_eq_single (0 : FockConfig)]
    · have h0 : globalVac 0 = (1 : ℂ) := by simp [globalVac, basisVec]
      simp only [h0, RCLike.inner_apply', map_one, siteLeftOp, siteOp_apply]
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · have hu0 : (0 : FockConfig).update k 0 = 0 := by ext j; by_cases h : j = k <;> simp [h]
        simp only [Finsupp.coe_zero, Pi.zero_apply, hu0, h0, mul_one]
        simpa [leftMat, localONB] using (local_gns_switch_orthonormal_eigenbasis (hlam k)).2.2.2.1 A
      · intro b _ hb
        exact mul_eq_zero_of_right _ (by
          change globalVac ((0 : FockConfig).update k b) = 0
          simp [globalVac, basisVec, lp.single_apply, hb])
      · intro hn; exact absurd (Finset.mem_univ 0) hn
    · intro α hα
      simp [globalVac, basisVec, lp.single_apply, hα]
  · -- 7. Finite-cylinder KMS
    intro S A B
    exact Finset.prod_congr rfl fun k _ =>
      (UniversalRelativityCert.Arithmetic.FiniteModularThermalTime.modFlow_kms_and_unique
        (localStateProb (lam k)) (localStateProb_pos (hlam k)) (B k) 0).1 (A k)

/-! ## Section 4: Vacuum-Overlap Dichotomy, Two-Prime Ratio Density & Golden-Ratio Switch -/

/-- Infinite-product vacuum overlap `∏_{k < N} 1 / (1 + lam k)` measuring Type `I` survival. -/
noncomputable def vacuumOverlapProd (lam : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N, (1 / (1 + lam k))

/-- Supercritical convergent witness `lamSuper k = 1 / (k + 2)²`. -/
noncomputable def lamSuper (k : ℕ) : ℝ := 1 / ((k + 2 : ℕ) : ℝ) ^ 2

/-- Critical divergent harmonic witness `lamCrit k = 1 / (k + 2)`. -/
noncomputable def lamCrit (k : ℕ) : ℝ := 1 / ((k + 2 : ℕ) : ℝ)

/-- Elementary inequality `∏_{k ∈ s} (1 + f k) ≤ exp (∑_{k ∈ s} f k)` for `f ≥ 0`. -/
private lemma prod_one_add_le_exp_sum {s : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ k ∈ s, 0 ≤ f k) :
    ∏ k ∈ s, (1 + f k) ≤ Real.exp (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have h1 : 1 + f a ≤ Real.exp (f a) := by linarith [Real.add_one_le_exp (f a)]
    exact mul_le_mul h1 ih' (Finset.prod_nonneg fun k hk => by linarith [hf k (Finset.mem_insert_of_mem hk)])
      (le_of_lt (Real.exp_pos _))

/-- Elementary inequality `1 + ∑_{k ∈ s} f k ≤ ∏_{k ∈ s} (1 + f k)` for `f ≥ 0`. -/
private lemma one_add_sum_le_prod_one_add {s : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ k ∈ s, 0 ≤ f k) :
    1 + ∑ k ∈ s, f k ≤ ∏ k ∈ s, (1 + f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have hsum0 : 0 ≤ ∑ k ∈ s, f k := Finset.sum_nonneg fun k hk => hf k (Finset.mem_insert_of_mem hk)
    nlinarith

/--
**Proved:** Vacuum-overlap dichotomy for the infinite switch product:
1. Convergent (`Summable lam`, `lam ≥ 0`): uniform strictly positive floor
   `0 < exp(-∑' k, lam k) ≤ vacuumOverlapProd lam N` for all `N`;
2. Divergent (`∑_{k < N} lam k → +∞`, `lam ≥ 0`): `vacuumOverlapProd lam N ≤ (1 + ∑_{k < N} lam k)⁻¹ → 0`;
3. Concrete witnesses: `lamSuper k = 1/(k+2)²` keeps `exp(-2) ≤ vacuumOverlapProd lamSuper N`
   for all `N`, whereas `lamCrit k = 1/(k+2)` drives `vacuumOverlapProd lamCrit N → 0`.

**Intuition:** Pins down the convergence threshold that classically separates Type `I_∞`
Fock-space collapse from non-Type-`I` infinite tensor factors.
-/
@[unconditional]
theorem araki_woods_type_i_vs_non_type_i_dichotomy :
    (∀ (lam : ℕ → ℝ), (∀ k, 0 ≤ lam k) → Summable lam →
      0 < Real.exp (-∑' k, lam k) ∧
      ∀ N : ℕ, Real.exp (-∑' k, lam k) ≤ vacuumOverlapProd lam N) ∧
    (∀ (lam : ℕ → ℝ), (∀ k, 0 ≤ lam k) →
      (∀ N : ℕ, vacuumOverlapProd lam N ≤ (1 + ∑ k ∈ Finset.range N, lam k)⁻¹) ∧
      (Tendsto (fun N => ∑ k ∈ Finset.range N, lam k) atTop atTop →
        Tendsto (vacuumOverlapProd lam) atTop (nhds 0))) ∧
    (∀ N : ℕ, Real.exp (-2) ≤ vacuumOverlapProd lamSuper N) ∧
    Tendsto (vacuumOverlapProd lamCrit) atTop (nhds 0) := by
  have hconv : ∀ (lam : ℕ → ℝ), (∀ k, 0 ≤ lam k) → Summable lam →
      0 < Real.exp (-∑' k, lam k) ∧
      ∀ N : ℕ, Real.exp (-∑' k, lam k) ≤ vacuumOverlapProd lam N := by
    intro lam hnn hsum
    refine ⟨Real.exp_pos _, fun N => ?_⟩
    have hprod_le : ∏ k ∈ Finset.range N, (1 + lam k) ≤ Real.exp (∑' k, lam k) :=
      (prod_one_add_le_exp_sum (fun k _ => hnn k)).trans
        (Real.exp_le_exp.mpr (hsum.sum_le_tsum (Finset.range N) (fun k _ => hnn k)))
    have hpos : 0 < ∏ k ∈ Finset.range N, (1 + lam k) :=
      Finset.prod_pos fun k _ => by linarith [hnn k]
    unfold vacuumOverlapProd
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Real.exp_neg, ← one_div]
    exact (one_div_le_one_div (Real.exp_pos _) hpos).mpr hprod_le
  have hdiv : ∀ (lam : ℕ → ℝ), (∀ k, 0 ≤ lam k) →
      (∀ N : ℕ, vacuumOverlapProd lam N ≤ (1 + ∑ k ∈ Finset.range N, lam k)⁻¹) ∧
      (Tendsto (fun N => ∑ k ∈ Finset.range N, lam k) atTop atTop →
        Tendsto (vacuumOverlapProd lam) atTop (nhds 0)) := by
    intro lam hnn
    have hle : ∀ N : ℕ, vacuumOverlapProd lam N ≤ (1 + ∑ k ∈ Finset.range N, lam k)⁻¹ := by
      intro N
      have h1 := one_add_sum_le_prod_one_add (s := Finset.range N) (fun k _ => hnn k)
      have hpos : 0 < 1 + ∑ k ∈ Finset.range N, lam k := by
        linarith [Finset.sum_nonneg (s := Finset.range N) fun k _ => hnn k]
      unfold vacuumOverlapProd
      rw [Finset.prod_div_distrib, Finset.prod_const_one, one_div]
      exact inv_anti₀ hpos h1
    refine ⟨hle, fun htop => ?_⟩
    refine squeeze_zero (fun N => Finset.prod_nonneg fun k _ => by
        exact div_nonneg zero_le_one (by linarith [hnn k])) hle ?_
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 htop)
  have hsuper : ∀ N : ℕ, Real.exp (-2) ≤ vacuumOverlapProd lamSuper N := by
    intro N
    have hsum_le : ∑ k ∈ Finset.range N, lamSuper k ≤ 2 := by
      have hbound := three_phase_harmonic_and_square_bounds.2 (N + 1)
      have hreindex : ∑ k ∈ Finset.range N, lamSuper k =
          ∑ n ∈ Finset.Icc (2 : ℕ) (N + 1), (1 : ℝ) / (n : ℝ) ^ 2 := by
        refine Finset.sum_nbij (fun k => k + 2) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
        · intro a _ b _ hab; dsimp only at hab; omega
        · intro n hn
          have hn' : n ∈ Finset.Icc (2 : ℕ) (N + 1) := Finset.mem_coe.mp hn
          rw [Finset.mem_Icc] at hn'
          exact ⟨n - 2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro k _; rfl
      calc ∑ k ∈ Finset.range N, lamSuper k
          = ∑ n ∈ Finset.Icc (2 : ℕ) (N + 1), (1 : ℝ) / (n : ℝ) ^ 2 := hreindex
        _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (N + 1), (1 : ℝ) / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
              (fun _ _ _ => by positivity)
        _ ≤ 2 := hbound
    have hprod_le : ∏ k ∈ Finset.range N, (1 + lamSuper k) ≤ Real.exp 2 :=
      (prod_one_add_le_exp_sum (fun k _ => by unfold lamSuper; positivity)).trans
        (Real.exp_le_exp.mpr hsum_le)
    have hpos : 0 < ∏ k ∈ Finset.range N, (1 + lamSuper k) :=
      Finset.prod_pos fun k _ => by unfold lamSuper; positivity
    unfold vacuumOverlapProd
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Real.exp_neg, ← one_div]
    exact (one_div_le_one_div (Real.exp_pos 2) hpos).mpr hprod_le
  have hcrit : Tendsto (vacuumOverlapProd lamCrit) atTop (nhds 0) := by
    refine (hdiv lamCrit (fun k => by unfold lamCrit; positivity)).2 ?_
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨m, hm⟩ := exists_nat_gt (max B 0)
    refine ⟨2 ^ (2 * m + 2), fun N hN => ?_⟩
    have hharm := three_phase_harmonic_and_square_bounds.1 (2 * m + 2)
    have hshift : ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * m + 2)), (n : ℝ) ^ (-1 : ℝ) - 1 ≤
        ∑ k ∈ Finset.range N, lamCrit k := by
      have hIcc : Finset.Icc (1 : ℕ) (2 ^ (2 * m + 2)) =
          insert 1 (Finset.Icc (2 : ℕ) (2 ^ (2 * m + 2))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
        have := Nat.one_le_pow (2 * m + 2) 2 (by decide)
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, Real.one_rpow, add_sub_cancel_left]
      have hreindex : ∑ n ∈ Finset.Icc (2 : ℕ) (2 ^ (2 * m + 2)), (n : ℝ) ^ (-1 : ℝ) =
          ∑ k ∈ Finset.range (2 ^ (2 * m + 2) - 1), lamCrit k := by
        refine Finset.sum_nbij (fun n => n - 2) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
        · intro a ha b hb hab
          have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
          have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
          dsimp only at hab; omega
        · intro k hk
          have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
          exact ⟨k + 2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
        · intro n hn
          simp only [Finset.mem_Icc] at hn
          unfold lamCrit
          rw [show n - 2 + 2 = n by omega, Real.rpow_neg_one, one_div]
      rw [hreindex]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun k _ _ => by unfold lamCrit; positivity)
    have hB : B ≤ (m : ℝ) := le_trans (le_max_left _ _) (le_of_lt hm)
    push_cast at hharm
    linarith
  exact ⟨hconv, hdiv, hsuper, hcrit⟩

/-- Alternating two-prime Araki–Woods switch sequence: even sites `1/2`, odd sites `1/3`. -/
noncomputable def twoThreeSeq (k : ℕ) : ℝ :=
  if Even k then 1 / 2 else 1 / 3

/-- Constant single-prime switch sequence (classically Type `III_{1/2}`): every site `1/2`. -/
noncomputable def halfSeq (_ : ℕ) : ℝ := 1 / 2

/-- Unique golden-ratio inverse `φ⁻¹ = (√5 - 1) / 2`. -/
noncomputable def phiInv : ℝ := (Real.sqrt 5 - 1) / 2

/-- Golden ratio `φ = (√5 + 1) / 2`. -/
noncomputable def phi : ℝ := (Real.sqrt 5 + 1) / 2

/-- Homogeneous golden-ratio switch sequence: every site `φ⁻¹`. -/
noncomputable def phiSeq (_ : ℕ) : ℝ := phiInv

/-- Helper: place value `c : Fin 4` on `m` consecutive even sites starting at `0`. -/
noncomputable def mkEvenConfig (c : Fin 4) (m : ℕ) : FockConfig :=
  (Finset.range m).sum fun i => Finsupp.single (2 * i) c

/-- Helper: place value `c : Fin 4` on `n` consecutive odd sites starting at `1`. -/
noncomputable def mkOddConfig (c : Fin 4) (n : ℕ) : FockConfig :=
  (Finset.range n).sum fun j => Finsupp.single (2 * j + 1) c

private lemma mkEvenConfig_apply (c : Fin 4) (m k : ℕ) :
    mkEvenConfig c m k = if Even k ∧ k / 2 < m then c else 0 := by
  unfold mkEvenConfig
  rw [finsupp_sum_apply]
  split_ifs with h
  · rcases h with ⟨⟨r, hr⟩, hlt⟩
    have hrk : k = 2 * r := by omega
    rw [Finset.sum_eq_single r]
    · simp [hrk, Finsupp.single_eq_same]
    · intro i _ hi; exact Finsupp.single_eq_of_ne (by omega)
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    refine Finsupp.single_eq_of_ne ?_
    intro heq
    apply h
    exact ⟨⟨i, by omega⟩, by omega⟩

private lemma mkOddConfig_apply (c : Fin 4) (n k : ℕ) :
    mkOddConfig c n k = if Odd k ∧ k / 2 < n then c else 0 := by
  unfold mkOddConfig
  rw [finsupp_sum_apply]
  split_ifs with h
  · rcases h with ⟨⟨r, hr⟩, hlt⟩
    rw [Finset.sum_eq_single r]
    · simp [hr, Finsupp.single_eq_same]
    · intro i _ hi; exact Finsupp.single_eq_of_ne (by omega)
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    refine Finsupp.single_eq_of_ne ?_
    intro heq
    apply h
    exact ⟨⟨i, by omega⟩, by omega⟩

private lemma globalModRatio_mkPair (ca cb : Fin 4) (m n : ℕ) :
    globalModRatio twoThreeSeq (mkEvenConfig ca m + mkOddConfig cb n) =
      (siteRatio (1 / 2) ca) ^ m * (siteRatio (1 / 3) cb) ^ n := by
  let α : FockConfig := mkEvenConfig ca m + mkOddConfig cb n
  let Se : Finset ℕ := (Finset.range m).image (fun i => 2 * i)
  let So : Finset ℕ := (Finset.range n).image (fun j => 2 * j + 1)
  have hdisj : Disjoint Se So := by
    rw [Finset.disjoint_left]
    intro k hke hko
    simp only [Se, So, Finset.mem_image, Finset.mem_range] at hke hko
    rcases hke with ⟨i, _, rfl⟩
    rcases hko with ⟨j, _, heq⟩
    omega
  have hsub : α.support ⊆ Se ∪ So := by
    intro k hk
    rw [Finsupp.mem_support_iff] at hk
    have hadd : α k = mkEvenConfig ca m k + mkOddConfig cb n k := rfl
    rw [hadd, mkEvenConfig_apply, mkOddConfig_apply] at hk
    by_cases he : Even k
    · have ho : ¬ Odd k := Nat.not_odd_iff_even.mpr he
      simp only [he, ho, true_and, false_and, ↓reduceIte, add_zero] at hk
      have hlt : k / 2 < m := by by_contra hn; simp [hn] at hk
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr hlt, by
        rcases he with ⟨r, hr⟩; omega⟩)
    · have ho : Odd k := Nat.not_even_iff_odd.mp he
      simp only [he, ho, true_and, false_and, ↓reduceIte, zero_add] at hk
      have hlt : k / 2 < n := by by_contra hn; simp [hn] at hk
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr hlt, by
        rcases ho with ⟨r, hr⟩; omega⟩)
  have hsup : globalModRatio twoThreeSeq α = ∏ k ∈ Se ∪ So, siteRatio (twoThreeSeq k) (α k) := by
    unfold globalModRatio
    exact Finset.prod_subset hsub fun k _ hk => by
      have h0 : α k = 0 := Finsupp.notMem_support_iff.mp hk
      rw [h0]; rfl
  rw [hsup, Finset.prod_union hdisj]
  congr 1
  · rw [Finset.prod_image (fun i _ j _ h => by omega)]
    calc ∏ i ∈ Finset.range m, siteRatio (twoThreeSeq (2 * i)) (α (2 * i))
        = ∏ _i ∈ Finset.range m, siteRatio (1 / 2) ca :=
          Finset.prod_congr rfl fun i hi => by
            have hlt : i < m := Finset.mem_range.mp hi
            have he : Even (2 * i) := ⟨i, by omega⟩
            have ho : ¬ Odd (2 * i) := Nat.not_odd_iff_even.mpr he
            have hv : α (2 * i) = ca := by
              change mkEvenConfig ca m (2 * i) + mkOddConfig cb n (2 * i) = ca
              rw [mkEvenConfig_apply, mkOddConfig_apply]
              simp [he, ho, hlt]
            simp [twoThreeSeq, he, hv]
      _ = (siteRatio (1 / 2) ca) ^ m := by simp
  · rw [Finset.prod_image (fun i _ j _ h => by omega)]
    calc ∏ j ∈ Finset.range n, siteRatio (twoThreeSeq (2 * j + 1)) (α (2 * j + 1))
        = ∏ _j ∈ Finset.range n, siteRatio (1 / 3) cb :=
          Finset.prod_congr rfl fun j hj => by
            have hlt : j < n := Finset.mem_range.mp hj
            have ho : Odd (2 * j + 1) := ⟨j, by omega⟩
            have he : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.mpr ho
            have hv : α (2 * j + 1) = cb := by
              change mkEvenConfig ca m (2 * j + 1) + mkOddConfig cb n (2 * j + 1) = cb
              rw [mkEvenConfig_apply, mkOddConfig_apply]
              have hdiv : (2 * j + 1) / 2 = j := by omega
              simp [he, ho, hdiv, hlt]
            simp [twoThreeSeq, he, hv]
      _ = (siteRatio (1 / 3) cb) ^ n := by simp

/-- Constant-sequence overlap vanishes for every `c > 0`. -/
private lemma vacuumOverlapProd_const_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (vacuumOverlapProd (fun _ => c)) atTop (nhds 0) := by
  have hlt : 1 / (1 + c) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hnn : 0 ≤ 1 / (1 + c) := by positivity
  have heq : vacuumOverlapProd (fun _ => c) = fun N => (1 / (1 + c)) ^ N := by
    ext N; simp [vacuumOverlapProd]
  rw [heq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt

/--
**Proved:** Two-prime ratio density versus single-prime control, for the chosen product states:
1. `twoThreeSeq` satisfies `0 < twoThreeSeq k < 1`, has `vacuumOverlapProd → 0`, realises every
   `(2 : ℝ)^a * (3 : ℝ)^b` (`a, b : ℤ`) as an exact `globalModRatio` on `FockConfig`, and
   therefore its modular eigenvalue ratio set is dense in `{ x : ℝ | 0 < x }`;
2. `halfSeq` also has `vacuumOverlapProd → 0`, yet every `α : FockConfig` has
   `globalModRatio halfSeq α = (2 : ℝ)^k` for some `k : ℤ`, so `3` is not in the closure.

**Intuition:** Both products have vanishing vacuum overlap. The ratios are discrete for the
constant switch and dense for the alternating pair.

* **Verification status:** The alternation of `1/2` and `1/3` by site parity, the product
  state and the independence of sites are chosen inputs.
-/
@[unconditional]
theorem araki_woods_two_prime_type_iii1_vs_single_prime_control :
    ((∀ k : ℕ, 0 < twoThreeSeq k ∧ twoThreeSeq k < 1) ∧
      Tendsto (vacuumOverlapProd twoThreeSeq) atTop (nhds 0) ∧
      (∀ a b : ℤ, ∃ α : FockConfig,
        globalModRatio twoThreeSeq α = (2 : ℝ) ^ a * (3 : ℝ) ^ b) ∧
      (∀ x : ℝ, 0 < x →
        x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio twoThreeSeq α = r })) ∧
    (Tendsto (vacuumOverlapProd halfSeq) atTop (nhds 0) ∧
      (∀ α : FockConfig, ∃ k : ℤ, globalModRatio halfSeq α = (2 : ℝ) ^ k) ∧
      (3 : ℝ) ∉ closure { r : ℝ | ∃ α : FockConfig, globalModRatio halfSeq α = r }) := by
  have h23_bounds : ∀ k : ℕ, 0 < twoThreeSeq k ∧ twoThreeSeq k < 1 := fun k => by
    unfold twoThreeSeq; split_ifs <;> norm_num
  have h23_div : Tendsto (vacuumOverlapProd twoThreeSeq) atTop (nhds 0) := by
    refine (araki_woods_type_i_vs_non_type_i_dichotomy.2.1 twoThreeSeq
      (fun k => le_of_lt (h23_bounds k).1)).2 ?_
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt (max (3 * B) 0)
    refine ⟨N, fun n hn => ?_⟩
    have hge : (n : ℝ) * (1 / 3 : ℝ) ≤ ∑ k ∈ Finset.range n, twoThreeSeq k := by
      calc (n : ℝ) * (1 / 3 : ℝ) = ∑ _k ∈ Finset.range n, (1 / 3 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range n, twoThreeSeq k :=
          Finset.sum_le_sum fun k _ => by unfold twoThreeSeq; split_ifs <;> norm_num
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hB : 3 * B ≤ (N : ℝ) := le_trans (le_max_left _ _) (le_of_lt hN)
    linarith
  have hrealise : ∀ a b : ℤ, ∃ α : FockConfig,
      globalModRatio twoThreeSeq α = (2 : ℝ) ^ a * (3 : ℝ) ^ b := by
    intro a b
    let ca : Fin 4 := if 0 ≤ a then 2 else 3
    let cb : Fin 4 := if 0 ≤ b then 2 else 3
    refine ⟨mkEvenConfig ca a.natAbs + mkOddConfig cb b.natAbs, ?_⟩
    rw [globalModRatio_mkPair]
    congr 1
    · by_cases ha : 0 ≤ a
      · simp only [ca, ha, ↓reduceIte, siteRatio]
        rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, ← zpow_natCast, Int.natAbs_of_nonneg ha]
      · simp only [ca, ha, ↓reduceIte, siteRatio]
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 1; omega
    · by_cases hb : 0 ≤ b
      · simp only [cb, hb, ↓reduceIte, siteRatio]
        rw [show (1 / 3 : ℝ)⁻¹ = 3 by norm_num, ← zpow_natCast, Int.natAbs_of_nonneg hb]
      · simp only [cb, hb, ↓reduceIte, siteRatio]
        rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 1; omega
  have hdense : ∀ x : ℝ, 0 < x →
      x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio twoThreeSeq α = r } := by
    intro x hx
    have hsub : { y : ℝ | ∃ a b : ℤ, y = (2 : ℝ) ^ a * (3 : ℝ) ^ b } ⊆
        { r : ℝ | ∃ α : FockConfig, globalModRatio twoThreeSeq α = r } := by
      rintro y ⟨a, b, rfl⟩
      exact hrealise a b
    exact closure_mono hsub (ratio_set_2_3_dense_in_pos.1 x hx)
  have hhalf_pow : ∀ α : FockConfig, ∃ k : ℤ, globalModRatio halfSeq α = (2 : ℝ) ^ k := by
    intro α
    unfold globalModRatio halfSeq
    have hind : ∀ s : Finset ℕ, ∃ k : ℤ,
        ∏ i ∈ s, siteRatio (1 / 2) (α i) = (2 : ℝ) ^ k := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a s ha ih =>
        obtain ⟨k, hk⟩ := ih
        rw [Finset.prod_insert ha, hk]
        have hstep : ∃ e : ℤ, siteRatio (1 / 2) (α a) = (2 : ℝ) ^ e := by
          generalize h : α a = x
          fin_cases x
          · exact ⟨0, by simp [siteRatio]⟩
          · exact ⟨0, by simp [siteRatio]⟩
          · exact ⟨1, by simp [siteRatio]⟩
          · exact ⟨-1, by simp [siteRatio]⟩
        obtain ⟨e, he⟩ := hstep
        refine ⟨e + k, ?_⟩
        rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hind α.support
  have hhalf_not3 :
      (3 : ℝ) ∉ closure { r : ℝ | ∃ α : FockConfig, globalModRatio halfSeq α = r } := by
    intro hmem
    have hsub : { r : ℝ | ∃ α : FockConfig, globalModRatio halfSeq α = r } ⊆
        { y : ℝ | ∃ k : ℤ, y = (2 : ℝ) ^ k } := by
      rintro _ ⟨α, rfl⟩
      obtain ⟨k, hk⟩ := hhalf_pow α
      exact ⟨k, hk⟩
    exact two_zpow_gap_from_three.2.2 (closure_mono hsub hmem)
  exact ⟨⟨h23_bounds, h23_div, hrealise, hdense⟩,
    ⟨vacuumOverlapProd_const_tendsto_zero (by norm_num : (0 : ℝ) < 1 / 2), hhalf_pow, hhalf_not3⟩⟩

/--
**Proved:** Uniqueness of the golden-ratio self-similar Boltzmann switch and the discreteness of
its product state's ratio set:
1. `0 < phiInv < 1`, `phiInv * phi = 1`, and for all `lam > 0`,
   `localStateProb lam 0 = lam ↔ lam = phiInv` (`p₀ = φ⁻¹, p₁ = φ⁻²`);
2. `phiSeq` has `vacuumOverlapProd phiSeq → 0`, yet every `α : FockConfig` has
   `globalModRatio phiSeq α = phi ^ k` for some `k : ℤ`, with uniform gap `1 / 4 ≤ |phi ^ k - 2|`,
   so `2 ∉ closure { r | ∃ α, globalModRatio phiSeq α = r }`.

**Intuition:** `φ⁻¹` is the unique self-similar single-switch probability ratio, yet by itself
it generates only the discrete lattice `φ^ℤ`, the classical signature of Type `III_{φ⁻¹}`; dense
ratios need a second multiplicatively independent ratio.
-/
@[unconditional]
theorem golden_ratio_self_similar_switch_and_type_iii_control :
    (0 < phiInv ∧ phiInv < 1 ∧ phiInv * phi = 1 ∧
      (∀ lam : ℝ, 0 < lam → (localStateProb lam 0 = lam ↔ lam = phiInv))) ∧
    (Tendsto (vacuumOverlapProd phiSeq) atTop (nhds 0) ∧
      (∀ α : FockConfig, ∃ k : ℤ, globalModRatio phiSeq α = phi ^ k) ∧
      (∀ k : ℤ, (1 / 4 : ℝ) ≤ |phi ^ k - 2|) ∧
      (2 : ℝ) ∉ closure { r : ℝ | ∃ α : FockConfig, globalModRatio phiSeq α = r }) := by
  have hsq5_lo : (2.23 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq5_hi : Real.sqrt 5 < (2.24 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphiInv_pos : 0 < phiInv := by unfold phiInv; linarith
  have hphiInv_lt1 : phiInv < 1 := by unfold phiInv; linarith
  have hprod_one : phiInv * phi = 1 := by
    unfold phiInv phi; nlinarith [hsq5_sq]
  have hphi_pos : 0 < phi := by unfold phi; linarith
  have huniq : ∀ lam : ℝ, 0 < lam → (localStateProb lam 0 = lam ↔ lam = phiInv) := by
    intro lam hlam
    simp only [localStateProb, Matrix.cons_val_zero]
    constructor
    · intro h
      have hquad : lam ^ 2 + lam - 1 = 0 := by
        have hden : 1 + lam ≠ 0 := by linarith
        have := (div_eq_iff hden).mp h
        linarith
      have hfac : (lam - phiInv) * (lam + phi) = 0 := by
        unfold phiInv phi; nlinarith [hsq5_sq, hquad]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    · rintro rfl
      have hden : 1 + phiInv ≠ 0 := by linarith
      rw [div_eq_iff hden]
      unfold phiInv; nlinarith [hsq5_sq]
  have hphi_pow : ∀ α : FockConfig, ∃ k : ℤ, globalModRatio phiSeq α = phi ^ k := by
    intro α
    unfold globalModRatio phiSeq
    have hind : ∀ s : Finset ℕ, ∃ k : ℤ,
        ∏ i ∈ s, siteRatio phiInv (α i) = phi ^ k := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a s ha ih =>
        obtain ⟨k, hk⟩ := ih
        rw [Finset.prod_insert ha, hk]
        have hinv : phiInv⁻¹ = phi := by
          field_simp [ne_of_gt hphiInv_pos]; linarith [hprod_one]
        have hphiInv_eq : phiInv = phi⁻¹ := by
          field_simp [ne_of_gt hphi_pos]; linarith [hprod_one]
        have hstep : ∃ e : ℤ, siteRatio phiInv (α a) = phi ^ e := by
          generalize h : α a = x
          fin_cases x
          · exact ⟨0, by simp [siteRatio]⟩
          · exact ⟨0, by simp [siteRatio]⟩
          · exact ⟨1, by simp [siteRatio, hinv]⟩
          · exact ⟨-1, by simp [siteRatio, hphiInv_eq]⟩
        obtain ⟨e, he⟩ := hstep
        refine ⟨e + k, ?_⟩
        rw [he, zpow_add₀ (ne_of_gt hphi_pos)]
    exact hind α.support
  have hgap : ∀ k : ℤ, (1 / 4 : ℝ) ≤ |phi ^ k - 2| := by
    intro k
    have hphi_lo : (1.615 : ℝ) < phi := by unfold phi; linarith
    have hphi_hi : phi < (1.62 : ℝ) := by unfold phi; linarith
    by_cases hk0 : k ≤ 0
    · have hle : phi ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) hk0
      rw [abs_of_neg (by linarith)]; linarith
    · by_cases hk1 : k = 1
      · subst hk1; rw [zpow_one, abs_of_neg (by linarith)]; linarith
      · by_cases hk2 : k = 2
        · subst hk2
          have h2 : (2.6 : ℝ) < phi ^ (2 : ℤ) := by
            rw [zpow_two]; nlinarith
          rw [abs_of_nonneg (by linarith)]; linarith
        · have h3 : (4 : ℝ) ≤ phi ^ k :=
            calc (4 : ℝ) ≤ phi ^ (3 : ℤ) := by
                  rw [show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
                  nlinarith [sq_nonneg phi, hphi_lo]
              _ ≤ phi ^ k := zpow_le_zpow_right₀ (by linarith) (by omega)
          rw [abs_of_nonneg (by linarith)]; linarith
  have hnot2 : (2 : ℝ) ∉ closure { r : ℝ | ∃ α : FockConfig, globalModRatio phiSeq α = r } := by
    intro hmem
    rcases Metric.mem_closure_iff.mp hmem (1 / 8) (by norm_num) with ⟨_, ⟨α, rfl⟩, hy⟩
    obtain ⟨k, hk⟩ := hphi_pow α
    rw [Real.dist_eq, abs_sub_comm, hk] at hy
    linarith [hgap k]
  exact ⟨⟨hphiInv_pos, hphiInv_lt1, hprod_one, huniq⟩,
    ⟨vacuumOverlapProd_const_tendsto_zero hphiInv_pos, hphi_pow, hgap, hnot2⟩⟩

/-! ## Section 5: Master Headline Theorem -/

/--
**Proved:** Master unconditional headline combining the local `M₂(ℂ)` GNS switch, the completed
infinite restricted tensor product Hilbert space `HInf`, global modular group/conjugation/commutant
laws, the vacuum-overlap dichotomy, density of the two-prime product state's modular ratio set
versus the discrete single-prime control, and the golden-ratio self-similar switch control.

**Intuition:** Establishes the constructive Hilbert-space and modular-ratio backbone for infinite
coupled thermal switches, separate from the bicommutant factoriality theorem and the
state-independent classification.
-/
@[unconditional]
theorem araki_woods_type_iii1_tensor_factor_master :
    (∀ {lam : ℝ}, 0 < lam →
      (∀ a b : Fin 4, frobInner (localONB lam a) (localONB lam b) = if a = b then 1 else 0) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        frobInner (localVacuum lam) (A * localVacuum lam) = state (localStateProb lam) A) ∧
      (∀ (t : ℝ) (a : Fin 4),
        modFlow (localStateProb lam) t (localONB lam a) = sitePhase lam t a • localONB lam a)) ∧
    (∀ {lam : ℕ → ℝ}, (∀ k, 0 < lam k) →
      Infinite FockConfig ∧
      (∀ (S : Finset ℕ) (v w : ℕ → Matrix (Fin 2) (Fin 2) ℂ),
        inner ℂ (elemTensor lam S v) (elemTensor lam S w) =
          ∏ k ∈ S, frobInner (v k) (w k))) ∧
    (∀ {lam : ℕ → ℝ}, (∀ k, 0 < lam k) →
      (∀ (k j : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) (ψ : HInf),
        siteLeftOp lam k A (siteRightOp lam j B ψ) =
          siteRightOp lam j B (siteLeftOp lam k A ψ)) ∧
      (∀ (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : HInf),
        globalModJ (siteLeftOp lam k A (globalModJ ψ)) = siteRightOp lam k Aᴴ ψ)) ∧
    ((∀ N : ℕ, Real.exp (-2) ≤ vacuumOverlapProd lamSuper N) ∧
      Tendsto (vacuumOverlapProd lamCrit) atTop (nhds 0)) ∧
    (Tendsto (vacuumOverlapProd twoThreeSeq) atTop (nhds 0) ∧
      (∀ x : ℝ, 0 < x →
        x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio twoThreeSeq α = r }) ∧
      (3 : ℝ) ∉ closure { r : ℝ | ∃ α : FockConfig, globalModRatio halfSeq α = r }) ∧
    ((∀ lam : ℝ, 0 < lam → (localStateProb lam 0 = lam ↔ lam = phiInv)) ∧
      (2 : ℝ) ∉ closure { r : ℝ | ∃ α : FockConfig, globalModRatio phiSeq α = r }) :=
  ⟨fun hlam =>
      let h := local_gns_switch_orthonormal_eigenbasis hlam
      ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
    fun hlam =>
      let h := hinf_orthonormal_basis_and_infinite_dim hlam
      ⟨h.1, h.2.2.2⟩,
    fun hlam =>
      let h := global_modular_group_conjugation_and_commutant hlam
      ⟨h.2.2.1, h.2.2.2.1⟩,
    ⟨araki_woods_type_i_vs_non_type_i_dichotomy.2.2.1,
      araki_woods_type_i_vs_non_type_i_dichotomy.2.2.2⟩,
    ⟨araki_woods_two_prime_type_iii1_vs_single_prime_control.1.2.1,
      araki_woods_two_prime_type_iii1_vs_single_prime_control.1.2.2.2,
      araki_woods_two_prime_type_iii1_vs_single_prime_control.2.2.2⟩,
    ⟨golden_ratio_self_similar_switch_and_type_iii_control.1.2.2.2,
      golden_ratio_self_similar_switch_and_type_iii_control.2.2.2.2⟩⟩

end UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
