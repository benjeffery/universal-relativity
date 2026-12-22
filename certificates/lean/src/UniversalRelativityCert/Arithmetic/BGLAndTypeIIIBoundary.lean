import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Arithmetic.FiniteModularThermalTime

/-!
# Layers 2 & 3: One-Particle BGL Localisation & the Exact Type `III₁` Boundary

**Proved:** Unconditional (`𝒱 = ∅`) formalization of Layer 2 (one-particle BGL modular
localisation without von Neumann factors) and the three exact structural boundaries of Layer 3
(where infinite-dimensional Type `III₁` becomes strictly unavoidable):
1. **Layer 2 — One-particle BGL modular localisation (`bgl_tomita_and_standard_subspace`):**
   on `Fin 2 → ℂ` with boost group `boostOp lam t` (`0 < lam`), antiunitary involution `cptJ`,
   and Tomita operator `tomitaS lam = J Δ^{1/2}`, proves `J² = id`, antiunitarity, boost
   commutation, `S² = id`, conjugate-linearity, and that the fixed real subspace `inWedgeK lam`
   is separating (`K ∩ i K = {0}`), cyclic (`K + i K = ℂ²`), boost-invariant, and satisfies exact
   wedge Haag duality `inSympCompK lam φ ↔ inWedgeK lam (cptJ φ)`.
2. **Layer 3.1 — HSMI affine-scaling no-go in Type `I_n` & Type `II₁` vs. infinite-dim witness:**
   proves that no nonzero Hermitian matrix `P` in `M_n(ℂ)` (`hsmi_no_go_finite_matrix`) and no
   nonzero self-adjoint element `P` in ANY faithful-tracial complex algebra (`Type II₁`,
   `hsmi_no_go_tracial_algebra`) can satisfy either `[K, P] = c P` (`c ≠ 0`) or
   `V P V⁻¹ = r P` (`r² ≠ 1`); contrasted with the explicit infinite-dimensional momentum
   witness `P_inf f x = x f(x)`, `V_inf r f x = f(r x)` (`hsmi_exists_in_infinite_dim`).
3. **Layer 3.2 — Exact Bost–Connes `β_c = 1` partition-function threshold:**
   proves `∑_{n=1}^N n^(-β)` is unbounded for every `β ≤ 1` (ruling out any normalisable Type
   `I_∞` Gibbs state) and uniformly bounded by `(1 - 2^(1-β))⁻¹` for every `β > 1` via dyadic
   Cauchy condensation (`bostConnes_critical_threshold`).
4. **Layer 3.3 — CLPW / Takesaki crossed-product trace restoration (`Type III₁ ⋊ ℝ → Type II_∞`):**
   defines `crossedTrace p A B f g` using the shift-cancelling exponential weight `exp(-q)`,
   proves exact tracial symmetry `crossedTrace p A B f g = crossedTrace p B A g f` with zero
   extra hypotheses, and certifies non-triviality via the exact integral witness
   `crossedTrace ![1] 1 1 f f = 1 - exp(-1) ≠ 0` (`crossedTrace_tracial_and_nontrivial`).

**Intuition:** Pins down the exact boundary where finite-dimensional Type `I_n` and one-particle
BGL stop and infinite-dimensional Type `III₁` becomes mathematically forced: exact HSMI
translations `P ≥ 0`, the unbroken `β ≤ 1` arithmetic phase, and continuum horizon entropy.

* **Scope:** Covers the one-particle 2D BGL wedge, finite `M_n(ℂ)`, abstract faithful-tracial
  algebras, finite Dirichlet partial sums `∑_{n=1}^N n^(-β)`, and the modular crossed-product
  trace formula on `M_n(ℂ) × L¹(ℝ)`.
* **Verification status:** All theorems are unconditional (`𝒱 = ∅`) from `[propext,
  Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Arithmetic.BGLAndTypeIIIBoundary

open scoped BigOperators Matrix
open MeasureTheory

/-! ## Section 1 (Layer 2): One-Particle BGL Modular Localisation (`S = J Δ^{1/2}`) -/

/-- Standard Hermitian inner product `⟨ψ, φ⟩ = ψ₀* φ₀ + ψ₁* φ₁` on `Fin 2 → ℂ`. -/
def ip2 (ψ φ : Fin 2 → ℂ) : ℂ :=
  star (ψ 0) * φ 0 + star (ψ 1) * φ 1

/-- One-particle boost unitary `Δ^{it} ψ = (lam^{it} ψ₀, lam^{-it} ψ₁)` for `lam > 0`. -/
noncomputable def boostOp (lam t : ℝ) (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![Complex.exp ((t : ℂ) * Complex.I * ((Real.log lam : ℝ) : ℂ)) * ψ 0,
    Complex.exp (-(t : ℂ) * Complex.I * ((Real.log lam : ℝ) : ℂ)) * ψ 1]

/-- Antiunitary CPT reflection `J (ψ₀, ψ₁) = (ψ₁*, ψ₀*)`. -/
def cptJ (ψ : Fin 2 → ℂ) : Fin 2 → ℂ := ![star (ψ 1), star (ψ 0)]

/-- One-particle Tomita operator `S = J Δ^{1/2}` on `Fin 2 → ℂ`. -/
noncomputable def tomitaS (lam : ℝ) (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![((Real.sqrt lam)⁻¹ : ℝ) * star (ψ 1), (Real.sqrt lam : ℝ) * star (ψ 0)]

/-- Real BGL wedge subspace `K_W = {ψ : S ψ = ψ}`. -/
def inWedgeK (lam : ℝ) (ψ : Fin 2 → ℂ) : Prop := tomitaS lam ψ = ψ

/-- Symplectic complement `K_W' = {φ : ∀ ψ ∈ K_W, Im ⟨φ, ψ⟩ = 0}`. -/
def inSympCompK (lam : ℝ) (φ : Fin 2 → ℂ) : Prop :=
  ∀ ψ : Fin 2 → ℂ, inWedgeK lam ψ → (ip2 φ ψ).im = 0

private lemma tomitaS_add (lam : ℝ) (ψ₁ ψ₂ : Fin 2 → ℂ) :
    tomitaS lam (ψ₁ + ψ₂) = tomitaS lam ψ₁ + tomitaS lam ψ₂ := by
  ext i; fin_cases i <;> simp [tomitaS, star_add, mul_add]

private lemma tomitaS_sub (lam : ℝ) (ψ₁ ψ₂ : Fin 2 → ℂ) :
    tomitaS lam (ψ₁ - ψ₂) = tomitaS lam ψ₁ - tomitaS lam ψ₂ := by
  ext i; fin_cases i <;> simp [tomitaS, star_sub, mul_sub]

/-- **Proved:** Complete one-particle BGL wedge package on `Fin 2 → ℂ` for every `0 < lam`:
`J` is an antiunitary involution commuting with `boostOp lam t`; `S = J Δ^{1/2}` is an
antilinear involution; `K_W` is characterized by `ψ 1 = √lam · ψ 0*`, is separating and cyclic
(standard real subspace), is boost-invariant, and satisfies exact wedge Haag duality
`φ ∈ K_W' ↔ J φ ∈ K_W`.
**Intuition:** Relativistic local causality on a wedge requires only the one-particle pair
`(Δ^{it}, J)`, with zero interacting field algebras or Type `III₁` factors. -/
@[unconditional]
theorem bgl_tomita_and_standard_subspace (lam : ℝ) (hlam : 0 < lam) :
    (∀ ψ φ : Fin 2 → ℂ,
      cptJ (cptJ ψ) = ψ ∧
      ip2 (cptJ ψ) (cptJ φ) = star (ip2 ψ φ) ∧
      ∀ t : ℝ, cptJ (boostOp lam t ψ) = boostOp lam t (cptJ ψ)) ∧
    (∀ (c : ℂ) (ψ : Fin 2 → ℂ),
      tomitaS lam (tomitaS lam ψ) = ψ ∧
      tomitaS lam (c • ψ) = star c • tomitaS lam ψ) ∧
    (∀ ψ : Fin 2 → ℂ, inWedgeK lam ψ ↔ ψ 1 = (Real.sqrt lam : ℂ) * star (ψ 0)) ∧
    (∀ ψ : Fin 2 → ℂ, inWedgeK lam ψ → inWedgeK lam (Complex.I • ψ) → ψ = 0) ∧
    (∀ ψ : Fin 2 → ℂ, ∃ ψ₁ ψ₂ : Fin 2 → ℂ,
      inWedgeK lam ψ₁ ∧ inWedgeK lam ψ₂ ∧ ψ = ψ₁ + Complex.I • ψ₂) ∧
    (∀ (t : ℝ) (ψ : Fin 2 → ℂ), inWedgeK lam ψ → inWedgeK lam (boostOp lam t ψ)) ∧
    (∀ φ : Fin 2 → ℂ, inSympCompK lam φ ↔ inWedgeK lam (cptJ φ)) := by
  have hs_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hs_ne : (Real.sqrt lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
  have hJ : ∀ ψ φ : Fin 2 → ℂ,
      cptJ (cptJ ψ) = ψ ∧
      ip2 (cptJ ψ) (cptJ φ) = star (ip2 ψ φ) ∧
      ∀ t : ℝ, cptJ (boostOp lam t ψ) = boostOp lam t (cptJ ψ) := by
    intro ψ φ
    refine ⟨by ext i; fin_cases i <;> simp [cptJ],
      by simp [ip2, cptJ, star_add, star_mul']; ring,
      fun t => ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, cptJ, boostOp, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul',
        Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
        Complex.conj_I]
      ring_nf
    · simp only [Fin.mk_one, cptJ, boostOp, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul',
        Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
  have hS : ∀ (c : ℂ) (ψ : Fin 2 → ℂ),
      tomitaS lam (tomitaS lam ψ) = ψ ∧
      tomitaS lam (c • ψ) = star c • tomitaS lam ψ := by
    intro c ψ
    constructor
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, tomitaS, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul',
          Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_inv]
        field_simp [hs_ne]
      · simp only [Fin.mk_one, tomitaS, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul',
          Complex.star_def, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal, Complex.conj_conj]
        field_simp [hs_ne]
    · ext i
      fin_cases i <;> simp [tomitaS, star_mul'] <;> ring
  have hchar : ∀ ψ : Fin 2 → ℂ, inWedgeK lam ψ ↔ ψ 1 = (Real.sqrt lam : ℂ) * star (ψ 0) := by
    intro ψ
    unfold inWedgeK
    constructor
    · intro h
      have h1 := congrArg (fun v : Fin 2 → ℂ => v 1) h
      simpa [tomitaS] using h1.symm
    · intro h1
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, tomitaS, Matrix.cons_val_zero, h1, star_mul',
          Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_inv]
        field_simp [hs_ne]
      · simp [tomitaS, h1]
  have hsep : ∀ ψ : Fin 2 → ℂ, inWedgeK lam ψ → inWedgeK lam (Complex.I • ψ) → ψ = 0 := by
    intro ψ h1 h2
    have h1' := (hchar ψ).mp h1
    have h2' := (hchar (Complex.I • ψ)).mp h2
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I, h1'] at h2'
    have hneg : Complex.I * ((Real.sqrt lam : ℂ) * star (ψ 0)) =
        -(Complex.I * ((Real.sqrt lam : ℂ) * star (ψ 0))) := by
      calc Complex.I * ((Real.sqrt lam : ℂ) * star (ψ 0))
          = (Real.sqrt lam : ℂ) * (-Complex.I * star (ψ 0)) := by
            simpa [Complex.star_def] using h2'
        _ = -(Complex.I * ((Real.sqrt lam : ℂ) * star (ψ 0))) := by ring
    have hzero : Complex.I * ((Real.sqrt lam : ℂ) * star (ψ 0)) = 0 := by
      linear_combination hneg / 2
    have h0star : star (ψ 0) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero)).resolve_left hs_ne
    have h0 : ψ 0 = 0 := by simpa using congrArg star h0star
    have h10 : ψ 1 = 0 := by rw [h1', h0]; simp
    ext i; fin_cases i <;> simp [h0, h10]
  have hcyc : ∀ ψ : Fin 2 → ℂ, ∃ ψ₁ ψ₂ : Fin 2 → ℂ,
      inWedgeK lam ψ₁ ∧ inWedgeK lam ψ₂ ∧ ψ = ψ₁ + Complex.I • ψ₂ := by
    intro ψ
    let ψ₁ : Fin 2 → ℂ := (1 / 2 : ℂ) • (ψ + tomitaS lam ψ)
    let ψ₂ : Fin 2 → ℂ := (-(Complex.I / 2) : ℂ) • (ψ - tomitaS lam ψ)
    have hS1 : tomitaS lam ψ₁ = ψ₁ := by
      dsimp only [ψ₁]
      rw [(hS (1 / 2 : ℂ) (ψ + tomitaS lam ψ)).2]
      have hadd : tomitaS lam (ψ + tomitaS lam ψ) = tomitaS lam ψ + ψ := by
        rw [tomitaS_add, (hS 0 ψ).1]
      have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
      rw [hhalf, hadd, add_comm]
    have hS2 : tomitaS lam ψ₂ = ψ₂ := by
      dsimp only [ψ₂]
      rw [(hS (-(Complex.I / 2)) (ψ - tomitaS lam ψ)).2]
      have hsub : tomitaS lam (ψ - tomitaS lam ψ) = tomitaS lam ψ - ψ := by
        rw [tomitaS_sub, (hS 0 ψ).1]
      have hc : star (-(Complex.I / 2 : ℂ)) = Complex.I / 2 := by
        simp [Complex.conj_I]; ring
      rw [hc, hsub]
      ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    refine ⟨ψ₁, ψ₂, hS1, hS2, ?_⟩
    ext i
    dsimp only [ψ₁, ψ₂]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * (ψ i - tomitaS lam ψ i) * Complex.I_sq
  have hboost : ∀ (t : ℝ) (ψ : Fin 2 → ℂ), inWedgeK lam ψ → inWedgeK lam (boostOp lam t ψ) := by
    intro t ψ hψ
    rw [hchar] at hψ ⊢
    simp only [boostOp, Matrix.cons_val_zero, Matrix.cons_val_one, hψ, star_mul',
      Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  have hhaag : ∀ φ : Fin 2 → ℂ, inSympCompK lam φ ↔ inWedgeK lam (cptJ φ) := by
    intro φ
    have hJchar : inWedgeK lam (cptJ φ) ↔ star (φ 0) = (Real.sqrt lam : ℂ) * φ 1 := by
      rw [hchar]; simp [cptJ]
    rw [hJchar]
    let d : ℂ := star (φ 0) - (Real.sqrt lam : ℂ) * φ 1
    have hcalc : ∀ ψ : Fin 2 → ℂ, inWedgeK lam ψ →
        (ip2 φ ψ).im = (d * ψ 0).im := by
      intro ψ hψ
      rw [hchar] at hψ
      have hterm : ip2 φ ψ = star (φ 0) * ψ 0 + star (φ 1) * ((Real.sqrt lam : ℂ) * star (ψ 0)) := by
        simp [ip2, hψ]
      have hconj_eq :
          (star (φ 1) * ((Real.sqrt lam : ℂ) * star (ψ 0))).im =
            -(((Real.sqrt lam : ℂ) * φ 1) * ψ 0).im := by
        have hs : star (((Real.sqrt lam : ℂ) * φ 1) * ψ 0) =
            star (φ 1) * ((Real.sqrt lam : ℂ) * star (ψ 0)) := by
          simp [star_mul', Complex.conj_ofReal]; ring
        rw [← hs]
        exact Complex.conj_im _
      rw [hterm, Complex.add_im, hconj_eq]
      dsimp only [d]
      rw [sub_mul, Complex.sub_im]
      ring
    constructor
    · intro hsymp
      have hw1 : inWedgeK lam ![1, (Real.sqrt lam : ℂ)] := by rw [hchar]; simp
      have hwI : inWedgeK lam ![Complex.I, -(Real.sqrt lam : ℂ) * Complex.I] := by
        rw [hchar]; simp [Complex.conj_I]
      have h1 := hsymp _ hw1
      have h2 := hsymp _ hwI
      rw [hcalc _ hw1] at h1
      rw [hcalc _ hwI] at h2
      simp at h1 h2
      have hd0 : d = 0 := Complex.ext h2 h1
      linear_combination hd0
    · intro hrel ψ hψ
      rw [hcalc ψ hψ]
      have hd0 : d = 0 := sub_eq_zero.mpr hrel
      simp [hd0]
  exact ⟨hJ, hS, hchar, hsep, hcyc, hboost, hhaag⟩

/-! ## Section 2 (Layer 3.1): HSMI No-Go in Type `I_n` & Type `II₁` vs. Infinite Dimension -/

/-- **Proved:** No nonzero Hermitian matrix `P` in any finite matrix algebra `M_n(ℂ)` (Type `I_n`)
can satisfy either the infinitesimal HSMI bracket `K P - P K = c P` (`c ≠ 0`) or the finite
boost scaling `V P Vinv = r P` (`r : ℝ`, `r² ≠ 1`).
**Intuition:** Exact positive-energy translations from half-sided modular inclusions are
mathematically impossible in finite-dimensional Type `I_n`. -/
@[unconditional]
theorem hsmi_no_go_finite_matrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hH : Pᴴ = P) :
    (∀ (K : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), c ≠ 0 → K * P - P * K = c • P → P = 0) ∧
    (∀ (V Vinv : Matrix (Fin n) (Fin n) ℂ) (r : ℝ),
      V * Vinv = 1 → Vinv * V = 1 → r ^ 2 ≠ 1 → V * P * Vinv = (r : ℂ) • P → P = 0) := by
  have htr_zero : Matrix.trace (P * P) = 0 → P = 0 := by
    intro htr
    have hsum : ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (P i j) = 0 := by
      have hre := congrArg Complex.re htr
      have hcalc : (Matrix.trace (P * P)).re =
          ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (P i j) := by
        rw [Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hji : P j i = star (P i j) := by
          have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hH
          have hst : star (star (P j i)) = star (P i j) := congrArg star this
          simpa [Matrix.conjTranspose_apply] using hst
        rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rw [← hcalc, hre, Complex.zero_re]
    ext i j
    have hi : ∑ j : Fin n, Complex.normSq (P i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp hsum i (Finset.mem_univ i)
    have hij : Complex.normSq (P i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).mp hi j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  constructor
  · intro K c hc hbr
    have hsq : K * (P * P) - (P * P) * K = (2 * c) • (P * P) := by
      calc K * (P * P) - (P * P) * K
          = (K * P - P * K) * P + P * (K * P - P * K) := by noncomm_ring
        _ = (c • P) * P + P * (c • P) := by rw [hbr]
        _ = (2 * c) • (P * P) := by simp [two_mul, add_smul]
    have ht := congrArg Matrix.trace hsq
    rw [Matrix.trace_sub, Matrix.trace_mul_comm K (P * P), sub_self, Matrix.trace_smul,
      smul_eq_mul] at ht
    have htr0 : Matrix.trace (P * P) = 0 :=
      (mul_eq_zero.mp ht.symm).resolve_left (mul_ne_zero two_ne_zero hc)
    exact htr_zero htr0
  · intro V Vinv r hVVinv hVinvV hr2 hconj
    have hsq : V * (P * P) * Vinv = ((r ^ 2 : ℝ) : ℂ) • (P * P) := by
      calc V * (P * P) * Vinv
          = (V * P * Vinv) * (V * P * Vinv) := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vinv V, hVinvV, Matrix.one_mul]
        _ = ((r : ℂ) • P) * ((r : ℂ) • P) := by rw [hconj]
        _ = ((r ^ 2 : ℝ) : ℂ) • (P * P) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, sq]
    have ht := congrArg Matrix.trace hsq
    have hlhs : Matrix.trace (V * (P * P) * Vinv) = Matrix.trace (P * P) := by
      rw [Matrix.trace_mul_comm (V * (P * P)) Vinv, ← Matrix.mul_assoc, hVinvV, Matrix.one_mul]
    rw [hlhs, Matrix.trace_smul, smul_eq_mul] at ht
    have hfac : (((r ^ 2 - 1 : ℝ) : ℂ)) * Matrix.trace (P * P) = 0 := by
      push_cast at ht ⊢; linear_combination -ht
    have hne : ((r ^ 2 - 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr2)
    exact htr_zero ((mul_eq_zero.mp hfac).resolve_left hne)

/-- **Proved:** Abstract faithful-tracial (Type `II₁`) HSMI no-go: in ANY complex algebra `A`
with a tracial `ℂ`-linear functional `τ` (`τ (x * y) = τ (y * x)`) faithful on `P²`
(`τ (P * P) = 0 → P = 0`), both `[K, P] = c P` (`c ≠ 0`) and `V P Vinv = r P` (`r² ≠ 1`) force
`P = 0`.
**Intuition:** Rules out exact half-sided modular translations in every Type `II₁` factor too,
leaving Type `III₁` (infinite trace) unavoidable. -/
@[unconditional]
theorem hsmi_no_go_tracial_algebra {A : Type*} [Ring A] [Algebra ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (htr_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (P : A) (hfaith : τ (P * P) = 0 → P = 0) :
    (∀ (K : A) (c : ℂ), c ≠ 0 → K * P - P * K = c • P → P = 0) ∧
    (∀ (V Vinv : A) (r : ℝ),
      V * Vinv = 1 → Vinv * V = 1 → r ^ 2 ≠ 1 → V * P * Vinv = (r : ℂ) • P → P = 0) := by
  constructor
  · intro K c hc hbr
    have hsq : K * (P * P) - (P * P) * K = (2 * c) • (P * P) := by
      calc K * (P * P) - (P * P) * K
          = (K * P - P * K) * P + P * (K * P - P * K) := by noncomm_ring
        _ = (c • P) * P + P * (c • P) := by rw [hbr]
        _ = (2 * c) • (P * P) := by simp [two_mul, add_smul]
    have ht := congrArg τ hsq
    rw [map_sub, htr_comm K (P * P), sub_self, map_smul, smul_eq_mul] at ht
    exact hfaith ((mul_eq_zero.mp ht.symm).resolve_left (mul_ne_zero two_ne_zero hc))
  · intro V Vinv r _ hVinvV hr2 hconj
    have hsq : V * (P * P) * Vinv = ((r ^ 2 : ℝ) : ℂ) • (P * P) := by
      calc V * (P * P) * Vinv
          = (V * P * Vinv) * (V * P * Vinv) := by
            simp only [mul_assoc, ← mul_assoc Vinv V, hVinvV, one_mul]
        _ = ((r : ℂ) • P) * ((r : ℂ) • P) := by rw [hconj]
        _ = ((r ^ 2 : ℝ) : ℂ) • (P * P) := by
            simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
              ← Complex.ofReal_mul, sq]
    have ht := congrArg τ hsq
    have hlhs : τ (V * (P * P) * Vinv) = τ (P * P) := by
      rw [htr_comm (V * (P * P)) Vinv, ← mul_assoc, hVinvV, one_mul]
    rw [hlhs, map_smul, smul_eq_mul] at ht
    have hfac : (((r ^ 2 - 1 : ℝ) : ℂ)) * τ (P * P) = 0 := by
      push_cast at ht ⊢; linear_combination -ht
    exact hfaith ((mul_eq_zero.mp hfac).resolve_left
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr2)))

/-- **Proved:** Infinite-dimensional positive-momentum witness escaping the finite/tracial no-go:
on `ℝ → ℂ`, `P_inf f x = x * f x` and `V_inf r f x = f (r * x)` (`0 < r`) satisfy the exact
Weyl/HSMI scaling law `V_inf r (P_inf (V_inf r⁻¹ f)) = (r : ℂ) • P_inf f` with `P_inf ≠ 0`.
**Intuition:** Shows the scaling law is consistent once we leave finite-trace algebras. -/
@[unconditional]
theorem hsmi_exists_in_infinite_dim :
    let P_inf : (ℝ → ℂ) → (ℝ → ℂ) := fun f x => (x : ℂ) * f x
    let V_inf : ℝ → (ℝ → ℂ) → (ℝ → ℂ) := fun r f x => f (r * x)
    (∀ r : ℝ, 0 < r → ∀ f : ℝ → ℂ, V_inf r (P_inf (V_inf r⁻¹ f)) = (r : ℂ) • P_inf f) ∧
    (∃ f : ℝ → ℂ, P_inf f ≠ 0) := by
  dsimp only
  refine ⟨fun r hr f => ?_, ⟨fun _ => 1, fun h => ?_⟩⟩
  · ext x
    simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (ne_of_gt hr),
      Complex.ofReal_mul]
    ring
  · have h1 := congrFun h 1
    simp at h1

/-! ## Section 3 (Layer 3.2): Exact Bost–Connes `β_c = 1` Partition-Function Threshold -/

/-- **Proved:** Exact phase split of the Dirichlet partition function `∑_{n=1}^N n^(-β)`:
unbounded for every `β ≤ 1` (no normalisable Type `I_∞` Gibbs state exists), and uniformly
bounded above by `(1 - 2^(1 - β))⁻¹` for every `β > 1` (dyadic Cauchy condensation).
**Intuition:** Pinpoints the exact critical inverse temperature `β_c = 1` separating the
high-temperature Type `III₁` arithmetic regime from the low-temperature Type `I_∞` phase. -/
@[unconditional]
theorem bostConnes_critical_threshold :
    (∀ β : ℝ, β ≤ 1 → ∀ M : ℝ, ∃ N : ℕ, M < ∑ n ∈ Finset.Icc (1 : ℕ) N, (n : ℝ) ^ (-β)) ∧
    (∀ β : ℝ, 1 < β → ∀ N : ℕ,
      ∑ n ∈ Finset.Icc (1 : ℕ) N, (n : ℝ) ^ (-β) ≤ (1 - (2 : ℝ) ^ (1 - β))⁻¹) := by
  constructor
  · intro β hβ M
    have hharm := UniversalRelativityCert.Arithmetic.FiniteModularThermalTime.three_phase_harmonic_and_square_bounds.1
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * max M 0)
    refine ⟨2 ^ k, ?_⟩
    have hcomp : ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ k), (n : ℝ) ^ (-1 : ℝ) ≤
        ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ k), (n : ℝ) ^ (-β) :=
      Finset.sum_le_sum fun n hn => by
        rw [Finset.mem_Icc] at hn
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.1) (by linarith)
    have h1 : M ≤ max M 0 := le_max_left M 0
    linarith [hharm k]
  · intro β hβ N
    let q : ℝ := (2 : ℝ) ^ (1 - β)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hdyad : ∀ k : ℕ,
        ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (k + 1) - 1), (n : ℝ) ^ (-β) ≤
          ∑ j ∈ Finset.range (k + 1), q ^ j := by
      intro k
      induction k with
      | zero =>
        norm_num
      | succ k ih =>
        have hpos1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
        have hpos2 : 2 ^ (k + 1) ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ (k + 1) - 1))
            (Finset.Icc (2 ^ (k + 1) : ℕ) (2 ^ (k + 2) - 1)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [Finset.mem_Icc] at hx1 hx2; omega
        have hunion : Finset.Icc (1 : ℕ) (2 ^ (k + 2) - 1) =
            Finset.Icc (1 : ℕ) (2 ^ (k + 1) - 1) ∪
              Finset.Icc (2 ^ (k + 1) : ℕ) (2 ^ (k + 2) - 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        change ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (k + 2) - 1), (n : ℝ) ^ (-β) ≤
          ∑ j ∈ Finset.range ((k + 1) + 1), q ^ j
        rw [hunion, Finset.sum_union hdisj, Finset.sum_range_succ]
        have hblock :
            ∑ n ∈ Finset.Icc (2 ^ (k + 1) : ℕ) (2 ^ (k + 2) - 1), (n : ℝ) ^ (-β) ≤ q ^ (k + 1) := by
          have hcard : (Finset.Icc (2 ^ (k + 1) : ℕ) (2 ^ (k + 2) - 1)).card = 2 ^ (k + 1) := by
            rw [Nat.card_Icc, show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by rw [pow_succ]; ring]; omega
          have hle_each : ∀ n ∈ Finset.Icc (2 ^ (k + 1) : ℕ) (2 ^ (k + 2) - 1),
              (n : ℝ) ^ (-β) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) ^ (-β) := by
            intro n hn
            rw [Finset.mem_Icc] at hn
            have hp_pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
            exact Real.rpow_le_rpow_of_nonpos hp_pos (by exact_mod_cast hn.1) (by linarith)
          have hsum := Finset.sum_le_sum hle_each
          rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
          have heq : ((2 ^ (k + 1) : ℕ) : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (-β) = q ^ (k + 1) := by
            have h2pos : (0 : ℝ) < 2 := by norm_num
            have hc : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
            rw [hc]
            calc (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1)) ^ (-β)
                = ((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) *
                    (((2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ (-β)) := by
                  rw [Real.rpow_natCast]
              _ = (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 - β)) := by
                  rw [← Real.rpow_mul h2pos.le, ← Real.rpow_add h2pos]; congr 1; ring
              _ = ((2 : ℝ) ^ (1 - β)) ^ (k + 1) := by
                  rw [mul_comm, Real.rpow_mul h2pos.le, Real.rpow_natCast]
          linarith
        linarith
    have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, q ^ j ≤ (1 - q)⁻¹ := by
      intro m
      have h1 : (∑ j ∈ Finset.range m, q ^ j) * (1 - q) = 1 - q ^ m := by
        have := geom_sum_mul q m
        linarith
      have hlt : 1 - q ^ m ≤ 1 := by linarith [pow_nonneg hq_pos.le m]
      have hpos : 0 < 1 - q := by linarith
      rw [← one_div, le_div_iff₀ hpos]
      linarith
    have hsub : Finset.Icc (1 : ℕ) N ⊆ Finset.Icc (1 : ℕ) (2 ^ (N + 1) - 1) := by
      intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      have : N + 1 ≤ 2 ^ (N + 1) := le_of_lt (Nat.lt_two_pow_self)
      omega
    have hle1 : ∑ n ∈ Finset.Icc (1 : ℕ) N, (n : ℝ) ^ (-β) ≤
        ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (N + 1) - 1), (n : ℝ) ^ (-β) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
        Real.rpow_nonneg (Nat.cast_nonneg n) _
    exact (hle1.trans (hdyad N)).trans (hgeom (N + 1))

/-! ## Section 4 (Layer 3.3): CLPW / Takesaki Crossed-Product Trace (`Type III₁ ⋊ ℝ → II_∞`) -/

/-- Modular crossed-product trace pairing `τ( (A ⊗ f) (B ⊗ g) )` with exponential observer-clock
weight `exp(-q)` matching the Takesaki / CLPW `Type II_∞` trace construction. -/
noncomputable def crossedTrace {n : ℕ} (p : Fin n → ℝ)
    (A B : Matrix (Fin n) (Fin n) ℂ) (f g : ℝ → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, (p i : ℂ) * A i j * B j i *
    ∫ q : ℝ, ((Real.exp (-q) : ℝ) : ℂ) * f q * g (q - Real.log (p i) + Real.log (p j))

/-- **Proved:** Exact shift-cancellation identity, exact tracial symmetry
`crossedTrace p A B f g = crossedTrace p B A g f` for all `A, B, f, g`, and non-triviality
witness `crossedTrace ![1] 1 1 f f = 1 - exp(-1) ≠ 0` for `f = 1_{[0, 1]}`.
**Intuition:** Coupling a modular flow to an observer's clock variable `q` restores a genuine
nontrivial trace (Takesaki / CLPW `Type III₁ ⋊ ℝ ≅ Type II_∞`). -/
@[unconditional]
theorem crossedTrace_tracial_and_nontrivial :
    (∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 0 < p i) →
      (∀ (i j : Fin n) (q : ℝ),
        p i * Real.exp (-(q + (Real.log (p i) - Real.log (p j)))) = p j * Real.exp (-q)) ∧
      (∀ (A B : Matrix (Fin n) (Fin n) ℂ) (f g : ℝ → ℂ),
        crossedTrace p A B f g = crossedTrace p B A g f)) ∧
    (let f : ℝ → ℂ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℂ))
     crossedTrace ![1] 1 1 f f = ((1 - Real.exp (-1) : ℝ) : ℂ) ∧
     crossedTrace ![1] 1 1 f f ≠ 0) := by
  constructor
  · intro n p hp
    have hshift : ∀ (i j : Fin n) (q : ℝ),
        p i * Real.exp (-(q + (Real.log (p i) - Real.log (p j)))) = p j * Real.exp (-q) := by
      intro i j q
      have harg : -(q + (Real.log (p i) - Real.log (p j))) =
          Real.log (p j) - Real.log (p i) - q := by ring
      rw [harg, Real.exp_sub, Real.exp_sub, Real.exp_log (hp j), Real.exp_log (hp i), Real.exp_neg]
      field_simp [ne_of_gt (hp i), ne_of_gt (Real.exp_pos q)]
    refine ⟨hshift, fun A B f g => ?_⟩
    unfold crossedTrace
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    let c : ℝ := Real.log (p i) - Real.log (p j)
    let F₁ : ℝ → ℂ := fun q =>
      ((Real.exp (-q) : ℝ) : ℂ) * f q * g (q - Real.log (p i) + Real.log (p j))
    let F₂ : ℝ → ℂ := fun q =>
      ((Real.exp (-q) : ℝ) : ℂ) * g q * f (q - Real.log (p j) + Real.log (p i))
    have htrans : (∫ q : ℝ, F₁ (q + c)) = ∫ q : ℝ, F₁ q :=
      MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume) F₁ c
    have hpoint : ∀ q : ℝ, (p i : ℂ) * F₁ (q + c) = (p j : ℂ) * F₂ q := by
      intro q
      dsimp only [F₁, F₂]
      have h1 : q + c - Real.log (p i) + Real.log (p j) = q := by dsimp only [c]; ring
      have h2 : q + c = q - Real.log (p j) + Real.log (p i) := by dsimp only [c]; ring
      have hsc := congrArg (fun r : ℝ => (r : ℂ)) (hshift i j q)
      simp only [Complex.ofReal_mul] at hsc
      rw [h1]
      calc (p i : ℂ) * (((Real.exp (-(q + c)) : ℝ) : ℂ) * f (q + c) * g q)
          = ((p i : ℂ) * ((Real.exp (-(q + (Real.log (p i) - Real.log (p j)))) : ℝ) : ℂ)) *
              (g q * f (q + c)) := by dsimp only [c]; ring
        _ = (p j : ℂ) * (((Real.exp (-q) : ℝ) : ℂ) * g q *
              f (q - Real.log (p j) + Real.log (p i))) := by
              rw [hsc, h2]; ring
    have hfun_eq : (fun q : ℝ => (p i : ℂ) * F₁ (q + c)) = (fun q : ℝ => (p j : ℂ) * F₂ q) :=
      funext hpoint
    have hint_eq : (p i : ℂ) * (∫ q : ℝ, F₁ q) = (p j : ℂ) * (∫ q : ℝ, F₂ q) := by
      rw [← htrans, ← MeasureTheory.integral_const_mul, hfun_eq, MeasureTheory.integral_const_mul]
    change (p i : ℂ) * A i j * B j i * (∫ q : ℝ, F₁ q) =
      (p j : ℂ) * B j i * A i j * (∫ q : ℝ, F₂ q)
    generalize (∫ q : ℝ, F₁ q) = I₁ at hint_eq ⊢
    generalize (∫ q : ℝ, F₂ q) = I₂ at hint_eq ⊢
    linear_combination (A i j * B j i) * hint_eq
  · dsimp only
    have heq : crossedTrace ![1] 1 1
        (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℂ)))
        (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℂ))) =
        ((1 - Real.exp (-1) : ℝ) : ℂ) := by
      simp only [crossedTrace, Fin.sum_univ_one, Matrix.cons_val_zero, Complex.ofReal_one,
        Matrix.one_apply_eq, one_mul, Real.log_one, add_zero, sub_zero]
      have hfun : (fun q : ℝ => ((Real.exp (-q) : ℝ) : ℂ) *
          Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℂ)) q *
          Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℂ)) q) =
          fun q : ℝ => ((Set.indicator (Set.Icc (0 : ℝ) 1) (fun r => Real.exp (-r)) q : ℝ) : ℂ) := by
        ext q
        by_cases hq : q ∈ Set.Icc (0 : ℝ) 1 <;> simp [Set.indicator, hq]
      have hint : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) (fun r => Real.exp (-r)))
          MeasureTheory.volume :=
        ((Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc).integrable_indicator
          measurableSet_Icc
      rw [hfun]
      change ∫ q : ℝ, Complex.ofRealCLM (Set.indicator (Set.Icc (0 : ℝ) 1) (fun r => Real.exp (-r)) q) =
        Complex.ofRealCLM (1 - Real.exp (-1))
      rw [ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint]
      congr 1
      rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_congr_set
        MeasureTheory.Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun r : ℝ => -Real.exp (-r)) (Real.exp (-x)) x := by
        intro x _
        have h := (((hasDerivAt_id' x).fun_neg).exp).fun_neg
        convert h using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 1)]
      simp; ring
    have hne : ((1 - Real.exp (-1) : ℝ) : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    exact ⟨heq, heq.symm ▸ hne⟩

/-! ## Section 5: Headline Bundled Certificate -/

/-- **Proved:** Unconditional (`𝒱 = ∅`) headline certificate uniting Layer 2 (one-particle BGL
modular localisation) and all three exact Layer 3 Type `III₁` boundaries (HSMI no-go in Type
`I_n` / `II₁` vs. infinite-dim witness, Bost–Connes `β_c = 1` threshold, and CLPW crossed-product
tracial symmetry + non-triviality).
**Intuition:** Marks the exact dividing line between what holds in finite dimensions and the
three places where infinite-dimensional Type `III₁` factors become strictly unavoidable. -/
@[unconditional]
theorem bgl_and_type_iii_boundary_headline :
    (∀ lam : ℝ, 0 < lam →
      (∀ ψ : Fin 2 → ℂ, inWedgeK lam ψ → inWedgeK lam (Complex.I • ψ) → ψ = 0) ∧
      (∀ ψ : Fin 2 → ℂ, ∃ ψ₁ ψ₂ : Fin 2 → ℂ,
        inWedgeK lam ψ₁ ∧ inWedgeK lam ψ₂ ∧ ψ = ψ₁ + Complex.I • ψ₂) ∧
      (∀ (t : ℝ) (ψ : Fin 2 → ℂ), inWedgeK lam ψ → inWedgeK lam (boostOp lam t ψ)) ∧
      (∀ φ : Fin 2 → ℂ, inSympCompK lam φ ↔ inWedgeK lam (cptJ φ))) ∧
    (∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ), Pᴴ = P →
      (∀ (K : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), c ≠ 0 → K * P - P * K = c • P → P = 0) ∧
      (∀ (V Vinv : Matrix (Fin n) (Fin n) ℂ) (r : ℝ),
        V * Vinv = 1 → Vinv * V = 1 → r ^ 2 ≠ 1 → V * P * Vinv = (r : ℂ) • P → P = 0)) ∧
    ((∀ β : ℝ, β ≤ 1 → ∀ M : ℝ, ∃ N : ℕ, M < ∑ n ∈ Finset.Icc (1 : ℕ) N, (n : ℝ) ^ (-β)) ∧
      (∀ β : ℝ, 1 < β → ∀ N : ℕ,
        ∑ n ∈ Finset.Icc (1 : ℕ) N, (n : ℝ) ^ (-β) ≤ (1 - (2 : ℝ) ^ (1 - β))⁻¹)) ∧
    ((∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 0 < p i) →
        ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (f g : ℝ → ℂ),
          crossedTrace p A B f g = crossedTrace p B A g f) ∧
      crossedTrace ![1] 1 1
        (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℂ)))
        (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℂ))) ≠ 0) :=
  ⟨fun lam hlam =>
     ⟨(bgl_tomita_and_standard_subspace lam hlam).2.2.2.1,
      (bgl_tomita_and_standard_subspace lam hlam).2.2.2.2.1,
      (bgl_tomita_and_standard_subspace lam hlam).2.2.2.2.2.1,
      (bgl_tomita_and_standard_subspace lam hlam).2.2.2.2.2.2⟩,
   fun _ => hsmi_no_go_finite_matrix,
   bostConnes_critical_threshold,
   ⟨fun n p hp => (crossedTrace_tracial_and_nontrivial.1 n p hp).2,
    crossedTrace_tracial_and_nontrivial.2.2⟩⟩

end UniversalRelativityCert.Arithmetic.BGLAndTypeIIIBoundary
