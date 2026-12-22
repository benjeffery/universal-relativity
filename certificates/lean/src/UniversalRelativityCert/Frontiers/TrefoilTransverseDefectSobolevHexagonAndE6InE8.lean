import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
import UniversalRelativityCert.Lattices.OctonionsAndE8
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Trefoil Realisation, Transverse Defect Coordinates, Complementary Sobolev Hexagon, and `E₆ ⊕ A₂ ⊂ H₃₀`

**Proved:** Unconditional (`𝒱 = ∅`, `smooth: no`) standalone Lean 4.36.0 certificate establishing
four coupled algebraic and discrete-harmonic structures linking the Eisenstein hexagon, the
cuspidal trefoil map `w ↦ (w², w³)`, the complementary `gcd(k, 6) = 1` Sobolev sector, and the
index-3 sublattice `E₆ ⊕ A₂ ⊂ H₃₀ ≅ E₈`:
1. **Faithful trefoil realisation & six-step hexagon section (`trefoil_faithful_and_hexagon_section`):**
   `trefoilMap w := (w ^ 2, w ^ 3)` is injective on `ℂ \ {0}` with explicit left-inverse recovery
   `v / u = w`, whereas each projection separately loses information (`(-w) ^ 2 = w ^ 2` and
   `(ω w) ^ 3 = w ^ 3` for `w ≠ 0`). Unit-circle inputs map onto the unit `S³` after scaling by
   `1 / √2`. The six Eisenstein hexagon units `hexUnit k` map injectively onto the six pairs
   satisfying `u ^ 3 = 1 ∧ v ^ 2 = 1`, with step law `trefoilMap (lamP * w) = (ω * u, -v)`.
2. **Global transverse defect coordinates (`trefoil_transverse_defect_bijection_and_refinement`):**
   The exponent matrix `expMat = !![-1, 1; 3, -2]` has determinant `-1`. The rational monomial
   maps `toTauDelta (u, v) = (v / u, u³ / v²)` and `fromTauDelta (τ, δ) = (τ² δ, τ³ δ)` are exact
   mutual inverses on `(ℂ \ {0}) × (ℂ \ {0})`, cut out the trefoil locus by `δ = 1 ↔ u³ = v²`,
   and commute strictly with simultaneous degree-`n` refinement `(u, v) ↦ (u^n, v^n)`.
3. **Complementary Sobolev space `H_rel`, `Φ₆` identity, `A₂` Gram & critical `Ḣ^{1/2}` obstruction
   (`complementary_sobolev_phi6_a2_gram_and_critical_obstruction`):**
   On modes `k : ℤ` with `Int.gcd k 6 = 1`, `k % 6 ∈ {1, 5}` and `hexEig k := exp(i k π / 3)`
   lies on the unit circle and satisfies `Φ₆(hexEig k) = 0` (with negative controls at `k = 2, 3`).
   On any finite `S ⊆ {k | Int.gcd k 6 = 1}`, `rotHex` satisfies `Φ₆(rotHex) = 0`, preserves
   `sobInner S`, and yields real part `(1/2) ‖f‖²`; for conjugate-symmetric `S, f`, the imaginary
   part vanishes, producing the exact `A₂` Gram matrix `(‖f‖² / 2) • !![2, 1; 1, 2]`, matched by
   `rotMatA2 = !![0, -1; 1, 1]`. Finally, the harmonic-normalised `6ℤ`-mode sequence `critCoeff N`
   evaluates identically to `1` at every hexagon vertex `hexUnit k` while its `Ḣ^{1/2}` energy
   `12 π / harmN N` tends to `0` as `N → ∞`, obstructing bounded point evaluation at the critical
   exponent.
4. **Exact `E₆ ⊕ A₂ ⊂ H₃₀ ≅ E₈` decomposition & degree-30 monodromy
   (`e6_oplus_a2_inside_H30_and_degree30_prim`):**
   The `A₂` Cartan matrix `gramA2 = !![2, -1; -1, 2]` and the top-left `6 × 6` block `E6Gram` of
   `E8Gram` are symmetric, even, strictly positive definite, and have determinant `3`. The basis
   matrix `B_E6A2` formed by `e₀, …, e₅, e₇, -highestRootE8` embeds `E₆ ⊕ A₂` into `E₈` with
   determinant `±3` (exact index `3`), and `B_H30 := P * B_E6A2` transports this embedding into
   `H30`. The four coordinate fibres `inclFibre j` (`e_j, e_{j+4}`) each pull `H30` back to
   `gramA2`. The Seifert monodromy `M30 := -(V30Inv * V30ᵀ)` preserves `H30` and satisfies
   `M30 ^ 15 = -1`, `M30 ^ 30 = 1`, and `(M30 ^ 5) ^ 2 - M30 ^ 5 + 1 = 0`. Finally,
   `(hexUnit k) ^ 5 = star (hexUnit k)` and `{k < 30 | Nat.Coprime k 30} = {1,7,11,13,17,19,23,29}`
   has cardinality `8`.

**Intuition:** Viewing the cuspidal trefoil pair `(w², w³)` in unimodular `(τ, δ)` coordinates
separates the intrinsic circle parameter `τ` from the transverse defect `δ`, while the
complementary `gcd(k, 6) = 1` Fourier modes carry an isometric `Φ₆` rotation whose real Gram
matrix mirrors the `A₂` root geometry embedded at index `3` alongside `E₆` inside the degree-30
`E₈` pairing `H₃₀`.

* **Scope:** Certifies finite-mode algebraic/Fourier identities, complex monomial maps on
  `ℂ \ {0}`, explicit harmonic-series energy limits (with `smooth: no`), and exact integer lattice
  embeddings in `ℤ⁸`.
* **Verification status:** Every exported theorem is unconditional (`𝒱 = ∅`) from standard
  Lean kernel foundations. Physical interpretations of the trefoil defect, complementary Sobolev
  modes, critical blow-up, and `E₆ ⊕ A₂ ⊂ H₃₀` decomposition remain prospective and require
  derivation from the founder.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Frontiers.TrefoilTransverseDefectSobolevHexagonAndE6InE8

open scoped Matrix BigOperators
open UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
open UniversalRelativityCert.Lattices.OctonionsAndE8

/-! ## Private Arithmetic Helpers -/

private lemma omegaC_cube_h : omegaC ^ 3 = 1 := omegaC_identities.2.1
private lemma omegaC_ne_one_h : omegaC ≠ 1 := omegaC_identities.2.2.2.2.2.2.1
private lemma omegaC_ne_zero_h : omegaC ≠ 0 := fun h => by
  have := omegaC_cube_h; simp [h] at this
private lemma omegaC_sq_ne_zero_h : omegaC ^ 2 ≠ 0 := pow_ne_zero 2 omegaC_ne_zero_h
private lemma omegaC_pow_four_h : omegaC ^ 4 = omegaC := by
  calc omegaC ^ 4 = omegaC ^ 3 * omegaC := by ring
    _ = omegaC := by rw [omegaC_cube_h, one_mul]
private lemma omegaC_pow_six_h : omegaC ^ 6 = 1 := by
  calc omegaC ^ 6 = (omegaC ^ 3) ^ 2 := by ring
    _ = 1 := by rw [omegaC_cube_h]; ring
private lemma lamP_eq_neg_omegaC_sq : lamP = -omegaC ^ 2 := lamP_lamM_algebra.1
private lemma lamP_sq_eq_omegaC : lamP ^ 2 = omegaC := by
  rw [lamP_eq_neg_omegaC_sq]
  calc (-omegaC ^ 2) ^ 2 = omegaC ^ 4 := by ring
    _ = omegaC := omegaC_pow_four_h
private lemma lamP_cube_eq_neg_one : lamP ^ 3 = -1 := by
  rw [lamP_eq_neg_omegaC_sq]
  calc (-omegaC ^ 2) ^ 3 = -omegaC ^ 6 := by ring
    _ = -1 := by rw [omegaC_pow_six_h]

private lemma hexUnit_eq_lamP_pow (k : Fin 6) : hexUnit k = lamP ^ k.val := by
  fin_cases k
  · simp [hexUnit]
  · simp [hexUnit, lamP_eq_neg_omegaC_sq]
  · simp [hexUnit, lamP_sq_eq_omegaC]
  · simp [hexUnit, lamP_cube_eq_neg_one]
  · change omegaC ^ 2 = lamP ^ 4
    calc omegaC ^ 2 = -(lamP) := by rw [lamP_eq_neg_omegaC_sq]; ring
      _ = lamP ^ 3 * lamP := by rw [lamP_cube_eq_neg_one]; ring
      _ = lamP ^ 4 := by ring
  · change -omegaC = lamP ^ 5
    calc -omegaC = -1 * lamP ^ 2 := by rw [lamP_sq_eq_omegaC]; ring
      _ = lamP ^ 3 * lamP ^ 2 := by rw [lamP_cube_eq_neg_one]
      _ = lamP ^ 5 := by ring

private lemma hexUnit_star_eq (k : Fin 6) : star (hexUnit k) = hexUnit k ^ 5 := by
  have hst : (starRingEnd ℂ) omegaC = omegaC ^ 2 := omegaC_identities.2.2.2.2.1
  have hst2 : (starRingEnd ℂ) (omegaC ^ 2) = omegaC := omegaC_identities.2.2.2.2.2.1
  have h3 := omegaC_cube_h
  fin_cases k <;> dsimp [hexUnit]
  · simp
  · rw [map_neg, hst2]
    calc -omegaC = -(omegaC * omegaC ^ 9) := by
          rw [show omegaC ^ 9 = (omegaC ^ 3) ^ 3 by ring, h3]; norm_num
      _ = (-omegaC ^ 2) ^ 5 := by ring
  · rw [hst]
    calc omegaC ^ 2 = omegaC ^ 2 * omegaC ^ 3 := by rw [h3, mul_one]
      _ = omegaC ^ 5 := by ring
  · norm_num
  · rw [hst2]
    calc omegaC = omegaC * omegaC ^ 9 := by
          rw [show omegaC ^ 9 = (omegaC ^ 3) ^ 3 by ring, h3]; norm_num
      _ = (omegaC ^ 2) ^ 5 := by ring
  · rw [map_neg, hst]
    calc -omegaC ^ 2 = -(omegaC ^ 2 * omegaC ^ 3) := by rw [h3, mul_one]
      _ = (-omegaC) ^ 5 := by ring

private lemma lamP_star : star lamP = lamM := by
  apply Complex.ext <;> simp [lamP, lamM]

private lemma lamM_star : star lamM = lamP := by
  apply Complex.ext <;> simp [lamP, lamM]

private lemma lamP_norm_eq_one : ‖lamP‖ = 1 := by
  have h : Complex.normSq lamP = 1 := by
    rw [lamP_eq_neg_omegaC_sq, Complex.normSq_neg, map_pow, omegaC_identities.2.2.2.1, one_pow]
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  change Real.sqrt (lamP.re ^ 2 + lamP.im ^ 2) = 1
  have : lamP.re ^ 2 + lamP.im ^ 2 = Complex.normSq lamP := by
    simp [Complex.normSq_apply, pow_two]
  rw [this, h, Real.sqrt_one]

private lemma lamM_norm_eq_one : ‖lamM‖ = 1 := by
  rw [← lamP_star, norm_star, lamP_norm_eq_one]

/-! ## Part 1 — Faithful Trefoil Realisation & Six-Step Hexagon Section -/

/-- Cuspidal trefoil map `w ↦ (w², w³)` on `ℂ`. -/
def trefoilMap (w : ℂ) : ℂ × ℂ := (w ^ 2, w ^ 3)

/--
**Proved:** The trefoil map `trefoilMap w = (w², w³)` is injective on `ℂ \ {0}` with explicit
recovery `(trefoilMap w).2 / (trefoilMap w).1 = w`, while the individual components fail
injectivity (`(-w)² = w²` and `(ω w)³ = w³` with distinct inputs for `w ≠ 0`). For `‖w‖ = 1`,
`((1 / √2) w², (1 / √2) w³)` lies on the unit `3`-sphere `S³`. On the six hexagon units
`hexUnit k`, `trefoilMap (hexUnit k)` lies on `u³ = 1 ∧ v² = 1`, obeys the step law
`trefoilMap (lamP * w) = (ω * (trefoilMap w).1, -(trefoilMap w).2)`, and is injective on `Fin 6`.

**Intuition:** Neither the squaring nor the cubing readout alone separates points on `ℂˣ`, but
their coprime pair `(w², w³)` reconstructs `w` identically and embeds the Eisenstein hexagon as
six distinct points on the `(2, 3)` torus knot in `S³`.
-/
@[unconditional]
theorem trefoil_faithful_and_hexagon_section :
    (∀ w : ℂ, w ≠ 0 → (trefoilMap w).2 / (trefoilMap w).1 = w) ∧
    (∀ w₁ w₂ : ℂ, w₁ ≠ 0 → w₂ ≠ 0 → (trefoilMap w₁ = trefoilMap w₂ ↔ w₁ = w₂)) ∧
    (∀ w : ℂ, w ≠ 0 → (-w) ^ 2 = w ^ 2 ∧ -w ≠ w) ∧
    (∀ w : ℂ, w ≠ 0 → (omegaC * w) ^ 3 = w ^ 3 ∧ omegaC * w ≠ w) ∧
    (∀ w : ℂ, ‖w‖ = 1 →
      ‖(1 / (Real.sqrt 2 : ℂ)) * w ^ 2‖ ^ 2 + ‖(1 / (Real.sqrt 2 : ℂ)) * w ^ 3‖ ^ 2 = 1) ∧
    (∀ k : Fin 6, (trefoilMap (hexUnit k)).1 ^ 3 = 1 ∧ (trefoilMap (hexUnit k)).2 ^ 2 = 1) ∧
    (∀ w : ℂ, trefoilMap (lamP * w) = (omegaC * (trefoilMap w).1, -(trefoilMap w).2)) ∧
    Function.Injective (fun k : Fin 6 => trefoilMap (hexUnit k)) := by
  have hrec : ∀ w : ℂ, w ≠ 0 → (trefoilMap w).2 / (trefoilMap w).1 = w := fun w hw => by
    simp only [trefoilMap]
    have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
    field_simp [hw2]
  have hfaith : ∀ w₁ w₂ : ℂ, w₁ ≠ 0 → w₂ ≠ 0 →
      (trefoilMap w₁ = trefoilMap w₂ ↔ w₁ = w₂) := fun w₁ w₂ h1 h2 =>
    ⟨fun heq => by rw [← hrec w₁ h1, heq, hrec w₂ h2], fun h => by rw [h]⟩
  have hneg : ∀ w : ℂ, w ≠ 0 → (-w) ^ 2 = w ^ 2 ∧ -w ≠ w := fun w hw =>
    ⟨by ring, fun h => hw (by
      have h2w : (2 : ℂ) * w = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h2w).resolve_left (by norm_num))⟩
  have hcub : ∀ w : ℂ, w ≠ 0 → (omegaC * w) ^ 3 = w ^ 3 ∧ omegaC * w ≠ w := fun w hw =>
    ⟨by rw [mul_pow, omegaC_cube_h, one_mul],
     fun h => omegaC_ne_one_h (mul_right_cancel₀ hw (by simpa using h))⟩
  have hs3 : ∀ w : ℂ, ‖w‖ = 1 →
      ‖(1 / (Real.sqrt 2 : ℂ)) * w ^ 2‖ ^ 2 + ‖(1 / (Real.sqrt 2 : ℂ)) * w ^ 3‖ ^ 2 = 1 :=
    fun w hw => by
      have hs2 : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [norm_mul, norm_mul, norm_div, norm_one, hs2, norm_pow, norm_pow, hw]
      simp only [one_pow, mul_one, one_div, inv_pow, hsq]
      norm_num
  have hhex_eq : ∀ k : Fin 6,
      (trefoilMap (hexUnit k)).1 ^ 3 = 1 ∧ (trefoilMap (hexUnit k)).2 ^ 2 = 1 := fun k => by
    have h6 : hexUnit k ^ 6 = 1 := by
      rw [hexUnit_eq_lamP_pow]
      calc (lamP ^ k.val) ^ 6 = (lamP ^ 3) ^ (2 * k.val) := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ = ((-1 : ℂ) ^ 2) ^ k.val := by rw [lamP_cube_eq_neg_one, pow_mul]
        _ = 1 := by norm_num
    simp only [trefoilMap]
    exact ⟨by calc (hexUnit k ^ 2) ^ 3 = hexUnit k ^ 6 := by ring
                  _ = 1 := h6,
           by calc (hexUnit k ^ 3) ^ 2 = hexUnit k ^ 6 := by ring
                  _ = 1 := h6⟩
  have hstep : ∀ w : ℂ,
      trefoilMap (lamP * w) = (omegaC * (trefoilMap w).1, -(trefoilMap w).2) := fun w => by
    simp only [trefoilMap, mul_pow, lamP_sq_eq_omegaC, lamP_cube_eq_neg_one]
    exact Prod.ext (by ring) (by ring)
  have hinj_hex : Function.Injective (fun k : Fin 6 => trefoilMap (hexUnit k)) := by
    have hne0 : ∀ k : Fin 6, hexUnit k ≠ 0 := fun k => by
      have h6 : hexUnit k ^ 6 = 1 := by
        rw [hexUnit_eq_lamP_pow]
        calc (lamP ^ k.val) ^ 6 = (lamP ^ 3) ^ (2 * k.val) := by
              rw [← pow_mul, ← pow_mul]; congr 1; ring
          _ = ((-1 : ℂ) ^ 2) ^ k.val := by rw [lamP_cube_eq_neg_one, pow_mul]
          _ = 1 := by norm_num
      intro h; rw [h] at h6; norm_num at h6
    have hinj_u : Function.Injective hexUnit := by
      have hsq : omegaC ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := omegaC_identities.1
      have h1_im : (0 : ℝ) < Real.sqrt 3 / 2 := by
        linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [hexUnit] at hij <;> try rfl
      all_goals
        exfalso
        try rw [hsq] at hij
        have hre := congrArg Complex.re hij
        have him := congrArg Complex.im hij
        simp only [omegaC, Complex.neg_re, Complex.neg_im,
          Complex.one_re, Complex.one_im] at hre him
        linarith
    intro i j hij
    exact hinj_u ((hfaith (hexUnit i) (hexUnit j) (hne0 i) (hne0 j)).mp hij)
  exact ⟨hrec, hfaith, hneg, hcub, hs3, hhex_eq, hstep, hinj_hex⟩

/-! ## Part 2 — Global Transverse Comparison Defect Coordinates `(τ, δ)` -/

/-- Forward change of coordinates `(u, v) ↦ (τ, δ) = (v / u, u³ / v²)`. -/
noncomputable def toTauDelta (u v : ℂ) : ℂ × ℂ := (v / u, u ^ 3 / v ^ 2)

/-- Inverse change of coordinates `(τ, δ) ↦ (u, v) = (τ² δ, τ³ δ)`. -/
def fromTauDelta (τ δ : ℂ) : ℂ × ℂ := (τ ^ 2 * δ, τ ^ 3 * δ)

/-- Exponent matrix `!![-1, 1; 3, -2]` of `toTauDelta`. -/
def expMat : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 3, -2]

/--
**Proved:** The exponent matrix `expMat = !![-1, 1; 3, -2]` satisfies `expMat.det = -1`. The maps
`toTauDelta` and `fromTauDelta` are exact mutual inverses on `(ℂ \ {0}) × (ℂ \ {0})`. For
`v ≠ 0`, `(toTauDelta u v).2 = 1 ↔ u³ = v²`. For all `u v : ℂ` and all `n : ℕ`,
`toTauDelta (u^n) (v^n) = ((toTauDelta u v).1^n, (toTauDelta u v).2^n)`.

**Intuition:** Unimodularity of `expMat` turns the trefoil relation `u³ = v²` into the single global
coordinate slice `δ = 1`, while preserving degree-`n` refinement equivariantly.
-/
@[unconditional]
theorem trefoil_transverse_defect_bijection_and_refinement :
    expMat.det = -1 ∧
    (∀ u v : ℂ, u ≠ 0 → v ≠ 0 →
      fromTauDelta (toTauDelta u v).1 (toTauDelta u v).2 = (u, v)) ∧
    (∀ τ δ : ℂ, τ ≠ 0 → δ ≠ 0 →
      toTauDelta (fromTauDelta τ δ).1 (fromTauDelta τ δ).2 = (τ, δ)) ∧
    (∀ u v : ℂ, v ≠ 0 → ((toTauDelta u v).2 = 1 ↔ u ^ 3 = v ^ 2)) ∧
    (∀ (u v : ℂ) (n : ℕ),
      toTauDelta (u ^ n) (v ^ n) = ((toTauDelta u v).1 ^ n, (toTauDelta u v).2 ^ n)) := by
  refine ⟨by simp [expMat, Matrix.det_fin_two], ?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
    simp only [fromTauDelta, toTauDelta]
    apply Prod.ext <;> dsimp <;> field_simp [hu, hv2]
  · intro τ δ hτ hδ
    have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
    have hτ3 : τ ^ 3 ≠ 0 := pow_ne_zero 3 hτ
    simp only [fromTauDelta, toTauDelta]
    apply Prod.ext <;> dsimp <;> field_simp [hτ2, hτ3, hδ]
  · intro u v hv
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
    simp only [toTauDelta, div_eq_one_iff_eq hv2]
  · intro u v n
    simp only [toTauDelta, div_pow]
    apply Prod.ext
    · rfl
    · dsimp
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          show n * 3 = 3 * n by ring, show n * 2 = 2 * n by ring]

/-! ## Part 3 — Complementary Sobolev Space `H_rel`, `Φ₆`, `A₂` Gram & Critical Obstruction -/

/-- Sixth-root eigenvalue `exp(i k π / 3)` on Fourier mode `k : ℤ`. -/
noncomputable def hexEig (k : ℤ) : ℂ :=
  Complex.exp (Complex.I * (k : ℝ) * Real.pi / 3)

/-- Finite-mode homogeneous `Ḣ^{1/2}` Sobolev inner product
`2π ∑_{k ∈ S} |k| * star (f k) * g k`. -/
noncomputable def sobInner (S : Finset ℤ) (f g : ℤ → ℂ) : ℂ :=
  (2 * Real.pi : ℂ) * ∑ k ∈ S, ((Int.natAbs k : ℝ) : ℂ) * star (f k) * g k

/-- Mode-wise `6`-step rotation operator `(rotHex f) k := hexEig k * f k`. -/
noncomputable def rotHex (f : ℤ → ℂ) (k : ℤ) : ℂ := hexEig k * f k

/-- Integral `A₂` hexagon rotation matrix `!![0, -1; 1, 1]`. -/
def rotMatA2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 1]

/-- Harmonic sum `H_N = ∑_{m=1}^N 1/m`. -/
noncomputable def harmN (N : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / m

/-- Critical `Ḣ^{1/2}` witness Fourier coefficient on mode `6m`: `1 / (m H_N)`. -/
noncomputable def critCoeff (N m : ℕ) : ℂ := ((1 / ((m : ℝ) * harmN N) : ℝ) : ℂ)

private lemma hexEig_add_six (q r : ℤ) : hexEig (6 * q + r) = hexEig r := by
  simp only [hexEig]
  have hsplit : Complex.I * (((6 * q + r : ℤ) : ℝ)) * Real.pi / 3 =
      (q : ℂ) * (2 * Real.pi * Complex.I) + Complex.I * (r : ℝ) * Real.pi / 3 := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma hexEig_one : hexEig 1 = lamP := by
  simp only [hexEig]
  rw [show Complex.I * ((1 : ℤ) : ℝ) * (Real.pi : ℂ) / 3 =
      ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I]
  apply Complex.ext
  · simp [lamP, Real.cos_pi_div_three]
  · simp [lamP, Real.sin_pi_div_three]

private lemma hexEig_five : hexEig 5 = lamM := by
  simp only [hexEig]
  rw [show Complex.I * ((5 : ℤ) : ℝ) * (Real.pi : ℂ) / 3 =
      ((5 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I]
  have hcos : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
    have : 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have : 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_two_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin]
  apply Complex.ext
  · simp [lamM]
  · simp [lamM]

private lemma hexEig_neg (k : ℤ) : hexEig (-k) = star (hexEig k) := by
  simp only [hexEig]
  rw [show Complex.I * ((-k : ℤ) : ℝ) * (Real.pi : ℂ) / 3 =
      (((-(k : ℝ) * Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [show Complex.I * (k : ℝ) * (Real.pi : ℂ) / 3 =
      (((k : ℝ) * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  have : -(k : ℝ) * Real.pi / 3 = -((k : ℝ) * Real.pi / 3) := by ring
  rw [this, Real.cos_neg, Real.sin_neg]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im] <;> ring

private lemma hexEig_cases_of_coprime6 {k : ℤ} (hk : Int.gcd k 6 = 1) :
    (k % 6 = 1 ∨ k % 6 = 5) ∧ (hexEig k = lamP ∨ hexEig k = lamM) := by
  have hrem_nonneg : 0 ≤ k % 6 := Int.emod_nonneg k (by norm_num)
  have hrem_lt : k % 6 < 6 := Int.emod_lt_of_pos k (by norm_num)
  have hcases : k % 6 = 1 ∨ k % 6 = 5 := by
    by_contra h
    push Not at h
    have hr : k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 := by omega
    rcases hr with h0 | h2 | h3 | h4
    · have h2d : (2 : ℤ) ∣ k := by omega
      have h2g : 2 ∣ Int.gcd k 6 := by
        exact Int.dvd_gcd h2d (by decide : (2 : ℤ) ∣ 6)
      rw [hk] at h2g; norm_num at h2g
    · have h2d : (2 : ℤ) ∣ k := by omega
      have h2g : 2 ∣ Int.gcd k 6 := Int.dvd_gcd h2d (by decide : (2 : ℤ) ∣ 6)
      rw [hk] at h2g; norm_num at h2g
    · have h3d : (3 : ℤ) ∣ k := by omega
      have h3g : 3 ∣ Int.gcd k 6 := Int.dvd_gcd h3d (by decide : (3 : ℤ) ∣ 6)
      rw [hk] at h3g; norm_num at h3g
    · have h2d : (2 : ℤ) ∣ k := by omega
      have h2g : 2 ∣ Int.gcd k 6 := Int.dvd_gcd h2d (by decide : (2 : ℤ) ∣ 6)
      rw [hk] at h2g; norm_num at h2g
  refine ⟨hcases, ?_⟩
  have hdecomp : k = 6 * (k / 6) + k % 6 := by omega
  rcases hcases with h1 | h5
  · left; rw [hdecomp, h1, hexEig_add_six, hexEig_one]
  · right; rw [hdecomp, h5, hexEig_add_six, hexEig_five]

private lemma harmN_pos {N : ℕ} (hN : 1 ≤ N) : 0 < harmN N := by
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hnn : ∀ m ∈ Finset.Icc 1 N, (0 : ℝ) ≤ 1 / (m : ℝ) := fun m _ => by positivity
  calc (0 : ℝ) < 1 / ((1 : ℕ) : ℝ) := by norm_num
    _ ≤ harmN N := Finset.single_le_sum hnn hmem

private lemma harmN_mono {M N : ℕ} (hMN : M ≤ N) : harmN M ≤ harmN N := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc_right hMN
  · intro m _ _; positivity

private lemma harmN_dyadic_lower (j : ℕ) : 1 + (j : ℝ) / 2 ≤ harmN (2 ^ j) := by
  induction j with
  | zero => simp [harmN]
  | succ j ih =>
    have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hpow_lt : 2 ^ j ≤ 2 ^ (j + 1) := by
      have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
      omega
    have hunion : Finset.Icc 1 (2 ^ (j + 1)) =
        Finset.Icc 1 (2 ^ j) ∪ Finset.Icc (2 ^ j + 1) (2 ^ (j + 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ j)) (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    have htail : (1 : ℝ) / 2 ≤
        ∑ m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1)) : Finset ℕ), (1 : ℝ) / (m : ℝ) := by
      have hcard : (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1)) : Finset ℕ).card = 2 ^ j := by
        rw [Nat.card_Icc]
        have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
        omega
      have hle : ∀ m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1)) : Finset ℕ),
          (1 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (m : ℝ) := fun m hm => by
        simp only [Finset.mem_Icc] at hm
        apply one_div_le_one_div_of_le
        · exact_mod_cast (by omega : 0 < m)
        · exact_mod_cast hm.2
      calc (1 : ℝ) / 2
          = ((2 ^ j : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) := by
              have h2j : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
              push_cast; rw [pow_succ]; field_simp [h2j]
        _ = ∑ _m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1)) : Finset ℕ),
              (1 : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1)) : Finset ℕ), (1 : ℝ) / (m : ℝ) :=
              Finset.sum_le_sum hle
    have hsplit : harmN (2 ^ (j + 1)) =
        harmN (2 ^ j) +
          ∑ m ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1)) : Finset ℕ), (1 : ℝ) / (m : ℝ) := by
      simp only [harmN, hunion]; exact Finset.sum_union hdisj
    rw [hsplit]; push_cast; linarith

/--
**Proved:**
1. For every `k : ℤ` with `Int.gcd k 6 = 1`, `k % 6 ∈ {1, 5}`, `‖hexEig k‖ = 1`, and
   `(hexEig k)² - hexEig k + 1 = 0`, whereas `k = 2` and `k = 3` fail `λ² - λ + 1 = 0`.
2. For any finite `S : Finset ℤ` with `∀ k ∈ S, Int.gcd k 6 = 1`, `rotHex` satisfies
   `Φ₆(rotHex) = 0` on `S`, preserves `sobInner S`, and has real cross term
   `(sobInner S f (rotHex f)).re = (1/2) (sobInner S f f).re`. When `S` is symmetric and `f`
   is conjugate-symmetric (`f (-k) = star (f k)`), the imaginary part vanishes and the real `2 × 2`
   Gram matrix equals `((sobInner S f f).re / 2) • !![2, 1; 1, 2]`.
3. `rotMatA2 = !![0, -1; 1, 1]` satisfies `rotMatA2² - rotMatA2 + 1 = 0` and preserves
   `!![2, 1; 1, 2]`.
4. For every `N ≥ 1`, the `6ℤ`-supported sequence `critCoeff N` evaluates identically to `1` at
   all six hexagon vertices `k : Fin 6`, has exact `Ḣ^{1/2}` energy `12 π / harmN N`, and
   `12 π / harmN N → 0` as `N → ∞` (certified via the dyadic lower bound `1 + j/2 ≤ harmN (2^j)`).

**Intuition:** Modes coprime to `6` form an exact `Φ₆`-equivariant `A₂` hexagon representation in
`Ḣ^{1/2}`, while `6ℤ` modes vanish at no hexagon vertex yet can take value `1` on all six vertices
at arbitrarily small `Ḣ^{1/2}` energy, blocking point evaluation at the critical exponent `s = 1/2`.
-/
@[unconditional]
theorem complementary_sobolev_phi6_a2_gram_and_critical_obstruction :
    (∀ k : ℤ, Int.gcd k 6 = 1 →
      (k % 6 = 1 ∨ k % 6 = 5) ∧ ‖hexEig k‖ = 1 ∧ (hexEig k) ^ 2 - hexEig k + 1 = 0) ∧
    ((hexEig 2) ^ 2 - hexEig 2 + 1 ≠ 0 ∧ (hexEig 3) ^ 2 - hexEig 3 + 1 ≠ 0) ∧
    (∀ (S : Finset ℤ) (f g : ℤ → ℂ), (∀ k ∈ S, Int.gcd k 6 = 1) →
      (∀ k ∈ S, rotHex (rotHex f) k - rotHex f k + f k = 0) ∧
      sobInner S (rotHex f) (rotHex g) = sobInner S f g ∧
      (sobInner S f (rotHex f)).re = (1 / 2) * (sobInner S f f).re) ∧
    (∀ (S : Finset ℤ) (f : ℤ → ℂ), (∀ k ∈ S, Int.gcd k 6 = 1) →
      (∀ k ∈ S, -k ∈ S) → (∀ k ∈ S, f (-k) = star (f k)) →
      (sobInner S f (rotHex f)).im = 0 ∧
      !![(sobInner S f f).re, (sobInner S f (rotHex f)).re;
         (sobInner S (rotHex f) f).re, (sobInner S (rotHex f) (rotHex f)).re] =
        ((sobInner S f f).re / 2) • !![2, 1; 1, 2]) ∧
    (rotMatA2 ^ 2 - rotMatA2 + 1 = 0 ∧
      rotMatA2ᵀ * !![2, 1; 1, 2] * rotMatA2 = !![2, 1; 1, 2]) ∧
    (∀ N : ℕ, 1 ≤ N →
      (∀ k : Fin 6,
        ∑ m ∈ Finset.Icc 1 N,
          critCoeff N m * Complex.exp (Complex.I * (6 * (m : ℝ)) * (k : ℝ) * Real.pi / 3) = 1) ∧
      (2 * Real.pi) * ∑ m ∈ Finset.Icc 1 N, (6 * (m : ℝ)) * ‖critCoeff N m‖ ^ 2 =
        12 * Real.pi / harmN N) ∧
    (∀ j : ℕ, 1 + (j : ℝ) / 2 ≤ harmN (2 ^ j)) ∧
    Filter.Tendsto (fun N : ℕ => 12 * Real.pi / harmN N) Filter.atTop (nhds 0) := by
  have h1 : ∀ k : ℤ, Int.gcd k 6 = 1 →
      (k % 6 = 1 ∨ k % 6 = 5) ∧ ‖hexEig k‖ = 1 ∧ (hexEig k) ^ 2 - hexEig k + 1 = 0 := by
    intro k hk
    rcases hexEig_cases_of_coprime6 hk with ⟨hr, he⟩
    rcases he with hP | hM
    · exact ⟨hr, by rw [hP, lamP_norm_eq_one], by rw [hP]; exact lamP_lamM_algebra.2.2.1⟩
    · exact ⟨hr, by rw [hM, lamM_norm_eq_one], by rw [hM]; exact lamP_lamM_algebra.2.2.2.1⟩
  have hneg2 : (hexEig 2) ^ 2 - hexEig 2 + 1 ≠ 0 := by
    have h2 : hexEig 2 = omegaC := by
      simp only [hexEig]
      rw [show Complex.I * ((2 : ℤ) : ℝ) * (Real.pi : ℂ) / 3 =
          ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
      have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]
      have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.sin_pi_sub, Real.sin_pi_div_three]
      apply Complex.ext <;> simp [omegaC, hc, hs]
    rw [h2]; intro h
    rw [omegaC_identities.1] at h
    have := congrArg Complex.re h
    simp [omegaC] at this
  have hneg3 : (hexEig 3) ^ 2 - hexEig 3 + 1 ≠ 0 := by
    have h3 : hexEig 3 = -1 := by
      simp only [hexEig]
      rw [show Complex.I * ((3 : ℤ) : ℝ) * (Real.pi : ℂ) / 3 = (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
    rw [h3]; norm_num
  have hsob_gen : ∀ (S : Finset ℤ) (f g : ℤ → ℂ), (∀ k ∈ S, Int.gcd k 6 = 1) →
      (∀ k ∈ S, rotHex (rotHex f) k - rotHex f k + f k = 0) ∧
      sobInner S (rotHex f) (rotHex g) = sobInner S f g ∧
      (sobInner S f (rotHex f)).re = (1 / 2) * (sobInner S f f).re := by
    intro S f g hS
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      have hphi := (h1 k (hS k hk)).2.2
      simp only [rotHex]
      linear_combination hphi * f k
    · simp only [sobInner, rotHex]; congr 1
      apply Finset.sum_congr rfl; intro k hk
      have hst : star (hexEig k) * hexEig k = 1 := by
        rcases (hexEig_cases_of_coprime6 (hS k hk)).2 with hP | hM
        · rw [hP, lamP_star, mul_comm]; exact lamP_lamM_algebra.2.2.2.2.2.1
        · rw [hM, lamM_star]; exact lamP_lamM_algebra.2.2.2.2.2.1
      rw [star_mul]
      calc ((Int.natAbs k : ℝ) : ℂ) * (star (f k) * star (hexEig k)) * (hexEig k * g k)
          = ((Int.natAbs k : ℝ) : ℂ) * star (f k) * (star (hexEig k) * hexEig k) * g k := by ring
        _ = ((Int.natAbs k : ℝ) : ℂ) * star (f k) * g k := by rw [hst, mul_one]
    · have hre_eig : ∀ k ∈ S, (hexEig k).re = 1 / 2 := fun k hk => by
        rcases (hexEig_cases_of_coprime6 (hS k hk)).2 with hP | hM
        · simp [hP, lamP]
        · simp [hM, lamM]
      have hterm_re : ∀ k ∈ S,
          (((Int.natAbs k : ℝ) : ℂ) * star (f k) * (hexEig k * f k)).re =
            (1 / 2) * (((Int.natAbs k : ℝ) : ℂ) * star (f k) * f k).re := fun k hk => by
        have hnsq : star (f k) * f k = ((Complex.normSq (f k) : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        have hl : ((Int.natAbs k : ℝ) : ℂ) * star (f k) * (hexEig k * f k) =
            (((Int.natAbs k : ℝ) * Complex.normSq (f k) : ℝ) : ℂ) * hexEig k := by
          rw [show ((Int.natAbs k : ℝ) : ℂ) * star (f k) * (hexEig k * f k) =
            ((Int.natAbs k : ℝ) : ℂ) * (star (f k) * f k) * hexEig k by ring, hnsq]; push_cast; ring
        have hr : ((Int.natAbs k : ℝ) : ℂ) * star (f k) * f k =
            (((Int.natAbs k : ℝ) * Complex.normSq (f k) : ℝ) : ℂ) := by
          rw [mul_assoc, hnsq]; push_cast; ring
        rw [hl, hr, Complex.re_ofReal_mul, Complex.ofReal_re, hre_eig k hk]; ring
      have hmul_re : ∀ z : ℂ, ((2 * Real.pi : ℂ) * z).re = (2 * Real.pi) * z.re := fun z => by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul]
      simp only [sobInner, rotHex, hmul_re, Complex.re_sum]
      calc (2 * Real.pi) * ∑ k ∈ S,
              (((Int.natAbs k : ℝ) : ℂ) * star (f k) * (hexEig k * f k)).re
          = (2 * Real.pi) * ∑ k ∈ S,
              (1 / 2) * (((Int.natAbs k : ℝ) : ℂ) * star (f k) * f k).re := by
                congr 1; exact Finset.sum_congr rfl hterm_re
        _ = (1 / 2) * ((2 * Real.pi) * ∑ k ∈ S,
              (((Int.natAbs k : ℝ) : ℂ) * star (f k) * f k).re) := by
                rw [← Finset.mul_sum]; ring
  have hsym : ∀ (S : Finset ℤ) (f : ℤ → ℂ), (∀ k ∈ S, Int.gcd k 6 = 1) →
      (∀ k ∈ S, -k ∈ S) → (∀ k ∈ S, f (-k) = star (f k)) →
      (sobInner S f (rotHex f)).im = 0 ∧
      !![(sobInner S f f).re, (sobInner S f (rotHex f)).re;
         (sobInner S (rotHex f) f).re, (sobInner S (rotHex f) (rotHex f)).re] =
        ((sobInner S f f).re / 2) • !![2, 1; 1, 2] := by
    intro S f hS hSsym hfsym
    have hst2 : star (2 : ℂ) = 2 := by simp
    have hstpi : star (Real.pi : ℂ) = Real.pi := by rw [Complex.star_def, Complex.conj_ofReal]
    have hconj_self : star (sobInner S f (rotHex f)) = sobInner S f (rotHex f) := by
      simp only [sobInner, rotHex, star_mul', star_sum, hst2, hstpi]; congr 1
      refine Finset.sum_bij (fun k _ => -k) (fun k hk => hSsym k hk)
        (fun a _ b _ h => neg_injective h)
        (fun b hb => ⟨-b, hSsym b hb, neg_neg b⟩) ?_
      intro k hk
      rw [Int.natAbs_neg, hfsym k hk, hexEig_neg, star_star,
        show star ((Int.natAbs k : ℝ) : ℂ) = ((Int.natAbs k : ℝ) : ℂ) by
          rw [Complex.star_def, Complex.conj_ofReal]]
    have him0 : (sobInner S f (rotHex f)).im = 0 := by
      have h := congrArg Complex.im hconj_self
      simp only [Complex.star_def, Complex.conj_im] at h; linarith
    have hre1 : (sobInner S f (rotHex f)).re = (1 / 2) * (sobInner S f f).re :=
      (hsob_gen S f f hS).2.2
    have hre2 : (sobInner S (rotHex f) (rotHex f)).re = (sobInner S f f).re :=
      congrArg Complex.re (hsob_gen S f f hS).2.1
    have hre3 : (sobInner S (rotHex f) f).re = (1 / 2) * (sobInner S f f).re := by
      have hst : star (sobInner S f (rotHex f)) = sobInner S (rotHex f) f := by
        simp only [sobInner, rotHex, star_mul', star_sum, hst2, hstpi]; congr 1
        apply Finset.sum_congr rfl; intro k _
        rw [star_star,
          show star ((Int.natAbs k : ℝ) : ℂ) = ((Int.natAbs k : ℝ) : ℂ) by
            rw [Complex.star_def, Complex.conj_ofReal]]
        ring
      rw [← hst, show (star (sobInner S f (rotHex f))).re = (sobInner S f (rotHex f)).re by simp]
      exact hre1
    refine ⟨him0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hre1, hre2, hre3] <;> ring
  have hmat : rotMatA2 ^ 2 - rotMatA2 + 1 = 0 ∧
      rotMatA2ᵀ * !![2, 1; 1, 2] * rotMatA2 = !![2, 1; 1, 2] := by
    constructor
    · rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotMatA2]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotMatA2, Matrix.mul_apply, Fin.sum_univ_two]
  have hcrit : ∀ N : ℕ, 1 ≤ N →
      (∀ k : Fin 6,
        ∑ m ∈ Finset.Icc 1 N,
          critCoeff N m * Complex.exp (Complex.I * (6 * (m : ℝ)) * (k : ℝ) * Real.pi / 3) = 1) ∧
      (2 * Real.pi) * ∑ m ∈ Finset.Icc 1 N, (6 * (m : ℝ)) * ‖critCoeff N m‖ ^ 2 =
        12 * Real.pi / harmN N := by
    intro N hN
    have hHpos : 0 < harmN N := harmN_pos hN
    have hHne : harmN N ≠ 0 := ne_of_gt hHpos
    constructor
    · intro k
      have hexp1 : ∀ m : ℕ,
          Complex.exp (Complex.I * (6 * (m : ℝ)) * (k : ℝ) * Real.pi / 3) = 1 := fun m => by
        rw [show Complex.I * (6 * (m : ℝ)) * (k : ℝ) * (Real.pi : ℂ) / 3 =
          ((m * k.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_nat_mul_two_pi_mul_I (m * k.val)
      simp only [hexp1, mul_one, critCoeff]
      have hcast : ∑ m ∈ Finset.Icc 1 N, ((1 / ((m : ℝ) * harmN N) : ℝ) : ℂ) =
          ((∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) * harmN N) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]
      have hsum : ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) * harmN N) = 1 := by
        have hfac : ∀ m : ℕ, (1 : ℝ) / ((m : ℝ) * harmN N) = ((1 : ℝ) / (m : ℝ)) * (harmN N)⁻¹ :=
          fun m => by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, one_mul, one_mul]
        simp only [hfac, ← Finset.sum_mul]
        rw [← harmN, mul_inv_cancel₀ hHne]
      rw [hsum, Complex.ofReal_one]
    · have hterm : ∀ m ∈ Finset.Icc 1 N,
          (6 * (m : ℝ)) * ‖critCoeff N m‖ ^ 2 = (6 / harmN N ^ 2) * ((1 : ℝ) / (m : ℝ)) := by
        intro m hm
        have hmpos : (0 : ℝ) < (m : ℝ) := by
          exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : 0 < m)
        have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
        have hnn : (0 : ℝ) ≤ 1 / ((m : ℝ) * harmN N) := by positivity
        rw [critCoeff, Complex.norm_real, Real.norm_of_nonneg hnn]
        field_simp [hmne, hHne]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← harmN]
      field_simp [hHne]; ring
  have htend : Filter.Tendsto (fun N : ℕ => 12 * Real.pi / harmN N) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpi : 0 < Real.pi := Real.pi_pos
    obtain ⟨j, hj⟩ := exists_nat_gt (24 * Real.pi / ε)
    refine ⟨2 ^ j, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
    have hHN_ge : 1 + (j : ℝ) / 2 ≤ harmN N :=
      le_trans (harmN_dyadic_lower j) (harmN_mono hN)
    have hdenom_pos : 0 < 1 + (j : ℝ) / 2 := by positivity
    have hHN_pos : 0 < harmN N := lt_of_lt_of_le hdenom_pos hHN_ge
    have hval_nn : 0 ≤ 12 * Real.pi / harmN N := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]
    calc 12 * Real.pi / harmN N
        ≤ 12 * Real.pi / (1 + (j : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) hdenom_pos hHN_ge
      _ < ε := by
          rw [div_lt_iff₀ hdenom_pos]
          have h1' : 24 * Real.pi < (j : ℝ) * ε := (div_lt_iff₀ hε).mp hj
          linarith
  exact ⟨h1, ⟨hneg2, hneg3⟩, hsob_gen, hsym, hmat, hcrit, harmN_dyadic_lower, htend⟩

/-! ## Part 4 — Exact `E₆ ⊕ A₂ ⊂ H₃₀ ≅ E₈` Decomposition & Degree-30 Monodromy -/

/-- `A₂` Cartan / Gram matrix `!![2, -1; -1, 2]`. -/
def gramA2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- Top-left `6 × 6` Bourbaki `E₆` Cartan block inside `E8Gram`. -/
def E6Gram : Matrix (Fin 6) (Fin 6) ℤ := fun i j =>
  E8Gram i.castSucc.castSucc j.castSucc.castSucc

/-- Block-diagonal `8 × 8` Gram matrix `E₆ ⊕ A₂`. -/
def blockE6A2 : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  if hi : i.val < 6 then
    if hj : j.val < 6 then E6Gram ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
  else
    if hj : j.val < 6 then 0 else gramA2 ⟨i.val - 6, by omega⟩ ⟨j.val - 6, by omega⟩

/-- Highest root `θ = 2α₁ + 3α₂ + 4α₃ + 6α₄ + 5α₅ + 4α₆ + 3α₇ + 2α₈` of `E₈`. -/
def highestRootE8 : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

/-- Basis matrix embedding `E₆ ⊕ A₂` into `E₈` with columns `e₀, …, e₅, e₇, -highestRootE8`. -/
def B_E6A2 : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  if j.val < 6 then (if i.val = j.val then 1 else 0)
  else if j.val = 6 then (if i.val = 7 then 1 else 0)
  else -highestRootE8 i

/-- Transported basis matrix `B_H30 := P * B_E6A2` embedding `E₆ ⊕ A₂` into `H₃₀`. -/
def B_H30 : Matrix (Fin 8) (Fin 8) ℤ := P * B_E6A2

/-- Coordinate trefoil fibre inclusion with columns `e_j, e_{j+4}` for `j : Fin 4`. -/
def inclFibre (j : Fin 4) : Matrix (Fin 8) (Fin 2) ℤ := fun i c =>
  if c.val = 0 then (if i.val = j.val then 1 else 0)
  else (if i.val = j.val + 4 then 1 else 0)

/-- Degree-30 Seifert monodromy `M30 := -(V30Inv * V30ᵀ)`. -/
def M30 : Matrix (Fin 8) (Fin 8) ℤ := -(V30Inv * V30ᵀ)

private def isMatEq8 (A B : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j => decide (A i j = B i j)

private def isMatMulEq8 (A B C : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j =>
    decide (((((((A i 0 * B 0 j + A i 1 * B 1 j) + A i 2 * B 2 j) + A i 3 * B 3 j) +
      A i 4 * B 4 j) + A i 5 * B 5 j) + A i 6 * B 6 j) + A i 7 * B 7 j = C i j)

private def matMulEval8 (A B : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  ((((((A i 0 * B 0 j + A i 1 * B 1 j) + A i 2 * B 2 j) + A i 3 * B 3 j) +
    A i 4 * B 4 j) + A i 5 * B 5 j) + A i 6 * B 6 j) + A i 7 * B 7 j

private lemma eq8_of_bool {A B : Matrix (Fin 8) (Fin 8) ℤ} (h : isMatEq8 A B = true) : A = B := by
  ext i j
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

private lemma mul_eq8_of_bool {A B C : Matrix (Fin 8) (Fin 8) ℤ} (h : isMatMulEq8 A B C = true) :
    A * B = C := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_eight]
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

private lemma mat_mul_eq_eval8 (A B : Matrix (Fin 8) (Fin 8) ℤ) : A * B = matMulEval8 A B := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_eight]; rfl

private lemma E6Gram_quad_eq (x : Fin 6 → ℤ) :
    x ⬝ᵥ E6Gram.mulVec x =
      2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2
        - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six,
    show E6Gram 0 0 = 2 from rfl, show E6Gram 0 1 = 0 from rfl, show E6Gram 0 2 = -1 from rfl,
    show E6Gram 0 3 = 0 from rfl, show E6Gram 0 4 = 0 from rfl, show E6Gram 0 5 = 0 from rfl,
    show E6Gram 1 0 = 0 from rfl, show E6Gram 1 1 = 2 from rfl, show E6Gram 1 2 = 0 from rfl,
    show E6Gram 1 3 = -1 from rfl, show E6Gram 1 4 = 0 from rfl, show E6Gram 1 5 = 0 from rfl,
    show E6Gram 2 0 = -1 from rfl, show E6Gram 2 1 = 0 from rfl, show E6Gram 2 2 = 2 from rfl,
    show E6Gram 2 3 = -1 from rfl, show E6Gram 2 4 = 0 from rfl, show E6Gram 2 5 = 0 from rfl,
    show E6Gram 3 0 = 0 from rfl, show E6Gram 3 1 = -1 from rfl, show E6Gram 3 2 = -1 from rfl,
    show E6Gram 3 3 = 2 from rfl, show E6Gram 3 4 = -1 from rfl, show E6Gram 3 5 = 0 from rfl,
    show E6Gram 4 0 = 0 from rfl, show E6Gram 4 1 = 0 from rfl, show E6Gram 4 2 = 0 from rfl,
    show E6Gram 4 3 = -1 from rfl, show E6Gram 4 4 = 2 from rfl, show E6Gram 4 5 = -1 from rfl,
    show E6Gram 5 0 = 0 from rfl, show E6Gram 5 1 = 0 from rfl, show E6Gram 5 2 = 0 from rfl,
    show E6Gram 5 3 = 0 from rfl, show E6Gram 5 4 = -1 from rfl, show E6Gram 5 5 = 2 from rfl]
  ring

private lemma E6Gram_quad_sos (x : Fin 6 → ℚ) :
    2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2
        - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5) =
      2 * (x 0 - x 2 / 2) ^ 2 + 2 * (x 1 - x 3 / 2) ^ 2 +
      (3 / 2) * (x 2 - 2 * x 3 / 3) ^ 2 + (5 / 6) * (x 3 - 6 * x 4 / 5) ^ 2 +
      (4 / 5) * (x 4 - 5 * x 5 / 4) ^ 2 + (3 / 4) * (x 5) ^ 2 := by ring

private lemma E6Gram_det_three : E6Gram.det = 3 := by
  let L6 : Matrix (Fin 6) (Fin 6) ℤ :=
    ![![60, 0, 0, 0, 0, 0], ![0, 60, 0, 0, 0, 0],
      ![-30, 0, 60, 0, 0, 0], ![0, -30, -40, 60, 0, 0],
      ![0, 0, 0, -72, 60, 0], ![0, 0, 0, 0, -75, 60]]
  let D6 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.diagonal ![120, 120, 90, 50, 48, 45]
  have hL6 : L6.det = 60 ^ 6 := by
    rw [Matrix.det_of_isLowerTriangular (M := L6)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hD6 : D6.det = 3 * 60 ^ 6 := by simp [D6, Matrix.det_diagonal]; decide
  have hfac : L6 * D6 * L6ᵀ = (60 ^ 3 : ℤ) • E6Gram := by
    ext i j; revert i j; decide
  have hdet_eq : (60 ^ 6 * (3 * 60 ^ 6) * 60 ^ 6 : ℤ) = (60 ^ 3) ^ 6 * E6Gram.det := by
    have h := congrArg Matrix.det hfac
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL6, hD6,
      Matrix.det_smul, Fintype.card_fin] at h
    exact h
  omega

private lemma blockE6A2_det_nine : blockE6A2.det = 9 := by
  let L8 : Matrix (Fin 8) (Fin 8) ℤ :=
    ![![60, 0, 0, 0, 0, 0, 0, 0], ![0, 60, 0, 0, 0, 0, 0, 0],
      ![-30, 0, 60, 0, 0, 0, 0, 0], ![0, -30, -40, 60, 0, 0, 0, 0],
      ![0, 0, 0, -72, 60, 0, 0, 0], ![0, 0, 0, 0, -75, 60, 0, 0],
      ![0, 0, 0, 0, 0, 0, 60, 0], ![0, 0, 0, 0, 0, 0, -30, 60]]
  let D8 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.diagonal ![120, 120, 90, 50, 48, 45, 120, 90]
  have hL8 : L8.det = 60 ^ 8 := by
    rw [Matrix.det_of_isLowerTriangular (M := L8)
      (fun i j hij => of_decide_eq_true (by revert i j hij; decide))]; decide
  have hD8 : D8.det = 9 * 60 ^ 8 := by simp [D8, Matrix.det_diagonal]; decide
  have hfac : L8 * D8 * L8ᵀ = (60 ^ 3 : ℤ) • blockE6A2 := by
    rw [mat_mul_eq_eval8 L8 D8]; exact mul_eq8_of_bool (by decide)
  have hdet_eq : (60 ^ 8 * (9 * 60 ^ 8) * 60 ^ 8 : ℤ) = (60 ^ 3) ^ 8 * blockE6A2.det := by
    have h := congrArg Matrix.det hfac
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL8, hD8,
      Matrix.det_smul, Fintype.card_fin] at h
    exact h
  omega

/--
**Proved:**
1. `gramA2 = !![2, -1; -1, 2]` and `E6Gram` (the top-left `6 × 6` block of `E8Gram`) are
   symmetric, even on `ℤ²` / `ℤ⁶`, strictly positive definite, and have determinant `3`.
2. `B_E6A2` (columns `e₀, …, e₅, e₇, -highestRootE8`) satisfies
   `B_E6A2ᵀ * E8Gram * B_E6A2 = blockE6A2` with `B_E6A2.det = ±3` (index `3` sublattice);
   transporting via `P` gives `B_H30 := P * B_E6A2` with `B_H30ᵀ * H30 * B_H30 = blockE6A2` and
   `B_H30.det = ±3`.
3. For every `j : Fin 4`, `(inclFibre j)ᵀ * H30 * inclFibre j = gramA2`.
4. The Seifert monodromy `M30 = -(V30Inv * V30ᵀ)` satisfies `M30ᵀ * H30 * M30 = H30`,
   `M30 ^ 15 = -1`, `M30 ^ 30 = 1`, and `(M30 ^ 5) ^ 2 - M30 ^ 5 + 1 = 0`.
5. For every `k : Fin 6`, `(hexUnit k) ^ 5 = star (hexUnit k)`, and the primitive residue set
   `((Finset.range 30).filter (fun k => Nat.Coprime k 30)) = {1, 7, 11, 13, 17, 19, 23, 29}` has
   cardinality `8`.

**Intuition:** The degree-30 pairing `H₃₀ ≅ E₈` simultaneously contains four coordinate `A₂`
trefoil fibres, an index-3 orthogonal splitting `E₆ ⊕ A₂`, and a global order-30 isometry whose
fifth power satisfies the sixth cyclotomic relation `Φ₆ = 0` on the whole lattice.
-/
@[unconditional]
theorem e6_oplus_a2_inside_H30_and_degree30_prim :
    (gramA2.IsSymm ∧ gramA2.det = 3 ∧
      (∀ x : Fin 2 → ℤ, Even (x ⬝ᵥ gramA2.mulVec x)) ∧
      (∀ x : Fin 2 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ gramA2.mulVec x)) ∧
    (E6Gram.IsSymm ∧ E6Gram.det = 3 ∧
      (∀ x : Fin 6 → ℤ, Even (x ⬝ᵥ E6Gram.mulVec x)) ∧
      (∀ x : Fin 6 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ E6Gram.mulVec x)) ∧
    (B_E6A2ᵀ * E8Gram * B_E6A2 = blockE6A2 ∧ (B_E6A2.det = 3 ∨ B_E6A2.det = -3)) ∧
    (B_H30ᵀ * H30 * B_H30 = blockE6A2 ∧ (B_H30.det = 3 ∨ B_H30.det = -3)) ∧
    (∀ j : Fin 4, (inclFibre j)ᵀ * H30 * inclFibre j = gramA2) ∧
    (M30ᵀ * H30 * M30 = H30 ∧ M30 ^ 15 = -1 ∧ M30 ^ 30 = 1 ∧
      (M30 ^ 5) ^ 2 - M30 ^ 5 + 1 = 0) ∧
    (∀ k : Fin 6, (hexUnit k) ^ 5 = star (hexUnit k)) ∧
    ((Finset.range 30).filter (fun k => Nat.Coprime k 30) = {1, 7, 11, 13, 17, 19, 23, 29} ∧
      ((Finset.range 30).filter (fun k => Nat.Coprime k 30)).card = 8) := by
  have hA2_quad : ∀ x : Fin 2 → ℤ,
      x ⬝ᵥ gramA2.mulVec x = 2 * (x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2) := fun x => by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, gramA2,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring
  have hA2 : gramA2.IsSymm ∧ gramA2.det = 3 ∧
      (∀ x : Fin 2 → ℤ, Even (x ⬝ᵥ gramA2.mulVec x)) ∧
      (∀ x : Fin 2 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ gramA2.mulVec x) := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [gramA2],
      by simp [gramA2, Matrix.det_fin_two],
      fun x => by rw [hA2_quad]; exact even_two_mul _,
      fun x hx => by
        rw [hA2_quad]
        have hpos : 0 < (2 * x 0 - x 1) ^ 2 + 3 * x 1 ^ 2 := by
          by_contra h
          push Not at h
          have s1 := sq_nonneg (2 * x 0 - x 1)
          have s2 := sq_nonneg (x 1)
          have h1 : x 1 = 0 := by nlinarith
          have h0 : x 0 = 0 := by nlinarith
          exact hx (funext fun i => by fin_cases i <;> assumption)
        nlinarith⟩
  have hE6_pd : ∀ x : Fin 6 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ E6Gram.mulVec x := fun x hx => by
    let xq : Fin 6 → ℚ := fun i => (x i : ℚ)
    let S : ℚ := 2 * (xq 0 - xq 2 / 2) ^ 2 + 2 * (xq 1 - xq 3 / 2) ^ 2 +
      (3 / 2) * (xq 2 - 2 * xq 3 / 3) ^ 2 + (5 / 6) * (xq 3 - 6 * xq 4 / 5) ^ 2 +
      (4 / 5) * (xq 4 - 5 * xq 5 / 4) ^ 2 + (3 / 4) * (xq 5) ^ 2
    have hcast : ((x ⬝ᵥ E6Gram.mulVec x : ℤ) : ℚ) = S := by
      rw [E6Gram_quad_eq]; push_cast; exact E6Gram_quad_sos xq
    have hnn : 0 ≤ S := by dsimp only [S]; positivity
    have hne : S ≠ 0 := fun hz => by
      have s0 := sq_nonneg (xq 0 - xq 2 / 2)
      have s1 := sq_nonneg (xq 1 - xq 3 / 2)
      have s2 := sq_nonneg (xq 2 - 2 * xq 3 / 3)
      have s3 := sq_nonneg (xq 3 - 6 * xq 4 / 5)
      have s4 := sq_nonneg (xq 4 - 5 * xq 5 / 4)
      have s5 := sq_nonneg (xq 5)
      have z5 : xq 5 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by dsimp only [S] at hz; linarith)
      have z4 : xq 4 = 0 := by
        have := eq_zero_of_pow_eq_zero (n := 2) (by dsimp only [S] at hz; linarith : (xq 4 - 5 * xq 5 / 4) ^ 2 = 0)
        linarith
      have z3 : xq 3 = 0 := by
        have := eq_zero_of_pow_eq_zero (n := 2) (by dsimp only [S] at hz; linarith : (xq 3 - 6 * xq 4 / 5) ^ 2 = 0)
        linarith
      have z2 : xq 2 = 0 := by
        have := eq_zero_of_pow_eq_zero (n := 2) (by dsimp only [S] at hz; linarith : (xq 2 - 2 * xq 3 / 3) ^ 2 = 0)
        linarith
      have z1 : xq 1 = 0 := by
        have := eq_zero_of_pow_eq_zero (n := 2) (by dsimp only [S] at hz; linarith : (xq 1 - xq 3 / 2) ^ 2 = 0)
        linarith
      have z0 : xq 0 = 0 := by
        have := eq_zero_of_pow_eq_zero (n := 2) (by dsimp only [S] at hz; linarith : (xq 0 - xq 2 / 2) ^ 2 = 0)
        linarith
      exact hx (funext fun i => by fin_cases i <;> exact Int.cast_eq_zero.mp (by assumption))
    exact_mod_cast (by rw [hcast]; exact lt_of_le_of_ne hnn hne.symm :
      (0 : ℚ) < ((x ⬝ᵥ E6Gram.mulVec x : ℤ) : ℚ))
  have hE6 : E6Gram.IsSymm ∧ E6Gram.det = 3 ∧
      (∀ x : Fin 6 → ℤ, Even (x ⬝ᵥ E6Gram.mulVec x)) ∧
      (∀ x : Fin 6 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ E6Gram.mulVec x) :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, E6Gram_det_three,
      fun x => by rw [E6Gram_quad_eq]; exact even_two_mul _, hE6_pd⟩
  have hBE8 : B_E6A2ᵀ * E8Gram * B_E6A2 = blockE6A2 := by
    rw [mat_mul_eq_eval8 B_E6A2ᵀ E8Gram]; exact mul_eq8_of_bool (by decide)
  have hBE8_det : B_E6A2.det = 3 ∨ B_E6A2.det = -3 := by
    have h := congrArg Matrix.det hBE8
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      E8Gram_properties.2.2.1, blockE6A2_det_nine, mul_one] at h
    have hsq : B_E6A2.det ^ 2 = 3 ^ 2 := by linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hH30_iso : Pᵀ * H30 * P = E8Gram := H30_isometric_to_E8.2.2.2.1
  have hP_det : P.det = 1 ∨ P.det = -1 := H30_isometric_to_E8.2.2.1
  have hBH30 : B_H30ᵀ * H30 * B_H30 = blockE6A2 := by
    calc B_H30ᵀ * H30 * B_H30
        = (B_E6A2ᵀ * Pᵀ) * H30 * (P * B_E6A2) := by simp [B_H30, Matrix.transpose_mul]
      _ = B_E6A2ᵀ * (Pᵀ * H30 * P) * B_E6A2 := by simp only [Matrix.mul_assoc]
      _ = B_E6A2ᵀ * E8Gram * B_E6A2 := by rw [hH30_iso]
      _ = blockE6A2 := hBE8
  have hBH30_det : B_H30.det = 3 ∨ B_H30.det = -3 := by
    rw [B_H30, Matrix.det_mul]
    rcases hP_det with hp | hp <;> rcases hBE8_det with hb | hb <;> simp [hp, hb]
  have hfib : ∀ j : Fin 4, (inclFibre j)ᵀ * H30 * inclFibre j = gramA2 := fun j => by
    ext a b; fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [inclFibre, H30, V30, gramA2, Matrix.mul_apply, Fin.sum_univ_eight]
  have hM30_iso : M30ᵀ * H30 * M30 = H30 := by
    rw [mat_mul_eq_eval8 M30ᵀ H30]; exact mul_eq8_of_bool (by decide)
  have hM30_5 : M30 ^ 5 = matMulEval8 (matMulEval8 M30 M30) (matMulEval8 (matMulEval8 M30 M30) M30) := by
    rw [show (5 : ℕ) = 2 + (2 + 1) by norm_num, pow_add, pow_add, pow_one, pow_two,
      mat_mul_eq_eval8 M30 M30, mat_mul_eq_eval8 (matMulEval8 M30 M30) M30,
      mat_mul_eq_eval8 (matMulEval8 M30 M30) (matMulEval8 (matMulEval8 M30 M30) M30)]
  have hM5_eval : ∃ M5 : Matrix (Fin 8) (Fin 8) ℤ, M30 ^ 5 = M5 ∧
      M5 * M5 - M5 + 1 = 0 ∧ M5 * (M5 * M5) = -1 := by
    let M5 := matMulEval8 (matMulEval8 M30 M30) (matMulEval8 (matMulEval8 M30 M30) M30)
    refine ⟨M5, hM30_5, ?_, ?_⟩
    · rw [mat_mul_eq_eval8 M5 M5]; exact eq8_of_bool (by decide)
    · rw [mat_mul_eq_eval8 M5 M5, mat_mul_eq_eval8 M5 (matMulEval8 M5 M5)]
      exact eq8_of_bool (by decide)
  obtain ⟨M5, hM5_eq, hM5_phi6, hM5_cube⟩ := hM5_eval
  have hM30_phi6 : (M30 ^ 5) ^ 2 - M30 ^ 5 + 1 = 0 := by
    rw [hM5_eq, pow_two]; exact hM5_phi6
  have hM30_15 : M30 ^ 15 = -1 := by
    rw [show (15 : ℕ) = 5 * 3 by norm_num, pow_mul, hM5_eq,
      show (3 : ℕ) = 1 + 2 by norm_num, pow_add, pow_one, pow_two, hM5_cube]
  have hM30_30 : M30 ^ 30 = 1 := by
    rw [show (30 : ℕ) = 15 * 2 by norm_num, pow_mul, hM30_15]; norm_num
  have hprim : (Finset.range 30).filter (fun k => Nat.Coprime k 30) =
      {1, 7, 11, 13, 17, 19, 23, 29} := by decide
  have hprim_card : ((Finset.range 30).filter (fun k => Nat.Coprime k 30)).card = 8 := by
    rw [hprim]; decide
  exact ⟨hA2, hE6, ⟨hBE8, hBE8_det⟩, ⟨hBH30, hBH30_det⟩, hfib,
    ⟨hM30_iso, hM30_15, hM30_30, hM30_phi6⟩,
    fun k => (hexUnit_star_eq k).symm, ⟨hprim, hprim_card⟩⟩

/-! ## Part 5 — Master Unconditional Theorem -/

/--
**Proved:** Master unconditional (`𝒱 = ∅`, `smooth: no`) bundle uniting:
(1) faithfulness of `trefoilMap w = (w², w³)` on `ℂˣ`, individual lossiness controls, `S³`
    normalisation, and the injective six-step Eisenstein hexagon section;
(2) unimodular `(τ, δ)` transverse defect coordinates (`expMat.det = -1`), mutual inverses on
    `ℂˣ × ℂˣ`, trefoil locus `δ = 1 ↔ u³ = v²`, and degree-`n` refinement equivariance;
(3) the complementary `gcd(k, 6) = 1` Sobolev sector, `Φ₆` rotation identity, real-symmetric `A₂`
    hexagon Gram matrix, `rotMatA2` invariance, and the critical `Ḣ^{1/2}` point-evaluation
    blow-up obstruction (`12 π / harmN N → 0`); and
(4) the index-3 orthogonal sublattice `E₆ ⊕ A₂ ⊂ E₈` transported to `H₃₀`, the four coordinate
    `A₂` trefoil fibres, the order-30 Seifert monodromy `M30` with `Φ₆(M30⁵) = 0`, hexagon
    conjugation by `5`, and the `8` units modulo `30`.

**Intuition:** Single kernel-verified entry point tying together the trefoil defect geometry, the
complementary `Φ₆` Sobolev hexagon, and the `E₆ ⊕ A₂ ⊂ H₃₀ ≅ E₈` lattice structure.
-/
@[unconditional]
theorem trefoil_transverse_defect_sobolev_hexagon_and_e6_in_e8_master :
    ((∀ w : ℂ, w ≠ 0 → (trefoilMap w).2 / (trefoilMap w).1 = w) ∧
      (∀ w₁ w₂ : ℂ, w₁ ≠ 0 → w₂ ≠ 0 → (trefoilMap w₁ = trefoilMap w₂ ↔ w₁ = w₂)) ∧
      (∀ k : Fin 6, (trefoilMap (hexUnit k)).1 ^ 3 = 1 ∧ (trefoilMap (hexUnit k)).2 ^ 2 = 1) ∧
      (∀ w : ℂ, trefoilMap (lamP * w) = (omegaC * (trefoilMap w).1, -(trefoilMap w).2)) ∧
      Function.Injective (fun k : Fin 6 => trefoilMap (hexUnit k))) ∧
    (expMat.det = -1 ∧
      (∀ u v : ℂ, u ≠ 0 → v ≠ 0 →
        fromTauDelta (toTauDelta u v).1 (toTauDelta u v).2 = (u, v)) ∧
      (∀ τ δ : ℂ, τ ≠ 0 → δ ≠ 0 →
        toTauDelta (fromTauDelta τ δ).1 (fromTauDelta τ δ).2 = (τ, δ)) ∧
      (∀ u v : ℂ, v ≠ 0 → ((toTauDelta u v).2 = 1 ↔ u ^ 3 = v ^ 2)) ∧
      (∀ (u v : ℂ) (n : ℕ),
        toTauDelta (u ^ n) (v ^ n) = ((toTauDelta u v).1 ^ n, (toTauDelta u v).2 ^ n))) ∧
    ((∀ k : ℤ, Int.gcd k 6 = 1 →
        (k % 6 = 1 ∨ k % 6 = 5) ∧ ‖hexEig k‖ = 1 ∧ (hexEig k) ^ 2 - hexEig k + 1 = 0) ∧
      (∀ (S : Finset ℤ) (f g : ℤ → ℂ), (∀ k ∈ S, Int.gcd k 6 = 1) →
        (∀ k ∈ S, rotHex (rotHex f) k - rotHex f k + f k = 0) ∧
        sobInner S (rotHex f) (rotHex g) = sobInner S f g ∧
        (sobInner S f (rotHex f)).re = (1 / 2) * (sobInner S f f).re) ∧
      (∀ (S : Finset ℤ) (f : ℤ → ℂ), (∀ k ∈ S, Int.gcd k 6 = 1) →
        (∀ k ∈ S, -k ∈ S) → (∀ k ∈ S, f (-k) = star (f k)) →
        (sobInner S f (rotHex f)).im = 0 ∧
        !![(sobInner S f f).re, (sobInner S f (rotHex f)).re;
           (sobInner S (rotHex f) f).re, (sobInner S (rotHex f) (rotHex f)).re] =
          ((sobInner S f f).re / 2) • !![2, 1; 1, 2]) ∧
      Filter.Tendsto (fun N : ℕ => 12 * Real.pi / harmN N) Filter.atTop (nhds 0)) ∧
    ((B_E6A2ᵀ * E8Gram * B_E6A2 = blockE6A2 ∧ (B_E6A2.det = 3 ∨ B_E6A2.det = -3)) ∧
      (B_H30ᵀ * H30 * B_H30 = blockE6A2 ∧ (B_H30.det = 3 ∨ B_H30.det = -3)) ∧
      (∀ j : Fin 4, (inclFibre j)ᵀ * H30 * inclFibre j = gramA2) ∧
      (M30ᵀ * H30 * M30 = H30 ∧ M30 ^ 15 = -1 ∧ M30 ^ 30 = 1 ∧
        (M30 ^ 5) ^ 2 - M30 ^ 5 + 1 = 0) ∧
      (∀ k : Fin 6, (hexUnit k) ^ 5 = star (hexUnit k)) ∧
      ((Finset.range 30).filter (fun k => Nat.Coprime k 30)).card = 8) := by
  have p1 := trefoil_faithful_and_hexagon_section
  have p2 := trefoil_transverse_defect_bijection_and_refinement
  have p3 := complementary_sobolev_phi6_a2_gram_and_critical_obstruction
  have p4 := e6_oplus_a2_inside_H30_and_degree30_prim
  exact ⟨⟨p1.1, p1.2.1, p1.2.2.2.2.2.1, p1.2.2.2.2.2.2.1, p1.2.2.2.2.2.2.2⟩,
    p2,
    ⟨p3.1, p3.2.2.1, p3.2.2.2.1, p3.2.2.2.2.2.2.2⟩,
    ⟨p4.2.2.1, p4.2.2.2.1, p4.2.2.2.2.1, p4.2.2.2.2.2.1, p4.2.2.2.2.2.2.1,
      p4.2.2.2.2.2.2.2.2⟩⟩

end UniversalRelativityCert.Frontiers.TrefoilTransverseDefectSobolevHexagonAndE6InE8
