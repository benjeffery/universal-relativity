import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

set_option autoImplicit false

/-!
# Exact 4D Isotropic Vacuum Einstein `R_{μν} = 0`, Lichnerowicz Cure of `-½ u²`, & Discrete 3D Harmonic Gauss Flux

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization connecting exact 3D/4D
differential geometry of static spherically symmetric metrics (with Mathlib
`HasDerivAt`-certified radial derivatives and explicit `Fin 4` Levi-Civita Christoffel
symbols and Ricci contractions) to the isotropic Blaschke metric, exact 2PN
Einstein-violation negative controls, and the discrete 2D/3D harmonic Gauss-flux theorem:
1. **General Static Spherically Symmetric Geometry, 3D Lichnerowicz Identity & Blaschke Derivation:**
   For any smooth radial metric functions `A, B, C : ℝ → ℝ` with `HasDerivAt` jets
   `(val, d1, d2)` and any `θ` with `sin θ ≠ 0`, proves that `christoffelDeriv` matches the
   genuine `HasDerivAt` derivatives of `christoffel` and that the literal `Fin 4` Levi-Civita
   Ricci contraction `ricciFromChristoffel` equals the exact diagonal formulas
   `(ricciTT, ricciRR, ricciThTh, ricciPhPh)` and sectional-curvature sums. For conformally flat
   3-metrics `B = ψ⁴`, `C = R² ψ⁴`, proves the exact 3D Lichnerowicz identity
   `R^(3) = -8 ψ⁻⁵ (ψ'' + (2 / R) ψ')` and `(R ψ)'' = R (ψ'' + (2 / R) ψ')`
   (hence `R^(3) = 0 ↔ (R ψ)'' = 0`). For `ψ(R) = 1 + m / (2 R)` and
   `N(R) = (1 - m / (2 R)) / (1 + m / (2 R))` with `u = m / R` and
   `v₁(r, s) = 1 + (1 - r²) / (1 - 2 r s + r²)`, proves `ψ = 2 / v₁(u / 2, -1)`,
   `N = v₁(u / 2, -1) / v₁(u / 2, 1)`, genuine `HasDerivAt` jet certificates,
   `ψ'' + (2 / R) ψ' = 0`, `R^(3) = 0`, and `(N ψ)'' + (2 / R) (N ψ)' = 0`.
2. **Exact 4D Vacuum Einstein `R_{μν} = 0`, Pullback, Einstein–Rosen Inversion & Kretschmann Scalar:**
   For all `R, m : ℝ` with `R ≠ 0`, `2 * R + m ≠ 0`, and `2 * R - m ≠ 0`, proves all four
   diagonal Ricci components `R_{tt} = R_{RR} = R_{θθ} = R_{φφ} = 0` (both closed-form and
   directly through `ricciFromChristoffel`), `R = 0`, and `G^t_t = G^R_R = G^θ_θ = 0`. For
   `r(R) = R ψ(R)²`, proves `1 - 2 m / r = N²`, `(1 - 2 m / r)⁻¹ (r')² = ψ⁴`, exact
   Einstein–Rosen inversion symmetry `R ↦ m² / (4 R)` fixing `r` and `N²` while flipping
   `N ↦ -N`, and exact Kretschmann scalar `K = 48 m² / r⁶ = 48 m² / (R⁶ ψ¹²)` (plus a
   negative control distinguishing `r⁶` from `r¹²`).
3. **Exact 2PN Einstein-Violation Negative Controls (curing the naive `-½ u²` defect):**
   For the naive full isotropic metric `A = N²`, `B = N⁻²`, `C = R² N⁻²`, proves the exact
   closed-form violations `R_{tt} = -8 m³ (2 R - m)² / (R (2 R + m)⁶)` (vanishing at `O(u²)`,
   nonzero at `O(u³)` for `m ≠ 0, 2 R ≠ m`), `G^t_t = 16 m² (R + m) / (R (2 R + m)⁴)` (strictly
   positive for `R > 0, m > 0`), `G^R_R = -16 m² / (2 R + m)⁴` (strictly negative for `m ≠ 0`),
   and `G^θ_θ = 16 m² / (2 R + m)⁴ = -G^R_R`. For the wrong-mass control `ψ_wrong = 1 + m / R`,
   proves `R^(3) = 0` and `G^t_t = 0` identically (ADM Hamiltonian constraint), while `R_{tt}`
   and `G^R_R` violate vacuum at leading orders `-m² / R⁴` and `-2 m / R³` respectively.
4. **Exact Discrete 3D and 2D Harmonic Gauss-Flux Theorems on `[-N, N]^d`:**
   For every `N : ℕ` and every `f : ℤ × ℤ × ℤ → ℚ` (resp. `ℤ × ℤ → ℚ`), proves by exact 1D
   telescoping that the sum of the discrete negative Laplacian `(-Δ_d f)` over `[-N, N]^d`
   equals the oriented boundary flux over the `2 d (2 N + 1)^{d - 1}` outgoing boundary edges,
   evaluates `boundaryFlux3 N δ₀ = 1` and `boundaryFlux2 N δ₀ = 1` for every `N : ℕ`, and
   checks quadratic and constant controls.
5. **Master headline theorem:** `isotropic_einstein_lichnerowicz_blaschke_and_3d_harmonic_headline`.

**Intuition:** Replacing the naive spatial metric `N⁻² δ_{ij}` by the conformally flat
Lichnerowicz factor `ψ⁴ δ_{ij}` (both generated directly by the Poincaré–Blaschke ratio `v₁`)
simultaneously cures the `O(u²)` `-½ u²` spatial defect and solves the exact 4D vacuum
Einstein equations `R_{μν} = 0` identically at all orders, while the discrete Gauss-flux
theorem gives the exact lattice analogue of the `1/R` harmonic flux quantization of mass.

* **Inputs:** The continuum Einstein comparison uses smooth radial calculus. Section 5 uses finite
  sums over `ℤ` and `ℚ`.
* **Scope:** Covers static spherically symmetric 4D metrics `-A(R) dt² + B(R) dR² + C(R) dΩ²`
  away from the coordinate singularities `R = 0`, `2 R ± m = 0`, `sin θ = 0` (and `R + m = 0`
  for the wrong-mass control), plus finite cubical boxes `[-N, N]^d` (`d ∈ {2, 3}`).
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from standard
  Lean kernel foundations. The continuum comparison uses four-dimensional Lorentzian signature,
  `m = GM/c²` and `r = u / 2`.
-/

namespace UniversalRelativityCert.Physics.IsotropicEinsteinLichnerowiczBlaschkeAnd3DHarmonic

open scoped BigOperators

/-!
## Section 1: Static Spherically Symmetric 4D Metric, Levi-Civita Ricci & Sectional Curvatures
-/

/-- Second-order 1D radial jet `(val, d1, d2)` of a function at a point `R`. -/
structure RadialJet2 where
  val : ℝ
  d1 : ℝ
  d2 : ℝ

/-- Certifies that a radial jet `j` matches the true first and second `HasDerivAt`
derivatives of a real function `f` at `R`. -/
structure IsJetAt (f f' : ℝ → ℝ) (j : RadialJet2) (R : ℝ) : Prop where
  hval : f R = j.val
  hd1 : HasDerivAt f j.d1 R
  hd1_eq : f' R = j.d1
  hd2 : HasDerivAt f' j.d2 R

/-- Radial metric jets `(A, B, C)` for `-A(R) dt² + B(R) dR² + C(R) (dθ² + sin²θ dφ²)`. -/
structure StaticSphMetric where
  A : RadialJet2
  B : RadialJet2
  C : RadialJet2

/-- Diagonal components of `-A dt² + B dR² + C (dθ² + sin²θ dφ²)`. -/
noncomputable def metricDiag (M : StaticSphMetric) (θ : ℝ) : Fin 4 → ℝ
  | 0 => -M.A.val
  | 1 => M.B.val
  | 2 => M.C.val
  | 3 => M.C.val * Real.sin θ ^ 2

/-- Coordinate partial derivatives `∂_σ g_{μν}` of the static spherically symmetric metric. -/
noncomputable def metricDeriv (M : StaticSphMetric) (θ : ℝ) (μ ν σ : Fin 4) : ℝ :=
  if μ ≠ ν then 0
  else match μ, σ with
  | 0, 1 => -M.A.d1
  | 1, 1 => M.B.d1
  | 2, 1 => M.C.d1
  | 3, 1 => M.C.d1 * Real.sin θ ^ 2
  | 3, 2 => 2 * M.C.val * Real.sin θ * Real.cos θ
  | _, _ => 0

/-- Literal Levi-Civita Christoffel symbol `Γ^lam_{μν}` for `metricDiag`. -/
noncomputable def christoffel (M : StaticSphMetric) (θ : ℝ) (lam μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (metricDiag M θ lam)⁻¹ *
    (metricDeriv M θ lam μ ν + metricDeriv M θ lam ν μ - metricDeriv M θ μ ν lam)

/-- Coordinate partial derivatives `∂_σ Γ^lam_{μν}` of the static spherically symmetric
Christoffel symbols (only `σ = 1` radial and `σ = 2` polar are nonzero). -/
noncomputable def christoffelDeriv (M : StaticSphMetric) (θ : ℝ) (lam μ ν σ : Fin 4) : ℝ :=
  if lam = 0 ∧ (μ = 0 ∧ ν = 1 ∨ μ = 1 ∧ ν = 0) ∧ σ = 1 then
    (M.A.d2 * M.A.val - M.A.d1 ^ 2) / (2 * M.A.val ^ 2)
  else if lam = 1 ∧ μ = 0 ∧ ν = 0 ∧ σ = 1 then
    (M.A.d2 * M.B.val - M.A.d1 * M.B.d1) / (2 * M.B.val ^ 2)
  else if lam = 1 ∧ μ = 1 ∧ ν = 1 ∧ σ = 1 then
    (M.B.d2 * M.B.val - M.B.d1 ^ 2) / (2 * M.B.val ^ 2)
  else if lam = 1 ∧ μ = 2 ∧ ν = 2 ∧ σ = 1 then
    -(M.C.d2 * M.B.val - M.C.d1 * M.B.d1) / (2 * M.B.val ^ 2)
  else if lam = 1 ∧ μ = 3 ∧ ν = 3 ∧ σ = 1 then
    -((M.C.d2 * M.B.val - M.C.d1 * M.B.d1) / (2 * M.B.val ^ 2)) * Real.sin θ ^ 2
  else if lam = 1 ∧ μ = 3 ∧ ν = 3 ∧ σ = 2 then
    -(M.C.d1 / M.B.val) * Real.sin θ * Real.cos θ
  else if lam = 2 ∧ (μ = 1 ∧ ν = 2 ∨ μ = 2 ∧ ν = 1) ∧ σ = 1 then
    (M.C.d2 * M.C.val - M.C.d1 ^ 2) / (2 * M.C.val ^ 2)
  else if lam = 2 ∧ μ = 3 ∧ ν = 3 ∧ σ = 2 then
    -(Real.cos θ ^ 2 - Real.sin θ ^ 2)
  else if lam = 3 ∧ (μ = 1 ∧ ν = 3 ∨ μ = 3 ∧ ν = 1) ∧ σ = 1 then
    (M.C.d2 * M.C.val - M.C.d1 ^ 2) / (2 * M.C.val ^ 2)
  else if lam = 3 ∧ (μ = 2 ∧ ν = 3 ∨ μ = 3 ∧ ν = 2) ∧ σ = 2 then
    -(1 / Real.sin θ ^ 2)
  else 0

/-- Literal index-contracted 4D Ricci tensor `R_{μν}` from `christoffel` and `christoffelDeriv`. -/
noncomputable def ricciFromChristoffel (M : StaticSphMetric) (θ : ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ lam : Fin 4,
    (christoffelDeriv M θ lam μ ν lam - christoffelDeriv M θ lam μ lam ν) +
  ∑ lam : Fin 4, ∑ sig : Fin 4,
    (christoffel M θ lam lam sig * christoffel M θ sig μ ν -
     christoffel M θ lam ν sig * christoffel M θ sig μ lam)

/-- Sectional curvature `K_{tR}` of the `(t, R)` plane. -/
noncomputable def secTR (M : StaticSphMetric) : ℝ :=
  (-2 * M.A.val * M.B.val * M.A.d2 + M.A.val * M.A.d1 * M.B.d1 + M.B.val * M.A.d1 ^ 2) /
    (4 * M.A.val ^ 2 * M.B.val ^ 2)

/-- Sectional curvature `K_{tθ} = K_{tφ}` of the `(t, θ)` and `(t, φ)` planes. -/
noncomputable def secTTh (M : StaticSphMetric) : ℝ :=
  -M.A.d1 * M.C.d1 / (4 * M.A.val * M.B.val * M.C.val)

/-- Sectional curvature `K_{Rθ} = K_{Rφ}` of the `(R, θ)` and `(R, φ)` planes. -/
noncomputable def secRTh (M : StaticSphMetric) : ℝ :=
  (-2 * M.B.val * M.C.val * M.C.d2 + M.B.val * M.C.d1 ^ 2 + M.C.val * M.B.d1 * M.C.d1) /
    (4 * M.B.val ^ 2 * M.C.val ^ 2)

/-- Sectional curvature `K_{θφ}` of the `(θ, φ)` plane. -/
noncomputable def secThPh (M : StaticSphMetric) : ℝ :=
  1 / M.C.val - M.C.d1 ^ 2 / (4 * M.B.val * M.C.val ^ 2)

/-- Closed-form diagonal Ricci component `R_{tt}`. -/
noncomputable def ricciTT (M : StaticSphMetric) : ℝ :=
  M.A.d2 / (2 * M.B.val) + M.A.d1 * M.C.d1 / (2 * M.B.val * M.C.val) -
    M.A.d1 * M.B.d1 / (4 * M.B.val ^ 2) - M.A.d1 ^ 2 / (4 * M.A.val * M.B.val)

/-- Closed-form diagonal Ricci component `R_{RR}`. -/
noncomputable def ricciRR (M : StaticSphMetric) : ℝ :=
  -M.C.d2 / M.C.val + M.C.d1 ^ 2 / (2 * M.C.val ^ 2) + M.B.d1 * M.C.d1 / (2 * M.B.val * M.C.val) -
    M.A.d2 / (2 * M.A.val) + M.A.d1 * M.B.d1 / (4 * M.A.val * M.B.val) +
    M.A.d1 ^ 2 / (4 * M.A.val ^ 2)

/-- Closed-form diagonal Ricci component `R_{θθ}`. -/
noncomputable def ricciThTh (M : StaticSphMetric) : ℝ :=
  1 - M.C.d2 / (2 * M.B.val) + M.B.d1 * M.C.d1 / (4 * M.B.val ^ 2) -
    M.A.d1 * M.C.d1 / (4 * M.A.val * M.B.val)

/-- Closed-form diagonal Ricci component `R_{φφ} = sin²θ R_{θθ}`. -/
noncomputable def ricciPhPh (M : StaticSphMetric) (θ : ℝ) : ℝ :=
  Real.sin θ ^ 2 * ricciThTh M

/-- 4D Ricci scalar `R = g^{μν} R_{μν}`. -/
noncomputable def ricciScalar4D (M : StaticSphMetric) : ℝ :=
  -ricciTT M / M.A.val + ricciRR M / M.B.val + 2 * ricciThTh M / M.C.val

/-- Mixed Einstein component `G^t_t = -R_{tt}/A - R/2`. -/
noncomputable def einsteinTT (M : StaticSphMetric) : ℝ :=
  -ricciTT M / M.A.val - ricciScalar4D M / 2

/-- Mixed Einstein component `G^R_R = R_{RR}/B - R/2`. -/
noncomputable def einsteinRR (M : StaticSphMetric) : ℝ :=
  ricciRR M / M.B.val - ricciScalar4D M / 2

/-- Mixed Einstein component `G^θ_θ = G^φ_φ = R_{θθ}/C - R/2`. -/
noncomputable def einsteinThTh (M : StaticSphMetric) : ℝ :=
  ricciThTh M / M.C.val - ricciScalar4D M / 2

/-- Exact 4D Kretschmann scalar `K = R_{μνρσ} R^{μνρσ}` from the six sectional planes. -/
noncomputable def kretschmann4D (M : StaticSphMetric) : ℝ :=
  4 * (secTR M ^ 2 + 2 * secTTh M ^ 2 + 2 * secRTh M ^ 2 + secThPh M ^ 2)

/-- Exact 3D Ricci scalar of the spatial slice `B dR² + C (dθ² + sin²θ dφ²)`. -/
noncomputable def ricciScalar3D (B C : RadialJet2) : ℝ :=
  2 / C.val - 2 * C.d2 / (B.val * C.val) + C.d1 ^ 2 / (2 * B.val * C.val ^ 2) +
    B.d1 * C.d1 / (B.val ^ 2 * C.val)

/--
**Proved:** For any smooth radial metric functions `A, B, C` with `IsJetAt` certificates,
nonzero values `A R, B R, C R ≠ 0`, and `sin θ ≠ 0`, every nonzero entry of `christoffelDeriv`
equals the genuine Mathlib `HasDerivAt` derivative of the corresponding Levi-Civita symbol
`christoffel`.
-/
theorem christoffelDeriv_hasDerivAt
    (A A' B B' C C' : ℝ → ℝ) (M : ℝ → StaticSphMetric) (R θ : ℝ)
    (hA : IsJetAt A A' (M R).A R) (hB : IsJetAt B B' (M R).B R) (hC : IsJetAt C C' (M R).C R)
    (hA_eq : ∀ x, (M x).A.val = A x ∧ (M x).A.d1 = A' x)
    (hB_eq : ∀ x, (M x).B.val = B x ∧ (M x).B.d1 = B' x)
    (hC_eq : ∀ x, (M x).C.val = C x ∧ (M x).C.d1 = C' x)
    (hA0 : A R ≠ 0) (hB0 : B R ≠ 0) (hC0 : C R ≠ 0) (hsin : Real.sin θ ≠ 0) :
    HasDerivAt (fun x => christoffel (M x) θ 0 0 1) (christoffelDeriv (M R) θ 0 0 1 1) R ∧
    HasDerivAt (fun x => christoffel (M x) θ 1 0 0) (christoffelDeriv (M R) θ 1 0 0 1) R ∧
    HasDerivAt (fun x => christoffel (M x) θ 1 1 1) (christoffelDeriv (M R) θ 1 1 1 1) R ∧
    HasDerivAt (fun x => christoffel (M x) θ 1 2 2) (christoffelDeriv (M R) θ 1 2 2 1) R ∧
    HasDerivAt (fun x => christoffel (M x) θ 1 3 3) (christoffelDeriv (M R) θ 1 3 3 1) R ∧
    HasDerivAt (fun x => christoffel (M x) θ 2 1 2) (christoffelDeriv (M R) θ 2 1 2 1) R ∧
    HasDerivAt (fun t => christoffel (M R) t 1 3 3) (christoffelDeriv (M R) θ 1 3 3 2) θ ∧
    HasDerivAt (fun t => christoffel (M R) t 2 3 3) (christoffelDeriv (M R) θ 2 3 3 2) θ ∧
    HasDerivAt (fun t => christoffel (M R) t 3 2 3) (christoffelDeriv (M R) θ 3 2 3 2) θ := by
  have h1 : (fun x => christoffel (M x) θ 0 0 1) = fun x => A' x / (2 * A x) := by
    ext x; simp [christoffel, metricDiag, metricDeriv, (hA_eq x).1, (hA_eq x).2]; ring
  have h2 : (fun x => christoffel (M x) θ 1 0 0) = fun x => A' x / (2 * B x) := by
    ext x; simp [christoffel, metricDiag, metricDeriv, (hA_eq x).2, (hB_eq x).1]; ring
  have h3 : (fun x => christoffel (M x) θ 1 1 1) = fun x => B' x / (2 * B x) := by
    ext x; simp [christoffel, metricDiag, metricDeriv, (hB_eq x).1, (hB_eq x).2]; ring
  have h4 : (fun x => christoffel (M x) θ 1 2 2) = fun x => -(C' x / (2 * B x)) := by
    ext x; simp [christoffel, metricDiag, metricDeriv, (hC_eq x).2, (hB_eq x).1]; ring
  have h5 : (fun x => christoffel (M x) θ 1 3 3) =
      fun x => -(C' x / (2 * B x)) * Real.sin θ ^ 2 := by
    ext x; simp [christoffel, metricDiag, metricDeriv, (hC_eq x).2, (hB_eq x).1]; ring
  have h6 : (fun x => christoffel (M x) θ 2 1 2) = fun x => C' x / (2 * C x) := by
    ext x; simp [christoffel, metricDiag, metricDeriv, (hC_eq x).1, (hC_eq x).2]; ring
  have h7 : (fun t => christoffel (M R) t 1 3 3) =
      fun t => -((M R).C.d1 / (2 * (M R).B.val)) * Real.sin t ^ 2 := by
    ext t; simp [christoffel, metricDiag, metricDeriv]; ring
  have hCval : (M R).C.val ≠ 0 := by rw [← hC.hval]; exact hC0
  have h8 : (fun t => christoffel (M R) t 2 3 3) = fun t => -(Real.sin t * Real.cos t) := by
    ext t; simp [christoffel, metricDiag, metricDeriv]; field_simp [hCval]
  have h9_ev : (fun t => christoffel (M R) t 3 2 3) =ᶠ[nhds θ] fun t => Real.cos t / Real.sin t := by
    filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hsin] with t ht
    simp [christoffel, metricDiag, metricDeriv]; field_simp [hCval, ht]
  have hAval : (M R).A.val ≠ 0 := by rw [← hA.hval]; exact hA0
  have hBval : (M R).B.val ≠ 0 := by rw [← hB.hval]; exact hB0
  have h2A : 2 * A R ≠ 0 := mul_ne_zero two_ne_zero hA0
  have h2B : 2 * B R ≠ 0 := mul_ne_zero two_ne_zero hB0
  have h2C : 2 * C R ≠ 0 := mul_ne_zero two_ne_zero hC0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; dsimp [christoffelDeriv]
    refine (hA.hd2.div (hA.hd1.const_mul 2) h2A).congr_deriv ?_
    simp [hA.hval, hA.hd1_eq]; field_simp [hAval]
  · rw [h2]; dsimp [christoffelDeriv]
    refine (hA.hd2.div (hB.hd1.const_mul 2) h2B).congr_deriv ?_
    simp [hA.hd1_eq, hB.hval]; field_simp [hBval]
  · rw [h3]; dsimp [christoffelDeriv]
    refine (hB.hd2.div (hB.hd1.const_mul 2) h2B).congr_deriv ?_
    simp [hB.hval, hB.hd1_eq]; field_simp [hBval]
  · rw [h4]; dsimp [christoffelDeriv]
    refine (hC.hd2.div (hB.hd1.const_mul 2) h2B).neg.congr_deriv ?_
    simp [hC.hd1_eq, hB.hval]; field_simp [hBval]; ring
  · rw [h5]; dsimp [christoffelDeriv]
    refine ((hC.hd2.div (hB.hd1.const_mul 2) h2B).neg.mul_const (Real.sin θ ^ 2)).congr_deriv ?_
    simp [hC.hd1_eq, hB.hval]; field_simp [hBval]; left; trivial
  · rw [h6]; dsimp [christoffelDeriv]
    refine (hC.hd2.div (hC.hd1.const_mul 2) h2C).congr_deriv ?_
    simp [hC.hval, hC.hd1_eq]; field_simp [hCval]
  · rw [h7]; dsimp [christoffelDeriv]
    have hs2 : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
      ((Real.hasDerivAt_sin θ).pow 2).congr_deriv (by ring)
    refine (hs2.const_mul (-((M R).C.d1 / (2 * (M R).B.val)))).congr_deriv ?_
    field_simp [hBval]
  · rw [h8]; simp [christoffelDeriv]
    refine ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).neg.congr_deriv (by ring)
  · simp [christoffelDeriv]
    refine (((Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hsin).congr_of_eventuallyEq
      h9_ev).congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq θ
    field_simp [hsin]; linear_combination -hsc

/--
**Proved:** For any static spherically symmetric metric `M` with `A, B, C ≠ 0` and `sin θ ≠ 0`,
the literal `Fin 4` Levi-Civita Ricci contraction `ricciFromChristoffel` agrees identically with
the closed-form diagonal formulas `(ricciTT, ricciRR, ricciThTh, ricciPhPh)` and the
sectional-curvature sums.

**Intuition:** Eliminates any possibility of sign or factor errors in the closed-form static
spherically symmetric Ricci tensor.
-/
theorem ricciFromChristoffel_eq_diag (M : StaticSphMetric) (θ : ℝ)
    (hA : M.A.val ≠ 0) (hB : M.B.val ≠ 0) (hC : M.C.val ≠ 0) (hsin : Real.sin θ ≠ 0) :
    ricciFromChristoffel M θ 0 0 = ricciTT M ∧
    ricciFromChristoffel M θ 1 1 = ricciRR M ∧
    ricciFromChristoffel M θ 2 2 = ricciThTh M ∧
    ricciFromChristoffel M θ 3 3 = ricciPhPh M θ ∧
    ricciTT M = -M.A.val * (secTR M + 2 * secTTh M) ∧
    ricciRR M = M.B.val * (secTR M + 2 * secRTh M) ∧
    ricciThTh M = M.C.val * (secTTh M + secRTh M + secThPh M) := by
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ricciFromChristoffel; simp only [Fin.sum_univ_four]
    simp [christoffel, christoffelDeriv, metricDiag, metricDeriv, ricciTT]
    field_simp [hA, hB, hC, hsin]; ring
  · unfold ricciFromChristoffel; simp only [Fin.sum_univ_four]
    simp [christoffel, christoffelDeriv, metricDiag, metricDeriv, ricciRR]
    field_simp [hA, hB, hC, hsin]; ring
  · unfold ricciFromChristoffel; simp only [Fin.sum_univ_four]
    simp [christoffel, christoffelDeriv, metricDiag, metricDeriv, ricciThTh]
    field_simp [hA, hB, hC, hsin]; rw [hcos]; ring
  · unfold ricciFromChristoffel; simp only [Fin.sum_univ_four]
    simp [christoffel, christoffelDeriv, metricDiag, metricDeriv, ricciPhPh, ricciThTh]
    field_simp [hA, hB, hC, hsin]; rw [hcos]; ring
  · simp [ricciTT, secTR, secTTh]; field_simp [hA, hB, hC]; ring
  · simp [ricciRR, secTR, secRTh]; field_simp [hA, hB, hC]; ring
  · simp [ricciThTh, secTTh, secRTh, secThPh]; field_simp [hA, hB, hC]; ring

/-!
## Section 2: Exact 3D Lichnerowicz Identity & Isotropic Blaschke Correspondence
-/

/-- Radial jet of `f²`. -/
def sqJet (f : RadialJet2) : RadialJet2 :=
  ⟨f.val ^ 2, 2 * f.val * f.d1, 2 * f.d1 ^ 2 + 2 * f.val * f.d2⟩

/-- Radial jet of `ψ⁴`. -/
def pow4Jet (ψ : RadialJet2) : RadialJet2 :=
  ⟨ψ.val ^ 4, 4 * ψ.val ^ 3 * ψ.d1, 12 * ψ.val ^ 2 * ψ.d1 ^ 2 + 4 * ψ.val ^ 3 * ψ.d2⟩

/-- Radial jet of `R² * ψ⁴`. -/
def r2Pow4Jet (R : ℝ) (ψ : RadialJet2) : RadialJet2 :=
  ⟨R ^ 2 * ψ.val ^ 4,
   2 * R * ψ.val ^ 4 + 4 * R ^ 2 * ψ.val ^ 3 * ψ.d1,
   2 * ψ.val ^ 4 + 16 * R * ψ.val ^ 3 * ψ.d1 + 12 * R ^ 2 * ψ.val ^ 2 * ψ.d1 ^ 2 +
     4 * R ^ 2 * ψ.val ^ 3 * ψ.d2⟩

/-- Radial jet of `N⁻²`. -/
noncomputable def invSqJet (N : RadialJet2) : RadialJet2 :=
  ⟨N.val⁻¹ ^ 2,
   -2 * N.d1 / N.val ^ 3,
   (6 * N.d1 ^ 2 - 2 * N.val * N.d2) / N.val ^ 4⟩

/-- Radial jet of `R² * N⁻²`. -/
noncomputable def r2InvSqJet (R : ℝ) (N : RadialJet2) : RadialJet2 :=
  ⟨R ^ 2 / N.val ^ 2,
   2 * R / N.val ^ 2 - 2 * R ^ 2 * N.d1 / N.val ^ 3,
   2 / N.val ^ 2 - 8 * R * N.d1 / N.val ^ 3 +
     R ^ 2 * (6 * N.d1 ^ 2 - 2 * N.val * N.d2) / N.val ^ 4⟩

/-- General isotropic metric `-N² dt² + ψ⁴ (dR² + R² dΩ²)`. -/
def isoMetric (N ψ : RadialJet2) (R : ℝ) : StaticSphMetric :=
  ⟨sqJet N, pow4Jet ψ, r2Pow4Jet R ψ⟩

/-- Radial product jet of `R * ψ`. -/
def rMulJet (R : ℝ) (ψ : RadialJet2) : RadialJet2 :=
  ⟨R * ψ.val, ψ.val + R * ψ.d1, 2 * ψ.d1 + R * ψ.d2⟩

/--
**Proved:** Exact 3D Lichnerowicz scalar-curvature identity for any conformally flat 3-metric
`ψ⁴ (dR² + R² dΩ²)` with `R ≠ 0` and `ψ.val ≠ 0`:
`R^(3) = -8 ψ⁻⁵ (ψ'' + (2 / R) ψ')`, `(R ψ)'' = R (ψ'' + (2 / R) ψ')`, and hence
`R^(3) = 0 ↔ (R ψ)'' = 0`.

**Intuition:** Reducible flat-space harmonicity of `R ψ` is the exact condition for spatial
scalar flatness of the Lichnerowicz conformal factor `ψ⁴`.
-/
@[unconditional]
theorem lichnerowicz_3d_exact (ψ : RadialJet2) (R : ℝ) (hR : R ≠ 0) (hψ : ψ.val ≠ 0) :
    ricciScalar3D (pow4Jet ψ) (r2Pow4Jet R ψ) =
      -8 * ψ.val⁻¹ ^ 5 * (ψ.d2 + 2 / R * ψ.d1) ∧
    (rMulJet R ψ).d2 = R * (ψ.d2 + 2 / R * ψ.d1) ∧
    (ricciScalar3D (pow4Jet ψ) (r2Pow4Jet R ψ) = 0 ↔ (rMulJet R ψ).d2 = 0) := by
  have h1 : ricciScalar3D (pow4Jet ψ) (r2Pow4Jet R ψ) =
      -8 * ψ.val⁻¹ ^ 5 * (ψ.d2 + 2 / R * ψ.d1) := by
    simp [ricciScalar3D, pow4Jet, r2Pow4Jet]; field_simp [hR, hψ]; ring
  have h2 : (rMulJet R ψ).d2 = R * (ψ.d2 + 2 / R * ψ.d1) := by
    simp [rMulJet]; field_simp [hR]; ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  constructor
  · intro hz
    have hlap : ψ.d2 + 2 / R * ψ.d1 = 0 := by
      have hfac : -8 * ψ.val⁻¹ ^ 5 ≠ 0 := by
        apply mul_ne_zero (by norm_num) (pow_ne_zero 5 (inv_ne_zero hψ))
      exact (mul_eq_zero.mp hz).resolve_left hfac
    simp [hlap]
  · intro hz
    have hlap : ψ.d2 + 2 / R * ψ.d1 = 0 := (mul_eq_zero.mp hz).resolve_left hR
    simp [hlap]

/-- Poincaré–Blaschke boundary potential `v₁(r, s) = 1 + (1 - r²) / (1 - 2 r s + r²)`. -/
noncomputable def blaschkeV1 (r s : ℝ) : ℝ :=
  1 + (1 - r ^ 2) / (1 - 2 * r * s + r ^ 2)

/-- Isotropic conformal factor `ψ(R) = 1 + m / (2 R)`. -/
noncomputable def psiIso (m R : ℝ) : ℝ := 1 + m / (2 * R)

/-- First derivative `ψ'(R) = -m / (2 R²)`. -/
noncomputable def psiIsoD1 (m R : ℝ) : ℝ := -m / (2 * R ^ 2)

/-- Second derivative `ψ''(R) = m / R³`. -/
noncomputable def psiIsoD2 (m R : ℝ) : ℝ := m / R ^ 3

/-- Exact radial jet of `ψ(R) = 1 + m / (2 R)`. -/
noncomputable def psiIsoJet (m R : ℝ) : RadialJet2 :=
  ⟨psiIso m R, psiIsoD1 m R, psiIsoD2 m R⟩

/-- Isotropic lapse `N(R) = (1 - m / (2 R)) / (1 + m / (2 R))`. -/
noncomputable def lapseIso (m R : ℝ) : ℝ := (1 - m / (2 * R)) / (1 + m / (2 * R))

/-- First derivative `N'(R) = 4 m / (2 R + m)²`. -/
noncomputable def lapseIsoD1 (m R : ℝ) : ℝ := 4 * m / (2 * R + m) ^ 2

/-- Second derivative `N''(R) = -16 m / (2 R + m)³`. -/
noncomputable def lapseIsoD2 (m R : ℝ) : ℝ := -16 * m / (2 * R + m) ^ 3

/-- Exact radial jet of `N(R)`. -/
noncomputable def lapseIsoJet (m R : ℝ) : RadialJet2 :=
  ⟨lapseIso m R, lapseIsoD1 m R, lapseIsoD2 m R⟩

/-- Exact radial jet of the product `N(R) ψ(R) = 1 - m / (2 R)`. -/
noncomputable def lapsePsiJet (m R : ℝ) : RadialJet2 :=
  ⟨lapseIso m R * psiIso m R,
   lapseIsoD1 m R * psiIso m R + lapseIso m R * psiIsoD1 m R,
   lapseIsoD2 m R * psiIso m R + 2 * lapseIsoD1 m R * psiIsoD1 m R +
     lapseIso m R * psiIsoD2 m R⟩

/-- Certifies `psiIsoJet` and `lapseIsoJet` against Mathlib `HasDerivAt`. -/
theorem iso_jets_hasDerivAt (m R : ℝ) (hR : R ≠ 0) (hp : 2 * R + m ≠ 0) :
    IsJetAt (psiIso m) (psiIsoD1 m) (psiIsoJet m R) R ∧
    IsJetAt (lapseIso m) (lapseIsoD1 m) (lapseIsoJet m R) R := by
  have h2R : 2 * R ≠ 0 := mul_ne_zero two_ne_zero hR
  have h2R2 : 2 * R ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hR)
  have hpsi1 : HasDerivAt (psiIso m) (psiIsoD1 m R) R :=
    ((hasDerivAt_const R (1 : ℝ)).add
      ((hasDerivAt_const R m).div ((hasDerivAt_id R).const_mul 2) h2R)).congr_deriv
      (by dsimp [psiIsoD1]; field_simp [hR]; ring)
  have hpsi2 : HasDerivAt (psiIsoD1 m) (psiIsoD2 m R) R :=
    ((hasDerivAt_const R (-m)).div (((hasDerivAt_id R).pow 2).const_mul 2) h2R2).congr_deriv
      (by dsimp [psiIsoD2]; field_simp [hR]; ring)
  have hlapse_eq : lapseIso m =ᶠ[nhds R] fun x => (2 * x - m) / (2 * x + m) := by
    filter_upwards [continuous_id.continuousAt.eventually_ne hR] with x hx
    have hx' : x ≠ 0 := hx
    dsimp [lapseIso]
    have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx'
    rw [show 1 - m / (2 * x) = (2 * x - m) / (2 * x) by field_simp [hx'],
      show 1 + m / (2 * x) = (2 * x + m) / (2 * x) by field_simp [hx'],
      div_div_div_cancel_right₀ h2x]
  have hlin_m : HasDerivAt (fun x : ℝ => 2 * x - m) 2 R :=
    (((hasDerivAt_id R).const_mul 2).sub (hasDerivAt_const R m)).congr_deriv (by ring)
  have hlin_p : HasDerivAt (fun x : ℝ => 2 * x + m) 2 R :=
    (((hasDerivAt_id R).const_mul 2).add (hasDerivAt_const R m)).congr_deriv (by ring)
  have hlap1 : HasDerivAt (lapseIso m) (lapseIsoD1 m R) R :=
    ((hlin_m.div hlin_p hp).congr_of_eventuallyEq hlapse_eq).congr_deriv
      (by dsimp [lapseIsoD1]; field_simp [hp]; ring)
  have hden2 : HasDerivAt (fun x : ℝ => (2 * x + m) ^ 2) (4 * (2 * R + m)) R :=
    (hlin_p.pow 2).congr_deriv (by ring)
  have hlap2 : HasDerivAt (lapseIsoD1 m) (lapseIsoD2 m R) R :=
    ((hasDerivAt_const R (4 * m)).div hden2 (pow_ne_zero 2 hp)).congr_deriv
      (by dsimp [lapseIsoD2]; field_simp [hp]; ring)
  exact ⟨⟨rfl, hpsi1, rfl, hpsi2⟩, ⟨rfl, hlap1, rfl, hlap2⟩⟩

/--
**Proved:** Exact Blaschke correspondence and 3D harmonicity of both `ψ` and `N ψ` for all
`R > 0`, `m : ℝ` with `2 * R + m ≠ 0` (and `2 * R - m ≠ 0` for the `N` quotient).

**Intuition:** Both the conformal factor `ψ` and the lapse `N` emerge as exact ratios of the
single Poincaré–Blaschke boundary potential `v₁(u/2, ±1)`, and both `ψ` and `N ψ` satisfy the
flat 3D Laplace equation identically.
-/
@[unconditional]
theorem blaschke_correspondence_and_harmonicity (R m : ℝ) (hR : 0 < R) (hp : 2 * R + m ≠ 0) :
    let u := m / R
    psiIso m R = 2 / blaschkeV1 (u / 2) (-1) ∧
    (2 * R - m ≠ 0 → lapseIso m R = blaschkeV1 (u / 2) (-1) / blaschkeV1 (u / 2) 1) ∧
    psiIsoD2 m R + 2 / R * psiIsoD1 m R = 0 ∧
    (lapseIso m R ≠ 0 → psiIso m R ≠ 0 →
      ricciScalar3D (pow4Jet (psiIsoJet m R)) (r2Pow4Jet R (psiIsoJet m R)) = 0) ∧
    (lapsePsiJet m R).d2 + 2 / R * (lapsePsiJet m R).d1 = 0 := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hψ0 : psiIso m R ≠ 0 := by
    have : psiIso m R = (2 * R + m) / (2 * R) := by dsimp [psiIso]; field_simp [hR0]
    rw [this]; exact div_ne_zero hp (mul_ne_zero two_ne_zero hR0)
  have hv_neg : blaschkeV1 (m / R / 2) (-1) = 4 * R / (2 * R + m) := by
    dsimp [blaschkeV1]
    have hnum : 1 - (m / R / 2) ^ 2 = (2 * R - m) * (2 * R + m) / (4 * R ^ 2) := by
      field_simp [hR0]; ring
    have hden : 1 - 2 * (m / R / 2) * (-1) + (m / R / 2) ^ 2 = (2 * R + m) ^ 2 / (4 * R ^ 2) := by
      field_simp [hR0]; ring
    rw [hnum, hden, div_div_div_cancel_right₀ (by positivity : (4 * R ^ 2) ≠ 0)]
    field_simp [hp]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hv_neg]; dsimp [psiIso]; field_simp [hR0, hp]; ring
  · intro hm
    have hv_pos : blaschkeV1 (m / R / 2) 1 = 4 * R / (2 * R - m) := by
      dsimp [blaschkeV1]
      have hnum : 1 - (m / R / 2) ^ 2 = (2 * R - m) * (2 * R + m) / (4 * R ^ 2) := by
        field_simp [hR0]; ring
      have hden : 1 - 2 * (m / R / 2) * 1 + (m / R / 2) ^ 2 = (2 * R - m) ^ 2 / (4 * R ^ 2) := by
        field_simp [hR0]; ring
      rw [hnum, hden, div_div_div_cancel_right₀ (by positivity : (4 * R ^ 2) ≠ 0)]
      field_simp [hm]; ring
    rw [hv_neg, hv_pos]; dsimp [lapseIso]; field_simp [hR0, hp, hm]
  · dsimp [psiIsoD1, psiIsoD2]; field_simp [hR0]; ring
  · intro _ hψ
    have hL := (lichnerowicz_3d_exact (psiIsoJet m R) R hR0 hψ).1
    rw [hL]; dsimp [psiIsoJet, psiIsoD1, psiIsoD2]; field_simp [hR0]; ring
  · dsimp [lapsePsiJet, lapseIso, lapseIsoD1, lapseIsoD2, psiIso, psiIsoD1, psiIsoD2]
    field_simp [hR0, hp]; ring

/-!
## Section 3: Exact 4D Vacuum Einstein `R_{μν} = 0`, Pullback, Einstein–Rosen & Kretschmann
-/

/-- Exact isotropic Schwarzschild metric jet `-N² dt² + ψ⁴ (dR² + R² dΩ²)`. -/
noncomputable def isoSchwarzMetric (m R : ℝ) : StaticSphMetric :=
  isoMetric (lapseIsoJet m R) (psiIsoJet m R) R

/-- Isotropic-to-Schwarzschild areal radius `r(R) = R * ψ(R)²`. -/
noncomputable def schwarzR (m R : ℝ) : ℝ := R * psiIso m R ^ 2

/-- Derivative `r'(R) = 1 - m² / (4 R²)`. -/
noncomputable def schwarzRD1 (m R : ℝ) : ℝ := 1 - m ^ 2 / (4 * R ^ 2)

/--
**Proved:** Exact 4D vacuum Einstein solution for ALL `R, m : ℝ` with `R ≠ 0`,
`2 * R + m ≠ 0`, and `2 * R - m ≠ 0`: all four diagonal Ricci components vanish identically
(both closed-form and directly via the `Fin 4` `ricciFromChristoffel` contraction for any
`sin θ ≠ 0`), along with the Ricci scalar and all mixed Einstein components.

**Intuition:** The isotropic Lichnerowicz metric with `N = (2R - m)/(2R + m)` and
`ψ = (2R + m)/(2R)` solves the full nonlinear 4D vacuum Einstein equations identically.
-/
@[unconditional]
theorem iso_schwarzschild_vacuum_einstein (R m θ : ℝ)
    (hR : R ≠ 0) (hp : 2 * R + m ≠ 0) (hm : 2 * R - m ≠ 0) (hsin : Real.sin θ ≠ 0) :
    let M := isoSchwarzMetric m R
    ricciTT M = 0 ∧
    ricciRR M = 0 ∧
    ricciThTh M = 0 ∧
    ricciPhPh M θ = 0 ∧
    ricciScalar4D M = 0 ∧
    einsteinTT M = 0 ∧
    einsteinRR M = 0 ∧
    einsteinThTh M = 0 ∧
    (∀ μ : Fin 4, ricciFromChristoffel M θ μ μ = 0) := by
  have hN0 : lapseIso m R ≠ 0 := by
    have : lapseIso m R = (2 * R - m) / (2 * R + m) := by dsimp [lapseIso]; field_simp [hR]
    rw [this]; exact div_ne_zero hm hp
  have hψ0 : psiIso m R ≠ 0 := by
    have : psiIso m R = (2 * R + m) / (2 * R) := by dsimp [psiIso]; field_simp [hR]
    rw [this]; exact div_ne_zero hp (mul_ne_zero two_ne_zero hR)
  have hA0 : (isoSchwarzMetric m R).A.val ≠ 0 := by
    dsimp [isoSchwarzMetric, isoMetric, sqJet, lapseIsoJet]; exact pow_ne_zero 2 hN0
  have hB0 : (isoSchwarzMetric m R).B.val ≠ 0 := by
    dsimp [isoSchwarzMetric, isoMetric, pow4Jet, psiIsoJet]; exact pow_ne_zero 4 hψ0
  have hC0 : (isoSchwarzMetric m R).C.val ≠ 0 := by
    dsimp [isoSchwarzMetric, isoMetric, r2Pow4Jet, psiIsoJet]
    exact mul_ne_zero (pow_ne_zero 2 hR) (pow_ne_zero 4 hψ0)
  have hRtt : ricciTT (isoSchwarzMetric m R) = 0 := by
    dsimp [ricciTT, isoSchwarzMetric, isoMetric, sqJet, pow4Jet, r2Pow4Jet,
      lapseIsoJet, psiIsoJet, lapseIso, lapseIsoD1, lapseIsoD2, psiIso, psiIsoD1, psiIsoD2]
    field_simp [hR, hp, hm]; ring
  have hRRR : ricciRR (isoSchwarzMetric m R) = 0 := by
    dsimp [ricciRR, isoSchwarzMetric, isoMetric, sqJet, pow4Jet, r2Pow4Jet,
      lapseIsoJet, psiIsoJet, lapseIso, lapseIsoD1, lapseIsoD2, psiIso, psiIsoD1, psiIsoD2]
    field_simp [hR, hp, hm]; ring
  have hRth : ricciThTh (isoSchwarzMetric m R) = 0 := by
    dsimp [ricciThTh, isoSchwarzMetric, isoMetric, sqJet, pow4Jet, r2Pow4Jet,
      lapseIsoJet, psiIsoJet, lapseIso, lapseIsoD1, lapseIsoD2, psiIso, psiIsoD1, psiIsoD2]
    field_simp [hR, hp, hm]; ring
  have hRph : ricciPhPh (isoSchwarzMetric m R) θ = 0 := by simp [ricciPhPh, hRth]
  have hRs : ricciScalar4D (isoSchwarzMetric m R) = 0 := by
    simp [ricciScalar4D, hRtt, hRRR, hRth]
  have hGtt : einsteinTT (isoSchwarzMetric m R) = 0 := by simp [einsteinTT, hRtt, hRs]
  have hGRR : einsteinRR (isoSchwarzMetric m R) = 0 := by simp [einsteinRR, hRRR, hRs]
  have hGth : einsteinThTh (isoSchwarzMetric m R) = 0 := by simp [einsteinThTh, hRth, hRs]
  have hChr := ricciFromChristoffel_eq_diag (isoSchwarzMetric m R) θ hA0 hB0 hC0 hsin
  refine ⟨hRtt, hRRR, hRth, hRph, hRs, hGtt, hGRR, hGth, ?_⟩
  intro μ
  fin_cases μ
  · exact hChr.1.trans hRtt
  · exact hChr.2.1.trans hRRR
  · exact hChr.2.2.1.trans hRth
  · exact hChr.2.2.2.1.trans hRph

/--
**Proved:** Exact isotropic-to-Schwarzschild pullback, `HasDerivAt` certificate for `r'(R)`,
and exact Einstein–Rosen inversion symmetry `R ↦ m² / (4 R)` fixing `r` and `N²` while flipping
`N ↦ -N`.

**Intuition:** Exhibits the exact two-sheeted Einstein–Rosen geometry across the horizon
`R = m / 2`, where `r(R) = 2 m` is minimal and the lapse changes sign.
-/
@[unconditional]
theorem schwarzschild_pullback_and_einstein_rosen (R m : ℝ)
    (hR : R ≠ 0) (hp : 2 * R + m ≠ 0) (hm : 2 * R - m ≠ 0) :
    HasDerivAt (schwarzR m) (schwarzRD1 m R) R ∧
    1 - 2 * m / schwarzR m R = lapseIso m R ^ 2 ∧
    (1 - 2 * m / schwarzR m R)⁻¹ * schwarzRD1 m R ^ 2 = psiIso m R ^ 4 ∧
    (m ≠ 0 →
      schwarzR m (m ^ 2 / (4 * R)) = schwarzR m R ∧
      lapseIso m (m ^ 2 / (4 * R)) = -lapseIso m R ∧
      lapseIso m (m ^ 2 / (4 * R)) ^ 2 = lapseIso m R ^ 2) := by
  have h2R : 2 * R ≠ 0 := mul_ne_zero two_ne_zero hR
  have hsr_eq : schwarzR m R = (2 * R + m) ^ 2 / (4 * R) := by
    dsimp [schwarzR, psiIso]; field_simp [hR]; ring
  have hr_deriv : HasDerivAt (schwarzR m) (schwarzRD1 m R) R := by
    have hψ1 : HasDerivAt (psiIso m) (psiIsoD1 m R) R :=
      (iso_jets_hasDerivAt m R hR hp).1.hd1
    exact ((hasDerivAt_id R).mul (hψ1.pow 2)).congr_deriv
      (by dsimp [schwarzRD1, psiIso, psiIsoD1]; field_simp [hR]; ring)
  refine ⟨hr_deriv, ?_, ?_, ?_⟩
  · rw [hsr_eq, show lapseIso m R = (2 * R - m) / (2 * R + m) by dsimp [lapseIso]; field_simp [hR]]
    field_simp [hR, hp]; ring
  · rw [hsr_eq]
    have hden_s : (2 * R + m) ^ 2 ≠ 0 := pow_ne_zero 2 hp
    have h1 : 1 - 2 * m / ((2 * R + m) ^ 2 / (4 * R)) = (2 * R - m) ^ 2 / (2 * R + m) ^ 2 := by
      field_simp [hR, hp, hden_s]; ring
    rw [h1]; dsimp [schwarzRD1, psiIso]; field_simp [hR, hp, hm, hden_s]; ring
  · intro hm0
    have hER_r : schwarzR m (m ^ 2 / (4 * R)) = schwarzR m R := by
      dsimp [schwarzR, psiIso]; field_simp [hR, hm0]; ring
    have hER_N : lapseIso m (m ^ 2 / (4 * R)) = -lapseIso m R := by
      have hRi : m ^ 2 / (4 * R) ≠ 0 :=
        div_ne_zero (pow_ne_zero 2 hm0) (mul_ne_zero (by norm_num) hR)
      have h1 : lapseIso m (m ^ 2 / (4 * R)) =
          (2 * (m ^ 2 / (4 * R)) - m) / (2 * (m ^ 2 / (4 * R)) + m) := by
        dsimp [lapseIso]; field_simp [hRi]
      have hnum : 2 * (m ^ 2 / (4 * R)) - m = m * (m - 2 * R) / (2 * R) := by
        field_simp [hR]; ring
      have hden : 2 * (m ^ 2 / (4 * R)) + m = m * (2 * R + m) / (2 * R) := by
        field_simp [hR]; ring
      rw [h1, hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero hR),
        show lapseIso m R = (2 * R - m) / (2 * R + m) by dsimp [lapseIso]; field_simp [hR]]
      field_simp [hp, hm0]; ring
    exact ⟨hER_r, hER_N, by rw [hER_N]; ring⟩

/--
**Proved:** Exact 4D Kretschmann curvature scalar of the isotropic Schwarzschild metric:
`K = 48 m² / r(R)⁶ = 48 m² / (R⁶ ψ(R)¹²) = 196608 R⁶ m² / (2 R + m)¹²`, plus a negative
control showing `48 m² / r⁶ ≠ 48 m² / r¹²` whenever `m ≠ 0`, `r > 0`, and `r ≠ 1`.

**Intuition:** Confirms the invariant curvature singularity at `r = 0` (`K ~ 48 m² / r⁶`, not
`r⁻¹²`) and regularity at the isotropic horizon `2 R = m` (`r = 2 m`, `K = 3 / (4 m⁴)`).
-/
@[unconditional]
theorem iso_schwarzschild_kretschmann (R m : ℝ)
    (hR : R ≠ 0) (hp : 2 * R + m ≠ 0) (hm : 2 * R - m ≠ 0) :
    kretschmann4D (isoSchwarzMetric m R) = 48 * m ^ 2 / schwarzR m R ^ 6 ∧
    kretschmann4D (isoSchwarzMetric m R) = 48 * m ^ 2 / (R ^ 6 * psiIso m R ^ 12) ∧
    kretschmann4D (isoSchwarzMetric m R) = 196608 * R ^ 6 * m ^ 2 / (2 * R + m) ^ 12 ∧
    (m ≠ 0 → 0 < schwarzR m R → schwarzR m R ≠ 1 →
      48 * m ^ 2 / schwarzR m R ^ 6 ≠ 48 * m ^ 2 / schwarzR m R ^ 12) := by
  have h1 : kretschmann4D (isoSchwarzMetric m R) = 196608 * R ^ 6 * m ^ 2 / (2 * R + m) ^ 12 := by
    dsimp [kretschmann4D, secTR, secTTh, secRTh, secThPh, isoSchwarzMetric, isoMetric,
      sqJet, pow4Jet, r2Pow4Jet, lapseIsoJet, psiIsoJet,
      lapseIso, lapseIsoD1, lapseIsoD2, psiIso, psiIsoD1, psiIsoD2]
    field_simp [hR, hp, hm]; ring
  have h2 : 48 * m ^ 2 / schwarzR m R ^ 6 = 196608 * R ^ 6 * m ^ 2 / (2 * R + m) ^ 12 := by
    dsimp [schwarzR, psiIso]; field_simp [hR, hp]; ring
  have h3 : 48 * m ^ 2 / (R ^ 6 * psiIso m R ^ 12) =
      196608 * R ^ 6 * m ^ 2 / (2 * R + m) ^ 12 := by
    dsimp [psiIso]; field_simp [hR, hp]; ring
  refine ⟨h1.trans h2.symm, h1.trans h3.symm, h1, ?_⟩
  intro hm0 hrpos hr1 heq
  have hr6 : schwarzR m R ^ 6 ≠ 0 := ne_of_gt (pow_pos hrpos 6)
  have hr12 : schwarzR m R ^ 12 ≠ 0 := ne_of_gt (pow_pos hrpos 12)
  have hmul : 48 * m ^ 2 * schwarzR m R ^ 12 = 48 * m ^ 2 * schwarzR m R ^ 6 := by
    have := congrArg (fun x => x * (schwarzR m R ^ 6 * schwarzR m R ^ 12)) heq
    have hs1 : 48 * m ^ 2 / schwarzR m R ^ 6 * (schwarzR m R ^ 6 * schwarzR m R ^ 12) =
        48 * m ^ 2 * schwarzR m R ^ 12 := by field_simp [hr6]
    have hs2 : 48 * m ^ 2 / schwarzR m R ^ 12 * (schwarzR m R ^ 6 * schwarzR m R ^ 12) =
        48 * m ^ 2 * schwarzR m R ^ 6 := by field_simp [hr12]
    linarith
  have hpow : schwarzR m R ^ 6 = 1 := by
    have h48 : 48 * m ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hm0)
    have hsub : 48 * m ^ 2 * schwarzR m R ^ 6 * (schwarzR m R ^ 6 - 1) = 0 := by
      linear_combination hmul
    have := (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero h48 hr6)
    linarith
  have : schwarzR m R = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [pow_lt_one₀ hrpos.le hlt (by norm_num : 6 ≠ 0)]
    · linarith [one_lt_pow₀ hgt (by norm_num : 6 ≠ 0)]
  exact hr1 this

/-!
## Section 4: Exact 2PN Einstein-Violation Negative Controls (Naive Reciprocal Cure & Wrong-Mass Control)
-/

/-- Naive full isotropic metric `A = N²`, `B = N⁻²`, `C = R² N⁻²`. -/
noncomputable def naiveIsoMetric (m R : ℝ) : StaticSphMetric :=
  ⟨sqJet (lapseIsoJet m R), invSqJet (lapseIsoJet m R), r2InvSqJet R (lapseIsoJet m R)⟩

/-- Wrong-mass conformal factor `ψ_wrong(R) = 1 + m / R` (twice the Schwarzschild coefficient). -/
noncomputable def psiWrongJet (m R : ℝ) : RadialJet2 :=
  ⟨1 + m / R, -m / R ^ 2, 2 * m / R ^ 3⟩

/-- Wrong-mass metric `A = N²`, `B = ψ_wrong⁴`, `C = R² ψ_wrong⁴`. -/
noncomputable def wrongMassMetric (m R : ℝ) : StaticSphMetric :=
  isoMetric (lapseIsoJet m R) (psiWrongJet m R) R

/--
**Proved:** Exact closed-form Einstein violations of the naive isotropic metric
`-N² dt² + N⁻² (dR² + R² dΩ²)` for all `R ≠ 0`, `2 R + m ≠ 0`, `2 R - m ≠ 0`:
- `R_{tt} = -8 m³ (2 R - m)² / (R (2 R + m)⁶)` (vanishes at `O(u²)`, nonzero at `O(u³)`),
- `G^t_t = 16 m² (R + m) / (R (2 R + m)⁴)` (strictly `> 0` for `R > 0, m > 0`),
- `G^R_R = -16 m² / (2 R + m)⁴` (strictly `< 0` for `m ≠ 0`),
- `G^θ_θ = 16 m² / (2 R + m)⁴ = -G^R_R`.

**Intuition:** Replacing `ψ⁴` by `N⁻²` introduces the `-½ u²` spatial defect and produces an
exact non-zero effective stress-energy tensor starting at `O(u² / R²)` with `G^t_t > 0` and
`G^R_R = -G^θ_θ < 0`.
-/
@[unconditional]
theorem naive_isotropic_einstein_violations (R m : ℝ)
    (hR : R ≠ 0) (hp : 2 * R + m ≠ 0) (hm : 2 * R - m ≠ 0) :
    let M := naiveIsoMetric m R
    ricciTT M = -8 * m ^ 3 * (2 * R - m) ^ 2 / (R * (2 * R + m) ^ 6) ∧
    einsteinTT M = 16 * m ^ 2 * (R + m) / (R * (2 * R + m) ^ 4) ∧
    einsteinRR M = -16 * m ^ 2 / (2 * R + m) ^ 4 ∧
    einsteinThTh M = 16 * m ^ 2 / (2 * R + m) ^ 4 ∧
    einsteinThTh M = -einsteinRR M ∧
    (0 < R → 0 < m → 0 < einsteinTT M) ∧
    (m ≠ 0 → einsteinRR M < 0 ∧ ricciTT M ≠ 0) := by
  have hRtt : ricciTT (naiveIsoMetric m R) =
      -8 * m ^ 3 * (2 * R - m) ^ 2 / (R * (2 * R + m) ^ 6) := by
    dsimp [ricciTT, naiveIsoMetric, sqJet, invSqJet, r2InvSqJet,
      lapseIsoJet, lapseIso, lapseIsoD1, lapseIsoD2]
    field_simp [hR, hp, hm]; ring
  have hRRR : ricciRR (naiveIsoMetric m R) =
      -8 * m ^ 2 * (4 * R + m) / (R * (2 * R - m) ^ 2 * (2 * R + m) ^ 2) := by
    dsimp [ricciRR, naiveIsoMetric, sqJet, invSqJet, r2InvSqJet,
      lapseIsoJet, lapseIso, lapseIsoD1, lapseIsoD2]
    field_simp [hR, hp, hm]; ring
  have hRth : ricciThTh (naiveIsoMetric m R) =
      -8 * R * m ^ 3 / ((2 * R - m) ^ 2 * (2 * R + m) ^ 2) := by
    dsimp [ricciThTh, naiveIsoMetric, sqJet, invSqJet, r2InvSqJet,
      lapseIsoJet, lapseIso, lapseIsoD1, lapseIsoD2]
    field_simp [hR, hp, hm]; ring
  have hNeq : lapseIso m R = (2 * R - m) / (2 * R + m) := by dsimp [lapseIso]; field_simp [hR]
  have hRs : ricciScalar4D (naiveIsoMetric m R) = -16 * m ^ 2 / (R * (2 * R + m) ^ 3) := by
    dsimp [ricciScalar4D]; rw [hRtt, hRRR, hRth]
    dsimp [naiveIsoMetric, sqJet, invSqJet, r2InvSqJet, lapseIsoJet]; rw [hNeq]
    field_simp [hR, hp, hm]; ring
  have hGtt : einsteinTT (naiveIsoMetric m R) =
      16 * m ^ 2 * (R + m) / (R * (2 * R + m) ^ 4) := by
    dsimp [einsteinTT]; rw [hRtt, hRs]
    dsimp [naiveIsoMetric, sqJet, lapseIsoJet]; rw [hNeq]
    field_simp [hR, hp, hm]; ring
  have hBinv : (lapseIso m R)⁻¹ ^ 2 = (2 * R + m) ^ 2 / (2 * R - m) ^ 2 := by
    rw [hNeq, inv_div, div_pow]
  have hm' : R * 2 - m ≠ 0 := by rwa [mul_comm]
  have hGRR : einsteinRR (naiveIsoMetric m R) =
      -16 * m ^ 2 / (2 * R + m) ^ 4 := by
    have hD : (2 * R + m) ^ 4 ≠ 0 := pow_ne_zero 4 hp
    have ht1 : ricciRR (naiveIsoMetric m R) / (naiveIsoMetric m R).B.val =
        -8 * m ^ 2 * (4 * R + m) / (R * (2 * R + m) ^ 4) := by
      rw [hRRR]; dsimp [naiveIsoMetric, invSqJet, lapseIsoJet]; rw [hBinv]
      field_simp [hR, hp, hm, hm']
    dsimp [einsteinRR]; rw [ht1, hRs]; field_simp [hR, hp, hD]; ring
  have hGth : einsteinThTh (naiveIsoMetric m R) =
      16 * m ^ 2 / (2 * R + m) ^ 4 := by
    have hD : (2 * R + m) ^ 4 ≠ 0 := pow_ne_zero 4 hp
    have ht1 : ricciThTh (naiveIsoMetric m R) / (naiveIsoMetric m R).C.val =
        -8 * m ^ 3 / (R * (2 * R + m) ^ 4) := by
      rw [hRth]; dsimp [naiveIsoMetric, r2InvSqJet, lapseIsoJet]; rw [hNeq]
      have hsq : R ^ 2 / ((2 * R - m) / (2 * R + m)) ^ 2 =
          R ^ 2 * (2 * R + m) ^ 2 / (2 * R - m) ^ 2 := by
        field_simp [hp, hm]
      rw [hsq]; field_simp [hR, hp, hm, hm']
    dsimp [einsteinThTh]; rw [ht1, hRs]; field_simp [hR, hp, hD]; ring
  refine ⟨hRtt, hGtt, hGRR, hGth, by rw [hGth, hGRR]; ring, ?_, ?_⟩
  · intro hRp hmp; rw [hGtt]
    exact div_pos (mul_pos (mul_pos (by norm_num) (pow_pos hmp 2)) (by linarith))
      (mul_pos hRp (pow_pos (by linarith) 4))
  · intro hm0
    refine ⟨?_, ?_⟩
    · rw [hGRR]
      have hnum : -16 * m ^ 2 < 0 := by linarith [sq_pos_of_ne_zero hm0]
      have hden : 0 < (2 * R + m) ^ 4 := by
        have : (2 * R + m) ^ 4 = ((2 * R + m) ^ 2) ^ 2 := by ring
        rw [this]; exact sq_pos_of_ne_zero (pow_ne_zero 2 hp)
      exact div_neg_of_neg_of_pos hnum hden
    · rw [hRtt]
      apply div_ne_zero
      · exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hm0)) (pow_ne_zero 2 hm)
      · exact mul_ne_zero hR (pow_ne_zero 6 hp)

/--
**Proved:** Exact wrong-mass negative control `ψ_wrong = 1 + m / R` with `N = (2R - m)/(2R + m)`
satisfies BOTH `R^(3) = 0` and the ADM Hamiltonian constraint `G^t_t = 0` identically, while
violating `R_{tt}` at leading order `-m² / R⁴` and `G^R_R` at leading order `-2 m / R³`.

**Intuition:** Shows that spatial scalar flatness (`R^(3) = 0`, `G^t_t = 0`) alone does not fix
the mass coefficient in `ψ`; the exact 4D equations `R_{tt} = G^R_R = 0` force `m/(2R)`.
-/
@[unconditional]
theorem wrong_mass_control_violations (R m : ℝ)
    (hR : R ≠ 0) (hRm : R + m ≠ 0) (hp : 2 * R + m ≠ 0) (hm : 2 * R - m ≠ 0) :
    let M := wrongMassMetric m R
    ricciScalar3D (pow4Jet (psiWrongJet m R)) (r2Pow4Jet R (psiWrongJet m R)) = 0 ∧
    einsteinTT M = 0 ∧
    ricciTT M = -8 * R ^ 4 * m ^ 2 * (2 * R - m) / ((R + m) ^ 5 * (2 * R + m) ^ 4) ∧
    einsteinRR M = -4 * R ^ 3 * m * (2 * R ^ 2 + m ^ 2) /
      ((2 * R - m) * (R + m) ^ 6 * (2 * R + m)) ∧
    einsteinThTh M = 2 * R ^ 3 * m * (2 * R ^ 2 - m ^ 2) /
      ((R + m) ^ 6 * (2 * R + m) ^ 2) ∧
    (m ≠ 0 → ricciTT M ≠ 0 ∧ einsteinRR M ≠ 0) := by
  have hψw : (psiWrongJet m R).val ≠ 0 := by
    have : (psiWrongJet m R).val = (R + m) / R := by dsimp [psiWrongJet]; field_simp [hR]
    rw [this]; exact div_ne_zero hRm hR
  have hR3 : ricciScalar3D (pow4Jet (psiWrongJet m R)) (r2Pow4Jet R (psiWrongJet m R)) = 0 := by
    rw [(lichnerowicz_3d_exact (psiWrongJet m R) R hR hψw).1]
    dsimp [psiWrongJet]; field_simp [hR]; ring
  have hRtt : ricciTT (wrongMassMetric m R) =
      -8 * R ^ 4 * m ^ 2 * (2 * R - m) / ((R + m) ^ 5 * (2 * R + m) ^ 4) := by
    dsimp [ricciTT, wrongMassMetric, isoMetric, sqJet, pow4Jet, r2Pow4Jet,
      lapseIsoJet, psiWrongJet, lapseIso, lapseIsoD1, lapseIsoD2]
    field_simp [hR, hRm, hp, hm]; ring
  have hRRR : ricciRR (wrongMassMetric m R) =
      -4 * m * (4 * R ^ 3 + m ^ 3) /
        (R * (2 * R - m) * (R + m) ^ 2 * (2 * R + m) ^ 2) := by
    dsimp [ricciRR, wrongMassMetric, isoMetric, sqJet, pow4Jet, r2Pow4Jet,
      lapseIsoJet, psiWrongJet, lapseIso, lapseIsoD1, lapseIsoD2]
    field_simp [hR, hRm, hp, hm]; ring
  have hRth : ricciThTh (wrongMassMetric m R) =
      2 * R * m * (2 * R ^ 2 + m ^ 2) /
        ((2 * R - m) * (R + m) ^ 2 * (2 * R + m)) := by
    dsimp [ricciThTh, wrongMassMetric, isoMetric, sqJet, pow4Jet, r2Pow4Jet,
      lapseIsoJet, psiWrongJet, lapseIso, lapseIsoD1, lapseIsoD2]
    field_simp [hR, hRm, hp, hm]; ring
  have hNeq : lapseIso m R = (2 * R - m) / (2 * R + m) := by dsimp [lapseIso]; field_simp [hR]
  have hPeq : (psiWrongJet m R).val = (R + m) / R := by dsimp [psiWrongJet]; field_simp [hR]
  have hRs : ricciScalar4D (wrongMassMetric m R) =
      16 * R ^ 4 * m ^ 2 / ((R + m) ^ 5 * (2 * R + m) ^ 2 * (2 * R - m)) := by
    dsimp [ricciScalar4D]; rw [hRtt, hRRR, hRth]
    dsimp [wrongMassMetric, isoMetric, sqJet, pow4Jet, r2Pow4Jet, lapseIsoJet]
    rw [hNeq, hPeq]; field_simp [hR, hRm, hp, hm]; ring
  have hGtt : einsteinTT (wrongMassMetric m R) = 0 := by
    dsimp [einsteinTT]; rw [hRtt, hRs]
    dsimp [wrongMassMetric, isoMetric, sqJet, lapseIsoJet]; rw [hNeq]
    field_simp [hR, hRm, hp, hm]; ring
  have hGRR : einsteinRR (wrongMassMetric m R) =
      -4 * R ^ 3 * m * (2 * R ^ 2 + m ^ 2) /
        ((2 * R - m) * (R + m) ^ 6 * (2 * R + m)) := by
    have ht1 : ricciRR (wrongMassMetric m R) / (wrongMassMetric m R).B.val =
        -4 * R ^ 3 * m * (4 * R ^ 3 + m ^ 3) /
          ((2 * R - m) * (R + m) ^ 6 * (2 * R + m) ^ 2) := by
      rw [hRRR]; dsimp [wrongMassMetric, isoMetric, pow4Jet]; rw [hPeq]
      field_simp [hR, hRm, hp, hm]
    have ht2 : ricciScalar4D (wrongMassMetric m R) / 2 =
        8 * R ^ 4 * m ^ 2 * (R + m) /
          ((2 * R - m) * (R + m) ^ 6 * (2 * R + m) ^ 2) := by
      rw [hRs]; field_simp [hRm, hp, hm]; ring
    dsimp [einsteinRR]; rw [ht1, ht2, ← sub_div]
    rw [div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hm (pow_ne_zero 6 hRm)) (pow_ne_zero 2 hp))
      (mul_ne_zero (mul_ne_zero hm (pow_ne_zero 6 hRm)) hp)]
    ring
  have hGth : einsteinThTh (wrongMassMetric m R) =
      2 * R ^ 3 * m * (2 * R ^ 2 - m ^ 2) /
        ((R + m) ^ 6 * (2 * R + m) ^ 2) := by
    dsimp [einsteinThTh]; rw [hRth, hRs]
    dsimp [wrongMassMetric, isoMetric, r2Pow4Jet, lapseIsoJet]; rw [hPeq]
    field_simp [hR, hRm, hp, hm]; ring
  refine ⟨hR3, hGtt, hRtt, hGRR, hGth, ?_⟩
  intro hm0
  refine ⟨?_, ?_⟩
  · rw [hRtt]
    apply div_ne_zero
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hR))
        (pow_ne_zero 2 hm0)) hm
    · exact mul_ne_zero (pow_ne_zero 5 hRm) (pow_ne_zero 4 hp)
  · rw [hGRR]
    have hpos : 2 * R ^ 2 + m ^ 2 ≠ 0 := by
      have : 0 < 2 * R ^ 2 + m ^ 2 := by
        linarith [sq_pos_of_ne_zero hR, sq_pos_of_ne_zero hm0]
      exact ne_of_gt this
    apply div_ne_zero
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hR)) hm0) hpos
    · exact mul_ne_zero (mul_ne_zero hm (pow_ne_zero 6 hRm)) hp

/-!
## Section 5: Exact Discrete 3D & 2D Harmonic Gauss-Flux Theorem on `[-N, N]^d`
-/

/-- Discrete 1D interval box `[-N, N] ⊂ ℤ`. -/
def box1 (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Discrete 2D cube `[-N, N]² ⊂ ℤ²`. -/
def box2 (N : ℕ) : Finset (ℤ × ℤ) := box1 N ×ˢ box1 N

/-- Discrete 3D cube `[-N, N]³ ⊂ ℤ³`. -/
def box3 (N : ℕ) : Finset (ℤ × ℤ × ℤ) := box1 N ×ˢ (box1 N ×ˢ box1 N)

/-- Discrete 1D negative Laplacian `(-Δ₁ f)(i) = (f i - f (i + 1)) + (f i - f (i - 1))`. -/
def negLap1 (f : ℤ → ℚ) (i : ℤ) : ℚ :=
  (f i - f (i + 1)) + (f i - f (i - 1))

/-- Outgoing 1D boundary flux across `∂[-N, N]`. -/
def flux1 (N : ℕ) (f : ℤ → ℚ) : ℚ :=
  (f (N : ℤ) - f ((N : ℤ) + 1)) + (f (-(N : ℤ)) - f (-(N : ℤ) - 1))

/-- Discrete 2D negative Laplacian `(-Δ₂ f)(x, y)`. -/
def negLap2 (f : ℤ × ℤ → ℚ) (p : ℤ × ℤ) : ℚ :=
  4 * f p - (f (p.1 + 1, p.2) + f (p.1 - 1, p.2) + f (p.1, p.2 + 1) + f (p.1, p.2 - 1))

/-- Oriented boundary flux of `f` across the `4 (2 N + 1)` outgoing edges of `∂[-N, N]²`. -/
def boundaryFlux2 (N : ℕ) (f : ℤ × ℤ → ℚ) : ℚ :=
  ∑ y ∈ box1 N, flux1 N (fun i => f (i, y)) +
  ∑ x ∈ box1 N, flux1 N (fun j => f (x, j))

/-- Discrete 3D negative Laplacian `(-Δ₃ f)(x, y, z)`. -/
def negLap3 (f : ℤ × ℤ × ℤ → ℚ) (p : ℤ × ℤ × ℤ) : ℚ :=
  6 * f p - (f (p.1 + 1, p.2.1, p.2.2) + f (p.1 - 1, p.2.1, p.2.2) +
             f (p.1, p.2.1 + 1, p.2.2) + f (p.1, p.2.1 - 1, p.2.2) +
             f (p.1, p.2.1, p.2.2 + 1) + f (p.1, p.2.1, p.2.2 - 1))

/-- Oriented boundary flux of `f` across the `6 (2 N + 1)²` outgoing edges of `∂[-N, N]³`. -/
def boundaryFlux3 (N : ℕ) (f : ℤ × ℤ × ℤ → ℚ) : ℚ :=
  ∑ y ∈ box1 N, ∑ z ∈ box1 N, flux1 N (fun i => f (i, y, z)) +
  ∑ x ∈ box1 N, ∑ z ∈ box1 N, flux1 N (fun j => f (x, j, z)) +
  ∑ x ∈ box1 N, ∑ y ∈ box1 N, flux1 N (fun k => f (x, y, k))

/-- Exact 1D discrete Gauss-flux telescoping identity on `[-N, N]`. -/
theorem discrete_gauss_flux_1d (N : ℕ) (f : ℤ → ℚ) :
    ∑ i ∈ box1 N, negLap1 f i = flux1 N f := by
  induction N with
  | zero =>
    simp [box1, negLap1, flux1]
  | succ k ih =>
    have hlo : -((k + 1 : ℕ) : ℤ) ∉ box1 k := by simp [box1]
    have hhi : ((k + 1 : ℕ) : ℤ) ∉ insert (-((k + 1 : ℕ) : ℤ)) (box1 k) := by simp [box1]; omega
    have hbox : box1 (k + 1) =
        insert ((k + 1 : ℕ) : ℤ) (insert (-((k + 1 : ℕ) : ℤ)) (box1 k)) := by
      ext x; simp [box1]; omega
    rw [hbox, Finset.sum_insert hhi, Finset.sum_insert hlo, ih]
    simp [negLap1, flux1]
    ring_nf

/-- Cardinality of `[-N, N]`. -/
theorem card_box1 (N : ℕ) : (box1 N).card = 2 * N + 1 := by
  simp [box1, Int.card_Icc]; omega

/--
**Proved:** Exact discrete 2D harmonic Gauss-flux theorem for ALL `N : ℕ` and ALL
`f : ℤ × ℤ → ℚ`: the bulk sum of `(-Δ₂ f)` over `[-N, N]²` equals the oriented boundary flux
across all `4 (2 N + 1)` outgoing boundary edges.

**Intuition:** Purely discrete, smoothness-free exact Gauss law on every finite square `[-N, N]²`.
-/
@[unconditional]
theorem discrete_gauss_flux_2d (N : ℕ) (f : ℤ × ℤ → ℚ) :
    ∑ p ∈ box2 N, negLap2 f p = boundaryFlux2 N f := by
  have hsplit : ∀ p : ℤ × ℤ, negLap2 f p =
      negLap1 (fun i => f (i, p.2)) p.1 + negLap1 (fun j => f (p.1, j)) p.2 := by
    intro p; simp [negLap2, negLap1]; ring
  simp_rw [hsplit]
  rw [box2, Finset.sum_product]
  simp_rw [Finset.sum_add_distrib]
  have h1 : ∑ x ∈ box1 N, ∑ y ∈ box1 N, negLap1 (fun i => f (i, y)) x =
      ∑ y ∈ box1 N, flux1 N (fun i => f (i, y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => discrete_gauss_flux_1d N (fun i => f (i, y))
  have h2 : ∑ x ∈ box1 N, ∑ y ∈ box1 N, negLap1 (fun j => f (x, j)) y =
      ∑ x ∈ box1 N, flux1 N (fun j => f (x, j)) := by
    refine Finset.sum_congr rfl fun x _ => discrete_gauss_flux_1d N (fun j => f (x, j))
  rw [h1, h2, boundaryFlux2]

/--
**Proved:** Exact discrete 3D harmonic Gauss-flux theorem for ALL `N : ℕ` and ALL
`f : ℤ × ℤ × ℤ → ℚ`: the bulk sum of `(-Δ₃ f)` over `[-N, N]³` equals the oriented boundary
flux across all `6 (2 N + 1)²` outgoing boundary edges.

**Intuition:** Purely discrete, smoothness-free exact Gauss law on every finite cube `[-N, N]³`.
-/
@[unconditional]
theorem discrete_gauss_flux_3d (N : ℕ) (f : ℤ × ℤ × ℤ → ℚ) :
    ∑ p ∈ box3 N, negLap3 f p = boundaryFlux3 N f := by
  have hsplit : ∀ p : ℤ × ℤ × ℤ, negLap3 f p =
      negLap1 (fun i => f (i, p.2.1, p.2.2)) p.1 +
      negLap1 (fun j => f (p.1, j, p.2.2)) p.2.1 +
      negLap1 (fun k => f (p.1, p.2.1, k)) p.2.2 := by
    intro p; simp [negLap3, negLap1]; ring
  simp_rw [hsplit]
  rw [box3, Finset.sum_product]
  simp_rw [Finset.sum_product, Finset.sum_add_distrib]
  have h1 : ∑ x ∈ box1 N, ∑ y ∈ box1 N, ∑ z ∈ box1 N, negLap1 (fun i => f (i, y, z)) x =
      ∑ y ∈ box1 N, ∑ z ∈ box1 N, flux1 N (fun i => f (i, y, z)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => discrete_gauss_flux_1d N (fun i => f (i, y, z))
  have h2 : ∑ x ∈ box1 N, ∑ y ∈ box1 N, ∑ z ∈ box1 N, negLap1 (fun j => f (x, j, z)) y =
      ∑ x ∈ box1 N, ∑ z ∈ box1 N, flux1 N (fun j => f (x, j, z)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => discrete_gauss_flux_1d N (fun j => f (x, j, z))
  have h3 : ∑ x ∈ box1 N, ∑ y ∈ box1 N, ∑ z ∈ box1 N, negLap1 (fun k => f (x, y, k)) z =
      ∑ x ∈ box1 N, ∑ y ∈ box1 N, flux1 N (fun k => f (x, y, k)) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      discrete_gauss_flux_1d N (fun k => f (x, y, k))
  rw [h1, h2, h3, boundaryFlux3]

/-- Origin Kronecker delta `δ₀` on `ℤ²`. -/
def delta0_2d (p : ℤ × ℤ) : ℚ := if p = (0, 0) then 1 else 0

/-- Origin Kronecker delta `δ₀` on `ℤ³`. -/
def delta0_3d (p : ℤ × ℤ × ℤ) : ℚ := if p = (0, 0, 0) then 1 else 0

/--
**Proved:** Explicit boundary-edge counts (`4(2N+1)` in 2D, `6(2N+1)²` in 3D), exact unit-flux
Green-function witnesses (`∀ G, (∀ p, (-Δ_d G) p = δ₀ p) → boundaryFlux_d N G = 1` for every
`N : ℕ`), compact-support vanishing of `boundaryFlux_d N δ₀ = 0` for `N ≥ 1` (vs. `4` and `6`
at `N = 0`), and constant (`0`) and quadratic (`-6(2N+1)³`) controls.

**Intuition:** Every discrete Green's function of `-Δ₃` carries exact quantized unit flux
`1` across the boundary of every cube `[-N, N]³`, independent of `N`.
-/
@[unconditional]
theorem discrete_gauss_flux_witnesses_and_controls (N : ℕ) :
    2 * 2 * (box1 N).card = 4 * (2 * N + 1) ∧
    2 * 3 * (box1 N).card ^ 2 = 6 * (2 * N + 1) ^ 2 ∧
    (∀ G : ℤ × ℤ → ℚ, (∀ p, negLap2 G p = delta0_2d p) → boundaryFlux2 N G = 1) ∧
    (∀ G : ℤ × ℤ × ℤ → ℚ, (∀ p, negLap3 G p = delta0_3d p) → boundaryFlux3 N G = 1) ∧
    boundaryFlux3 0 delta0_3d = 6 ∧
    (1 ≤ N → boundaryFlux3 N delta0_3d = 0) ∧
    (∀ c : ℚ, boundaryFlux3 N (fun _ => c) = 0) ∧
    boundaryFlux3 N (fun p => (p.1 : ℚ) ^ 2 + (p.2.1 : ℚ) ^ 2 + (p.2.2 : ℚ) ^ 2) =
      -6 * ((2 * N + 1 : ℕ) : ℚ) ^ 3 := by
  have hc := card_box1 N
  have h0_2d : ((0 : ℤ), (0 : ℤ)) ∈ box2 N := by simp [box2, box1]
  have h0_3d : ((0 : ℤ), (0 : ℤ), (0 : ℤ)) ∈ box3 N := by simp [box3, box1]
  refine ⟨by rw [hc], by rw [hc], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G hG
    rw [← discrete_gauss_flux_2d N G]
    simp_rw [hG, delta0_2d]
    simp [h0_2d]
  · intro G hG
    rw [← discrete_gauss_flux_3d N G]
    simp_rw [hG, delta0_3d]
    simp [h0_3d]
  · simp [boundaryFlux3, flux1, box1, delta0_3d]; norm_num
  · intro hN
    simp only [boundaryFlux3, flux1, delta0_3d]
    have hlo : -(N : ℤ) ≠ 0 := by omega
    have hhp : (N : ℤ) + 1 ≠ 0 := by omega
    have hlm : -(N : ℤ) - 1 ≠ 0 := by omega
    have hN0 : N ≠ 0 := by omega
    simp [hN0, hlo, hhp, hlm]
  · intro c
    rw [← discrete_gauss_flux_3d N (fun _ => c)]
    simp [negLap3]; ring
  · rw [← discrete_gauss_flux_3d N]
    have hquad : ∀ p : ℤ × ℤ × ℤ,
        negLap3 (fun q => (q.1 : ℚ) ^ 2 + (q.2.1 : ℚ) ^ 2 + (q.2.2 : ℚ) ^ 2) p = -6 := by
      intro p; simp [negLap3]; ring
    simp_rw [hquad, Finset.sum_const, nsmul_eq_mul]
    rw [box3, Finset.card_product, Finset.card_product, hc]
    push_cast; ring

/-!
## Section 6: Master Headline Theorem
-/

/--
**Proved:** Unconditional (`𝒱 = ∅`) master theorem bundling:
1. Exact 3D Lichnerowicz scalar curvature identity `R^(3) = -8 ψ⁻⁵ (ψ'' + (2/R) ψ')` and
   Blaschke correspondence `ψ = 2 / v₁(u/2, -1)`, `N = v₁(u/2, -1) / v₁(u/2, 1)`;
2. Exact 4D vacuum Einstein solution `R_{tt} = R_{RR} = R_{θθ} = R_{φφ} = 0`, `R = 0`,
   `G^t_t = G^R_R = G^θ_θ = 0` (including the literal `Fin 4` Levi-Civita contraction),
   isotropic-to-Schwarzschild pullback, Einstein–Rosen inversion `R ↦ m² / (4 R)`, and
   Kretschmann scalar `K = 48 m² / r⁶`;
3. Exact 2PN Einstein-violation negative controls for the naive metric (`B = N⁻²`) and the
   wrong-mass control (`ψ_wrong = 1 + m / R`);
4. Exact discrete 2D and 3D harmonic Gauss-flux theorems on `[-N, N]^d` for all `N : ℕ`, with
   exact boundary-edge counts, unit-flux Green-function witness, and quadratic/constant controls.

**Intuition:** Unifies the Lichnerowicz cure of the naive `-½ u²` spatial defect, the exact 4D
Schwarzschild vacuum geometry, and discrete harmonic Gauss-flux quantization into one
kernel-verified theorem.
-/
@[unconditional]
theorem isotropic_einstein_lichnerowicz_blaschke_and_3d_harmonic_headline :
    (∀ (ψ : RadialJet2) (R : ℝ), R ≠ 0 → ψ.val ≠ 0 →
      ricciScalar3D (pow4Jet ψ) (r2Pow4Jet R ψ) = -8 * ψ.val⁻¹ ^ 5 * (ψ.d2 + 2 / R * ψ.d1) ∧
      (ricciScalar3D (pow4Jet ψ) (r2Pow4Jet R ψ) = 0 ↔ (rMulJet R ψ).d2 = 0)) ∧
    (∀ (R m : ℝ), 0 < R → 2 * R + m ≠ 0 →
      psiIso m R = 2 / blaschkeV1 (m / R / 2) (-1) ∧
      (2 * R - m ≠ 0 → lapseIso m R = blaschkeV1 (m / R / 2) (-1) / blaschkeV1 (m / R / 2) 1) ∧
      psiIsoD2 m R + 2 / R * psiIsoD1 m R = 0 ∧
      (lapsePsiJet m R).d2 + 2 / R * (lapsePsiJet m R).d1 = 0) ∧
    (∀ (R m θ : ℝ), R ≠ 0 → 2 * R + m ≠ 0 → 2 * R - m ≠ 0 → Real.sin θ ≠ 0 →
      let M := isoSchwarzMetric m R
      (∀ μ : Fin 4, ricciFromChristoffel M θ μ μ = 0) ∧
      ricciScalar4D M = 0 ∧
      einsteinTT M = 0 ∧ einsteinRR M = 0 ∧ einsteinThTh M = 0 ∧
      1 - 2 * m / schwarzR m R = lapseIso m R ^ 2 ∧
      (1 - 2 * m / schwarzR m R)⁻¹ * schwarzRD1 m R ^ 2 = psiIso m R ^ 4 ∧
      kretschmann4D M = 48 * m ^ 2 / schwarzR m R ^ 6) ∧
    (∀ (R m : ℝ), R ≠ 0 → 2 * R + m ≠ 0 → 2 * R - m ≠ 0 →
      let Mn := naiveIsoMetric m R
      ricciTT Mn = -8 * m ^ 3 * (2 * R - m) ^ 2 / (R * (2 * R + m) ^ 6) ∧
      einsteinTT Mn = 16 * m ^ 2 * (R + m) / (R * (2 * R + m) ^ 4) ∧
      einsteinRR Mn = -16 * m ^ 2 / (2 * R + m) ^ 4 ∧
      einsteinThTh Mn = -einsteinRR Mn) ∧
    (∀ (R m : ℝ), R ≠ 0 → R + m ≠ 0 → 2 * R + m ≠ 0 → 2 * R - m ≠ 0 →
      let Mw := wrongMassMetric m R
      ricciScalar3D (pow4Jet (psiWrongJet m R)) (r2Pow4Jet R (psiWrongJet m R)) = 0 ∧
      einsteinTT Mw = 0 ∧
      (m ≠ 0 → ricciTT Mw ≠ 0 ∧ einsteinRR Mw ≠ 0)) ∧
    (∀ (N : ℕ) (f : ℤ × ℤ × ℤ → ℚ),
      ∑ p ∈ box3 N, negLap3 f p = boundaryFlux3 N f) ∧
    (∀ (N : ℕ) (G : ℤ × ℤ × ℤ → ℚ),
      (∀ p, negLap3 G p = delta0_3d p) → boundaryFlux3 N G = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, discrete_gauss_flux_3d, ?_⟩
  · intro ψ R hR hψ
    have h := lichnerowicz_3d_exact ψ R hR hψ
    exact ⟨h.1, h.2.2⟩
  · intro R m hR hp
    have h := blaschke_correspondence_and_harmonicity R m hR hp
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · intro R m θ hR hp hm hsin
    have hv := iso_schwarzschild_vacuum_einstein R m θ hR hp hm hsin
    have hp_pull := schwarzschild_pullback_and_einstein_rosen R m hR hp hm
    have hk := iso_schwarzschild_kretschmann R m hR hp hm
    exact ⟨hv.2.2.2.2.2.2.2.2, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.1, hp_pull.2.1, hp_pull.2.2.1, hk.1⟩
  · intro R m hR hp hm
    have h := naive_isotropic_einstein_violations R m hR hp hm
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
  · intro R m hR hRm hp hm
    have h := wrong_mass_control_violations R m hR hRm hp hm
    exact ⟨h.1, h.2.1, h.2.2.2.2.2⟩
  · intro N G hG
    exact (discrete_gauss_flux_witnesses_and_controls N).2.2.2.1 G hG

end UniversalRelativityCert.Physics.IsotropicEinsteinLichnerowiczBlaschkeAnd3DHarmonic
