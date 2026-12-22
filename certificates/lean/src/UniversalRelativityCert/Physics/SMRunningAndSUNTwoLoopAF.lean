import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Physics.SO10AnomaliesAndGenerationAction

set_option autoImplicit false

/-!
# Standard Model 1-Loop Running and `SU(N)` 2-Loop Asymptotic Freedom

**Proved:** Establishes an unconditional Lean 4 formalisation of two exact rational and
asymptotic gauge-theory packages:
1. **Exact SM and MSSM 1-loop RG coefficients from `SO(10)` `16` traces:**
   Reusing `WeylMultiplet`, `totalDim`, and `so10Rep16` from
   `SO10AnomaliesAndGenerationAction`, proves that one complete `16` has Weyl dimension `16`,
   `tr(T₃²) = 2`, colour Dynkin sum `tr(T_color²) = 2`, `tr(Y²) = 10/3`, `tr(Q_em²) = 16/3`,
   GUT hypercharge normalisation `k₁ = 3/5`, and tree-level `sin²θ_W = 3/8`. Derives the SM
   1-loop beta coefficients `(41/10, -19/6, -7)` and MSSM coefficients `(33/5, 1, -3)`, the
   exact unification slope ratios `115/218` versus `5/7` (strict inequality, defect `285/1526`),
   uniform-shift invariance instantiated on vector-like `16 ⊕ 16̄` and `E₆'` `27 ⊕ 27̄`
   multiplets, and rigid negative controls (dropping `e^c` or adding a second Higgs doublet).
2. **Exact `SU(N)` Casimir ratio scaling and 2-loop asymptotic freedom:**
   For all `N ≥ 2` and flavour counts `n_f : ℕ`, proves the exact Casimir ratio
   `C_A(N) / C_F(N) = 2 N² / (N² - 1) > 2` with excess `2 / (N² - 1)`, strict decrease in `N`,
   explicit values `(8/3, 9/4, 32/15, 25/12)` for `N = 2..5`, and large-`N` limit `2`. Establishes
   the Lie-theoretic Casimir decompositions of `b₀(N, n_f)` and `b₁(N, n_f)`, the exact sign
   windows `0 < b₀ ↔ 2 n_f < 11 N` and `b₁ < 0 ↔ 34 N³ < n_f (13 N² - 3)`, Caswell–Banks–Zaks
   fixed-point existence, sign change, and strict decrease in `n_f`, and explicit `SU(3)` and
   `SU(2)` flavour witnesses.
3. **Headline conjunction:** `sm_running_and_sun_two_loop_af_headline`.

**Intuition:** Pairs the exact arithmetic invariants distinguishing SM from MSSM 1-loop
unification slopes with the universal rational structure of `SU(N)` Casimir ratios and 2-loop
asymptotic freedom, isolating the perturbative fixed-point window in one self-contained module.
-/

namespace UniversalRelativityCert.Physics.SMRunningAndSUNTwoLoopAF

open scoped BigOperators
open Filter Topology
open UniversalRelativityCert.Physics.SO10AnomaliesAndGenerationAction
  (WeylMultiplet totalDim so10Rep16)

/-!
## Section 1: Exact SM and MSSM 1-Loop RG Coefficients from `SO(10)` `16` Traces
-/

-- Weak-isospin trace tr(T₃²) summed over all multiplets.
def trT3Sq (rs : List WeylMultiplet) : ℚ :=
  (rs.map fun m => m.mult * m.d3 * m.T2).sum

-- Colour Dynkin-index sum S₂(SU(3)) over all multiplets.
def trTColorSq (rs : List WeylMultiplet) : ℚ :=
  (rs.map fun m => m.mult * m.T3 * m.d2).sum

-- Hypercharge trace tr(Y²) summed over all multiplets.
def trYSq (rs : List WeylMultiplet) : ℚ :=
  (rs.map fun m => m.mult * m.d3 * m.d2 * m.Y ^ 2).sum

-- Electric-charge trace tr(Q_em²) with Q_em = T₃ + Y.
def trQemSq (rs : List WeylMultiplet) : ℚ :=
  (rs.map fun m =>
    if m.d2 = 2 then
      m.mult * m.d3 * ((1 / 2 + m.Y) ^ 2 + (-1 / 2 + m.Y) ^ 2)
    else
      m.mult * m.d3 * m.Y ^ 2).sum

-- GUT hypercharge normalisation factor k₁ = tr(T₃²) / tr(Y²).
def gutK1 (rs : List WeylMultiplet) : ℚ :=
  trT3Sq rs / trYSq rs

-- Tree-level weak mixing angle sin²θ_W = k₁ / (1 + k₁).
def sin2ThetaW (k1 : ℚ) : ℚ :=
  k1 / (1 + k1)

-- One SO(10) vector 10 = 5 ⊕ 5̄ decomposed under SU(3) × SU(2) × U(1)_Y (A3 := 0, BL := 0).
def so10Ten : List WeylMultiplet :=
  [ ⟨1, 3, 1, 0, 1 / 2, 0,     -1 / 3, 0⟩,
    ⟨1, 3, 1, 0, 1 / 2, 0,      1 / 3, 0⟩,
    ⟨1, 1, 2, 0, 0,     1 / 2,  1 / 2, 0⟩,
    ⟨1, 1, 2, 0, 0,     1 / 2, -1 / 2, 0⟩ ]

-- One complete E₆' fundamental 27 = 16 ⊕ 10 ⊕ 1.
def e6TwentySeven : List WeylMultiplet :=
  so10Rep16 ++ so10Ten ++ [⟨1, 1, 1, 0, 0, 0, 0, 0⟩]

-- Negative-control multiplet list obtained by dropping e^c (Y = 1) from so10Rep16.
def so10SixteenDropE : List WeylMultiplet :=
  so10Rep16.filter fun m => !(m.Y = 1)

-- One complex Higgs doublet H(1, 2, 1/2) (A3 := 0, BL := 0).
def smHiggs : List WeylMultiplet :=
  [ ⟨1, 1, 2, 0, 0, 1 / 2, 1 / 2, 0⟩ ]

/--
**Proved:** On the six Weyl multiplets of `so10Rep16`, the total Weyl dimension is `16`,
`tr(T₃²) = 2`, `tr(T_color²) = 2`, `tr(Y²) = 10/3`, `tr(Q_em²) = 16/3`, `k₁ = 3/5`, and
tree-level `sin²θ_W = 3/8`.

**Intuition:** Fixes the canonical `SU(5)`/`SO(10)` hypercharge normalisation `k₁ = 3/5` and
tree-level weak mixing angle `3/8` directly from one generation's quantum-number traces.
-/
@[unconditional]
theorem so10_16_traces_and_weinberg :
    totalDim so10Rep16 = 16 ∧
    trT3Sq so10Rep16 = 2 ∧
    trTColorSq so10Rep16 = 2 ∧
    trYSq so10Rep16 = 10 / 3 ∧
    trQemSq so10Rep16 = 16 / 3 ∧
    gutK1 so10Rep16 = 3 / 5 ∧
    sin2ThetaW (gutK1 so10Rep16) = 3 / 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [totalDim, trT3Sq, trTColorSq, trYSq, trQemSq, gutK1, sin2ThetaW, so10Rep16];
     norm_num)

-- Non-supersymmetric 1-loop gauge beta coefficient b_i = -(11/3) C₂(G_i) + (2/3) S₂(F_i) + (1/3) S₂(S_i).
def beta1Loop (c2G s2F s2S : ℚ) : ℚ :=
  -(11 / 3) * c2G + (2 / 3) * s2F + (1 / 3) * s2S

-- Supersymmetric 1-loop gauge beta coefficient b_i = -3 C₂(G_i) + S₂(chiral_i).
def beta1LoopSUSY (c2G s2Chiral : ℚ) : ℚ :=
  -3 * c2G + s2Chiral

-- SM 1-loop beta coefficients (b₁, b₂, b₃) from ng copies of so10Rep16 and nh complex Higgs doublets.
def smBeta (ng nh : ℚ) : ℚ × ℚ × ℚ :=
  let k1 := gutK1 so10Rep16
  ( beta1Loop 0 (ng * (k1 * trYSq so10Rep16)) (nh * (k1 * trYSq smHiggs)),
    beta1Loop 2 (ng * trT3Sq so10Rep16) (nh * trT3Sq smHiggs),
    beta1Loop 3 (ng * trTColorSq so10Rep16) (nh * trTColorSq smHiggs) )

-- MSSM 1-loop beta coefficients (b₁, b₂, b₃) from ng chiral generations and nh chiral Higgs doublets.
def mssmBeta (ng nh : ℚ) : ℚ × ℚ × ℚ :=
  let k1 := gutK1 so10Rep16
  ( beta1LoopSUSY 0 (ng * (k1 * trYSq so10Rep16) + nh * (k1 * trYSq smHiggs)),
    beta1LoopSUSY 2 (ng * trT3Sq so10Rep16 + nh * trT3Sq smHiggs),
    beta1LoopSUSY 3 (ng * trTColorSq so10Rep16 + nh * trTColorSq smHiggs) )

-- 1-loop unification slope ratio B(b₁, b₂, b₃) = (b₂ - b₃) / (b₁ - b₂).
def unifRatio (b : ℚ × ℚ × ℚ) : ℚ :=
  (b.2.1 - b.2.2) / (b.1 - b.2.1)

/--
**Proved:** For `ng = 3, nh = 1` (SM) and `ng = 3, nh = 2` (MSSM), the 1-loop beta coefficients
derived from `so10Rep16` and `smHiggs` traces are `(41/10, -19/6, -7)` and `(33/5, 1, -3)`
respectively, yielding unification slope ratios `115/218` and `5/7`, with
`115/218 < 5/7`, `115/218 ≠ 5/7`, and exact difference `5/7 - 115/218 = 285/1526`.

**Intuition:** Captures the exact rational gap between non-supersymmetric SM running and
supersymmetric MSSM running from one generation's Dynkin-index traces.
-/
@[unconditional]
theorem sm_and_mssm_beta_and_unification_ratios :
    smBeta 3 1 = (41 / 10, -19 / 6, -7) ∧
    mssmBeta 3 2 = (33 / 5, 1, -3) ∧
    unifRatio (smBeta 3 1) = 115 / 218 ∧
    unifRatio (mssmBeta 3 2) = 5 / 7 ∧
    unifRatio (smBeta 3 1) < unifRatio (mssmBeta 3 2) ∧
    unifRatio (smBeta 3 1) ≠ unifRatio (mssmBeta 3 2) ∧
    unifRatio (mssmBeta 3 2) - unifRatio (smBeta 3 1) = 285 / 1526 := by
  have hSM : smBeta 3 1 = (41 / 10, -19 / 6, -7) := by
    simp [smBeta, beta1Loop, gutK1, trYSq, trT3Sq, trTColorSq, so10Rep16, smHiggs]
    norm_num
  have hMSSM : mssmBeta 3 2 = (33 / 5, 1, -3) := by
    simp [mssmBeta, beta1LoopSUSY, gutK1, trYSq, trT3Sq, trTColorSq, so10Rep16, smHiggs]
    norm_num
  rw [hSM, hMSSM]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [unifRatio]; norm_num)

/--
**Proved:** Adding any uniform constant `c : ℚ` to all three beta coefficients preserves both
differences `b₂ - b₃` and `b₁ - b₂` and the ratio `unifRatio`. Moreover, `so10Ten` has uniform
normalised indices `(1, 1, 1)` and `e6TwentySeven` has uniform normalised indices `(3, 3, 3)`,
so adding `k` vector-like `16 ⊕ 16̄` or `27 ⊕ 27̄` pairs preserves `unifRatio = 115/218`.

**Intuition:** Shows why complete `SO(10)` or `E₆'` vector-like matter cannot shift the 1-loop
slope ratio away from its Standard Model value `115/218`.
-/
@[unconditional]
theorem uniform_shift_and_complete_generation_invariance
    (b1 b2 b3 c : ℚ) (k : ℚ) :
    ((b2 + c) - (b3 + c) = b2 - b3 ∧
      (b1 + c) - (b2 + c) = b1 - b2 ∧
      unifRatio (b1 + c, b2 + c, b3 + c) = unifRatio (b1, b2, b3)) ∧
    (gutK1 so10Rep16 * trYSq so10Ten = 1 ∧
      trT3Sq so10Ten = 1 ∧
      trTColorSq so10Ten = 1) ∧
    (gutK1 so10Rep16 * trYSq e6TwentySeven = 3 ∧
      trT3Sq e6TwentySeven = 3 ∧
      trTColorSq e6TwentySeven = 3) ∧
    unifRatio
      ((smBeta 3 1).1 + (2 / 3) * (2 * k * (gutK1 so10Rep16 * trYSq so10Rep16)),
       (smBeta 3 1).2.1 + (2 / 3) * (2 * k * trT3Sq so10Rep16),
       (smBeta 3 1).2.2 + (2 / 3) * (2 * k * trTColorSq so10Rep16)) = 115 / 218 ∧
    unifRatio
      ((smBeta 3 1).1 + (2 / 3) * (2 * k * (gutK1 so10Rep16 * trYSq e6TwentySeven)),
       (smBeta 3 1).2.1 + (2 / 3) * (2 * k * trT3Sq e6TwentySeven),
       (smBeta 3 1).2.2 + (2 / 3) * (2 * k * trTColorSq e6TwentySeven)) = 115 / 218 := by
  have hDiff : (b2 + c) - (b3 + c) = b2 - b3 ∧
      (b1 + c) - (b2 + c) = b1 - b2 ∧
      unifRatio (b1 + c, b2 + c, b3 + c) = unifRatio (b1, b2, b3) := by
    refine ⟨by ring, by ring, ?_⟩
    simp [unifRatio]
  have h10 : gutK1 so10Rep16 * trYSq so10Ten = 1 ∧
      trT3Sq so10Ten = 1 ∧ trTColorSq so10Ten = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp [gutK1, trYSq, trT3Sq, trTColorSq, so10Rep16, so10Ten]; norm_num)
  have h27 : gutK1 so10Rep16 * trYSq e6TwentySeven = 3 ∧
      trT3Sq e6TwentySeven = 3 ∧ trTColorSq e6TwentySeven = 3 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp [gutK1, trYSq, trT3Sq, trTColorSq, so10Rep16, so10Ten, e6TwentySeven]; norm_num)
  have h16 := so10_16_traces_and_weinberg
  have hSM := sm_and_mssm_beta_and_unification_ratios.1
  refine ⟨hDiff, h10, h27, ?_, ?_⟩
  · have h1 : gutK1 so10Rep16 * trYSq so10Rep16 = 2 := by
      rw [h16.2.2.2.2.2.1, h16.2.2.2.1]; norm_num
    rw [hSM, h1, h16.2.1, h16.2.2.1]
    simp [unifRatio]
    norm_num
  · rw [hSM, h27.1, h27.2.1, h27.2.2]
    simp [unifRatio]
    norm_num

/--
**Proved:** Dropping `e^c` from `so10Rep16` shifts `tr(Y²)` to `7/3`, `k₁` to `6/7 ≠ 3/5`, and
`sin²θ_W` to `6/13 ≠ 3/8`; adding a second Higgs doublet (`smBeta 3 2`) is non-uniform and
shifts `unifRatio` to `5/9 ≠ 115/218`.

**Intuition:** Demonstrates that both `k₁ = 3/5` and `B_SM = 115/218` respond rigidly to
removing a lepton singlet or adding an incomplete `SO(10)` multiplet.
-/
@[unconditional]
theorem sm_rg_negative_controls :
    trYSq so10SixteenDropE = 7 / 3 ∧
    gutK1 so10SixteenDropE = 6 / 7 ∧
    gutK1 so10SixteenDropE ≠ 3 / 5 ∧
    sin2ThetaW (gutK1 so10SixteenDropE) = 6 / 13 ∧
    sin2ThetaW (gutK1 so10SixteenDropE) ≠ 3 / 8 ∧
    unifRatio (smBeta 3 2) = 5 / 9 ∧
    unifRatio (smBeta 3 2) ≠ 115 / 218 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [trYSq, trT3Sq, trTColorSq, gutK1, sin2ThetaW, smBeta, beta1Loop, unifRatio,
           so10Rep16, so10SixteenDropE, smHiggs]; norm_num)

/-!
## Section 2: `SU(N)` Casimir Ratio Scaling and Exact 2-Loop Asymptotic Freedom
-/

-- Adjoint quadratic Casimir C_A(N) = N of SU(N).
def cA (N : ℕ) : ℚ := N

-- Fundamental quadratic Casimir C_F(N) = (N² - 1) / (2N) of SU(N).
def cF (N : ℕ) : ℚ := ((N : ℚ) ^ 2 - 1) / (2 * (N : ℚ))

-- Exact 1-loop SU(N) beta-function coefficient b₀(N, n_f) = (11 N - 2 n_f) / 3.
def b0 (N nf : ℕ) : ℚ := (11 * (N : ℚ) - 2 * (nf : ℚ)) / 3

-- Exact 2-loop SU(N) beta-function coefficient b₁(N, n_f).
def b1 (N nf : ℕ) : ℚ :=
  34 * (N : ℚ) ^ 2 / 3 - (nf : ℚ) * (13 * (N : ℚ) ^ 2 - 3) / (3 * (N : ℚ))

-- Caswell–Banks–Zaks 2-loop fixed point g*² = -b₀ / b₁ in units of (4π)².
def cbzFixedPoint (N nf : ℕ) : ℚ := -b0 N nf / b1 N nf

-- Rescaled 2-loop beta polynomial β(g²) = -b₀ g⁴ - b₁ g⁶ with g2 = g² / (4π)².
def beta2Loop (N nf : ℕ) (g2 : ℚ) : ℚ := -b0 N nf * g2 ^ 2 - b1 N nf * g2 ^ 3

/--
**Proved:** For every `N ≥ 2`, the `SU(N)` Casimir ratio satisfies
`cA N / cF N = 2 N² / (N² - 1) > 2` with excess `2 / (N² - 1)`. The ratio is strictly
decreasing in `N`, takes exact values `(8/3, 9/4, 32/15, 25/12)` for `N = 2..5`, and converges
to `2` in `ℝ` as `N → ∞`.

**Intuition:** Shows the adjoint-to-fundamental Casimir ratio approaches the planar limit `2`
strictly monotonically from above.
-/
@[unconditional]
theorem sun_casimir_ratio_scaling_and_limit :
    (∀ N : ℕ, 2 ≤ N →
      cA N / cF N = 2 * (N : ℚ) ^ 2 / ((N : ℚ) ^ 2 - 1) ∧
      2 < cA N / cF N ∧ cA N / cF N - 2 = 2 / ((N : ℚ) ^ 2 - 1)) ∧
    (∀ M N : ℕ, 2 ≤ M → M < N → cA N / cF N < cA M / cF M) ∧
    (cA 2 / cF 2 = 8 / 3 ∧ cA 3 / cF 3 = 9 / 4 ∧
      cA 4 / cF 4 = 32 / 15 ∧ cA 5 / cF 5 = 25 / 12) ∧
    Tendsto (fun N : ℕ => ((cA N / cF N : ℚ) : ℝ)) atTop (nhds 2) := by
  have hbasic : ∀ N : ℕ, 2 ≤ N →
      cA N / cF N = 2 * (N : ℚ) ^ 2 / ((N : ℚ) ^ 2 - 1) ∧
      2 < cA N / cF N ∧ cA N / cF N - 2 = 2 / ((N : ℚ) ^ 2 - 1) := fun N hN => by
    have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast hN
    have hN0 : (N : ℚ) ≠ 0 := by linarith
    have hd_pos : 0 < (N : ℚ) ^ 2 - 1 := by nlinarith
    have hform : cA N / cF N = 2 * (N : ℚ) ^ 2 / ((N : ℚ) ^ 2 - 1) := by
      unfold cA cF
      field_simp [hN0, hd_pos.ne']
    exact ⟨hform, by rw [hform, lt_div_iff₀ hd_pos]; linarith,
      by rw [hform]; field_simp [hd_pos.ne']; ring⟩
  have hdec : ∀ M N : ℕ, 2 ≤ M → M < N → cA N / cF N < cA M / cF M := fun M N hM hMN => by
    rw [(hbasic N (by omega)).1, (hbasic M hM).1]
    have hM2 : (2 : ℚ) ≤ M := by exact_mod_cast hM
    have hlt : (M : ℚ) < N := by exact_mod_cast hMN
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
  have hlim : Tendsto (fun N : ℕ => ((cA N / cF N : ℚ) : ℝ)) atTop (nhds 2) := by
    have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 - 1) atTop atTop := by
      simpa [sq, sub_eq_add_neg] using
        (hcast.atTop_mul_atTop₀ hcast).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    have hrem : Tendsto (fun N : ℕ => (2 : ℝ) / ((N : ℝ) ^ 2 - 1)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul (2 : ℝ)
    refine (by simpa using tendsto_const_nhds.add hrem :
        Tendsto (fun N : ℕ => (2 : ℝ) + 2 / ((N : ℝ) ^ 2 - 1)) atTop (nhds 2)).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hR : ((cA N / cF N : ℚ) : ℝ) - 2 = 2 / ((N : ℝ) ^ 2 - 1) := by
      exact_mod_cast (hbasic N hN).2.2
    linarith
  exact ⟨hbasic, hdec, by unfold cA cF; norm_num, hlim⟩

/--
**Proved:** For all `N ≥ 2` and `n_f : ℕ`, `b₀` and `b₁` satisfy their exact Lie-theoretic
Casimir decompositions in terms of `cA N` and `cF N`, the exact 1-loop asymptotic-freedom
window `0 < b₀ N n_f ↔ 2 * n_f < 11 * N`, the exact 2-loop sign-flip window
`b₁ N n_f < 0 ↔ 34 * N^3 < n_f * (13 * N^2 - 3)`, and pure-gauge positivity for `n_f = 0`.

**Intuition:** Links the closed-form rational beta coefficients to the `SU(N)` Casimir
invariants and characterises both loop sign changes for every rank and flavour count.
-/
@[unconditional]
theorem sun_two_loop_beta_casimir_and_windows (N nf : ℕ) (hN : 2 ≤ N) :
    b0 N nf = (11 / 3 : ℚ) * cA N - (2 / 3 : ℚ) * (nf : ℚ) ∧
    b1 N nf = (34 / 3 : ℚ) * cA N ^ 2 - (10 / 3 : ℚ) * cA N * (nf : ℚ) -
      2 * cF N * (nf : ℚ) ∧
    (0 < b0 N nf ↔ 2 * nf < 11 * N) ∧
    (b1 N nf < 0 ↔ 34 * N ^ 3 < nf * (13 * N ^ 2 - 3)) ∧
    (b0 N 0 = 11 * (N : ℚ) / 3 ∧ 0 < b0 N 0 ∧
      b1 N 0 = 34 * (N : ℚ) ^ 2 / 3 ∧ 0 < b1 N 0) := by
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℚ) ≠ 0 := by linarith
  have h3N_pos : 0 < 3 * (N : ℚ) := by linarith
  have hb0_iff : 0 < b0 N nf ↔ 2 * nf < 11 * N := by
    unfold b0
    exact ⟨fun h => by exact_mod_cast (show (2 * nf : ℚ) < 11 * N by linarith),
      fun h => by
        have hQ : (2 * nf : ℚ) < 11 * N := by exact_mod_cast h
        linarith⟩
  have hb1_iff : b1 N nf < 0 ↔ 34 * N ^ 3 < nf * (13 * N ^ 2 - 3) := by
    have hsub : ((13 * N ^ 2 - 3 : ℕ) : ℚ) = 13 * (N : ℚ) ^ 2 - 3 := by
      rw [Nat.cast_sub (by nlinarith : 3 ≤ 13 * N ^ 2)]; push_cast; ring
    have hrew : b1 N nf =
        (34 * (N : ℚ) ^ 3 - (nf : ℚ) * (13 * (N : ℚ) ^ 2 - 3)) / (3 * (N : ℚ)) := by
      unfold b1; field_simp [hN0]
    rw [hrew, div_lt_iff₀ h3N_pos, zero_mul]
    exact ⟨fun h => by exact_mod_cast (show (34 * N ^ 3 : ℚ) <
        (nf : ℚ) * ((13 * N ^ 2 - 3 : ℕ) : ℚ) by rw [hsub]; linarith),
      fun h => by
        have hQ : (34 * N ^ 3 : ℚ) < (nf : ℚ) * ((13 * N ^ 2 - 3 : ℕ) : ℚ) := by exact_mod_cast h
        rw [hsub] at hQ; linarith⟩
  exact ⟨by unfold b0 cA; ring, by unfold b1 cA cF; field_simp [hN0]; ring, hb0_iff, hb1_iff,
    ⟨by unfold b0; simp, by unfold b0; simp; linarith,
      by unfold b1; simp, by unfold b1; simp; positivity⟩⟩

/--
**Proved:** Whenever `0 < b₀ N n_f` and `b₁ N n_f < 0`, the Caswell–Banks–Zaks fixed point
`cbzFixedPoint N n_f = -b₀ / b₁` is strictly positive, satisfies `b₀ + b₁ g*² = 0` and
`beta2Loop = 0`, flips sign from negative on `(0, g*²)` to positive on `(g*², ∞)`, and is
strictly decreasing in `n_f`.

**Intuition:** Establishes the unique positive infrared-stable 2-loop zero inside the
conformal window, moving strictly toward weak coupling as flavours are added.
-/
@[unconditional]
theorem cbz_fixed_point_and_monotonicity :
    (∀ N nf : ℕ, 0 < b0 N nf → b1 N nf < 0 →
      0 < cbzFixedPoint N nf ∧ b0 N nf + b1 N nf * cbzFixedPoint N nf = 0 ∧
      beta2Loop N nf (cbzFixedPoint N nf) = 0 ∧
      (∀ g2 : ℚ, 0 < g2 → g2 < cbzFixedPoint N nf → beta2Loop N nf g2 < 0) ∧
      (∀ g2 : ℚ, cbzFixedPoint N nf < g2 → 0 < beta2Loop N nf g2)) ∧
    (∀ N nf₁ nf₂ : ℕ, 2 ≤ N → nf₁ < nf₂ → 0 < b0 N nf₂ → b1 N nf₁ < 0 →
      cbzFixedPoint N nf₂ < cbzFixedPoint N nf₁) := by
  refine ⟨fun N nf hb0 hb1 => ?_, fun N nf₁ nf₂ hN hlt hb0_2 hb1_1 => ?_⟩
  · have hpos : 0 < cbzFixedPoint N nf := div_pos_of_neg_of_neg (by linarith) hb1
    have hcancel : b0 N nf + b1 N nf * cbzFixedPoint N nf = 0 := by
      unfold cbzFixedPoint; field_simp [hb1.ne]; ring
    refine ⟨hpos, hcancel, by
        unfold beta2Loop
        have : -b0 N nf * cbzFixedPoint N nf ^ 2 - b1 N nf * cbzFixedPoint N nf ^ 3 =
            -(cbzFixedPoint N nf ^ 2) * (b0 N nf + b1 N nf * cbzFixedPoint N nf) := by ring
        rw [this, hcancel, mul_zero],
      fun g2 hg2 hlt => by
        unfold beta2Loop
        have hlin : 0 < b0 N nf + b1 N nf * g2 := by
          linarith [mul_lt_mul_of_neg_left hlt hb1]
        have : -b0 N nf * g2 ^ 2 - b1 N nf * g2 ^ 3 = -(g2 ^ 2 * (b0 N nf + b1 N nf * g2)) := by ring
        rw [this]; nlinarith [sq_pos_of_pos hg2],
      fun g2 hgt => by
        unfold beta2Loop
        have hlin : b0 N nf + b1 N nf * g2 < 0 := by
          linarith [mul_lt_mul_of_neg_left hgt hb1]
        have : -b0 N nf * g2 ^ 2 - b1 N nf * g2 ^ 3 = -(g2 ^ 2 * (b0 N nf + b1 N nf * g2)) := by ring
        rw [this]; nlinarith [sq_pos_of_pos (lt_trans hpos hgt)]⟩
  · have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast hN
    have hnf : (nf₁ : ℚ) < nf₂ := by exact_mod_cast hlt
    have hb0_dec : b0 N nf₂ < b0 N nf₁ := by unfold b0; linarith
    have hcoeff_pos : 0 < (13 * (N : ℚ) ^ 2 - 3) / (3 * (N : ℚ)) :=
      div_pos (by nlinarith) (by linarith)
    have hb1_dec : b1 N nf₂ < b1 N nf₁ := by
      unfold b1
      have hdiff : ((nf₁ : ℚ) * (13 * (N : ℚ) ^ 2 - 3)) / (3 * (N : ℚ)) <
          ((nf₂ : ℚ) * (13 * (N : ℚ) ^ 2 - 3)) / (3 * (N : ℚ)) := by
        rw [mul_div_assoc, mul_div_assoc]; exact mul_lt_mul_of_pos_right hnf hcoeff_pos
      linarith
    unfold cbzFixedPoint
    rw [show -b0 N nf₂ / b1 N nf₂ = b0 N nf₂ / (-b1 N nf₂) by ring,
        show -b0 N nf₁ / b1 N nf₁ = b0 N nf₁ / (-b1 N nf₁) by ring]
    exact lt_trans (div_lt_div_of_pos_right hb0_dec (by linarith))
      (div_lt_div_of_pos_left (lt_trans hb0_2 hb0_dec) (by linarith) (by linarith))

/--
**Proved:** Explicit `SU(3)` witnesses for `n_f ∈ {0, 8, 9, 10, 12, 16, 17}` (including exact
CBZ fixed points `5/12`, `13/74`, `3/50`, `1/302`, their strict ordering, and loss of
asymptotic freedom at `n_f = 17` with `b₀ = -1/3 < 0`) and `SU(2)` witnesses for
`n_f ∈ {5, 6, 11}` (`b₁ > 0` at `n_f = 5`, CBZ window entered at `n_f = 6`, `b₀ = 0` at
`n_f = 11`).

**Intuition:** Grounds the universal `SU(N)` windows at concrete QCD and `SU(2)` flavour counts.
-/
@[unconditional]
theorem su3_and_su2_two_loop_witnesses :
    (b0 3 0 = 11 ∧ b1 3 0 = 102) ∧
    (0 < b0 3 8 ∧ b1 3 8 = 2 / 3 ∧ 0 < b1 3 8) ∧
    (0 < b0 3 9 ∧ b1 3 9 = -12 ∧ cbzFixedPoint 3 9 = 5 / 12) ∧
    (0 < b0 3 10 ∧ b1 3 10 = -74 / 3 ∧ cbzFixedPoint 3 10 = 13 / 74) ∧
    (0 < b0 3 12 ∧ b1 3 12 = -50 ∧ cbzFixedPoint 3 12 = 3 / 50) ∧
    (0 < b0 3 16 ∧ b1 3 16 = -302 / 3 ∧ cbzFixedPoint 3 16 = 1 / 302) ∧
    (cbzFixedPoint 3 16 < cbzFixedPoint 3 12 ∧ cbzFixedPoint 3 12 < cbzFixedPoint 3 10 ∧
      cbzFixedPoint 3 10 < cbzFixedPoint 3 9) ∧
    (b0 3 17 = -1 / 3 ∧ b0 3 17 < 0) ∧
    (0 < b1 2 5 ∧ 0 < b0 2 6 ∧ b1 2 6 < 0 ∧ b0 2 11 = 0) := by
  unfold cbzFixedPoint b0 b1; norm_num

/-!
## Section 3: Headline Theorem
-/

/--
**Proved:** Unconditional summary combining:
(1) `SO(10)` `16` trace normalisation (`k₁ = 3/5`, `sin²θ_W = 3/8`), SM and MSSM 1-loop beta
coefficients and unification ratios (`115/218 < 5/7`, gap `285/1526`), and negative controls
(dropping `e^c`, adding a second Higgs doublet);
(2) `SU(N)` Casimir ratio scaling `2 N² / (N² - 1) > 2` converging to `2`, universal 1-loop
and 2-loop sign windows, Caswell–Banks–Zaks fixed-point existence and monotonicity, and
explicit `SU(3)` / `SU(2)` flavour witnesses.

**Intuition:** Collects the exact rational invariants of 1-loop SM/MSSM running and 2-loop
`SU(N)` asymptotic freedom into one verified headline statement.
-/
@[unconditional]
theorem sm_running_and_sun_two_loop_af_headline :
    (totalDim so10Rep16 = 16 ∧
      gutK1 so10Rep16 = 3 / 5 ∧
      sin2ThetaW (gutK1 so10Rep16) = 3 / 8) ∧
    (smBeta 3 1 = (41 / 10, -19 / 6, -7) ∧
      mssmBeta 3 2 = (33 / 5, 1, -3) ∧
      unifRatio (smBeta 3 1) = 115 / 218 ∧
      unifRatio (mssmBeta 3 2) = 5 / 7 ∧
      unifRatio (smBeta 3 1) < unifRatio (mssmBeta 3 2) ∧
      unifRatio (mssmBeta 3 2) - unifRatio (smBeta 3 1) = 285 / 1526) ∧
    (gutK1 so10SixteenDropE ≠ 3 / 5 ∧
      sin2ThetaW (gutK1 so10SixteenDropE) ≠ 3 / 8 ∧
      unifRatio (smBeta 3 2) = 5 / 9 ∧
      unifRatio (smBeta 3 2) ≠ 115 / 218) ∧
    ((∀ N : ℕ, 2 ≤ N → cA N / cF N = 2 * (N : ℚ) ^ 2 / ((N : ℚ) ^ 2 - 1) ∧ 2 < cA N / cF N) ∧
      (∀ M N : ℕ, 2 ≤ M → M < N → cA N / cF N < cA M / cF M) ∧
      Tendsto (fun N : ℕ => ((cA N / cF N : ℚ) : ℝ)) atTop (nhds 2)) ∧
    (∀ N nf : ℕ, 2 ≤ N →
      (0 < b0 N nf ↔ 2 * nf < 11 * N) ∧
      (b1 N nf < 0 ↔ 34 * N ^ 3 < nf * (13 * N ^ 2 - 3)) ∧
      (0 < b0 N 0 ∧ 0 < b1 N 0) ∧
      (0 < b0 N nf → b1 N nf < 0 →
        0 < cbzFixedPoint N nf ∧ b0 N nf + b1 N nf * cbzFixedPoint N nf = 0)) ∧
    (cbzFixedPoint 3 9 = 5 / 12 ∧ cbzFixedPoint 3 10 = 13 / 74 ∧
      cbzFixedPoint 3 12 = 3 / 50 ∧ cbzFixedPoint 3 16 = 1 / 302 ∧
      b0 3 17 < 0 ∧ 0 < b1 3 8 ∧ 0 < b1 2 5 ∧ b1 2 6 < 0 ∧ b0 2 11 = 0) := by
  have h16 := so10_16_traces_and_weinberg
  have hrg := sm_and_mssm_beta_and_unification_ratios
  have hnc := sm_rg_negative_controls
  have hcas := sun_casimir_ratio_scaling_and_limit
  have hw := su3_and_su2_two_loop_witnesses
  refine ⟨⟨h16.1, h16.2.2.2.2.2.1, h16.2.2.2.2.2.2⟩,
    ⟨hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.2⟩,
    ⟨hnc.2.2.1, hnc.2.2.2.2.1, hnc.2.2.2.2.2.1, hnc.2.2.2.2.2.2⟩,
    ⟨fun N hN => ⟨(hcas.1 N hN).1, (hcas.1 N hN).2.1⟩, hcas.2.1, hcas.2.2.2⟩,
    ?_,
    ⟨hw.2.2.1.2.2, hw.2.2.2.1.2.2, hw.2.2.2.2.1.2.2, hw.2.2.2.2.2.1.2.2,
      hw.2.2.2.2.2.2.2.1.2, hw.2.1.2.2, hw.2.2.2.2.2.2.2.2.1,
      hw.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  intro N nf hN
  have h2 := sun_two_loop_beta_casimir_and_windows N nf hN
  exact ⟨h2.2.2.1, h2.2.2.2.1, ⟨h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩,
    fun hb0 hb1 => ⟨(cbz_fixed_point_and_monotonicity.1 N nf hb0 hb1).1,
      (cbz_fixed_point_and_monotonicity.1 N nf hb0 hb1).2.1⟩⟩

end UniversalRelativityCert.Physics.SMRunningAndSUNTwoLoopAF
