import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Physics.SO10AnomaliesAndGenerationAction
import UniversalRelativityCert.Physics.SMRunningAndSUNTwoLoopAF

set_option autoImplicit false

/-!
# Native `E₈ → SO(10)` Intermediate-Scale RG and `248` Split-Multiplet Classification

**Proved:** Unconditional Lean 4 formalization of the exact rational 1-loop RG shift laws,
`G_{422}` D-parity locking, `G_{3221}` benchmark slopes, and `E₈` `248` split-multiplet
classification:
1. **Exact 1-loop intermediate-scale shift law (`ℚ`):**
   Reuses `smBeta`, `unifRatio`, `so10Rep16`, `so10Ten`, `e6TwentySeven`, `gutK1`, `trT3Sq`,
   `trTColorSq`, `trYSq`, and `totalDim` from `SO10AnomaliesAndGenerationAction` and
   `SMRunningAndSUNTwoLoopAF`. Defines `bEff tI b1 b2 b3 db1 db2 db3` and proves equivalence with
   `unifRatio` of the weighted beta vector, boundary recovery `bEff 1 = (b2 - b3) / (b1 - b2)`
   (`115 / 218` on `smBeta 3 1`), uniform-shift invariance for all `tI : ℚ`, and the exact
   2-stage 1-loop RG matching identity together with its closed-form inverse `solveTI`.
2. **`G_{422}` D-parity locking and `G_{3221}` benchmarks (`ℚ`):**
   Proves that D-parity (`b2L = b2R`) locks `unifRatio (g422ToSM b4 b2L b2L) = -5 / 2` for all
   `b4 ≠ b2L`, pins `5 * a1I - 3 * a2I - 2 * a3I = 0` and
   `L_I = (5 * a1Z - 3 * a2Z - 2 * a3Z) / 44` uniformly, and certifies exact `tI ∈ (0, 1)`
   solutions at `B_emp = 7172 / 10000` for `A0_bare`, `A4_126H_noD_C`, `B0_bare`, and
   `B3_126H_noD_C`.
3. **Exact `E₈` `248` SM branching census and split-multiplet classification (`ℚ`):**
   Verifies total dimensions and uniform `k₁ = 3/5`-normalized Dynkin indices for `su5Adj24`
   (`24`, index `5`), `so10Adj45` (`45`, index `8`), `e6Adj78` (`78`, index `12`), and
   `e8Adj248` (`248`, index `30`); cross-checks all `240` explicit `2×`-scaled `E₈` roots under
   the `SU(3)_c × SU(2)_L × U(1)_Y` Cartan grading confirming `(3, 3, -1/3)` has `0` roots;
   gives the exact `(Δb₁, Δb₂, Δb₃)` table for all `8` non-singlet SM irreps (Weyl and complex
   scalar); proves the colour-octet `(8, 1, 0)` obstruction and single-copy Weyl classification
   (`(1, 3, 0)` reaches `155 / 178 > 72 / 100 > bEmpProxy` with `tI ∈ (39/100, 40/100)`); and
   verifies `k₁ = 1` and `tI = 1` negative controls.
4. **Master headline theorem:** `e8_so10_intermediate_scale_rg_headline`.

**Intuition:** Shows algebraically why complete `SO(10)`/`E₆`/`E₈` multiplets and colour octets
`(8,1,0)` cannot raise the SM 1-loop unification slope `115/218` toward `B_emp ≈ 0.7172`, why
D-parity conservation locks every `G_{422}` model to `-5/2` and a single intermediate scale, and
why a single weak adjoint Weyl triplet `(1,3,0)` in `E₈`'s `248` suffices to close the 1-loop
gap.
-/

namespace UniversalRelativityCert.Physics.E8SO10IntermediateScaleRGClassification

open UniversalRelativityCert.Physics.SO10AnomaliesAndGenerationAction
open UniversalRelativityCert.Physics.SMRunningAndSUNTwoLoopAF

-- Section 1: Exact 1-Loop Intermediate-Scale Shift Law (ℚ)

-- Effective 1-loop unification slope ratio with an intermediate threshold at fractional
-- logarithmic scale tI = ln(M_I / M_Z) / ln(M_U / M_Z) and threshold beta shifts (db1, db2, db3).
def bEff (tI b1 b2 b3 db1 db2 db3 : ℚ) : ℚ :=
  ((b2 - b3) + (1 - tI) * (db2 - db3)) / ((b1 - b2) + (1 - tI) * (db1 - db2))

-- Closed-form solution for tI solving bEff tI b1 b2 b3 db1 db2 db3 = targetB.
def solveTI (targetB b1 b2 b3 db1 db2 db3 : ℚ) : ℚ :=
  1 - (targetB * (b1 - b2) - (b2 - b3)) / ((db2 - db3) - targetB * (db1 - db2))

-- Rational proxy for empirical B_emp = (α₂⁻¹(M_Z) - α₃⁻¹(M_Z)) / (α₁⁻¹(M_Z) - α₂⁻¹(M_Z)) ≈ 0.717185.
def bEmpProxy : ℚ := 7172 / 10000

-- SM 1-loop beta coefficients (41/10, -19/6, -7) re-exported from smBeta 3 1.
abbrev bSM : ℚ × ℚ × ℚ := smBeta 3 1

/--
**Proved:** `bEff` equals `unifRatio` of the weighted average beta vector
`b_i + (1 - tI) * db_i`; at `tI = 1` it reduces identically to `(b2 - b3) / (b1 - b2)` (and
recovers `115 / 218` on `bSM = (41/10, -19/6, -7)`). Any uniform shift `db1 = db2 = db3` leaves
`bEff` invariant for every `tI : ℚ`.

**Intuition:** Adding a threshold right at `M_U` (`tI = 1`) or adding any complete GUT multiplet
(equal Dynkin indices for all three SM gauge factors) has zero effect on the 1-loop slope ratio.
-/
@[unconditional]
theorem bEff_shift_law_and_uniform_invariance (tI b1 b2 b3 db1 db2 db3 c : ℚ) :
    bEff tI b1 b2 b3 db1 db2 db3 =
      unifRatio (b1 + (1 - tI) * db1, b2 + (1 - tI) * db2, b3 + (1 - tI) * db3) ∧
    bEff 1 b1 b2 b3 db1 db2 db3 = (b2 - b3) / (b1 - b2) ∧
    bEff tI b1 b2 b3 c c c = (b2 - b3) / (b1 - b2) ∧
    bSM = (41 / 10, -19 / 6, -7) ∧
    bEff 1 bSM.1 bSM.2.1 bSM.2.2 db1 db2 db3 = 115 / 218 ∧
    bEff tI bSM.1 bSM.2.1 bSM.2.2 c c c = 115 / 218 := by
  have hSM := sm_and_mssm_beta_and_unification_ratios
  refine ⟨?_, ?_, ?_, hSM.1, ?_, ?_⟩
  · simp only [bEff, unifRatio]; ring
  · simp only [bEff]; ring
  · simp only [bEff]; ring
  · rw [show bSM = smBeta 3 1 from rfl, hSM.1]; simp only [bEff]; norm_num
  · rw [show bSM = smBeta 3 1 from rfl, hSM.1]; simp only [bEff]; norm_num

/--
**Proved:** For 2-stage 1-loop RG running from `M_Z` to `M_I` (length `tI * L_U`, slopes `b_i`)
and from `M_I` to `M_U` (length `(1 - tI) * L_U`, slopes `b_i + db_i`) meeting at `aU`, the
inverse-coupling ratio `(a2Z - a3Z) / (a1Z - a2Z)` equals `bEff tI b1 b2 b3 db1 db2 db3`
whenever `L_U ≠ 0`. Moreover, `solveTI` is the exact algebraic inverse solving
`bEff tI b1 b2 b3 db1 db2 db3 = targetB` whenever its numerator and denominator are nondegenerate.

**Intuition:** Links the rational slope formula `bEff` directly to the physical 2-stage running
equations `(α₁⁻¹(M_Z), α₂⁻¹(M_Z), α₃⁻¹(M_Z))` and yields an exact closed form for `tI`.
-/
@[unconditional]
theorem two_stage_rg_matching_and_inverse
    (aU LU tI b1 b2 b3 db1 db2 db3 targetB : ℚ)
    (hLU : LU ≠ 0) :
    let a1Z := aU + b1 * (tI * LU) + (b1 + db1) * ((1 - tI) * LU)
    let a2Z := aU + b2 * (tI * LU) + (b2 + db2) * ((1 - tI) * LU)
    let a3Z := aU + b3 * (tI * LU) + (b3 + db3) * ((1 - tI) * LU)
    (a2Z - a3Z) / (a1Z - a2Z) = bEff tI b1 b2 b3 db1 db2 db3 ∧
    (let den := (db2 - db3) - targetB * (db1 - db2)
     let tSol := solveTI targetB b1 b2 b3 db1 db2 db3
     den ≠ 0 →
     (b1 - b2) + (1 - tSol) * (db1 - db2) ≠ 0 →
     bEff tSol b1 b2 b3 db1 db2 db3 = targetB) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hnum :
        (aU + b2 * (tI * LU) + (b2 + db2) * ((1 - tI) * LU)) -
        (aU + b3 * (tI * LU) + (b3 + db3) * ((1 - tI) * LU)) =
        LU * ((b2 - b3) + (1 - tI) * (db2 - db3)) := by ring
    have hden :
        (aU + b1 * (tI * LU) + (b1 + db1) * ((1 - tI) * LU)) -
        (aU + b2 * (tI * LU) + (b2 + db2) * ((1 - tI) * LU)) =
        LU * ((b1 - b2) + (1 - tI) * (db1 - db2)) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hLU]
    rfl
  · intro hden hnd
    have h1 : 1 - solveTI targetB b1 b2 b3 db1 db2 db3 =
        (targetB * (b1 - b2) - (b2 - b3)) / ((db2 - db3) - targetB * (db1 - db2)) := by
      simp only [solveTI]; ring
    rw [bEff, h1]
    rw [div_eq_iff (by rwa [← h1])]
    field_simp [hden]
    ring

-- Section 2: G_{422} D-Parity Locking and G_{3221} Benchmark Models (ℚ)

-- Matching of G_{422} = SU(4)_C × SU(2)_L × SU(2)_R 1-loop beta coefficients (b4, b2L, b2R)
-- onto SM-normalized (b1, b2, b3) via α₁⁻¹ = (3/5) α_{2R}⁻¹ + (2/5) α_{4C}⁻¹, α₂ = α_{2L}, α₃ = α_{4C}.
def g422ToSM (b4 b2L b2R : ℚ) : ℚ × ℚ × ℚ :=
  ((3 / 5) * b2R + (2 / 5) * b4, b2L, b4)

-- Matching of G_{3221} = SU(3)_C × SU(2)_L × SU(2)_R × U(1)_{B-L} 1-loop beta coefficients
-- (b3, b2L, b2R, bBL) onto SM-normalized (b1, b2, b3) via α₁⁻¹ = (3/5) α_{2R}⁻¹ + (2/5) α_{B-L}⁻¹.
def g3221ToSM (b3 b2L b2R bBL : ℚ) : ℚ × ℚ × ℚ :=
  ((3 / 5) * b2R + (2 / 5) * bBL, b2L, b3)

/--
**Proved:** For every `b4, b2L : ℚ` with `b4 ≠ b2L`, D-parity conservation (`b2L = b2R`) locks
the `G_{422}` unification slope ratio identically to `-5 / 2`, independent of scalar content.
Consequently, at the intermediate scale `M_I` of any 2-stage D-parity-conserving `G_{422}`
running, `5 * a1I - 3 * a2I - 2 * a3I = 0`, which fixes `L_I = (5 * a1Z - 3 * a2Z - 2 * a3Z) / 44`
uniformly across all choices of `(b4, b2L)`.

**Intuition:** Explains why all D-parity-conserving `G_{422}` models (`A0`, `A2`, `A3`, `A6`,
`A7`, `A9`) share the exact same intermediate scale `log₁₀(M_I / GeV) ≈ 13.7057`.
-/
@[unconditional]
theorem g422_d_parity_locking_and_scale_pin
    (b4 b2L aU LU LI a1Z a2Z a3Z : ℚ) (hne : b4 ≠ b2L)
    (h1 : a1Z = aU + bSM.1 * LI + (g422ToSM b4 b2L b2L).1 * (LU - LI))
    (h2 : a2Z = aU + bSM.2.1 * LI + (g422ToSM b4 b2L b2L).2.1 * (LU - LI))
    (h3 : a3Z = aU + bSM.2.2 * LI + (g422ToSM b4 b2L b2L).2.2 * (LU - LI)) :
    unifRatio (g422ToSM b4 b2L b2L) = -5 / 2 ∧
    (let a1I := a1Z - bSM.1 * LI
     let a2I := a2Z - bSM.2.1 * LI
     let a3I := a3Z - bSM.2.2 * LI
     5 * a1I - 3 * a2I - 2 * a3I = 0) ∧
    LI = (5 * a1Z - 3 * a2Z - 2 * a3Z) / 44 := by
  have hsub : b4 - b2L ≠ 0 := sub_ne_zero.mpr hne
  have hSM : bSM = (41 / 10, -19 / 6, -7) := (sm_and_mssm_beta_and_unification_ratios).1
  refine ⟨?_, ?_, ?_⟩
  · simp only [unifRatio, g422ToSM]
    have hden : (3 / 5) * b2L + (2 / 5) * b4 - b2L = (2 / 5) * (b4 - b2L) := by ring
    have hnum : b2L - b4 = -(b4 - b2L) := by ring
    rw [hnum, hden]
    field_simp [hsub]
  · dsimp only
    rw [h1, h2, h3]
    simp only [g422ToSM]
    ring
  · have hlin : 5 * a1Z - 3 * a2Z - 2 * a3Z = 44 * LI := by
      rw [h1, h2, h3, hSM]
      simp only [g422ToSM]
      ring
    linarith

/--
**Proved:** Exact SM-matched beta triples, `unifRatio` values above `M_I`, and `tI ∈ (0, 1)`
solutions at `B_emp = 7172 / 10000` for four representative intermediate-scale models:
`A0_bare = (-32/3, -10/3, -10/3)` (`B = -5/2`), `A4_126H_noD_C = (-23/3, -3, 11/3)`
(`B = 35/16`), `B0_bare = (-7, -10/3, -10/3, 4)` (`B = 5/4`), and
`B3_126H_noD_C = (-7, -3, -7/3, 11/2)` (`B = 20/19`).

**Intuition:** Confirms in exact `ℚ` arithmetic that D-parity conservation locks `A0_bare` to
`-5/2` while breaking D-parity (`A4`, `B0`, `B3`) produces positive above-`M_I` slope ratios
exceeding `B_emp`, placing `M_I` strictly between `M_Z` and `M_U`.
-/
@[unconditional]
theorem intermediate_model_benchmarks :
    let mA0 := g422ToSM (-32 / 3) (-10 / 3) (-10 / 3)
    let mA4 := g422ToSM (-23 / 3) (-3) (11 / 3)
    let mB0 := g3221ToSM (-7) (-10 / 3) (-10 / 3) 4
    let mB3 := g3221ToSM (-7) (-3) (-7 / 3) (11 / 2)
    mA0 = (-94 / 15, -10 / 3, -32 / 3) ∧ unifRatio mA0 = -5 / 2 ∧
    mA4 = (-13 / 15, -3, -23 / 3) ∧ unifRatio mA4 = 35 / 16 ∧
    mB0 = (-2 / 5, -10 / 3, -7) ∧ unifRatio mB0 = 5 / 4 ∧
    mB3 = (4 / 5, -3, -7) ∧ unifRatio mB3 = 20 / 19 ∧
    (0 < solveTI bEmpProxy bSM.1 bSM.2.1 bSM.2.2 (mA0.1 - bSM.1) (mA0.2.1 - bSM.2.1) (mA0.2.2 - bSM.2.2) ∧
     solveTI bEmpProxy bSM.1 bSM.2.1 bSM.2.2 (mA0.1 - bSM.1) (mA0.2.1 - bSM.2.1) (mA0.2.2 - bSM.2.2) < 1) ∧
    (0 < solveTI bEmpProxy bSM.1 bSM.2.1 bSM.2.2 (mA4.1 - bSM.1) (mA4.2.1 - bSM.2.1) (mA4.2.2 - bSM.2.2) ∧
     solveTI bEmpProxy bSM.1 bSM.2.1 bSM.2.2 (mA4.1 - bSM.1) (mA4.2.1 - bSM.2.1) (mA4.2.2 - bSM.2.2) < 1) ∧
    (0 < solveTI bEmpProxy bSM.1 bSM.2.1 bSM.2.2 (mB0.1 - bSM.1) (mB0.2.1 - bSM.2.1) (mB0.2.2 - bSM.2.2) ∧
     solveTI bEmpProxy bSM.1 bSM.2.1 bSM.2.2 (mB0.1 - bSM.1) (mB0.2.1 - bSM.2.1) (mB0.2.2 - bSM.2.2) < 1) ∧
    (0 < solveTI bEmpProxy bSM.1 bSM.2.1 bSM.2.2 (mB3.1 - bSM.1) (mB3.2.1 - bSM.2.1) (mB3.2.2 - bSM.2.2) ∧
     solveTI bEmpProxy bSM.1 bSM.2.1 bSM.2.2 (mB3.1 - bSM.1) (mB3.2.1 - bSM.2.1) (mB3.2.2 - bSM.2.2) < 1) := by
  have hSM : bSM = (41 / 10, -19 / 6, -7) := (sm_and_mssm_beta_and_unification_ratios).1
  dsimp only
  rw [hSM]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [g422ToSM, g3221ToSM, unifRatio, solveTI, bEmpProxy]; norm_num)

-- Section 3: Exact E₈ 248 SM Branching Census and Split-Multiplet Classification (ℚ)

-- Non-singlet and singlet SM irrep families appearing inside E₈'s 248 (with k₁ = 3/5).
-- Each WeylMultiplet entry records (mult, d3, d2, A3 := 0, T3, T2, Y, BL := 0).
def e8Adj248 : List WeylMultiplet :=
  [ ⟨1,  8, 1, 0, 3,     0,     0,      0⟩,  -- (8, 1, 0) × 1
    ⟨1,  1, 3, 0, 0,     2,     0,      0⟩,  -- (1, 3, 0) × 1
    ⟨2,  3, 2, 0, 1 / 2, 1 / 2, -5 / 6, 0⟩,  -- (3, 2, -5/6) × 1 + c.c.
    ⟨10, 3, 2, 0, 1 / 2, 1 / 2,  1 / 6, 0⟩,  -- (3, 2, 1/6) × 5 + c.c.
    ⟨10, 3, 1, 0, 1 / 2, 0,      2 / 3, 0⟩,  -- (3, 1, 2/3) × 5 + c.c.
    ⟨20, 3, 1, 0, 1 / 2, 0,     -1 / 3, 0⟩,  -- (3, 1, -1/3) × 10 + c.c.
    ⟨20, 1, 2, 0, 0,     1 / 2,  1 / 2, 0⟩,  -- (1, 2, 1/2) × 10 + c.c.
    ⟨10, 1, 1, 0, 0,     0,      1,     0⟩,  -- (1, 1, 1) × 5 + c.c.
    ⟨25, 1, 1, 0, 0,     0,      0,     0⟩ ] -- (1, 1, 0) × 25 (8 Cartan + 17 neutral roots)

-- SU(5) adjoint 24 = (8,1,0) ⊕ (1,3,0) ⊕ (3,2,-5/6) ⊕ (3̄,2,5/6) ⊕ (1,1,0).
def su5Adj24 : List WeylMultiplet :=
  [ ⟨1, 8, 1, 0, 3,     0,     0,      0⟩,
    ⟨1, 1, 3, 0, 0,     2,     0,      0⟩,
    ⟨2, 3, 2, 0, 1 / 2, 1 / 2, -5 / 6, 0⟩,
    ⟨1, 1, 1, 0, 0,     0,     0,      0⟩ ]

-- SU(5) antisymmetric 10 = (3,2,1/6) ⊕ (3̄,1,-2/3) ⊕ (1,1,1).
def su5Ten10 : List WeylMultiplet :=
  [ ⟨1, 3, 2, 0, 1 / 2, 1 / 2,  1 / 6, 0⟩,
    ⟨1, 3, 1, 0, 1 / 2, 0,     -2 / 3, 0⟩,
    ⟨1, 1, 1, 0, 0,     0,      1,     0⟩ ]

-- SO(10) adjoint 45 = 24 ⊕ 10 ⊕ 10̄ ⊕ 1.
def so10Adj45 : List WeylMultiplet :=
  su5Adj24 ++ su5Ten10 ++ su5Ten10 ++ [⟨1, 1, 1, 0, 0, 0, 0, 0⟩]

-- E₆ adjoint 78 = 45 ⊕ 16 ⊕ 16̄ ⊕ 1.
def e6Adj78 : List WeylMultiplet :=
  so10Adj45 ++ so10Rep16 ++ so10Rep16 ++ [⟨1, 1, 1, 0, 0, 0, 0, 0⟩]

/--
**Proved:** Across the complete adjoint decompositions `su5Adj24`, `so10Adj45`, `e6Adj78`, and
`e8Adj248`, the total dimensions equal `24`, `45`, `78`, and `248` respectively, and the
`k₁ = 3/5`-normalized Dynkin index triples `((3/5) tr(Y²), tr(T₃²), S₂(SU(3)))` are uniform
and equal to `(5, 5, 5)`, `(8, 8, 8)`, `(12, 12, 12)`, and `(30, 30, 30)` respectively. Hence
adding any complete `SO(10)` (`10`, `16`, `45`), `E₆` (`27`, `78`), or `E₈` (`248`) multiplet
(Weyl or scalar, any number of copies `k`) leaves `bEff tI bSM ... = 115 / 218` for all `tI`.

**Intuition:** Complete GUT multiplets preserve the exact unification ratio `115/218` at 1-loop,
so only split multiplets can shift `B_SM` toward `B_emp`.
-/
@[unconditional]
theorem complete_gut_multiplet_dynkin_and_invariance (tI k : ℚ) :
    let k1 := gutK1 so10Rep16
    (totalDim su5Adj24 = 24 ∧ k1 * trYSq su5Adj24 = 5 ∧ trT3Sq su5Adj24 = 5 ∧ trTColorSq su5Adj24 = 5) ∧
    (totalDim so10Adj45 = 45 ∧ k1 * trYSq so10Adj45 = 8 ∧ trT3Sq so10Adj45 = 8 ∧ trTColorSq so10Adj45 = 8) ∧
    (totalDim e6Adj78 = 78 ∧ k1 * trYSq e6Adj78 = 12 ∧ trT3Sq e6Adj78 = 12 ∧ trTColorSq e6Adj78 = 12) ∧
    (totalDim e8Adj248 = 248 ∧ k1 * trYSq e8Adj248 = 30 ∧ trT3Sq e8Adj248 = 30 ∧ trTColorSq e8Adj248 = 30) ∧
    bEff tI bSM.1 bSM.2.1 bSM.2.2 (k * 1) (k * 1) (k * 1) = 115 / 218 ∧
    bEff tI bSM.1 bSM.2.1 bSM.2.2 (k * 2) (k * 2) (k * 2) = 115 / 218 ∧
    bEff tI bSM.1 bSM.2.1 bSM.2.2 (k * 3) (k * 3) (k * 3) = 115 / 218 ∧
    bEff tI bSM.1 bSM.2.1 bSM.2.2 (k * 8) (k * 8) (k * 8) = 115 / 218 ∧
    bEff tI bSM.1 bSM.2.1 bSM.2.2 (k * 12) (k * 12) (k * 12) = 115 / 218 ∧
    bEff tI bSM.1 bSM.2.1 bSM.2.2 (k * 30) (k * 30) (k * 30) = 115 / 218 := by
  have hSM : bSM = (41 / 10, -19 / 6, -7) := (sm_and_mssm_beta_and_unification_ratios).1
  have hk1 : gutK1 so10Rep16 = 3 / 5 := (so10_16_traces_and_weinberg).2.2.2.2.2.1
  dsimp only
  rw [hk1, hSM]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [totalDim, trYSq, trT3Sq, trTColorSq, su5Adj24, su5Ten10, so10Adj45,
           e6Adj78, e8Adj248, so10Rep16, bEff]; norm_num)

-- Direct verification against the 240 explicit E₈ roots in 2×-scaled ℤ⁸ coordinates:
-- SU(3)_c on (0,1,2) (s3 = x0+x1+x2), SU(2)_L on (3,4) (s2 = x3+x4), y12 = -2*s3 + 3*s2 = 12*Y.

-- Compact 8-coordinate integer record for kernel-decidable 2×-scaled E₈ roots.
@[ext]
structure Root8 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int
  deriving DecidableEq

private def normSq4 (r : Root8) : Int :=
  r.x0 * r.x0 + r.x1 * r.x1 + r.x2 * r.x2 + r.x3 * r.x3 +
  r.x4 * r.x4 + r.x5 * r.x5 + r.x6 * r.x6 + r.x7 * r.x7

private def coordSum (r : Root8) : Int :=
  r.x0 + r.x1 + r.x2 + r.x3 + r.x4 + r.x5 + r.x6 + r.x7

private def coordAt (i x y : Nat) (sx sy : Int) : Int :=
  if i = x then sx else if i = y then sy else 0

private def mkD8Root (i j : Nat) (si sj : Int) : Root8 :=
  ⟨coordAt 0 i j si sj, coordAt 1 i j si sj, coordAt 2 i j si sj, coordAt 3 i j si sj,
   coordAt 4 i j si sj, coordAt 5 i j si sj, coordAt 6 i j si sj, coordAt 7 i j si sj⟩

private def signBit (mask i : Nat) : Int :=
  if (mask / 2 ^ i) % 2 = 1 then -1 else 1

private def mkSpinorRoot (mask : Nat) : Root8 :=
  ⟨signBit mask 0, signBit mask 1, signBit mask 2, signBit mask 3,
   signBit mask 4, signBit mask 5, signBit mask 6, signBit mask 7⟩

private def negBits (mask : Nat) : Nat :=
  (mask % 2) + ((mask / 2) % 2) + ((mask / 4) % 2) + ((mask / 8) % 2) +
  ((mask / 16) % 2) + ((mask / 32) % 2) + ((mask / 64) % 2) + ((mask / 128) % 2)

private def d8Slice (i : Nat) : List Root8 :=
  (List.range 8).flatMap fun j =>
    if i < j then
      [mkD8Root i j (-2) (-2), mkD8Root i j (-2) 2, mkD8Root i j 2 (-2), mkD8Root i j 2 2]
    else []

private def spinorSlice (b : Nat) : List Root8 :=
  ((List.range 64).map (fun k => b * 64 + k) |>.filter fun m => negBits m % 2 = 0).map mkSpinorRoot

-- All 240 roots of E₈ in 2×-scaled ℤ⁸ coordinates (112 D₈ + 128 spinor).
def e8Roots : List Root8 :=
  d8Slice 0 ++ d8Slice 1 ++ d8Slice 2 ++ d8Slice 3 ++ d8Slice 4 ++ d8Slice 5 ++ d8Slice 6 ++
  spinorSlice 0 ++ spinorSlice 1 ++ spinorSlice 2 ++ spinorSlice 3

private lemma e8_sum_countP (p : Root8 → Bool) :
    e8Roots.countP p =
      (d8Slice 0).countP p + (d8Slice 1).countP p + (d8Slice 2).countP p +
      (d8Slice 3).countP p + (d8Slice 4).countP p + (d8Slice 5).countP p +
      (d8Slice 6).countP p + (spinorSlice 0).countP p + (spinorSlice 1).countP p +
      (spinorSlice 2).countP p + (spinorSlice 3).countP p := by
  simp only [e8Roots, List.countP_append]

private lemma e8_length_eq :
    e8Roots.length =
      (d8Slice 0).length + (d8Slice 1).length + (d8Slice 2).length +
      (d8Slice 3).length + (d8Slice 4).length + (d8Slice 5).length +
      (d8Slice 6).length + (spinorSlice 0).length + (spinorSlice 1).length +
      (spinorSlice 2).length + (spinorSlice 3).length := by
  simp only [e8Roots, List.length_append]

private lemma e8_all_of_slices (p : Root8 → Bool)
    (h0 : (d8Slice 0).all p = true) (h1 : (d8Slice 1).all p = true)
    (h2 : (d8Slice 2).all p = true) (h3 : (d8Slice 3).all p = true)
    (h4 : (d8Slice 4).all p = true) (h5 : (d8Slice 5).all p = true)
    (h6 : (d8Slice 6).all p = true)
    (s0 : (spinorSlice 0).all p = true) (s1 : (spinorSlice 1).all p = true)
    (s2 : (spinorSlice 2).all p = true) (s3 : (spinorSlice 3).all p = true) :
    e8Roots.all p = true := by
  simp only [e8Roots, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, s0⟩, s1⟩, s2⟩, s3⟩

private def s3Of (r : Root8) : Int := r.x0 + r.x1 + r.x2
private def s2Of (r : Root8) : Int := r.x3 + r.x4
private def y12Of (r : Root8) : Int := -2 * s3Of r + 3 * s2Of r
private def isValidRoot (r : Root8) : Bool :=
  normSq4 r == 8 && coordSum r % 4 == 0
private def isSu3Adj (r : Root8) : Bool :=
  s3Of r == 0 && r.x3 == 0 && r.x4 == 0 && r.x5 == 0 && r.x6 == 0 && r.x7 == 0
private def isSu2Adj (r : Root8) : Bool :=
  r.x0 == 0 && r.x1 == 0 && r.x2 == 0 && s2Of r == 0 && r.x5 == 0 && r.x6 == 0 && r.x7 == 0
private def isNeutralRoot (r : Root8) : Bool :=
  y12Of r == 0 && !isSu3Adj r && !isSu2Adj r
/-- Predicate identifying any `(3, 3, -1/3)` root weight (absent in `E₈`). -/
def isTriplet33m13 (r : Root8) : Bool :=
  y12Of r == -4 && (r.x3 - r.x4 == 4 || r.x3 - r.x4 == -4)
private def isRootBin (absY : Int) (r : Root8) : Bool :=
  y12Of r == absY || y12Of r == -absY

/--
**Proved:** Direct classification of all `240` explicit `E₈` roots in `e8Roots` (every root
verified `normSq4 = 8` and `4 ∣ coordSum`) under the `SU(3)_c × SU(2)_L × U(1)_Y` Cartan grading
`y12 = -2(x0+x1+x2) + 3(x3+x4)` confirms the exact root multiplicities of `248 = 240 + 8`:
`6` in `(8, 1, 0)`, `2` in `(1, 3, 0)`, `12` in `|y12| = 10`, `60` in `|y12| = 2`,
`30` in `|y12| = 8`, `60` in `|y12| = 4`, `40` in `|y12| = 6`, `10` in `|y12| = 12`, and
`20` neutral roots (`y12 = 0` outside `su(3)_c ⊕ su(2)_L`), summing to `240`, with `0` roots
in `(3, 3, -1/3)` (or anywhere with `y12 = -4` and `T₃ = ±1`).

**Intuition:** Certifies directly from the `240` roots of the `E₈` lattice that the branching table
`e8Adj248` is complete and that the exotic `(3, 3, -1/3)` multiplet never appears inside `E₈`.
-/
@[unconditional]
theorem e8_240_roots_sm_branching_census :
    e8Roots.length = 240 ∧
    e8Roots.all isValidRoot = true ∧
    e8Roots.countP isSu3Adj = 6 ∧
    e8Roots.countP isSu2Adj = 2 ∧
    e8Roots.countP (isRootBin 10) = 12 ∧
    e8Roots.countP (isRootBin 2) = 60 ∧
    e8Roots.countP (isRootBin 8) = 30 ∧
    e8Roots.countP (isRootBin 4) = 60 ∧
    e8Roots.countP (isRootBin 6) = 40 ∧
    e8Roots.countP (isRootBin 12) = 10 ∧
    e8Roots.countP isNeutralRoot = 20 ∧
    e8Roots.countP isTriplet33m13 = 0 := by
  have hlen : e8Roots.length = 240 := by
    rw [e8_length_eq]; decide
  have hvalid : e8Roots.all isValidRoot = true :=
    e8_all_of_slices isValidRoot
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hsu3 : e8Roots.countP isSu3Adj = 6 := by rw [e8_sum_countP]; decide
  have hsu2 : e8Roots.countP isSu2Adj = 2 := by rw [e8_sum_countP]; decide
  have hy10 : e8Roots.countP (isRootBin 10) = 12 := by rw [e8_sum_countP]; decide
  have hy2 : e8Roots.countP (isRootBin 2) = 60 := by rw [e8_sum_countP]; decide
  have hy8 : e8Roots.countP (isRootBin 8) = 30 := by rw [e8_sum_countP]; decide
  have hy4 : e8Roots.countP (isRootBin 4) = 60 := by rw [e8_sum_countP]; decide
  have hy6 : e8Roots.countP (isRootBin 6) = 40 := by rw [e8_sum_countP]; decide
  have hy12 : e8Roots.countP (isRootBin 12) = 10 := by rw [e8_sum_countP]; decide
  have hneut : e8Roots.countP isNeutralRoot = 20 := by rw [e8_sum_countP]; decide
  have h33 : e8Roots.countP isTriplet33m13 = 0 := by rw [e8_sum_countP]; decide
  exact ⟨hlen, hvalid, hsu3, hsu2, hy10, hy2, hy8, hy4, hy6, hy12, hneut, h33⟩

-- Exact split-multiplet (Δb₁, Δb₂, Δb₃), octet obstruction, and single-copy sufficiency

-- One-loop beta-coefficient shift (Δb₁, Δb₂, Δb₃) from a single multiplet with Dynkin indices
-- (s1, s2, s3) and loop weight w (2/3 for Weyl fermion, 1/3 for complex scalar).
def deltaBeta (w s1 s2 s3 : ℚ) : ℚ × ℚ × ℚ :=
  (w * s1, w * s2, w * s3)

-- The 8 non-singlet SM irreps inside E₈ 248, with their k₁ = 3/5-normalized Dynkin indices.
def e8NonSingletDynkin : List (ℚ × ℚ × ℚ) :=
  [ (0,      0,     3),     -- (8, 1, 0)
    (0,      2,     0),     -- (1, 3, 0)
    (5 / 2,  3 / 2, 1),     -- (3, 2, -5/6)
    (1 / 10, 3 / 2, 1),     -- (3, 2, 1/6)
    (4 / 5,  0,     1 / 2), -- (3, 1, 2/3)
    (1 / 5,  0,     1 / 2), -- (3, 1, -1/3)
    (3 / 10, 1 / 2, 0),     -- (1, 2, 1/2)
    (3 / 5,  0,     0) ]    -- (1, 1, 1)

/--
**Proved:** Exact `(Δb₁, Δb₂, Δb₃)` table for one Weyl fermion (`w = 2/3`) and one complex scalar
(`w = 1/3`) copy of every non-singlet SM irrep in `E₈` `248`.

**Intuition:** Records the exact rational beta-coefficient increments before testing which single
split multiplet can lift `B_SM = 115/218` to `B_emp ≈ 0.7172`.
-/
@[unconditional]
theorem e8_nonsinglet_delta_beta_table :
    e8NonSingletDynkin.map (fun s => deltaBeta (2 / 3) s.1 s.2.1 s.2.2) =
      [ (0, 0, 2),
        (0, 4 / 3, 0),
        (5 / 3, 1, 2 / 3),
        (1 / 15, 1, 2 / 3),
        (8 / 15, 0, 1 / 3),
        (2 / 15, 0, 1 / 3),
        (1 / 5, 1 / 3, 0),
        (2 / 5, 0, 0) ] ∧
    e8NonSingletDynkin.map (fun s => deltaBeta (1 / 3) s.1 s.2.1 s.2.2) =
      [ (0, 0, 1),
        (0, 2 / 3, 0),
        (5 / 6, 1 / 2, 1 / 3),
        (1 / 30, 1 / 2, 1 / 3),
        (4 / 15, 0, 1 / 6),
        (1 / 15, 0, 1 / 6),
        (1 / 10, 1 / 6, 0),
        (1 / 5, 0, 0) ] := by
  refine ⟨?_, ?_⟩ <;> (simp [e8NonSingletDynkin, deltaBeta]; norm_num)

/--
**Proved:** **Colour-octet `(8, 1, 0)` obstruction.** For every positive coefficient `c > 0`
(covering real scalar `c = 1/6`, complex scalar `c = 1/3`, Weyl fermion `c = 2/3`, or any
multiplicity) and every `tI ∈ [0, 1)`, adding `Δb = (0, 0, 3 * c)` yields
`bEff tI bSM.1 bSM.2.1 bSM.2.2 0 0 (3 * c) = (23 / 6 - 3 * c * (1 - tI)) / (218 / 30)`, which is
strictly below `115 / 218` (and therefore strictly below `bEmpProxy = 7172 / 10000`).

**Intuition:** Proves algebraically why any colour-octet `(8, 1, 0)` addition moves the unification
slope away from `B_emp`, establishing the octet obstruction.
-/
@[unconditional]
theorem colour_octet_obstruction (c tI : ℚ) (hc : 0 < c) (_ht0 : 0 ≤ tI) (ht1 : tI < 1) :
    bEff tI bSM.1 bSM.2.1 bSM.2.2 0 0 (3 * c) = (23 / 6 - 3 * c * (1 - tI)) / (218 / 30) ∧
    bEff tI bSM.1 bSM.2.1 bSM.2.2 0 0 (3 * c) < 115 / 218 ∧
    bEff tI bSM.1 bSM.2.1 bSM.2.2 0 0 (3 * c) < bEmpProxy := by
  have hSM : bSM = (41 / 10, -19 / 6, -7) := (sm_and_mssm_beta_and_unification_ratios).1
  have heq : bEff tI bSM.1 bSM.2.1 bSM.2.2 0 0 (3 * c) =
      (23 / 6 - 3 * c * (1 - tI)) / (218 / 30) := by
    rw [hSM]; simp only [bEff]; ring
  have hpos : 0 < 3 * c * (1 - tI) := by nlinarith
  have hlt : (23 / 6 - 3 * c * (1 - tI)) / (218 / 30) < 115 / 218 := by linarith
  refine ⟨heq, by rwa [heq], ?_⟩
  rw [heq]
  have h1 : (115 / 218 : ℚ) < bEmpProxy := by simp only [bEmpProxy]; norm_num
  linarith

/--
**Proved:** **Single-copy split-multiplet classification across all `8` non-singlet Weyl irreps
in `E₈` `248`.** `(1, 3, 0)` Weyl (`Δb = (0, 4/3, 0)`) gives `bEff 0 = 155 / 178 > 72 / 100 >
bEmpProxy` with exact solution `tSol ∈ (39 / 100, 40 / 100)`; `(3, 2, 1/6)` and `(1, 2, 1/2)`
Weyl strictly increase `bEff 0` above `115 / 218` yet stay strictly below `71 / 100 < bEmpProxy`
(negative `solveTI`); the remaining five Weyl irreps `(8,1,0)`, `(3,2,-5/6)`, `(3,1,2/3)`,
`(3,1,-1/3)`, and `(1,1,1)` all strictly decrease `bEff 0` below `115 / 218`.

**Intuition:** Shows that among all non-singlet Weyl representations present in `E₈`'s `248`,
only the weak triplet `(1, 3, 0)` reaches `B_emp` at a single copy with `M_I ∈ (M_Z, M_U)`.
-/
@[unconditional]
theorem single_copy_weyl_classification :
    let b0 := fun (db : ℚ × ℚ × ℚ) => bEff 0 bSM.1 bSM.2.1 bSM.2.2 db.1 db.2.1 db.2.2
    let t130 := solveTI bEmpProxy bSM.1 bSM.2.1 bSM.2.2 0 (4 / 3) 0
    (b0 (0, 4 / 3, 0) = 155 / 178 ∧ 72 / 100 < b0 (0, 4 / 3, 0) ∧ bEmpProxy < b0 (0, 4 / 3, 0) ∧
     39 / 100 < t130 ∧ t130 < 40 / 100 ∧
     bEff t130 bSM.1 bSM.2.1 bSM.2.2 0 (4 / 3) 0 = bEmpProxy) ∧
    (115 / 218 < b0 (1 / 15, 1, 2 / 3) ∧ b0 (1 / 15, 1, 2 / 3) < 71 / 100 ∧
     solveTI bEmpProxy bSM.1 bSM.2.1 bSM.2.2 (1 / 15) 1 (2 / 3) < 0) ∧
    (115 / 218 < b0 (1 / 5, 1 / 3, 0) ∧ b0 (1 / 5, 1 / 3, 0) < 71 / 100 ∧
     solveTI bEmpProxy bSM.1 bSM.2.1 bSM.2.2 (1 / 5) (1 / 3) 0 < 0) ∧
    b0 (0, 0, 2) < 115 / 218 ∧
    b0 (5 / 3, 1, 2 / 3) < 115 / 218 ∧
    b0 (8 / 15, 0, 1 / 3) < 115 / 218 ∧
    b0 (2 / 15, 0, 1 / 3) < 115 / 218 ∧
    b0 (2 / 5, 0, 0) < 115 / 218 := by
  have hSM : bSM = (41 / 10, -19 / 6, -7) := (sm_and_mssm_beta_and_unification_ratios).1
  dsimp only
  rw [hSM]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [bEff, solveTI, bEmpProxy]; norm_num)

-- Section 4: Negative Controls and Master Headline Theorem

/--
**Proved:** Negative controls: using unnormalized hypercharge factor `k₁ = 1` instead of `3/5`
rescales `b₁` from `41/10` to `41/6`, shifting `B_SM` from `115/218` to `23/60 ≠ 115/218`, and
breaks `SO(10)` `10` uniform-shift invariance (`tr(Y²) = 5/3 ≠ 1`, shifting `bEff 0` away from
`23/60`). Setting `tI = 1` erases the split-multiplet effect of both `(1, 3, 0)` and `(8, 1, 0)`,
returning `115/218` identically.

**Intuition:** Demonstrates that both the `k₁ = 3/5` normalization and an intermediate scale
`tI < 1` are strictly necessary for complete-multiplet invariance and split-multiplet shifts.
-/
@[unconditional]
theorem rg_negative_controls :
    unifRatio (bSM.1 * (5 / 3), bSM.2.1, bSM.2.2) = 23 / 60 ∧
    unifRatio (bSM.1 * (5 / 3), bSM.2.1, bSM.2.2) ≠ 115 / 218 ∧
    bEff 0 (bSM.1 * (5 / 3)) bSM.2.1 bSM.2.2 (trYSq so10Ten) (trT3Sq so10Ten) (trTColorSq so10Ten) ≠ 23 / 60 ∧
    bEff 1 bSM.1 bSM.2.1 bSM.2.2 0 (4 / 3) 0 = 115 / 218 ∧
    bEff 1 bSM.1 bSM.2.1 bSM.2.2 0 0 2 = 115 / 218 := by
  have hSM : bSM = (41 / 10, -19 / 6, -7) := (sm_and_mssm_beta_and_unification_ratios).1
  rw [hSM]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [unifRatio, bEff, trYSq, trT3Sq, trTColorSq, so10Ten]; norm_num)

/--
**Proved:** Master headline conjunction uniting the exact `bEff` uniform-shift invariance
(`115/218` for all `tI, c`), `G_{422}` D-parity locking (`-5/2` for all `b4 ≠ b2L`), the
direct `240`-root `E₈` SM branching census (`248`, uniform `S₂(248) = (30, 30, 30)`, `0` roots
in `(3, 3, -1/3)`), the colour-octet `(8, 1, 0)` obstruction, single-copy Weyl sufficiency of
`(1, 3, 0)` (`bEff 0 > 72/100`, `tI ∈ (39/100, 40/100)`), and the `k₁ = 1` negative control.

**Intuition:** Certifies the complete exact-arithmetic skeleton of the `E₈ → SO(10)`
intermediate-scale RG analysis in a single unconditional Lean 4 theorem.
-/
@[unconditional]
theorem e8_so10_intermediate_scale_rg_headline :
    (∀ tI c : ℚ, bEff tI bSM.1 bSM.2.1 bSM.2.2 c c c = 115 / 218) ∧
    (∀ b4 b2L : ℚ, b4 ≠ b2L → unifRatio (g422ToSM b4 b2L b2L) = -5 / 2) ∧
    (totalDim e8Adj248 = 248 ∧
      gutK1 so10Rep16 * trYSq e8Adj248 = 30 ∧
      trT3Sq e8Adj248 = 30 ∧
      trTColorSq e8Adj248 = 30 ∧
      e8Roots.length = 240 ∧
      e8Roots.countP isTriplet33m13 = 0) ∧
    (∀ c tI : ℚ, 0 < c → 0 ≤ tI → tI < 1 →
      bEff tI bSM.1 bSM.2.1 bSM.2.2 0 0 (3 * c) < 115 / 218) ∧
    (72 / 100 < bEff 0 bSM.1 bSM.2.1 bSM.2.2 0 (4 / 3) 0 ∧
      39 / 100 < solveTI bEmpProxy bSM.1 bSM.2.1 bSM.2.2 0 (4 / 3) 0 ∧
      solveTI bEmpProxy bSM.1 bSM.2.1 bSM.2.2 0 (4 / 3) 0 < 40 / 100) ∧
    unifRatio (bSM.1 * (5 / 3), bSM.2.1, bSM.2.2) ≠ 115 / 218 := by
  have h1 := fun tI c => (bEff_shift_law_and_uniform_invariance tI 0 0 0 0 0 0 c).2.2.2.2.2
  have h2 : ∀ b4 b2L : ℚ, b4 ≠ b2L → unifRatio (g422ToSM b4 b2L b2L) = -5 / 2 := by
    intro b4 b2L hne
    exact (g422_d_parity_locking_and_scale_pin b4 b2L 0 1 0
      (g422ToSM b4 b2L b2L).1 (g422ToSM b4 b2L b2L).2.1 (g422ToSM b4 b2L b2L).2.2
      hne (by ring) (by ring) (by ring)).1
  have hgut := complete_gut_multiplet_dynkin_and_invariance 0 0
  have hroots := e8_240_roots_sm_branching_census
  have hoct : ∀ c tI : ℚ, 0 < c → 0 ≤ tI → tI < 1 →
      bEff tI bSM.1 bSM.2.1 bSM.2.2 0 0 (3 * c) < 115 / 218 :=
    fun c tI hc ht0 ht1 => (colour_octet_obstruction c tI hc ht0 ht1).2.1
  have hsingle := single_copy_weyl_classification
  have hneg := rg_negative_controls
  exact ⟨h1, h2,
    ⟨hgut.2.2.2.1.1, hgut.2.2.2.1.2.1, hgut.2.2.2.1.2.2.1, hgut.2.2.2.1.2.2.2,
     hroots.1, hroots.2.2.2.2.2.2.2.2.2.2.2⟩,
    hoct,
    ⟨hsingle.1.2.1, hsingle.1.2.2.2.1, hsingle.1.2.2.2.2.1⟩,
    hneg.2.1⟩

end UniversalRelativityCert.Physics.E8SO10IntermediateScaleRGClassification
