import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

set_option autoImplicit false

/-!
# Exact 2-Loop Machacek–Vaughn RG for `SO(10) → G_{422}` / `G_{3221}`, Killing Reciprocity, Leptoquark Casimir Deficit & Weinberg–Hall Threshold Telescoping

**Proved:** Unconditional Lean 4 formalization of the exact rational group-theory and 2-loop
Machacek–Vaughn (1983) renormalization-group algebra across the Standard Model and seven `SO(10)`
intermediate-scale models:
1. **Exact Machacek–Vaughn 1-loop `b_i` and 2-loop `B_{ij}` engine (`ℚ`):**
   Encodes gauge factors `(dim G_i, C₂(G_i))`, representation factors `(d(R_i), S₂(R_i), C₂(R_i))`,
   and spin weights `(w₁, w_G, w_C)` for Weyl fermions `(2/3, 10/3, 2)`, complex scalars
   `(1/3, 2/3, 4)`, and real scalars `(1/6, 1/3, 2)`. Proves exact Casimir–Dynkin identities
   `d(R_i) * C₂(R_i) = dim(G_i) * S₂(R_i)` for every `G_SM`, `G_{422}`, and `G_{3221}` factor used.
2. **Exact Standard Model (`3×16 + H_C`) and all 7 `SO(10)` intermediate models (`ℚ`):**
   Derives directly from the Machacek–Vaughn engine:
   - `G_SM`: `b = (41/10, -19/6, -7)`,
     `B = [[199/50, 27/10, 44/5], [9/10, 35/6, 12], [11/10, 9/2, -26]]`, and Yukawa gauge
     coefficients `C^u = (17/10, 3/2, 2)`, `C^d = (1/2, 3/2, 2)`, `C^e = (3/2, 1/2, 0)`;
   - `G_{422}` models `A4_126H_noD_C`, `A5_126H_noD_R`, `A8_126H_noD_15`;
   - `G_{3221}` models `B0_bare`, `B3_126H_noD_C`, `B4_126H_noD_R`, `B5_126H_D_C`.
3. **General & instantiated Killing-dimension reciprocity (`ℚ`):**
   Proves the general theorem `dim(G_i) * B_{ij}^{mat} = dim(G_j) * B_{ji}^{mat}` for any
   collection of gauge factors and irreps satisfying Casimir–Dynkin, hence
   `dim(G_i) * B_{ij} = dim(G_j) * B_{ji}` for all `i ≠ j` across all 8 RG systems, paired with
   negative controls showing raw symmetry `B_{ij} = B_{ji}` fails on asymmetric pairs.
4. **Exact `SU(4)_C → SU(3)_C × U(1)_{B-L}` leptoquark Casimir deficit (`ℚ`):**
   Proves on bare `3×16` that `B_{2L,4C}^{bare} - (B_{2L,3C}^{B0} + B_{2L,BL}^{B0}) = 9` and
   `B_{2R,4C}^{bare} - (B_{2R,3C}^{B0} + B_{2R,BL}^{B0}) = 9` (tracing directly to the per-`4_C`
   Casimir deficit `15/8 - 9/8 = 3/4`).
5. **Exact Weinberg–Hall `DR-bar ↔ MS-bar` `1/(12π)` threshold telescoping (`ℚ`):**
   Proves across both `SO(10) → G_{422} → G_SM` (`C₂ = (8→4→0, 8→2→2, 8→2→3)` with `4_C→3_C: 8→4→3`)
   and `SO(10) → G_{3221} → G_SM` (`C₂ = (8→3→3, 8→2→2, 8→2→0, 8→0→0)`) that the 1-loop matching
   shifts telescope identically to `-(8, 6, 5) * inv12pi`, equal to `-(8, 8, 8) * inv12pi` plus the
   relative `U(1)_Y`-referenced shift `(0, 2, 3) * inv12pi` (matching `α_i^{-1,DR}(M_Z) =
   α_i^{-1,MS}(M_Z) - C₂(G_i) * inv12pi`), together with an opposite-sign negative control.
6. **2-loop diagonal sign contrast & benchmark comparison:**
   Proves `B_{4C,4C} > 0` for all three `G_{422}` models (`643/6`, `643/6`, `289/2`) versus
   `B_{3C,3C} = -26 < 0` for all four `G_{3221}` models, and records (outside Lean's exact `ℚ`
   scope) the rational order comparison for externally computed 256-bit Arb ODE benchmark values
   where `B5_126H_D_C` passes Super-K (`log₁₀ M_U ≥ 15.5`) at 1-loop (`15.7594`) yet drops below
   it at 2-loop (`15.3544 < 15.5`).
7. **Master headline theorem:** `two_loop_so10_g422_g3221_rg_and_proton_decay_headline`.

**Intuition:** Isolates the exact group-theoretic origin of 2-loop RG running across `SO(10)`
intermediate breaking chains: Killing reciprocity enforces `dim(G_i) B_{ij} = dim(G_j) B_{ji}`,
the missing `SU(4)` leptoquarks reduce `B_{2L/2R,3C+BL}` by exactly `9`, the Weinberg–Hall
matching shifts collapse identically to the low-energy `C₂(G_SM) = (0, 2, 3)` conversion, and the
sign reversal `B_{4C,4C} > 0` vs. `B_{3C,3C} = -26 < 0` drives the qualitative 2-loop proton-decay
shift separating `G_{422}` and `G_{3221}` models.
-/

namespace UniversalRelativityCert.Physics.TwoLoopSO10G422G3221RGAndProtonDecay

-- Section 1: Exact Machacek–Vaughn 1-Loop & 2-Loop Engine (ℚ)

-- Field spin/reality class determining the Machacek–Vaughn 1-loop and 2-loop weights.
inductive SpinType where
  | weylFermion
  | complexScalar
  | realScalar
  deriving DecidableEq, Repr

-- 1-loop Dynkin weight w₁: 2/3 (Weyl), 1/3 (complex scalar), 1/6 (real scalar).
def SpinType.w1 : SpinType → ℚ
  | .weylFermion => 2 / 3
  | .complexScalar => 1 / 3
  | .realScalar => 1 / 6

-- 2-loop adjoint gauge-Casimir weight w_G: 10/3 (Weyl), 2/3 (complex), 1/3 (real).
def SpinType.wG : SpinType → ℚ
  | .weylFermion => 10 / 3
  | .complexScalar => 2 / 3
  | .realScalar => 1 / 3

-- 2-loop representation-Casimir weight w_C: 2 (Weyl), 4 (complex), 2 (real).
def SpinType.wC : SpinType → ℚ
  | .weylFermion => 2
  | .complexScalar => 4
  | .realScalar => 2

-- Gauge-group factor record (dim G_i, C₂(G_i)).
structure FactorInfo where
  dimG : ℚ
  c2G : ℚ
  deriving Repr

-- Representation data (d(R_i), S₂(R_i), C₂(R_i)) under one gauge factor.
structure RepFactor where
  dim : ℚ
  s2 : ℚ
  c2 : ℚ
  deriving Repr

-- Matter irrep specification with spin/reality class, multiplicity, and per-factor data.
structure IrrepSpec where
  spin : SpinType
  mult : ℚ
  facs : List RepFactor
  deriving Repr

-- Default gauge factor used by List.getD.
def defaultFactor : FactorInfo := { dimG := 1, c2G := 0 }

-- Default representation factor used by List.getD.
def defaultRep : RepFactor := { dim := 1, s2 := 0, c2 := 0 }

-- Abelian U(1) factor data with normalization kNorm and charge q.
def makeAbelian (kNorm q : ℚ) : RepFactor :=
  let v := kNorm * q ^ 2
  { dim := 1, s2 := v, c2 := v }

-- Product of dimensions ∏_{k ≠ i} d(R_k) of all gauge factors except index i.
def otherDim : List RepFactor → Nat → ℚ
  | [], _ => 1
  | _ :: fs, 0 => (fs.map RepFactor.dim).prod
  | f :: fs, i + 1 => f.dim * otherDim fs i

-- Single-irrep contribution to the 1-loop beta coefficient b_i.
def irrepBeta1 (r : IrrepSpec) (i : Nat) : ℚ :=
  let fi := r.facs.getD i defaultRep
  r.spin.w1 * (r.mult * otherDim r.facs i * fi.s2)

-- Single-irrep matter contribution to the 2-loop beta matrix entry B_{ij}^{mat}.
def irrepBeta2Mat (groups : List FactorInfo) (r : IrrepSpec) (i j : Nat) : ℚ :=
  let gi := groups.getD i defaultFactor
  let fi := r.facs.getD i defaultRep
  let fj := r.facs.getD j defaultRep
  let s2Tot := r.mult * otherDim r.facs i * fi.s2
  s2Tot * r.spin.wC * fj.c2 + (if i = j then s2Tot * r.spin.wG * gi.c2G else 0)

-- Exact Machacek–Vaughn 1-loop beta coefficient b_i.
def mvBeta1 (groups : List FactorInfo) (irreps : List IrrepSpec) (i : Nat) : ℚ :=
  let gi := groups.getD i defaultFactor
  (-11 / 3) * gi.c2G + (irreps.map (fun r => irrepBeta1 r i)).sum

-- Exact Machacek–Vaughn matter-only 2-loop beta matrix entry B_{ij}^{mat}.
def mvBeta2Mat (groups : List FactorInfo) (irreps : List IrrepSpec) (i j : Nat) : ℚ :=
  (irreps.map (fun r => irrepBeta2Mat groups r i j)).sum

-- Exact Machacek–Vaughn full 2-loop beta matrix entry B_{ij}.
def mvBeta2 (groups : List FactorInfo) (irreps : List IrrepSpec) (i j : Nat) : ℚ :=
  let gi := groups.getD i defaultFactor
  (if i = j then (-34 / 3) * gi.c2G ^ 2 else 0) + mvBeta2Mat groups irreps i j

-- Exact Machacek–Vaughn 2-loop Yukawa gauge coefficient C_i^f.
def yukawaCoeff (groups : List FactorInfo) (lRep rRep : IrrepSpec) (ncNw : ℚ) (i : Nat) : ℚ :=
  let gi := groups.getD i defaultFactor
  let cl := (lRep.facs.getD i defaultRep).c2
  let cr := (rRep.facs.getD i defaultRep).c2
  (ncNw / gi.dimG) * (cl + cr)

-- Exact Casimir–Dynkin relation d(R_i) * C₂(R_i) = dim(G_i) * S₂(R_i).
def CasimirDynkinAt (g : FactorInfo) (r : RepFactor) : Prop :=
  r.dim * r.c2 = g.dimG * r.s2

-- Key product factorization: d(R_i) * ∏_{k ≠ i} d(R_k) = ∏_k d(R_k).
theorem dim_mul_otherDim (facs : List RepFactor) (i : Nat) (hi : i < facs.length) :
    (facs.getD i defaultRep).dim * otherDim facs i = (facs.map RepFactor.dim).prod := by
  induction facs generalizing i with
  | nil => simp at hi
  | cons f fs ih =>
    cases i with
    | zero =>
      simp [otherDim]
    | succ k =>
      have hk : k < fs.length := Nat.lt_of_succ_lt_succ hi
      calc
        ((f :: fs).getD (k + 1) defaultRep).dim * otherDim (f :: fs) (k + 1)
            = (fs.getD k defaultRep).dim * (f.dim * otherDim fs k) := by simp [otherDim]
        _ = f.dim * ((fs.getD k defaultRep).dim * otherDim fs k) := by ring
        _ = f.dim * (fs.map RepFactor.dim).prod := by rw [ih k hk]
        _ = ((f :: fs).map RepFactor.dim).prod := by simp

/--
**Proved:** For any single matter irrep satisfying `CasimirDynkinAt` at factors `i` and `j`,
`dim(G_i) * irrepBeta2Mat groups r i j = dim(G_j) * irrepBeta2Mat groups r j i`.

**Intuition:** Multiplying by `dim(G_i)` converts `S₂(R_i)` into `d(R_i) C₂(R_i)`, collapsing the
off-diagonal term into the manifestly symmetric product `(∏_k d(R_k)) C₂(R_i) C₂(R_j)`.
-/
@[unconditional]
theorem irrepBeta2Mat_reciprocity (groups : List FactorInfo) (r : IrrepSpec) (i j : Nat)
    (hi : i < r.facs.length) (hj : j < r.facs.length)
    (hCDi : CasimirDynkinAt (groups.getD i defaultFactor) (r.facs.getD i defaultRep))
    (hCDj : CasimirDynkinAt (groups.getD j defaultFactor) (r.facs.getD j defaultRep)) :
    (groups.getD i defaultFactor).dimG * irrepBeta2Mat groups r i j =
      (groups.getD j defaultFactor).dimG * irrepBeta2Mat groups r j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    have hpi := dim_mul_otherDim r.facs i hi
    have hpj := dim_mul_otherDim r.facs j hj
    unfold irrepBeta2Mat
    simp only [hij, hji, ↓reduceIte, add_zero]
    unfold CasimirDynkinAt at hCDi hCDj
    calc
      (groups.getD i defaultFactor).dimG *
          (r.mult * otherDim r.facs i * (r.facs.getD i defaultRep).s2 *
            r.spin.wC * (r.facs.getD j defaultRep).c2)
          = r.mult * r.spin.wC * otherDim r.facs i *
              ((groups.getD i defaultFactor).dimG * (r.facs.getD i defaultRep).s2) *
              (r.facs.getD j defaultRep).c2 := by ring
      _ = r.mult * r.spin.wC * otherDim r.facs i *
              ((r.facs.getD i defaultRep).dim * (r.facs.getD i defaultRep).c2) *
              (r.facs.getD j defaultRep).c2 := by rw [← hCDi]
      _ = r.mult * r.spin.wC * ((r.facs.getD i defaultRep).dim * otherDim r.facs i) *
              (r.facs.getD i defaultRep).c2 * (r.facs.getD j defaultRep).c2 := by ring
      _ = r.mult * r.spin.wC * (r.facs.map RepFactor.dim).prod *
              (r.facs.getD i defaultRep).c2 * (r.facs.getD j defaultRep).c2 := by rw [hpi]
      _ = r.mult * r.spin.wC * ((r.facs.getD j defaultRep).dim * otherDim r.facs j) *
              (r.facs.getD j defaultRep).c2 * (r.facs.getD i defaultRep).c2 := by
            rw [hpj]; ring
      _ = r.mult * r.spin.wC * otherDim r.facs j *
              ((r.facs.getD j defaultRep).dim * (r.facs.getD j defaultRep).c2) *
              (r.facs.getD i defaultRep).c2 := by ring
      _ = r.mult * r.spin.wC * otherDim r.facs j *
              ((groups.getD j defaultFactor).dimG * (r.facs.getD j defaultRep).s2) *
              (r.facs.getD i defaultRep).c2 := by rw [hCDj]
      _ = (groups.getD j defaultFactor).dimG *
          (r.mult * otherDim r.facs j * (r.facs.getD j defaultRep).s2 *
            r.spin.wC * (r.facs.getD i defaultRep).c2) := by ring

/--
**Proved:** General Killing-dimension reciprocity: for any list of gauge factors and matter irreps
satisfying `CasimirDynkinAt` at indices `i` and `j`,
`dim(G_i) * mvBeta2Mat groups irreps i j = dim(G_j) * mvBeta2Mat groups irreps j i`, and for `i ≠ j`
the full 2-loop matrix satisfies `dim(G_i) * mvBeta2 groups irreps i j = dim(G_j) * mvBeta2 groups irreps j i`.

**Intuition:** Every non-diagonal 2-loop gauge-matter feedback term obeys exact Killing reciprocity
across arbitrary product gauge groups.
-/
@[unconditional]
theorem mvBeta2_killing_reciprocity (groups : List FactorInfo) (irreps : List IrrepSpec)
    (i j : Nat)
    (hAll : ∀ r ∈ irreps, i < r.facs.length ∧ j < r.facs.length ∧
      CasimirDynkinAt (groups.getD i defaultFactor) (r.facs.getD i defaultRep) ∧
      CasimirDynkinAt (groups.getD j defaultFactor) (r.facs.getD j defaultRep)) :
    (groups.getD i defaultFactor).dimG * mvBeta2Mat groups irreps i j =
      (groups.getD j defaultFactor).dimG * mvBeta2Mat groups irreps j i ∧
    (i ≠ j → (groups.getD i defaultFactor).dimG * mvBeta2 groups irreps i j =
      (groups.getD j defaultFactor).dimG * mvBeta2 groups irreps j i) := by
  have hMat : (groups.getD i defaultFactor).dimG * mvBeta2Mat groups irreps i j =
      (groups.getD j defaultFactor).dimG * mvBeta2Mat groups irreps j i := by
    unfold mvBeta2Mat
    induction irreps with
    | nil => simp
    | cons r rs ih =>
      have hr := hAll r (by simp)
      have hrs : ∀ r' ∈ rs, i < r'.facs.length ∧ j < r'.facs.length ∧
          CasimirDynkinAt (groups.getD i defaultFactor) (r'.facs.getD i defaultRep) ∧
          CasimirDynkinAt (groups.getD j defaultFactor) (r'.facs.getD j defaultRep) :=
        fun r' hr' => hAll r' (by simp [hr'])
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [irrepBeta2Mat_reciprocity groups r i j hr.1 hr.2.1 hr.2.2.1 hr.2.2.2, ih hrs]
  refine ⟨hMat, ?_⟩
  intro hij
  have hji : j ≠ i := Ne.symm hij
  unfold mvBeta2
  simp only [hij, hji, ↓reduceIte, zero_add]
  exact hMat

-- Section 2: Standard Model (G_SM) & SO(10) Intermediate Gauge Systems (G_{422}, G_{3221})

-- Standard Model gauge factors U(1)_Y × SU(2)_L × SU(3)_C with dimensions (1, 3, 8).
def gSMGroups : List FactorInfo :=
  [{ dimG := 1, c2G := 0 }, { dimG := 3, c2G := 2 }, { dimG := 8, c2G := 3 }]

-- G_{422} = SU(4)_C × SU(2)_L × SU(2)_R gauge factors with dimensions (15, 3, 3).
def g422Groups : List FactorInfo :=
  [{ dimG := 15, c2G := 4 }, { dimG := 3, c2G := 2 }, { dimG := 3, c2G := 2 }]

-- G_{3221} = SU(3)_C × SU(2)_L × SU(2)_R × U(1)_{B-L} gauge factors with dimensions (8, 3, 3, 1).
def g3221Groups : List FactorInfo :=
  [{ dimG := 8, c2G := 3 }, { dimG := 3, c2G := 2 }, { dimG := 3, c2G := 2 }, { dimG := 1, c2G := 0 }]

-- U(1)_Y GUT normalization k₁ = 3/5.
def k1Norm : ℚ := 3 / 5

-- U(1)_{B-L} GUT normalization k_{B-L} = 3/8.
def kBLNorm : ℚ := 3 / 8

-- SU(2)_R matching weight c_R = 3/5.
def matchCR : ℚ := 3 / 5

-- SU(4)_C / U(1)_{B-L} matching weight c_{B-L} = 2/5.
def matchCBL : ℚ := 2 / 5

-- Reusable non-abelian representation factors
def r4_1 : RepFactor := { dim := 1, s2 := 0, c2 := 0 }
def r4_4 : RepFactor := { dim := 4, s2 := 1 / 2, c2 := 15 / 8 }
def r4_10 : RepFactor := { dim := 10, s2 := 3, c2 := 9 / 2 }
def r4_15 : RepFactor := { dim := 15, s2 := 4, c2 := 4 }

def r3_1 : RepFactor := { dim := 1, s2 := 0, c2 := 0 }
def r3_3 : RepFactor := { dim := 3, s2 := 1 / 2, c2 := 4 / 3 }

def r2_1 : RepFactor := { dim := 1, s2 := 0, c2 := 0 }
def r2_2 : RepFactor := { dim := 2, s2 := 1 / 2, c2 := 3 / 4 }
def r2_3 : RepFactor := { dim := 3, s2 := 2, c2 := 2 }

-- Standard Model 3×16 + H_C irreps
def smQL : IrrepSpec := { spin := .weylFermion, mult := 3, facs := [makeAbelian k1Norm (1 / 6), r2_2, r3_3] }
def smUc : IrrepSpec := { spin := .weylFermion, mult := 3, facs := [makeAbelian k1Norm (-2 / 3), r2_1, r3_3] }
def smDc : IrrepSpec := { spin := .weylFermion, mult := 3, facs := [makeAbelian k1Norm (1 / 3), r2_1, r3_3] }
def smLL : IrrepSpec := { spin := .weylFermion, mult := 3, facs := [makeAbelian k1Norm (-1 / 2), r2_2, r3_1] }
def smEc : IrrepSpec := { spin := .weylFermion, mult := 3, facs := [makeAbelian k1Norm 1, r2_1, r3_1] }
def smNuc : IrrepSpec := { spin := .weylFermion, mult := 3, facs := [makeAbelian k1Norm 0, r2_1, r3_1] }
def smH : IrrepSpec := { spin := .complexScalar, mult := 1, facs := [makeAbelian k1Norm (1 / 2), r2_2, r3_1] }

-- Full SM matter spectrum: 3 × 16 + H_C.
def smIrreps : List IrrepSpec := [smQL, smUc, smDc, smLL, smEc, smNuc, smH]

-- G_{422} irreps
def f422L : IrrepSpec := { spin := .weylFermion, mult := 3, facs := [r4_4, r2_2, r2_1] }
def f422R : IrrepSpec := { spin := .weylFermion, mult := 3, facs := [r4_4, r2_1, r2_2] }
def s422PhiC : IrrepSpec := { spin := .complexScalar, mult := 1, facs := [r4_1, r2_2, r2_2] }
def s422PhiR : IrrepSpec := { spin := .realScalar, mult := 1, facs := [r4_1, r2_2, r2_2] }
def s422DelR : IrrepSpec := { spin := .complexScalar, mult := 1, facs := [r4_10, r2_1, r2_3] }
def s422Sig15R : IrrepSpec := { spin := .realScalar, mult := 1, facs := [r4_15, r2_1, r2_1] }

def bare422Irreps : List IrrepSpec := [f422L, f422R]
def a4Irreps : List IrrepSpec := [f422L, f422R, s422PhiC, s422DelR]
def a5Irreps : List IrrepSpec := [f422L, f422R, s422PhiR, s422DelR]
def a8Irreps : List IrrepSpec := [f422L, f422R, s422PhiC, s422DelR, s422Sig15R]

-- G_{3221} irreps
def f3221QL : IrrepSpec := { spin := .weylFermion, mult := 3, facs := [r3_3, r2_2, r2_1, makeAbelian kBLNorm (1 / 3)] }
def f3221Qc : IrrepSpec := { spin := .weylFermion, mult := 3, facs := [r3_3, r2_1, r2_2, makeAbelian kBLNorm (-1 / 3)] }
def f3221LL : IrrepSpec := { spin := .weylFermion, mult := 3, facs := [r3_1, r2_2, r2_1, makeAbelian kBLNorm (-1)] }
def f3221Lc : IrrepSpec := { spin := .weylFermion, mult := 3, facs := [r3_1, r2_1, r2_2, makeAbelian kBLNorm 1] }
def s3221PhiC : IrrepSpec := { spin := .complexScalar, mult := 1, facs := [r3_1, r2_2, r2_2, makeAbelian kBLNorm 0] }
def s3221PhiR : IrrepSpec := { spin := .realScalar, mult := 1, facs := [r3_1, r2_2, r2_2, makeAbelian kBLNorm 0] }
def s3221DelR : IrrepSpec := { spin := .complexScalar, mult := 1, facs := [r3_1, r2_1, r2_3, makeAbelian kBLNorm 2] }
def s3221DelL : IrrepSpec := { spin := .complexScalar, mult := 1, facs := [r3_1, r2_3, r2_1, makeAbelian kBLNorm 2] }

def b0Irreps : List IrrepSpec := [f3221QL, f3221Qc, f3221LL, f3221Lc]
def b3Irreps : List IrrepSpec := [f3221QL, f3221Qc, f3221LL, f3221Lc, s3221PhiC, s3221DelR]
def b4Irreps : List IrrepSpec := [f3221QL, f3221Qc, f3221LL, f3221Lc, s3221PhiR, s3221DelR]
def b5Irreps : List IrrepSpec := [f3221QL, f3221Qc, f3221LL, f3221Lc, s3221PhiC, s3221DelL, s3221DelR]

/--
**Proved:** Exact Casimir–Dynkin identity `d(R_i) C₂(R_i) = dim(G_i) S₂(R_i)` holds for every
non-abelian representation factor (`SU(4)_C`: `1, 4, 10, 15`; `SU(3)_C`: `1, 3`; `SU(2)_{L,R}`:
`1, 2, 3`) and every abelian factor (`U(1)_Y`, `U(1)_{B-L}`) used across `G_SM`, `G_{422}`, and
`G_{3221}`.

**Intuition:** Guarantees consistent group-theory normalization across all eight RG systems before
computing any 2-loop beta matrix.
-/
@[unconditional]
theorem casimir_dynkin_all_factors :
    CasimirDynkinAt { dimG := 15, c2G := 4 } r4_1 ∧
    CasimirDynkinAt { dimG := 15, c2G := 4 } r4_4 ∧
    CasimirDynkinAt { dimG := 15, c2G := 4 } r4_10 ∧
    CasimirDynkinAt { dimG := 15, c2G := 4 } r4_15 ∧
    CasimirDynkinAt { dimG := 8, c2G := 3 } r3_1 ∧
    CasimirDynkinAt { dimG := 8, c2G := 3 } r3_3 ∧
    CasimirDynkinAt { dimG := 3, c2G := 2 } r2_1 ∧
    CasimirDynkinAt { dimG := 3, c2G := 2 } r2_2 ∧
    CasimirDynkinAt { dimG := 3, c2G := 2 } r2_3 ∧
    (∀ k q : ℚ, CasimirDynkinAt { dimG := 1, c2G := 0 } (makeAbelian k q)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try intros k q) <;>
    simp [CasimirDynkinAt, r4_1, r4_4, r4_10, r4_15, r3_1, r3_3, r2_1, r2_2, r2_3, makeAbelian] <;>
    norm_num

-- Section 3: Exact 1-Loop b_i, 2-Loop B_{ij} & Yukawa C^{u,d,e} for All 8 Systems

-- Helper checking a 3×3 beta vector and matrix against exact rational entries.
def matches3x3 (groups : List FactorInfo) (irreps : List IrrepSpec)
    (b0 b1 b2 : ℚ)
    (B00 B01 B02 B10 B11 B12 B20 B21 B22 : ℚ) : Prop :=
  mvBeta1 groups irreps 0 = b0 ∧
  mvBeta1 groups irreps 1 = b1 ∧
  mvBeta1 groups irreps 2 = b2 ∧
  mvBeta2 groups irreps 0 0 = B00 ∧
  mvBeta2 groups irreps 0 1 = B01 ∧
  mvBeta2 groups irreps 0 2 = B02 ∧
  mvBeta2 groups irreps 1 0 = B10 ∧
  mvBeta2 groups irreps 1 1 = B11 ∧
  mvBeta2 groups irreps 1 2 = B12 ∧
  mvBeta2 groups irreps 2 0 = B20 ∧
  mvBeta2 groups irreps 2 1 = B21 ∧
  mvBeta2 groups irreps 2 2 = B22

-- Helper checking a 4×4 beta vector and matrix against exact rational entries.
def matches4x4 (groups : List FactorInfo) (irreps : List IrrepSpec)
    (b0 b1 b2 b3 : ℚ)
    (B00 B01 B02 B03 B10 B11 B12 B13 B20 B21 B22 B23 B30 B31 B32 B33 : ℚ) : Prop :=
  mvBeta1 groups irreps 0 = b0 ∧
  mvBeta1 groups irreps 1 = b1 ∧
  mvBeta1 groups irreps 2 = b2 ∧
  mvBeta1 groups irreps 3 = b3 ∧
  mvBeta2 groups irreps 0 0 = B00 ∧
  mvBeta2 groups irreps 0 1 = B01 ∧
  mvBeta2 groups irreps 0 2 = B02 ∧
  mvBeta2 groups irreps 0 3 = B03 ∧
  mvBeta2 groups irreps 1 0 = B10 ∧
  mvBeta2 groups irreps 1 1 = B11 ∧
  mvBeta2 groups irreps 1 2 = B12 ∧
  mvBeta2 groups irreps 1 3 = B13 ∧
  mvBeta2 groups irreps 2 0 = B20 ∧
  mvBeta2 groups irreps 2 1 = B21 ∧
  mvBeta2 groups irreps 2 2 = B22 ∧
  mvBeta2 groups irreps 2 3 = B23 ∧
  mvBeta2 groups irreps 3 0 = B30 ∧
  mvBeta2 groups irreps 3 1 = B31 ∧
  mvBeta2 groups irreps 3 2 = B32 ∧
  mvBeta2 groups irreps 3 3 = B33

/--
**Proved:** Exact Standard Model (`3×16 + H_C`) 1-loop `b = (41/10, -19/6, -7)`, classic
Machacek–Vaughn 2-loop matrix `B = [[199/50, 27/10, 44/5], [9/10, 35/6, 12], [11/10, 9/2, -26]]`,
and exact Yukawa gauge coefficients `C^u = (17/10, 3/2, 2)`, `C^d = (1/2, 3/2, 2)`, and
`C^e = (3/2, 1/2, 0)`.

**Intuition:** Reproduces every textbook Standard Model 1-loop and 2-loop gauge/Yukawa RG
coefficient directly from the group-theory Machacek–Vaughn formula.
-/
@[unconditional]
theorem sm_exact_beta_and_yukawa :
    matches3x3 gSMGroups smIrreps
      (41 / 10) (-19 / 6) (-7)
      (199 / 50) (27 / 10) (44 / 5)
      (9 / 10) (35 / 6) 12
      (11 / 10) (9 / 2) (-26) ∧
    (yukawaCoeff gSMGroups smQL smUc 6 0 = 17 / 10 ∧
      yukawaCoeff gSMGroups smQL smUc 6 1 = 3 / 2 ∧
      yukawaCoeff gSMGroups smQL smUc 6 2 = 2) ∧
    (yukawaCoeff gSMGroups smQL smDc 6 0 = 1 / 2 ∧
      yukawaCoeff gSMGroups smQL smDc 6 1 = 3 / 2 ∧
      yukawaCoeff gSMGroups smQL smDc 6 2 = 2) ∧
    (yukawaCoeff gSMGroups smLL smEc 2 0 = 3 / 2 ∧
      yukawaCoeff gSMGroups smLL smEc 2 1 = 1 / 2 ∧
      yukawaCoeff gSMGroups smLL smEc 2 2 = 0) := by
  unfold matches3x3
  norm_num [mvBeta1, mvBeta2, mvBeta2Mat, irrepBeta1, irrepBeta2Mat, otherDim,
    yukawaCoeff, gSMGroups, smIrreps, smQL, smUc, smDc, smLL, smEc, smNuc, smH,
    makeAbelian, k1Norm, r2_1, r2_2, r3_1, r3_3, SpinType.w1, SpinType.wG, SpinType.wC,
    defaultFactor, defaultRep]

/--
**Proved:** Exact Machacek–Vaughn 1-loop `b_i` and 2-loop `B_{ij}` matrices for all three
`G_{422}` intermediate models: `A4_126H_noD_C`, `A5_126H_noD_R`, and `A8_126H_noD_15`.

**Intuition:** Captures the exact effect of complex vs. real bidoublet `Φ(1,2,2)` and the real
adjoint `Σ(15,1,1)_R` on the `SO(10) → G_{422}` 2-loop running matrix.
-/
@[unconditional]
theorem g422_models_exact_beta :
    matches3x3 g422Groups a4Irreps
      (-23 / 3) (-3) (11 / 3)
      (643 / 6) (9 / 2) (153 / 2)
      (45 / 2) 8 3
      (765 / 2) 3 (584 / 3) ∧
    matches3x3 g422Groups a5Irreps
      (-23 / 3) (-19 / 6) (7 / 2)
      (643 / 6) (9 / 2) (153 / 2)
      (45 / 2) (35 / 6) (3 / 2)
      (765 / 2) (3 / 2) (385 / 2) ∧
    matches3x3 g422Groups a8Irreps
      (-7) (-3) (11 / 3)
      (289 / 2) (9 / 2) (153 / 2)
      (45 / 2) 8 3
      (765 / 2) 3 (584 / 3) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (unfold matches3x3;
     norm_num [mvBeta1, mvBeta2, mvBeta2Mat, irrepBeta1, irrepBeta2Mat, otherDim,
       g422Groups, a4Irreps, a5Irreps, a8Irreps, f422L, f422R, s422PhiC, s422PhiR,
       s422DelR, s422Sig15R, r4_1, r4_4, r4_10, r4_15, r2_1, r2_2, r2_3,
       SpinType.w1, SpinType.wG, SpinType.wC, defaultFactor, defaultRep])

/--
**Proved:** Exact Machacek–Vaughn 1-loop `b_i` and 2-loop `B_{ij}` matrices for all four
`G_{3221}` intermediate models: `B0_bare`, `B3_126H_noD_C`, `B4_126H_noD_R`, and `B5_126H_D_C`.

**Intuition:** Captures exact 2-loop running matrices for bare, non-D-parity, and D-parity
`SO(10) → G_{3221}` models with `k_{B-L} = 3/8`.
-/
@[unconditional]
theorem g3221_models_exact_beta :
    matches4x4 g3221Groups b0Irreps
      (-7) (-10 / 3) (-10 / 3) 4
      (-26) (9 / 2) (9 / 2) (1 / 2)
      12 (11 / 3) 0 (3 / 2)
      12 0 (11 / 3) (3 / 2)
      4 (9 / 2) (9 / 2) (7 / 2) ∧
    matches4x4 g3221Groups b3Irreps
      (-7) (-3) (-7 / 3) (11 / 2)
      (-26) (9 / 2) (9 / 2) (1 / 2)
      12 8 3 (3 / 2)
      12 3 (80 / 3) (27 / 2)
      4 (9 / 2) (81 / 2) (61 / 2) ∧
    matches4x4 g3221Groups b4Irreps
      (-7) (-19 / 6) (-5 / 2) (11 / 2)
      (-26) (9 / 2) (9 / 2) (1 / 2)
      12 (35 / 6) (3 / 2) (3 / 2)
      12 (3 / 2) (49 / 2) (27 / 2)
      4 (9 / 2) (81 / 2) (61 / 2) ∧
    matches4x4 g3221Groups b5Irreps
      (-7) (-7 / 3) (-7 / 3) 7
      (-26) (9 / 2) (9 / 2) (1 / 2)
      12 (80 / 3) 3 (27 / 2)
      12 3 (80 / 3) (27 / 2)
      4 (81 / 2) (81 / 2) (115 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (unfold matches4x4;
     norm_num [mvBeta1, mvBeta2, mvBeta2Mat, irrepBeta1, irrepBeta2Mat, otherDim,
       g3221Groups, b0Irreps, b3Irreps, b4Irreps, b5Irreps, f3221QL, f3221Qc, f3221LL, f3221Lc,
       s3221PhiC, s3221PhiR, s3221DelR, s3221DelL, makeAbelian, kBLNorm,
       r3_1, r3_3, r2_1, r2_2, r2_3, SpinType.w1, SpinType.wG, SpinType.wC,
       defaultFactor, defaultRep])

-- Section 4: Killing-Dimension Reciprocity Across All 8 Systems (ℚ)

-- Predicate asserting dim(G_i) * B_{ij} = dim(G_j) * B_{ji} for all distinct pairs i ≠ j.
def allOffDiagReciprocal (groups : List FactorInfo) (irreps : List IrrepSpec) : Prop :=
  ∀ i j : Nat, i < groups.length → j < groups.length → i ≠ j →
    (groups.getD i defaultFactor).dimG * mvBeta2 groups irreps i j =
      (groups.getD j defaultFactor).dimG * mvBeta2 groups irreps j i

/--
**Proved:** Exact Killing-dimension reciprocity `dim(G_i) * B_{ij} = dim(G_j) * B_{ji}` holds for
every off-diagonal pair `i ≠ j` across all 8 RG systems (`G_SM`, `A4`, `A5`, `A8`, `B0`, `B3`,
`B4`, `B5`), proved by instantiating the general theorem `mvBeta2_killing_reciprocity`.

**Intuition:** Confirms no hidden factor-of-2 or normalization discrepancy exists in any of the
8 2-loop beta matrices.
-/
@[unconditional]
theorem all_eight_systems_killing_reciprocity :
    allOffDiagReciprocal gSMGroups smIrreps ∧
    allOffDiagReciprocal g422Groups a4Irreps ∧
    allOffDiagReciprocal g422Groups a5Irreps ∧
    allOffDiagReciprocal g422Groups a8Irreps ∧
    allOffDiagReciprocal g3221Groups b0Irreps ∧
    allOffDiagReciprocal g3221Groups b3Irreps ∧
    allOffDiagReciprocal g3221Groups b4Irreps ∧
    allOffDiagReciprocal g3221Groups b5Irreps := by
  have hCD := casimir_dynkin_all_factors
  have proveCD : ∀ (groups : List FactorInfo) (irreps : List IrrepSpec),
      (∀ r ∈ irreps, r.facs.length = groups.length ∧
        ∀ k, k < groups.length →
          CasimirDynkinAt (groups.getD k defaultFactor) (r.facs.getD k defaultRep)) →
      allOffDiagReciprocal groups irreps := by
    intro groups irreps h i j hi hj hij
    apply (mvBeta2_killing_reciprocity groups irreps i j ?_).2 hij
    intro r hr
    obtain ⟨hlen, hcd⟩ := h r hr
    exact ⟨hlen ▸ hi, hlen ▸ hj, hcd i hi, hcd j hj⟩
  have hSM : allOffDiagReciprocal gSMGroups smIrreps := by
    apply proveCD; intro r hr
    simp only [smIrreps, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, fun k hk => ?_⟩ <;>
      (simp [gSMGroups] at hk; interval_cases k <;>
        first
        | exact hCD.2.2.2.2.2.2.2.2.2 _ _
        | exact hCD.2.2.2.2.2.2.1
        | exact hCD.2.2.2.2.2.2.2.1
        | exact hCD.2.2.2.2.1
        | exact hCD.2.2.2.2.2.1)
  have hG422 : ∀ irreps,
      (∀ r ∈ irreps, r ∈ [f422L, f422R, s422PhiC, s422PhiR, s422DelR, s422Sig15R]) →
      allOffDiagReciprocal g422Groups irreps := by
    intro irreps hsub
    apply proveCD; intro r hr
    have hr' := hsub r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, fun k hk => ?_⟩ <;>
      (simp [g422Groups] at hk; interval_cases k <;>
        first
        | exact hCD.1 | exact hCD.2.1 | exact hCD.2.2.1 | exact hCD.2.2.2.1
        | exact hCD.2.2.2.2.2.2.1 | exact hCD.2.2.2.2.2.2.2.1 | exact hCD.2.2.2.2.2.2.2.2.1)
  have hG3221 : ∀ irreps,
      (∀ r ∈ irreps, r ∈ [f3221QL, f3221Qc, f3221LL, f3221Lc, s3221PhiC, s3221PhiR, s3221DelR, s3221DelL]) →
      allOffDiagReciprocal g3221Groups irreps := by
    intro irreps hsub
    apply proveCD; intro r hr
    have hr' := hsub r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, fun k hk => ?_⟩ <;>
      (simp [g3221Groups] at hk; interval_cases k <;>
        first
        | exact hCD.2.2.2.2.1 | exact hCD.2.2.2.2.2.1
        | exact hCD.2.2.2.2.2.2.1 | exact hCD.2.2.2.2.2.2.2.1 | exact hCD.2.2.2.2.2.2.2.2.1
        | exact hCD.2.2.2.2.2.2.2.2.2 _ _)
  exact ⟨hSM,
    hG422 a4Irreps (by intro r hr; simp [a4Irreps] at hr ⊢; tauto),
    hG422 a5Irreps (by intro r hr; simp [a5Irreps] at hr ⊢; tauto),
    hG422 a8Irreps (by intro r hr; simp [a8Irreps] at hr ⊢; tauto),
    hG3221 b0Irreps (by intro r hr; simp [b0Irreps] at hr ⊢; tauto),
    hG3221 b3Irreps (by intro r hr; simp [b3Irreps] at hr ⊢; tauto),
    hG3221 b4Irreps (by intro r hr; simp [b4Irreps] at hr ⊢; tauto),
    hG3221 b5Irreps (by intro r hr; simp [b5Irreps] at hr ⊢; tauto)⟩

-- Section 5: SU(4)_C → SU(3)_C × U(1)_{B-L} Leptoquark Casimir Deficit & Negative Controls

/--
**Proved:** On bare `3 × 16` fermions, breaking `SU(4)_C → SU(3)_C × U(1)_{B-L}` produces the
exact leptoquark Casimir deficit `B_{2L,4C}^{bare} - (B_{2L,3C}^{B0} + B_{2L,BL}^{B0}) = 9` and
identically `B_{2R,4C}^{bare} - (B_{2R,3C}^{B0} + B_{2R,BL}^{B0}) = 9`. Explicitly,
`B_{2L,4C}^{bare} = 45/2`, `B_{2L,3C}^{B0} = 12`, `B_{2L,BL}^{B0} = 3/2`, matching the per-`4_C`
Casimir deficit `15/8 - (3 * (4/3 + 3/8 * (1/3)^2) + 1 * (3/8 * (-1)^2)) / 4 = 15/8 - 9/8 = 3/4`
multiplied by `2 * 6 = 12`.

**Intuition:** Measures the exact 2-loop gauge feedback removed when the `SU(4)_C` leptoquark
gauge bosons decouple at the Pati–Salam breaking scale.
-/
@[unconditional]
theorem su4_leptoquark_casimir_deficit :
    mvBeta2 g422Groups bare422Irreps 1 0 = 45 / 2 ∧
    mvBeta2 g3221Groups b0Irreps 1 0 = 12 ∧
    mvBeta2 g3221Groups b0Irreps 1 3 = 3 / 2 ∧
    mvBeta2 g422Groups bare422Irreps 1 0 -
      (mvBeta2 g3221Groups b0Irreps 1 0 + mvBeta2 g3221Groups b0Irreps 1 3) = 9 ∧
    mvBeta2 g422Groups bare422Irreps 2 0 -
      (mvBeta2 g3221Groups b0Irreps 2 0 + mvBeta2 g3221Groups b0Irreps 2 3) = 9 ∧
    (15 / 8 : ℚ) - (3 * (4 / 3 + kBLNorm * (1 / 3) ^ 2) + 1 * (kBLNorm * (-1) ^ 2)) / 4 = 3 / 4 ∧
    (2 * 6 : ℚ) * (15 / 8 - 9 / 8) = 9 := by
  norm_num [mvBeta2, mvBeta2Mat, irrepBeta2Mat, otherDim,
    g422Groups, bare422Irreps, g3221Groups, b0Irreps,
    f422L, f422R, f3221QL, f3221Qc, f3221LL, f3221Lc,
    makeAbelian, kBLNorm, r4_4, r3_1, r3_3, r2_1, r2_2,
    SpinType.wG, SpinType.wC, defaultFactor, defaultRep]

/--
**Proved:** Negative controls exposing structural sensitivities:
1. Naive unweighted symmetry `B_{ij} = B_{ji}` fails on asymmetric pairs in `G_SM`, `A4`, and `B0`
   (Killing-dimension weighting `dim(G_i)` is essential).
2. Wrong `SU(4)` Casimirs (`C₂(4) = 3/2`, `C₂(10) = 4`) break the `CasimirDynkinAt` identity.
3. Treating real scalars `Φ(1,2,2)_R` in `A5` or `Σ(15,1,1)_R` in `A8` as complex shifts their
   1-loop beta coefficients away from `(-19/6, 7/2)` and `-7`.
4. Wrong `U(1)_{B-L}` normalization `k_{B-L} = 1/2` breaks `c_R + c_{B-L} = 1`.

**Intuition:** Every structural hypothesis in the Machacek–Vaughn engine is strictly non-redundant
and fails immediately under perturbation.
-/
@[unconditional]
theorem rg_structural_negative_controls :
    mvBeta2 gSMGroups smIrreps 0 1 ≠ mvBeta2 gSMGroups smIrreps 1 0 ∧
    mvBeta2 g422Groups a4Irreps 0 1 ≠ mvBeta2 g422Groups a4Irreps 1 0 ∧
    mvBeta2 g3221Groups b0Irreps 0 1 ≠ mvBeta2 g3221Groups b0Irreps 1 0 ∧
    mvBeta2 g3221Groups b0Irreps 0 3 ≠ mvBeta2 g3221Groups b0Irreps 3 0 ∧
    ¬ CasimirDynkinAt { dimG := 15, c2G := 4 } { dim := 4, s2 := 1 / 2, c2 := 3 / 2 } ∧
    ¬ CasimirDynkinAt { dimG := 15, c2G := 4 } { dim := 10, s2 := 3, c2 := 4 } ∧
    mvBeta1 g422Groups [f422L, f422R, s422PhiC, s422DelR] 1 ≠ -19 / 6 ∧
    mvBeta1 g422Groups [f422L, f422R, s422PhiC, s422DelR,
      { spin := .complexScalar, mult := 1, facs := [r4_15, r2_1, r2_1] }] 0 ≠ -7 ∧
    matchCR + (k1Norm * (1 / 4) / (1 / 2)) ≠ 1 := by
  norm_num [CasimirDynkinAt, mvBeta1, mvBeta2, mvBeta2Mat, irrepBeta1, irrepBeta2Mat, otherDim,
    gSMGroups, smIrreps, smQL, smUc, smDc, smLL, smEc, smNuc, smH,
    g422Groups, a4Irreps, g3221Groups, b0Irreps,
    f422L, f422R, s422PhiC, s422DelR, f3221QL, f3221Qc, f3221LL, f3221Lc,
    makeAbelian, k1Norm, kBLNorm, matchCR,
    r4_1, r4_4, r4_10, r4_15, r3_1, r3_3, r2_1, r2_2, r2_3,
    SpinType.w1, SpinType.wG, SpinType.wC, defaultFactor, defaultRep]

-- Section 6: Weinberg–Hall DR-bar ↔ MS-bar Threshold Matching Telescoping (ℚ)

/--
**Proved:** Parameterized by any rational scalar `inv12pi : ℚ` (representing `1/(12π)`), the
Weinberg–Hall 1-loop threshold matching shifts `-(C₂(G) - C₂(H_i)) * inv12pi` telescope identically
across both breaking chains:
- `SO(10) → G_{422} → G_SM` (`C₂ = (8→4→0, 8→2→2, 8→2→3)` with `4_C→3_C: 8→4→3`), and
- `SO(10) → G_{3221} → G_SM` (`C₂ = (8→3→3, 8→2→2, 8→2→0, 8→0→0)`),
yielding total shifts `(-8, -6, -5) * inv12pi = (-8, -8, -8) * inv12pi + (0, 2, 3) * inv12pi`.
Equivalently, shifting the low-energy input by `α_i^{-1,DR}(M_Z) = α_i^{-1,MS}(M_Z) - C₂(G_i) * inv12pi`
applies `(0, -2, -3) * inv12pi` relative to `U(1)_Y`. Also proves the opposite-sign negative
control: flipping the sign at the lower threshold breaks telescoping for both `i = 1` and `i = 3`.

**Intuition:** Shows algebraically why degenerate heavy-gauge `1/(12π)` threshold shifts cancel
between `M_U` and `M_I`, reducing to the exact `MS-bar → DR-bar` conversion at `M_Z`.
-/
@[unconditional]
theorem weinberg_hall_telescoping (inv12pi : ℚ) :
    let c2SO10 : ℚ := 8
    let c2_4C : ℚ := 4
    let c2_3C : ℚ := 3
    let c2_2L : ℚ := 2
    let c2_2R : ℚ := 2
    let c2_1 : ℚ := 0
    -- Matching weight consistency: k₁ = 3/5, k_{B-L} = 3/8 ⇒ c_R = 3/5, c_{B-L} = 2/5
    (k1Norm * (1 / 4) / kBLNorm = matchCBL ∧ matchCR + matchCBL = 1) ∧
    -- SO(10) → G_{422} → G_SM telescoping
    (-(matchCR * (c2SO10 - c2_2R) + matchCBL * (c2SO10 - c2_4C))
      - (matchCR * (c2_2R - c2_1) + matchCBL * (c2_4C - c2_1))) * inv12pi = -8 * inv12pi ∧
    (-(c2SO10 - c2_2L) - (c2_2L - c2_2L)) * inv12pi = -6 * inv12pi ∧
    (-(c2SO10 - c2_4C) - (c2_4C - c2_3C)) * inv12pi = -5 * inv12pi ∧
    -- SO(10) → G_{3221} → G_SM telescoping
    (-(matchCR * (c2SO10 - c2_2R) + matchCBL * (c2SO10 - c2_1))
      - (matchCR * (c2_2R - c2_1) + matchCBL * (c2_1 - c2_1))) * inv12pi = -8 * inv12pi ∧
    (-(c2SO10 - c2_2L) - (c2_2L - c2_2L)) * inv12pi = -6 * inv12pi ∧
    (-(c2SO10 - c2_3C) - (c2_3C - c2_3C)) * inv12pi = -5 * inv12pi ∧
    -- Equivalence to -(8,8,8) + C₂(G_SM) = -(8,8,8) + (0,2,3) and DR-bar shift -(0,2,3)
    ((-8 + c2_1) * inv12pi = -8 * inv12pi ∧
      (-8 + c2_2L) * inv12pi = -6 * inv12pi ∧
      (-8 + c2_3C) * inv12pi = -5 * inv12pi ∧
      (-c2_1 * inv12pi, -c2_2L * inv12pi, -c2_3C * inv12pi) =
        (0, -2 * inv12pi, -3 * inv12pi)) ∧
    -- Opposite-sign negative controls (at inv12pi = 1)
    ((-(matchCR * (c2SO10 - c2_2R) + matchCBL * (c2SO10 - c2_4C))
      + (matchCR * (c2_2R - c2_1) + matchCBL * (c2_4C - c2_1))) ≠ -8 ∧
      (-(c2SO10 - c2_4C) + (c2_4C - c2_3C)) ≠ -5) := by
  simp only [k1Norm, kBLNorm, matchCR, matchCBL]
  refine ⟨by norm_num, by ring, by ring, by ring, by ring, by ring, by ring,
    ⟨by ring, by ring, by ring, by simp⟩, by norm_num, by norm_num⟩

-- Section 7: 2-Loop Diagonal Sign Contrast & Cited Proton-Decay Benchmark

-- External 256-bit Arb ODE benchmark value: B5_126H_D_C 1-loop log₁₀(M_U / GeV).
def citedB5Log10MU1Loop : ℚ := 157594 / 10000

-- External 256-bit Arb ODE benchmark value: B5_126H_D_C 2-loop MS-bar log₁₀(M_U / GeV).
def citedB5Log10MU2Loop : ℚ := 153544 / 10000

-- Super-Kamiokande proton-decay benchmark log₁₀(M_U / GeV) ≥ 15.5.
def superKThreshold : ℚ := 155 / 10

/--
**Proved:** Exact 2-loop color-factor sign contrast: all three `G_{422}` models have strictly
positive `B_{4C,4C} > 0` (`A4: 643/6`, `A5: 643/6`, `A8: 289/2`), whereas all four `G_{3221}`
models have identically negative `B_{3C,3C} = -26 < 0`. Also verifies the rational order comparison
`citedB5Log10MU2Loop < superKThreshold < citedB5Log10MU1Loop` (`15.3544 < 15.5 < 15.7594`) on the
cited (not Lean-integrated) 256-bit Arb ODE benchmark values for `B5_126H_D_C`.

**Intuition:** The opposite sign of the dominant color 2-loop beta entry qualitatively separates
`G_{422}` and `G_{3221}` 2-loop running; on the cited ODE benchmark values, 2-loop corrections push
`B5_126H_D_C` from passing to failing Super-K (`15.7594 → 15.3544`).
-/
@[unconditional]
theorem two_loop_sign_contrast_and_cited_b5_order :
    (0 < mvBeta2 g422Groups a4Irreps 0 0 ∧
      0 < mvBeta2 g422Groups a5Irreps 0 0 ∧
      0 < mvBeta2 g422Groups a8Irreps 0 0) ∧
    (mvBeta2 g3221Groups b0Irreps 0 0 = -26 ∧
      mvBeta2 g3221Groups b3Irreps 0 0 = -26 ∧
      mvBeta2 g3221Groups b4Irreps 0 0 = -26 ∧
      mvBeta2 g3221Groups b5Irreps 0 0 = -26) ∧
    (citedB5Log10MU2Loop < superKThreshold ∧ superKThreshold < citedB5Log10MU1Loop) := by
  have hg422 := g422_models_exact_beta
  have hg3221 := g3221_models_exact_beta
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hg422.1.2.2.2.1]; norm_num
  · rw [hg422.2.1.2.2.2.1]; norm_num
  · rw [hg422.2.2.2.2.2.1]; norm_num
  · exact hg3221.1.2.2.2.2.1
  · exact hg3221.2.1.2.2.2.2.1
  · exact hg3221.2.2.1.2.2.2.2.1
  · exact hg3221.2.2.2.2.2.2.2.1
  · simp [citedB5Log10MU2Loop, citedB5Log10MU1Loop, superKThreshold]; norm_num

-- Section 8: Master Headline Theorem

/--
**Proved:** Master headline conjunction uniting:
1. exact SM (`3×16 + H_C`) 1-loop `b_i`, 2-loop `B_{ij}`, and Yukawa `C^{u,d,e}`,
2. exact `G_{422}` (`A4`, `A5`, `A8`) and `G_{3221}` (`B0`, `B3`, `B4`, `B5`) 1-loop `b_i` and
   2-loop `B_{ij}` derived directly from the Machacek–Vaughn group-theory engine,
3. exact Killing-dimension reciprocity `dim(G_i) B_{ij} = dim(G_j) B_{ji}` for all `i ≠ j` across
   all 8 systems (plus `CasimirDynkinAt` verification),
4. exact `SU(4)_C → SU(3)_C × U(1)_{B-L}` leptoquark Casimir deficit (`= 9` on both `2L` and `2R`),
5. exact Weinberg–Hall `DR-bar ↔ MS-bar` `1/(12π)` threshold matching telescoping across both
   `SO(10) → G_{422} → G_SM` and `SO(10) → G_{3221} → G_SM` (with opposite-sign negative controls),
6. exact 2-loop diagonal sign contrast (`B_{4C,4C} > 0` vs. `B_{3C,3C} = -26 < 0`), structural
   negative controls, and the cited `B5_126H_D_C` ODE benchmark order (`15.3544 < 15.5 < 15.7594`).

**Intuition:** Certifies the entire exact-rational algebraic core of the 2-loop `SO(10)`
intermediate-scale RG study in a single unconditional Lean 4 theorem.
-/
@[unconditional]
theorem two_loop_so10_g422_g3221_rg_and_proton_decay_headline :
    (matches3x3 gSMGroups smIrreps
      (41 / 10) (-19 / 6) (-7)
      (199 / 50) (27 / 10) (44 / 5)
      (9 / 10) (35 / 6) 12
      (11 / 10) (9 / 2) (-26) ∧
      yukawaCoeff gSMGroups smQL smUc 6 0 = 17 / 10 ∧
      yukawaCoeff gSMGroups smQL smDc 6 0 = 1 / 2 ∧
      yukawaCoeff gSMGroups smLL smEc 2 2 = 0) ∧
    (matches3x3 g422Groups a4Irreps
      (-23 / 3) (-3) (11 / 3)
      (643 / 6) (9 / 2) (153 / 2)
      (45 / 2) 8 3
      (765 / 2) 3 (584 / 3) ∧
      matches3x3 g422Groups a5Irreps
      (-23 / 3) (-19 / 6) (7 / 2)
      (643 / 6) (9 / 2) (153 / 2)
      (45 / 2) (35 / 6) (3 / 2)
      (765 / 2) (3 / 2) (385 / 2) ∧
      matches3x3 g422Groups a8Irreps
      (-7) (-3) (11 / 3)
      (289 / 2) (9 / 2) (153 / 2)
      (45 / 2) 8 3
      (765 / 2) 3 (584 / 3)) ∧
    (matches4x4 g3221Groups b0Irreps
      (-7) (-10 / 3) (-10 / 3) 4
      (-26) (9 / 2) (9 / 2) (1 / 2)
      12 (11 / 3) 0 (3 / 2)
      12 0 (11 / 3) (3 / 2)
      4 (9 / 2) (9 / 2) (7 / 2) ∧
      matches4x4 g3221Groups b3Irreps
      (-7) (-3) (-7 / 3) (11 / 2)
      (-26) (9 / 2) (9 / 2) (1 / 2)
      12 8 3 (3 / 2)
      12 3 (80 / 3) (27 / 2)
      4 (9 / 2) (81 / 2) (61 / 2) ∧
      matches4x4 g3221Groups b4Irreps
      (-7) (-19 / 6) (-5 / 2) (11 / 2)
      (-26) (9 / 2) (9 / 2) (1 / 2)
      12 (35 / 6) (3 / 2) (3 / 2)
      12 (3 / 2) (49 / 2) (27 / 2)
      4 (9 / 2) (81 / 2) (61 / 2) ∧
      matches4x4 g3221Groups b5Irreps
      (-7) (-7 / 3) (-7 / 3) 7
      (-26) (9 / 2) (9 / 2) (1 / 2)
      12 (80 / 3) 3 (27 / 2)
      12 3 (80 / 3) (27 / 2)
      4 (81 / 2) (81 / 2) (115 / 2)) ∧
    (allOffDiagReciprocal gSMGroups smIrreps ∧
      allOffDiagReciprocal g422Groups a4Irreps ∧
      allOffDiagReciprocal g422Groups a5Irreps ∧
      allOffDiagReciprocal g422Groups a8Irreps ∧
      allOffDiagReciprocal g3221Groups b0Irreps ∧
      allOffDiagReciprocal g3221Groups b3Irreps ∧
      allOffDiagReciprocal g3221Groups b4Irreps ∧
      allOffDiagReciprocal g3221Groups b5Irreps) ∧
    (mvBeta2 g422Groups bare422Irreps 1 0 -
        (mvBeta2 g3221Groups b0Irreps 1 0 + mvBeta2 g3221Groups b0Irreps 1 3) = 9 ∧
      mvBeta2 g422Groups bare422Irreps 2 0 -
        (mvBeta2 g3221Groups b0Irreps 2 0 + mvBeta2 g3221Groups b0Irreps 2 3) = 9) ∧
    (∀ inv12pi : ℚ,
      (-(matchCR * (8 - 2) + matchCBL * (8 - 4))
        - (matchCR * (2 - 0) + matchCBL * (4 - 0))) * inv12pi = -8 * inv12pi ∧
      (-(8 - 2) - (2 - 2)) * inv12pi = -6 * inv12pi ∧
      (-(8 - 4) - (4 - 3)) * inv12pi = -5 * inv12pi ∧
      (-(matchCR * (8 - 2) + matchCBL * (8 - 0))
        - (matchCR * (2 - 0) + matchCBL * (0 - 0))) * inv12pi = -8 * inv12pi ∧
      (-(8 - 3) - (3 - 3)) * inv12pi = -5 * inv12pi) ∧
    (0 < mvBeta2 g422Groups a4Irreps 0 0 ∧
      mvBeta2 g3221Groups b5Irreps 0 0 = -26 ∧
      citedB5Log10MU2Loop < superKThreshold ∧
      superKThreshold < citedB5Log10MU1Loop ∧
      mvBeta2 gSMGroups smIrreps 0 1 ≠ mvBeta2 gSMGroups smIrreps 1 0) := by
  have hSM := sm_exact_beta_and_yukawa
  have h422 := g422_models_exact_beta
  have h3221 := g3221_models_exact_beta
  have hRec := all_eight_systems_killing_reciprocity
  have hDef := su4_leptoquark_casimir_deficit
  have hSign := two_loop_sign_contrast_and_cited_b5_order
  have hNeg := rg_structural_negative_controls
  refine ⟨⟨hSM.1, hSM.2.1.1, hSM.2.2.1.1, hSM.2.2.2.2.2⟩, h422, h3221, hRec,
    ⟨hDef.2.2.2.1, hDef.2.2.2.2.1⟩, ?_,
    ⟨hSign.1.1, hSign.2.1.2.2.2, hSign.2.2.1, hSign.2.2.2, hNeg.1⟩⟩
  intro inv12pi
  have hWH := weinberg_hall_telescoping inv12pi
  exact ⟨hWH.2.1, hWH.2.2.1, hWH.2.2.2.1, hWH.2.2.2.2.1, hWH.2.2.2.2.2.2.1⟩

end UniversalRelativityCert.Physics.TwoLoopSO10G422G3221RGAndProtonDecay
