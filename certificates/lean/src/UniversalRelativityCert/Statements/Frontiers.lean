import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Frontiers.SizeVsDivisibilityAndHeightSqueeze
import UniversalRelativityCert.Frontiers.SobolevPrimeWeightingAndWeilSquare
import UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
import UniversalRelativityCert.Frontiers.ArakiWoodsFactorialityAndPenroseTypeIII1
import UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1
import UniversalRelativityCert.Frontiers.FiveObserverShearDescentAndVonMangoldt
import UniversalRelativityCert.Frontiers.StoneModularGeneratorAndSelfReferentialWeilPencil
import UniversalRelativityCert.Frontiers.TrefoilTransverseDefectSobolevHexagonAndE6InE8
import UniversalRelativityCert.Frontiers.H30ThreePrimeCutsGaloisConjugationAndM05Unification
import UniversalRelativityCert.Frontiers.H30TwoScaleChordWeightAndCyclotomicE8
import UniversalRelativityCert.Frontiers.RomanSurfaceTropeCirclesPinchesAndWeilRankSchur
import UniversalRelativityCert.Frontiers.RomanEdgeRefinementAndClosedTransport
import UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation
import UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer
import UniversalRelativityCert.Frontiers.RomanConductorAndReflection
import UniversalRelativityCert.Frontiers.RomanHexagonMidpointGrid
import UniversalRelativityCert.Frontiers.PenroseWallClearance
import UniversalRelativityCert.Frontiers.PenroseFixedCutWalk
import UniversalRelativityCert.Frontiers.GRH.AllPlacesAutomorphicTowerInterfaceAndDropControls
import UniversalRelativityCert.Frontiers.GRH.MultiPrimeFreeingAndSinglePlaceTransferObstructionGRH
import UniversalRelativityCert.Frontiers.GRH.AllInfinitiesChowlaSelbergAndLandauObstruction
import UniversalRelativityCert.Frontiers.GRH.LiCriterionDichotomyAndLandauStarUnificationGRH
import UniversalRelativityCert.Frontiers.GRH.UnitaryBallSeesawChainAndMultiPlaceCMBridge
import UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
import UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes
import UniversalRelativityCert.Frontiers.Hodge.W70kAllKAnalyticAndM110kTorsionTower
import UniversalRelativityCert.Frontiers.Hodge.M110kF2FunctionalM84SporadicsAndMumfordFourfold
import UniversalRelativityCert.Frontiers.Hodge.GrowingCoverTowerAllPlacesPeriodRigidity
import UniversalRelativityCert.Frontiers.BSD.GrowingRankAllPlacesSelmerCovolumeTower
import UniversalRelativityCert.Frontiers.YangMills.GrowingRankAllPlacesMirrorCovolumeGap
import UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy
import UniversalRelativityCert.Frontiers.PenroseFrontierSampling
import UniversalRelativityCert.Frontiers.InfiniteSheetLimits
import UniversalRelativityCert.Frontiers.TriadicModularRefinement
import UniversalRelativityCert.Frontiers.MobiusTriplePairings
import UniversalRelativityCert.Frontiers.GenusTwoHarmonicDescent
import UniversalRelativityCert.Frontiers.GenusTwoTraceAndTransport
import UniversalRelativityCert.Frontiers.HarmonicPeriodsAndSheetEnergy
import UniversalRelativityCert.Frontiers.YangMills.DisjointSheetEnergy
import UniversalRelativityCert.Frontiers.MinimumRefinementAndPrimeWeight
import UniversalRelativityCert.Frontiers.ProjectiveFrameAndSchwarzian
import UniversalRelativityCert.Frontiers.RadialFrameAndSchwarzschild
import UniversalRelativityCert.Frontiers.PairedHarmonicChargeAndBinding
import UniversalRelativityCert.Frontiers.RelativeHexagon
import UniversalRelativityCert.Frontiers.Hodge.HalfTurnRigidity
import UniversalRelativityCert.Frontiers.YangMills.TransportDefect
import UniversalRelativityCert.Frontiers.YangMills.GoldenWalk
import UniversalRelativityCert.Frontiers.BSD.InflationAndKummer
import UniversalRelativityCert.Frontiers.BSD.HarmonicTwist

/-!
# Segregated Growing-Rank & All-Places-Infinities Frontier Barrel

**Proved:** Unconditional (`𝒱 = ∅`) headline re-exports for the `49` segregated growing-rank,
infinite-cover-tower, and all-places-infinities frontier modules under
`UniversalRelativityCert.Frontiers.*` (`30` shared core + `5` GRH, `6` Hodge, `3` BSD,
`5` Yang–Mills).

**Scope:** This file collects the tower implications, estimates and obstructions for GRH, BSD,
Hodge and Yang–Mills. The automorphic implications take `AllPlacesAutomorphicTower` as input. The
manuscript’s core results are grouped in `Statements/CorePillars.lean`.

**Intuition:** The growing-rank and multi-observer constructions compare the real and finite places
together.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Statements.Frontiers

open scoped BigOperators Kronecker Matrix
open Filter Topology Polynomial

/-!
## 0. Shared Size-vs.-Divisibility, `HeightLe`, Sobolev, Araki–Woods, Roman Switch, Shear, Weil-Pencil & Trefoil Core (`22` modules)
-/

section
open UniversalRelativityCert.Frontiers.SizeVsDivisibilityAndHeightSqueeze
open UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
  (archLogNorm padicLogNorm natToRatUnit)
open UniversalRelativityCert.Frontiers.Hodge.GrowingCoverTowerAllPlacesPeriodRigidity
  (AllPlacesHodgePeriodTower)
/-- **Proved:** Re-exports `size_vs_divisibility_and_height_squeeze_master` unconditionally.
**Intuition:** Unifies cover size-vs.-divisibility duality, all-places `HeightLe` ratio-squeeze,
Legendre/Katz jet-norm dichotomy, and the four-lane GRH/BSD/YM/Hodge applications. -/
@[unconditional]
theorem frontier_size_vs_divisibility_and_height_squeeze :
    (∀ {N : ℕ}, N ≠ 0 →
      coverInteractionLog N = Real.log (N : ℝ) ∧
      Real.log (coverLength N) + coverInteractionLog N = 0 ∧
      (∀ {L : ℝ}, 0 < L →
        (coverLength N ≤ L ↔ Real.log (1 / L) ≤ coverInteractionLog N))) ∧
    (∀ {x m rem C ε err loss : ℝ},
      0 < x → Real.sqrt x ≤ m → 0 ≤ C → err + loss ≤ C * x ^ ε →
      rem ≤ (err + loss) / m → rem ≤ C * x ^ (ε - 1 / 2)) ∧
    (∀ {c : ℝ}, HeightLe c (fun _ => (1 : ℚˣ)) → 0 ≤ c) ∧
    (let q2 : ℚˣ := natToRatUnit (by norm_num : (2 : ℕ) ≠ 0)
     archLogNorm q2⁻¹ + ∑ p ∈ (({2} : Finset ℕ).erase 2), padicLogNorm p q2⁻¹ < 0) ∧
    (∀ {z1 : ℚˣ} {zθ : ℕ → ℚˣ} {V δ bErr rowDim hMain L : ℝ},
      HeightLe (V + 2 * δ + bErr) (fun p => zθ p * z1⁻¹) →
      HeightLe (2 * rowDim * (2 * L - hMain)) (fun p => (z1 * (zθ p)⁻¹) ^ 2) →
      bErr ≤ rowDim * L → rowDim * (hMain - 3 * L) ≤ V + 2 * δ) ∧
    (∀ {p n : ℕ}, p.Prime → 1 ≤ n →
      ((n.factorial).factorization p : ℝ) < (n : ℝ) / ((p : ℝ) - 1)) ∧
    (∀ {c : ℕ → ℝ}, (∀ n, 0 ≤ c n) → (∀ m n, c (m + n) ≤ c m * c n) →
      ((∃ n₀ : ℕ, 1 ≤ n₀ ∧ c n₀ < 1) → Tendsto c atTop (nhds 0)) ∧
      ((∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, δ ≤ c n) → ∀ n : ℕ, 1 ≤ n → 1 ≤ c n)) ∧
    (∀ T : GRHHeightSqueezeTower,
      T.m * T.remainder ≤ T.logB ^ 2 * T.budget ∧
      T.remainder ≤ T.logB ^ 2 * T.budget / T.m) ∧
    (∀ T : BSDHeightSqueezeTower,
      T.m * T.bsdRemainder ≤ T.logB ^ 2 * T.budget ∧
      T.bsdRemainder ≤ T.logB ^ 2 * T.budget / T.m) ∧
    (witnessGRHHeightSqueezeTower.toAutomorphicTower.m *
        witnessGRHHeightSqueezeTower.toAutomorphicTower.remainder = 200000 ∧
      witnessBSDHeightSqueezeTower.toBSDTower.m *
        witnessBSDHeightSqueezeTower.toBSDTower.bsdRemainder = 200000) ∧
    (∀ {lam1 lam0 c_m budget : ℝ},
      0 < lam1 → 0 < lam0 → 0 < c_m → 0 < budget →
      ∀ {z1 : ℚˣ} {zθ : ℕ → ℚˣ},
      HeightLe (Real.log (budget / (budget + c_m)) - Real.log (lam1 / lam0))
        (fun p => zθ p * z1⁻¹) →
      HeightLe 0 (fun p => z1 * (zθ p)⁻¹) →
      c_m / (budget + c_m) ≤ Real.log (1 + c_m / budget) ∧
      Real.log (1 + c_m / budget) ≤ -Real.log (lam1 / lam0) ∧
      0 < -Real.log (lam1 / lam0)) ∧
    (AllPlacesHodgePeriodTower → HeightLe 0 (fun _ => (1 : ℚˣ))) :=
  UniversalRelativityCert.Frontiers.SizeVsDivisibilityAndHeightSqueeze.size_vs_divisibility_and_height_squeeze_master
end

section
open UniversalRelativityCert.Frontiers.SobolevPrimeWeightingAndWeilSquare
/-- **Proved:** Re-exports `sobolev_prime_weighting_and_weil_square_master` unconditionally.
**Intuition:** Formalizes finite-`S` Euler-product projective marginalisation, critical-approach
Sobolev tapering `s(X) = 1/2 + c/(2 log X)`, automatic square cutoff `S_λ`, Weil weight
uniqueness at `α = 1/2`, and rank-1 scalar vs. rank-2 matrix Euler-factor non-vanishing. -/
@[unconditional]
theorem frontier_sobolev_prime_weighting_and_weil_square :
    (∀ {S : Finset ℕ}, (∀ p ∈ S, 2 ≤ p) → ∀ {q : ℕ}, q ∉ S → 2 ≤ q →
      ∀ {β : ℝ}, 0 < β → ∀ {N : ℕ}, 1 ≤ N →
      HasSum (fun j : ℕ => finiteSmoothWeight (insert q S) β (N * q ^ j))
        (finiteSmoothWeight S β N) ∧
      finiteSmoothWeight S β N < localEulerFactor q β * finiteSmoothWeight S β N) ∧
    (finiteEulerZ {2, 3} 2 = 3 / 2 ∧
      finiteEulerZ {2, 3, 5} 2 = 25 / 16 ∧
      localEulerFactor 5 2 = 25 / 24 ∧
      (∑' j : ℕ, finiteSmoothWeight {2, 3, 5} 2 (18 * 5 ^ j)) = 1 / 486) ∧
    (∀ {X c : ℝ}, 1 < X → 0 < c → ∀ {p : ℕ}, 2 ≤ p → (p : ℝ) ≤ X →
      Real.exp (-c) ≤ taperFactor p X c ∧ taperFactor p X c < 1 ∧
      (p : ℝ) ^ (-(2 * critSobolevExp X c)) = (1 / (p : ℝ)) * taperFactor p X c ∧
      Tendsto (fun Y : ℝ => taperFactor p Y c) atTop (nhds 1)) ∧
    ((∀ {s : ℝ}, 1 / 2 < s → Tendsto (fun p : ℝ => p ^ (1 - 2 * s)) atTop (nhds 0)) ∧
      (∀ {s : ℝ}, s < 1 / 2 → Tendsto (fun p : ℝ => p ^ (1 - 2 * s)) atTop atTop) ∧
      (∀ {p : ℝ}, 0 < p → p ^ (1 - 2 * (1 / 2 : ℝ)) = 1)) ∧
    (∀ {lam : ℝ}, 1 ≤ lam → ∀ {G : ℝ → ℝ}, (∀ x : ℝ, Real.log lam < |x| → G x = 0) →
      ∀ (S : Finset ℕ), (∀ p ∈ S, 2 ≤ p) → ∀ (K : ℕ) (α : ℝ),
      squarePrimeSum S K α G = squarePrimeSum (S.filter (fun p => (p : ℝ) ≤ lam)) K α G) ∧
    (∀ {p k : ℕ} {α : ℝ}, 2 ≤ p → 1 ≤ k →
      (weilPrimeWeight p k α = weilPrimeWeight p k (1 / 2) ↔ α = 1 / 2)) ∧
    (∀ {S : Finset ℕ} {K : ℕ} {G : ℝ → ℝ}, (2 : ℕ) ∈ S → 1 ≤ K →
      (∀ k ∈ Finset.Icc 1 K, 0 < G ((k : ℝ) * Real.log 2) + G (-((k : ℝ) * Real.log 2))) →
      squarePrimeSum (S.erase 2) K (1 / 2) G < squarePrimeSum S K (1 / 2) G) ∧
    (∀ {p : ℕ} {χ s : ℂ}, 2 ≤ p → ‖χ‖ = 1 → 0 < s.re →
      1 - χ * (p : ℂ) ^ (-s) ≠ 0) ∧
    (∀ {p : ℕ} {a_p : ℝ} {s : ℂ}, 2 ≤ p → |a_p| ≤ 2 * Real.sqrt (p : ℝ) → 1 / 2 < s.re →
      1 - (a_p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s) ≠ 0) :=
  UniversalRelativityCert.Frontiers.SobolevPrimeWeightingAndWeilSquare.sobolev_prime_weighting_and_weil_square_master
end

section
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
open UniversalRelativityCert.Arithmetic.FiniteModularThermalTime (state modFlow)
open UniversalRelativityCert.Arithmetic.TypeIII1RatioSetHSMIFloorAnd2DPeierls (frobInner)
/-- **Proved:** Re-exports `araki_woods_type_iii1_tensor_factor_master` unconditionally.
**Intuition:** Constructs the completed infinite restricted tensor product Hilbert space of
non-commuting `M₂(ℂ)` thermal switches, its modular flow, conjugation, commutant swap,
Araki–Woods phase transition, two-prime Type `III₁` density, and golden-ratio switch control. -/
@[unconditional]
theorem frontier_araki_woods_type_iii1_tensor_factor :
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
  UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor.araki_woods_type_iii1_tensor_factor_master
end

section
open UniversalRelativityCert.Frontiers.ArakiWoodsFactorialityAndPenroseTypeIII1
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
  (FockConfig HInf globalVac siteLeftOp siteRightOp globalModRatio vacuumOverlapProd phi)
/-- **Proved:** Re-exports `araki_woods_factoriality_and_penrose_type_iii1_master` unconditionally.
**Intuition:** Proves global irreducibility/factoriality (`M ∩ M' = ℂ 1`) on `HInf` with both
one-sided negative controls, plus Penrose (`φ`) + prime-2 (`2`) Type `III₁` density. -/
@[unconditional]
theorem frontier_araki_woods_factoriality_and_penrose_type_iii1 :
    (∀ {lam : ℕ → ℝ}, (∀ k, 0 < lam k) →
      ∀ (T : HInf →L[ℂ] HInf),
        (∀ (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : HInf),
          T (siteLeftOp lam k A ψ) = siteLeftOp lam k A (T ψ)) →
        (∀ (k : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) (ψ : HInf),
          T (siteRightOp lam k B ψ) = siteRightOp lam k B (T ψ)) →
        ∀ ψ : HInf, T ψ = (inner ℂ globalVac (T globalVac)) • ψ) ∧
    (∀ {lam : ℕ → ℝ}, (∀ k, 0 < lam k) →
      (¬ ∃ c : ℂ, ∀ ψ : HInf, siteRightOp lam 0 pauliZ ψ = c • ψ) ∧
      (¬ ∃ c : ℂ, ∀ ψ : HInf, siteLeftOp lam 0 pauliZ ψ = c • ψ)) ∧
    ((∀ k : ℕ, 0 < phiTwoSeq k ∧ phiTwoSeq k < 1) ∧
      Tendsto (vacuumOverlapProd phiTwoSeq) atTop (nhds 0) ∧
      (∀ a b : ℤ, ∃ α : FockConfig, globalModRatio phiTwoSeq α = phi ^ a * (2 : ℝ) ^ b) ∧
      (∀ x : ℝ, 0 < x →
        x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio phiTwoSeq α = r })) :=
  UniversalRelativityCert.Frontiers.ArakiWoodsFactorialityAndPenroseTypeIII1.araki_woods_factoriality_and_penrose_type_iii1_master
end

section
open UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1
open UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface (nematicQ)
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
  (FockConfig globalModRatio vacuumOverlapProd twoThreeSeq phiInv)
/-- **Proved:** Re-exports `roman_surface_to_noncommuting_switches_and_type_iii1_master` unconditionally.
**Intuition:** Maps observer axes on Steiner's Roman surface `ℝP²` to Pauli reflections,
oblique `M₂(ℂ)` generation, Boltzmann ratios `(1 - |u·v|)/(1 + |u·v|)`, and polyhedral
angles (`1/2, 1/3, φ⁻²`) feeding the dense Type `III₁` regime on `HInf`. -/
@[unconditional]
theorem frontier_roman_surface_to_noncommuting_switches_and_type_iii1 :
    (∀ u : Fin 3 → ℝ, IsUnitAxis u →
      nematicQ (-u) = nematicQ u ∧
      pauliRefl u * pauliRefl u = 1 ∧
      (Complex.I • pauliRefl u) ^ 2 = -1 ∧
      poleProj u + poleProj (-u) = 1) ∧
    (∀ u v : Fin 3 → ℝ, IsUnitAxis u → IsUnitAxis v → cross3 u v ≠ 0 →
      pauliRefl u * pauliRefl v ≠ pauliRefl v * pauliRefl u ∧
      ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        ∃ c0 c1 c2 c3 : ℂ,
          A = c0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              c1 • pauliRefl u +
              c2 • pauliRefl v +
              c3 • pauliRefl (cross3 u v)) ∧
    (∀ u v : Fin 3 → ℝ, IsUnitAxis u → IsUnitAxis v →
      rp2Ratio (-u) v = rp2Ratio u v ∧
      rp2Ratio u (-v) = rp2Ratio u v ∧
      (0 < |dot3 u v| ∧ |dot3 u v| < 1 ↔ 0 < rp2Ratio u v ∧ rp2Ratio u v < 1)) ∧
    (rp2Ratio uTet vTet = 1 / 2 ∧
      rp2Ratio uHex vHex = 1 / 3 ∧
      rp2Ratio uIco vIco = phiInv ^ 2 ∧
      rp2SwitchSeq = twoThreeSeq ∧
      Tendsto (vacuumOverlapProd rp2SwitchSeq) atTop (nhds 0) ∧
      ∀ x : ℝ, 0 < x →
        x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio rp2SwitchSeq α = r }) :=
  UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1.roman_surface_to_noncommuting_switches_and_type_iii1_master
end

section
open UniversalRelativityCert.Frontiers.FiveObserverShearDescentAndVonMangoldt
open UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
  (omegaC hexUnit)
open UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface (nematicQ)
open UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1
  (dot3 poleProj rp2Ratio)
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
  (FockConfig globalModRatio vacuumOverlapProd phi)
open UniversalRelativityCert.Frontiers.SobolevPrimeWeightingAndWeilSquare (weilPrimeWeight)
/-- **Proved:** Re-exports `five_observer_shear_descent_and_von_mangoldt_master` unconditionally.
**Intuition:** Connects the `S₃`-forced five-observer bipyramid, GPS `5 = 1 + 3 + 1` and
nonlinear `B³` Busemann defects, unique role-exchange shear `T(z) = 1 - z` with golden distortion
(`φ²`, `φ⁻²`), dense `4^ℤ 3^ℤ` Type `III₁` sixfold switches, degree-5 pentagon seesaw,
Bargmann holonomy, 5-of-6 icosahedral basis, and cyclotomic descent recovering `Λ(n)` and
`weilPrimeWeight p k α`. -/
@[unconditional]
theorem frontier_five_observer_shear_descent_and_von_mangoldt :
    ((∀ v : Fin 2 → ℂ, v ≠ 0 →
        (projEq (R3Mat.mulVec v) v ↔ projEq v ![0, 1] ∨ projEq v ![1, 0])) ∧
      {(1 : ℂ), omegaC, omegaC ^ 2} ∪ {-1, -omegaC, -omegaC ^ 2} = Set.range hexUnit) ∧
    ((∀ (t : ℝ) (x : Fin 3 → ℝ), bipDelta (fun i => t + dot3 (bipU i) x) = 0) ∧
      (∀ z : ℝ, 0 < |z| → |z| < 1 → bipDelta (fun i => busemann (bipU i) ![0, 0, z]) < 0) ∧
      (∀ r : ℝ, 0 < r → r < 1 → 0 < bipDelta (fun i => busemann (bipU i) ![r, 0, 0]))) ∧
    ((∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det ≠ 0 →
        projEq (g.mulVec ![0, 1]) ![1, 1] →
        projEq (g.mulVec ![1, 1]) ![0, 1] →
        projEq (g.mulVec ![1, 0]) ![1, 0] →
        ∃ c : ℂ, c ≠ 0 ∧ g = c • shearT) ∧
      (shearTᴴ * shearT).trace = 3 ∧
      (phi ^ 2) ^ 2 - 3 * (phi ^ 2) + 1 = 0) ∧
    ((∀ k : Fin 6, rp2Ratio ![0, 0, 1] (shearedAxis (hexUnit k)) =
        (![0, 1, 1 / 3, 1 / 4, 1 / 3, 1] : Fin 6 → ℝ) k) ∧
      Tendsto (vacuumOverlapProd fourThreeSeq) atTop (nhds 0) ∧
      (∀ x : ℝ, 0 < x →
        x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio fourThreeSeq α = r }) ∧
      (pentA / pentB = 5 ∧ pentC / pentD = phi ^ 2) ∧
      (Matrix.trace (poleProj triU1 * poleProj triU2 * poleProj triU3)).im ≠ 0 ∧
      (∀ c : Fin 5 → ℝ,
        (∑ k : Fin 5, c k • nematicQ (icoAxis k.castSucc)) = 0 → ∀ k : Fin 5, c k = 0)) ∧
    ((∀ (p k : ℕ), p.Prime → 1 ≤ k →
        primLogDisp (p ^ k) = Real.log (p : ℝ) ∧
        ∀ α : ℝ, primLogDisp (p ^ k) / ((p : ℝ) ^ ((k : ℝ) * α)) = weilPrimeWeight p k α) ∧
      (∀ n : ℕ, 1 < n → ¬ IsPrimePow n → primLogDisp n = 0) ∧
      primLogDisp 2 + primLogDisp 3 + primLogDisp 6 = Real.log 6) :=
  UniversalRelativityCert.Frontiers.FiveObserverShearDescentAndVonMangoldt.five_observer_shear_descent_and_von_mangoldt_master
end

section
open UniversalRelativityCert.Frontiers.StoneModularGeneratorAndSelfReferentialWeilPencil
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
  (FockConfig HInf globalModU twoThreeSeq)
open UniversalRelativityCert.Frontiers.ArakiWoodsFactorialityAndPenroseTypeIII1 (phiTwoSeq)
/-- **Proved:** Re-exports `stone_modular_generator_and_self_referential_weil_pencil_master` unconditionally.
**Intuition:** Formalises the emergent Stone modular generator `K_λ` on `HInf` (dense spectrum
for `twoThreeSeq`, `fourThreeSeq`, `phiTwoSeq` vs. gapped `ℤ log 2` for `constHalfSeq`), the
intrinsic self-referential Weil pencil `B v = γ² A v` with min-max enclosure, and the
boundary-free prolate Sturm–Liouville operator contrasted against the flat `-d²/dy²` defect. -/
@[unconditional]
theorem frontier_stone_modular_generator_and_self_referential_weil_pencil :
    ((∀ {lam : ℕ → ℝ}, (∀ k, 0 < lam k) →
        (∀ (ψ : HInf) (hψ : IsFinSuppVec ψ) (t : ℝ),
          HasDerivAt (fun s : ℝ => globalModU lam s ψ)
            (Complex.I • modGen lam (globalModU lam t ψ) (isFinSuppVec_globalModU lam t hψ)) t) ∧
        (∀ (φ ψ : HInf) (hφ : IsFinSuppVec φ) (hψ : IsFinSuppVec ψ),
          inner ℂ φ (modGen lam ψ hψ) = inner ℂ (modGen lam φ hφ) ψ)) ∧
      (∀ ω ε : ℝ, 0 < ε → ∃ c : FockConfig, |fockModWeight twoThreeSeq c - ω| < ε) ∧
      (∀ ω ε : ℝ, 0 < ε → ∃ c : FockConfig, |fockModWeight fourThreeSeq c - ω| < ε) ∧
      (∀ ω ε : ℝ, 0 < ε → ∃ c : FockConfig, |fockModWeight phiTwoSeq c - ω| < ε) ∧
      ¬ ∃ c : FockConfig, 0 < fockModWeight constHalfSeq c ∧ fockModWeight constHalfSeq c < Real.log 2) ∧
    ((∀ {r : ℕ} (w γ f : Fin r → ℝ) (m M : ℝ),
        (∀ j, 0 < w j) → (∀ j, m ≤ (γ j) ^ 2 ∧ (γ j) ^ 2 ≤ M) → 0 < specA w f f →
        m ≤ specB w γ f f / specA w f f ∧ specB w γ f f / specA w f f ≤ M) ∧
      (∀ {r : ℕ} (w γ g : Fin r → ℝ) (k : Fin r),
        specB w γ (Pi.single k 1) g = (γ k) ^ 2 * specA w (Pi.single k 1) g)) ∧
    ((∀ (L ω : ℝ), 0 < L →
        (2 / 3 : ℝ) * L ^ 3 < prolateForm L ω id (fun _ => 1) id (fun _ => 1)) ∧
      (∀ (L : ℝ), 0 < L →
        (∫ _y in (-L)..L, (-2 : ℝ) * 1 ≠ ∫ y in (-L)..L, y ^ 2 * (0 : ℝ)) ∧
        ∫ y in (-L)..L, (-(2 * (L ^ 2 - 3 * y ^ 2))) * 1 = ∫ y in (-L)..L, y ^ 2 * (0 : ℝ))) :=
  UniversalRelativityCert.Frontiers.StoneModularGeneratorAndSelfReferentialWeilPencil.stone_modular_generator_and_self_referential_weil_pencil_master
end

section
open UniversalRelativityCert.Frontiers.TrefoilTransverseDefectSobolevHexagonAndE6InE8
open UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
  (hexUnit lamP omegaC)
open UniversalRelativityCert.Lattices.OctonionsAndE8 (H30 E8Gram)
/-- **Proved:** Re-exports `trefoil_transverse_defect_sobolev_hexagon_and_e6_in_e8_master` unconditionally.
**Intuition:** Unifies the faithful trefoil `(w², w³)` and its six-step hexagon section, global
`(τ, δ)` transverse defect coordinates, the complementary `Φ₆` Sobolev hexagon and critical
`Ḣ^{1/2}` point-evaluation obstruction, and the index-3 `E₆ ⊕ A₂ ⊂ H₃₀ ≅ E₈` embedding with
order-30 Seifert monodromy `M30`. -/
@[unconditional]
theorem frontier_trefoil_transverse_defect_sobolev_hexagon_and_e6_in_e8 :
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
      ((Finset.range 30).filter (fun k => Nat.Coprime k 30)).card = 8) :=
  UniversalRelativityCert.Frontiers.TrefoilTransverseDefectSobolevHexagonAndE6InE8.trefoil_transverse_defect_sobolev_hexagon_and_e6_in_e8_master
end

section
open UniversalRelativityCert.Frontiers.H30ThreePrimeCutsGaloisConjugationAndM05Unification
open UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
  (omegaC lamP lamM)
open UniversalRelativityCert.Lattices.OctonionsAndE8 (H30)
open UniversalRelativityCert.Frontiers.TrefoilTransverseDefectSobolevHexagonAndE6InE8
  (M30 inclFibre)
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor (phi phiInv)
/-- **Proved:** Re-exports `h30_three_prime_cuts_galois_conjugation_and_m05_unification_master` unconditionally.
**Intuition:** Formalises all three native coordinate prime cuts (`A₁⊕E₇`, `A₂⊕E₆`, `A₄⊕A₄`) of
`H₃₀`, Galois charge conjugation `C29, C11 ∈ SO(H₃₀)` with the `27 ↔ 27̄` coset swap and `w ↦ w⁵`
non-invertibility obstruction, and the exact `ℳ_{0,5}` unification of the bipyramid and pentagon
on `x * y = 1`. -/
@[unconditional]
theorem frontier_h30_three_prime_cuts_galois_conjugation_and_m05_unification :
    ((E7Gram.IsSymm ∧ E7Gram.det = 2 ∧
        (∀ x : Fin 7 → ℤ, Even (x ⬝ᵥ E7Gram.mulVec x)) ∧
        (∀ x : Fin 7 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ E7Gram.mulVec x)) ∧
      (A4Gram.IsSymm ∧ A4Gram.det = 5 ∧
        (∀ x : Fin 4 → ℤ, Even (x ⬝ᵥ A4Gram.mulVec x)) ∧
        (∀ x : Fin 4 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ A4Gram.mulVec x)) ∧
      (B_p2ᵀ * H30 * B_p2 = blockA1E7 ∧ (B_p2.det = 2 ∨ B_p2.det = -2)) ∧
      (B_p3ᵀ * H30 * B_p3 = blockA2E6 ∧ (B_p3.det = 3 ∨ B_p3.det = -3)) ∧
      (B_p5ᵀ * H30 * B_p5 = blockA4A4 ∧ (B_p5.det = 5 ∨ B_p5.det = -5))) ∧
    ((C29ᵀ * H30 * C29 = H30 ∧ C29 * C29 = 1 ∧ C29.det = 1 ∧ C29 * M30 = M30 ^ 29 * C29) ∧
      (C29 * inclFibre 0 = inclFibre 0 * C29_F0 ∧ C29_F0.det = -1 ∧
        v_glue ⬝ᵥ H30 *ᵥ v_glue = 2 ∧
        (inclFibre 0)ᵀ *ᵥ (H30 *ᵥ v_glue) = ![1, -1] ∧
        (inclFibre 0)ᵀ *ᵥ (H30 *ᵥ (C29 *ᵥ v_glue)) = ![-1, 1]) ∧
      (C11ᵀ * H30 * C11 = H30 ∧ C11.det = 1 ∧ C11 * M30 = M30 ^ 11 * C11 ∧
        C11 * (M30 ^ 5) = (M30 ^ 5) ^ 5 * C11 ∧ C11 * (M30 ^ 6) = (M30 ^ 6) * C11 ∧
        C11 ^ 20 = 1) ∧
      (¬ ∃ C : Matrix (Fin 8) (Fin 8) ℂ, C.det ≠ 0 ∧
        C * (M30.map (Int.cast : ℤ → ℂ)) = (M30 ^ 5).map (Int.cast : ℤ → ℂ) * C)) ∧
    ((∀ p1 p2 p3 : ℂ, p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
        mobiusCR p1 p2 p3 p1 = 0 ∧ mobiusCR p1 p2 p3 p2 = 1) ∧
      (mobiusCR 1 omegaC (omegaC ^ 2) 0 = lamP ∧ mobiusCRInf 1 omegaC (omegaC ^ 2) = lamM ∧
        mobiusCR 1 omegaC (omegaC ^ 2) 0 * mobiusCRInf 1 omegaC (omegaC ^ 2) = 1 ∧
        mobiusCR 1 omegaC (omegaC ^ 2) 0 + mobiusCRInf 1 omegaC (omegaC ^ 2) = 1) ∧
      (mobiusCR 1 (zeta5 ^ 2) (zeta5 ^ 4) zeta5 = (phiInv : ℂ) ∧
        mobiusCR 1 (zeta5 ^ 2) (zeta5 ^ 4) (zeta5 ^ 3) = (phi : ℂ) ∧
        phiInv * phi = 1 ∧ phi - phiInv = 1 ∧ phi ^ 2 - phi - 1 = 0)) :=
  UniversalRelativityCert.Frontiers.H30ThreePrimeCutsGaloisConjugationAndM05Unification.h30_three_prime_cuts_galois_conjugation_and_m05_unification_master
end

section
open UniversalRelativityCert.Frontiers.H30TwoScaleChordWeightAndCyclotomicE8
open UniversalRelativityCert.Lattices.OctonionsAndE8 (V30 H30 E8Gram)
open UniversalRelativityCert.Frontiers.TrefoilTransverseDefectSobolevHexagonAndE6InE8 (M30)
/-- **Proved:** Re-exports `h30_two_scale_chord_weight_and_cyclotomic_e8_master` unconditionally.
**Intuition:** Proves that the two-scale `(1, 3)` squared-chord weight
`(|1 - z|² + |1 - z³|²)/15 = |1 - z||1 - z⁶||1 - z¹⁰|/15` on the `8` primitive `30`-th roots of
unity reproduces the cyclic `E₈` pairing `H₃₀` and its Seifert factor `V₃₀` entry-for-entry,
contrasted against single-scale (`6/5, 4/5 ∉ ℤ`), unweighted (`8 ≠ 2`), and monotone Sobolev
controls. -/
@[unconditional]
theorem frontier_h30_two_scale_chord_weight_and_cyclotomic_e8 :
    (B_cyc * B_cyc_inv = 1 ∧ B_cyc_inv * B_cyc = 1 ∧ B_cyc.det = -1 ∧
      H30_cyc.IsSymm ∧ H30_cyc.det = 1 ∧ H30_cyc = toeplitzE8 ∧
      Q_cycᵀ * H30_cyc * Q_cyc = E8Gram ∧ (Q_cyc.det = 1 ∨ Q_cyc.det = -1) ∧
      V30 * (1 - M30) = H30 ∧ V30_cyc + V30_cycᵀ = H30_cyc) ∧
    ((z30 ^ 15 = -1 ∧ z30 ^ 30 = 1 ∧
        z30 ^ 8 + z30 ^ 7 - z30 ^ 5 - z30 ^ 4 - z30 ^ 3 + z30 + 1 = 0 ∧
        ∀ k : ℕ, star (z30 ^ k) = (z30 ^ k)⁻¹) ∧
      (∀ k ∈ U30,
        0 < alphaChord (zPrim k) ∧
        alphaChord (zPrim k) =
          (4 - 2 * Real.cos (2 * Real.pi * (k : ℝ) / 30) -
            2 * Real.cos (3 * (2 * Real.pi * (k : ℝ) / 30))) / 15 ∧
        alphaChord (zPrim k) =
          ‖1 - zPrim k‖ * ‖1 - (zPrim k) ^ 6‖ * ‖1 - (zPrim k) ^ 10‖ / 15 ∧
        (1 - zPrim k) * betaSeifert (zPrim k) = (alphaChord (zPrim k) : ℂ) ∧
        betaSeifert (zPrim k) + star (betaSeifert (zPrim k)) = (alphaChord (zPrim k) : ℂ))) ∧
    ((∀ i j : Fin 8, G_chord i j = (H30_cyc i j : ℂ)) ∧
      (∀ i j : Fin 8, G_seifert i j = (V30_cyc i j : ℂ)) ∧
      G_seifert + G_seifertᴴ = G_chord) ∧
    ((∑ k ∈ U30, (‖1 - zPrim k‖ ^ 2 / 15) = (6 / 5 : ℝ) ∧
        ¬ ∃ n : ℤ, (6 / 5 : ℝ) = (n : ℝ)) ∧
      (∑ k ∈ U30, (‖1 - (zPrim k) ^ 3‖ ^ 2 / 15) = (4 / 5 : ℝ) ∧
        ¬ ∃ n : ℤ, (4 / 5 : ℝ) = (n : ℝ)) ∧
      ((6 / 5 : ℝ) + (4 / 5 : ℝ) = 2) ∧
      (∑ _k ∈ U30, (1 : ℝ) = 8 ∧ G_raw 0 0 = 8 ∧ G_raw 0 0 ≠ (2 : ℂ)) ∧
      (min 7 (30 - 7) < min 11 (30 - 11) ∧ alphaChord (zPrim 11) < alphaChord (zPrim 7))) :=
  UniversalRelativityCert.Frontiers.H30TwoScaleChordWeightAndCyclotomicE8.h30_two_scale_chord_weight_and_cyclotomic_e8_master
end

section
open UniversalRelativityCert.Frontiers.RomanSurfaceTropeCirclesPinchesAndWeilRankSchur
open UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface (romanMap)
open UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1
  (dot3 IsUnitAxis rp2Ratio)
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
  (FockConfig globalModRatio vacuumOverlapProd twoThreeSeq)
/-- **Proved:** Re-exports `roman_surface_trope_circles_pinches_and_weil_rank_schur_master` unconditionally.
**Intuition:** The four trope circles and six pinch points of Steiner's Roman surface carry the
`1/2` and `1/3` switch ratios and the `D₃` root frame, alongside abstract finite-dimensional
Weil-form rank and off-line Schur thresholds (not statements about actual `L`-functions). -/
@[unconditional]
theorem frontier_roman_surface_trope_circles_pinches_and_weil_rank_schur :
    ((∀ i : Fin 4, tropeSign i 0 * tropeSign i 1 * tropeSign i 2 = 1) ∧
      (∀ i : Fin 4, IsUnitAxis (tropeNormal i)) ∧
      (∀ (i : Fin 4) (n : Fin 3 → ℝ), IsUnitAxis n → dot3 (tropeSign i) n = 0 →
        tropeSign i 0 * romanMap n 0 + tropeSign i 1 * romanMap n 1 +
            tropeSign i 2 * romanMap n 2 = -1 / 2 ∧
          dot3 (romanMap n) (romanMap n) = 1 / 4) ∧
      (∀ k : Fin 6, IsUnitAxis (pinchAxis k)) ∧
      (∀ k : Fin 6, romanMap (pinchAxis k) = pinchImage k) ∧
      (∀ i : Fin 4, (Finset.univ.filter
        (fun k : Fin 6 => dot3 (tropeSign i) (pinchAxis k) = 0)).card = 3) ∧
      (∀ k : Fin 6, (Finset.univ.filter
        (fun i : Fin 4 => dot3 (tropeSign i) (pinchAxis k) = 0)).card = 2)) ∧
    ((∀ i j : Fin 4, i ≠ j →
        |dot3 (tropeNormal i) (tropeNormal j)| = 1 / 3 ∧
          rp2Ratio (tropeNormal i) (tropeNormal j) = 1 / 2) ∧
      (∀ a b : Fin 6, a ≠ b →
        (a.val / 2 = b.val / 2 →
          dot3 (pinchAxis a) (pinchAxis b) = 0 ∧ rp2Ratio (pinchAxis a) (pinchAxis b) = 1) ∧
        (a.val / 2 ≠ b.val / 2 →
          |dot3 (pinchAxis a) (pinchAxis b)| = 1 / 2 ∧
            rp2Ratio (pinchAxis a) (pinchAxis b) = 1 / 3)) ∧
      romanSingSeq = twoThreeSeq ∧
      Tendsto (vacuumOverlapProd romanSingSeq) atTop (nhds 0) ∧
      (∀ x : ℝ, 0 < x →
        x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio romanSingSeq α = r }) ∧
      d3Gram.IsSymm ∧ d3Gram.det = 4 ∧
      (Matrix.of fun a b : Fin 3 =>
          dot3 (Real.sqrt 2 • pinchAxis (d3Idx a)) (Real.sqrt 2 • pinchAxis (d3Idx b))) =
        d3Gram.map (Int.cast : ℤ → ℝ)) ∧
    (∀ (n : ℕ) (r : ℝ) (w γ : Fin n → ℝ), 0 ≤ r → (∀ j, 0 < w j) →
      (∀ f : Fin n → ℝ, r ≤ bsdA r w 1 f) ∧
      (∀ f : Fin n → ℝ, bsdA r w 1 f = r ↔ ∀ j, f j = 0) ∧
      ((∀ j, γ j ≠ 0) → ∀ f : Fin n → ℝ, bsdB w γ f = 0 ↔ ∀ j, f j = 0) ∧
      (∀ m : ℝ, r = 0 → (∀ j, m ≤ γ j ^ 2) →
        ∀ (f0 : ℝ) (f : Fin n → ℝ), m * bsdA 0 w f0 f ≤ bsdB w γ f) ∧
      (0 < r → bsdA r w 1 0 = r ∧ bsdB w γ 0 = 0)) ∧
    (∀ (d : ℕ) (A Ainv : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ),
      A.IsSymm → A * Ainv = 1 → (∀ x : Fin d → ℝ, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) → w ≠ 0 →
      0 < w ⬝ᵥ Ainv *ᵥ w ∧
      (∀ x : Fin d → ℝ, (w ⬝ᵥ x) ^ 2 ≤ (w ⬝ᵥ Ainv *ᵥ w) * (x ⬝ᵥ A *ᵥ x)) ∧
      (∀ δ : ℝ, (∀ x : Fin d → ℝ, 0 ≤ Qoff A w δ x) ↔ 2 * δ ^ 2 * (w ⬝ᵥ Ainv *ᵥ w) ≤ 1) ∧
      (∀ δ : ℝ, 1 < 2 * δ ^ 2 * (w ⬝ᵥ Ainv *ᵥ w) → Qoff A w δ (Ainv *ᵥ w) < 0)) :=
  UniversalRelativityCert.Frontiers.RomanSurfaceTropeCirclesPinchesAndWeilRankSchur.roman_surface_trope_circles_pinches_and_weil_rank_schur_master
end

/-!
## 1. GRH Growing-Rank & All-Places-Infinities Frontier (`5` modules)
-/

section
open UniversalRelativityCert.Frontiers.GRH.AllPlacesAutomorphicTowerInterfaceAndDropControls
/-- **Proved:** Re-exports `grh_all_places_automorphic_tower_interface_and_drop_controls_master` unconditionally.
**Intuition:** Encodes the 4-leg growing-rank `AllPlacesAutomorphicTower` star-inequality,
`x^(ε - 1/2)` decay versus fixed rank, and all four drop-one-leg counterexamples. -/
@[unconditional]
theorem frontier_grh_all_places_automorphic_tower :
    (∀ T : AllPlacesAutomorphicTower,
      T.m * T.remainder ≤ T.logB ^ 2 * T.budget ∧
      T.remainder ≤ T.logB ^ 2 * T.budget / T.m) ∧
    (admissibleWitnessTower.m * admissibleWitnessTower.remainder = 200000 ∧
      admissibleWitnessTower.logB ^ 2 * admissibleWitnessTower.budget = 5000000 ∧
      admissibleWitnessTower.V + 2 * admissibleWitnessTower.delta = 56824000) ∧
    (∀ {x m C ε err : ℝ}, 0 < x → Real.sqrt x ≤ m → 0 ≤ C → err ≤ C * x ^ ε →
      err / m ≤ C * x ^ (ε - 1 / 2)) ∧
    ((-47 / 100 : ℝ) < 8 / 200 - 1 / 2 ∧ (6 * (1 / 200) : ℝ) = 3 / 100) ∧
    (∀ {C ε : ℝ}, 0 < C → 0 < ε →
      Tendsto (fun x : ℝ => (C / 2) * x ^ ε) atTop atTop) ∧
    (((1 : Matrix (Fin 6) (Fin 6) ℚ) - exterior2_4x4 (shearU (3 / 5))).rank = 2 ∧
      ((exterior2_4x4 (Matrix.diagonal ![1, 1, 5, 5])).det) ^ 2 = 244140625 ∧
      (((1 / 25 : ℚ) • exterior2_4x4 ((5 : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ))).det) ^ 2 = 1) ∧
    ((∀ p ∈ ([7, 11, 13, 17, 19, 23] : List ℕ), 240 ∣ p ^ 4 - 1) ∧
      (∀ p ∈ ([2, 3, 5] : List ℕ), ¬ (240 ∣ p ^ 4 - 1)) ∧
      (2400 : ℚ) ^ 2 = 5760000 ∧ (240 : ℚ) ^ 2 = 57600 ∧
      10000 - 150 - 2 * (2 * (10000 : ℝ) * Real.log 2400) / 100 < 10000 - 1000) ∧
    ((52000 : ℝ) / (2 * 100) = 260 ∧ (250 : ℝ) < 260 ∧ (3 / 2 : ℚ) * 2 * (1 / 3) = 1) ∧
    (∀ Δ : ℝ, (1 / 10 : ℝ) ≤ Δ →
      (500000 : ℝ) < 25 * 100 * 10000 * Δ ∧
      (500000 : ℝ) < 500000 + 25 * 100 * 10000 * Δ / 2) :=
  UniversalRelativityCert.Frontiers.GRH.AllPlacesAutomorphicTowerInterfaceAndDropControls.grh_all_places_automorphic_tower_interface_and_drop_controls_master
end

section
open UniversalRelativityCert.Frontiers.GRH.MultiPrimeFreeingAndSinglePlaceTransferObstructionGRH
/-- **Proved:** Re-exports `grh_multiprime_freeing_and_single_place_transfer_obstruction_master` unconditionally.
**Intuition:** Proves the single-place real geometric spectrum obstruction, Weil positivity
versus off-line negativity, prime-power Euler factors, and uniform squarefree zero-line gap. -/
@[unconditional]
theorem frontier_grh_multiprime_freeing_and_transfer_obstruction :
    (vandermondeV.det = 11520 ∧ vandermondeV.det ≠ 0 ∧
      Function.Injective (vandermondeV.map (Int.cast : ℤ → ℚ)).mulVec ∧
      0 < logVandermondeL.det ∧
      ((Matrix.vandermonde nValsDrop10).transpose).det = 0 ∧
      wDrop10 ≠ 0 ∧ ((Matrix.vandermonde nValsDrop10).transpose).mulVec wDrop10 = 0) ∧
    (probeP.det = -5 ∧ probePQ.det = -5 ∧ probePQ.det ≠ 0 ∧
      probePQ * probePQInv = 1 ∧ probePQInv * probePQ = 1 ∧
      Function.Bijective probePQ.mulVec ∧
      Module.finrank ℚ (LinearMap.range probePQ.mulVecLin) = 5) ∧
    ((wP2 ≠ 0 ∧ dotProduct (probeP 0) wP2 = 0 ∧ dotProduct (probeP 2) wP2 = 0) ∧
      (wP3 ≠ 0 ∧ dotProduct (probeP 0) wP3 = 0 ∧ dotProduct (probeP 1) wP3 = 0) ∧
      (wMod5 ≠ 0 ∧ dotProduct (probeP 0) wMod5 = 0 ∧ dotProduct (probeP 3) wMod5 = 0 ∧
        dotProduct (probeP 4) wMod5 = 0 ∧ dotProduct (![0, 0, -1, 0, 0] : Fin 5 → ℤ) wMod5 = 0) ∧
      (wRealQuad ≠ 0 ∧ dotProduct (probeP 0) wRealQuad = 0 ∧ dotProduct (probeP 1) wRealQuad = 0 ∧
        dotProduct (probeP 2) wRealQuad = 0 ∧ dotProduct (probeP 3) wRealQuad = 0 ∧
        dotProduct (probeP 4) wRealQuad = -5) ∧
      (wP2Ind ≠ 0 ∧ dotProduct (![1, 0, 1, 0, 0] : Fin 5 → ℤ) wP2Ind = 0) ∧
      (2 * (|(1 / 4 : ℚ)| + |(1 / 4 : ℚ)|) ≤ 1 ∧
        ∀ d4 d6 : ℚ, 2 * (|d4| + |d6|) ≤ 0 → d4 = 0 ∧ d6 = 0)) ∧
    ((∀ (c γ : ℝ), 0 < c → (gaussH c (γ : ℂ)).re = Real.exp (-c * γ ^ 2) ∧
        0 < (gaussH c (γ : ℂ)).re ∧ 0 < 4 * (gaussH c (γ : ℂ)).re) ∧
      (∀ (γ δ : ℝ), γ ≠ 0 → δ ≠ 0 →
        let c := Real.pi / (2 * |γ * δ|)
        0 < c ∧ 4 * (gaussH c ⟨γ, δ⟩).re = -4 * Real.exp (-c * (γ ^ 2 - δ ^ 2)) ∧
        4 * (gaussH c ⟨γ, δ⟩).re < 0)) ∧
    ((∀ (T γ : ℝ), 0 < T → 0 ≤ (tentH T (γ : ℂ)).re ∧ (tentH T (γ : ℂ)).im = 0) ∧
      (0 < (6 * Real.log 2 : ℝ) ∧ 4 * (tentH 1 ⟨Real.pi / 2, 6 * Real.log 2⟩).re < 0)) ∧
    (∀ a b : ℝ, (rank2Sym a b).IsHermitian ∧ (rank2Sym a b).det = a ^ 2 - b ^ 2 ∧
      (0 ≤ a → a < |b| → (rank2Sym a b).det < 0 ∧ a - |b| < 0 ∧
        (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (rank2Sym a b).mulVec v = (a - |b|) • v ∧
          dotProduct v ((rank2Sym a b).mulVec v) < 0) ∧ ¬ (rank2Sym a b).PosSemidef) ∧
      (|b| ≤ a → 0 ≤ (rank2Sym a b).det ∧ (rank2Sym a b).PosSemidef)) ∧
    (∀ {k N : ℕ} (hk : 1 ≤ k) (r : ℝ),
      (blaschkeMatrix k hk r N).BlockTriangular id ∧
      (∀ m : Fin (N + 1), blaschkeMatrix k hk r N m m = (-(r ^ k)) ^ (m : ℕ)) ∧
      (blaschkeMatrix k hk r N).charpoly = ∏ m : Fin (N + 1), (X - C ((-(r ^ k)) ^ (m : ℕ))) ∧
      (∀ μ : ℂ, ((blaschkeMatrix k hk r N).map (Complex.ofReal : ℝ → ℂ)).charpoly.eval μ = 0 →
        ∃ m : Fin (N + 1), μ = (((-(r ^ k)) ^ (m : ℕ) : ℝ) : ℂ) ∧ μ.im = 0 ∧ ‖μ‖ = |r| ^ (k * (m : ℕ))) ∧
      (r = 0 → (blaschkeMatrix k hk r N).charpoly = X ^ N * (X - 1))) ∧
    (∀ p : ℕ, p.Prime → ∀ e : ℕ, ∀ β : ℝ,
      ∑ j ∈ Finset.range (e + 1), (Nat.totient (p ^ j) : ℝ) * (p : ℝ) ^ (-(j : ℝ) * β) =
        1 + (((p : ℝ) - 1) / (p : ℝ)) * ∑ j ∈ Finset.Icc 1 e, (p : ℝ) ^ ((j : ℝ) * (1 - β))) ∧
    (sigmaP 2 = 0 ∧
      (∀ p : ℕ, p.Prime → 3 ≤ p → ((p : ℝ) - 1) ^ 2 > (p : ℝ) ∧ 1 / 2 < sigmaP p) ∧
      (∀ p q : ℕ, 2 ≤ p → p < q → sigmaP p < sigmaP q ∧ sigmaP q < 1) ∧
      (13 / 100 : ℝ) < min (1 / 2 : ℝ) (sigmaP 3 - 1 / 2) ∧
      (∀ p : ℕ, p.Prime →
        min (1 / 2 : ℝ) (sigmaP 3 - 1 / 2) ≤ |sigmaP p - 1 / 2| ∧
        (13 / 100 : ℝ) < |sigmaP p - 1 / 2|) ∧
      (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ γ : ℝ,
        squarefreeEulerFactor p ⟨sigmaP q, γ⟩ ≠ 0)) :=
  UniversalRelativityCert.Frontiers.GRH.MultiPrimeFreeingAndSinglePlaceTransferObstructionGRH.grh_multiprime_freeing_and_single_place_transfer_obstruction_master
end

section
open UniversalRelativityCert.Frontiers.GRH.AllInfinitiesChowlaSelbergAndLandauObstruction
/-- **Proved:** Re-exports `all_infinities_chowla_selberg_and_landau_headline` unconditionally.
**Intuition:** Formalises Chowla–Selberg period cancellation, Stirling bounds, weighted prime-sum
`remainder_eq` cancellation, and Landau's off-line sign-change obstruction versus `O(x^(1/2))`. -/
@[unconditional]
theorem frontier_grh_all_infinities_chowla_selberg_and_landau :
    (∀ (a : ℕ) {g rdE : ℝ}, 0 < g → 0 < rdE → ∀ (wBar cCS : ℝ),
      jetSize a g rdE cCS - mainAsk a wBar cCS =
        (Real.log (a.factorial : ℝ) - (a : ℝ) * Real.log (a : ℝ) + (a : ℝ)) +
          (a : ℝ) * (wBar + Real.log (g * rdE / (2 * Real.pi)))) ∧
    (∀ (a : ℕ), 1 ≤ a → ∀ {g rdE : ℝ},
      ∀ (wBar cCS₁ cCS₂ : ℝ), cCS₁ ≠ cCS₂ →
      (jetSize a g rdE cCS₂ - mainAsk a wBar cCS₁ =
        (jetSize a g rdE cCS₂ - mainAsk a wBar cCS₂) + (a : ℝ) * (cCS₁ - cCS₂)) ∧
      ((a : ℝ) * (cCS₁ - cCS₂) ≠ 0)) ∧
    (∀ (a : ℕ), 1 ≤ a →
      (a : ℝ) * Real.log (a : ℝ) - (a : ℝ) + Real.log (a : ℝ) / 2 + Real.log (2 * Real.pi) / 2 ≤
        Real.log (a.factorial : ℝ) ∧
      (a : ℝ) * Real.log (a : ℝ) - (a : ℝ) + 1 ≤ Real.log (a.factorial : ℝ) ∧
      Real.log (a.factorial : ℝ) ≤
        (a : ℝ) * Real.log (a : ℝ) - (a : ℝ) + Real.log (a : ℝ) / 2 + 1) ∧
    ((∑ a ∈ Finset.Ico 1 3, chiNeg3 a = 0) ∧ (∑ a ∈ Finset.Ico 1 4, chiNeg4 a = 0) ∧
      (∑ a ∈ Finset.Ico 1 7, chiNeg7 a = 0) ∧ (∑ a ∈ Finset.Ico 1 8, chiNeg8 a = 0)) ∧
    (∀ {x x₁ a phiN0 nTops : ℝ},
      0 < x → 0 < x₁ → 0 < a → 0 < phiN0 → 0 < nTops →
      ∀ (nThick cCS remX remX1 remTops : ℝ),
      let f : ℝ := nTops * phiN0
      let wBar : ℝ := (nThick * (Real.log a - Real.log x) +
        (f - nThick) * (Real.log a - Real.log x₁)) / f
      let ask : ℝ := a * (Real.log a - 1 - cCS - wBar)
      (nThick * ((Real.log x + remX) - (Real.log x₁ + remX1)) / phiN0 +
        (nTops * (Real.log x₁ - 1 - cCS) + remTops)) - nTops * ask / a =
        nThick * (remX - remX1) / phiN0 + remTops) ∧
    (∀ {x x₁ phiN0 nThick : ℝ},
      0 < x → 0 < x₁ → x ≠ x₁ → 2 ≤ phiN0 → nThick ≠ 0 →
      nThick * (Real.log x - Real.log x₁) / (phiN0 - 1) -
        nThick * (Real.log x - Real.log x₁) / phiN0 ≠ 0) ∧
    (∀ {β γ A : ℝ}, 1 / 2 < β → γ ≠ 0 → 0 < A →
      (¬ ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X < x → oscTerm β γ A x ≤ C * x ^ (1 / 2 : ℝ)) ∧
      (¬ ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X < x → -C * x ^ (1 / 2 : ℝ) ≤ oscTerm β γ A x)) ∧
    (∀ {β A : ℝ}, 1 / 2 < β → 0 < A →
      ¬ ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X < x → -C * x ^ (1 / 2 : ℝ) ≤ oscTerm β 0 A x) ∧
    (∀ (γ A x : ℝ), 0 < A → 0 < x → |oscTerm (1 / 2) γ A x| ≤ 2 * A * x ^ (1 / 2 : ℝ)) :=
  UniversalRelativityCert.Frontiers.GRH.AllInfinitiesChowlaSelbergAndLandauObstruction.all_infinities_chowla_selberg_and_landau_headline
end

section
open UniversalRelativityCert.Frontiers.GRH.AllPlacesAutomorphicTowerInterfaceAndDropControls
open UniversalRelativityCert.Frontiers.GRH.AllInfinitiesChowlaSelbergAndLandauObstruction
open UniversalRelativityCert.Frontiers.GRH.LiCriterionDichotomyAndLandauStarUnificationGRH
/-- **Proved:** Re-exports `grh_li_criterion_dichotomy_and_landau_star_unification_master` unconditionally.
**Intuition:** Connects Li's unit-circle dichotomy to the exponent duel between the
`AllPlacesAutomorphicTower` star-inequality and Landau's oscillatory off-line obstruction. -/
@[unconditional]
theorem frontier_grh_li_dichotomy_and_landau_star_unification :
    (∀ {ρ : ℂ}, ρ ≠ 0 →
      ‖liMap ρ‖ ^ 2 - 1 = (1 - 2 * ρ.re) / ‖ρ‖ ^ 2 ∧
      (‖liMap ρ‖ = 1 ↔ ρ.re = 1 / 2) ∧
      (‖liMap ρ‖ < 1 ↔ 1 / 2 < ρ.re) ∧
      (‖liMap ρ‖ > 1 ↔ ρ.re < 1 / 2)) ∧
    (∀ {ρ : ℂ}, ρ ≠ 0 → ρ.re = 1 / 2 →
      (∀ n : ℕ, 0 ≤ (liTerm n ρ).re ∧ (liTerm n ρ).re ≤ 2) ∧ 0 < (liTerm 1 ρ).re) ∧
    (∀ {ρ : ℂ}, ρ ≠ 0 → ρ ≠ 1 → ρ.re ≠ 1 / 2 →
      liMap (1 - star ρ) = (star (liMap ρ))⁻¹ ∧
      ∃ w : ℂ, (w = ρ ∨ w = 1 - star ρ) ∧ w ≠ 0 ∧ w.re < 1 / 2 ∧ 1 < ‖liMap w‖ ∧
        ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
          (liTerm n w).re < -C ∧ (liTerm n ρ).re + (liTerm n (1 - star ρ)).re < -C) ∧
    ((∀ n : ℕ, 0 ≤ (liTerm n ⟨1 / 2, 14⟩).re) ∧
      (liTerm 1 ⟨1 / 2, 14⟩).re = 2 / 785 ∧
      ‖liMap ⟨3 / 4, 14⟩‖ < 1 ∧ 1 < ‖liMap ⟨1 / 4, 14⟩‖ ∧
      1 < ‖liMap (1 - star ⟨8085 / 10000, 8570 / 100⟩)‖) ∧
    (∀ T : AllPlacesAutomorphicTower,
      T.remainder ≤ T.logB ^ 2 * T.budget / Real.sqrt T.x) ∧
    (∀ {β γ A C ε X₀ : ℝ}, 1 / 2 < β → γ ≠ 0 → 0 < A → 0 ≤ C → ε < β - 1 / 2 →
      ∀ (T : ℝ → AllPlacesAutomorphicTower),
        (∀ x : ℝ, X₀ < x → (T x).x = x) →
        (∀ x : ℝ, X₀ < x → (T x).logB ^ 2 * (T x).budget ≤ C * x ^ ε) →
        (∀ x : ℝ, X₀ < x → oscTerm β γ A x ≤ (T x).remainder) →
        False) ∧
    (∀ {γ A C ε : ℝ}, 0 < A → 2 * A ≤ C → 3 / 4 < ε →
      ∀ x : ℝ, 1 ≤ x →
        (1 : ℝ) * oscTerm (3 / 4) γ A x ≤ C * x ^ ε ∧
        (1 < x → ¬ Real.sqrt x ≤ (1 : ℝ))) :=
  UniversalRelativityCert.Frontiers.GRH.LiCriterionDichotomyAndLandauStarUnificationGRH.grh_li_criterion_dichotomy_and_landau_star_unification_master
end

/-!
## 2. Hodge Infinite Cover-Tower & All-Places Period-Rigidity Frontier (`5` modules)
-/

section
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
/-- **Proved:** Re-exports `hodge_m70k_universal_f2_obstruction_dichotomy_master` unconditionally.
**Intuition:** Proves the all-`k ≥ 1` `M = 70k` `𝔽₂` obstruction exclusion of `u · (k · a₇₀)`
from `relSpanF2`/`relSpanZ` alongside classic failure witnesses and contrast controls. -/
@[unconditional]
theorem frontier_hodge_m70k_universal_f2_obstruction_dichotomy :
    (∀ M a3 a7 B x : ℕ, M = 3 ^ a3 * 7 ^ a7 * B → Nat.Coprime B 21 → 1 ≤ x → x < M →
      (inW737 M a7 B x ↔ 7 ∣ ordMod M x ∧ ordMod M x ∣ 3 ^ a3 * 7 ^ a7)) ∧
    (∀ M a3 a7 B : ℕ, ∀ u : (ZMod M)ˣ, ∀ x : ℕ,
      M = 3 ^ a3 * 7 ^ a7 * B → Nat.Coprime B 21 → 1 ≤ x → x < M →
      (inW737 M a7 B (((u : ZMod M).val * x) % M) ↔ inW737 M a7 B x)) ∧
    (∀ M a3 a7 B : ℕ, M = 3 ^ a3 * 7 ^ a7 * B → 1 ≤ a7 → Nat.Coprime B 21 →
      ∀ g : RelGen M, pairF2 M (w737Vec M a7 B) (relVecF2 M g) = 0) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ u : (ZMod (70 * k))ˣ,
      f2Red (charVecModZ (70 * k) (scaleMod (70 * k) (u : ZMod (70 * k)).val (ka70 k))) ∉
        relSpanF2 (70 * k) ∧
      charVecModZ (70 * k) (scaleMod (70 * k) (u : ZMod (70 * k)).val (ka70 k)) ∉
        relSpanZ (70 * k)) ∧
    (∀ k : ℕ,
      (Nat.Coprime k 30 ↔ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧ ¬ (5 ∣ k)) ∧
      (Nat.Coprime k 21 ↔ ¬ (3 ∣ k) ∧ ¬ (7 ∣ k)) ∧
      (Nat.Coprime k 10 ∧ ¬ (9 ∣ k) ↔ ¬ (2 ∣ k) ∧ ¬ (5 ∣ k) ∧ ¬ (9 ∣ k))) ∧
    (∀ k : ℕ, 1 ≤ k →
      ((2 ∣ k → ∃ s : Fin 4 → ℕ, isHodge (70 * k) 2 s ∧ pairFree (70 * k) s ∧ wpCount (70 * k) 5 s = 1) ∧
       (3 ∣ k → ∃ s : Fin 4 → ℕ, isHodge (70 * k) 2 s ∧ pairFree (70 * k) s ∧ wpCount (70 * k) 5 s = 1) ∧
       (5 ∣ k → ∃ r, 1 ≤ r ∧ r < 70 * k / 5 ∧
          (∑ j : Fin 5, if inWp (70 * k) 5 ((r + j.val * (70 * k / 5)) % (70 * k)) then 1 else 0) +
          (if inWp (70 * k) 5 ((5 * r) % (70 * k)) then 1 else 0) +
          (∑ j : Fin 5, if 1 ≤ j.val ∧ inWp (70 * k) 5 (j.val * (70 * k / 5)) then 1 else 0) = 5)) ∧
      ((3 ∣ k → ∃ s : Fin 4 → ℕ, isHodge (70 * k) 2 s ∧ pairFree (70 * k) s ∧ wpCount (70 * k) 7 s = 1) ∧
       (7 ∣ k → ∃ r, 1 ≤ r ∧ r < 70 * k / 7 ∧
          (∑ j : Fin 7, if inWp (70 * k) 7 ((r + j.val * (70 * k / 7)) % (70 * k)) then 1 else 0) +
          (if inWp (70 * k) 7 ((7 * r) % (70 * k)) then 1 else 0) +
          (∑ j : Fin 7, if 1 ≤ j.val ∧ inWp (70 * k) 7 (j.val * (70 * k / 7)) then 1 else 0) = 7)) ∧
      (3 ∣ k →
        (2 ∣ k → ∃ s : Fin 4 → ℕ, isHodge (70 * k) 2 s ∧ pairFree (70 * k) s ∧
           wpCount (70 * k) 5 s + wpCount (70 * k) 3 s = 1) ∧
        (5 ∣ k → ∃ r, 1 ≤ r ∧ r < 70 * k / 5 ∧
           ((∑ j : Fin 5, if inWp (70 * k) 5 ((r + j.val * (70 * k / 5)) % (70 * k)) then 1 else 0) +
            (if inWp (70 * k) 5 ((5 * r) % (70 * k)) then 1 else 0) +
            (∑ j : Fin 5, if 1 ≤ j.val ∧ inWp (70 * k) 5 (j.val * (70 * k / 5)) then 1 else 0)) % 2 = 1) ∧
        (9 ∣ k → ∃ r, 1 ≤ r ∧ r < 70 * k / 3 ∧
           ((∑ j : Fin 3, if inWp (70 * k) 3 ((r + j.val * (70 * k / 3)) % (70 * k)) then 1 else 0) +
            (if inWp (70 * k) 3 ((3 * r) % (70 * k)) then 1 else 0) +
            (∑ j : Fin 3, if 1 ≤ j.val ∧ inWp (70 * k) 3 (j.val * (70 * k / 3)) then 1 else 0)) % 2 = 1))) ∧
    (isHodge 15 2 brk15_535 ∧ pairFree 15 brk15_535 ∧ w3qCount 15 5 1 1 brk15_535 = 3) ∧
    (isHodge 20 2 brk20_5 ∧ pairFree 20 brk20_5 ∧ w3qCount 20 5 0 1 brk20_5 = 1) ∧
    (isHodge 66 2 S3_66 ∧ pairFree 66 S3_66 ∧ w3qCount 66 11 1 1 S3_66 = 1) ∧
    (isHodge 210 2 npf210 ∧ ¬ pairFree 210 npf210 ∧ w3qCount 210 7 1 1 npf210 = 2) ∧
    (m70kTestedKs.length = 17 ∧
     m70kTestedKs.filter (fun k => Nat.gcd k 30 == 1) = [1, 7] ∧
     m70kTestedKs.filter (fun k => Nat.gcd k 21 == 1) = [1, 2, 4, 5, 8, 10, 20] ∧
     m70kTestedKs.filter (fun k => k % 3 == 0 && Nat.gcd k 10 == 1 && k % 9 != 0) = [3, 21]) :=
  UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy.hodge_m70k_universal_f2_obstruction_dichotomy_master
end

section
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
open UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes
/-- **Proved:** Re-exports `hodge_m70k_exact_order2_torsion_tower_and_next_primes_master` unconditionally.
**Intuition:** Lifts the exact 16-term `2 · a₇₀` integer relation up the entire `M = 70k` cover
tower to produce exact order-`2` torsion for all `k ≥ 1`, and isolates the `M = 110` orbits. -/
@[unconditional]
theorem frontier_hodge_m70k_exact_order2_torsion_tower :
    (∀ M d k : ℕ, 1 ≤ k → ∀ s : Fin (2 * d) → ℕ,
      isHodge M d s → isHodge (k * M) d (fun i => k * s i)) ∧
    (∀ M k n : ℕ, 1 ≤ k → ∀ s : Fin n → ℕ,
      pairFree M s → pairFree (k * M) (fun i => k * s i)) ∧
    (∀ M k : ℕ, ∀ hk : 1 ≤ k, ∀ g : RelGen M,
      scaleVecZ k (relVecZ M g) = relVecZ (k * M) (scaleRelGen k hk g)) ∧
    (isHodge 70 2 H4_70 ∧ pairFree 70 H4_70) ∧
    ((2 : ℤ) • charVecModZ 70 a70 = rhs16_70 ∧ (2 : ℤ) • charVecModZ 70 a70 = rhs17nt_70) ∧
    (((2 : ℤ) • charVecModZ 70 a70) 35 ≠ (rhs16_70 - charVecModZ 70 H4_70) 35) ∧
    (pairF2 70 (w737Vec 70 1 10) (f2Red (charVecModZ 70 H4_70)) = 0 ∧
     pairF2 70 (w737Vec 70 1 10) (f2Red (charVecModZ 70 a70)) = 1) ∧
    (∀ k : ℕ, 1 ≤ k →
      (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDSpanWithH4Z k ∧
      (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDNoTailSpanWithH4Z k ∧
      f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relWithH4SpanF2 k ∧
      charVecModZ (70 * k) (ka70 k) ∉ relWithH4SpanZ k ∧
      f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relSpanF2 (70 * k) ∧
      charVecModZ (70 * k) (ka70 k) ∉ relSpanZ (70 * k)) ∧
    ((isHodge 110 3 orbA110 ∧ pairFree 110 orbA110 ∧ tripleFree 110 orbA110) ∧
     (isHodge 110 3 orbB110 ∧ pairFree 110 orbB110 ∧ tripleFree 110 orbB110)) ∧
    (∀ u : ℕ, u < 110 → Nat.Coprime u 110 →
      ((∀ x ∈ w110Supp, (u * x) % 110 ∈ w110Supp) ↔ u ∈ w110Stab)) ∧
    (∀ u : (ZMod 110)ˣ,
      (f2Red (charVecModZ 110 (scaleMod 110 (u : ZMod 110).val orbA110)) ∉ relSpanF2 110 ∧
       charVecModZ 110 (scaleMod 110 (u : ZMod 110).val orbA110) ∉ relSpanZ 110) ∧
      (f2Red (charVecModZ 110 (scaleMod 110 (u : ZMod 110).val orbB110)) ∉ relSpanF2 110 ∧
       charVecModZ 110 (scaleMod 110 (u : ZMod 110).val orbB110) ∉ relSpanZ 110)) ∧
    (nextPrimeModuli = [70, 77, 78, 84, 90, 105, 110] ∧
     nextPrimeOrbits = [33, 0, 123, 530, 304, 5, 43] ∧
     nextPrimeOrd2 = [1, 0, 0, 0, 0, 0, 2]) :=
  UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes.hodge_m70k_exact_order2_torsion_tower_and_next_primes_master
end

section
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
open UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes
open UniversalRelativityCert.Frontiers.Hodge.W70kAllKAnalyticAndM110kTorsionTower
/-- **Proved:** Re-exports `w70k_all_k_analytic_and_m110k_torsion_tower_headline` unconditionally.
**Intuition:** Reduces `W_{70k}` analytically to `3^{v₃} 7^{v₇}`, lifts all four `M = 110`
order-`2` relations to all `k ≥ 1`, refutes the naive `2 • w110Supp` lift, and separates
`α⁴` from `N(α)²` for `d ∈ {1, 3, 7}`. -/
@[unconditional]
theorem frontier_hodge_w70k_all_k_analytic_and_m110k_tower :
    (∀ M v3 v7 B x : ℕ, M = 3 ^ v3 * 7 ^ v7 * B → Nat.Coprime B 21 → 1 ≤ x → x < M →
      (inW737 M v7 B x ↔ B ∣ x ∧ inW737 (3 ^ v3 * 7 ^ v7) v7 1 (x / B)) ∧
      (inW737 M v7 B x ↔ 7 ∣ ordMod M x ∧ ordMod M x ∣ 3 ^ v3 * 7 ^ v7)) ∧
    (∀ M B : ℕ, ∀ s : Fin 4 → ℕ, B ∣ M → (∑ i : Fin 4, s i) % M = 0 → countI B s ≠ 3) ∧
    (∀ M v3 v7 B : ℕ, ∀ s : Fin 4 → ℕ,
      M = 3 ^ v3 * 7 ^ v7 * B → Nat.Coprime B 21 →
      (∑ i : Fin 4, s i) % M = 0 → (∃ i j : Fin 4, i ≠ j ∧ (s i + s j) % M = 0) →
      countW737 M v7 B s % 2 = 0 ∧ countW737 M v7 B s ∈ ({0, 2, 4} : Finset ℕ)) ∧
    (∀ M v3 v7 B r : ℕ, M = 3 ^ v3 * 7 ^ v7 * B → Nat.Coprime B 21 → 2 ∣ M →
      countW737 M v7 B (fam1 M r) ∈ ({0, 2} : Finset ℕ)) ∧
    (∀ M v3 v7 B s r : ℕ, M = 3 ^ v3 * 7 ^ v7 * B → Nat.Coprime B 21 → 2 ∣ M →
      (2 * r) % M = (s + M / 2) % M →
      countW737 M v7 B (fam2 M s r) ∈ ({0, 2} : Finset ℕ)) ∧
    (∀ M v3 v7 B r : ℕ, M = 3 ^ v3 * 7 ^ v7 * B → Nat.Coprime B 21 → 3 ∣ M →
      countW737 M v7 B (fam3 M r) ∈ ({0, 4} : Finset ℕ)) ∧
    (∀ s : Fin 4 → ℕ, ¬ (isHodge 7 2 s ∧ pairFree 7 s)) ∧
    (∀ k : ℕ, 1 ≤ k →
      (charVecModZ (110 * k) (fun i => k * orbA110 i) -
       charVecModZ (110 * k) (fun i => k * orbB110 i) ∈ m110kHDSpanZ k) ∧
      ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbA110 i) ∈ m110kHDSpanZ k) ∧
      ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbA110 i) ∈ m110kHDNoTailSpanZ k) ∧
      ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbB110 i) ∈ m110kHDSpanZ k)) ∧
    (((2 : ℤ) • charVecModZ 110 orbA110 ∈ m110kHDSpanZ 1 ∧
      (2 : ℤ) • charVecModZ 110 orbA110 ∈ m110kHDNoTailSpanZ 1 ∧
      (2 : ℤ) • charVecModZ 110 orbB110 ∈ m110kHDSpanZ 1) ∧
     (f2Red (charVecModZ 110 orbA110) ∉ m110AllSpanF2 ∧
      charVecModZ 110 orbA110 ∉ m110AllSpanZ) ∧
     (f2Red (charVecModZ 110 orbB110) ∉ m110AllSpanF2 ∧
      charVecModZ 110 orbB110 ∉ m110AllSpanZ)) ∧
    (pairF2 220 w220NaiveVec (relVecF2 220 (.hd 2 23 (by decide) (by decide) (by decide) (by decide))) = 1 ∧
     pairF2 220 w220NaiveVec (relVecF2 220 (.hdNoTail 2 23 (by decide) (by decide) (by decide) (by decide))) = 1) ∧
    ((quadPow4 1 (1, 1) = (-4, 0) ∧ ((quadNorm 1 (1, 1)) ^ 2, (0 : ℤ)) = (4, 0) ∧
      quadPow4 1 (1, 1) ≠ ((quadNorm 1 (1, 1)) ^ 2, 0)) ∧
     (quadPow4 3 (1, 1) = (-8, -8) ∧ ((quadNorm 3 (1, 1)) ^ 2, (0 : ℤ)) = (16, 0) ∧
      quadPow4 3 (1, 1) ≠ ((quadNorm 3 (1, 1)) ^ 2, 0)) ∧
     (quadPow4 7 (1, 1) = (8, -24) ∧ ((quadNorm 7 (1, 1)) ^ 2, (0 : ℤ)) = (64, 0) ∧
      quadPow4 7 (1, 1) ≠ ((quadNorm 7 (1, 1)) ^ 2, 0))) :=
  UniversalRelativityCert.Frontiers.Hodge.W70kAllKAnalyticAndM110kTorsionTower.w70k_all_k_analytic_and_m110k_torsion_tower_headline
end

section
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
open UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes
open UniversalRelativityCert.Frontiers.Hodge.W70kAllKAnalyticAndM110kTorsionTower
open UniversalRelativityCert.Frontiers.Hodge.M110kF2FunctionalM84SporadicsAndMumfordFourfold
/-- **Proved:** Re-exports `m110k_f2_functional_m84_sporadics_and_mumford_fourfold_headline` unconditionally.
**Intuition:** Constructs CRT-stabilised `w_{220}`, `w_{550}`, and `w_{550}^{pull-xor}` `𝔽₂`
functionals excluding all conjugates of `k · orbA110` and `k · orbB110`, audits `M = 42/84`
sporadics, and certifies the Mumford `sl₂³` invariant-space dimensions. -/
@[unconditional]
theorem frontier_hodge_m110k_crt_functionals_and_mumford :
    ((21 % 11 = 10 ∧ 21 % 20 = 1 ∧ (21 * 21) % 220 = 1 ∧ (crtH 220 21).card = 4) ∧
     (241 % 11 = 10 ∧ 241 % 30 = 1 ∧ (241 * 241) % 330 = 1 ∧ (crtH 330 241).card = 4) ∧
     (351 % 11 = 10 ∧ 351 % 50 = 1 ∧ (351 * 351) % 550 = 1 ∧ (crtH 550 351).card = 4)) ∧
    (w220Supp.card = 24 ∧ (∀ x ∈ w110Supp, 2 * x ∈ w220Supp) ∧
     (∀ u : ℕ, u < 220 → Nat.Coprime u 220 →
       ((∀ x ∈ w220Supp, (u * x) % 220 ∈ w220Supp) ↔ u ∈ crtH 220 21)) ∧
     ((111 * 23) % 220 = 133 ∧ 23 ∈ w220Supp ∧ 133 ∉ w220Supp) ∧
     (∀ g : RelGen 220, pairF2 220 w220Vec (relVecF2 220 g) = 0) ∧
     (∀ u : (ZMod 220)ˣ,
       (∑ j : Fin 6, w220Vec (((u : ZMod 220).val * (2 * orbA110 j)) % 220)) = 1 ∧
       (∑ j : Fin 6, w220Vec (((u : ZMod 220).val * (2 * orbB110 j)) % 220)) = 1)) ∧
    (w550Supp.card = 24 ∧ (∀ x ∈ w110Supp, 5 * x ∈ w550Supp) ∧
     (∀ u : ℕ, u < 550 → Nat.Coprime u 550 →
       ((∀ x ∈ w550Supp, (u * x) % 550 ∈ w550Supp) ↔ u ∈ crtH 550 351)) ∧
     (∀ g : RelGen 550, pairF2 550 w550Vec (relVecF2 550 g) = 0) ∧
     (∀ u : (ZMod 550)ˣ,
       (∑ j : Fin 6, w550Vec (((u : ZMod 550).val * (5 * orbA110 j)) % 550)) = 1 ∧
       (∑ j : Fin 6, w550Vec (((u : ZMod 550).val * (5 * orbB110 j)) % 550)) = 1)) ∧
    (w550PullXor.card = 72 ∧ w550XorStab.card = 20 ∧ 111 ∈ w550XorStab ∧
     (∀ u ∈ w550XorStab, ∀ x ∈ w550PullXor, (u * x) % 550 ∈ w550PullXor) ∧
     (∀ g : RelGen 550, pairF2 550 w550XorVec (relVecF2 550 g) = 0) ∧
     (∀ u : (ZMod 550)ˣ,
       (∑ j : Fin 6, w550XorVec (((u : ZMod 550).val * (5 * orbA110 j)) % 550)) = 1 ∧
       (∑ j : Fin 6, w550XorVec (((u : ZMod 550).val * (5 * orbB110 j)) % 550)) = 1)) ∧
    (spor42.length = 13 ∧ spor84New.length = 2 ∧
     (∀ t ∈ spor42, isHodge 42 2 t ∧ pairFree 42 t ∧ countW737 42 1 2 t = 2) ∧
     (∀ t ∈ spor42, isHodge 84 2 (fun i => 2 * t i) ∧ pairFree 84 (fun i => 2 * t i) ∧
       countW737 84 1 4 (fun i => 2 * t i) = 2) ∧
     (∀ t ∈ spor84New, isHodge 84 2 t ∧ pairFree 84 t ∧ countW737 84 1 4 t = 2 ∧
       ¬ (∃ s ∈ spor42, ∃ u : ℕ, Nat.Coprime u 84 ∧
           ∀ i : Fin 4, ∃ j : Fin 4, t i % 84 = (u * (2 * s j)) % 84))) ∧
    ((isHodge 33 3 orb33 ∧ pairFree 33 orb33 ∧ tripleFree 33 orb33) ∧
     orb33ConjSet.card = 4 ∧
     (∀ j : Fin 6, orb165 j = 5 * orb33 j) ∧
     (isHodge 165 3 orb165 ∧ pairFree 165 orb165 ∧ tripleFree 165 orb165) ∧
     (∀ t ∈ orbs114, isHodge 114 3 t ∧ pairFree 114 t ∧ tripleFree 114 t)) ∧
    (invL4_sl23 = Submodule.span ℚ {form4FromTab ωE2Tab} ∧
     Module.finrank ℚ invL4_sl23 = 1 ∧
     invL4_h1_sl22 = Submodule.span ℚ {form4FromTab ωB1Tab, form4FromTab ωB2Tab} ∧
     Module.finrank ℚ invL4_h1_sl22 = 2 ∧
     (form4FromTab ωB1Tab ∈ invL4_h1_sl22 ∧
      actForm e1 (form4FromTab ωB1Tab) ≠ 0 ∧
      actForm f1 (form4FromTab ωB1Tab) ≠ 0)) ∧
    (((Finset.univ.filter fun i : Fin 28 => casEig i = (8, 8, 0)).card = 9 ∧
      (Finset.univ.filter fun i : Fin 28 => casEig i = (8, 0, 8)).card = 9 ∧
      (Finset.univ.filter fun i : Fin 28 => casEig i = (0, 8, 8)).card = 9 ∧
      (Finset.univ.filter fun i : Fin 28 => casEig i = (0, 0, 0)).card = 1) ∧
     (∀ i : Fin 28,
       casimir2 h1 e1 f1 (form2FromTab (casTab i)) = ((casEig i).1 : ℚ) • form2FromTab (casTab i) ∧
       casimir2 h2 e2 f2 (form2FromTab (casTab i)) = ((casEig i).2.1 : ℚ) • form2FromTab (casTab i) ∧
       casimir2 h3 e3 f3 (form2FromTab (casTab i)) = ((casEig i).2.2 : ℚ) • form2FromTab (casTab i))) :=
  UniversalRelativityCert.Frontiers.Hodge.M110kF2FunctionalM84SporadicsAndMumfordFourfold.m110k_f2_functional_m84_sporadics_and_mumford_fourfold_headline
end

section
open UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
open UniversalRelativityCert.Arithmetic.AllInfinitiesLogCovolumeBalance
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
open UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes
open UniversalRelativityCert.Frontiers.Hodge.W70kAllKAnalyticAndM110kTorsionTower
open UniversalRelativityCert.Frontiers.Hodge.GrowingCoverTowerAllPlacesPeriodRigidity
/-- **Proved:** Re-exports `growing_cover_tower_all_places_period_rigidity_headline` unconditionally.
**Intuition:** Combines infinite `M = 70k`/`110k` cover-tower functoriality with democratic
all-places log-covolume balance and proves universal all-`d > 0` Weil-vs-divisor disjointness. -/
@[unconditional]
theorem frontier_hodge_growing_cover_tower_period_rigidity :
    (∀ T : AllPlacesHodgePeriodTower,
      (∑ i : Fin T.f, Real.log (T.σ i) + ∑ p ∈ T.S, padicLogNorm p T.N = 0) ∧
      (∀ k : ℕ, ∀ hk : 1 ≤ k,
        ∀ qk : ℚˣ, qk = natToRatUnit (Nat.ne_of_gt hk) →
        (Real.log (k : ℝ) + ∑ i : Fin T.f, Real.log (T.σ i)) +
          ∑ p ∈ T.S ∪ k.primeFactors, padicLogNorm p (qk * T.N) = 0) ∧
      (∀ e : ℕ → ℕ, (∀ p ∈ T.S, -(e p : ℤ) ≤ padicValRat p (T.N : ℚ)) →
        ∏ p ∈ T.S, (p : ℝ) ^ (-(e p : ℤ)) ≤ ∏ i : Fin T.f, T.σ i)) ∧
    (canonicalSqrt2PeriodTower.f = 2 ∧
     ∑ i : Fin canonicalSqrt2PeriodTower.f, Real.log (canonicalSqrt2PeriodTower.σ i) +
       ∑ p ∈ canonicalSqrt2PeriodTower.S, padicLogNorm p canonicalSqrt2PeriodTower.N = 0) ∧
    (∀ d : ℕ, 0 < d → quadPow4 (d : ℤ) (1, 1) ≠ ((quadNorm (d : ℤ) (1, 1)) ^ 2, 0)) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℚ V] (T : V →ₗ[ℚ] V) (d : ℤ),
      0 < d → div4Eigenspace T d ⊓ weilEigenspace T d = ⊥) ∧
    (∀ k : ℕ, 1 ≤ k →
      ((2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDSpanWithH4Z k ∧
       (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDNoTailSpanWithH4Z k ∧
       f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relWithH4SpanF2 k ∧
       charVecModZ (70 * k) (ka70 k) ∉ relWithH4SpanZ k ∧
       f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relSpanF2 (70 * k) ∧
       charVecModZ (70 * k) (ka70 k) ∉ relSpanZ (70 * k)) ∧
      ((charVecModZ (110 * k) (fun i => k * orbA110 i) -
        charVecModZ (110 * k) (fun i => k * orbB110 i) ∈ m110kHDSpanZ k) ∧
       ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbA110 i) ∈ m110kHDSpanZ k) ∧
       ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbA110 i) ∈ m110kHDNoTailSpanZ k) ∧
       ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbB110 i) ∈ m110kHDSpanZ k))) ∧
    (pairF2 220 w220NaiveVec (relVecF2 220 (.hd 2 23 (by decide) (by decide) (by decide) (by decide))) = 1 ∧
     pairF2 220 w220NaiveVec (relVecF2 220 (.hdNoTail 2 23 (by decide) (by decide) (by decide) (by decide))) = 1) ∧
    (∀ (T : AllPlacesHodgePeriodTower) (j : Fin T.f), T.σ j ≠ 1 →
      (∑ i ∈ Finset.univ.erase j, Real.log (T.σ i)) + ∑ p ∈ T.S, padicLogNorm p T.N ≠ 0) ∧
    (∀ (T : AllPlacesHodgePeriodTower) (p₀ : ℕ), p₀ ∈ ratPrimeSupport T.N →
      (∑ i : Fin T.f, Real.log (T.σ i)) + ∑ p ∈ T.S.erase p₀, padicLogNorm p T.N ≠ 0) ∧
    ((quadPow4 0 (1, 1)).1 = (quadNorm 0 (1, 1)) ^ 2 ∧
     quadPow4 0 (1, 0) = ((quadNorm 0 (1, 0)) ^ 2, 0) ∧
     div4Eigenspace (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 0 ⊓
       weilEigenspace (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 0 = ⊤ ∧
     (⊤ : Submodule ℚ ℚ) ≠ ⊥) :=
  UniversalRelativityCert.Frontiers.Hodge.GrowingCoverTowerAllPlacesPeriodRigidity.growing_cover_tower_all_places_period_rigidity_headline
end

/-!
## 3. BSD Growing-Rank & All-Places Selmer-Covolume Frontier (`1` module)
-/

section
open UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
open UniversalRelativityCert.Physics.NObserverCauchyBlaschkeCovolume
open UniversalRelativityCert.Frontiers.BSD.GrowingRankAllPlacesSelmerCovolumeTower
/-- **Proved:** Re-exports `growing_rank_all_places_selmer_covolume_tower_headline` unconditionally.
**Intuition:** Establishes the 4-leg growing-rank BSD Selmer–regulator covolume star-inequality,
all-rank alternating `ZMod 2` Cassels–Tate parity, democratic all-places height anti-collapse,
and fixed-rank `m = 1` / drop-one-leg / non-alternating negative controls. -/
@[unconditional]
theorem frontier_bsd_growing_rank_all_places_selmer_covolume_tower :
    (∀ T : AllPlacesBSDSelmerTower,
      T.m * T.bsdRemainder ≤ T.logB ^ 2 * T.budget ∧
      T.bsdRemainder ≤ T.logB ^ 2 * T.budget / T.m) ∧
    (∀ (T : AllPlacesBSDSelmerTower) (C ε : ℝ), 0 ≤ C →
      T.logB ^ 2 * T.budget ≤ C * T.x ^ ε →
      T.bsdRemainder ≤ C * T.x ^ (ε - 1 / 2) ∧
      (ε < 1 / 2 → Tendsto (fun x : ℝ => C * x ^ (ε - 1 / 2)) atTop (nhds 0))) ∧
    (admissibleBSDTower.m * admissibleBSDTower.bsdRemainder = 200000 ∧
      admissibleBSDTower.logB ^ 2 * admissibleBSDTower.budget = 5000000) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
      (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ x : V, B x x = 0) → (∀ x : V, (∀ y : V, B x y = 0) → x = 0) →
      Even (Module.finrank (ZMod 2) V)) ∧
    (∀ (dSel dE2 dSha2 r : ℕ), dSel = r + dE2 + dSha2 → Even dSha2 →
      (dSel - dE2) % 2 = r % 2) ∧
    (∀ (q : ℚˣ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport q ⊆ S →
      archLogNorm q + ∑ p ∈ S, padicLogNorm p q = 0) ∧
    (∀ {n : ℕ} (a : Fin n → ℂ), (∀ i, ‖a i‖ < 1) →
      (szegoNormMatrix a).det = (blaschkeProd a : ℂ) ∧
      (Function.Injective a → 0 < (szegoNormMatrix a).det.re)) ∧
    (∀ {C ε : ℝ}, 0 < C → 0 < ε → Tendsto (fun x : ℝ => (C * x ^ ε) / 1) atTop atTop) ∧
    ((∀ x : ℝ, 1 < x → ¬ (Real.sqrt x ≤ (1 : ℝ))) ∧
      (∀ (x : Fin 3 → ZMod 2),
        (∀ y : Fin 3 → ZMod 2, dotProduct x (id3ZMod2.mulVec y) = 0) → x = 0) ∧
      dotProduct (![1, 0, 0] : Fin 3 → ZMod 2) (id3ZMod2.mulVec ![1, 0, 0]) ≠ 0 ∧
      ¬ Even (Module.finrank (ZMod 2) (Fin 3 → ZMod 2))) :=
  UniversalRelativityCert.Frontiers.BSD.GrowingRankAllPlacesSelmerCovolumeTower.growing_rank_all_places_selmer_covolume_tower_headline
end

/-!
## 4. Yang–Mills All-Coupling Growing-Rank Mirror-Covolume Gap and Honeycomb Frontiers (`2` modules)
-/

section
open UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy (archLogNorm padicLogNorm natToRatUnit H1R)
open UniversalRelativityCert.Arithmetic.AllRankKirillovAndSpreadingEngine (kirillovDim)
open UniversalRelativityCert.Arithmetic.KMSCommutingNoGoAndMovingTwist (traceState waveAVGibbs waveAVRegState waveAVRegObs)
open UniversalRelativityCert.Physics.NObserverCauchyBlaschkeCovolume (szegoMatrix szegoNormMatrix mobiusPhi faceHol)
open UniversalRelativityCert.Physics.SMRunningAndSUNTwoLoopAF (cA cF b0 b1)
open UniversalRelativityCert.Frontiers.YangMills.GrowingRankAllPlacesMirrorCovolumeGap
/-- **Proved:** Re-exports `growing_rank_all_places_mirror_covolume_gap_headline` unconditionally.
**Intuition:** Establishes the all-coupling (`∀ β > 0`) growing-rank mirror-resonator mass-gap
floor, non-abelian rank-growth and spreading linkage, and four sharp negative controls. -/
@[unconditional]
theorem frontier_ym_growing_rank_all_places_mirror_covolume_gap :
    (∀ (N : ℕ) (hN : 2 ≤ N) (beta : ℝ) (hbeta : 0 < beta) (m : ℕ) (hm : 1 ≤ m),
      let T := canonicalAllPlacesTower N hN beta hbeta m hm
      T.N = N ∧ T.beta = beta ∧ T.m = m ∧
      T.errBound ≤ T.budget / (T.m : ℝ) ∧
      0 < (szegoNormMatrix T.obs).det.re ∧
      0 < towerMassGap T) ∧
    (∀ (T : AllPlacesYangMillsGapTower),
      T.c_m / (T.budget + T.c_m) ≤ Real.log (1 + T.c_m / T.budget) ∧
      Real.log (1 + T.c_m / T.budget) ≤ towerMassGap T ∧
      0 < towerMassGap T) ∧
    (∀ (lam1 lam0 c budget : ℕ → ℝ) (c0 : ℝ),
      0 < c0 →
      (∀ k, 0 < lam1 k) → (∀ k, 0 < lam0 k) →
      (∀ k, 0 < c k) → (∀ k, 0 < budget k) →
      (∀ k, lam1 k / lam0 k ≤ budget k / (budget k + c k)) →
      (∀ k, c0 * budget k ≤ c k) →
      (∀ k, c0 / (1 + c0) ≤ Real.log (1 + c0) ∧
        Real.log (1 + c0) ≤ -Real.log (lam1 k / lam0 k) ∧
        0 < -Real.log (lam1 k / lam0 k)) ∧
      (∀ m_inf : ℝ,
        Tendsto (fun k : ℕ => -Real.log (lam1 k / lam0 k)) atTop (nhds m_inf) →
        Real.log (1 + c0) ≤ m_inf ∧ 0 < m_inf)) ∧
    ((∀ N : ℕ, 2 ≤ N →
        cA N / cF N = 2 * (N : ℚ) ^ 2 / ((N : ℚ) ^ 2 - 1) ∧
        2 < cA N / cF N ∧ 0 < b0 N 0 ∧ 0 < b1 N 0) ∧
      (∀ r q : ℕ, 2 ≤ r → 2 ≤ q →
        0 < kirillovDim r q ∧ kirillovDim r q < kirillovDim (r + 1) q) ∧
      (∀ {n : ℕ} (a : Fin n → ℂ) (w : ℂ), (∀ i, ‖a i‖ < 1) → ‖w‖ < 1 →
        (szegoNormMatrix (mobiusPhi w ∘ a)).det = (szegoNormMatrix a).det) ∧
      (∀ {G : Type*} [Group G] {n : ℕ} (B : Fin n → Fin n → G),
        (∀ a b, B b a = (B a b)⁻¹) → ∀ i j k l : Fin n,
        faceHol B i j k * (B i j * faceHol B j l k * (B i j)⁻¹) *
          faceHol B i l j * faceHol B i k l = 1) ∧
      (∀ (m : ℕ) (B : ℝ), 1 ≤ m → 0 < B → B < m →
        1 - Real.exp (-B) < 1 - (1 - B / m) ^ m ∧ 1 - (1 - B / m) ^ m ≤ B)) ∧
    ((∀ (β : ℝ) (a : Matrix (Fin 3) (Fin 3) ℂ),
        traceState (waveAVGibbs β ⊗ₖ waveAVRegState)
          ((a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ waveAVRegObs)) -
        traceState (waveAVGibbs β ⊗ₖ waveAVRegState)
          (a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        traceState (waveAVGibbs β ⊗ₖ waveAVRegState)
          ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ waveAVRegObs) = 0) ∧
      Tendsto (fun k : ℕ => Real.log (1 + 1 / ((k : ℝ) + 1))) atTop (nhds 0) ∧
      (∀ w : ℝ, (gram2x2 w).det = 1 - w ^ 2 ∧ (1 < |w| → (gram2x2 w).det < 0)) ∧
      (szegoMatrix ![⟨6 / 5, 1 / 5⟩]).det.re < 0 ∧
      (∀ p : ℕ, p.Prime → 5 < p → 240 ∣ (p ^ 4 - 1)) ∧
      (∀ p ℓ : ℕ, p.Prime → 5 < p → ℓ ∈ ({2, 3, 5} : Finset ℕ) →
        (H1R ((p : ZMod ℓ) ^ 2)).det = 0) ∧
      (let q2 : ℚˣ := natToRatUnit (by norm_num : (2 : ℕ) ≠ 0)
       archLogNorm q2⁻¹ < -∑ p ∈ (({2} : Finset ℕ).erase 2), padicLogNorm p q2⁻¹)) :=
  UniversalRelativityCert.Frontiers.YangMills.GrowingRankAllPlacesMirrorCovolumeGap.growing_rank_all_places_mirror_covolume_gap_headline
end

section
open UniversalRelativityCert.Frontiers.GRH.UnitaryBallSeesawChainAndMultiPlaceCMBridge
open UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy (padicLogNorm)
open UniversalRelativityCert.Physics.NObserverCauchyBlaschkeCovolume (szegoNormMatrix)
/-- **Proved:** Re-exports `grh_unitary_ball_seesaw_chain_and_cm_bridge_master` unconditionally.
**Intuition:** Establishes `U(1, m)`-invariant `n`-observer Bergman–Szegő determinants on `𝔹^m`,
unitary `U(1)`-twist seesaw self-chaining vs. orthogonal rigidity and the `m = 8` Leech threshold,
growing-`f` CM place splitting, and the `UnitaryCMBridgeData` link to `AllPlacesAutomorphicTower`. -/
@[unconditional]
theorem frontier_grh_unitary_ball_seesaw_chain_and_cm_bridge :
    (∀ {m n : ℕ} {g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (_hg : IsUnitary1m g)
        (a : Fin n → Fin m → ℂ), (∀ i, InComplexBall (a i)) →
      (bergmanNormMat (fun i => ballAct g (a i))).det = (bergmanNormMat a).det) ∧
    (∀ {m n : ℕ} (a : Fin n → ℂ), (∀ i, ‖a i‖ < 1) →
      bergmanNormMat (fun i => embed1m m (a i)) = szegoNormMatrix a) ∧
    (IsUnitary1m unitary21Witness ∧
      (bergmanNormMat (fun i => ballAct unitary21Witness (witnessBallObs i))).det = (1 / 2 : ℂ) ∧
      (∀ m : ℕ, ¬ InComplexBall (outsideBallPt m) ∧
        (hermForm1m (liftBall (outsideBallPt m)) (liftBall (outsideBallPt m))).re = -3)) ∧
    (∀ {k r m : ℕ} {u : Matrix (Fin k) (Fin k) ℂ} {v : Matrix (Fin r) (Fin r) ℂ},
      IsUnitary u → IsUnitary v → ∀ (θ : ℂ), ‖θ‖ = 1 → ∀ (θs : Fin m → ℂ), (∀ j, ‖θs j‖ = 1) →
      ∀ (X Y : Matrix (Fin k) (Fin r) ℂ),
        IsUnitary (θ • u) ∧
        ((unitarySeesawAct u v X)ᴴ * (unitarySeesawAct u v Y)).trace = (Xᴴ * Y).trace ∧
        IsUnitary ((∏ j : Fin m, θs j) • u)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {g : Matrix (Fin n) (Fin n) ℝ}, IsOrthogonal g →
      (∀ c : ℝ, IsOrthogonal (c • g) → c = 1 ∨ c = -1) ∧
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))ᵀ * (Complex.I • 1) = -1) ∧
    (∀ {V : Type*} [Zero V] [SMul ℕ V] (Q : V → ℕ),
      (∀ y : V, Q (2 • y) = 4 * Q y) → (∀ y : V, y ≠ 0 → 2 ≤ Q y) →
      (∀ x : V, Q x ≤ 7 → ¬ ∃ y : V, y ≠ 0 ∧ x = 2 • y) ∧
      ((∃ y : V, y ≠ 0 ∧ Q y = 2) → ∃ x : V, Q x = 8 ∧ ∃ y : V, y ≠ 0 ∧ x = 2 • y)) ∧
    (¬ ∃ thick : Finset (Fin 1), 0 < thick.card ∧ thick.card < 1) ∧
    (∀ M : ℕ, ∃ p : ℕ, p.Prime ∧ M < Nat.totient p / 2) ∧
    (∀ B : UnitaryCMBridgeData,
      (bergmanNormMat (fun i => ballAct B.g (B.a i))).det = (bergmanNormMat B.a).det ∧
      ((∑ i ∈ B.thick, Real.log (B.σ i)) + (∑ i ∈ Finset.univ \ B.thick, Real.log (B.σ i)) +
        ∑ p ∈ B.S, padicLogNorm p B.N = 0) ∧
      B.toTower.m * B.toTower.remainder ≤ B.toTower.logB ^ 2 * B.toTower.budget ∧
      B.toTower.remainder ≤ B.toTower.logB ^ 2 * B.toTower.budget / B.toTower.m) ∧
    (witnessUnitaryCMBridge.toTower.m * witnessUnitaryCMBridge.toTower.remainder = 200000 ∧
      witnessUnitaryCMBridge.toTower.logB ^ 2 * witnessUnitaryCMBridge.toTower.budget = 5000000) :=
  UniversalRelativityCert.Frontiers.GRH.UnitaryBallSeesawChainAndMultiPlaceCMBridge.grh_unitary_ball_seesaw_chain_and_cm_bridge_master
end

section
open UniversalRelativityCert.Frontiers.RomanEdgeRefinementAndClosedTransport

/-- **Proved:** The two signed closed transports have continuous Hilbert lifts whose
normalised inner products equal measured traces. Negative gluing fails a diagonal reflection
test at every circumference.
**Intuition:** A compatible continuum of closed records need not pass reflection positivity. -/
@[unconditional]
theorem frontier_roman_edge_and_closed_transport {T e : ℝ} (hT : 0 < T) (he : e^2 = 1) :
    (Continuous (closedAxis T e) ∧ closedAxis T e 0 = e • closedAxis T e T) ∧
    (∀ t r : ℝ, 0 ≤ t → t ≤ r → r ≤ T →
      let A := flow (r-t)
      let B := flow (T-(r-t)) * kernel e
      0 < Matrix.trace (A * B) ∧
      inner ℝ (closedAxis T e t) (closedAxis T e r) /
          inner ℝ (closedAxis T e t) (closedAxis T e t) =
        Matrix.trace (spin * A * spin * B) / Matrix.trace (A * B)) ∧
    (reflected T (-1) (T/4) (T/4) = 0 ∧
      reflected T (-1) (3*T/8) (3*T/8) < 0) :=
  ⟨seam_endpoints hT he, fun _ _ ht htr hr => closed_trace_realisation hT he ht htr hr,
    twisted_reflection_obstruction hT⟩
end

section
open UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation
open UniversalRelativityCert.FoundingObject.RealLeafDualityAndPrime2Link (realLeaf)

/-- **Proved:** A faithful phase model of the six Roman incidences with reversal and a
one-turn-shifted reversal exists exactly at level three. The marked two-excursion orbit
has normalised coordinates 3/2, 2 and 3 between its anchors. The residual winding has order d at level 3d.
**Intuition:** The three lines are recovered by the cubic lift of two distinct ends. -/
@[unconditional]
theorem frontier_two_leg_roman_level (d : ℕ+) :
    ((∃ P : Flag → ℂ, Function.Injective P ∧
      (∀ f, P (flip f) = (P f)⁻¹) ∧
      (∀ f, P (changeLine f) = (realLeaf 1).val d * (P f)⁻¹)) ↔ (d : ℕ) = 3) ∧
    (marked 5 = 3/2 ∧ marked (-5) = 2 ∧ marked (-3) = 3) ∧
    (∀ (q : State) (k : ℕ),
      (visit^[3*k] q).2.val (3*d) = q.2.val (3*d) ↔ (d : ℕ) ∣ k) :=
  ⟨exact_flag_level d, orbit_cross_ratios, fibre_period d⟩
end

section
open UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation
open UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer
open UniversalRelativityCert.Frontiers.RomanConductorAndReflection
open UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
  (mob propEq)
open UniversalRelativityCert.Physics.NObserverCauchyBlaschkeCovolume (szegoNormMatrix)
open scoped NNReal

/-- **Proved:** A double leg acts by the projective three-cycle on the measured frame.
On the finer sheets the complex character preserves the determinant while the real
projection collapses it beyond two sheets.
**Intuition:** The marked frame and the retained winding give different information. -/
@[unconditional]
theorem frontier_roman_frame_and_sheet_trace (f : Flag) (n : ℕ+) (q : State)
    {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    propEq (sheetChart f) (((frame f).1 : ℂ), ((frame f).2 : ℂ)) ∧
    propEq (mob !![0,1;-1,1] (frame f)) (frame (changeLine (flip f))) ∧
    0 < (szegoNormMatrix (observers n q r)).det.re ∧
    (2 < (n : ℕ) →
      (szegoNormMatrix (fun i : Fin n ↦ ((observers n q r i).re : ℂ))).det = 0) :=
  ⟨(frame_from_phases f).1, (frame_from_phases f).2.1, determinant_contrast n q hr hu⟩

/-- **Proved:** The order transfer is strongly continuous on square-summable measured
characters and has sharp norm 2^(-t) on the vacuum complement.
**Intuition:** A transfer chosen by return order can stay gapped on the completed tower. -/
@[unconditional]
theorem frontier_roman_completed_order_gap (q : State) (t : ℝ≥0) :
    (∀ x : Space q, Continuous (fun u : ℝ≥0 ↦ evolve q u x)) ∧
    (∀ x : Space q, x (vac q) = 0 → ‖evolve q t x‖ ≤ rate t 2 * ‖x‖) ∧
    ∃ x : Space q, x (vac q) = 0 ∧ ‖x‖ = 1 ∧ ‖evolve q t x‖ = rate t 2 :=
  ⟨strong_continuity q, completed_gap q t⟩
end

section
open UniversalRelativityCert.Frontiers.RomanHexagonMidpointGrid
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor (phi)
open UniversalRelativityCert.FoundingObject.RealLeafDualityAndPrime2Link (realLeaf)

/-- **Proved:** Exchanging the trefoil return roles centres all six marks precisely
at square mesh orders congruent to six modulo twelve. Each column has one centre
per transverse defect. A golden side in the equal-unit one-turn family selects five.
**Intuition:** The mesh resolution and the angle of the underlying grid have different selection
tests. -/
@[unconditional]
theorem frontier_roman_midpoints_and_fifth_return (N : ℕ) (d : ℕ+) (hd : 2 ≤ (d : ℕ)) :
    ((∀ f, centre N N 1 1 (exchange (knot f))) ↔ N % 12 = 6) ∧
    (∀ i k : Fin 6, ∃! j, defect i j = transverse k) ∧
    (‖1 + (realLeaf 1).val d‖ = phi ↔ (d : ℕ) = 5) :=
  ⟨(sheared_centre_iff N).1, all_centres.2.2.1, (fifth_return_iff d hd).2.2⟩
end

section
open UniversalRelativityCert.Frontiers.PenroseWallClearance
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor (phi)

/-- **Proved:** The golden coefficient alone preserves the paired offset in
the ordered family. The unit shift is regular. At every regular integral shift
the inflation step stays regular. Any continuous change of a normal coordinate
meets a finite class-one edge, even between arbitrary shifts.
**Intuition:** Discrete transport and continuous motion give different tests
of whether the cut can stay away from the boundary. -/
@[unconditional]
theorem frontier_penrose_return_and_edge_hit (a : ℝ) (ha : -1 ≤ 2*a) :
    ((∀ n : Lift, 5 ∣ total n → |pair a (step n)| = |pair a n|) ↔ a = phi-1) ∧
    regular ![1,0,0,0,0] ∧
    (∀ h : Lift, regular h → regular (step h)) ∧
      ∀ (i : Fin 5) (f g : ℝ → ℝ), ContinuousOn f (Set.Icc 0 1) →
        f 0 ≠ f 1 →
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ n : Lift, total n = 1 ∧
          normal i n - f t = -phi ∧ tangent i n - g t ∈ Set.Icc (-1/2 : ℝ) (1/2) :=
  ⟨conserved_iff a ha, (shift_iff _).mpr (by decide),
    fun h hh ↦ (interior_hit h hh).1, moving_cut_hit⟩
end

section
open UniversalRelativityCert.Frontiers.PenroseWallClearance (Lift regular total)
open UniversalRelativityCert.Frontiers.PenroseFixedCutWalk
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor (phi)

/-- **Proved:** On the marked antisymmetric family, unbounded tracking at a
regular integral shift selects the reciprocal golden speed. The floor walk
has accepted tick samples, unbounded physical projection and no integral period
of the second relative displacement increments.
**Intuition:** The golden walk can propagate while leaving the window shift fixed. -/
@[unconditional]
theorem frontier_penrose_fixed_cut_walk (h : Lift) (hh : regular h) (a : ℝ) :
    (persists h a ↔ a = phi-1) ∧
    (∀ k : ℕ, accepted h (tile h k) ∧ 2*(k:ℝ) ≤ forward (tile h k) - forward (tile h 0)) ∧
    ∀ q : ℕ, 0 < q → ∀ b : ℤ, ¬ ∀ k : ℕ, displacement h (k+q) 2 = displacement h k 2 + b := by
  refine ⟨persists_iff hh a, fun k ↦ ⟨(open_tile h k ?_).1, physical_escape h k⟩, no_period h⟩
  simpa using tick_free hh (k : ℤ)

/-- **Proved:** Resolving the cells between ticks reveals exactly one additional
window class on the centred mirror walk, for every regular integral shift.
**Intuition:** Integer sampling can erase an entire class of intermediate vertices. -/
@[unconditional]
theorem frontier_penrose_sampling (h : Lift) (hh : regular h) :
    let c := total h % 5
    let s : ℤ := if c ≤ 2 then 1 else -1
    (∀ j : ℤ, (∃ t : ℝ, (∀ i, ¬ event h t i) ∧ total (tile h t) = j) ↔
      j = c ∨ j = c+s ∨ j = c+2*s) ∧
    (∀ j : ℤ, (∃ k : ℤ, total (tile h k) = j) ↔ j = c ∨ j = c+s) :=
  three_classes hh
end

section
open UniversalRelativityCert.Frontiers.PenroseFrontierSampling
open UniversalRelativityCert.Frontiers.PenroseWallClearance (Lift regular)
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy (ka70)
open UniversalRelativityCert.Arithmetic.PadicInfinityMonodromySelmerAndFitTwists (selmerSubmodule)

/-- **Proved:** The order detector survives refinement in the 70k tower and
distinguishes two lifts in the same residue class. Every successful binary
detector respecting the generators must separate some half-level pair.
**Intuition:** A window label alone loses required arithmetic incidence. -/
@[unconditional]
theorem frontier_hodge_paired_lifts {k : ℕ} (hk : 1 ≤ k) :
    (∀ w, descends (70*k) w → (∑ i : Fin 6, w (ka70 k i % (70*k))) ≠ 0 →
      ∃ r : ℕ, 0 < r ∧ r < 35 ∧ w (k*r) ≠ w (k*(r+35))) ∧
    descends (70*k) (coverBit (70*k)) ∧
    (∑ i : Fin 6, coverBit (70*k) (ka70 k i % (70*k))) = 1 ∧
    (∀ M m j : ℕ, 0 < m → coverBit (M*m) (m*j) = coverBit M j) ∧
    coverBit (70*k) (k*20) = 1 ∧ coverBit (70*k) (k*55) = 0 :=
  ⟨fun _ hw hd ↦ split_required hk hw hd, coherent_detector hk⟩

/-- **Proved:** For class-indexed local conditions the omitted restriction
contributes its image rank. A decreasing tower of tests on a fixed finite
global source reaches its infinite intersection at finite depth.
**Intuition:** Growing rank needs an additional operation on the source. -/
@[unconditional]
theorem frontier_bsd_sampling_limit {K X V : Type*} [Field K] [AddCommGroup X]
    [Module K X] [FiniteDimensional K X] [AddCommGroup V] [Module K V]
    {h : Lift} (hh : regular h) (L : ℤ → Submodule K V) (φ : X →ₗ[K] V) :
    Module.finrank K (selmerSubmodule φ (tests (ticks h) L)) =
      Module.finrank K (selmerSubmodule φ (tests (cells h) L)) +
      Module.finrank K (LinearMap.range (residualMap φ (tests (ticks h) L) (L (missed h)))) ∧
    ∀ U : ℕ → Submodule K V, Antitone U →
      ∃ n : ℕ, ∀ m ≥ n, selmerSubmodule φ (U m) = selmerSubmodule φ (⨅ i, U i) := by
  rw [full_tests hh]
  exact ⟨restriction_rank φ _ _, fixed_source_limit φ⟩

/-- **Proved:** Local loss bounds at the same intermediate state and a lower
observation bound imply a reflected rate floor at calibrated time steps.
**Intuition:** The two steps can use different observations and need not commute. -/
@[unconditional]
theorem frontier_ym_complementary_rate {E : Type*} [NormedAddCommGroup E]
    (A B : E → E) (D : ℤ → E → ℝ) {a κ ρ τ m : ℝ}
    (ha : 0 < a) (hk : 0 < κ) (hρ : 0 < ρ) (hτ : 0 < τ) (hm : 0 < m)
    (hcal : m*τ ≤ a*κ) (hsmall : m*τ ≤ 1)
    (hobs : ∀ x, κ * ‖A x‖^2 ≤ allEnergy D (A x))
    (hA : ∀ x, a * seen (offset 1) D (A x) ≤ ‖x‖^2 - ‖A x‖^2)
    (hB : ∀ y, a * seen (offset 4) D y ≤ ‖y‖^2 - ‖B y‖^2)
    (hpos : ∀ y, 0 ≤ seen (offset 4) D y)
    (x : E) (hx : x ≠ 0) (hr : ρ*‖x‖^2 = ‖B (A x)‖^2) :
    Real.log (1+a*κ) ≤ -Real.log ρ ∧ 0 < m/2 ∧ m/2 ≤ -Real.log ρ / τ :=
  reflected_rate ha hk hρ hτ hm hcal hsmall hx hr
    (two_step_bound A B D ha hk hobs hA hB hpos x)
end

section
open UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy

/-- **Proved:** A signed infinite honeycomb has a form bound and a strict
squared-norm contraction. Arbitrarily wide flat strips destroy the form bound.
**Intuition:** This is a fixed-background test of the infinite-volume step.
A dynamical gauge field requires a separate estimate. -/
@[unconditional]
theorem frontier_ym_infinite_honeycomb (u v : FieldSpace) :
    ‖u‖^2 + ‖v‖^2 ≤ 6 * energy (horizontal 1) (vertical 1 stripe) u v ∧
    ‖update (horizontal 1) (vertical 1 stripe) u v‖^2 +
    ‖update (horizontal (-1)) (vertical (-1) stripe) v u‖^2 ≤
      35/36 * (‖u‖^2 + ‖v‖^2) ∧
    ∀ b : ℤ → Bool, (∀ n : ℕ, ∃ p : ℤ, ∀ i, p ≤ i → i < p+n → b i = false) →
      ∀ c : ℝ, 0 < c →
        ∃ x : FieldSpace, energy (horizontal 1) (vertical 1 b) x x < c * (‖x‖^2 + ‖x‖^2) :=
  ⟨infinite_gap u v, transfer_bound u v, fun b hb _ hc ↦ no_gap b hb hc⟩
end

section
open UniversalRelativityCert.Frontiers.InfiniteSheetLimits hiding select
open UniversalRelativityCert.Frontiers.InfiniteSheetLimits renaming select → sheetSelect
open UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation (State)
open UniversalRelativityCert.Frontiers.RomanConductorAndReflection (Space Labels evolve)
open scoped NNReal

/-- **Proved:** Every finite set of character readings has an exact period.
A single square-summable selected state distinguishes all nonnegative ticks
and nevertheless returns in norm along factorial times.
**Intuition:** Arbitrarily fine phase resolution removes exact collisions while
retaining arbitrarily close returns. -/
@[unconditional]
theorem frontier_infinite_winding (q : State) :
    (∀ F : Finset (Labels q),
      ∃ m : ℕ, 0 < m ∧ ∀ x : Space q, ∀ k, ∀ z ∈ F, tick x (k+m) z = tick x k z) ∧
    ∃ x : Space q, sheetSelect q x = x ∧ Function.Injective (tick x) ∧
      Tendsto (fun n : ℕ ↦ tick x n.factorial) atTop (𝓝 x) := by
  obtain ⟨x,hx,hi⟩ := faithful_ticks q
  exact ⟨finite_period, x,hx,hi,factorial_return x⟩

/-- **Proved:** The selected character projection commutes with transfer, while
no unit population of the whole selected set exists in the Hilbert space.
**Intuition:** The binary character test survives as a support rule. -/
@[unconditional]
theorem frontier_sheet_projection (q : State) (x : Space q) (t : ℝ≥0) :
    sheetSelect q (sheetSelect q x) = sheetSelect q x ∧
    sheetSelect q (evolve q t x) = evolve q t (sheetSelect q x) ∧
    ¬ ∃ y : Space q, ∀ z, active z → ‖y z‖ = 1 :=
  ⟨(projection x t).1, (projection x t).2.2, no_unit_population q⟩

/-- **Proved:** A common nonzero solution of nested linear tests is equivalent
to nonzero solutions at every level in one finite-dimensional subspace.
**Intuition:** This tests persistence without a finite-dimensional ambient space. -/
@[unconditional]
theorem frontier_persistent_source {K X V : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup V] [Module K V] (φ : X →ₗ[K] V)
    (L : ℕ → Submodule K V) (hl : Antitone L) :
    (∃ x : X, x ≠ 0 ∧ φ x ∈ ⨅ i, L i) ↔
    ∃ W : Submodule K X, FiniteDimensional K W ∧
      ∀ n, ∃ x : W, x ≠ 0 ∧ φ x ∈ L n := persistent_space_iff φ L hl

/-- **Proved:** On the signed honeycomb stack the bond form loses its gap
under reciprocal conductor weighting. Composing the two transfers contracts
squared norms by at most 35/36 for all nonnegative times.
**Intuition:** Placing the coefficient in the evolution changes the limit. -/
@[unconditional]
theorem frontier_sheet_transfer (q : State) (t : ℝ≥0) (u v : Stack q) :
    ¬ Gapped (inverseDegree (q := q)) ∧
    Summable (after t u v) ∧
    (∑' z, after t u v z) ≤ 35/36 * (‖u‖^2 + ‖v‖^2) :=
  ⟨(cutoff_contrast q).2.2.2, product_bound t u v⟩
end

section
open UniversalRelativityCert.Frontiers.TriadicModularRefinement
open UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation (State)
open UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer (read)
open UniversalRelativityCert.Frontiers.RomanHexagonMidpointGrid (edge knot)
open UniversalRelativityCert.Frontiers.RomanConductorAndReflection (Space)
open UniversalRelativityCert.Frontiers.InfiniteSheetLimits (tick)
open UniversalRelativityCert.Frontiers.InfiniteSheetLimits renaming select → sheetSelect

/-- **Proved:** The two modular phases together with an independently available
hexagonal turn address every pair of measured phases. Parent and digit data
recover the entire fine lattice.
**Intuition:** The turn is an explicit geometric input to this refinement test. -/
@[unconditional]
theorem frontier_modular_pair (q : State) (n : ℕ+) (i j : ℕ) :
    ((pairPhase n)^j)⁻¹ * (turnPhase (pairPhase n))^(i+j) = (read n q i, read n q j) ∧
    Function.Bijective (fun y : (ℤ × ℤ) × (Fin 3 × Fin 3) ↦ child y.1 y.2) :=
  ⟨(phase_address q n i j).2, refinement.1⟩

/-- **Proved:** The ternary tower from 210 preserves the edge and 70-cover
conditions. Its selected characters carry a faithful recurrent winding observer.
**Intuition:** Increasing the depth at one prime can already separate all ticks. -/
@[unconditional]
theorem frontier_ternary_tower (q : State) :
    (∀ j : ℕ, (∀ f, edge (210 * 3^j) (knot f)) ∧ 70 ∣ 210 * 3^j) ∧
    ∃ x : Space q, sheetSelect q x = x ∧ Function.Injective (tick x) ∧
      (∀ z, z ∉ Set.range (channel q) → x z = 0) ∧
      Tendsto (fun n : ℕ ↦ tick x n.factorial) atTop (𝓝 x) :=
  ⟨mesh_tower,ternary_observer q⟩
end

section
open UniversalRelativityCert.Frontiers.MobiusTriplePairings
open UniversalRelativityCert.Frontiers.TriadicModularRefinement (Cell)

/-- **Proved:** In the measured harmonic frame four of six matchings admit a
simultaneous projective exchange. Each pair lies in one or two such matchings.
**Intuition:** The half-turn distinguishes three pairs without a knot diagram. -/
@[unconditional]
theorem frontier_mobius_matchings (m : Match) (i j : Fin 3) :
    ((∃ M, swaps M m) ↔ m.2 = false ∨ m = (0,true)) ∧
    (∃ M, swaps M (j-i,false)) ∧
    ((∃ a : Match, a ≠ (j-i,false) ∧ assign a i = j ∧ ∃ M, swaps M a) ↔ j = -i) :=
  ⟨exchange_iff m,pair_test i j⟩

/-- **Proved:** The simultaneous return and all four exchanges together reach
exactly the pairs with the same harmonic status.
**Intuition:** Connecting the two orbits would require another operation. -/
@[unconditional]
theorem frontier_pair_reachability (p r : Fin 3 × Fin 3) :
    Reach p r ↔ (harmonic p ↔ harmonic r) := reach_iff p r

/-- **Proved:** In the specified integral frame any two exchange steps give
the lattice of multiples of three. The nine cross-pairs have affine coordinates
in which the simultaneous return advances both entries by one.
**Intuition:** The two sets of nine have different actions on their origins. -/
@[unconditional]
theorem frontier_affine_pairing (k l : LiftIndex) (p : ℤ × ℤ) :
    ((∃ x, step k x = p) ↔ 3 ∣ p.1 + p.2) ∧
    ((∃ x, step k (step l x) = p) ↔ 3 ∣ p.1 ∧ 3 ∣ p.2) ∧
    Function.Bijective coordinates ∧
    (∀ x, coordinates (pairReturn x) = coordinates x + ((1,1) : Cell)) :=
  ⟨(lattice_chain k l p).1,(lattice_chain k l p).2,affine_transport.1,affine_transport.2.1⟩
end

section
open UniversalRelativityCert.Frontiers.GenusTwoHarmonicDescent
open UniversalRelativityCert.Frontiers.GenusTwoTraceAndTransport
open UniversalRelativityCert.Frontiers.HarmonicPeriodsAndSheetEnergy
open UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy (energy)

/-- **Proved:** The quintic character sum over any good finite field has both
the split formula and the nonsquare cancellation law.
**Intuition:** Local traces can be checked at every extension degree. -/
@[unconditional]
theorem frontier_harmonic_traces {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) :
    (∀ a : K, a^2 = -3 → traceSum (quintic (K := K)) =
      traceSum (cubic a) + traceSum (cubic (-a))) ∧
    ((¬ IsSquare (-1 : K) ∨ ¬ IsSquare (-3 : K)) → traceSum (quintic (K := K)) = 0) :=
  ⟨fun _ ha ↦ split_trace ha h₂ h₃,vanishing h₃⟩

/-- **Proved:** Two unit orbits exhaust the odd residues. Under the stated
duplication and reality identities their central expression cannot vanish.
**Intuition:** Identifying this expression with a Hecke value uses CM theory. -/
@[unconditional]
theorem frontier_harmonic_period (e t s r b sign : ℝ)
    (ht : (t-e)^2 = 3*e^2) (hs : (s-e)^2 = 3*e^2) (hd : t ≠ s)
    (hr : 4*r^2 = 2*t+e) (hb : -4*b^2 = 2*s+e) (hsg : sign^2 = 1) :
    (∀ x y : ZMod 4, (x^2+x*y+y^2)^2 = 1 ↔
      ∃! p : Bool × Fin 6, residue p.1 p.2 = (x,y)) ∧
    0 < (r/4)^2 + (sign*b/4)^2 :=
  ⟨ray_classes.1,(quarter_periods e t s r b sign ht hs hd hr hb hsg).1⟩

/-- **Proved:** Axis and graph evaluations separate the Hermitian entries
in every finite dimension when the graph multiplier is nonreal.
**Intuition:** Algebraic realisation uses the CM endomorphism of the cubic. -/
@[unconditional]
theorem frontier_harmonic_graphs {n : ℕ} (ω : ℂ) (hi : ω.im ≠ 0) (D : Fin n → ℝ)
    (B : Fin n → Fin n → ℂ) (hd : ∀ i, D i = 0)
    (hb : ∀ i j, i < j → D i + D j + 2*(B i j).re = 0)
    (hc : ∀ i j, i < j → D i + D j + 2*(ω * B i j).re = 0) :
    ∀ i j, i < j → B i j = 0 := all_pairs ω hi D B hd hb hc

/-- **Proved:** The sheet action has a positive lower bound. Two simultaneous
copies acquire a zero mode but retain control of distance to the fixed line.
**Intuition:** The choice of invariant sector matters before taking limits. -/
@[unconditional]
theorem frontier_harmonic_gap (u v : Modes) (x y : Tensor) :
    ‖u‖^2 + ‖v‖^2 ≤ 11 * energy left right u v ∧
    (∃ p : Tensor, p ≠ 0 ∧ energy L R p p = 0) ∧
    ∃ z : ℂ, dist y ((z,0),(0,-z)) ^ 2 ≤ 2 * energy L R x y :=
  ⟨sheet_gap u v,doubled_obstruction,doubled_bound x y⟩
end

section
open UniversalRelativityCert.Frontiers.MinimumRefinementAndPrimeWeight
open UniversalRelativityCert.Frontiers.SobolevPrimeWeightingAndWeilSquare (weilPrimeWeight)
open UniversalRelativityCert.Frontiers.YangMills.DisjointSheetEnergy

/-- **Proved:** The least block length recovers the measured Weil coefficient
in the limit at each prime power for each specified discount exponent.
**Intuition:** Taking long blocks removes the one-digit rounding loss. -/
@[unconditional]
theorem frontier_refinement_weight {d p m : ℕ} (hd : 1 < d)
    (hp : p.Prime) (hm : 1 ≤ m) (s : ℝ) :
    (∀ k j, Nonempty ((Fin k → Fin p) ↪ (Fin j → Fin d)) ↔ Nat.clog d (p^k) ≤ j) ∧
    Tendsto (fun k ↦ cost d p k * Real.exp (-s * cost d (p^m) k))
      atTop (𝓝 (weilPrimeWeight p m s)) :=
  ⟨minimum hd p,prime_weight hd hp hm s⟩

/-- **Proved:** The square-summable bond estimate holds on all outward
ternary words for arbitrary norm-preserving links.
**Intuition:** In this model distinct parent histories never merge. -/
@[unconditional]
theorem frontier_disjoint_energy {E : Type*} [NormedAddCommGroup E]
    (U : List (Fin 3) × Fin 3 → E → E) (hu : ∀ p x, ‖U p x‖ = ‖x‖)
    (f : List (Fin 3) → E) (hf : Summable fun x ↦ ‖f x‖^2) :
    Summable (bond child U f) ∧ 0 < (Real.sqrt 3 - 1)^2 ∧
    (Real.sqrt 3 - 1)^2 * (∑' x, ‖f x‖^2) ≤ ∑' p, bond child U f p :=
  ternary _ (histories (by decide : 2 ≤ 3)).1 U hu f hf
end

section
open UniversalRelativityCert.Frontiers.ProjectiveFrameAndSchwarzian
open UniversalRelativityCert.Frontiers.RadialFrameAndSchwarzschild
open UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer (half change)
open UniversalRelativityCert.Physics.IsotropicEinsteinLichnerowiczBlaschkeAnd3DHarmonic

/-- **Proved:** At regular points with nonzero derivatives the chain rule
multiplies dilations, transports skew with one power and the Schwarzian with two.
**Intuition:** The Schwarzian is unchanged by projective postcomposition. -/
@[unconditional]
theorem frontier_projective_transport {f g : ℝ → ℝ} {x : ℝ} (hf : Regular f x) (hg : Regular g (f x))
    (ha : deriv f x ≠ 0) (hb : deriv g (f x) ≠ 0) :
    deriv (g ∘ f) x = deriv g (f x) * deriv f x ∧
    skew (g ∘ f) x = skew f x + deriv f x * skew g (f x) ∧
    schwarzian (g ∘ f) x = schwarzian f x + deriv f x ^ 2 * schwarzian g (f x) :=
  transport hf hg ha hb

/-- **Proved:** The actual half-turn matrix gives readings (2,3,2) and
(0,1/3,-2/3) in this chart. Composition has unit dilation and zero skew.
**Intuition:** The skew on the second leg must be transported first. -/
@[unconditional]
theorem frontier_harmonic_return :
    half = change 2 (-1) (-2) ∧
    reading harmonic 0 = (2,3,2) ∧ reading harmonic 2 = (0,1/3,-2/3) ∧
    reading (harmonic ∘ harmonic) 0 = (0,1,0) ∧
    skew harmonic 0 + skew harmonic 2 ≠ 0 :=
  harmonic_return

/-- **Proved:** For two normalised harmonic legs a single regular radial
Einstein test fixes their relative sign. The actual derivative jets give
the existing Schwarzschild metric at every regular radius, with all diagonal
Ricci components computed from the Christoffel symbols equal to zero.
**Intuition:** The sign is a compatibility condition across the whole radial family. -/
@[unconditional]
theorem frontier_radial_test {ψ χ : ℝ → ℝ} (hψ : Harmonic ψ) (hχ : Harmonic χ)
    {R : ℝ} (hr : 0 < R) (hP : ψ R ≠ 0) (hC : χ R ≠ 0)
    (hv : einsteinRR (metric ψ χ R) = 0) :
    ∃ m : ℝ, VacuumFamily ψ χ m :=
  one_radius hψ hχ hr hP hC hv

/-- **Proved:** If the two legs differ at any positive radius, the matching
of squared lapse at the ends determines a unique positive mass for this pair.
**Intuition:** The reversal follows from the distinction and its end behaviour. -/
@[unconditional]
theorem frontier_distinct_ends {ψ χ : ℝ → ℝ} (hψ : Harmonic ψ) (hχ : Harmonic χ)
    (hp : ∀ r : ℝ, 0 < r → 0 < ψ r)
    (hend : Tendsto (fun r ↦ (χ r/ψ r)^2) (𝓝[>] 0) (𝓝 1))
    (hd : ∃ r : ℝ, 0 < r ∧ χ r ≠ ψ r) :
    ∃! m : ℝ, 0 < m ∧ VacuumFamily ψ χ m ∧
      Tendsto (fun r ↦ χ r/ψ r) (𝓝[>] 0) (𝓝 (-1)) :=
  distinct_ends hψ hχ hp hend hd

/-- **Proved:** The lapse Schwarzian vanishes while the native Kretschmann
scalar is strictly positive. Replacing the spatial factor by the inverse
lapse square preserves the clock but violates the radial vacuum equation.
**Intuition:** Clock flatness alone cannot test spacetime curvature. -/
@[unconditional]
theorem frontier_clock_curvature {m R : ℝ} (hm : m ≠ 0) (hr : 0 < R)
    (hp : 2*R+m ≠ 0) (hn : 2*R-m ≠ 0) :
    let j := reading (lapseIso m) R
    schwarzian (lapseIso m) R = 0 ∧
    kretschmann4D (isoSchwarzMetric m R) = 3/4*(1+j.1)^6*j.2.1^2*j.2.2^2 ∧
    0 < kretschmann4D (isoSchwarzMetric m R) ∧
    (naiveIsoMetric m R).A = (isoSchwarzMetric m R).A ∧
    einsteinRR (naiveIsoMetric m R) < 0 :=
  curvature hm hr hp hn

end

section
open UniversalRelativityCert.Frontiers.PairedHarmonicChargeAndBinding
open UniversalRelativityCert.Physics.BrillLindquistBindingAndD3D4GreenIsotropy
  (conformalScalarCurv3 gradSq3 lap3 mADM mBare bindingEnergy)

/-- **Proved:** The scalar curvature computed by the three-dimensional
Christoffel contraction equals twice the squared metric norm of the field.
The coordinate divergence of the flux density vanishes. Swapping the factors
fixes the metric product and negates the flux.
**Intuition:** One symmetric observation misses the signed comparison. -/
@[unconditional]
theorem frontier_charge_constraints {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (a b : Vec) (A B : Hess) (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (ha : lap3 A = 0) (hb : lap3 B = 0) :
    conformalScalarCurv3 2 (u*v) (productGrad u v a b) (productHess u v a b A B) =
      2 * gradSq3 (flux u v a b) / (u*v)^4 ∧
    fluxDiv u v a b A B = 0 ∧ v*u = u*v ∧ flux v u b a = -flux u v a b :=
  UniversalRelativityCert.Frontiers.PairedHarmonicChargeAndBinding.constraints hu hv a b A B hA hB ha hb

/-- **Proved:** For fixed positive factor values, any field density of the
form α du + β dv that satisfies the scalar constraint for every pair of
affine gradients is the alternating flux up to a common sign.
**Intuition:** Equal fractional changes and a one-factor change suffice
to measure the kernel and the normalisation. -/
@[unconditional]
theorem frontier_charge_flux_rigidity {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (α β : ℝ)
    (h : ∀ a b : Vec,
      conformalScalarCurv3 2 (u*v) (productGrad u v a b) (productHess u v a b 0 0) =
        2 * gradSq3 (fun i ↦ α*a i + β*b i) / (u*v)^4) :
    (α = v ∧ β = -u) ∨ (α = -v ∧ β = u) :=
  UniversalRelativityCert.Frontiers.PairedHarmonicChargeAndBinding.flux_rigidity hu hv α β h

/-- **Proved:** The independent end mass coefficient equals the native
mass coefficient less the signed interaction at this centre. Summing gives
the difference of the two existing Brill–Lindquist energies.
**Intuition:** Each other centre couples to the opposite factor at this end. -/
@[unconditional]
theorem frontier_charge_binding {n : ℕ} (a b : Fin n → ℝ) (x : Fin n → Vec) :
    let m := fun i ↦ mass (a i) (b i)
    let q := fun i ↦ charge (a i) (b i)
    (∀ i, endMass a b x i = mBare m x i - (mBare q x i - q i)) ∧
    mADM m - ∑ i, endMass a b x i = bindingEnergy m x - bindingEnergy q x :=
  UniversalRelativityCert.Frontiers.PairedHarmonicChargeAndBinding.binding a b x

/-- **Proved:** The separation derivative at fixed residues splits into two
terms with opposite signs. A common swap preserves the energy. A single
swap detects the relative sign.
**Intuition:** Like signs oppose the attractive contribution in the
negative derivative. This is a comparison of initial data. -/
@[unconditional]
theorem frontier_charge_separation (a b c d r : ℝ) (hr : 0 < r) :
    pairEnergy a b c d r = (charge a b * charge c d - mass a b * mass c d)/r ∧
    -deriv (pairEnergy a b c d) r =
      charge a b * charge c d / r^2 - mass a b * mass c d / r^2 ∧
    pairEnergy b a d c r = pairEnergy a b c d r ∧
    pairEnergy a b c d r - pairEnergy b a c d r = 2*charge a b*charge c d/r :=
  UniversalRelativityCert.Frontiers.PairedHarmonicChargeAndBinding.separation a b c d r hr

/-- **Proved:** Nonnegative residues exclude a net outward energy gradient
in the force convention. Cancellation requires both cross products to vanish.
**Intuition:** Aligned extremal residues saturate the bound. -/
@[unconditional]
theorem frontier_charge_balance {a b c d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hr : 0 < r) :
    -deriv (pairEnergy a b c d) r ≤ 0 ∧
    (-deriv (pairEnergy a b c d) r = 0 ↔ a*d = 0 ∧ b*c = 0) :=
  UniversalRelativityCert.Frontiers.PairedHarmonicChargeAndBinding.balance ha hb hc hd hr

end

section
open UniversalRelativityCert.Frontiers.RelativeHexagon
open UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation (State)
open UniversalRelativityCert.Frontiers.PenroseFrontierSampling (descends)
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy (ka70)
open UniversalRelativityCert.Frontiers.HarmonicPeriodsAndSheetEnergy (Modes)
open UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy (energy)

/-- **Proved:** Every compatible binary detector of the six-tuple separates a pair with anticommuting winding and exchange.
**Intuition:** The detector need not pick a unique pair. -/
@[unconditional]
theorem frontier_relative_detect (k : ℕ+) (q : State) (w : ℕ → ZMod 2)
    (h : descends (70*k.val) w)
    (hd : (∑ i : Fin 6, w (ka70 k.val i % (70*k.val))) ≠ 0) :
    ∃ r : ℕ, 0 < r ∧ r < 35 ∧ w (k.val*r) ≠ w (k.val*(r+35)) ∧
      ∀ x, S k q r (T x) = -T (S k q r x) :=
  UniversalRelativityCert.Frontiers.RelativeHexagon.detect k q w h hd

/-- **Proved:** The two-amplitude energy controls both norms with constant eleven for every level, history and pair.
**Intuition:** The signed loop prevents a common fixed vector. -/
@[unconditional]
theorem frontier_relative_gap (k : ℕ+) (q : State) (r : ℕ) (u v : Modes) :
    ‖u‖^2 + ‖v‖^2 ≤ 11 * energy (S k q r) T u v :=
  UniversalRelativityCert.Frontiers.RelativeHexagon.gap k q r u v

end

section
open UniversalRelativityCert.Frontiers.Hodge.HalfTurnRigidity
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy (isHodge resSum)

/-- **Proved:** At every positive common refinement, only the unchanged
tuple in the half-turn family meets the full Hodge character test.
**Intuition:** An operator exchanging a detected pair needs another
geometric factor to compensate for the change of type. -/
@[unconditional]
theorem frontier_half_turn_rigid {k : ℕ} (hk : 0 < k) (b : Mask) :
    isHodge (70*k) 3 (fun i ↦ k * liftEntry b i) ↔ ∀ i, b i = false :=
  UniversalRelativityCert.Frontiers.Hodge.HalfTurnRigidity.rigid hk b

/-- **Proved:** In any finite product of these ordered blocks, balance of
the total residue sums for all units forbids every nonempty swap mask.
**Intuition:** Distinct copies cannot cancel this type defect, even if only
the total type of the product is tested. -/
@[unconditional]
theorem frontier_half_turn_no_cancellation {k n : ℕ} (hk : 0 < k) (b : Fin n → Mask)
    (h : ∀ u : ℕ, u.Coprime (70*k) →
      (∑ j, resSum (70*k) u (fun i ↦ k * liftEntry (b j) i)) = n * (3*(70*k))) :
    ∀ j i, b j i = false :=
  UniversalRelativityCert.Frontiers.Hodge.HalfTurnRigidity.no_cancellation hk b h

end

section
open UniversalRelativityCert.Frontiers.YangMills.TransportDefect
open UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy (FieldSpace)

/-- **Proved:** If every run has a sign change within L steps, the sum of
the sublattice squared norms is at most (2+42L²) times the bond energy.
**Intuition:** The estimate depends on the largest hole, with no period assumption. -/
@[unconditional]
theorem frontier_transport_uniform {b : ℤ → Bool} {L : ℕ} (h : covered b L) (u v : FieldSpace) :
    ‖u‖^2 + ‖v‖^2 ≤ (2+42*(L:ℝ)^2) * form b u v :=
  UniversalRelativityCert.Frontiers.YangMills.TransportDefect.uniform h u v

/-- **Proved:** On the whole infinite lattice a positive form bound exists
exactly when every sufficiently long horizontal interval sees both signs.
**Intuition:** A region of constant negative links is as flat as a region
of positive links. A row-dependent change of sign identifies their tests. -/
@[unconditional]
theorem frontier_transport_criterion (b : ℤ → Bool) : gapped b ↔ ∃ L, covered b L :=
  UniversalRelativityCert.Frontiers.YangMills.TransportDefect.criterion b

end

section
open UniversalRelativityCert.Frontiers.BSD.InflationAndKummer
open UniversalRelativityCert.Frontiers.PenroseWallClearance
open UniversalRelativityCert.Frontiers.PenroseFixedCutWalk
open UniversalRelativityCert.Frontiers.PenroseFrontierSampling
variable {K X V : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup V] [Module K V]

/-- **Proved:** Both schedules recover the same preimage of the four local
conditions for every common localisation map, even in infinite dimension.
**Intuition:** Repeated conditions do not cost additional rank. -/
@[unconditional]
theorem frontier_inflation_recover {h : Lift} (hh : regular h) (φ : X →ₗ[K] V) (L : ℤ → Submodule K V) :
    observed φ L (ticks h) ⊓ (observed φ L (ticks (step h)) ⊓
      (observed φ L (ticks (step (step h))) ⊓ observed φ L (ticks (step (step (step h)))))) =
      observed φ L (fun j ↦ 1 ≤ j ∧ j ≤ 4) ∧
    observed φ L (cells h) ⊓ observed φ L (cells (step (step h))) =
      observed φ L (fun j ↦ 1 ≤ j ∧ j ≤ 4) :=
  UniversalRelativityCert.Frontiers.BSD.InflationAndKummer.recover hh φ L

end

section
open UniversalRelativityCert.Frontiers.BSD.HarmonicTwist

/-- **Proved:** The same ordinate gives two points for the displayed twist.
**Intuition:** The choice of abscissa seven constructs a test twist directly. -/
@[unconditional]
theorem frontier_twist_pair {K : Type*} [CommRing K] {l : K} (hl : l^2-l+1 = 0) :
    let d := 42*(7-l)
    cubic l d (7*d) = (d^2)^2 ∧ cubic l d ((7*l-6)*d) = (d^2)^2 :=
  UniversalRelativityCert.Frontiers.BSD.HarmonicTwist.pair hl

/-- **Proved:** The three chosen lifts solve the quadratic modulo the prime
square, and all six unit signs at each lift have the displayed values.
**Intuition:** The two primes over seven carry different valuation columns. -/
@[unconditional]
theorem frontier_twist_residues :
    row 7 31 = (0,[(0,6),(0,1),(1,6),(0,6),(0,1),(1,6)]) ∧
    row 7 19 = (0,[(0,6),(0,1),(0,6),(1,6),(0,1),(1,6)]) ∧
    row 43 1426 = (0,[(0,42),(0,42),(0,42),(0,1),(1,1),(1,42)]) :=
  UniversalRelativityCert.Frontiers.BSD.HarmonicTwist.residues

/-- **Proved:** Every solution is uniquely reconstructed from the two valuation
bits at the first seven and the two at 43. All four-bit records lift.
**Intuition:** The second seven imposes a compatibility check on the first. -/
@[unconditional]
theorem frontier_twist_reconstruct (s a x u z t b y v w : Bit) :
    localTests s a x u z t b y v w ↔
      u = x ∧ v = y ∧ s = x+y ∧ t = x ∧ a = y+z+w ∧ b = x+y+z :=
  UniversalRelativityCert.Frontiers.BSD.HarmonicTwist.reconstruct s a x u z t b y v w

/-- **Proved:** Each admissible record has unique coefficients on the four
displayed columns, with a two-sided explicit inverse.
**Intuition:** The rotated partner contributes a second independent bit. -/
@[unconditional]
theorem frontier_twist_basis :
    (∀ x y z w : Bit, columns (z+x+w) (x+w+y) (z+x+w+y) (w+y) = (x,y,z,w)) ∧
    (∀ i j m n : Bit, let (x,y,z,w) := columns i j m n;
                       (z+x+w,x+w+y,z+x+w+y,w+y) = (i,j,m,n)) :=
  UniversalRelativityCert.Frontiers.BSD.HarmonicTwist.basis


/-- **Proved:** When the two halves cancel at the centre, multiplication by
the conjugate half-sum eliminates the common root number from the derivative.
A nonzero real pairing forces the derivative factor to be nonzero.
**Intuition:** The relative phase survives multiplication by the conjugate. -/
@[unconditional]
theorem frontier_twist_derivative_test (A B W : ℂ) (h : A + W * star A = 0)
    (hne : B * star A + A * star B ≠ 0) :
    (B - W * star B) * star A = B * star A + A * star B ∧
    B - W * star B ≠ 0 :=
  UniversalRelativityCert.Frontiers.BSD.HarmonicTwist.derivative_test A B W h hne

end

section
open UniversalRelativityCert.Frontiers.PenroseWallClearance (Lift regular)
open UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy (FieldSpace)
open UniversalRelativityCert.Frontiers.YangMills.TransportDefect (form)
open UniversalRelativityCert.Frontiers.YangMills.GoldenWalk (signAt faceProduct)

/-- **Proved:** The fixed-cut parity connection satisfies the same lower bound
on the infinite honeycomb for every regular integral cut.
**Intuition:** Both parity classes recur within eight ticks of the golden walk. -/
@[unconditional]
theorem frontier_golden_walk_gap {h : Lift} (hh : regular h) (u v : FieldSpace) :
    ‖u‖^2 + ‖v‖^2 ≤ 2060 * form (signAt h) u v :=
  UniversalRelativityCert.Frontiers.YangMills.GoldenWalk.walk_gap hh u v

/-- **Proved:** For every regular cut one of each seven consecutive face
products of Roman overlaps is exactly minus nine sixty-fourths.
**Intuition:** The phase of the loop detects the change between two adjacent columns. -/
@[unconditional]
theorem frontier_golden_walk_product {h : Lift} (hh : regular h) (i : ℤ) :
    ∃ m : ℕ, m < 7 ∧ faceProduct (signAt h (i+m)) (signAt h (i+m+1)) = -9/64 :=
  UniversalRelativityCert.Frontiers.YangMills.GoldenWalk.walk_product hh i

end

end UniversalRelativityCert.Statements.Frontiers
