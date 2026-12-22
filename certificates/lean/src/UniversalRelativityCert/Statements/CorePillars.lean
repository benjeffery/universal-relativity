import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.FoundingObject.SingularFounder
import UniversalRelativityCert.FoundingObject.RelativeCentreAndModularLattice
import UniversalRelativityCert.Lattices.OctonionsAndE8
import UniversalRelativityCert.Lattices.FirstReturnDegree30Uniqueness
import UniversalRelativityCert.Modular.DeligneMumfordAndCoarseLossiness
import UniversalRelativityCert.Modular.TypeIVComparisonAndDifferences
import UniversalRelativityCert.Lattices.Rank24LeechAndWalls
import UniversalRelativityCert.Arithmetic.AdditiveMonoidsAndFrobenius
import UniversalRelativityCert.Knots.FrobeniusOrderedIntersections
import UniversalRelativityCert.Knots.NativeReturnKnotsAndGlue
import UniversalRelativityCert.Arithmetic.PassivityAndSpectralSingularity
import UniversalRelativityCert.Arithmetic.FiniteModularThermalTime
import UniversalRelativityCert.Arithmetic.BGLAndTypeIIIBoundary
import UniversalRelativityCert.Arithmetic.FreeAntipodalSpinorGapAndKramers
import UniversalRelativityCert.Arithmetic.UniversalIdempotentAnd2310Uniqueness
import UniversalRelativityCert.Arithmetic.MalcevProjectionAnd3AdicTower
import UniversalRelativityCert.Physics.E8RealFormSquareAndSM12
import UniversalRelativityCert.Physics.ComplementaryChargeD4AndWeighting
import UniversalRelativityCert.Physics.ChevalleyLiftDichotomyQ8C2
import UniversalRelativityCert.Physics.RadialGaugeH3And2PNTest
import UniversalRelativityCert.FoundingObject.KFoldBlaschkeTransferSpectrum
import UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
import UniversalRelativityCert.Arithmetic.AdelicPhaseCompatibility
import UniversalRelativityCert.Arithmetic.AdelicKirillovSeesawAndPoissonGlue
import UniversalRelativityCert.Arithmetic.BruhatTitsLatticeGlueAndTateReduction
import UniversalRelativityCert.Arithmetic.PadicInfinityMonodromySelmerAndFitTwists
import UniversalRelativityCert.Arithmetic.AllInfinitiesLogCovolumeBalance
import UniversalRelativityCert.Physics.OverlappingTripleHolonomyAndCurvature
import UniversalRelativityCert.Physics.E8LorentzAndSMCentralizerDescent
import UniversalRelativityCert.Physics.SO10AnomaliesAndGenerationAction
import UniversalRelativityCert.Physics.E8BaseFibreSeparationAndBianchi
import UniversalRelativityCert.Physics.ArbitraryRankDiscreteSeesawAndKMS
import UniversalRelativityCert.Arithmetic.KMSCommutingNoGoAndMovingTwist
import UniversalRelativityCert.Arithmetic.AllRankKirillovAndSpreadingEngine
import UniversalRelativityCert.Physics.NObserverCauchyBlaschkeCovolume
import UniversalRelativityCert.Physics.SMRunningAndSUNTwoLoopAF
import UniversalRelativityCert.Arithmetic.SymplecticQuadraticRefinementsZMod2
import UniversalRelativityCert.Physics.M2CRealFormBifurcationAndSpinCover
import UniversalRelativityCert.Physics.E6CentralizerSO10AndExchangeGroup
import UniversalRelativityCert.Physics.JointGaloisClosureAndSODescent
import UniversalRelativityCert.Arithmetic.WeightedPersistence3AdicMarkovAndBlaschkeGap
import UniversalRelativityCert.Physics.HyperbolicClockMeasureSplitAndCubicIntertwining
import UniversalRelativityCert.Arithmetic.TypeIII1RatioSetHSMIFloorAnd2DPeierls
import UniversalRelativityCert.Physics.E8SO10IntermediateScaleRGClassification
import UniversalRelativityCert.Physics.Order3E6A2ChiralThreeGenAndOrder2NoGo
import UniversalRelativityCert.Physics.E6CubicYukawaAndOrbifoldHierarchy
import UniversalRelativityCert.Arithmetic.SL2SpinStructuresGamma02AndStrongCP
import UniversalRelativityCert.Physics.IsotropicEinsteinLichnerowiczBlaschkeAnd3DHarmonic
import UniversalRelativityCert.Physics.TwoLoopSO10G422G3221RGAndProtonDecay
import UniversalRelativityCert.Physics.Kac3E8UniquenessAndReturnMonoid
import UniversalRelativityCert.Physics.OrbifoldTauOmegaCKMSeesawPMNSObstructions
import UniversalRelativityCert.Arithmetic.Mp2ZEtaMultiplierAndJointCPTheta2
import UniversalRelativityCert.Physics.BrillLindquistBindingAndD3D4GreenIsotropy

/-!
# Core Downstream Pillars — Headline Certificate Barrel

**Proved:** Unconditional (`𝒱 = ∅`) master front door re-exporting all seven verified downstream
mathematical pillars built on the singular founding object (`OctonionsAndE8`,
`DeligneMumfordAndCoarseLossiness`, `Rank24LeechAndWalls`, `AdditiveMonoidsAndFrobenius`,
`PassivityAndSpectralSingularity`, `FrobeniusOrderedIntersections`, and `NativeReturnKnotsAndGlue`).

**Intuition:** The ledger groups seven unconditional results with the founding-object certificate.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Statements.CorePillars

open scoped Matrix

section
open UniversalRelativityCert.Lattices.OctonionsAndE8
/-- **Proved:** Re-exports `octonions_and_e8_headline` unconditionally.
**Intuition:** Certifies compact/split octonions, the dim-`16` sedenion wall, and `H₃₀ ≅ E₈`. -/
@[unconditional]
theorem pillar1_octonions_and_e8 :
    ((∀ x y : CompactOct ℝ,
        octNorm (-1) (-1) (-1) (x * y) = octNorm (-1) (-1) (-1) x * octNorm (-1) (-1) (-1) y) ∧
      (∀ x : CompactOct ℝ, octNorm (-1) (-1) (-1) x = 0 ↔ x = 0) ∧
      (∀ x y : CompactOct ℝ, x * y = 0 → x = 0 ∨ y = 0) ∧
      (∀ x : CompactOct ℝ, x ≠ 0 → ∃ y : CompactOct ℝ, x * y = 1 ∧ y * x = 1)) ∧
    ((∀ x y : SplitOct ℝ,
        octNorm (-1) (-1) 1 (x * y) = octNorm (-1) (-1) 1 x * octNorm (-1) (-1) 1 y) ∧
      (Finset.univ.filter fun i : Fin 8 => 0 < octNormDiag (-1 : ℝ) (-1) 1 i).card = 4 ∧
      (Finset.univ.filter fun i : Fin 8 => octNormDiag (-1 : ℝ) (-1) 1 i < 0).card = 4 ∧
      splitWitnessX ≠ 0 ∧ splitWitnessY ≠ 0 ∧ splitWitnessX * splitWitnessY = 0) ∧
    ((sedX : Sedenion) ≠ 0 ∧ (sedY : Sedenion) ≠ 0 ∧ (sedX : Sedenion) * sedY = 0 ∧
      sedNorm (sedX : Sedenion) * sedNorm (sedY : Sedenion) ≠ 0 ∧
      sedNorm ((sedX : Sedenion) * sedY) = 0 ∧
      (sedX : Sedenion) * (sedX * sedY) ≠ (sedX * sedX) * sedY ∧
      ((sedX : Sedenion) * sedY) * sedY ≠ sedX * (sedY * sedY)) ∧
    (P * PInv = 1 ∧ PInv * P = 1 ∧ (P.det = 1 ∨ P.det = -1) ∧
      Pᵀ * H30 * P = E8Gram ∧ H30.IsSymm ∧ (∀ k : Fin 8, H30 k k = 2) ∧
      H30.det = 1 ∧ (∀ x : Fin 8 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ H30.mulVec x)) :=
  UniversalRelativityCert.Lattices.OctonionsAndE8.octonions_and_e8_headline
end

section
open UniversalRelativityCert.FoundingObject.SingularFounder
open UniversalRelativityCert.FoundingObject.RelativeCentreAndModularLattice
open UniversalRelativityCert.Modular.DeligneMumfordAndCoarseLossiness
/-- **Proved:** Re-exports `deligne_mumford_and_coarse_lossiness_headline` unconditionally.
**Intuition:** Certifies `ℳ₁,₁` orbifold stabilizers, coarse `j` lossiness, and equal-`h` Niemeier blindness. -/
@[unconditional]
theorem pillar2_deligne_mumford_lossiness :
    (∀ g : SL2Z, (g.1 = 1 ∨ g.1 = -1) ↔ ∀ z : UpperHalfPlane, sl2zAct g z = z) ∧
    (∀ z : UpperHalfPlane, ∃ g : SL2Z, g.1 ≠ 1 ∧ sl2zAct g z = z) ∧
    (∀ g : SL2Z, sl2zAct g pt2I = pt2I ↔ g.1 = 1 ∨ g.1 = -1) ∧
    (∀ g : SL2Z, sl2zAct g ptI = ptI ↔ g.1 = 1 ∨ g.1 = -1 ∨ g.1 = matS ∨ g.1 = -matS) ∧
    (sl2zAct sl2zS ptI = ptI ∧ sl2zAct sl2zS pt2I ≠ pt2I) ∧
    (∀ g : SL2Z, sl2zAct g ptRho = ptRho ↔ g.1 ∈ stabFinsetRho) ∧
    (sl2zAct sl2zTS ptRho = ptRho ∧ sl2zAct sl2zST ptRhoStd = ptRhoStd ∧
      sl2zAct sl2zT ptRhoStd = ptRho ∧ sl2zAct sl2zTS ptI ≠ ptI ∧ sl2zAct sl2zST ptI ≠ ptI) ∧
    ((matS * matT) ^ 6 = 1 ∧ (matS * matT) ^ 3 = -1 ∧
      (matS * matT) ^ 2 ≠ 1 ∧ matS * matT ≠ 1) ∧
    (stabFinset2I.card = 2 ∧ stabFinsetI.card = 4 ∧ stabFinsetRho.card = 6) ∧
    (coarseProj pt2I ≠ coarseProj ptI ∧
      coarseProj ptI ≠ coarseProj ptRho ∧
      coarseProj pt2I ≠ coarseProj ptRho) ∧
    (totalRank niemeierE8Cube = 24 ∧ totalRank niemeierD16E8 = 24 ∧
      totalRoots niemeierE8Cube = 720 ∧ totalRoots niemeierD16E8 = 720 ∧
      niemeierE8Cube.length ≠ niemeierD16E8.length ∧
      maxCompRoots niemeierE8Cube ≠ maxCompRoots niemeierD16E8) :=
  UniversalRelativityCert.Modular.DeligneMumfordAndCoarseLossiness.deligne_mumford_and_coarse_lossiness_headline
end

section
open UniversalRelativityCert.FoundingObject.RelativeCentreAndModularLattice
open UniversalRelativityCert.Lattices.Rank24LeechAndWalls
/-- **Proved:** Re-exports `rank24_leech_and_walls_headline` unconditionally.
**Intuition:** Certifies the wall-free Leech chamber, `II₂₆,₂` cusp quotients, and index `16` vs. `31` lossiness. -/
@[unconditional]
theorem pillar2_rank24_leech_and_walls :
    (∀ {L : Type} [AddCommGroup L] (E : EvenLat L),
      ((∃ (v : L) (n : ℤ),
          hypPair E (vertRoot v n) (vertRoot v n) = 2 ∧
          hypPair E (vertRoot v n) cuspRho = 0) ↔
        (∃ v : L, E.B v v = 2)) ∧
      ((∀ v : L, v ≠ 0 → 4 ≤ E.B v v) →
        ¬ ∃ (v : L) (n : ℤ),
          hypPair E (vertRoot v n) (vertRoot v n) = 2 ∧
          hypPair E (vertRoot v n) cuspRho = 0) ∧
      (∀ (lam mu : L) (u v : HypExt L),
        hypPair E (eichlerTrans E lam u) (eichlerTrans E lam v) = hypPair E u v ∧
        eichlerTrans E lam cuspRho = cuspRho ∧
        eichlerTrans E lam (conwayRoot E mu) = conwayRoot E (mu + lam))) ∧
    (¬ ∃ (v : ℤ × ℤ) (n : ℤ),
      hypPair latTwoA2 (vertRoot v n) (vertRoot v n) = 2 ∧
      hypPair latTwoA2 (vertRoot v n) cuspRho = 0) ∧
    ((gramE8.det = 1 ∨ gramE8.det = -1) ∧
      latE8Cubed.B e8CubedRoot0 e8CubedRoot0 = 2 ∧
      hypPair latE8Cubed (conwayRoot latE8Cubed 0) (conwayRoot latE8Cubed e8CubedRoot0) = 1) ∧
    ((Matrix.of fun i j : Fin 4 =>
        hypPair2 latE8Cubed (u1u2AlignedBasis i) (u1u2AlignedBasis j)) = u1u2Gram ∧
      Nonempty ((cuspJPerp latE8Cubed ⧸ cuspJSub latE8Cubed) ≃+ E8Cubed) ∧
      Nonempty ((cuspE1Perp latE8Cubed ⧸ cuspE1Sub latE8Cubed) ≃+ HypExt E8Cubed) ∧
      (∀ g : Matrix (Fin 2) (Fin 2) ℤ, g.det = 1 →
        ∀ u v : HypExt2 E8Cubed,
          hypPair2 latE8Cubed (sl2ActL g u) (sl2ActL g v) = hypPair2 latE8Cubed u v)) ∧
    (sublat16.index = 16 ∧
      sublat31.index = 31 ∧
      sublat16.index ≠ sublat31.index ∧
      (∀ f : E8Cubed ≃+ E8Cubed, sublat16.map f.toAddMonoidHom ≠ sublat31) ∧
      (Fintype.card F2Four - 1) * ((Fintype.card F2Four - 2) / 2) *
        ((Fintype.card F2Four - 4) / 4) = 315) :=
  UniversalRelativityCert.Lattices.Rank24LeechAndWalls.rank24_leech_and_walls_headline
end

section
open UniversalRelativityCert.Arithmetic.AdditiveMonoidsAndFrobenius
/-- **Proved:** Re-exports `additive_monoids_and_frobenius_headline` unconditionally.
**Intuition:** Certifies the prime-power criterion for `A(M_n)` and finite-place `𝔽₈` vs. archimedean degree-`2` cap. -/
@[unconditional]
theorem pillar3_additive_monoids_and_frobenius :
    (Nat.card (AdditiveStructure (Multiplicative (ZMod 1))) = 2 ∧
      Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 1))) = 1 ∧
      ¬ Function.Bijective boolAdditive.s ∧
      Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 2))) = 1 ∧
      Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 3))) = 1 ∧
      Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 4))) = 2 ∧
      IsEmpty (FieldAdditiveStructure (Multiplicative (ZMod 5))) ∧
      Nat.card (FieldAdditiveStructure (Multiplicative (ZMod 6))) = 2) ∧
    ((∀ n : ℕ, 1 ≤ n →
        (Nonempty (FieldAdditiveStructure (Multiplicative (ZMod n))) ↔ IsPrimePow (n + 1))) ∧
      Stabilizes frobC3Aut f4Additive.toAdditiveStructure ∧
      Stabilizes frobC7Aut f8Additive.toAdditiveStructure ∧
      orderOf frobC7Aut = 3) ∧
    (Fintype.card GF8 = 8 ∧
      GF8.alpha ^ 3 + GF8.alpha + 1 = 0 ∧
      orderOf GF8.frob8Equiv = 3 ∧
      Nat.card (ℝ ≃+* ℝ) = 1 ∧
      Module.finrank ℝ ℂ = 2 ∧
      orderOf (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) = 2 ∧
      (∀ σ : ℂ ≃ₐ[ℝ] ℂ, σ.trans σ = AlgEquiv.refl ∧ orderOf σ ≠ 3)) ∧
    (∀ (p : ℕ) [Fact p.Prime], IsEmpty (ℝ ≃+* ℚ_[p])) :=
  UniversalRelativityCert.Arithmetic.AdditiveMonoidsAndFrobenius.additive_monoids_and_frobenius_headline
end

section
open scoped MeasureTheory
open UniversalRelativityCert.Arithmetic.PassivityAndSpectralSingularity
/-- **Proved:** Re-exports `passivity_and_spectral_singularity_headline` unconditionally.
**Intuition:** Certifies passive multiplicative weights `n⁻ᵝ` and exact `L²(Σ) ⊥ L²(ℝ₊×)` spectral singularity. -/
@[unconditional]
theorem pillar3_passivity_and_spectral_singularity :
    (∀ w : ℕ+ → ℝ, (∀ n, 0 < w n) → (∀ m n, w (m * n) = w m * w n) → Antitone w →
      ∃! β : ℝ, 0 ≤ β ∧ ∀ n : ℕ+, w n = (n : ℝ) ^ (-β)) ∧
    ((∀ q : QPos, qposAct q 0 = 0) ∧
      (∀ x ∈ ratPosSet, ∀ y ∈ ratPosSet, ∃! q : QPos, qposAct q x = y) ∧
      (∀ x ∈ ratNegSet, ∀ y ∈ ratNegSet, ∃! q : QPos, qposAct q x = y)) ∧
    (¬ ∃ q : ℚ, (q : ℝ) = Real.log (2 : ℝ) / Real.log (3 : ℝ)) ∧
    (∀ t : ℝ, (∃ m n : ℤ, t * Real.log (2 : ℝ) = 2 * Real.pi * (m : ℝ) ∧
      t * Real.log (3 : ℝ) = 2 * Real.pi * (n : ℝ)) ↔ t = 0) ∧
    (MeasureTheory.volume mellinOrbit = 0 ∧ 0 < MeasureTheory.volume fundamentalSquare) ∧
    (∀ (α : Type*) [MeasurableSpace α] (μ ν σ : MeasureTheory.Measure α),
      MeasureTheory.Measure.MutuallySingular μ ν → σ ≪ μ → σ ≪ ν → σ = 0) :=
  UniversalRelativityCert.Arithmetic.PassivityAndSpectralSingularity.passivity_and_spectral_singularity_headline
end

section
open UniversalRelativityCert.Knots.FrobeniusOrderedIntersections
/-- **Proved:** Re-exports `frobenius_ordered_intersections_headline` unconditionally.
**Intuition:** Certifies degree-`30` Frobenius-`7` locality, level-`210` ramification, and ordered crossing paths. -/
@[unconditional]
theorem pillar4_frobenius_ordered_intersections :
    (F7Mat.det = 1 ∧ F7Mat ^ 4 = 1 ∧ F7Mat * T30 = T30 ^ 7 * F7Mat ∧
      F7Mat * IInf = (1 - IInf) * F7Mat ∧ F7Mat ^ 2 = R5) ∧
    (∀ k : Fin 8,
      let Hq := (FqMat k)ᵀ * H30 * FqMat k
      ((e0Vec ⬝ᵥ (Hq * T30 ^ 2).mulVec e0Vec = 0 ∧ e0Vec ⬝ᵥ (Hq * T30 ^ 3).mulVec e0Vec = 0) ↔
        (u30Vals k % 5 = 1 ∨ u30Vals k % 5 = 4)) ∧
      ((FqMat k * IInf = IInf * FqMat k) ↔ (u30Vals k % 5 = 1 ∨ u30Vals k % 5 = 4))) ∧
    (units210.card = 48 ∧ (7 : ZMod 210) ^ 4 = 91 ∧ 37 % 30 = 7 ∧ (37 : ZMod 210) ^ 4 ≠ 91) ∧
    (∀ (N p q : ℕ) (a : ZMod N), (frobPath N p q a).2.2 = (frobPath N q p a).2.2) ∧
    (∀ (N p q : ℕ) (a : ZMod N),
      (p : ZMod N) * a ≠ (q : ZMod N) * a → frobPath N p q a ≠ frobPath N q p a) ∧
    (frobPath 5 7 19 1 = (1, 2, 3) ∧ frobPath 5 19 7 1 = (1, 4, 3) ∧
      frobPath 90 11 41 1 = (1, 11, 1) ∧ frobPath 90 41 11 1 = (1, 41, 1)) :=
  UniversalRelativityCert.Knots.FrobeniusOrderedIntersections.frobenius_ordered_intersections_headline
end

section
open UniversalRelativityCert.Knots.NativeReturnKnotsAndGlue
/-- **Proved:** Re-exports `native_return_knots_and_glue_headline` unconditionally.
**Intuition:** Certifies native return knot modules, `B₃` Burau, and the `264`-state `T(2, 11)` `M/4M` gluing theorem. -/
@[unconditional]
theorem pillar4_native_return_knots_and_glue :
    (∀ m : ℕ, (Polynomial.X + 1) * alexPoly m = Polynomial.X ^ (2 * m + 1) + 1) ∧
    (alexFromSeifert seifert41 = alex41 ∧
      alexFromSeifert seifert946 = alexFromSeifert seifert61 ∧
      seifert946 ≠ seifert61) ∧
    (∀ (R : Type*) [CommRing R] (t : R),
      burauSigma1 t * burauSigma2 t * burauSigma1 t =
        burauSigma2 t * burauSigma1 t * burauSigma2 t ∧
      (burauSigma1 t * burauSigma2 t) ^ 3 = t ^ 3 • (1 : Matrix (Fin 2) (Fin 2) R)) ∧
    (seifertV211 + seifertV211ᵀ = cartanA10 ∧
      seifertV211 * companionT211 = seifertV211ᵀ ∧
      (seifertV211 - seifertV211ᵀ).det = 1 ∧
      companionT211 ^ 11 = -1 ∧
      phi22.eval (-1) = 11 ∧ phi22.eval (-2) = 23 * 89 ∧ phi22.eval 2 = 683 ∧
      Nat.Prime 11 ∧ Nat.Prime 23 ∧ Nat.Prime 89 ∧ Nat.Prime 683) ∧
    (uR4 ^ 6 = 1 ∧ vR4 ^ 2 = 1 ∧ uR4 * vR4 * wR4 = 1 ∧
      ∀ (i₁ i₂ : Fin 22) (j₁ j₂ : Fin 6) (k₁ k₂ : Fin 2),
        tR4 ^ i₁.val * uR4 ^ j₁.val * vR4 ^ k₁.val =
          tR4 ^ i₂.val * uR4 ^ j₂.val * vR4 ^ k₂.val →
        i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂) :=
  UniversalRelativityCert.Knots.NativeReturnKnotsAndGlue.native_return_knots_and_glue_headline
end

section
open UniversalRelativityCert.FoundingObject.ComplexBallAndCircleFamily
open UniversalRelativityCert.Lattices.Rank24LeechAndWalls
open UniversalRelativityCert.Modular.TypeIVComparisonAndDifferences
/-- **Proved:** Re-exports `type_iv_comparison_and_differences_headline` unconditionally.
**Intuition:** Certifies the exact compact-dual quotient `𝒬₂ / s_{r₁} ≃ ℙ(sl₂(ℂ))` together with
strata exclusion (`M° ⊔ C₀`), `𝔹¹³ ⊊ 𝒟_IV^+(2, 26)`, and mixed `O(II₂,₂₆)` Eichler transvections. -/
@[unconditional]
theorem pillar2_type_iv_comparison_and_differences :
    (∀ τ σ : ℂ,
      (typeIVNull τ σ).det = 0 ∧
      (0 < (detBC (typeIVNull τ σ) (typeIVNull (star τ) (star σ))).re ↔
        (0 < τ.im ∧ 0 < σ.im) ∨ (τ.im < 0 ∧ σ.im < 0)) ∧
      detBC rootR1 (typeIVNull τ σ) = σ - τ ∧
      plReflR1 (typeIVNull τ σ) = typeIVNull σ τ ∧
      (typeIVNull τ σ + plReflR1 (typeIVNull τ σ)) * rootR1 = pairMatrixC (some τ) (some σ)) ∧
    Function.Bijective projPairC ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.trace = 0 → A ≠ 0 →
      ((∃ u v : Matrix (Fin 2) (Fin 2) ℝ,
          u.trace = 0 ∧ v.trace = 0 ∧
          sl2QB A u = 0 ∧ sl2QB A v = 0 ∧
          0 < sl2Q u ∧ 0 < sl2Q v ∧ sl2QB u v = 0) ↔ 0 < A.det)) ∧
    ((∀ v : HermVec 13, 0 < realPair 13 v v →
        realPair 13 (Complex.I • v) (Complex.I • v) = realPair 13 v v ∧
        0 < realPair 13 (Complex.I • v) (Complex.I • v) ∧
        realPair 13 v (Complex.I • v) = 0) ∧
      (∃ u₀ v₀ : HermVec 13,
        realPair 13 u₀ u₀ = 3 ∧ realPair 13 v₀ v₀ = 3 ∧ realPair 13 u₀ v₀ = 0 ∧
        ¬ ∃ a b : ℝ, Complex.I • u₀ = a • u₀ + b • v₀)) ∧
    ((∀ u w : HypExt2 E8Cubed,
        hypPair2 latE8Cubed (eichlerTrans2 latE8Cubed e8CubedRoot0 u)
          (eichlerTrans2 latE8Cubed e8CubedRoot0 w) = hypPair2 latE8Cubed u w) ∧
      (eichlerTrans2 latE8Cubed e8CubedRoot0 (0, 1, 0, 0, 0)).1 ≠ 0) :=
  UniversalRelativityCert.Modular.TypeIVComparisonAndDifferences.type_iv_comparison_and_differences_headline
end

section
open UniversalRelativityCert.Arithmetic.FiniteModularThermalTime
/-- **Proved:** Re-exports `finite_modular_thermal_time_headline` unconditionally.
**Intuition:** Certifies Layers 0 and 1 (classical clock cocycle, KL projection, three-phase
bounds, finite Type `I_n` modular flow/KMS uniqueness, Connes cocycle, pinching obstruction,
and variational KMS free-energy derivative). -/
@[unconditional]
theorem pillar3_finite_modular_thermal_time :
    (∀ βx βy βz : ℝ, βy ≠ 0 → βz ≠ 0 → ∀ n : ℕ+, 2 ≤ (n : ℕ) →
      Real.log ((n : ℝ) ^ (-βx)) / Real.log ((n : ℝ) ^ (-βy)) = βx / βy ∧
      (βx / βy) * (βy / βz) = βx / βz) ∧
    (∀ (m : ℕ) [Nonempty (Fin m)] (Q E : Fin m → ℝ) (βstar β : ℝ),
      (∀ i, 0 < Q i) → ∑ i, Q i = 1 →
      ∑ i, Q i * E i = ∑ i, gibbs βstar E i * E i →
      klDiv Q (gibbs β E) =
        klDiv Q (gibbs βstar E) + klDiv (gibbs βstar E) (gibbs β E) ∧
      klDiv Q (gibbs βstar E) ≤ klDiv Q (gibbs β E)) ∧
    ((∀ k : ℕ, 1 + (k : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ k), (n : ℝ) ^ (-1 : ℝ)) ∧
      (∀ N : ℕ, ∑ n ∈ Finset.Icc (1 : ℕ) N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2)) ∧
    (∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 0 < p i) →
      ∀ (s t : ℝ) (A B X : Matrix (Fin n) (Fin n) ℂ),
        modFlow p (s + t) A = modFlow p s (modFlow p t A) ∧
        state p (modFlow p t A) = state p A ∧
        state p (A * modFlowC p 1 B) = state p (B * A) ∧
        ((∀ C : Matrix (Fin n) (Fin n) ℂ, state p (C * X) = state p (B * C)) →
          X = modFlowC p 1 B)) ∧
    (∀ (n : ℕ) (r q p : Fin n → ℝ) (s t : ℝ) (A : Matrix (Fin n) (Fin n) ℂ),
      modFlow q t A = connesCocycle q p t * modFlow p t A * (connesCocycle q p t)ᴴ ∧
      connesCocycle q p (s + t) =
        connesCocycle q p s * modFlow p s (connesCocycle q p t) ∧
      connesCocycle r p t = connesCocycle r q t * connesCocycle q p t) ∧
    (∀ (n : ℕ) (p : Fin n → ℝ) (t : ℝ) (A B : Matrix (Fin n) (Fin n) ℂ),
      modFlow p t (diagPinch A) = diagPinch A ∧
      state p (diagPinch A * diagPinch B) = state p (diagPinch B * diagPinch A)) ∧
    (∀ (m : ℕ) [Nonempty (Fin m)] (β : ℝ) (E V : Fin m → ℝ),
      HasDerivAt (fun ε : ℝ => kmsFreeEnergy β (fun i => E i + ε * V i))
        (β * ∑ i : Fin m, gibbs β E i * V i) 0) :=
  UniversalRelativityCert.Arithmetic.FiniteModularThermalTime.finite_modular_thermal_time_headline
end

section
open UniversalRelativityCert.Arithmetic.BGLAndTypeIIIBoundary
/-- **Proved:** Re-exports `bgl_and_type_iii_boundary_headline` unconditionally.
**Intuition:** Certifies Layer 2 (one-particle BGL modular localisation) and the three exact
Layer 3 Type `III₁` boundaries (HSMI no-go, Bost–Connes `β_c = 1` threshold, CLPW crossed trace). -/
@[unconditional]
theorem pillar3_bgl_and_type_iii_boundary :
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
  UniversalRelativityCert.Arithmetic.BGLAndTypeIIIBoundary.bgl_and_type_iii_boundary_headline
end

section
open UniversalRelativityCert.Lattices.FirstReturnDegree30Uniqueness
/-- **Proved:** Re-exports `first_return_degree30_uniqueness_headline` unconditionally.
**Intuition:** Upgrades `H₃₀ ≅ E₈` to an all-degree classification theorem (`symm ∧ pos ↔ prime
∨ 30`, unimodular `↔ 30`), with Giuga controls and the `A₄^{⊕6}` trap. -/
@[unconditional]
theorem pillar1_first_return_degree30_uniqueness :
    (∀ {N : ℕ}, 1 < N →
      (isFirstReturnSymmetric N ∧ isFirstReturnPositive N ↔ N.Prime ∨ N = 30)) ∧
    (∀ {N : ℕ}, 1 < N →
      (isFirstReturnSymmetric N ∧ isFirstReturnPositive N ∧
        (Polynomial.cyclotomic N ℤ).eval 1 = 1 ↔ N = 30)) ∧
    ((Polynomial.cyclotomic 6 ℤ).eval 1 = 1 ∧ ¬ isFirstReturnSymmetric 6) ∧
    (Odd (omegaCount 42) ∧ (Polynomial.cyclotomic 42 ℤ).eval 1 = 1 ∧
      firstReturnSum 42 = 41 ∧ ¬ isFirstReturnSymmetric 42) ∧
    (firstReturnSum 858 ≡ 1 [MOD 858] ∧ (Polynomial.cyclotomic 858 ℤ).eval 1 = 1 ∧
      Even (omegaCount 858) ∧ ¬ isFirstReturnSymmetric 858) ∧
    (isFirstReturnSymmetric 66198 ∧ (Polynomial.cyclotomic 66198 ℤ).eval 1 = 1 ∧
      ¬ isFirstReturnPositive 66198) ∧
    ((∀ z : ℂ, IsPrimitiveRoot z 30 → z ^ 15 = -1) ∧ ¬ ∃ d : ℤ, d ^ 2 = 30) ∧
    (∀ {G : Type} [Group G] (s₂ s₃ s₅ : G),
      orderOf s₂ = 2 → orderOf s₃ = 3 → orderOf s₅ = 5 →
      ¬ (∃ φ : G ≃* G, φ s₂ = s₃) ∧
      ¬ (∃ φ : G ≃* G, φ s₂ = s₅) ∧
      ¬ (∃ φ : G ≃* G, φ s₃ = s₅)) ∧
    (Nat.totient 15 = 8 ∧ Nat.totient 10 = 4 ∧ Nat.totient 6 = 2 ∧ Nat.totient 30 = 8) ∧
    (gramA4Six.IsSymm ∧
      (∀ i, gramA4Six i i = 2) ∧
      (gramA4Six.map (Int.cast : ℤ → ℝ)).PosDef ∧
      Fintype.card (Fin 6 × Fin 4) = 24 ∧
      gramA4Six.det = 5 ^ 6 ∧
      gramA4Six.det ≠ 1) :=
  UniversalRelativityCert.Lattices.FirstReturnDegree30Uniqueness.first_return_degree30_uniqueness_headline
end

section
open UniversalRelativityCert.Arithmetic.FreeAntipodalSpinorGapAndKramers
/-- **Proved:** Re-exports `free_antipodal_spinor_gap_and_kramers_headline` unconditionally.
**Intuition:** Certifies the `SU(2)`-invariant free `J`-antipodal spinor mass gap, exact Kramers
orthogonality and maximal rest mass, and multiplicative vs. additive symmetrised weights. -/
@[unconditional]
theorem pillar3_free_antipodal_spinor_gap_and_kramers :
    (∀ u : Spinor, jLift (jLift u) = -u) ∧
    (∀ (u v : Spinor), u ≠ 0 → v = jLift u → jLift v = -u ∧ u ≠ jLift v) ∧
    (∀ (g : Matrix (Fin 2) (Fin 2) ℂ), gᴴ * g = 1 → g.det = 1 →
      ∀ u : Spinor, matAct g (jLift u) = jLift (matAct g u) ∧
        spinNormSq (matAct g u) = spinNormSq u) ∧
    (∀ (V : Type) [Fintype V] [Nonempty V] (w : V → V → ℝ) (adj : V → V → Prop)
      [DecidableRel adj] (Vp : Finset V) (ι : V → V),
      (∀ u v : V, Relation.ReflTransGen adj u v) →
      (∀ u v : V, adj u v → 0 < w u v) →
      (∀ d : V, ι d ∈ Vp ↔ d ∉ Vp) →
      ∀ Ψ : V → Spinor, (∀ d ∈ Vp, Ψ (ι d) = jLift (Ψ d)) → Ψ ≠ 0 →
        0 < bundleEnergy w adj Ψ) ∧
    (∀ (n : ℕ) (Θ : (Fin n → ℂ) → (Fin n → ℂ)),
      (∀ a b : Fin n → ℂ, vecInner (Θ a) (Θ b) = star (vecInner a b)) →
      (∀ a : Fin n → ℂ, Θ (Θ a) = -a) →
      ∀ φ : Fin n → ℂ, vecInner φ (Θ φ) = 0) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (Vp : Finset V) (ι : V → V),
      (∀ d : V, ι (ι d) = d) →
      (∀ d : V, ι d ∈ Vp ↔ d ∉ Vp) →
      (∀ φ : V → ℂ, kramersOp Vp ι (kramersOp Vp ι φ) = -φ ∧
        hInnerV φ (kramersOp Vp ι φ) = 0) ∧
      (∀ (φ : V → ℂ), φ ≠ 0 →
        (∀ d : V, pAvg Vp ι φ (ι d) = pAvg Vp ι φ d) ∧
        (∑ d : V, pAvg Vp ι φ d = 1) ∧
        (∀ s : V → Spinor, (∀ d : V, blochVec (s (ι d)) = -blochVec (s d)) →
          meanBloch (pAvg Vp ι φ) s = 0 ∧ mRestSq (pAvg Vp ι φ) s = 1))) ∧
    ((∀ {N d β : ℕ}, Squarefree N → d ∣ N →
        wSym β N d = (Nat.totient N : ℝ) / (N : ℝ) ^ β) ∧
      (∀ (w : ℕ → ℝ) {N d : ℕ}, N ≠ 0 → d ∣ N → wAdd w N (N / d) = wAdd w N d) ∧
      wAdd (wBeta 2) 30 2 = 257 / 1800 ∧
      wAdd (wBeta 2) 30 3 = 59 / 450 ∧
      wAdd (wBeta 2) 30 2 ≠ wAdd (wBeta 2) 30 3) ∧
    (∀ Ψ : Fin 6 → Spinor, (∀ d ∈ hexHalf, Ψ (hexInv d) = jLift (Ψ d)) →
      (2 - Real.sqrt 2) * ∑ v : Fin 6, spinNormSq (Ψ v) ≤
        (1 / 2 : ℝ) * bundleEnergy (fun _ _ => 1) hexAdj Ψ) ∧
    2 - Real.sqrt 2 < 1 :=
  UniversalRelativityCert.Arithmetic.FreeAntipodalSpinorGapAndKramers.free_antipodal_spinor_gap_and_kramers_headline
end

section
open UniversalRelativityCert.Arithmetic.UniversalIdempotentAnd2310Uniqueness
open scoped Classical
/-- **Proved:** Re-exports `universal_idempotent_and_2310_uniqueness_headline` unconditionally.
**Intuition:** Certifies the universal prime-power `iff` criterion for fixed-subgroup idempotents
in `ZMod N` and the all-primorial uniqueness of `P₅ = 2310` for `b = 11`. -/
@[unconditional]
theorem pillar3_universal_idempotent_and_2310_uniqueness :
    (∀ {N : ℕ}, N ≠ 0 → ∀ a : ℤ,
      HasFixIdem N a ↔
        ∀ p : ℕ, p.Prime → p ∣ N →
          (¬ ((p : ℤ) ∣ (a - 1)) ∨ ((p ^ (N.factorization p) : ℕ) : ℤ) ∣ (a - 1))) ∧
    (∀ {N : ℕ} {a : ℤ} {e₁ e₂ : ZMod N},
      e₁ * e₁ = e₁ → (∀ z : ZMod N, e₁ * z = z ↔ (a : ZMod N) * z = z) →
      e₂ * e₂ = e₂ → (∀ z : ZMod N, e₂ * z = z ↔ (a : ZMod N) * z = z) →
      e₁ = e₂) ∧
    (∀ {N : ℕ}, Squarefree N → ∀ a : ℤ, HasFixIdem N a) ∧
    ((∀ k : ℕ, ¬ HasFixIdem 4620 ((11 : ℤ) ^ (2 * k + 1))) ∧
      ((4081 : ZMod 4620) * (4081 : ZMod 4620) = (4081 : ZMod 4620) ∧
        ∀ z : ZMod 4620,
          (4081 : ZMod 4620) * z = z ↔ (((11 : ℤ) ^ 2 : ℤ) : ZMod 4620) * z = z)) ∧
    ((∀ k : ℕ, HasFixIdem 6930 ((11 : ℤ) ^ (2 * k + 1))) ∧
      ¬ HasFixIdem 6930 ((11 : ℤ) ^ 2)) ∧
    (¬ HasFixIdem 11550 ((11 : ℤ) ^ 1) ∧
      ¬ HasFixIdem 11550 ((11 : ℤ) ^ 3) ∧
      ¬ HasFixIdem 11550 ((11 : ℤ) ^ 2) ∧
      ((4851 : ZMod 11550) * (4851 : ZMod 11550) = (4851 : ZMod 11550) ∧
        ∀ z : ZMod 11550,
          (4851 : ZMod 11550) * z = z ↔ (((11 : ℤ) ^ 5 : ℤ) : ZMod 11550) * z = z)) ∧
    (HasFixIdem 16170 ((11 : ℤ) ^ 1) ∧
      ¬ HasFixIdem 16170 ((11 : ℤ) ^ 3) ∧
      HasFixIdem 16170 ((11 : ℤ) ^ 5) ∧
      ((15631 : ZMod 16170) * (15631 : ZMod 16170) = (15631 : ZMod 16170) ∧
        ∀ z : ZMod 16170,
          (15631 : ZMod 16170) * z = z ↔ (((11 : ℤ) ^ 2 : ℤ) : ZMod 16170) * z = z)) ∧
    ((∀ k : ℕ, HasFixIdem 25410 ((11 : ℤ) ^ (2 * k + 1))) ∧
      ((11011 : ZMod 25410) * (11011 : ZMod 25410) = (11011 : ZMod 25410) ∧
        ∀ z : ZMod 25410,
          (11011 : ZMod 25410) * z = z ↔ (((11 : ℤ) ^ 2 : ℤ) : ZMod 25410) * z = z)) ∧
    ((∀ k : ℕ, ¬ HasFixIdem 120 ((11 : ℤ) ^ (2 * k + 1))) ∧
      ((1 : ZMod 120) * (1 : ZMod 120) = (1 : ZMod 120) ∧
        ∀ z : ZMod 120,
          (1 : ZMod 120) * z = z ↔ (((11 : ℤ) ^ 2 : ℤ) : ZMod 120) * z = z)) ∧
    (∀ p : ℕ, p.Prime → (isAlways11 p ↔ p = 2 ∨ p = 5)) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ S →
      (S.filter isAlways11).card = 2 ∧ 3 ≤ (S.filter isNever11).card) ∧
    (firstPrimes 5).prod id = 2310 ∧
    (∀ {n : ℕ}, 1 ≤ n →
      (((firstPrimes n).filter isAlways11).card = ((firstPrimes n).filter isNever11).card ∧
        1 ≤ ((firstPrimes n).filter isPeriodic11).card ↔ n = 5)) ∧
    (let P5 : Finset ℕ := {2, 3, 5, 7, 11};
      (P5.filter (isAlways 11)).card = 2 ∧ (P5.filter (isPeriodic 11)).card = 1 ∧
        (P5.filter (isNever 11)).card = 2 ∧
      (P5.filter (isAlways 15)).card = 2 ∧ (P5.filter (isPeriodic 15)).card = 1 ∧
        (P5.filter (isNever 15)).card = 2 ∧
      (P5.filter (isAlways 23)).card = 2 ∧ (P5.filter (isPeriodic 23)).card = 1 ∧
        (P5.filter (isNever 23)).card = 2 ∧
      (∀ b ∈ ({11, 15, 23} : Finset ℕ), hasPartition2310_11 b ↔ b = 11) ∧
      (∀ b ∈ ({11, 15, 23} : Finset ℕ), 11 ≤ b)) :=
  UniversalRelativityCert.Arithmetic.UniversalIdempotentAnd2310Uniqueness.universal_idempotent_and_2310_uniqueness_headline
end

section
open UniversalRelativityCert.Arithmetic.MalcevProjectionAnd3AdicTower
/-- **Proved:** Re-exports `malcev_projection_and_3adic_tower_headline` unconditionally.
**Intuition:** Certifies the odd-prime half-inverse `e_j = (3^j - 1)/2`, exact translation
recovery, multiplicative idempotent Mal'cev projection, return semigroup, and `3^j`-adic
projective refinement compatibility (contrasted against even-modulus collisions). -/
@[unconditional]
theorem pillar3_malcev_projection_and_3adic_tower :
    (∀ j : ℕ, 2 * ej j + 1 = 3 ^ j ∧ ej (j + 1) = ej j + 3 ^ j ∧
      ((-2 : ZMod (3 ^ j)) * (ej j : ZMod (3 ^ j))) = 1) ∧
    (∀ (j r : ℕ) (U : Type) [Group U] (A : SDAction j r U) (g : SD j r U A),
      delta g = ⟨(-2 : ZMod (3 ^ j)) • g.t, 1⟩ ∧
      recoverT g = ⟨g.t, 1⟩ ∧
      malcevProj g = ⟨0, g.u⟩ ∧
      malcevProj (malcevProj g) = malcevProj g ∧
      recoverT g * malcevProj g = g) ∧
    (∀ (j r : ℕ) (U : Type) [Group U] (A : SDAction j r U) (g₁ g₂ : SD j r U A),
      malcevProj (g₁ * g₂) = malcevProj g₁ * malcevProj g₂) ∧
    (∀ (j r : ℕ) (U : Type) [Group U] (A : SDAction j r U) (u : U),
      Nat.card {g : SD j r U A // (malcevProj g).u = u} = 3 ^ (r * j)) ∧
    (∀ (j r : ℕ) (U : Type) [Group U] (A : SDAction j r U) (m n : ℕ) (g : SD j r U A),
      returnOp m (returnOp n g) = returnOp (m * n) g) ∧
    (∀ (j r : ℕ) (U : Type) [Group U] (A_hi : SDAction (j + 1) r U) (A_lo : SDAction j r U),
      CompatibleAction A_hi A_lo →
      ∀ (n : ℕ) (g : SD (j + 1) r U A_hi),
        redSD (A_lo := A_lo) (recoverT g) = recoverT (redSD (A_lo := A_lo) g) ∧
        redSD (A_lo := A_lo) (malcevProj g) = malcevProj (redSD (A_lo := A_lo) g) ∧
        redSD (A_lo := A_lo) (returnOp n g) = returnOp n (redSD (A_lo := A_lo) g)) ∧
    (∀ j r : ℕ, CompatibleAction (signAction (j + 1) r) (signAction j r)) ∧
    (((-2 : ZMod 2) * 0 = (-2 : ZMod 2) * ((2 / 2 : ℕ) : ZMod 2) ∧ (0 : ZMod 2) ≠ ((2 / 2 : ℕ) : ZMod 2)) ∧
      ((-2 : ZMod 4) * 0 = (-2 : ZMod 4) * ((4 / 2 : ℕ) : ZMod 4) ∧ (0 : ZMod 4) ≠ ((4 / 2 : ℕ) : ZMod 4)) ∧
      ((-2 : ZMod 6) * 0 = (-2 : ZMod 6) * ((6 / 2 : ℕ) : ZMod 6) ∧ (0 : ZMod 6) ≠ ((6 / 2 : ℕ) : ZMod 6))) ∧
    (((-2 : ZMod 9) * (1 : ZMod 9)) * (1 : ZMod 9) = (7 : ZMod 9) ∧ (7 : ZMod 9) ≠ (1 : ZMod 9)) ∧
    (∃ g₁ g₂ : SD 1 1 (Multiplicative (ZMod 2)) (signAction 1 1),
      (g₁ * g₂) * tau (g₁ * g₂) ≠ (g₁ * tau g₁) * (g₂ * tau g₂)) :=
  UniversalRelativityCert.Arithmetic.MalcevProjectionAnd3AdicTower.malcev_projection_and_3adic_tower_headline
end

section
open UniversalRelativityCert.Physics.E8RealFormSquareAndSM12
/-- **Proved:** Re-exports `e8_real_form_square_and_sm12_headline` unconditionally.
**Intuition:** Certifies the distributed `A₄(D) ⊕ A₄(B)` split inside the `E₈` Klein-four
real-form square yielding the `12`-dim `su(3)_c ⊕ su(2)_L ⊕ u(1)_Y` subalgebra and `sin²θ_W = 3/8`. -/
@[unconditional]
theorem pillar5_e8_real_form_square_and_sm12 :
    Fintype.card E8RootIdx = 240 ∧
    (∀ i j : Fin 4, ip4 (D i) (B j) = 0) ∧
    Matrix.of (fun i j : Fin 4 => ip4 (D i) (D j) / 4) = A4Cartan ∧
    Matrix.of (fun i j : Fin 4 => ip4 (B i) (B j) / 4) = A4Cartan ∧
    A4Cartan.det = 5 ∧
    rA = D 0 + D 1 ∧
    rC = B 1 + B 2 + B 3 ∧
    ip4 rA rC = 0 ∧
    (let nPP := (Finset.univ.filter fun α : E8RootIdx => signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = 1).card
     let nPM := (Finset.univ.filter fun α : E8RootIdx => signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = -1).card
     let nMP := (Finset.univ.filter fun α : E8RootIdx => signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = 1).card
     let nMM := (Finset.univ.filter fun α : E8RootIdx => signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = -1).card
     nPP = 64 ∧ nPM = 64 ∧ nMP = 64 ∧ nMM = 48 ∧
     (nPP + 8) + nPM + nMP + nMM = 248 ∧
     (0 : ℤ) - ((nPP + 8) + nPM + nMP + nMM) = -248 ∧
     ((nMP + nMM : ℤ) - ((nPP + 8) + nPM)) = -24 ∧
     ((nPM + nMM : ℤ) - ((nPP + 8) + nMP)) = -24 ∧
     ((nPM + nMP : ℤ) - ((nPP + 8) + nMM)) = 8) ∧
    VM ^ 5 = 1 ∧
    VM ≠ 1 ∧
    VM.det = 1 ∧
    VMᵀ * VM = 1 ∧
    Module.finrank ℚ (LinearMap.ker (VM.mulVecLin - LinearMap.id)) = 4 ∧
    a4BList.length = 20 ∧
    (∀ α : E8RootIdx,
      (∀ k : Fin 5, signOf (rAOrb k) (rootVec2 α) = 1) ↔
      isA4BRoot (rootVec2 α)) ∧
    colourList.length = 6 ∧
    weakList.length = 2 ∧
    g12List.length = 8 ∧
    (∀ r ∈ a4BList, signOf rC r = 1 ↔ r ∈ g12List) ∧
    (g12List.filter fun r => signOf mB01 r == 1).length = 4 ∧
    (∀ r ∈ g12List, ∀ s ∈ g12List, isE8Root2 (r + s) → r + s ∈ g12List) ∧
    (∀ r ∈ colourList, ∀ s ∈ colourList, isE8Root2 (r + s) → r + s ∈ colourList) ∧
    (∀ r ∈ weakList, ∀ s ∈ weakList, ¬ isE8Root2 (r + s)) ∧
    (∀ r ∈ colourList, ∀ s ∈ weakList, ip4 r s = 0 ∧ ¬ isE8Root2 (r + s)) ∧
    sixY ∈ Submodule.span ℚ (Set.range Bq) ∧
    (∀ r ∈ g12List, dotProduct sixY (fun i => (r i : ℚ) / 2) = 0) ∧
    dotProduct T3gen T3gen = 1 / 2 ∧
    dotProduct Ygen Ygen = 5 / 6 ∧
    dotProduct T3gen T3gen / (dotProduct T3gen T3gen + dotProduct Ygen Ygen) = 3 / 8 ∧
    (a4BList.filter fun r => decide (dotProduct sixY (fun i => (r i : ℚ) / 2) = -5)).length = 6 ∧
    (a4BList.filter fun r => decide (dotProduct sixY (fun i => (r i : ℚ) / 2) = 0)).length = 8 ∧
    (a4BList.filter fun r => decide (dotProduct sixY (fun i => (r i : ℚ) / 2) = 5)).length = 6 ∧
    (12 : ℚ) / 120 = 1 / 10 ∧
    (8 : ℚ) / 120 = 1 / 15 :=
  UniversalRelativityCert.Physics.E8RealFormSquareAndSM12.e8_real_form_square_and_sm12_headline
end

section
open UniversalRelativityCert.Physics.ComplementaryChargeD4AndWeighting
/-- **Proved:** Re-exports `complementary_charge_d4_and_weighting_headline` unconditionally.
**Intuition:** Certifies complementary charges `Q_em`, `B - L`, the regular `16`-cell generating
`D₄^rel ⊥ D₄^inv ⊂ E₈`, and the universal equal-weighting `iff` (`w₀ = w₂ = w₃ = 1/3`). -/
@[unconditional]
theorem pillar5_complementary_charge_d4_and_weighting :
    (∀ i j : Fin 5, ipE8 (u i) (u j) = (if i = j then 1 else 0) - 1 / 5) ∧
    (q3 = q3Exp ∧ q11 = q11Exp ∧ sixYB2 = (3 : ℚ) • (q3 + q11)) ∧
    (Pex * Pex = Pex ∧ Pexᵀ = Pex ∧ Pex.trace = 4 ∧ Omega = (2 : ℚ) • Pex - 1 ∧
      Omega * Omega = 1) ∧
    (q3 + Omega.mulVec q3 = Qem ∧ q11 + Omega.mulVec q11 = QemPrime ∧
      Qem + QemPrime = (1 / 3 : ℚ) • blVec ∧ Qem - QemPrime = toQ rA + toQ rC ∧
      ipE8 Qem Qem = 4 / 3 ∧ ipE8 YPS YPS = 5 / 6) ∧
    ((Finset.univ.filter zNeg).card = 128 ∧
      (Finset.univ.filter fun α : E8RootIdx => zNeg α ∧ (3 : ℚ) * ipE8 Qem (toQ (rootVec2 α)) = 0).card = 16) ∧
    (Function.Injective orb8 ∧
      (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ sqDistE8 (orb8 p.1) (orb8 p.2) = 2).card = 24 ∧
      (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ sqDistE8 (orb8 p.1) (orb8 p.2) = 4).card = 4) ∧
    (D4Cartan.det = 4 ∧ d4RelRoots.length = 24 ∧ d4InvRoots.length = 24 ∧
      (Finset.univ.filter fun α : E8RootIdx => isGexFixedInt (rootVec2 α)).card = 24 ∧
      ∀ a ∈ d4RelRoots, ∀ b ∈ d4InvRoots, ip4 a b = 0) ∧
    (∀ w0 w2 w3 : ℚ, w0 + w2 + w3 = 1 →
      let cw := w0 • u 0 + w2 • u 2 + w3 • u 3
      let qw := u 1 - cw
      let Qw := qw + Omega.mulVec qw
      ipE8 Qw (toQ c1) = 0 ∧ ipE8 Qw (toQ c2) = 0 ↔
        w0 = 1 / 3 ∧ w2 = 1 / 3 ∧ w3 = 1 / 3) :=
  UniversalRelativityCert.Physics.ComplementaryChargeD4AndWeighting.complementary_charge_d4_and_weighting_headline
end

section
open UniversalRelativityCert.Physics.ChevalleyLiftDichotomyQ8C2
/-- **Proved:** Re-exports `chevalley_lift_dichotomy_q8c2_headline` unconditionally.
**Intuition:** Certifies `Q₈ ≇ D₄`, `Q₈ × C₂ ≇ Q₈ ∘ C₄`, and the `ℂˣ`-torus commutator law
for Chevalley exchange lifts along `r_A - r_C`. -/
@[unconditional]
theorem pillar5_chevalley_lift_dichotomy_q8c2 :
    IsEmpty (Q8 ≃* D4) ∧
    IsEmpty (Q8xC2 ≃* Q8oC4) ∧
    (Q8xC2.omega * Q8xC2.omega = 1 ∧ ∀ x : Q8xC2, Q8xC2.omega * x = x * Q8xC2.omega) ∧
    (Q8oC4.omega * Q8oC4.omega = 1 ∧ Q8oC4.g0 * Q8oC4.omega ≠ Q8oC4.omega * Q8oC4.g0) ∧
    (∀ k : Fin 3, pairX k + pairY k = rA - rC) ∧
    (∀ k : Fin 3,
      pairW (pairX k) (pairY k) rA = rC ∧
      pairW (pairX k) (pairY k) rC = rA ∧
      pairW (pairX k) (pairY k) (rA - rC) = -(rA - rC)) ∧
    (∀ (k : Fin 3) (t s : ℂˣ) (α : Vec8),
      4 ∣ ip4 (pairX k) α → 4 ∣ ip4 (pairY k) α →
      (torusH (pairX k) t α * torusH (pairY k) s α) *
        (torusH (-(pairX k)) t α * torusH (-(pairY k)) s α) = 1) ∧
    (∀ (k : Fin 3) (t s : ℂˣ),
      torusH (pairX k) t rC * torusH (pairY k) s rC = (t * s)⁻¹ ∧
      torusH (pairX k) t rA * torusH (pairY k) s rA = t * s) ∧
    (∀ (a b : Fin 3) (ta sa tb sb : ℂˣ) (α : Vec8),
      4 ∣ ip4 (pairX a) α → 4 ∣ ip4 (pairY a) α →
      4 ∣ ip4 (pairX b) α → 4 ∣ ip4 (pairY b) α →
      let h := fun r u => torusH r u α
      (h (pairX a) ta * h (pairY a) sa) *
      (h (-(pairY b)) tb * h (-(pairX b)) sb) *
      (h (-(pairY a)) ta⁻¹ * h (-(pairX a)) sa⁻¹) *
      (h (pairX b) tb⁻¹ * h (pairY b) sb⁻¹) =
      h (rA - rC) ((ta * sa) / (tb * sb))) ∧
    (∀ u : ℂˣ,
      (∀ α : Vec8, 4 ∣ ip4 (rA - rC) α → (torusH (rA - rC) u α) ^ 2 = 1) ↔
        u = 1 ∨ u = -1) ∧
    (∀ n : ℕ, 1 ≤ n → (4 : ℂ) ^ n ≠ 1) :=
  UniversalRelativityCert.Physics.ChevalleyLiftDichotomyQ8C2.chevalley_lift_dichotomy_q8c2_headline
end

section
open UniversalRelativityCert.Physics.RadialGaugeH3And2PNTest
/-- **Proved:** Re-exports `radial_gauge_h3_and_2pn_test_headline` unconditionally.
**Intuition:** Certifies the exact `ℍ³` Klein–Poincaré correspondence for `H₁`, radial-gauge
Hermitian breaking, and exact 2PN–3PN isotropic Schwarzschild separations. -/
@[unconditional]
theorem pillar5_radial_gauge_h3_and_2pn_test :
    (H1ᴴ = H1 ∧ H1.det = 1 ∧ H1.trace = 7 / 3 ∧ H1.trace / 2 = 7 / 6) ∧
    (let r : ℝ := 1 / Real.sqrt 13
      let v : ℝ := Real.sqrt 13 / 7
      (1 + r ^ 2) / (1 - r ^ 2) = 7 / 6 ∧
      v ^ 2 = 1 - (6 / 7) ^ 2 ∧
      v / (1 + Real.sqrt (1 - v ^ 2)) = r ∧
      1 - r ^ 2 = 12 / 13) ∧
    ((7 / (4 * Real.sqrt 3)) ^ 2 = 49 / 48 ∧ (7 / (4 * Real.sqrt 3) : ℝ) ≠ 7 / 6) ∧
    (∀ r : ℝ, 0 < r → r < 1 →
      ((r + r⁻¹) / 2 = (1 + r ^ 2) / (1 - r ^ 2) ↔ r = Real.sqrt 2 - 1)) ∧
    (∀ r : ℝ, 0 < r → r ≠ 1 →
      ¬ ∃ H : Matrix (Fin 2) (Fin 2) ℂ,
        Hᴴ = H ∧
        (∀ z : Fin 2 → ℂ, z ≠ 0 → 0 < (star z ⬝ᵥ H.mulVec z).re) ∧
        (radLift 1)ᴴ * H * radLift 1 = H ∧
        (radLift r)ᴴ * H * radLift r = H) ∧
    (∀ u : ℝ, 0 ≤ u → u < 2 →
      blaschkeSpeed (u / 2) (-1) / blaschkeSpeed (u / 2) 1 = (1 - u / 2) / (1 + u / 2) ∧
      2 / blaschkeSpeed (u / 2) (-1) = 1 + u / 2) ∧
    (-(3 / 2 : ℚ) - (-(4 / 3 : ℚ)) = -(1 / 6 : ℚ) ∧ (3 / 2 : ℚ) - 2 = -(1 / 2 : ℚ)) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 2 →
      u ^ 2 / 16 ≤ 1 - (1 + Real.sqrt (1 - (u / 2) ^ 2)) / 2 ∧
      1 - (1 + Real.sqrt (1 - (u / 2) ^ 2)) / 2 ≤ u ^ 2 / 8) :=
  UniversalRelativityCert.Physics.RadialGaugeH3And2PNTest.radial_gauge_h3_and_2pn_test_headline
end

section
open UniversalRelativityCert.FoundingObject.KFoldBlaschkeTransferSpectrum
/-- **Proved:** Re-exports `kfold_blaschke_transfer_spectrum_headline` unconditionally.
**Intuition:** Proves for all `k ≥ 1` via Euler–Lagrange interpolation that the `k`-fold
Blaschke Ruelle transfer operator locks low modes `1 ≤ m ≤ k` into exact eigenmodes `(-q)^m`
and exposes the mixing term `(1 - q²) z` at degree `k + 1`. -/
@[unconditional]
theorem pillar1_kfold_blaschke_transfer_spectrum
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
  UniversalRelativityCert.FoundingObject.KFoldBlaschkeTransferSpectrum.kfold_blaschke_transfer_spectrum_headline
    hk hw hz hroot
end

section
open UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
/-- **Proved:** Re-exports `all_places_product_formula_and_gram_degeneracy_headline` unconditionally.
**Intuition:** Pairs the scalar adelic product formula and rational anti-collapse lower bound
with the exact `240 ∣ p⁴ - 1` degeneracy of compressed Gram matrices modulo `{2, 3, 5}` versus
the full-rank ambient identity minor. -/
@[unconditional]
theorem pillar3_all_places_product_formula_and_gram_degeneracy :
    (∀ (q : ℚˣ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport q ⊆ S →
        archLogNorm q + ∑ p ∈ S, padicLogNorm p q = 0 ∧
        |((q : ℚ) : ℝ)| * ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (q : ℚ))) = 1) ∧
    (archLogNorm twoUnit + ∑ p ∈ (∅ : Finset ℕ), padicLogNorm p twoUnit = Real.log 2 ∧
        archLogNorm twoUnit + ∑ p ∈ (∅ : Finset ℕ), padicLogNorm p twoUnit ≠ 0) ∧
    (∀ (q : ℚˣ) (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport q ⊆ S →
        (∀ p ∈ S, -(e p : ℤ) ≤ padicValRat p (q : ℚ)) →
        ∏ p ∈ S, (p : ℝ) ^ (-(e p : ℤ)) ≤ |((q : ℚ) : ℝ)|) ∧
    (∀ (q : ℚˣ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport q ⊆ S →
        (∀ p ∈ S, 0 ≤ padicValRat p (q : ℚ)) → 1 ≤ |((q : ℚ) : ℝ)|) ∧
    (∀ (a0 a1 : ℚ), a0 ≠ a1 → |a0| < 1 → |a1| < 1 →
        (szegoMatrix2Q a0 a1).det = szegoDet2Q a0 a1 ∧ 0 < szegoDet2Q a0 a1) ∧
    (∀ (m0 m1 : ℤ) (d : ℕ), m0 ≠ m1 → 0 < d → m0.natAbs < d → m1.natAbs < d →
        (1 : ℚ) / ((d : ℚ) ^ 2 * ((d : ℚ) ^ 2 - (m0 : ℚ) ^ 2) * ((d : ℚ) ^ 2 - (m1 : ℚ) ^ 2)) ≤
          szegoDet2Q ((m0 : ℚ) / (d : ℚ)) ((m1 : ℚ) / (d : ℚ))) ∧
    ((∀ p : ℕ, p.Prime → 5 < p → 240 ∣ (p ^ 4 - 1)) ∧
        Nat.gcd (7 ^ 4 - 1) (11 ^ 4 - 1) = 240) ∧
    (∀ q : ℤ,
        (H1 q).det = q ^ 2 - 1 ∧ (U1 q).det = 1 ∧ (V1 q).det = 1 ∧
        U1 q * H1 q * V1 q = Matrix.diagonal ![1, q ^ 2 - 1]) ∧
    (∀ q : ℤ,
        (H2 q).det = q ^ 2 * (q ^ 2 - 1) ^ 2 ∧ (U2 q).det = -1 ∧ (V2 q).det = -1 ∧
        U2 q * H2 q * V2 q = Matrix.diagonal ![1, q ^ 2 - 1, q ^ 2 * (q ^ 2 - 1)]) ∧
    (∀ (p ℓ : ℕ), p.Prime → 5 < p → ℓ ∈ ({2, 3, 5} : Finset ℕ) →
        (H1R ((p : ZMod ℓ) ^ 2)).det = 0 ∧
        (![(1 : ZMod ℓ), -((p : ZMod ℓ) ^ 2)] : Fin 2 → ZMod ℓ) ≠ 0 ∧
        (H1R ((p : ZMod ℓ) ^ 2)).mulVec ![(1 : ZMod ℓ), -((p : ZMod ℓ) ^ 2)] = 0) ∧
    (H1R ((11 : ZMod 7) ^ 2)).det ≠ 0 ∧
    (∀ (ℓ : ℕ), ℓ ∈ ({2, 3, 5, 7} : Finset ℕ) →
        (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).det = 1 ∧
        ∀ v : Fin 2 → ZMod ℓ, (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).mulVec v = 0 → v = 0) ∧
    (∀ (G_inf : ℚˣ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport G_inf ⊆ S →
        ∀ (e g : ℕ → ℝ) (k δ g_tot : ℝ), 0 ≤ k →
        (∀ p ∈ S, padicLogNorm p G_inf ≤ 2 * e p + k * g p) →
        (∑ p ∈ S, e p ≤ δ) → (∑ p ∈ S, g p ≤ g_tot) →
        -2 * δ - k * g_tot ≤ archLogNorm G_inf) ∧
    (∀ (q : ℤ) (k : ℕ), 1 ≤ k →
        ∃ U V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ,
          (U.det = 1 ∨ U.det = -1) ∧ (V.det = 1 ∨ V.det = -1) ∧
          U * restrictedGram q k * V = Matrix.diagonal (smithDiagH q k)) ∧
    (∀ (p k : ℕ), 2 ≤ p →
        (Matrix.of (fun i j : Fin (k + 1) =>
          if p ^ j.val ∣ ((residualGeneratorPair p k i).1).1.val ∧
             p ^ (k - j.val) ∣ ((residualGeneratorPair p k i).2).2.val
          then (1 : ℤ) else 0)) = 1) ∧
    (∀ (a b : ℂ), ‖a‖ < 1 → ‖b‖ < 1 →
        1 - a * star b ≠ 0 ∧ ‖(a - b) / (1 - a * star b)‖ ^ 2 < 1) ∧
    (∀ (m : ℕ), 1 ≤ m →
        let u₁ : ℝ := Real.sqrt 2 - 1; let u₂ : ℝ := -Real.sqrt 2 - 1
        (u₁ ^ m * u₂ ^ m = (-1 : ℝ) ^ m) ∧
        (0 < (u₁ ^ m) ^ 2 ∧ (u₁ ^ m) ^ 2 < (1 / 4 : ℝ) ^ m) ∧ (1 < |u₂ ^ m|)) :=
  UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy.all_places_product_formula_and_gram_degeneracy_headline
end

section
open UniversalRelativityCert.Physics.OverlappingTripleHolonomyAndCurvature
/-- **Proved:** Re-exports `overlapping_triple_holonomy_and_curvature_headline` unconditionally.
**Intuition:** Establishes the exact `ℍ³` Wigner–Gauss–Bonnet closed form, factor-`128`
commutator norm, non-ultralocal curvature equivalence with collinear blindness control, and
exact `O(u²)` versus `O(u⁴)` post-Newtonian order separation. -/
@[unconditional]
theorem pillar5_overlapping_triple_holonomy_and_curvature :
    (∀ r1 r2 c s : ℝ, |r1| < 1 → |r2| < 1 → c ^ 2 + s ^ 2 = 1 →
      wignerTr r1 r2 c ^ 2 + (2 * r1 * r2 * s / Real.sqrt (denomSq r1 r2 c)) ^ 2 = 4 ∧
      Real.tan (thetaWig r1 r2 c s / 2) = r1 * r2 * s / (1 - r1 * r2 * c) ∧
      2 * Real.cos (thetaWig r1 r2 c s / 2) = wignerTr r1 r2 c) ∧
    (((H1 - (7 / 6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (H2 - (7 / 6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace /
      (2 * (13 / 36 : ℂ)) = (7 / 13 : ℂ) ∧
     wignerTr (1 / Real.sqrt 13) (1 / Real.sqrt 13) (7 / 13) = 162 / Real.sqrt 6591 ∧
     wignerTr (1 / Real.sqrt 13) (1 / Real.sqrt 13) (7 / 13) = 54 * Real.sqrt 39 / 169 ∧
     frobNormSq2 (H1 * H2 - H2 * H1) = 20 / 27) ∧
    (∀ r1 r2 c s : ℝ, ∀ n1 n2 : Fin 3 → ℝ,
      |r1| < 1 → |r2| < 1 →
      n1 0 ^ 2 + n1 1 ^ 2 + n1 2 ^ 2 = 1 →
      n2 0 ^ 2 + n2 1 ^ 2 + n2 2 ^ 2 = 1 →
      n1 0 * n2 0 + n1 1 * n2 1 + n1 2 * n2 2 = c →
      c ^ 2 + s ^ 2 = 1 →
      frobNormSq2 (hyperbMat r1 n1 * hyperbMat r2 n2 - hyperbMat r2 n2 * hyperbMat r1 n1) =
        128 * r1 ^ 2 * r2 ^ 2 * s ^ 2 / ((1 - r1 ^ 2) ^ 2 * (1 - r2 ^ 2) ^ 2) ∧
      (frobNormSq2 (hyperbMat r1 n1 * hyperbMat r2 n2 - hyperbMat r2 n2 * hyperbMat r1 n1) = 0 ↔
        r1 * r2 * s = 0) ∧
      (wilsonDefect r1 r2 c = 0 ↔ r1 * r2 * s = 0)) ∧
    (wilsonDefect (1 / 2) (1 / 3) 1 = 0 ∧
     0 < (1 - (1 + Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) / 2) +
         (1 - (1 + Real.sqrt (1 - (1 / 3 : ℝ) ^ 2)) / 2)) ∧
    (∀ c s u : ℝ, c ^ 2 + s ^ 2 = 1 → |u| < 2 →
      Real.tan (thetaWig (u / 2) (u / 2) c s / 2) -
          ((s / 4) * u ^ 2 + (c * s / 16) * u ^ 4) =
        (c ^ 2 * s / 64) * u ^ 6 / (1 - c * u ^ 2 / 4) ∧
      u ^ 2 / 16 ≤ entropyDeficit (u / 2)) :=
  UniversalRelativityCert.Physics.OverlappingTripleHolonomyAndCurvature.overlapping_triple_holonomy_and_curvature_headline
end

section
open UniversalRelativityCert.Physics.E8LorentzAndSMCentralizerDescent
/-- **Proved:** Re-exports `e8_lorentz_and_sm_centralizer_descent_headline` unconditionally.
**Intuition:** Certifies the explicit `240`-root `E₈` torus survival descent `240 → 24` (`D₄`),
pointwise invariance of `SU(3)_c`, `Q_em`, and `B - L`, the `so(1, 3)` Lorentz Killing matrix,
and the `E₈(-24)` real-form signature ledger separating Lorentz from compact `so(4)`. -/
@[unconditional]
theorem pillar5_e8_lorentz_and_sm_centralizer_descent :
    (e8Roots.length = 240 ∧ e8Roots.Nodup ∧
      (∀ α ∈ e8Roots, ip4 α α = 8 ∧ 4 ∣ sum8 α ∧ Even (sum8 α))) ∧
    (e8Roots.countP (survivesEq0 0) = 240 ∧ e8Roots.countP (survivesEq0 1) = 84 ∧
      e8Roots.countP (survivesEq0 2) = 60 ∧ e8Roots.countP (survivesEq0 3) = 40 ∧
      e8Roots.countP (survivesEq0 4) = 24 ∧
      (∀ r ∈ [0, 1, 2, 3, 4], ∀ α ∈ e8Roots, survivesMod3 r α = survivesEq0 r α)) ∧
    (d4Roots.length = 24 ∧ d4Roots.Nodup ∧
      (∀ c ∈ colourRoots6, c ∈ d4Roots ∧ (∀ a : Fin 4, ip4 c (vOrd a) = 0) ∧
        (∀ k : Fin 3, Wcol k c = c) ∧ ip4 c Qem3 = 0 ∧ ip4 c BmL3 = 0) ∧
      (∀ k : Fin 3, Wcol k Qem3 = Qem3 ∧ Wcol k BmL3 = BmL3)) ∧
    (K13 = Matrix.diagonal ![-4, -4, -4, 4, 4, 4] ∧ K13.det = -4096 ∧
      K04 = Matrix.diagonal ![-4, -4, -4, -4, -4, -4] ∧ K04.det = 4096 ∧ K04 ≠ K13) ∧
    (soSig 9 3 = ⟨66, 27, 39⟩ ∧ soSig 3 3 = ⟨15, 9, 6⟩ ∧ soSig 1 3 = ⟨6, 3, 3⟩ ∧
      soSig 9 2 = ⟨55, 18, 37⟩ ∧ soSig 8 2 = ⟨45, 16, 29⟩ ∧
      soSig 7 2 = ⟨36, 14, 22⟩ ∧ soSig 6 2 = ⟨28, 12, 16⟩ ∧
      soSig 11 2 = ⟨78, 22, 56⟩ ∧ sl3SplitSig ≠ su3CompactSig) :=
  UniversalRelativityCert.Physics.E8LorentzAndSMCentralizerDescent.e8_lorentz_and_sm_centralizer_descent_headline
end

section
open UniversalRelativityCert.Physics.SO10AnomaliesAndGenerationAction
/-- **Proved:** Re-exports `so10_anomalies_and_generation_action_headline` unconditionally.
**Intuition:** Verifies exact cancellation of all nine gauge/gravitational anomalies on one `16`
of `SO(10)` alongside three sharp negative controls and the faithful order-`72` `C₃² ⋊ Q₈`
generation action on `4`-dimensional `M₁₆`. -/
@[unconditional]
theorem pillar5_so10_anomalies_and_generation_action :
    (totalDim so10Rep16 = 16 ∧
      anomSU3Cube so10Rep16 = 0 ∧ anomSU3SqY so10Rep16 = 0 ∧ anomSU2SqY so10Rep16 = 0 ∧
      anomYCube so10Rep16 = 0 ∧ anomGravSqY so10Rep16 = 0 ∧
      anomSU3SqBL so10Rep16 = 0 ∧ anomSU2SqBL so10Rep16 = 0 ∧
      anomBLCube so10Rep16 = 0 ∧ anomGravSqBL so10Rep16 = 0 ∧
      su2DoubletCount so10Rep16 = 4 ∧ Even (4 : ℕ) ∧
      trQemPow 1 so10Rep16 = 0 ∧ trQemPow 2 so10Rep16 = 16 / 3 ∧ trQemPow 3 so10Rep16 = 0) ∧
    (anomBLCube smRep15 = -1 ∧ anomGravSqBL smRep15 = -1 ∧
      anomGravSqY so10Rep16ShiftE = 1 / 6 ∧ anomYCube so10Rep16ShiftE = 127 / 216 ∧
      anomSU5Cube 4 3 = 1 ∧ anomSU3Cube oneSidedSlice50 = 1 ∧
      anomSU3SqY oneSidedSlice50 = -1 / 6 ∧ anomSU2SqY oneSidedSlice50 = 1 / 4 ∧
      anomGravSqY oneSidedSlice50 = 0 ∧ anomYCube oneSidedSlice50 = 5 / 36) ∧
    (Fintype.card GammaPW = 72 ∧ Function.Injective repGamma) ∧
    (Eis.ofRat (1 / 9 : ℚ) *
        ∑ p : ZMod 3 × ZMod 3, chiGamma ⟨p.1, p.2, 0⟩ * Eis.conj (chiGamma ⟨p.1, p.2, 0⟩) = 4 ∧
      (1 / 8 : ℚ) * ∑ q : Fin 8, (2 * chiQ8Irrep 4 q) ^ 2 = 4 ∧
      Eis.ofRat (1 / 72 : ℚ) * ∑ g : GammaPW, chiGamma g * Eis.conj (chiGamma g) = 1) ∧
    ((1 / 48 : ℚ) * ∑ q : Fin 8, ∑ s : Fin 6, (chiG1 q s) ^ 2 = 1) :=
  UniversalRelativityCert.Physics.SO10AnomaliesAndGenerationAction.so10_anomalies_and_generation_action_headline
end

section
open UniversalRelativityCert.Physics.NObserverCauchyBlaschkeCovolume
/-- **Proved:** Re-exports `n_observer_cauchy_blaschke_covolume_headline` unconditionally.
**Intuition:** Establishes the arbitrary-`n` Cauchy–Szegő–Pick covolume formula, exact
`n → n + 1` multiplicative recursion, injectivity positivity criterion, and `PSU(1, 1)` Möbius
invariance of pairwise Blaschke distances across coexisting observers. -/
@[unconditional]
theorem pillar5_n_observer_cauchy_blaschke_covolume :
    ((∀ {n : ℕ} (a : Fin n → ℂ), (∀ i, ‖a i‖ < 1) →
        (szegoMatrix a).det =
          (∏ i : Fin n, (((1 - ‖a i‖ ^ 2)⁻¹ : ℝ) : ℂ)) * (blaschkeProd a : ℂ) ∧
        (szegoNormMatrix a).det = (blaschkeProd a : ℂ)) ∧
      (∀ {n : ℕ} (a : Fin n → ℂ) (w : ℂ), (∀ i, ‖a i‖ < 1) → ‖w‖ < 1 →
        (szegoMatrix (mobiusPhi w ∘ a)).det =
          (szegoMatrix a).det *
            ∏ i : Fin n, (((‖1 - star w * a i‖ ^ 2 / (1 - ‖w‖ ^ 2) : ℝ) : ℂ)) ∧
        (szegoNormMatrix (mobiusPhi w ∘ a)).det = (szegoNormMatrix a).det) ∧
      ((szegoMatrix ![⟨6 / 5, 1 / 5⟩]).det = (-25 / 12 : ℂ))) ∧
    ((∀ g : ℕ, ∀ u : EvenWeightSub (2 * g + 1),
        (∀ v : EvenWeightSub (2 * g + 1), omegaF2 u v = 0) → u.1 = 0) ∧
      (∀ g : ℕ, 1 ≤ g → ∃ u : EvenWeightSub (2 * g), u.1 ≠ 0 ∧
        ∀ v : EvenWeightSub (2 * g), omegaF2 u v = 0) ∧
      (∀ g : ℕ, ∀ v x y : Fin (2 * g) → ℤ,
        omegaZ g (sympTransvection g v x) (sympTransvection g v y) = omegaZ g x y) ∧
      (∀ p g : ℕ, ∀ [NeZero p], ∀ ζ : ℂ, ζ ^ p = 1 →
        Fintype.card (HeisGroup p g) = p ^ (2 * g + 1) ∧
        (∀ (a b : Fin g → ZMod p) (ψ : (Fin g → ZMod p) → ℂ) (x : Fin g → ZMod p),
          shiftOp a (clockOp ζ b ψ) x =
            ζ ^ (∑ i : Fin g, a i * b i).val * clockOp ζ b (shiftOp a ψ) x))) ∧
    ((∀ {G : Type*} [Group G] {n : ℕ} (B : Fin n → Fin n → G),
        (∀ a b, B b a = (B a b)⁻¹) → ∀ i j k l : Fin n,
        faceHol B i j k * (B i j * faceHol B j l k * (B i j)⁻¹) *
          faceHol B i l j * faceHol B i k l = 1) ∧
      (faceHol avWitnessSL2 0 1 2 * (avBoost1 * faceHol avWitnessSL2 1 3 2 * avBoost1⁻¹) *
        faceHol avWitnessSL2 0 3 1 * faceHol avWitnessSL2 0 2 3 ≠ 1)) :=
  UniversalRelativityCert.Physics.NObserverCauchyBlaschkeCovolume.n_observer_cauchy_blaschke_covolume_headline
end

section
open UniversalRelativityCert.Physics.E8BaseFibreSeparationAndBianchi
/-- **Proved:** Re-exports `e8_base_fibre_separation_and_bianchi_headline` unconditionally.
**Intuition:** Proves that adjoining `u(1)_{B-L}` makes the centralizer of `G_SM` strictly
compact across all `E₈(-24)` embeddings, verifies `E₆ × A₂` branching and chiral-index
vanishing, and lifts triangle holonomy to the `4`-observer `ℍ³` tetrahedron Bianchi identity. -/
@[unconditional]
theorem pillar5_e8_base_fibre_separation_and_bianchi :
    ((entry_A_a_SM.der = ⟨suDim 3 2, suPos 3 2, suNeg 3 2, 0⟩ ∧
        entry_C_b_SM.der = ⟨suDim 4 1, suPos 4 1, suNeg 4 1, 0⟩ ∧
        entry_A_b_SM.amb.isCompact ∧ entry_C_a_SM.amb.isCompact ∧
        entry_A_a_SM_BL.amb.dim = 13 ∧ entry_A_a_SM_BL.amb.isCompact ∧
        entry_A_b_SM_BL.amb.dim = 17 ∧ entry_A_b_SM_BL.amb.isCompact ∧
        entry_C_a_SM_BL.amb.dim = 13 ∧ entry_C_a_SM_BL.amb.isCompact ∧
        entry_C_b_SM_BL.amb.dim = 17 ∧ entry_C_b_SM_BL.amb.isCompact) ∧
      (inSuEta (1 : Matrix (Fin 4) (Fin 4) ℂ) xComp4 ∧ Matrix.trace (xComp4 * xComp4) = -2 ∧
        inSuEta eta31 xNc31 ∧ ¬ inSuEta (1 : Matrix (Fin 4) (Fin 4) ℂ) xNc31 ∧
        Matrix.trace (xNc31 * xNc31) = 2 ∧
        inSuEta eta32 xNc32 ∧ ¬ inSuEta (1 : Matrix (Fin 5) (Fin 5) ℂ) xNc32 ∧
        Matrix.trace (xNc32 * xNc32) = 2 ∧
        inSuEta eta41 xNc41 ∧ ¬ inSuEta (1 : Matrix (Fin 5) (Fin 5) ℂ) xNc41 ∧
        Matrix.trace (xNc41 * xNc41) = 2)) ∧
    ((8 * 1 + 1 * 78 + 3 * 27 + 3 * 27 = 248) ∧
      (16 + 10 + 1 = 27 ∧ (16 : ℤ) * 1 + 10 * (-2) + 1 * 4 = 0) ∧
      (Fintype.card GammaPW = 72 ∧ (∑ g : GammaPW, chiNormSq g) = ⟨72, 0⟩) ∧
      (432 = 2 * 216 ∧ 216 = 27 * 8 ∧ 72 = 9 * 8)) ∧
    ((∀ (B : Fin 4 → Fin 4 → Matrix.SpecialLinearGroup (Fin 2) ℂ),
        (∀ a b, B b a = (B a b)⁻¹) →
        faceHol B 0 1 2 * ((B 0 1)⁻¹ * faceHol B 1 3 2 * B 0 1) *
          faceHol B 0 3 1 * faceHol B 0 2 3 = 1) ∧
      (faceHol witnessSL2 0 1 2 * (boost1 * faceHol witnessSL2 1 3 2 * boost1⁻¹) *
        faceHol witnessSL2 0 3 1 * faceHol witnessSL2 0 2 3 ≠ 1) ∧
      (∀ r : ℝ, r ^ 2 < 1 → HasDerivAt dh1Blaschke (dh1BlaschkeDeriv r) r) ∧
      (∀ r : ℝ, r ^ 2 < 1 → HasDerivAt potNegLog (potNegLogDeriv r) r)) :=
  UniversalRelativityCert.Physics.E8BaseFibreSeparationAndBianchi.e8_base_fibre_separation_and_bianchi_headline
end

section
open UniversalRelativityCert.Physics.ArbitraryRankDiscreteSeesawAndKMS
/-- **Proved:** Re-exports `arbitrary_rank_discrete_seesaw_and_kms_headline` unconditionally.
**Intuition:** Establishes arbitrary-rank `(k, r)` discrete Heisenberg–Weil seesaw adjointness
with uniform scalar `1`, level-`pn` commutator scaling (`p⁻⁴` overlap), and explicit non-zero
connected KMS correlation at `p = 3`. -/
@[unconditional]
theorem pillar5_arbitrary_rank_discrete_seesaw_and_kms
    {p k r n : ℕ} (hp : p.Prime) (hodd : p ≠ 2) [NeZero p]
    (A₁ B₁ A₂ B₂ : MatIdx p k r) (a b : ResPlane p × ResPlane p) (x y : Fin 4 → ℚ) :
    (weylW B₁ ∘ₗ weylT A₁ = chi p (frob B₁ A₁) • (weylT A₁ ∘ₗ weylW B₁)) ∧
    (opTrace ((weylW (-B₁) ∘ₗ weylT (-A₁)) ∘ₗ (weylT A₂ ∘ₗ weylW B₂)) =
      if A₁ = A₂ ∧ B₁ = B₂ then (p : ℂ) ^ (k * r) else 0) ∧
    (∀ f g : WeylVec p k r, innerVec (weylD A₁ B₁ f) g = innerVec f (weylD (-A₁) (-B₁) g)) ∧
    (weylD A₁ B₁ ∘ₗ weylD A₂ B₂ =
      chi p ((2 : ZMod p)⁻¹ * (frob B₁ A₂ - frob A₁ B₂)) • weylD (A₁ + A₂) (B₁ + B₂)) ∧
    (∃ c : ℂ, c = 1 ∧
      ∀ (θ : MatIdx p k r) (f₁ : (Fin k → ZMod p) → ℂ) (f₂ : (Fin r → ZMod p) → ℂ),
        (∑ v : Fin r → ZMod p, star (thetaLiftKR p θ f₁ v) * f₂ v) =
          c * (∑ u : Fin k → ZMod p, star (f₁ u) * thetaLiftRK p θ f₂ u)) ∧
    (((p * n : ℕ) : ℚ) * sympE ((p : ℚ)⁻¹ • x) ((p : ℚ)⁻¹ • y) =
      (n : ℚ) * sympE x y / (p : ℚ)) ∧
    (p ∣ n → ∀ e : ZMod p, chi p ((n : ZMod p) * e) = 1) ∧
    (projP4 a ∘ₗ projQ4 b ∘ₗ projP4 a = ((p : ℂ) ^ 4)⁻¹ • projP4 a) ∧
    (0 < 1 - ((p : ℚ) ^ 4)⁻¹) ∧
    (phiState (obsA * matT1) - phiState obsA * phiState matT1 = -(1 / 6 : ℂ) + (1 / 6 : ℂ) * zeta 3 ∧
      phiState (obsA * matT1) - phiState obsA * phiState matT1 ≠ 0) :=
  UniversalRelativityCert.Physics.ArbitraryRankDiscreteSeesawAndKMS.arbitrary_rank_discrete_seesaw_and_kms_headline
    hp hodd A₁ B₁ A₂ B₂ a b x y
end

section
open scoped Kronecker
open UniversalRelativityCert.Arithmetic.KMSCommutingNoGoAndMovingTwist
/-- **Proved:** Re-exports `kms_commuting_nogo_and_moving_twist_headline` unconditionally.
**Intuition:** Proves the extremal KMS commuting-register zero-correlation no-go, `m`-step
chained `1/m` suppression against unchained parallel controls, and fixed-ring trivial-time
rigidity versus continuous moving-twist transport. -/
@[unconditional]
theorem pillar3_kms_commuting_nogo_and_moving_twist :
    (∀ β : ℝ,
      Matrix.trace (waveAVGibbs β) = 1 ∧
      (∀ a : Matrix (Fin 3) (Fin 3) ℂ,
        traceState (waveAVGibbs β ⊗ₖ waveAVRegState)
          ((a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ waveAVRegObs)) -
        traceState (waveAVGibbs β ⊗ₖ waveAVRegState)
          (a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        traceState (waveAVGibbs β ⊗ₖ waveAVRegState)
          ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ waveAVRegObs) = 0)) ∧
    (∀ β : ℝ, 0 < β →
      traceState ((1 / 2 : ℂ) • (waveAVGibbs β ⊗ₖ matUnit 0 0 +
          waveAVGibbs (2 * β) ⊗ₖ matUnit 1 1))
        (((matUnit 0 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (matUnit 1 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) *
          ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ matUnit 1 1)) ≠
      traceState ((1 / 2 : ℂ) • (waveAVGibbs β ⊗ₖ matUnit 0 0 +
          waveAVGibbs (2 * β) ⊗ₖ matUnit 1 1))
        (((matUnit 1 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (gibbsShift (waveAVGibbs β) (waveAVGibbsInv β) (matUnit 0 1) ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℂ))) *
          ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ matUnit 1 1))) ∧
    (∀ (m : ℕ) (B : ℝ), 1 ≤ m → 0 < B → B < m →
      1 - Real.exp (-B) < 1 - (1 - B / m) ^ m ∧
      1 - (1 - B / m) ^ m ≤ B ∧
      (2 ≤ m → 1 - (1 - B / m) ^ m < B) ∧
      ((∑ _j ∈ Finset.range m, B) / m) / B = 1 ∧
      ((∑ _j ∈ Finset.range m, B) / m) / (B / m) = (m : ℝ)) ∧
    (∀ (m : ℕ) (B : ℚ),
      let L : ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun j => pythagRot (1 / ((j : ℚ) + 2))
      let Lt : ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun j => (1 - B / (m : ℚ)) • L j
      chainProd m L - chainProd m Lt = (1 - (1 - B / (m : ℚ)) ^ m) • chainProd m L ∧
      chainProd m Lt - chainProd m L =
        ∑ j ∈ Finset.range m, chainSuffix m j Lt * (Lt j - L j) * chainProd j L) ∧
    (∀ (r d : ℕ), 2 ≤ r → 1 ≤ d →
      let N : ℕ := (r ^ 2 - 1) * d
      3 ≤ N ∧ 0 < 2 * Real.sin (Real.pi / (N : ℝ)) ∧
      (∀ f : ℝ → ℂ, Continuous f → f 0 = 1 → (∀ t, f t ^ d = f t ^ (r ^ 2 * d)) →
        (∀ t, f t ≠ 0) → ∀ t, f t = 1)) ∧
    (∀ (d : ℕ) (lam : ℂ), (1 ^ 2 - 1) * d = 0 ∧ lam ^ d = lam ^ (1 ^ 2 * d)) ∧
    (movingTwist (2 * Real.pi / 3) (1 / 4 : ℝ) ≠ 1 ∧
      (movingTwist (2 * Real.pi / 3) (1 / 4 : ℝ)) ^ 3 ≠ 1) ∧
    (∀ (n p : ℕ) [NeZero p] (ζ : ℂ), ζ ^ p = 1 →
      ∀ (θ a : Fin n → ZMod p),
        weylTwist ζ θ * weylShift a * weylTwist ζ (-θ) =
          zmodChar ζ (zmodDot θ a) • weylShift a) :=
  UniversalRelativityCert.Arithmetic.KMSCommutingNoGoAndMovingTwist.kms_commuting_nogo_and_moving_twist_headline
end

section
open UniversalRelativityCert.Arithmetic.AllRankKirillovAndSpreadingEngine
/-- **Proved:** Re-exports `all_rank_kirillov_and_spreading_engine_headline` unconditionally.
**Intuition:** Establishes the all-rank mirabolic Kirillov model, exact cuspidal shear trace
`-1 / (q^{r-1} - 1)` versus link-dropped trivialisation, exterior-power invariant obstruction,
Bruhat survivor counts, and greedy `IsSpread` covering. -/
@[unconditional]
theorem pillar3_all_rank_kirillov_and_spreading_engine :
    (kirillovDim 2 2 = 1 ∧ kirillovDim 2 3 = 2 ∧ kirillovDim 3 2 = 3 ∧
     kirillovDim 3 3 = 16 ∧ kirillovDim 4 2 = 21 ∧ kirillovDim 5 2 = 315) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (r : ℕ), 2 ≤ r →
       ∀ (ψ : AddChar F ℂ), ψ.IsPrimitive → ∀ (h : Fin (r - 1) → F), h ≠ 0 →
       ∑ v ∈ Finset.univ.erase (0 : Fin (r - 1) → F), ψ (v ⬝ᵥ h) = -1 ∧
       (∑ v ∈ Finset.univ.erase (0 : Fin (r - 1) → F),
           (kirillovDim (r - 1) (Fintype.card F) : ℂ) * ψ (v ⬝ᵥ h)) /
         (kirillovDim r (Fintype.card F) : ℂ) =
         -1 / ((Fintype.card F ^ (r - 1) - 1 : ℕ) : ℂ)) ∧
    (∀ (r k : ℕ) (hr : 2 ≤ r), k ≤ r - 1 →
       Module.finrank ℂ (extShearInvariants (k := k) (by omega : 1 ≤ r)) =
         Nat.choose (r - 1) k ∧ 0 < Nat.choose (r - 1) k) ∧
    (∀ (r : ℕ) (w : Equiv.Perm (Fin r)),
       bruhatInvSurvives (fun _ => True) w ↔ w = Fin.revPerm) ∧
    (∀ (r : ℕ) (k : Fin (r - 1)),
       letI : DecidablePred (bruhatInvSurvives (fun i => i ≠ k)) := Classical.decPred _
       Fintype.card {w : Equiv.Perm (Fin r) // bruhatInvSurvives (fun i => i ≠ k) w} =
         Nat.choose r (k.val + 1)) ∧
    (∀ (r : ℕ), 1 ≤ r → ∀ (q : ℕ), 1 ≤ q →
       Fintype.card {w : Equiv.Perm (Fin r) // bruhatEndSurvives (fun _ => true) w} =
         2 ^ (r - 1) ∧
       ∑ B : Finset (Fin (r - 1)), (q - 1) ^ (B.card + 1) = (q - 1) * q ^ (r - 1)) ∧
    ((allPerms 4).filter (bruhatEndDropBool 4 1)).length = 9 ∧
    ((allPerms 5).filter (bruhatEndDropBool 5 1)).length = 14 :=
  UniversalRelativityCert.Arithmetic.AllRankKirillovAndSpreadingEngine.all_rank_kirillov_and_spreading_engine_headline
end

section
open UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
open UniversalRelativityCert.Arithmetic.AdelicPhaseCompatibility
/-- **Proved:** Re-exports `adelic_phase_compatibility_headline` unconditionally.
**Intuition:** Pairs the additive adelic phase product formula `∏_v ψ_v(x) = 1` with the
magnitude product formula, omitted-prime and wrong-sign controls, and the `Re(a) = 1/2`
isometric `p`-fold refinement law. -/
@[unconditional]
theorem pillar3_adelic_phase_compatibility :
    (∀ (x : ℚ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → x.den.primeFactors ⊆ S →
      archPsi x * ∏ p ∈ S, padicPsi p x = 1) ∧
    (∀ (x : ℚˣ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport x ⊆ S →
      (archLogNorm x + ∑ p ∈ S, padicLogNorm p x = 0) ∧
      (|((x : ℚ) : ℝ)| * ∏ p ∈ S, (p : ℝ) ^ (-(padicValRat p (x : ℚ) : ℝ)) = 1)) ∧
    (archPsi (1 / 2 : ℚ) = -1 ∧
      archPsi (1 / 2 : ℚ) * ∏ p ∈ (∅ : Finset ℕ), padicPsi p (1 / 2 : ℚ) ≠ 1) ∧
    (Complex.exp (2 * Real.pi * Complex.I * ((1 / 3 : ℚ) : ℂ)) * padicPsi 3 (1 / 3 : ℚ) ≠ 1 ∧
      archPsi (1 / 3 : ℚ) * padicPsi 3 (1 / 3 : ℚ) = 1) ∧
    (∀ (p : ℕ), 2 ≤ p → ∀ (a : ℂ), (p : ℝ) * ‖(p : ℂ) ^ (-a)‖ ^ 2 = 1 ↔ a.re = 1 / 2) :=
  UniversalRelativityCert.Arithmetic.AdelicPhaseCompatibility.adelic_phase_compatibility_headline
end

section
open UniversalRelativityCert.Arithmetic.AdelicPhaseCompatibility
open UniversalRelativityCert.Arithmetic.AdelicKirillovSeesawAndPoissonGlue
/-- **Proved:** Re-exports `adelic_kirillov_seesaw_and_poisson_glue_headline` unconditionally.
**Intuition:** Links finite-place infinities `∞_p` and `GL_r(ℤ)` vacuum invariance to multi-prime
CRT `(k, r)` Weil–Seesaw adjointness, discrete Poisson summation, and unramified Hecke Euler
factors. -/
@[unconditional]
theorem pillar3_adelic_kirillov_seesaw_and_poisson_glue :
    (∀ (p : ℕ) [Fact p.Prime] (x : ℚ), x ≠ 0 →
      (isLocalInt p x ∨ ∃ k : ℕ, 1 ≤ k ∧ padicValRat p x = -(k : ℤ)) ∧
      ¬ (isLocalInt p x ∧ ∃ k : ℕ, 1 ≤ k ∧ padicValRat p x = -(k : ℤ))) ∧
    (∀ (p r : ℕ) [Fact p.Prime] (A : Matrix (Fin r) (Fin r) ℤ), IsUnit A.det →
      ∀ v : Fin r → ℚ, indZpVec p r (matIntAct A v) = indZpVec p r v) ∧
    (∀ (p : ℕ) [Fact p.Prime] (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = 1 →
      ∀ v : ℚ × ℚ, indZp2 p (gl2IntAct A v) = indZp2 p v) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      indZp2 p ((p : ℚ) * 1, (0 : ℚ) / (p : ℚ)) = 1 ∧
      indZp2 p ((p : ℚ) * 0, (1 : ℚ) / (p : ℚ)) = 0 ∧
      padicValRat p ((1 : ℚ) / (p : ℚ)) = -1) ∧
    (∀ (x : ℚ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → x.den.primeFactors ⊆ S →
      archPsi x * ∏ p ∈ S, padicPsi p x = 1) ∧
    (∀ (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂], p₁.Coprime p₂ → ∀ e : ZMod (p₁ * p₂),
      chi (p₁ * p₂) e =
        chi p₁ ((Int.gcdB (p₁ : ℤ) (p₂ : ℤ) : ZMod p₁) * (e.val : ZMod p₁)) *
        chi p₂ ((Int.gcdA (p₁ : ℤ) (p₂ : ℤ) : ZMod p₂) * (e.val : ZMod p₂))) ∧
    (∀ (M k r : ℕ) [NeZero M],
      (∀ (θ f g : Matrix (Fin k) (Fin r) (ZMod M) → ℂ),
        matInner (weilTransform M k r θ f) g =
          (1 : ℂ) * matInner f (weilAdjoint M k r θ g)) ∧
      (∀ c : ℂ,
        (∀ (θ f g : Matrix (Fin k) (Fin r) (ZMod M) → ℂ),
          matInner (weilTransform M k r θ f) g =
            c * matInner f (weilAdjoint M k r θ g)) → c = 1)) ∧
    (¬ ∃ c : ℂ, (2 : ℂ) = c * 1 ∧ (1 : ℂ) = c * 1) ∧
    (∀ (M d : ℕ) [NeZero M], d ∣ M → ∀ f : ZMod M → ℂ,
      ∑ h ∈ poissonSubgroup M d, f h =
        ((poissonSubgroup M d).card : ℂ) / (M : ℂ) * ∑ ξ ∈ poissonDual M d, dft M f ξ) ∧
    (∀ (p a₁ : ℤ), heckePoly p a₁ * heckeSeries p a₁ = 1) ∧
    (∀ (p : ℕ), 2 ≤ p → ∀ (a_p : ℝ), |a_p| ≤ 2 * Real.sqrt (p : ℝ) →
      ∀ (s : ℂ), 3 / 2 < s.re →
        1 - (a_p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s) ≠ 0) ∧
    (2 * Real.sqrt (2 : ℝ) < 3 ∧
      1 - (3 : ℂ) * (2 : ℂ) ^ (-(1 : ℂ)) + (2 : ℂ) ^ (1 - 2 * (1 : ℂ)) = 0) :=
  UniversalRelativityCert.Arithmetic.AdelicKirillovSeesawAndPoissonGlue.adelic_kirillov_seesaw_and_poisson_glue_headline
end

section
open UniversalRelativityCert.Arithmetic.BruhatTitsLatticeGlueAndTateReduction
/-- **Proved:** Re-exports `bruhat_tits_lattice_glue_and_tate_reduction_headline` unconditionally.
**Intuition:** Establishes local-to-global lattice gluing, hyperspecial self-duality, the
`PGL₂(ℚ_ℓ)` Bruhat–Tits tree metric and Ramanujan gap `2√ℓ < ℓ + 1`, and Tate component-group
reduction. -/
@[unconditional]
theorem pillar3_bruhat_tits_lattice_glue_and_tate_reduction :
    (∀ {n : ℕ}, 1 ≤ n → ∀ S : Finset ℕ, n.primeFactors ⊆ S →
      (∏ p ∈ S, p ^ n.factorization p) = n ∧
      (∏ p ∈ S, p ^ n.factorization p) ^ 2 = n ^ 2) ∧
    (∀ {d p : ℕ}, p.Prime → ∀ B : Matrix (Fin d) (Fin d) ℤ, B.det ≠ 0 →
      (B.det.natAbs.factorization p = 0 ↔ ¬ ((p : ℤ) ∣ B.det)) ∧
      (¬ ((p : ℤ) ∣ B.det) →
        IsUnit (B.map (Int.castRingHom (ZMod p))) ∧
        IsUnit ((Bᵀ * B).map (Int.castRingHom (ZMod p)))) ∧
      ((p : ℤ) ∣ B.det →
        ∏ q ∈ B.det.natAbs.primeFactors.erase p, q ^ B.det.natAbs.factorization q < B.det.natAbs)) ∧
    (latticeB2.det = 6 ∧ (latticeB2ᵀ * latticeB2).det = 36 ∧
      latticeB3.det = 60 ∧ (latticeB3ᵀ * latticeB3).det = 3600 ∧
      latticeB4.det = 2520 ∧ (latticeB4ᵀ * latticeB4).det = 6350400) ∧
    (∀ a b c : ℤ,
      0 ≤ btDist a b ∧ (btDist a b = 0 ↔ a = b) ∧ btDist a b = btDist b a ∧
      btDist a c ≤ btDist a b + btDist b c ∧ btDist (a + c) (b + c) = btDist a b) ∧
    (∀ {ℓ : ℕ}, 2 ≤ ℓ → ∀ R : ℕ,
      1 + ∑ k ∈ Finset.Icc 1 R, btSphere ℓ k = 1 + (ℓ + 1) * (ℓ ^ R - 1) / (ℓ - 1) ∧
      2 * Real.sqrt (ℓ : ℝ) < (ℓ : ℝ) + 1) ∧
    (2 * Real.sqrt (1 : ℝ) = (1 : ℝ) + 1) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n),
      letI : NeZero n := ⟨by omega⟩
      Fintype.card (ZMod n) = n) ∧
    (Nat.Prime 5077 ∧ Nat.Prime 37 ∧ Fintype.card (ZMod 1) = 1 ∧ tateTamagawa 1 = 1) ∧
    (∀ ℓ d m : ℕ,
      (((ℓ : ℤ) ^ m • (1 : Matrix (Fin d) (Fin d) ℤ)).det).natAbs = ℓ ^ (d * m)) ∧
    (∀ {ℓ d : ℕ}, 2 ≤ ℓ → 1 ≤ d →
      StrictMono (fun m : ℕ => (((ℓ : ℤ) ^ m • (1 : Matrix (Fin d) (Fin d) ℤ)).det).natAbs)) :=
  UniversalRelativityCert.Arithmetic.BruhatTitsLatticeGlueAndTateReduction.bruhat_tits_lattice_glue_and_tate_reduction_headline
end

section
open Filter UniversalRelativityCert.Arithmetic.PadicInfinityMonodromySelmerAndFitTwists
/-- **Proved:** Re-exports `padic_infinity_monodromy_selmer_and_fit_twists_headline` unconditionally.
**Intuition:** Formalises `2×2` and `3×3` Steinberg Weil–Deligne monodromy at finite-place
infinities `∞_ℓ`, the Greenberg/Poitou–Tate Selmer Euler characteristic, CRT fit twists, and
growing-rank versus fixed-rank error asymptotics. -/
@[unconditional]
theorem pillar3_padic_infinity_monodromy_selmer_and_fit_twists :
    (∀ {K : Type*} [Field K] (α β ℓ : K),
      (nilpN2 (K := K)) ^ 2 = 0 ∧ (nilpN2 (K := K)) ≠ 0 ∧
      (frob2 α β * nilpN2 * frob2 α⁻¹ β⁻¹ = ℓ • nilpN2 ↔ α / β = ℓ) ∧
      LinearMap.range (Matrix.toLin' (nilpN2 (K := K))) =
        LinearMap.ker (Matrix.toLin' (nilpN2 (K := K)))) ∧
    (∀ {K : Type*} [Field K] {ℓ : K}, ℓ ≠ 0 →
      (nilpN3 (K := K)) ^ 2 ≠ 0 ∧ (nilpN3 (K := K)) ^ 3 = 0 ∧
      frob3 ℓ * frob3 ℓ⁻¹ = 1 ∧ frob3 ℓ * nilpN3 * frob3 ℓ⁻¹ = ℓ • nilpN3) ∧
    (∀ {K : Type*} [Field K] {α ℓ : K}, α ≠ 0 → ℓ ≠ 1 →
      frob2 α α * nilpN2 * frob2 α⁻¹ α⁻¹ = nilpN2 ∧
      frob2 α α * nilpN2 * frob2 α⁻¹ α⁻¹ ≠ ℓ • nilpN2) ∧
    (∀ {K H1 Hloc : Type*} [Field K]
      [AddCommGroup H1] [Module K H1] [FiniteDimensional K H1]
      [AddCommGroup Hloc] [Module K Hloc] [FiniteDimensional K Hloc]
      (φ : H1 →ₗ[K] Hloc) (B : Hloc →ₗ[K] Hloc →ₗ[K] K),
      (∀ x : Hloc, (∀ y : Hloc, B x y = 0) → x = 0) → ∀ (L : Submodule K Hloc),
      Module.finrank K L + Module.finrank K (localOrth B L) = Module.finrank K Hloc ∧
      Module.finrank K (selmerSubmodule φ L) + Module.finrank K Hloc =
        Module.finrank K (selmerDualSubmodule φ B L) + Module.finrank K H1 + Module.finrank K L) ∧
    (∀ {k : ℕ} (m : Fin k → ℕ) (θ : Fin k → ℤ),
      (∀ i, 0 < m i) → Pairwise (fun i j => Nat.Coprime (m i) (m j)) →
      (∃ t : ℤ, ∀ i : Fin k, t ≡ θ i [ZMOD (m i : ℤ)]) ∧
      (∀ t₁ t₂ : ℤ, (∀ i : Fin k, t₁ ≡ t₂ [ZMOD (m i : ℤ)]) →
        t₁ ≡ t₂ [ZMOD (∏ i : Fin k, m i : ℕ)])) ∧
    (∏ i : Fin 5, (![8, 9, 5, 7, 11] : Fin 5 → ℕ) i = 27720 ∧
      (∀ i : Fin 5, (12347 : ℤ) ≡ (![3, 8, 2, 6, 5] : Fin 5 → ℤ) i
        [ZMOD ((![8, 9, 5, 7, 11] : Fin 5 → ℕ) i : ℤ)])) ∧
    (¬ ∃ x : ℤ, x ≡ 1 [ZMOD 4] ∧ x ≡ 2 [ZMOD 6]) ∧
    (∀ {x m C ε err : ℝ}, 0 < x → Real.sqrt x ≤ m → 0 ≤ C → err ≤ C * x ^ ε →
      err / m ≤ C * x ^ (ε - 1 / 2)) ∧
    (∀ {C ε : ℝ}, 0 < C → 0 < ε → Tendsto (fun x : ℝ => (C / 2) * x ^ ε) atTop atTop) :=
  UniversalRelativityCert.Arithmetic.PadicInfinityMonodromySelmerAndFitTwists.padic_infinity_monodromy_selmer_and_fit_twists_headline
end

section
open UniversalRelativityCert.Arithmetic.AllPlacesProductFormulaAndGramDegeneracy
open UniversalRelativityCert.Arithmetic.AllInfinitiesLogCovolumeBalance
/-- **Proved:** Re-exports `all_infinities_log_covolume_balance_headline` unconditionally.
**Intuition:** Proves exact all-infinities log-covolume balance across `f` real embeddings and
all finite primes, with witnesses for `ℚ`, `ℚ(i)`, `ℚ(ω)`, `ℚ(√2)` and negative controls for
omitting any single archimedean or finite place. -/
@[unconditional]
theorem pillar3_all_infinities_log_covolume_balance :
    (∀ {f : ℕ} (σ : Fin f → ℝ), (∀ i, 0 < σ i) → ∀ (N : ℚˣ),
      ((N : ℚ) : ℝ) = ∏ i : Fin f, σ i → ∀ (S : Finset ℕ),
      (∀ p ∈ S, p.Prime) → ratPrimeSupport N ⊆ S →
      ∑ i : Fin f, Real.log (σ i) + ∑ p ∈ S, padicLogNorm p N = 0) ∧
    (∀ (σ : ℝ), 0 < σ → ∀ (N : ℚˣ), ((N : ℚ) : ℝ) = σ → ∀ (S : Finset ℕ),
      (∀ p ∈ S, p.Prime) → ratPrimeSupport N ⊆ S →
      Real.log σ + ∑ p ∈ S, padicLogNorm p N = 0) ∧
    (∀ (σ₁ σ₂ : ℝ), 0 < σ₁ → 0 < σ₂ → ∀ (N : ℚˣ), ((N : ℚ) : ℝ) = σ₁ * σ₂ →
      ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport N ⊆ S →
      Real.log σ₁ + Real.log σ₂ + ∑ p ∈ S, padicLogNorm p N = 0) ∧
    (let q6 : ℚˣ := natToRatUnit (by norm_num : (6 : ℕ) ≠ 0)
     let q5 : ℚˣ := natToRatUnit (by norm_num : (5 : ℕ) ≠ 0)
     let q7 : ℚˣ := natToRatUnit (by norm_num : (7 : ℕ) ≠ 0)
     let q23 : ℚˣ := Units.mk0 ((2 : ℚ) / 3) (by norm_num)
     normQi 2 1 = 5 ∧ normQw 3 1 = 7 ∧
     (Real.log 6 + (padicLogNorm 2 q6 + padicLogNorm 3 q6) = 0) ∧
     (Real.log 5 + padicLogNorm 5 q5 = 0) ∧
     (Real.log 7 + padicLogNorm 7 q7 = 0) ∧
     (Real.log ((2 : ℝ) / 3) + (padicLogNorm 2 q23 + padicLogNorm 3 q23) = 0)) ∧
    (let q7 : ℚˣ := natToRatUnit (by norm_num : (7 : ℕ) ≠ 0)
     let σ₁ : ℝ := 3 + Real.sqrt 2
     let σ₂ : ℝ := 3 - Real.sqrt 2
     let u₁ : ℝ := 3 + 2 * Real.sqrt 2
     let u₂ : ℝ := 3 - 2 * Real.sqrt 2
     (0 < σ₁ ∧ 0 < σ₂ ∧ σ₁ * σ₂ = 7) ∧
     (Real.log σ₁ + Real.log σ₂ + padicLogNorm 7 q7 = 0) ∧
     (0 < u₁ ∧ 0 < u₂ ∧ u₁ * u₂ = 1) ∧
     (Real.log u₁ + Real.log u₂ = 0)) ∧
    (∀ {f : ℕ} (σ : Fin f → ℝ), (∀ i, 0 < σ i) → ∀ (N : ℚˣ),
      ((N : ℚ) : ℝ) = ∏ i : Fin f, σ i → ∀ (S : Finset ℕ),
      (∀ p ∈ S, p.Prime) → ratPrimeSupport N ⊆ S → ∀ (j : Fin f), σ j ≠ 1 →
      ((∑ i ∈ Finset.univ.erase j, Real.log (σ i)) + ∑ p ∈ S, padicLogNorm p N =
        -Real.log (σ j)) ∧
      ((∑ i ∈ Finset.univ.erase j, Real.log (σ i)) + ∑ p ∈ S, padicLogNorm p N ≠ 0)) ∧
    (let u₁ : ℝ := 3 + 2 * Real.sqrt 2
     let u₂ : ℝ := 3 - 2 * Real.sqrt 2
     u₂ ≠ 1 ∧ Real.log u₁ = -Real.log u₂ ∧ 0 < Real.log u₁ ∧ Real.log u₁ ≠ 0) ∧
    (∀ (N : ℚˣ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ratPrimeSupport N ⊆ S →
      ∀ (p₀ : ℕ), p₀ ∈ ratPrimeSupport N →
      (archLogNorm N + ∑ p ∈ S.erase p₀, padicLogNorm p N = -padicLogNorm p₀ N) ∧
      (archLogNorm N + ∑ p ∈ S.erase p₀, padicLogNorm p N ≠ 0)) ∧
    (let q7 : ℚˣ := natToRatUnit (by norm_num : (7 : ℕ) ≠ 0)
     (Real.log (3 + Real.sqrt 2) + Real.log (3 - Real.sqrt 2) = Real.log 7) ∧
     (archLogNorm q7 + ∑ p ∈ ({7} : Finset ℕ).erase 7, padicLogNorm p q7 ≠ 0)) :=
  UniversalRelativityCert.Arithmetic.AllInfinitiesLogCovolumeBalance.all_infinities_log_covolume_balance_headline
end

section
open Filter UniversalRelativityCert.Physics.SO10AnomaliesAndGenerationAction
open UniversalRelativityCert.Physics.SMRunningAndSUNTwoLoopAF
/-- **Proved:** Re-exports `sm_running_and_sun_two_loop_af_headline` unconditionally.
**Intuition:** Collects the exact rational invariants of 1-loop SM/MSSM running from the
`SO(10)` `16` traces and 2-loop `SU(N)` asymptotic freedom / Caswell–Banks–Zaks windows. -/
@[unconditional]
theorem pillar4_sm_running_and_sun_two_loop_af :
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
      b0 3 17 < 0 ∧ 0 < b1 3 8 ∧ 0 < b1 2 5 ∧ b1 2 6 < 0 ∧ b0 2 11 = 0) :=
  UniversalRelativityCert.Physics.SMRunningAndSUNTwoLoopAF.sm_running_and_sun_two_loop_af_headline
end

section
open UniversalRelativityCert.Arithmetic.SymplecticQuadraticRefinementsZMod2
/-- **Proved:** Re-exports `symplectic_quadratic_refinements_zmod2_headline` unconditionally.
**Intuition:** Classifies all four quadratic refinements of the symplectic pairing on `𝔽₂²`
(three even `Arf = 0` including `qWrapR`, one unique odd `Arf = 1`) and rules out linear `μ₂`
and cubic `μ₃` cocycle solutions whenever `(2 : R) ≠ 0`. -/
@[unconditional]
theorem pillar3_symplectic_quadratic_refinements_zmod2 :
    ((∀ a, omega2 a a = 0) ∧
      (∀ a b, omega2 a b = omega2 b a) ∧
      (∀ a b c, omega2 (a + b) c = omega2 a c + omega2 b c) ∧
      (∀ a b c, omega2 a (b + c) = omega2 a b + omega2 a c) ∧
      (∀ a, (∀ b, omega2 a b = 0) → a = (0, 0))) ∧
    (IsQuadRef qEvenRS ∧ IsQuadRef qEvenS ∧ IsQuadRef qWrapR ∧ IsQuadRef qOdd) ∧
    (qEvenRS ≠ qEvenS ∧ qEvenRS ≠ qWrapR ∧ qEvenRS ≠ qOdd ∧
      qEvenS ≠ qWrapR ∧ qEvenS ≠ qOdd ∧ qWrapR ≠ qOdd) ∧
    (∀ q : ZMod 2 × ZMod 2 → ℤ, IsQuadRef q →
      q = qEvenRS ∨ q = qEvenS ∨ q = qWrapR ∨ q = qOdd) ∧
    (quadGaussSum qEvenRS = 2 ∧ arfInvariant qEvenRS = 0 ∧
      quadGaussSum qEvenS = 2 ∧ arfInvariant qEvenS = 0 ∧
      quadGaussSum qWrapR = 2 ∧ arfInvariant qWrapR = 0 ∧
      quadGaussSum qOdd = -2 ∧ arfInvariant qOdd = 1) ∧
    (qOdd (1, 0) = -1 ∧ qOdd (1, 1) = -1 ∧ qOdd (0, 1) = -1 ∧
      (-1 : ℤ) * qOdd (1, 0) = 1 ∧ (-1 : ℤ) * qOdd (1, 1) = 1 ∧
      qWrapR (1, 0) = -1 ∧ qWrapR ((3 : ZMod 2), (0 : ZMod 2)) = -1 ∧
      qWrapR (0, 1) = 1 ∧ qWrapR ((0 : ZMod 2), (3 : ZMod 2)) = 1 ∧
      qWrapR (1, 1) = 1 ∧ (-1 : ℤ) * qWrapR (1, 1) = -1) ∧
    (∀ a b : ZMod 2, ¬ IsQuadRef (linChar2 a b)) ∧
    Nat.gcd 2 3 = 1 ∧
    (∀ (R : Type*) [CommRing R], (2 : R) ≠ 0 →
      ∀ f : ZMod 2 × ZMod 2 → R,
        (∀ x, f x ^ 3 = 1) →
        ¬ (∀ a b : ZMod 2 × ZMod 2,
          f (a + b) = f a * f b * (if omega2 a b = 0 then (1 : R) else -1))) :=
  UniversalRelativityCert.Arithmetic.SymplecticQuadraticRefinementsZMod2.symplectic_quadratic_refinements_zmod2_headline
end

section
open UniversalRelativityCert.Physics.M2CRealFormBifurcationAndSpinCover
/-- **Proved:** Re-exports `m2c_real_form_bifurcation_and_spin_cover_headline` unconditionally.
**Intuition:** Unites the `C₂³` anti-linear involutions on `M₂(ℂ)`, the `(1,3)/(2,2)/(4,0)` real
forms and their intersections, spin covers, Killing matrices for `sl₂(ℝ)` and `su(2)`, and
negative controls. -/
@[unconditional]
theorem pillar4_m2c_real_form_bifurcation_and_spin_cover :
    (jMat * jMat = -1 ∧ jMat.det = 1) ∧
    (∀ X, sigma13 (sigma22 X) = sigma22 (sigma13 X) ∧
      sigma13 (sigma40 X) = sigma40 (sigma13 X) ∧
      sigma22 (sigma40 X) = sigma40 (sigma22 X)) ∧
    (∀ X, sigma13 (sigma40 X) = adj2 X ∧ (adj2 X = -X ↔ X.trace = 0)) ∧
    (∀ t x y z : ℝ,
      sigma13 (hermMat t x y z) = hermMat t x y z ∧
      (hermMat t x y z).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) ∧
      sigma22 (splitMat t z x y) = splitMat t z x y ∧
      (splitMat t z x y).det = (((t ^ 2 + z ^ 2) - (x ^ 2 + y ^ 2) : ℝ) : ℂ) ∧
      sigma40 (quatMat t x y z) = quatMat t x y z ∧
      (quatMat t x y z).det = ((t ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 : ℝ) : ℂ)) ∧
    (∀ X, (sigma13 X = X ∧ sigma40 X = X ↔
      X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 1 1 = X 0 0 ∧ (X 0 0).im = 0) ∧
      (sigma22 X = X ∧ sigma40 X = X ↔
        ∃ a b : ℝ, X = (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (b : ℂ) • jMat)) ∧
    (killingSl2r = !![8, 0, 0; 0, 0, 4; 0, 4, 0] ∧ killingSl2r.det = -128) ∧
    (killingSu2 = !![-8, 0, 0; 0, -8, 0; 0, 0, -8] ∧ killingSu2.det = -512) ∧
    (jBad.det = -1 ∧ sigmaBad jBad = jBad ∧
      ∃ X : Matrix (Fin 2) (Fin 2) ℂ, sigma13 (sigmaBad X) ≠ adj2 X) ∧
    (∀ X, sigmaBad2 (sigmaBad2 X) = -X ∧ (sigmaBad2 X).det = -star X.det) :=
  UniversalRelativityCert.Physics.M2CRealFormBifurcationAndSpinCover.m2c_real_form_bifurcation_and_spin_cover_headline
end

section
open UniversalRelativityCert.Physics.E8LatticeCore
open UniversalRelativityCert.Physics.E6CentralizerSO10AndExchangeGroup
/-- **Proved:** Re-exports `e6_centralizer_so10_and_exchange_headline` unconditionally.
**Intuition:** Establishes `E₆ = Z_{E₈}(su(3)_c)` (`72` roots, Killing ratio `2/5`), its
Klein-four real-form square, `SO(10) × U(1)_ψ` splitting of the `27`, `G_ex ≅ C₂³`, the
normalized hypercharge Gram determinant `108/625`, and exact single-slice anomaly obstructions. -/
@[unconditional]
theorem pillar4_e6_centralizer_so10_and_exchange :
    (Finset.univ.filter isE6Idx).card = 72 ∧
    E6Cartan.det = 3 ∧
    (∑ α ∈ Finset.univ.filter isE6Idx, (ip4 (e6Simple 0) (rootVec2 α) / 4) ^ 2) = 48 ∧
    (∑ α : E8RootIdx, (ip4 (e6Simple 0) (rootVec2 α) / 4) ^ 2) = 120 ∧
    (48 : ℚ) / 120 = 2 / 5 ∧
    (∀ w ∈ a2MatterWeights,
      (Finset.univ.filter fun α : E8RootIdx => a2Weight (rootVec2 α) = w).card = 27) ∧
    (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = 1).card = 16 ∧
    (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) = 1 ∧ signOf rC (rootVec2 α) = -1).card = 16 ∧
    (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = 1).card = 16 ∧
    (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) = -1 ∧ signOf rC (rootVec2 α) = -1).card = 24 ∧
    (Finset.univ.filter fun α : E8RootIdx => isE6Idx α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1).card = 40 ∧
    D5Cartan.det = 4 ∧
    (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = -1 ∧ ip4 u1Psi (rootVec2 α) / 4 = 1).card = 16 ∧
    (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1 ∧ ip4 u1Psi (rootVec2 α) / 4 = -2).card = 10 ∧
    (Finset.univ.filter fun α : E8RootIdx => in27 α ∧ signOf rA (rootVec2 α) * signOf rC (rootVec2 α) = 1 ∧ ip4 u1Psi (rootVec2 α) / 4 = 4).card = 1 ∧
    (∀ a b : Fin 3 → Bool, gexWord (fun i => xor (a i) (b i)) = gexWord a * gexWord b) ∧
    Function.Injective gexWord ∧
    yGram = yGramExpected ∧
    yGram.det = 108 / 625 ∧
    ((4 : ℤ) * 1 - 3 * 1 = 1 ∧ (4 : ℤ) * 1 - 3 * 1 ≠ 0) ∧
    (anomSU3Cubic (-3) (-2) (-6) (-4) (-2) = 2 ∧
     anomSU3SqY (-3) (-2) (-6) (-4) (-2) = -5 / 6 ∧
     anomSU2SqY (-3) (-2) (-6) (-4) (-2) = 1 / 4 ∧
     anomGravSqY (-3) (-2) (-6) (-4) (-2) = -3 ∧
     anomYCubic (-3) (-2) (-6) (-4) (-2) = 1 / 36) ∧
    (anomSU3Cubic 1 1 1 1 1 = 0 ∧
     anomSU3SqY 1 1 1 1 1 = 0 ∧
     anomSU2SqY 1 1 1 1 1 = 0 ∧
     anomGravSqY 1 1 1 1 1 = 0 ∧
     anomYCubic 1 1 1 1 1 = 0) :=
  UniversalRelativityCert.Physics.E6CentralizerSO10AndExchangeGroup.e6_centralizer_so10_and_exchange_headline
end

section
open UniversalRelativityCert.Physics.JointGaloisClosureAndSODescent
/-- **Proved:** Re-exports `joint_galois_closure_and_so_descent_headline` unconditionally.
**Intuition:** Formalises the four orthogonal `Ω`-negated `E₈` torus directions, the semidirect
phase ladder `Γᵣ = (Fin r → ZMod 3) ⋊ (Q₈ × C₂)` of order `16 · 3ʳ`, the covariant-versus-fixed
frame-transport dichotomy, and the exact `so(p, 4)` + `so(7, 6)` Killing-inertia descent ledger. -/
@[unconditional]
theorem pillar4_joint_galois_closure_and_so_descent :
    ((∀ a b : Fin 4, ipE8 (torus4 a) (torus4 b) = if a = b then 4 else 0) ∧
      (∀ a : Fin 4, Omega (torus4 a) = -(torus4 a)) ∧
      W_col 1 (W_col 0 vDiag) ≠ -vDiag) ∧
    (w0U * w1U * w5U = omegaU ∧
      ∀ r : ℕ, Fintype.card (GammaR r) = 16 * 3 ^ r ∧
        ((R_elt : GammaR r) * R_elt = 1) ∧
        (∀ g : GammaR r, (R_elt : GammaR r) * g * R_elt⁻¹ = tauR g) ∧
        Fintype.card (Nr r) = 3 ^ r ∧
        Fintype.card (Ur r) = 16 ∧
        Nr r ⊓ Ur r = ⊥) ∧
    (∀ (r : ℕ) (t₀ : GammaR r), t₀ ∈ Nr r →
      (t₀ * R_elt * t₀⁻¹) * (R_elt : GammaR r)⁻¹ = t₀⁻¹ ∧ t₀ ^ (-2 : ℤ) = t₀) ∧
    ((soDim 8 4 = 66 ∧ soPos 8 4 = 32 ∧ soNeg 8 4 = 34) ∧
      (soDim 7 4 = 55 ∧ soPos 7 4 = 28 ∧ soNeg 7 4 = 27) ∧
      (soDim 6 4 = 45 ∧ soPos 6 4 = 24 ∧ soNeg 6 4 = 21) ∧
      (soDim 5 4 = 36 ∧ soPos 5 4 = 20 ∧ soNeg 5 4 = 16) ∧
      (soDim 4 4 = 28 ∧ soPos 4 4 = 16 ∧ soNeg 4 4 = 12) ∧
      (soDim 7 6 = 78 ∧ soPos 7 6 = 42 ∧ soNeg 7 6 = 36) ∧
      (soPos 7 6, soNeg 7 6) ≠ (soPos 8 5, soNeg 8 5)) :=
  UniversalRelativityCert.Physics.JointGaloisClosureAndSODescent.joint_galois_closure_and_so_descent_headline
end

section
open UniversalRelativityCert.Arithmetic.WeightedPersistence3AdicMarkovAndBlaschkeGap
/-- **Proved:** Re-exports `weighted_persistence_3adic_markov_and_blaschke_gap_headline` unconditionally.
**Intuition:** Unites the all-depth 3-adic projective crossing Markov eigenvalue formula with
the exact `6×6` degree-2 Blaschke Ruelle transfer spectrum, flat-clock control, and `k`-fold
refinement gap opening. -/
@[unconditional]
theorem pillar3_weighted_persistence_3adic_markov_and_blaschke_gap :
    (∀ r β : ℕ, lambda3Adic r β 1 = 1) ∧
    (∀ r β : ℕ, lambda3Adic r β 2 = 1 + (3 : ℝ) ^ ((β : ℤ) - (r : ℤ)) - (3 : ℝ) ^ (-(r : ℤ))) ∧
    (lambda3Adic 1 2 2 = 11 / 3 ∧ lambda3Adic 1 2 2 ≠ 3) ∧
    (∀ r β d : ℕ, 1 ≤ β → 1 ≤ d →
      lambda3Adic r β d < lambda3Adic r β (d + 1) ∧ 1 ≤ lambda3Adic r β d) ∧
    (lambda3Adic 2 2 1 = 1 ∧ lambda3Adic 2 2 2 = 17 / 9 ∧
      lambda3Adic 2 2 3 = 25 / 9 ∧ lambda3Adic 2 2 4 = 33 / 9) ∧
    (∀ d : ℕ, 1 ≤ d → lambda3Adic 2 1 d < 4 / 3) ∧
    ((∀ i : Fin 3, ∑ j : Fin 3, negL11 i j = 0) ∧
      ∀ x : ℝ, (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - negL11).det = x * (x - 1) ^ 2) ∧
    (∀ r x : ℝ, (x • (1 : Matrix (Fin 6) (Fin 6) ℝ) - transferMat6 r).det =
      (x - 1) * (x + r) * (x - r ^ 2) * (x + r ^ 3) * (x - r ^ 4) * (x + r ^ 5)) ∧
    (∀ x : ℝ, (x • (1 : Matrix (Fin 6) (Fin 6) ℝ) - transferMat6 0).det = x ^ 5 * (x - 1)) ∧
    (∀ ρ : ℝ, 0 < ρ →
      let r := (Real.exp ρ - 1) / (Real.exp ρ + 1)
      0 < r ∧ r < 1 ∧ 1 - r = 2 / (Real.exp ρ + 1) ∧ 0 < 1 - r) ∧
    (∀ k : ℕ, ∀ r : ℝ, 2 ≤ k → 0 < r → r < 1 →
      0 < 1 - r ^ k ∧ 1 - r ^ k < 1 - r ^ (k * k)) :=
  UniversalRelativityCert.Arithmetic.WeightedPersistence3AdicMarkovAndBlaschkeGap.weighted_persistence_3adic_markov_and_blaschke_gap_headline
end

section
open UniversalRelativityCert.Physics.RadialGaugeH3And2PNTest
open UniversalRelativityCert.Physics.HyperbolicClockMeasureSplitAndCubicIntertwining
/-- **Proved:** Re-exports `hyperbolic_clock_measure_split_and_cubic_intertwining_headline` unconditionally.
**Intuition:** Proves degree-2 uniqueness of the directional hyperbolic clock law, strict
positivity of presence-vs-weight binary KL divergence, and the mod-3 prime/Galois trichotomy
on the cubic-fibre carrier. -/
@[unconditional]
theorem pillar4_hyperbolic_clock_measure_split_and_cubic_intertwining
    (ρ : ℝ) (k : ℕ) {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (p : ℕ) :
    ((-1 < rOfRho ρ ∧ rOfRho ρ < 1) ∧
      (1 - rOfRho ρ) / (1 + rOfRho ρ) = Real.exp (-ρ) ∧
      bSpeedK 1 (rOfRho ρ) (-1) / bSpeedK 1 (rOfRho ρ) 1 = Real.exp (-ρ) ∧
      -Real.log (bSpeedK 1 (rOfRho ρ) (-1) / bSpeedK 1 (rOfRho ρ) 1) = ρ) ∧
    (bSpeedK k q (-1) / bSpeedK k q 1 = (1 - q) / (1 + q) ↔ k = 1) ∧
    (bSpeedK 5 (1 / 2) (-1) / bSpeedK 5 (1 / 2) 1 = 1 / 6 ∧
      bSpeedK 5 (1 / 2) (-1) / bSpeedK 5 (1 / 2) 1 ≠ 2 / 11) ∧
    (klDiv 0 = 0 ∧ 0 < klDiv r ∧
      (∀ n : ℕ, ((1 - r) / 2) ^ n / ((1 / 2 : ℝ) ^ n) = (1 - r) ^ n) ∧
      (∀ n : ℕ, (1 - r) ^ (n + 1) < (1 - r) ^ n)) ∧
    ((p % 3 = 0 →
        (carrierL 1, carrierL (omegaC ^ p), carrierL ((omegaC ^ 2) ^ p)) =
          (carrierL 1, carrierL 1, carrierL 1)) ∧
      (p % 3 = 1 →
        (carrierL 1, carrierL (omegaC ^ p), carrierL ((omegaC ^ 2) ^ p)) =
          (carrierL 1, carrierL omegaC, carrierL (omegaC ^ 2))) ∧
      (p % 3 = 2 →
        (carrierL 1, carrierL (omegaC ^ p), carrierL ((omegaC ^ 2) ^ p)) =
          (carrierL 1, carrierL (omegaC ^ 2), carrierL omegaC) ∧
        (carrierL 1, carrierL (omegaC ^ 2), carrierL omegaC) =
          ((carrierL 1).map star, (carrierL omegaC).map star,
            (carrierL (omegaC ^ 2)).map star))) ∧
    (carrierL omegaC ≠ carrierL (omegaC ^ 2) ∧
      carrierL (omegaC ^ 2) = torusFactor * carrierL omegaC ∧
      torusFactor ^ 3 = 1 ∧
      torusFactor.map star = torusFactor ^ 2) :=
  UniversalRelativityCert.Physics.HyperbolicClockMeasureSplitAndCubicIntertwining.hyperbolic_clock_measure_split_and_cubic_intertwining_headline ρ k hq0 hq1 hr0 hr1 p
end

section
open Filter UniversalRelativityCert.Arithmetic.TypeIII1RatioSetHSMIFloorAnd2DPeierls
/-- **Proved:** Re-exports `type_iii1_ratio_set_hsmi_floor_and_2d_peierls_headline` unconditionally.
**Intuition:** Combines the finite-matrix HSMI orthogonality floor, dense two-prime Type `III₁`
ratio sets versus discrete Type `III_λ` scales, and 2D closed-contour Peierls stability versus
1D Ising decay. -/
@[unconditional]
theorem pillar3_type_iii1_ratio_set_hsmi_floor_and_2d_peierls :
    ((∀ (n : ℕ) (K P : Matrix (Fin n) (Fin n) ℂ), Kᴴ = K → Pᴴ = P →
        frobInner P (Complex.I • (K * P - P * K)) = 0 ∧
        ∀ c : ℂ,
          frobNormSq (Complex.I • (K * P - P * K) - c • P) =
            frobNormSq (Complex.I • (K * P - P * K)) + Complex.normSq c * frobNormSq P ∧
          Complex.normSq c * frobNormSq P ≤
            frobNormSq (Complex.I • (K * P - P * K) - c • P)) ∧
      (∀ (n : ℕ) (K P : Matrix (Fin n) (Fin n) ℂ), Kᴴ = K → Pᴴ = P → P ≠ 0 →
        (frobInner P (Complex.I • (K * P - P * K) - Complex.I • P)).im = -frobNormSq P ∧
        (Complex.I • (K * P - P * K) - Complex.I • P)ᴴ ≠
          Complex.I • (K * P - P * K) - Complex.I • P) ∧
      frobNormSq (Complex.I • (Knil * Pnil - Pnil * Knil) - (-Complex.I) • Pnil) <
        Complex.normSq (-Complex.I) * frobNormSq Pnil) ∧
    (Irrational (Real.log 2 / Real.log 3) ∧
      (∀ x : ℝ, 0 < x → x ∈ closure { y : ℝ | ∃ a b : ℤ, y = (2 : ℝ) ^ a * (3 : ℝ) ^ b }) ∧
      (∀ x : ℝ, 0 < x → x ∈ closure { y : ℝ | ∃ a b : ℤ, y = (2 : ℝ) ^ a * (5 : ℝ) ^ b }) ∧
      (∀ k : ℤ, (1 / 4 : ℝ) ≤ |3 / (2 : ℝ) ^ k - 1|) ∧
      (∀ k : ℤ, (1 : ℝ) ≤ |(2 : ℝ) ^ k - 3|) ∧
      (3 : ℝ) ∉ closure { y : ℝ | ∃ k : ℤ, y = (2 : ℝ) ^ k } ∧
      (3 : ℝ) ∉ closure { y : ℝ | ∃ a b : ℤ, y = (2 : ℝ) ^ a * (4 : ℝ) ^ b }) ∧
    ((∀ K : ℝ, 0 < K →
        0 < Real.tanh K ∧ Real.tanh K < 1 ∧
        Tendsto (fun L : ℕ => Real.tanh K ^ L) atTop (nhds 0)) ∧
      (∀ r : ℝ, 0 ≤ r → r < 1 →
        HasSum (fun m : ℕ => ((m + 2 : ℝ) * 2 * r ^ (m + 2))) (peierlsSum r)) ∧
      (∃! rstar : ℝ, rstar ∈ Set.Icc (0 : ℝ) 1 ∧ peierlsCubic rstar = 0) ∧
      (∀ rstar : ℝ, rstar ∈ Set.Icc (0 : ℝ) 1 → peierlsCubic rstar = 0 →
        rstar ∈ Set.Icc (2757 / 10000 : ℝ) (2758 / 10000)) ∧
      (∀ c : ℝ, 0 < c → ∀ β : ℝ, β ≥ 2 / c →
        0 < 1 - 2 * peierlsSum (peierlsFugacity β c))) :=
  UniversalRelativityCert.Arithmetic.TypeIII1RatioSetHSMIFloorAnd2DPeierls.type_iii1_ratio_set_hsmi_floor_and_2d_peierls_headline
end

section
open UniversalRelativityCert.Physics.SO10AnomaliesAndGenerationAction
open UniversalRelativityCert.Physics.SMRunningAndSUNTwoLoopAF
open UniversalRelativityCert.Physics.E8SO10IntermediateScaleRGClassification
/-- **Proved:** Re-exports `e8_so10_intermediate_scale_rg_headline` unconditionally.
**Intuition:** Establishes uniform 1-loop RG invariance, `G_{422}` D-parity locking at `-5/2`,
the exact `E₈` `248` SM branching census, the colour-octet obstruction, and single-copy
`(1, 3, 0)` Weyl sufficiency. -/
@[unconditional]
theorem pillar4_e8_so10_intermediate_scale_rg :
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
    unifRatio (bSM.1 * (5 / 3), bSM.2.1, bSM.2.2) ≠ 115 / 218 :=
  UniversalRelativityCert.Physics.E8SO10IntermediateScaleRGClassification.e8_so10_intermediate_scale_rg_headline
end

section
open UniversalRelativityCert.Physics.E8LorentzAndSMCentralizerDescent
open UniversalRelativityCert.Physics.Order3E6A2ChiralThreeGenAndOrder2NoGo
/-- **Proved:** Re-exports `order3_e6_a2_chiral_3gen_and_order2_nogo_headline` unconditionally.
**Intuition:** Proves the universal order-2 chiral no-go (`m = 3` uniquely minimal), the
240-root order-3 Kac grading `E₈ → E₆' × A₂(D)` yielding three chiral `27` slices, and the
Ibáñez–Ross `ℤ₃` / `B₃` anomaly condition forcing `3 ∣ N_g`. -/
@[unconditional]
theorem pillar4_order3_e6_a2_chiral_3gen_and_order2_nogo :
    ((∀ m : ℕ, 1 ≤ m →
        (Odd m → ¬ ∃ r : ZMod m, r ≠ 0 ∧ r = -r) ∧
        (Even m → ∀ r : ZMod m, (r ≠ 0 ∧ r = -r) ↔ r = ((m / 2 : ℕ) : ZMod m))) ∧
      (∀ r : ZMod 2, r ≠ 0 → r = -r) ∧
      (∃ r : ZMod 3, r ≠ 0 ∧ r ≠ -r) ∧
      ‖omega - omega ^ 2‖ = Real.sqrt 3) ∧
    ((grade3Slice v3 0).length = 78 ∧ (grade3Slice v3 1).length = 81 ∧
      (grade3Slice v3 2).length = 81 ∧ e6pRoots.length = 72 ∧ a2dRoots.length = 6 ∧
      (g1WeightSlice (-1) 1).length = 27 ∧ (g1WeightSlice 0 (-1)).length = 27 ∧
      (g1WeightSlice 1 0).length = 27 ∧
      (∀ α ∈ e6pRoots, ∀ β ∈ a2dRoots, ip4 α β = 0) ∧
      (∀ α ∈ grade3Slice v3 1, neg8 α ∉ grade3Slice v3 1) ∧
      (grade2Slice omega8 0).length = 128 ∧ (grade2Slice omega8 1).length = 112 ∧
      (grade2Slice omega1 0).length = 112 ∧ (grade2Slice omega1 1).length = 128) ∧
    (∀ Ng : ℕ,
      (anomA22 Ng b3Q b3L % 3 = 0 ↔ 3 ∣ Ng) ∧
      ((anomA33 Ng b3Q b3u b3d % 3 = anomA22 Ng b3Q b3L % 3 ∧
          anomA22 Ng b3Q b3L % 3 = anomAgrav Ng b3Q b3u b3d b3L b3e % 3) ↔ 3 ∣ Ng) ∧
      (anomAZZZ Ng b3Q b3u b3d b3L b3e % 9 = 0 ↔ 3 ∣ Ng)) :=
  UniversalRelativityCert.Physics.Order3E6A2ChiralThreeGenAndOrder2NoGo.order3_e6_a2_chiral_3gen_and_order2_nogo_headline
end

section
open Polynomial UniversalRelativityCert.Physics.E6CubicYukawaAndOrbifoldHierarchy
/-- **Proved:** Re-exports `e6_cubic_yukawa_and_orbifold_hierarchy_headline` unconditionally.
**Intuition:** Formalises `E₆` `27³` cubic Yukawa selection, the skew `ε_{ijk}` no-go,
`Γ(3) ≅ A₄` orbifold `τ = ω + δ` hierarchy scaling, and Jarlskog CP cancellation versus a
constrained complex `A₄` triplet CP-violating witness. -/
@[unconditional]
theorem pillar4_e6_cubic_yukawa_and_orbifold_hierarchy :
    ((∑ i : Fin 3, (so10Pieces i).dim) = 27 ∧
      (∑ i : Fin 3, (so10Pieces i).dim * (so10Pieces i).qPsi) = 0 ∧
      (∑ i : Fin 3, (so10Pieces i).dim * (so10Pieces i).qPsi ^ 2) = 72 ∧
      (∑ i : Fin 3, (so10Pieces i).dim * (so10Pieces i).qPsi ^ 3) = 0 ∧
      (∑ i : Fin 3, (so10Pieces i).dynkinT * (so10Pieces i).qPsi) = 0) ∧
    (so10CubicTriples.filter fun t => so10Allowed t = true) = {(0, 0, 1), (1, 1, 2)} ∧
    ((120 : ℚ) / 72 = 5 / 3) ∧
    (su5CubicTriples.filter fun t => su5Allowed t = true) =
      {(0, 0, 3), (0, 1, 4), (1, 2, 3), (3, 4, 5)} ∧
    (∀ a b c : ℂ,
      let s : ℝ := Complex.normSq a + Complex.normSq b + Complex.normSq c
      ((skewMat a b c)ᴴ * skewMat a b c).charpoly = X * (X - C (s : ℂ)) ^ 2 ∧
      ((a, b, c) ≠ (0, 0, 0) → 0 < s)) ∧
    ((symControlᴴ * symControl).charpoly =
      (X - C (4 : ℂ)) * (X - C (9 : ℂ)) * (X - C (36 : ℂ))) ∧
    (uSTᴴ * uST = 1 ∧ uSTᴴ * rhoST * uST = Matrix.diagonal ![omega ^ 2, omega, 1]) ∧
    (∀ Y : Fin 3 → ℂ,
      Y 1 ^ 2 + 2 * Y 0 * Y 2 = 0 ↔
        (uSTᴴ.mulVec Y) 1 ^ 2 + 2 * (uSTᴴ.mulVec Y) 0 * (uSTᴴ.mulVec Y) 2 = 0) ∧
    (∀ (a₀ a₁ a₂ : ℂ) (r₀ r₁ r₂ : PowerSeries ℂ),
      (PowerSeries.C a₁ * PowerSeries.X + PowerSeries.X ^ 2 * r₁) ^ 2 +
        2 * (PowerSeries.C a₀ + PowerSeries.X * r₀) *
            (PowerSeries.C a₂ * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 * r₂) = 0 →
      a₀ ≠ 0 → a₂ = -a₁ ^ 2 / (2 * a₀)) ∧
    (∀ y₁ : ℂ, e4OfY (yOmega y₁) = 0 ∧ e6OfY (yOmega y₁) = (27 / 8 : ℂ) * y₁ ^ 3) ∧
    ((1 : ℝ) / ((11 / 10) * (3 / 1000) ^ 2) > 10 ^ 5 ∧ Real.sqrt 3 / 2 + 3 / 1000 < 1) ∧
    (∀ (Cu Cd : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℂ),
      let D := Matrix.diagonal d
      jarlskogInv ((Cu.map Complex.ofReal * D) * (Cu.map Complex.ofReal * D)ᴴ)
                  ((Cd.map Complex.ofReal * D) * (Cd.map Complex.ofReal * D)ᴴ) = 0 ∧
      jarlskogInv ((Cu.map Complex.ofReal * D)ᴴ * (Cu.map Complex.ofReal * D))
                  ((Cd.map Complex.ofReal * D)ᴴ * (Cd.map Complex.ofReal * D)) = 0) ∧
    (let Yu := a4TripletYuk 1 (1 + Complex.I) (-Complex.I) ![(1 : ℂ), 2, 5]
     let Yd := a4TripletYuk 1 (1 + Complex.I) (-Complex.I) ![(3 : ℂ), 1, 7]
     jarlskogInv (Yuᴴ * Yu) (Ydᴴ * Yd) = -109549440) :=
  UniversalRelativityCert.Physics.E6CubicYukawaAndOrbifoldHierarchy.e6_cubic_yukawa_and_orbifold_hierarchy_headline
end

section
open UniversalRelativityCert.Arithmetic.SymplecticQuadraticRefinementsZMod2
open UniversalRelativityCert.Arithmetic.SL2SpinStructuresGamma02AndStrongCP
/-- **Proved:** Re-exports `sl2_spin_structures_gamma02_and_strong_cp_headline` unconditionally.
**Intuition:** Proves `SL₂(𝔽₂) ≅ S₃`, orbit–stabilizer uniqueness of `qWrapR` under `Arf = 0`
and `T`-invariance (`Γ₀(2)`), the Weil-cocycle bridge, and the index-`3` mod-`4` lift
`SL₂(ZMod 4)` of order `48`. -/
@[unconditional]
theorem pillar3_sl2_spin_structures_gamma02_and_strong_cp :
    (Fintype.card (SL2 (ZMod 2)) = 6 ∧
      mS * mT * mS = mT * mS * mT ∧
      mS * mT ≠ mT * mS ∧
      Nonempty (SL2 (ZMod 2) ≃* Equiv.Perm (Fin 3))) ∧
    ((∀ g : SL2 (ZMod 2), actQuad g qOdd = qOdd) ∧
      (∀ g : SL2 (ZMod 2), actQuad g qEvenRS = qEvenRS ↔ g = mI ∨ g = mS) ∧
      (∀ g : SL2 (ZMod 2), actQuad g qEvenS = qEvenS ↔ g = mI ∨ g = mSTS) ∧
      (∀ g : SL2 (ZMod 2), actQuad g qWrapR = qWrapR ↔ g = mI ∨ g = mT) ∧
      (∀ q : ZMod 2 × ZMod 2 → ℤ,
        (IsQuadRef q ∧ arfInvariant q = 0 ∧ (∀ r s : ZMod 2, q (r + s, s) = q (r, s))) ↔
          q = qWrapR)) ∧
    ((∀ p, qWrapR p = sgn2 (p.1 * p.2) * m2 p) ∧
      m2 ((1 : ZMod 2) + 1, (1 : ZMod 2)) ≠ m2 (1, 1) ∧
      qWrapR (1, 1) = 1 ∧
      w8WrapVectors.map qWrapR = [-1, -1, 1, 1, 1]) ∧
    (Fintype.card (SL2 (ZMod 4)) = 48 ∧
      Fintype.card {k : SL2 (ZMod 4) // red42 k = 1} = 8 ∧
      Fintype.card {g : SL2 (ZMod 4) // inGamma02Mod4 g} = 16 ∧
      (∀ g : SL2 (ZMod 4), inLeftCoset02 liftI g → actQuad (red42 g) qWrapR = qWrapR) ∧
      (∀ g : SL2 (ZMod 4), inLeftCoset02 liftS g → actQuad (red42 g) qWrapR = qEvenS) ∧
      (∀ g : SL2 (ZMod 4), inLeftCoset02 liftTS g → actQuad (red42 g) qWrapR = qEvenRS)) :=
  UniversalRelativityCert.Arithmetic.SL2SpinStructuresGamma02AndStrongCP.sl2_spin_structures_gamma02_and_strong_cp_headline
end

section
open UniversalRelativityCert.Physics.IsotropicEinsteinLichnerowiczBlaschkeAnd3DHarmonic
/-- **Proved:** Re-exports `isotropic_einstein_lichnerowicz_blaschke_and_3d_harmonic_headline` unconditionally.
**Intuition:** Derives the isotropic Schwarzschild factor from the Blaschke ratio `v₁`, proves
literal `Fin 4` vacuum Einstein `R_{μν} = 0` with exact 2PN/wrong-mass negative controls, and
proves the pure `ℤ`/`ℚ` discrete 3D harmonic Gauss-flux theorem. -/
@[unconditional]
theorem pillar4_isotropic_einstein_lichnerowicz_blaschke_and_3d_harmonic :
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
      (∀ p, negLap3 G p = delta0_3d p) → boundaryFlux3 N G = 1) :=
  UniversalRelativityCert.Physics.IsotropicEinsteinLichnerowiczBlaschkeAnd3DHarmonic.isotropic_einstein_lichnerowicz_blaschke_and_3d_harmonic_headline
end

section
open UniversalRelativityCert.Physics.TwoLoopSO10G422G3221RGAndProtonDecay
/-- **Proved:** Re-exports `two_loop_so10_g422_g3221_rg_and_proton_decay_headline` unconditionally.
**Intuition:** Formalises exact rational 2-loop Machacek–Vaughn RG matrices for the SM and seven
`SO(10) → G_{422} / G_{3221}` models, Killing-dimension reciprocity, the `SU(4)_C` leptoquark
Casimir deficit `9`, and Weinberg–Hall threshold telescoping. -/
@[unconditional]
theorem pillar4_two_loop_so10_g422_g3221_rg_and_proton_decay :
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
      mvBeta2 gSMGroups smIrreps 0 1 ≠ mvBeta2 gSMGroups smIrreps 1 0) :=
  UniversalRelativityCert.Physics.TwoLoopSO10G422G3221RGAndProtonDecay.two_loop_so10_g422_g3221_rg_and_proton_decay_headline
end

section
open scoped BigOperators
open Polynomial
open UniversalRelativityCert.Physics.Kac3E8UniquenessAndReturnMonoid
/-- **Proved:** Re-exports `kac3_e8_uniqueness_and_return_monoid_headline` unconditionally.
**Intuition:** Exhaustively classifies the four primitive Kac order-3 gradings of `E₈`
(isolating `E₆ × A₂` as uniquely chiral and `SU(5)³`-anomaly-free with the `SU(3)_F³ = +27`
catch) and proves all-length injectivity of `{L, R}*` and `{A₀, A₁}*`. -/
@[unconditional]
theorem pillar4_kac3_e8_uniqueness_and_return_monoid :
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
     (Function.Injective evalA ∧ ∀ w : List Bool, (evalA w).det = (2 : ℤ) ^ w.length)) :=
  UniversalRelativityCert.Physics.Kac3E8UniquenessAndReturnMonoid.kac3_e8_uniqueness_and_return_monoid_headline
end

section
open scoped Matrix
open Matrix Polynomial
open UniversalRelativityCert.Physics.E6CubicYukawaAndOrbifoldHierarchy
open UniversalRelativityCert.Physics.OrbifoldTauOmegaCKMSeesawPMNSObstructions
/-- **Proved:** Re-exports `orbifold_tau_omega_ckm_seesaw_pmns_obstructions_headline` unconditionally.
**Intuition:** Proves `Γ(3) ≅ A₄` weight-2/4/6 covariance, doubly-degenerate `yS(ω)`,
`g P₁` vs `g I₃` seesaw poles, the `+2` Jarlskog commutator sign, shared-spurion CP
cancellation, and exact CP vanishing on `Re τ = -1/2`. -/
@[unconditional]
theorem pillar4_orbifold_tau_omega_ckm_seesaw_pmns_obstructions :
    (∀ Y : Fin 3 → ℂ,
      (yS Y).det = -2 * e6OfY Y ∧
      (mA4 Y).det = e6OfY Y ∧
      rhoTᵀ * yS (rhoT.mulVec Y) * rhoT = yS Y ∧
      rhoSᵀ * yS (rhoS.mulVec Y) * rhoS = yS Y ∧
      rhoTᵀ * yA (rhoT.mulVec Y) * rhoT = yA Y ∧
      rhoSᵀ * yA (rhoS.mulVec Y) * rhoS = yA Y) ∧
    (∀ y₁ : ℂ,
      (yS (yOmega y₁) * (yS (yOmega y₁))ᴴ).charpoly =
        (X - C ((9 / 4 : ℝ) * Complex.normSq y₁ : ℂ)) ^ 2 * (X - C (9 * Complex.normSq y₁ : ℂ)) ∧
      (mA4 (yOmega y₁))ᴴ * mA4 (yOmega y₁) =
        (((9 / 4 : ℝ) * Complex.normSq y₁ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
      (mA4 (yOmega y₁)).det = (27 / 8 : ℂ) * y₁ ^ 3) ∧
    (rhoTᵀ * p1Mat * rhoT = p1Mat ∧
      rhoSᵀ * p1Mat * rhoS = p1Mat ∧
      rhoTᵀ * (1 : Matrix (Fin 3) (Fin 3) ℂ) * rhoT ≠ 1) ∧
    (∀ y₁ g : ℂ,
      (p1Mat * yS (yOmega y₁)).charpoly = X ^ 3 - C ((27 / 4 : ℂ) * y₁ ^ 3) ∧
      (yS (yOmega y₁) + g • p1Mat).det = -(g ^ 3 + (27 / 4 : ℂ) * y₁ ^ 3)) ∧
    (∀ (Uu Ud : Matrix (Fin 3) (Fin 3) ℂ) (du dd : Fin 3 → ℝ),
      Uuᴴ * Uu = 1 → Uu * Uuᴴ = 1 → Udᴴ * Ud = 1 → Ud * Udᴴ = 1 →
      let Du := Matrix.diagonal (fun i => (du i : ℂ))
      let Dd := Matrix.diagonal (fun i => (dd i : ℂ))
      let V := Uuᴴ * Ud
      let Δu := (du 1 - du 0) * (du 2 - du 0) * (du 2 - du 1)
      let Δd := (dd 1 - dd 0) * (dd 2 - dd 0) * (dd 2 - dd 1)
      jarlskogInv (Uu * Du * Uuᴴ) (Ud * Dd * Udᴴ) =
        2 * Δu * Δd * (V 0 1 * V 1 2 * star (V 0 2) * star (V 1 1)).im) ∧
    (∀ (Cu Cd : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℂ),
      let D := Matrix.diagonal d
      jarlskogInv ((Cu.map Complex.ofReal * D) * (Cu.map Complex.ofReal * D)ᴴ)
                  ((Cd.map Complex.ofReal * D) * (Cd.map Complex.ofReal * D)ᴴ) = 0 ∧
      jarlskogInv ((D * Cu.map Complex.ofReal) * (D * Cu.map Complex.ofReal)ᴴ)
                  ((D * Cd.map Complex.ofReal) * (D * Cd.map Complex.ofReal)ᴴ) = 0) ∧
    (jarlskogInv (Matrix.diagonal ![(0 : ℂ), 1, 2])
        (dft3 * Matrix.diagonal ![(0 : ℂ), 1, 3] * dft3ᴴ) = 4 * Real.sqrt 3 / 3) ∧
    (∀ (Y : Fin 3 → ℂ), (∀ i : Fin 3, star (Y i) = (rhoT.mulVec Y) i) →
      ∀ (au bu ad bd : ℝ),
        let Mu := (au : ℂ) • yS Y + (bu : ℂ) • yA Y
        let Md := (ad : ℂ) • yS Y + (bd : ℂ) • yA Y
        jarlskogInv (Mu * Muᴴ) (Md * Mdᴴ) = 0) :=
  UniversalRelativityCert.Physics.OrbifoldTauOmegaCKMSeesawPMNSObstructions.orbifold_tau_omega_ckm_seesaw_pmns_obstructions_headline
end

section
open UniversalRelativityCert.Arithmetic.SymplecticQuadraticRefinementsZMod2
open UniversalRelativityCert.Arithmetic.SL2SpinStructuresGamma02AndStrongCP
open UniversalRelativityCert.Arithmetic.Mp2ZEtaMultiplierAndJointCPTheta2
/-- **Proved:** Re-exports `mp2z_eta_multiplier_and_joint_cp_theta2_headline` unconditionally.
**Intuition:** Formalises `SL₂(ℤ/nℤ)` and `Γ₀(2)` mod `n` (`n = 2, 4, 8, 3, 24`), the genuine
metaplectic cover `Mp₂(ℤ)`, Dedekind `μ₂₄` and `θ₂/η³` multipliers, joint `Γ₀(2)`/`T⁻¹CP₀`
reality and strict infinite-product positivity on `Re τ = -1/2`, and the `qWrapR` cube. -/
@[unconditional]
theorem pillar3_mp2z_eta_multiplier_and_joint_cp_theta2 :
    (Fintype.card (SL2 (ZMod 2)) = 6 ∧
      Fintype.card {g : SL2 (ZMod 2) // inGamma02Mod2 g} = 2 ∧
      Fintype.card (SL2 (ZMod 4)) = 48 ∧
      Fintype.card {g : SL2 (ZMod 4) // inGamma02Mod4 g} = 16 ∧
      Fintype.card (SL2 (ZMod 8)) = 384 ∧
      Fintype.card {g : SL2 (ZMod 8) // inGamma02Mod8 g} = 128 ∧
      Fintype.card {k : SL2 (ZMod 8) // red84 k = 1} = 8 ∧
      Fintype.card {k : SL2 (ZMod 8) // red82 k = 1} = 64 ∧
      Fintype.card (SL2 (ZMod 3)) = 24 ∧
      Fintype.card (SL2 (ZMod 24)) = 9216 ∧
      Fintype.card {g : SL2 (ZMod 24) // inGamma02Mod24 g} = 3072) ∧
    ((mpS * mpT) ^ 3 = mpZ ∧ orderOf mpZ = 4 ∧ mpZ ^ 2 ≠ 1 ∧ mpZ ^ 4 = 1 ∧
      orderOf zeta24 = 24 ∧ epsZ = -Complex.I ∧ epsZ * Complex.I = 1 ∧
      epsZ ^ 2 = -1 ∧ epsST2Si = zeta24 ^ 2 ∧
      theta2EpsT / epsT ^ 3 = 1 ∧ theta2EpsST2Si / epsST2Si ^ 3 = -Complex.I ∧
      (theta2EpsST2Si / epsST2Si ^ 3) ^ 4 = 1) ∧
    ((∀ τ : ℂ, TinvCP0 τ = τ ↔ τ.re = -1 / 2) ∧
      (∀ τ : ℂ, τ ≠ 0 → (SCP0 τ = τ ↔ ‖τ‖ = 1)) ∧
      (∀ τ : ℂ, τ ≠ 0 → -1 / starRingEnd ℂ τ ≠ τ) ∧
      (∀ θ₂ η θ₂_t η_t : ℂ, η ≠ 0 →
        θ₂_t = Complex.exp (-Complex.I * Real.pi / 4) * starRingEnd ℂ θ₂ →
        η_t = Complex.exp (-Complex.I * Real.pi / 12) * starRingEnd ℂ η →
        θ₂_t / η_t ^ 3 = starRingEnd ℂ (θ₂ / η ^ 3) ∧
        θ₂_t ^ 3 / η_t ^ 9 = starRingEnd ℂ (θ₂ ^ 3 / η ^ 9))) ∧
    (∀ t : ℝ, 0 < t → t < 1 →
      Filter.Tendsto (ratioPartialProd t) Filter.atTop (nhds (ratioInfProd t)) ∧
      0 < ratioInfProd t) ∧
    ((∀ r s : Fin 4,
        ((-1 : ℤ) ^ (r.val * s.val)) ^ 3 * ((-1 : ℤ) ^ r.val) ^ 3 =
          qWrapR ((r.val : ZMod 2), (s.val : ZMod 2))) ∧
      qWrapR (1, 1) = 1 ∧ m2 (1, 1) = -1 ∧
      mobius (SL2_S * SL2_T) Complex.I = -1 / 2 + Complex.I / 2 ∧
      mobius (SL2_T⁻¹ * SL2_S) Complex.I = -1 + Complex.I ∧
      (1 - Complex.I) * Complex.exp (Complex.I * Real.pi / 4) = ((Real.sqrt 2 : ℝ) : ℂ)) :=
  UniversalRelativityCert.Arithmetic.Mp2ZEtaMultiplierAndJointCPTheta2.mp2z_eta_multiplier_and_joint_cp_theta2_headline
end

section
open scoped BigOperators
open UniversalRelativityCert.Physics.BrillLindquistBindingAndD3D4GreenIsotropy
/-- **Proved:** Re-exports `brill_lindquist_binding_and_d3_d4_green_isotropy_headline` unconditionally.
**Intuition:** Proves conformal-power rigidity `p = 4` from literal `Fin 3` Christoffel symbols,
`N`-body Brill–Lindquist harmonicity and Kelvin binding energy, and exact `D_d`/`F₄`
Green-symbol isotropy (`d = 4` unique for `O(k⁴)`). -/
@[unconditional]
theorem pillar4_brill_lindquist_binding_and_d3_d4_green_isotropy :
    (∀ p : ℝ,
      (∀ (ψ : ℝ) (dψ : Fin 3 → ℝ) (ddψ : Fin 3 → Fin 3 → ℝ),
        0 < ψ → (∀ i j, ddψ i j = ddψ j i) → lap3 ddψ = 0 →
          conformalScalarCurv3 p ψ dψ ddψ = 0) ↔ p = 0 ∨ p = 4) ∧
    (∀ (ψ : ℝ) (dψ : Fin 3 → ℝ) (ddψ : Fin 3 → Fin 3 → ℝ),
      0 < ψ → (∀ i j, ddψ i j = ddψ j i) →
        conformalScalarCurv3 4 ψ dψ ddψ = -8 * lap3 ddψ / ψ ^ (5 : ℕ)) ∧
    (∀ {N : ℕ} (m : Fin N → ℝ) (centres : Fin N → Fin 3 → ℝ) (x : Fin 3 → ℝ),
      (∀ k : Fin N, x ≠ centres k) → laplacian (blPsi m centres) x = 0) ∧
    ((∀ x₀ x : Fin 3 → ℝ, x ≠ x₀ →
        laplacian (fun y : Fin 3 → ℝ => (sqNorm (fun j => y j - x₀ j))⁻¹) x =
          2 / sqNorm (fun j => x j - x₀ j) ^ 2 ∧
        laplacian (fun y : Fin 3 → ℝ => (sqNorm (fun j => y j - x₀ j))⁻¹) x ≠ 0) ∧
     (∀ x₀ x : Fin 4 → ℝ, x ≠ x₀ →
        laplacian (fun y : Fin 4 → ℝ => (sqNorm (fun j => y j - x₀ j))⁻¹) x = 0)) ∧
    (∀ (x₀ y : Fin 3 → ℝ) (a : ℝ), y ≠ 0 →
      (∀ i j : Fin 3,
        deriv (fun t => kelvinMap x₀ a (Function.update y j t) i) (y j) =
          kelvinJacobian a y i j) ∧
      (∀ j l : Fin 3,
        ∑ i : Fin 3, kelvinJacobian a y i j * kelvinJacobian a y i l =
          (a / euclNorm y) ^ 4 * kronecker j l)) ∧
    (∀ (y v : Fin 3 → ℝ) (a d : ℝ), sqNorm v = d ^ 2 →
      d ^ 2 * sqNorm (fun c => a ^ 2 * y c - sqNorm y * v c) =
        sqNorm y * sqNorm (fun c => d ^ 2 * y c - a ^ 2 * v c)) ∧
    (∀ {N : ℕ} (m : Fin N → ℝ) (x : Fin N → Fin 3 → ℝ),
      mADM m - ∑ k : Fin N, mBare m x k = bindingEnergy m x) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ (m : Fin N → ℝ) (x : Fin N → Fin 3 → ℝ),
      (∀ i, 0 < m i) → Function.Injective x → bindingEnergy m x < 0) ∧
    (bindingEnergy eulerBrickMasses eulerBrickPos = -42496024957 / 2375621820000) ∧
    (∀ (d : ℕ) (k : Fin d → ℝ),
      (ddRoots d).card = 2 * d * (d - 1) ∧
      ddMoment d 2 k = 4 * ((d : ℝ) - 1) * powSum d 2 k ∧
      ddMoment d 4 k = 4 * ((d : ℝ) - 4) * powSum d 4 k + 12 * powSum d 2 k ^ 2 ∧
      ddMoment d 6 k = 4 * ((d : ℝ) - 16) * powSum d 6 k + 60 * powSum d 2 k * powSum d 4 k) ∧
    (∀ d : ℕ, 2 ≤ d → (max ((d : ℝ) / 4) (4 / (d : ℝ)) = 1 ↔ d = 4)) ∧
    (∀ k : Fin 3 → ℝ, 8 * powSum 3 2 k ^ 3 ≤ ddMoment 3 6 k ∧
      ddMoment 3 6 k ≤ 17 * powSum 3 2 k ^ 3) ∧
    (∀ k : Fin 4 → ℝ, 12 * powSum 4 2 k ^ 3 ≤ ddMoment 4 6 k ∧
      ddMoment 4 6 k ≤ 18 * powSum 4 2 k ^ 3) ∧
    (∀ k : Fin 4 → ℝ, f4UnitMoment6 k = (15 / 4) * powSum 4 2 k ^ 3) :=
  UniversalRelativityCert.Physics.BrillLindquistBindingAndD3D4GreenIsotropy.brill_lindquist_binding_and_d3_d4_green_isotropy_headline
end

end UniversalRelativityCert.Statements.CorePillars
