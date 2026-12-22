import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Principles.FoundingPrinciples
import UniversalRelativityCert.FoundingObject.CircleAndMobiusPairs
import UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid
import UniversalRelativityCert.FoundingObject.ProjectiveComplexification
import UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex
import UniversalRelativityCert.FoundingObject.SingularFounder
import UniversalRelativityCert.FoundingObject.EquivariantCoversAndDivisors
import UniversalRelativityCert.FoundingObject.RelativeCentreAndModularLattice
import UniversalRelativityCert.FoundingObject.RealLeafDualityAndPrime2Link
import UniversalRelativityCert.FoundingObject.ComplexBallAndCircleFamily
import UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface
import UniversalRelativityCert.FoundingObject.BlaschkeInviolateCircleAndHyperbolicClock
import UniversalRelativityCert.FoundingObject.BlaschkeCommutationAndKFoldTransport
import UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
import UniversalRelativityCert.FoundingObject.RP3DivisorQuotientAndTwistedHomology

/-!
# Founding Object Headline Statements & Unified Principles Instantiation

**Proved:** Unconditional (`𝒱 = ∅`) master certificate anchoring the three Founding Principles
(`Principles.FoundingPrinciples`) and all six founding-object modules in **one singular,
mark-free, scale-free space** `FoundingSpace := ℙ(sl₂(ℝ))`:
- **Principle I (`principle1_instantiated_by_covers`):** For every projective frame
  `g : GL (Fin 2) ℝ`, `frameCoverAction g` instantiates `NonInvertibleCoverAction` directly on
  `InviolateCircle`, covariantly under `GL₂(ℝ)` with scalar matrices acting trivially; upstairs
  on `SolenoidHistory` both `alphaSol n` and `betaSol n` are bijective and unramified at every
  divisor `d`; and frame-independent cover factorization `CoversFactor N d` coincides exactly
  with `(d : ℕ) ∣ (N : ℕ)` and hence with `properDivs (N : ℕ)`.
- **Principle II (`principle2_instantiated_by_projective_symmetry`):** `GL (Fin 2) ℝ` acts on
  `InviolateCircle` with `NoDistinguishedOriginOrScale`, sharp 3-transitivity, and trivial
  scalar action; bare-circle power maps (`n ≥ 2`) fail rotation equivariance; free involutions
  leave no fixed points; and both positive radial rescaling and `GL₂(ℝ)` orientation reversal
  commute with `compactSuspAct p` while preserving the unmarked three-point periodic set
  `{poleZero, finite 0 1, poleInf}`.
- **Principle III (`principle3_instantiated_by_singular_space`):** `mobiusPairEquiv` gives a
  `GL₂(ℝ)`-equivariant bijection `Sym2 InviolateCircle ≃ {x : FoundingSpace // IsNull x ∨
  IsHyperbolic x}` carrying `diagEmbed InviolateCircle` onto `IsNull` (`C₀`) and distinct pairs
  onto `IsHyperbolic` (`M°`), while `ellipticDiskEquivHPlus` identifies the complementary
  `IsElliptic` region (`D²`) with the upper half-plane `UpperHalfPlane` (`ℍ⁺`).
- **Complete Founding Object (`founding_object_headline`):** Single auditable theorem joining
  all three principles, `FoundingSpace`, Möbius pairs, projective complexification, equivariant
  covers, solenoid suspension and three-point clock, and divisor intersection complexes.

**Intuition:** Establishes that the entire core structure arises from one unmarked, scale-free
projective space `ℙ(sl₂(ℝ))` and its covariant non-invertible covers, with zero external inputs,
zero smoothness assumptions, and zero external library imports.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Statements.FoundingObject

open UniversalRelativityCert.Principles.FoundingPrinciples
open UniversalRelativityCert.FoundingObject.CircleAndMobiusPairs
open UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid
open UniversalRelativityCert.FoundingObject.ProjectiveComplexification
open UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex
open UniversalRelativityCert.FoundingObject.SingularFounder
open UniversalRelativityCert.FoundingObject.EquivariantCoversAndDivisors
open UniversalRelativityCert.FoundingObject.RelativeCentreAndModularLattice
open UniversalRelativityCert.FoundingObject.RealLeafDualityAndPrime2Link
open UniversalRelativityCert.FoundingObject.ComplexBallAndCircleFamily
open UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface
open scoped Matrix

/-- **Proved:** Instantiates Principle I directly on `InviolateCircle` via the `GL₂(ℝ)`-covariant
and scalar-invariant cover family `frameCoverAction g`, paired with upstairs solenoid
bijectivity, unramified continuation at every divisor `d`, and exact frame-independent
identification of intermediate cover factorizations with `properDivs (N : ℕ)`.
**Intuition:** Joins non-invertible covers, the solenoid, and the divisor intersection complex
directly to the single unmarked circle `C₀ ⊂ ℙ(sl₂(ℝ))`. -/
@[unconditional]
theorem principle1_instantiated_by_covers :
    (∀ (g : GL (Fin 2) ℝ) (n : ℕ+), 2 ≤ (n : ℕ) →
      ¬ Function.Bijective ((frameCoverAction g).act n)) ∧
    (∀ (h g : GL (Fin 2) ℝ) (n : ℕ+) (x : InviolateCircle),
      frameCover (h * g) n (h • x) = h • frameCover g n x) ∧
    (∀ (c : ℝ) (hc : c ≠ 0) (g : GL (Fin 2) ℝ) (n : ℕ+) (x : InviolateCircle),
      frameCover (scalarGL c hc * g) n x = frameCover g n x) ∧
    (∀ n : ℕ+, Function.Bijective (alphaSol n) ∧ Function.Bijective (betaSol n)) ∧
    (∀ (d k : ℕ+) (x : SolenoidHistory),
      coverMap k (levelProj (d * k) x) = levelProj d x) ∧
    (∀ (N d : ℕ+), CoversFactor N d ↔ (d : ℕ) ∣ (N : ℕ)) ∧
    (∀ (N : ℕ+) (d : ℕ),
      d ∈ properDivs (N : ℕ) ↔
        ∃ d' : ℕ+, (d' : ℕ) = d ∧ CoversFactor N d' ∧ 1 < (d' : ℕ) ∧ (d' : ℕ) < (N : ℕ)) :=
  ⟨fun g n hn => not_bijective_of_nonInjective_cover (frameCoverAction g) n hn,
   frameCover_covariant,
   frameCover_scalar_inv,
   fun n => ⟨alphaSol_bijective n, betaSol_bijective n⟩,
   levelProj_unramified,
   coversFactor_iff_dvd,
   properDivs_eq_intermediate_covers⟩

/-- **Proved:** Instantiates Principle II natively on `InviolateCircle` and `CompactSusp`:
`GL (Fin 2) ℝ` satisfies `NoDistinguishedOriginOrScale` with scalar matrices acting trivially
and sharp 3-transitivity on `InviolateCircle`; bare-circle power maps (`n ≥ 2`) fail rotation
equivariance; free involutions have empty fixed-point sets; and radial rescaling together with
`GL₂(ℝ)` orientation reversal commute with `compactSuspAct p` and preserve the unmarked
three-point periodic set `{poleZero, finite 0 1, poleInf}`.
**Intuition:** Certifies the absence of any distinguished origin, circle scale, or complex
scale across both the founding projective space and its solenoid suspension. -/
@[unconditional]
theorem principle2_instantiated_by_projective_symmetry :
    NoDistinguishedOriginOrScale (GL (Fin 2) ℝ) InviolateCircle ∧
    (∀ (c : ℝ) (hc : c ≠ 0) (x : FoundingSpace), scalarGL c hc • x = x) ∧
    ((∀ (p₁ p₂ p₃ q₁ q₂ q₃ : InviolateCircle),
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      ∃ g : GL (Fin 2) ℝ, g • p₁ = q₁ ∧ g • p₂ = q₂ ∧ g • p₃ = q₃) ∧
     (∀ (p₁ p₂ p₃ : InviolateCircle) (g : GL (Fin 2) ℝ),
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      g • p₁ = p₁ → g • p₂ = p₂ → g • p₃ = p₃ →
      ∀ x : InviolateCircle, g • x = x)) ∧
    (∀ n : ℕ+, 2 ≤ (n : ℕ) →
      ¬ (∀ u z : UniversalRelativityCert.Principles.FoundingPrinciples.CircleS1,
        powerMap n (rot u z) = rot u (powerMap n z))) ∧
    IsEmpty {b : Bool // (!b) = b} ∧
    (∀ (lam : ℝ) (p : ℕ+) (q : CompactSusp),
      radialRescale lam (compactSuspAct p q) = compactSuspAct p (radialRescale lam q)) ∧
    (∀ (lam : ℝ) (q : CompactSusp),
      (q = .poleZero ∨ q = .finite 0 1 ∨ q = .poleInf) → radialRescale lam q = q) ∧
    (∀ (g : GL (Fin 2) ℝ) (p : ℕ+) (q : CompactSusp),
      suspOrientAct g (compactSuspAct p q) = compactSuspAct p (suspOrientAct g q)) ∧
    (∀ (g : GL (Fin 2) ℝ) (q : CompactSusp),
      (q = .poleZero ∨ q = .finite 0 1 ∨ q = .poleInf) ↔
        (suspOrientAct g q = .poleZero ∨ suspOrientAct g q = .finite 0 1 ∨
          suspOrientAct g q = .poleInf)) :=
  ⟨inviolateCircle_no_origin_or_scale,
   scalar_acts_trivially,
   inviolateCircle_sharply_three_transitive,
   power_map_not_rotation_equivariant,
   bool_not_fixed_empty,
   radialRescale_comm_compactSuspAct,
   radialRescale_fixes_three_points,
   suspOrientAct_comm_compactSuspAct,
   suspOrientAct_preserves_three_points⟩

/-- **Proved:** Instantiates Principle III directly on `FoundingSpace = ℙ(sl₂(ℝ))`:
`FoundingSpace` splits exclusively into `IsHyperbolic` (`M°`), `IsNull` (`C₀`), and
`IsElliptic` (`D²`); `mobiusPairEquiv` identifies `Sym2 InviolateCircle` `GL₂(ℝ)`-equivariantly
with `M° ⊔ C₀`, sending `diagEmbed InviolateCircle` onto `IsNull` and distinct pairs onto
`IsHyperbolic`; and `ellipticDiskEquivHPlus` identifies `EllipticDisk` with `UpperHalfPlane`
(`SL₂(ℝ)`-equivariantly for `det g = 1` and anti-holomorphically for `det g < 0`).
**Intuition:** Shows that the single projective space `ℙ(sl₂(ℝ))` simultaneously carries the
inviolate circle, its Möbius pair interior, and its complex-structure disk with full `PGL₂(ℝ)`
symmetry. -/
@[unconditional]
theorem principle3_instantiated_by_singular_space :
    (∀ x : FoundingSpace, IsHyperbolic x ∨ IsNull x ∨ IsElliptic x) ∧
    (∀ (g : GL (Fin 2) ℝ) (u : Sym2 InviolateCircle),
      g • (mobiusPairEquiv u).1 = (mobiusPairEquiv (Sym2.map (g • ·) u)).1) ∧
    (∀ u : Sym2 InviolateCircle,
      (IsNull (mobiusPairEquiv u).1 ↔ u ∈ Set.range (diagEmbed InviolateCircle)) ∧
      (IsHyperbolic (mobiusPairEquiv u).1 ↔ u ∉ Set.range (diagEmbed InviolateCircle))) ∧
    (∀ (g : GL (Fin 2) ℝ) (x : EllipticDisk),
      Matrix.det g.1 = 1 →
        (ellipticDiskEquivHPlus (g • x)).1 = mobiusC g.1 (ellipticDiskEquivHPlus x).1) ∧
    (∀ (g : GL (Fin 2) ℝ) (x : EllipticDisk),
      Matrix.det g.1 < 0 →
        (ellipticDiskEquivHPlus (g • x)).1 = mobiusC g.1 (star (ellipticDiskEquivHPlus x).1)) :=
  ⟨foundingSpace_partition,
   mobiusPairEquiv_equivariant,
   mobiusPairEquiv_diag_iff,
   fun g x hg => ellipticDiskEquivHPlus_sl2_equivariant g hg x,
   fun g x hg => ellipticDiskEquivHPlus_gl2_reversal g hg x⟩

/-- **Proved:** Master unconditional (`𝒱 = ∅`) certificate uniting the three Founding Principles
with the single mark-free, scale-free object `FoundingSpace = ℙ(sl₂(ℝ))`, its `GL₂(ℝ)`-equivariant
Möbius pair bijection and elliptic upper half-plane, its covariant non-invertible cover family,
its solenoid suspension and exact three-point periodic set, its cyclic good-cover threshold
(`3`-before-`2`), and its frame-independent divisor intersection complex `D°(N)` with exact
`ℝP² = D°(210)/ι` `ℤ/2` torsion.
**Intuition:** Serves as the single machine-audited front door showing that all parts of the
founding object are joined together without marks, scales, or external inputs. -/
@[unconditional]
theorem founding_object_headline :
    -- Singular Founding Space & Principle III
    (∀ x : FoundingSpace, IsHyperbolic x ∨ IsNull x ∨ IsElliptic x) ∧
    (∀ (c : ℝ) (hc : c ≠ 0) (x : FoundingSpace), scalarGL c hc • x = x) ∧
    (∀ (g : GL (Fin 2) ℝ) (u : Sym2 InviolateCircle),
      g • (mobiusPairEquiv u).1 = (mobiusPairEquiv (Sym2.map (g • ·) u)).1) ∧
    (∀ u : Sym2 InviolateCircle,
      (IsNull (mobiusPairEquiv u).1 ↔ u ∈ Set.range (diagEmbed InviolateCircle)) ∧
      (IsHyperbolic (mobiusPairEquiv u).1 ↔ u ∉ Set.range (diagEmbed InviolateCircle))) ∧
    -- Zero marks & zero scales (Principle II)
    NoDistinguishedOriginOrScale (GL (Fin 2) ℝ) InviolateCircle ∧
    (∀ (p₁ p₂ p₃ : InviolateCircle) (g : GL (Fin 2) ℝ),
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      g • p₁ = p₁ → g • p₂ = p₂ → g • p₃ = p₃ →
      ∀ x : InviolateCircle, g • x = x) ∧
    (∀ (g : GL (Fin 2) ℝ) (x : EllipticDisk),
      Matrix.det g.1 = 1 →
        (ellipticDiskEquivHPlus (g • x)).1 = mobiusC g.1 (ellipticDiskEquivHPlus x).1) ∧
    (∀ (g : GL (Fin 2) ℝ) (x : EllipticDisk),
      Matrix.det g.1 < 0 →
        (ellipticDiskEquivHPlus (g • x)).1 = mobiusC g.1 (star (ellipticDiskEquivHPlus x).1)) ∧
    -- Covariant non-invertible covers on InviolateCircle & divisor factorization (Principle I)
    (∀ (g : GL (Fin 2) ℝ) (n : ℕ+), 2 ≤ (n : ℕ) →
      ¬ Function.Bijective ((frameCoverAction g).act n)) ∧
    (∀ (h g : GL (Fin 2) ℝ) (n : ℕ+) (x : InviolateCircle),
      frameCover (h * g) n (h • x) = h • frameCover g n x) ∧
    (∀ (N d : ℕ+), CoversFactor N d ↔ (d : ℕ) ∣ (N : ℕ)) ∧
    (∀ (N : ℕ+) (d : ℕ),
      d ∈ properDivs (N : ℕ) ↔
        ∃ d' : ℕ+, (d' : ℕ) = d ∧ CoversFactor N d' ∧ 1 < (d' : ℕ) ∧ (d' : ℕ) < (N : ℕ)) ∧
    -- Solenoid reversibility, prime-2 twist & unmarked 3-point suspension clock
    (∀ n : ℕ+, Function.Bijective (alphaSol n) ∧ Function.Bijective (betaSol n)) ∧
    (∃ x : SolenoidHistory, x.val 1 = 1 ∧ (betaSol 2 x).val 1 ≠ 1) ∧
    (∀ (p : ℕ+), 2 ≤ (p : ℕ) → ∀ (k : ℕ), 1 ≤ k → ∀ (q : CompactSusp),
      (compactSuspAct p)^[k] q = q ↔ q = .poleZero ∨ q = .finite 0 1 ∨ q = .poleInf) ∧
    (∀ (lam : ℝ) (q : CompactSusp),
      (q = .poleZero ∨ q = .finite 0 1 ∨ q = .poleInf) → radialRescale lam q = q) ∧
    (∀ (g : GL (Fin 2) ℝ) (q : CompactSusp),
      (q = .poleZero ∨ q = .finite 0 1 ∨ q = .poleInf) ↔
        (suspOrientAct g q = .poleZero ∨ suspOrientAct g q = .finite 0 1 ∨
          suspOrientAct g q = .poleInf)) ∧
    -- Good-cover nerve threshold (3-before-2)
    (∀ A B : ProperArc 3, ¬ coversEdges2 A B) ∧
    -- Divisor intersection complex & ℝP² ℤ/2 torsion
    (∀ (N : ℕ), Squarefree N → ∀ k : ℕ,
      Nat.card (properDivChains N k) = orderedSurj N.primeFactors.card (k + 2)) ∧
    (rp2Bdry1 * rp2Bdry2 = 0 ∧
      (¬ ∃ z : Fin 12 → ℤ, rp2Bdry2.mulVec z = rp2TorsionCycle)) ∧
    -- Relative shared centre [A₁, A₂], cover-coincidence μ_∞, and modular lattice U₁ ⊕ U₂
    (∀ p₁ q₁ p₂ q₂ : ℝ,
      Matrix.det (lieBracket (pairMatrix (some p₁) (some q₁)) (pairMatrix (some p₂) (some q₂))) =
        -16 * (p₁ - p₂) * (p₁ - q₂) * (q₁ - p₂) * (q₁ - q₂)) ∧
    (lieBracket (pairMatrix (some 0) none) (pairMatrix (some 1) (some (-1))) =
      (-4 : ℝ) • ellInv 0 1 ∧
      Matrix.det (lieBracket (pairMatrix (some 0) none) (pairMatrix (some 1) (some (-1)))) = 16) ∧
    (∀ θ : ℝ,
      (∃ m n : ℕ+, m ≠ n ∧ coverMap m (expAngle θ) = coverMap n (expAngle θ)) ↔
        IsRationalAngle θ) ∧
    ((cayleyEquiv (some 2)).1 = (3 - 4 * Complex.I) / 5 ∧
      ∀ n : ℕ+, (cayleyEquiv (some 2)).1 ^ (n : ℕ) ≠ 1) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      M = M 0 0 • E11 + M 0 1 • E12 + M 1 0 • E21 + M 1 1 • E22) ∧
    (u1u2Gram = !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0] ∧
      Matrix.det u1u2Gram = 1) ∧
    (∀ t z x y : ℝ,
      Matrix.det !![t + x, y - z; y + z, t - x] = (t ^ 2 + z ^ 2) - (x ^ 2 + y ^ 2)) ∧
    -- Real leaf ℝ ↪ Σ (ℤ = ℝ ∩ ℤ̂), Pontryagin self-duality (ℝ̂ ≅ ℝ), and unique p = 2 link iff
    (Function.Injective realLeaf ∧
      (∀ t : ℝ, (realLeaf t).val 1 = 1 ↔ ∃ k : ℤ, (k : ℝ) = t) ∧
      (tauSol = realLeaf (1 / 2)) ∧
      (∀ (χ : ℝ → UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid.CircleS1), Continuous χ →
        (∀ s t : ℝ, (χ (s + t)).1 = (χ s).1 * (χ t).1) →
        ∃! ξ : ℝ, ∀ t : ℝ, χ t = realChar ξ t) ∧
      (∀ (p : ℕ) (hp : p.Prime) (τ : SolenoidHistory) (q : ℝ × SolenoidHistory),
        q.1 ≠ 0 →
        let pNat : ℕ+ := ⟨p, hp.pos⟩
        suspAct pNat (suspDeck τ (suspActInv pNat q)) = (suspDeck τ)^[p] q ↔ p ≠ 2) ∧
      (∀ (n : ℕ+) (τ : SolenoidHistory) (q : ℝ × SolenoidHistory),
        suspAct n (unlinkedDeck τ (suspActInv n q)) = (unlinkedDeck τ)^[n] q)) :=
  ⟨foundingSpace_partition,
   scalar_acts_trivially,
   mobiusPairEquiv_equivariant,
   mobiusPairEquiv_diag_iff,
   inviolateCircle_no_origin_or_scale,
   inviolateCircle_sharply_three_transitive.2,
   fun g x hg => ellipticDiskEquivHPlus_sl2_equivariant g hg x,
   fun g x hg => ellipticDiskEquivHPlus_gl2_reversal g hg x,
   principle1_instantiated_by_covers.1,
   frameCover_covariant,
   coversFactor_iff_dvd,
   properDivs_eq_intermediate_covers,
   recursive_covers_and_solenoid_headline.2.2.2.2.1,
   recursive_covers_and_solenoid_headline.2.2.2.2.2.2.1,
   recursive_covers_and_solenoid_headline.2.2.2.2.2.2.2.2,
   radialRescale_fixes_three_points,
   suspOrientAct_preserves_three_points,
   projective_complexification_headline.1.1,
   divisor_intersection_complex_headline.1.2.2.1,
   ⟨divisor_intersection_complex_headline.2.2.2.2.1,
    divisor_intersection_complex_headline.2.2.2.2.2.2.2.2.2.1⟩,
   lieBracket_pairMatrix_det,
   ⟨canonical_crossing_chords_centre.1, canonical_crossing_chords_centre.2.1⟩,
   coverMap_coincidence_iff_rational_angle,
   cayley_two_not_root_of_unity,
   sl2Z_generates_M2Z,
   M2Z_det_is_U1_oplus_U2,
   M2R_complex_scaling_signature_2_2,
   ⟨realLeaf_injective,
    realLeaf_mem_profiniteFibre_iff,
    tauSol_eq_realLeaf_half,
    continuous_hom_real_eq_realChar,
    prime_linked_boundary_defect_iff,
    prime_unlinked_boundary_no_defect⟩⟩

/-- **Proved:** Re-exports `complex_ball_and_circle_family_headline` unconditionally (`𝒱 = ∅`).
**Intuition:** Joins the `(1, 3)` complex ball and circle frame family `Herm₂(ℂ)`, real-form
bifurcation against `M₂(ℝ)` `(2, 2)`, and spontaneous Julia-circle emergence (commuting lock
plus cardioid circle-breaking witness) directly to the founding-object certificate barrel. -/
@[unconditional]
theorem complex_ball_and_julia_circle_headline :
    (∀ t x y z : ℝ,
      (hermMat t x y z)ᴴ = hermMat t x y z ∧
      (hermMat t x y z).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ)) ∧
    (∀ g H : Matrix (Fin 2) (Fin 2) ℂ,
      (congAct g H).det = (Complex.normSq g.det : ℂ) * H.det ∧
      (g.det = 0 → (congAct g H).det = 0)) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) ℂ,
      g.det = 1 → (congAct g 1 = 1 ↔ g 0 0 = star (g 1 1) ∧ g 0 1 = -star (g 1 0))) ∧
    (∀ (c : ℂ) (R w : ℝ),
      (circleHerm c R).det = (-(R ^ 2) : ℂ) ∧
      (detBC (circleHerm c R) 1 = 0 ↔ R ^ 2 = 1 + Complex.normSq c) ∧
      (star ![(w : ℂ), 1] ⬝ᵥ (circleHerm c R).mulVec ![(w : ℂ), 1] = 0 ↔
        Complex.normSq ((w : ℂ) - c) = R ^ 2)) ∧
    (∀ (t z x y : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ),
      (realSplitMat t z x y).det = (((t ^ 2 + z ^ 2) - (x ^ 2 + y ^ 2) : ℝ) : ℂ) ∧
      ((Mᴴ = M ∧ ∀ i j : Fin 2, (M i j).im = 0) ↔
        (Mᵀ = M ∧ ∀ i j : Fin 2, (M i j).im = 0))) ∧
    (∀ c : ℂ, c ≠ 0 → ¬ ∃! R : ℝ, 0 < R ∧ ‖c‖ * R = R) ∧
    (∀ (c : ℂ), c ≠ 0 → ∀ n : ℕ, 2 ≤ n →
      0 < juliaRadius c n ∧
      (∀ R : ℝ, 0 < R → (‖c‖ * R ^ n = R ↔ R = juliaRadius c n)) ∧
      (∀ R : ℝ, 0 < R → R < juliaRadius c n → ‖c‖ * R ^ n < R) ∧
      (∀ R : ℝ, juliaRadius c n < R → R < ‖c‖ * R ^ n)) ∧
    (∀ (c₁ c₂ : ℂ), c₁ ≠ 0 → c₂ ≠ 0 → ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
      (∀ w : ℂ, scaledPow c₁ m (scaledPow c₂ n w) = scaledPow c₂ n (scaledPow c₁ m w)) →
      juliaRadius c₁ m = juliaRadius c₂ n) ∧
    (crossRatioC 0 2 (1 + Complex.I) (1 - Complex.I)).im = 0 ∧
    (crossRatioC 0 4 (2 * Complex.I) (-2 * Complex.I)).im = -4 / 5 :=
  UniversalRelativityCert.FoundingObject.ComplexBallAndCircleFamily.complex_ball_and_circle_family_headline

/-- **Proved:** Re-exports `observer_space_and_roman_surface_headline` unconditionally (`𝒱 = ∅`).
**Intuition:** Joins log-radial linearisation `x ↦ n x`, degree-`2` full tower locking
`c_n = b^(n-1)`, `m ≥ 3` phase-ambiguity contrast, the exact `PGL₂(ℂ)` centraliser
(`C₂` at `n = 2`), pole-pair stabiliser `ℂˣ ⋊ C₂`, `SU(2) → SO(3)`, Steiner's Roman surface /
nematic `Q`-tensor embedding of `ℝP²`, and `SO(3)/C₂ ≅ UT(ℝP²)` to the founding-object barrel. -/
@[unconditional]
theorem degree_two_observer_space_and_roman_surface_headline :
    (∀ (c : ℂ), c ≠ 0 → ∀ n : ℕ, 2 ≤ n → ∀ R : ℝ, 0 < R →
      logRadialCoord c n (‖c‖ * R ^ n) = (n : ℝ) * logRadialCoord c n R) ∧
    (∀ (b c : ℂ), b ≠ 0 → c ≠ 0 → ∀ n : ℕ, 1 ≤ n →
      ((∀ z : ℂ, scaledPow b 2 (scaledPow c n z) = scaledPow c n (scaledPow b 2 z)) ↔
        c = b ^ (n - 1))) ∧
    (∀ (c₁ c₂ ζ : ℂ), c₁ ≠ 0 → c₂ ≠ 0 → ∀ (m n : ℕ), 3 ≤ m → 2 ≤ n → ζ ^ (m - 1) = 1 →
      (∀ z : ℂ, scaledPow c₁ m (scaledPow c₂ n z) = scaledPow c₂ n (scaledPow c₁ m z)) →
      (∀ z : ℂ,
        scaledPow c₁ m (scaledPow (ζ * c₂) n z) = scaledPow (ζ * c₂) n (scaledPow c₁ m z))) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det ≠ 0 →
      (projCommutesWithPow 2 g ↔
        (∃ d : ℂ, d ≠ 0 ∧ g = d • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∨
        (∃ c : ℂ, c ≠ 0 ∧ g = c • poleSwapJ))) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det ≠ 0 →
      ((∃ μ : ℂ, μ ≠ 0 ∧ symCongAct g poleSwapJ = μ • poleSwapJ) ↔
        (∃ d lam : ℂ, d ≠ 0 ∧ lam ≠ 0 ∧ g = d • !![lam, 0; 0, 1]) ∨
        (∃ c lam : ℂ, c ≠ 0 ∧ lam ≠ 0 ∧ g = c • !![0, lam; 1, 0]))) ∧
    (su2ToSO3 iSigma1 = rotXPi ∧
      (∀ n m : Fin 3 → ℝ, unitS2 n → unitS2 m → (nematicQ n = nematicQ m ↔ m = n ∨ m = -n)) ∧
      (∀ n : Fin 3 → ℝ, unitS2 n →
        let p := romanMap n
        p 0 ^ 2 * p 1 ^ 2 + p 1 ^ 2 * p 2 ^ 2 + p 2 ^ 2 * p 0 ^ 2 - p 0 * p 1 * p 2 = 0) ∧
      (∀ R : Matrix (Fin 3) (Fin 3) ℝ,
        (R * rotXPi) * rotZQuarterᵀ = (R * rotZQuarterᵀ) * rotYPi)) :=
  UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface.observer_space_and_roman_surface_headline

section
open UniversalRelativityCert.FoundingObject.BlaschkeInviolateCircleAndHyperbolicClock
/-- **Proved:** Re-exports `blaschke_inviolate_circle_and_hyperbolic_clock_headline` unconditionally.
**Intuition:** Joins finite Blaschke circle invariance, Poisson dilation, Vieta preimage conservation,
Jensen entropy deficits, Cantor-sink negative control, and degree-`2` hyperbolic clock uniqueness. -/
@[unconditional]
theorem blaschke_inviolate_circle_and_hyperbolic_clock_reexport
    {a z u w1 w2 : ℂ} {r ρ q : ℝ} {k : ℕ}
    (ha : Complex.normSq a < 1) (hz : Complex.normSq z = 1) (hu : Complex.normSq u = 1)
    (hsum : w1 + w2 = a - star a * z) (hprod : w1 * w2 = -z) (hne : w1 ≠ w2)
    (hr0 : 0 < r) (hr1 : r < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    Complex.normSq (blaschke2 a z) = 1 ∧
    Complex.normSq (u * blaschke2 a z) = 1 ∧
    blaschke2 a 0 = 0 ∧
    blaschke2Deriv a 0 = -a ∧
    (∀ z' : ℂ, 0 < Complex.normSq z' → Complex.normSq z' < 1 →
      Complex.normSq (blaschke2 a z') < Complex.normSq z') ∧
    z * blaschke2Deriv a z / blaschke2 a z =
      (1 : ℂ) + (((1 - Complex.normSq a) / Complex.normSq (z - a) : ℝ) : ℂ) ∧
    1 < 2 / (1 + Real.sqrt (Complex.normSq a)) ∧
    ((w1 * blaschke2Deriv a w1) / z)⁻¹ + ((w2 * blaschke2Deriv a w2) / z)⁻¹ = 1 ∧
    Complex.normSq (blaschke3 r z) = 1 ∧
    z * blaschke3Deriv r z / blaschke3 r z =
      (1 : ℂ) +
        (((1 - r ^ 2) / Complex.normSq (z - (r : ℂ)) : ℝ) : ℂ) +
        (((1 - r ^ 2) / Complex.normSq (z + (r : ℂ)) : ℝ) : ℂ) ∧
    1 < 1 + 2 * (1 - r ^ 2) / (1 + r ^ 2) ∧
    jensenH2 0 = Real.log 2 ∧ 0 < jensenH2 r ∧ jensenH2 r < Real.log 2 ∧
    jensenH3 0 = Real.log 3 ∧ 0 < jensenH3 r ∧ jensenH3 r < Real.log 3 ∧
    Complex.normSq (cantorSink z) = 1 ∧
    cantorSink 0 = (1 : ℂ) / 4 ∧
    cantorSink 1 = 1 ∧ cantorSinkDeriv 1 = (2 : ℂ) / 3 ∧
    cantorSink (-1) = 1 ∧ cantorSinkDeriv (-1) = -6 ∧
    bSpeedK 1 (rOfRho ρ) (-1) / bSpeedK 1 (rOfRho ρ) 1 = Real.exp (-ρ) ∧
    -Real.log (bSpeedK 1 (rOfRho ρ) (-1) / bSpeedK 1 (rOfRho ρ) 1) = ρ ∧
    (bSpeedK k q (-1) / bSpeedK k q 1 = (1 - q) / (1 + q) ↔ k = 1) ∧
    bSpeedK 1 (1 / 2) (-1) / bSpeedK 1 (1 / 2) 1 = 1 / 3 ∧
    bSpeedK 2 (1 / 2) (-1) / bSpeedK 2 (1 / 2) 1 = 5 / 21 ∧
    bSpeedK 3 (1 / 2) (-1) / bSpeedK 3 (1 / 2) 1 = 1 / 5 ∧
    bSpeedK 4 (1 / 2) (-1) / bSpeedK 4 (1 / 2) 1 = 7 / 39 ∧
    bSpeedK 5 (1 / 2) (-1) / bSpeedK 5 (1 / 2) 1 = 1 / 6 :=
  UniversalRelativityCert.FoundingObject.BlaschkeInviolateCircleAndHyperbolicClock.blaschke_inviolate_circle_and_hyperbolic_clock_headline ha hz hu hsum hprod hne hr0 hr1 hq0 hq1
end

section
open UniversalRelativityCert.FoundingObject.BlaschkeCommutationAndKFoldTransport
/-- **Proved:** Re-exports `blaschke_commutation_and_kfold_transport_headline` unconditionally.
**Intuition:** Isolates centred monomials via Blaschke commutation rigidity and certifies the
exact `k`-fold refinement transport square, clock-profile conservation, and entropy deficits. -/
@[unconditional]
theorem blaschke_commutation_and_kfold_transport_reexport :
    (∀ (a z : ℂ) (r : ℝ),
      1 - star a * z ≠ 0 → 1 - (r : ℂ) ^ 2 * z ^ 2 ≠ 0 →
      1 - star a * blaschkeG r z ≠ 0 → 1 - (r : ℂ) ^ 2 * blaschkeF a z ^ 2 ≠ 0 →
      blaschkeF a (blaschkeG r z) - blaschkeG r (blaschkeF a z) =
        coeff2 a r * z ^ 2 + coeff3 a r * z ^ 3 + z ^ 4 * blaschkeCommRem a r z) ∧
    (∀ (a : ℂ) (r : ℝ), Complex.normSq a < 1 → 0 ≤ r → r < 1 →
      ((coeff2 a r = 0 ∧ coeff3 a r = 0) ↔ (a = 0 ∧ r = 0))) ∧
    (∀ (a : ℂ) (m : ℕ), 0 < Complex.normSq a → Complex.normSq a < 1 → 2 ≤ m →
      Function.Injective (fun k : ℕ => a ^ (m ^ k))) ∧
    (∀ (r : ℝ) (k : ℕ) (z : ℂ), Bk r k z ^ k = Btilde (r ^ k) k (z ^ k)) ∧
    (∀ (r : ℝ) (k : ℕ), 0 < r → r < 1 → 2 ≤ k →
      (r ^ k) ^ k = r ^ (k * k) ∧ r ^ (k * k) < r ^ k) ∧
    (∀ (r : ℝ) (k : ℕ) (z : ℂ), 1 ≤ k → 0 ≤ r → r < 1 → Complex.normSq z = 1 →
      z * BkDeriv r k z / Bk r k z =
        z ^ k * BtildeDeriv (r ^ k) k (z ^ k) / Btilde (r ^ k) k (z ^ k) ∧
      z * BkDeriv r k z / Bk r k z =
        ((1 + (k : ℝ) * (1 - r ^ (2 * k)) / Complex.normSq (z ^ k - (r : ℂ) ^ k) : ℝ) : ℂ)) ∧
    (∀ (k : ℕ) (q : ℝ), 1 ≤ k → 0 < q → q < 1 →
      1 < jensenOuterRoot k q ∧
      0 < jensenHk k q ∧
      jensenHk k q < Real.log ((k : ℝ) + 1) ∧
      0 < Real.log ((k : ℝ) + 1) - jensenHk k q) ∧
    (∀ r : ℝ,
      jensenHk 1 r = Real.log (1 + Real.sqrt (1 - r ^ 2)) ∧
      jensenHk 2 (r ^ 2) =
        Real.log ((3 - r ^ 4 + Real.sqrt ((1 - r ^ 4) * (9 - r ^ 4))) / 2) ∧
      jensenHk 3 (r ^ 3) =
        Real.log (2 - r ^ 6 + Real.sqrt ((1 - r ^ 6) * (4 - r ^ 6)))) ∧
    (Bk (1 / 2) 2 (1 / 2) ^ 2 ≠ Btilde (1 / 2) 2 ((1 / 2 : ℂ) ^ 2) ∧
      Bk (1 / 2) 2 ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ ^ 2 ≠
        Btilde (1 / 2) 2 (⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ ^ 2)) :=
  UniversalRelativityCert.FoundingObject.BlaschkeCommutationAndKFoldTransport.blaschke_commutation_and_kfold_transport_headline
end

section
open UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
/-- **Proved:** Re-exports `projective_centre_curvature_and_cubic_fibre_headline` unconditionally.
**Intuition:** Certifies the `S₃`-invariant Hermitian centre in `B³`, Eisenstein polar cross-ratios,
non-commuting overlapping-triple centres `[H₁, H₂] ≠ 0`, cubic preimage hexagon, and exchange law. -/
@[unconditional]
theorem projective_centre_curvature_and_cubic_fibre_reexport :
    (omegaC ^ 3 = 1 ∧ 1 + omegaC + omegaC ^ 2 = 0 ∧ Complex.normSq omegaC = 1) ∧
    (R3 * R3ᴴ = 1 ∧ R3.det = 1 ∧ S2 * S2ᴴ = 1 ∧ S2.det = 1) ∧
    (R3 ^ 3 = 1 ∧ S2 ^ 2 = -1 ∧ S2 * R3 = R3 ^ 2 * S2) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      centreMat (M * 1) = centreMat M ∧ centreMat (M * R3) = centreMat M ∧
      centreMat (M * R3 ^ 2) = centreMat M ∧ centreMat (M * S2) = centreMat M ∧
      centreMat (M * (R3 * S2)) = centreMat M ∧ centreMat (M * (R3 ^ 2 * S2)) = centreMat M) ∧
    (lamP = -omegaC ^ 2 ∧ lamM = -omegaC ∧
      crossRatio (1, 1) (omegaC, 1) (omegaC ^ 2, 1) (0, 1) = lamP ∧
      crossRatio (1, 1) (omegaC, 1) (omegaC ^ 2, 1) (1, 0) = lamM) ∧
    (∀ p4 : ℂ × ℂ, hdet p4 (omegaC ^ 2, 1) ≠ 0 →
      (crossRatio (1, 1) (omegaC, 1) (omegaC ^ 2, 1) p4 = lamP → p4.1 = 0) ∧
      (crossRatio (1, 1) (omegaC, 1) (omegaC ^ 2, 1) p4 = lamM → p4.2 = 0)) ∧
    (H1ᴴ = H1 ∧ H2ᴴ = H2 ∧ 0 < (H1 0 0).re ∧ 0 < (H2 0 0).re ∧
      H1.det = 1 ∧ H2.det = 1 ∧ H1.trace = 7 / 3 ∧ H2.trace = 7 / 3 ∧
      (H1Inv * H2).trace = 7 / 3) ∧
    ((H1 * H2 - H2 * H1) 0 0 = -((Real.sqrt 3 / 9 : ℝ) : ℂ) * Complex.I ∧
      (H1 * H2 - H2 * H1) 0 0 ≠ 0 ∧ H1 ≠ H0 ∧ H2 ≠ H0 ∧ H1 * H2 ≠ H2 * H1) ∧
    (∀ b : ℂ, b ≠ 0 →
      (∀ z : ℂ, powMap (b ^ 2) 3 z = b⁻¹ ↔
        z = b⁻¹ ∨ z = omegaC * b⁻¹ ∨ z = omegaC ^ 2 * b⁻¹) ∧
      (b⁻¹ ≠ omegaC * b⁻¹ ∧ b⁻¹ ≠ omegaC ^ 2 * b⁻¹ ∧ omegaC * b⁻¹ ≠ omegaC ^ 2 * b⁻¹) ∧
      (hexV b 0 = b⁻¹ ∧ hexV b 2 = omegaC * b⁻¹ ∧ hexV b 4 = omegaC ^ 2 * b⁻¹) ∧
      (∀ k : Fin 6, Complex.normSq (hexV b k) = Complex.normSq b⁻¹) ∧
      (∀ k : Fin 6, Complex.normSq (hexV b (k + 1) - hexV b k) = Complex.normSq b⁻¹) ∧
      (hexV b 0 + hexV b 3 = 0 ∧ hexV b 1 + hexV b 4 = 0 ∧ hexV b 2 + hexV b 5 = 0) ∧
      (∀ k : Fin 6, (b * hexV b k) ^ 6 = 1)) ∧
    (∀ c a z : ℂ, ∀ n : ℕ, a ≠ 0 → z ≠ 0 → c ≠ 0 →
      powMap c n (exchangeL a z) = exchangeL (powMap c n a) (powMap c n z)) ∧
    (powMap 1 2 (exchangeLBad 1 1) ≠ exchangeLBad (powMap 1 2 1) (powMap 1 2 1)) :=
  UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre.projective_centre_curvature_and_cubic_fibre_headline
end

section
open UniversalRelativityCert.FoundingObject.RP3DivisorQuotientAndTwistedHomology
/-- **Proved:** Re-exports `rp3_divisor_quotient_and_twisted_homology_headline` unconditionally.
**Intuition:** Extends the divisor-quotient ladder from `ℝP² = D°(210)/ι` to orientable
`ℝP³ = D°(2310)/ι` with `ℤ/2` torsion and strictly positive twisted Hodge gaps `Δ₀, Δ₃`. -/
@[unconditional]
theorem rp3_divisor_quotient_and_twisted_homology_reexport :
    (∀ (N : ℕ) (hsq : Squarefree N) (hN : 1 < N) (ε : ℤ), ε = 1 ∨ ε = -1 →
      ∀ k : ℕ, quotBdry N hsq hN ε k ∘ₗ quotBdry N hsq hN ε (k + 1) = 0) ∧
    (Nat.card (canonChains 2310 0) = 15 ∧
     Nat.card (canonChains 2310 1) = 75 ∧
     Nat.card (canonChains 2310 2) = 120 ∧
     Nat.card (canonChains 2310 3) = 60 ∧
     ((15 : ℤ) - 75 + 120 - 60 = 0) ∧
     (revSgn 0 = 1 ∧ revSgn 1 = -1 ∧ revSgn 2 = -1 ∧ revSgn 3 = 1) ∧
     d1 ∘ₗ d2 = 0 ∧ d2 ∘ₗ d3 = 0 ∧ d1Tw ∘ₗ d2Tw = 0 ∧ d2Tw ∘ₗ d3Tw = 0) ∧
    ((∀ s : Fin 60, rp3Z3 s = 1 ∨ rp3Z3 s = -1) ∧
     rp3Z3 ≠ 0 ∧ d3 rp3Z3 = 0 ∧
     rp3C1 ≠ 0 ∧ d1 rp3C1 = 0 ∧ d2 rp3B2 = (2 : ℤ) • rp3C1 ∧
     (Finset.univ.filter (fun e : Fin 75 => rp3Omega e = 1)).card = 47 ∧
     (∀ t : Fin 120, ∑ e : Fin 75, rp3Omega e * (d2 (Pi.single t 1) e : ZMod 2) = 0) ∧
     (∑ e : Fin 75, rp3Omega e * (rp3C1 e : ZMod 2) = 1) ∧
     (¬ ∃ z : Fin 120 → ℤ, d2 z = rp3C1)) ∧
    ((∀ e : Fin 75, ((edgeFace e).2.2 = true ↔ (rp3Edges e).2 ^ 2 > 2310) ∧
       ((rp3Edges e).2 ^ 2 > 2310 ↔ rp3Omega e = 1)) ∧
     (∀ (w : Fin 75 → ℝ) (x : Fin 15 → ℝ), (∀ e, 0 < w e) → x ≠ 0 → 0 < twEnergy0 w x) ∧
     (∀ (w : Fin 120 → ℝ) (y : Fin 60 → ℝ), (∀ f, 0 < w f) → y ≠ 0 → 0 < twEnergy3 w y)) :=
  UniversalRelativityCert.FoundingObject.RP3DivisorQuotientAndTwistedHomology.rp3_divisor_quotient_and_twisted_homology_headline
end

end UniversalRelativityCert.Statements.FoundingObject
