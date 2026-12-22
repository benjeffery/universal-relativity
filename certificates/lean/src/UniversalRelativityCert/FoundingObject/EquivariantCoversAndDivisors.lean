import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Principles.FoundingPrinciples
import UniversalRelativityCert.FoundingObject.CircleAndMobiusPairs
import UniversalRelativityCert.FoundingObject.SingularFounder
import UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid
import UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex

/-!
# Equivariant Covers, Solenoid Symmetry, and Frame-Independent Divisor Posets

**Proved:** Unconditionally (`𝒱 = ∅`) bridges the mark-free projective founding circle
`InviolateCircle ⊂ ℙ(𝔰𝔩₂(ℝ))` (`SingularFounder`), the recursive circle covers and solenoid
suspension (`RecursiveCoversAndSolenoid`), and the proper divisor posets `D°(N)`
(`DivisorIntersectionComplex`):
1. **Purely algebraic Cayley bijection (`cayleyEquiv`):** establishes an explicit equivalence
   `RP1 ≃ RecursiveCoversAndSolenoid.CircleS1` sending `some t` to `(t - i) / (t + i)` and
   `none` to `1`, with inverse `z ↦ if z = 1 then none else some (i (1 + z) / (1 - z)).re`.
2. **Mark-free, scale-free `GL₂(ℝ)`-equivariant cover family (`frameEquiv`, `frameCover`,
   `frameCoverAction`):** transports the circle power maps `coverMap n` onto `InviolateCircle`
   in every projective frame `g : GL (Fin 2) ℝ`, proves strict `GL₂(ℝ)` covariance and scalar
   invariance (factoring through `PGL₂(ℝ)`), and instantiates Principle I's
   `NonInvertibleCoverAction InviolateCircle` in every frame `g`.
3. **Frame-independent join to `D°(N)` (`CoversFactor`, `coversFactor_iff_dvd`,
   `properDivs_eq_intermediate_covers`):** proves that `frameCover g N` factors through
   `frameCover g d` uniformly in all frames `g` if and only if `(d : ℕ) ∣ (N : ℕ)`, identifying
   `properDivs (N : ℕ)` identically with the proper intermediate cover degrees of
   `InviolateCircle`.
4. **Scale and orientation-reversal invariance on `SolenoidHistory` and `CompactSusp`:**
   defines the determinant-sign `GL₂(ℝ)` action `detSignAct` on `SolenoidHistory` (fixing `1`,
   invariant under scalars, commuting with `alphaSol` and `betaSol`), radial rescaling
   `radialRescale` on `CompactSusp`, and orientation-reversal action `suspOrientAct` on
   `CompactSusp` (scalar-invariant, commuting with `compactSuspAct`, and preserving the exact
   three-point infinity clock `{poleZero, finite 0 1, poleInf}`).

**Intuition:** Shows that non-invertible covering towers live on the bare projective circle
`InviolateCircle` as a `PGL₂(ℝ)`-covariant family without choosing a distinguished basepoint or
scale, that the proper divisor poset `D°(N)` is the exact frame-independent lattice of
intermediate covers, and that the solenoid and its three-point infinity clock survive both
radial rescaling and orientation reversal.

* **Scope:** Uses the projective circle `InviolateCircle ≃ ℝP¹`, the analytic unit circle
  `RecursiveCoversAndSolenoid.CircleS1 ⊂ ℂ`, its inverse-limit solenoid `SolenoidHistory`, and
  the two-pole compact suspension `CompactSusp`.
* **Verification status:** All theorems are proved unconditionally (`𝒱 = ∅`) from `[propext,
  Classical.choice, Quot.sound]`. The construction uses a specified frame and solenoid completion.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.FoundingObject.EquivariantCoversAndDivisors

open UniversalRelativityCert.Principles.FoundingPrinciples
open UniversalRelativityCert.FoundingObject.CircleAndMobiusPairs
open UniversalRelativityCert.FoundingObject.SingularFounder
open UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid
open UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex

/-! ## Section 1: Purely Algebraic Cayley Bijection `RP1 ≃ CircleS1` -/

private lemma real_add_I_ne_zero (t : ℝ) : (t : ℂ) + Complex.I ≠ 0 := by
  intro h
  have him : ((t : ℂ) + Complex.I).im = 0 := congrArg Complex.im h
  simp at him

private lemma cayley_norm_one (t : ℝ) :
    ‖((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I)‖ = 1 := by
  have hconj : star ((t : ℂ) + Complex.I) = (t : ℂ) - Complex.I := by
    simp [sub_eq_add_neg]
  rw [norm_div, ← hconj, norm_star]
  exact div_self (norm_ne_zero_iff.mpr (real_add_I_ne_zero t))

private lemma cayley_ne_one (t : ℝ) :
    ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I) ≠ 1 := by
  intro h
  have hmul : (t : ℂ) - Complex.I = (t : ℂ) + Complex.I :=
    (div_eq_one_iff_eq (real_add_I_ne_zero t)).mp h
  have him := congrArg Complex.im hmul
  simp at him
  linarith

private lemma cayley_inv_real_of_norm_one {z : ℂ} (hnorm : ‖z‖ = 1) (hz : z ≠ 1) :
    (Complex.I * (1 + z) / (1 - z)).im = 0 := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hmul_conj : z * star z = 1 := by
    have hns : Complex.normSq z = 1 := by
      have := Complex.normSq_eq_norm_sq z
      rw [hnorm] at this
      simpa using this
    change z * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj, hns]
    norm_num
  have hstar_z : star z = z⁻¹ := by
    exact eq_inv_of_mul_eq_one_right hmul_conj
  have hstar_eq : star (Complex.I * (1 + z) / (1 - z)) = Complex.I * (1 + z) / (1 - z) := by
    simp only [map_div₀, map_mul, map_add, map_sub, map_one, Complex.star_def,
      Complex.conj_I]
    change -Complex.I * (1 + star z) / (1 - star z) = Complex.I * (1 + z) / (1 - z)
    rw [hstar_z]
    have hsub_inv : 1 - z⁻¹ ≠ 0 := by
      intro h0
      have h1 : z⁻¹ = 1 := (sub_eq_zero.mp h0).symm
      exact hz (by rw [← inv_inv z, h1, inv_one])
    field_simp [h1z, hsub_inv, hz_ne]
    ring
  have him := congrArg Complex.im hstar_eq
  change -(Complex.I * (1 + z) / (1 - z)).im = (Complex.I * (1 + z) / (1 - z)).im at him
  linarith

/-- Forward map of the algebraic Cayley bijection `ℝP¹ → S¹`. -/
noncomputable def cayleyToFun : RP1 → RecursiveCoversAndSolenoid.CircleS1
  | some t => ⟨((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I), cayley_norm_one t⟩
  | none => ⟨1, norm_one⟩

/-- Inverse map of the algebraic Cayley bijection `S¹ → ℝP¹`. -/
noncomputable def cayleyInvFun (z : RecursiveCoversAndSolenoid.CircleS1) : RP1 :=
  if z.1 = 1 then none else some (Complex.I * (1 + z.1) / (1 - z.1)).re

/--
**Proved:** The algebraic Cayley transform `cayleyEquiv` is a bijection between `RP1` and
`RecursiveCoversAndSolenoid.CircleS1`, sending `some t` to `(t - i) / (t + i)` and `none` to `1`.

**Intuition:** Identifies the real projective line `ℝP¹` with the unit circle `S¹ ⊂ ℂ` purely
algebraically without using trigonometric coordinates.
-/
@[unconditional]
noncomputable def cayleyEquiv : RP1 ≃ RecursiveCoversAndSolenoid.CircleS1 where
  toFun := cayleyToFun
  invFun := cayleyInvFun
  left_inv p := by
    cases p with
    | none => simp [cayleyToFun, cayleyInvFun]
    | some t =>
      simp only [cayleyToFun, cayleyInvFun, cayley_ne_one t, ↓reduceIte]
      have hcalc :
          Complex.I * (1 + ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I)) /
            (1 - ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I)) = (t : ℂ) := by
        have hden : (t : ℂ) + Complex.I ≠ 0 := real_add_I_ne_zero t
        have hsub : 1 - ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I) ≠ 0 :=
          sub_ne_zero.mpr (cayley_ne_one t).symm
        field_simp [hden, hsub]
        ring_nf
      rw [hcalc, Complex.ofReal_re]
  right_inv z := by
    by_cases hz : z.1 = 1
    · apply Subtype.ext
      simp [cayleyInvFun, cayleyToFun, hz]
    · apply Subtype.ext
      simp only [cayleyInvFun, hz, ↓reduceIte, cayleyToFun]
      let w : ℂ := Complex.I * (1 + z.1) / (1 - z.1)
      have hw_im : w.im = 0 := cayley_inv_real_of_norm_one z.2 hz
      have hw_eq : (w.re : ℂ) = w := by
        apply Complex.ext
        · simp
        · simp [hw_im]
      change ((w.re : ℂ) - Complex.I) / ((w.re : ℂ) + Complex.I) = z.1
      rw [hw_eq]
      have h1z : 1 - z.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
      have hw_add : w + Complex.I = 2 * Complex.I / (1 - z.1) := by
        dsimp only [w]
        field_simp [h1z]
        ring
      have hw_sub : w - Complex.I = 2 * Complex.I * z.1 / (1 - z.1) := by
        dsimp only [w]
        field_simp [h1z]
        ring
      have hw_add_ne : w + Complex.I ≠ 0 := by
        rw [hw_add]
        exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) h1z
      rw [hw_sub, hw_add]
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      field_simp [h1z, h2I]

/-! ## Section 2: Mark-Free, Scale-Free `GL₂(ℝ)`-Equivariant Cover Family on `InviolateCircle` -/

/-- Projective-frame coordinate chart `InviolateCircle ≃ RecursiveCoversAndSolenoid.CircleS1`
indexed by `g : GL (Fin 2) ℝ`. -/
noncomputable def frameEquiv (g : GL (Fin 2) ℝ) :
    InviolateCircle ≃ RecursiveCoversAndSolenoid.CircleS1 :=
  (MulAction.toPerm g⁻¹).trans (circleEquivRP1.trans cayleyEquiv)

/--
**Proved:** For all `h, g : GL (Fin 2) ℝ` and `x : InviolateCircle`,
`frameEquiv (h * g) (h • x) = frameEquiv g x`.

**Intuition:** Transporting both the projective frame and the circle point by the same `GL₂(ℝ)`
symmetry leaves the Cayley circle coordinate unchanged.
-/
@[unconditional]
theorem frameEquiv_covariant (h g : GL (Fin 2) ℝ) (x : InviolateCircle) :
    frameEquiv (h * g) (h • x) = frameEquiv g x := by
  change cayleyEquiv (circleEquivRP1 ((h * g)⁻¹ • (h • x))) =
    cayleyEquiv (circleEquivRP1 (g⁻¹ • x))
  rw [mul_inv_rev, mul_smul, inv_smul_smul]

/--
**Proved:** For every nonzero scalar `c : ℝ` (`hc : c ≠ 0`), `g : GL (Fin 2) ℝ`, and
`x : InviolateCircle`, `frameEquiv (scalarGL c hc * g) x = frameEquiv g x`.

**Intuition:** The frame chart depends only on the projective class in `PGL₂(ℝ)` and carries no
overall scale.
-/
@[unconditional]
theorem frameEquiv_scalar_inv (c : ℝ) (hc : c ≠ 0) (g : GL (Fin 2) ℝ) (x : InviolateCircle) :
    frameEquiv (scalarGL c hc * g) x = frameEquiv g x := by
  have hfix : scalarGL c hc • x = x := Subtype.ext (scalar_acts_trivially c hc x.1)
  calc
    frameEquiv (scalarGL c hc * g) x
        = frameEquiv (scalarGL c hc * g) (scalarGL c hc • x) := by rw [hfix]
    _ = frameEquiv g x := frameEquiv_covariant (scalarGL c hc) g x

/-- The degree-`n` covering map on `InviolateCircle` expressed in the projective frame `g`. -/
noncomputable def frameCover (g : GL (Fin 2) ℝ) (n : ℕ+) (x : InviolateCircle) :
    InviolateCircle :=
  (frameEquiv g).symm (coverMap n (frameEquiv g x))

/--
**Proved:** The covering family `frameCover` is strictly `GL₂(ℝ)`-covariant:
`frameCover (h * g) n (h • x) = h • frameCover g n x`.

**Intuition:** Because no frame is singled out, every `GL₂(ℝ)` symmetry transports the entire
degree-`n` covering family equivariantly onto its shifted frame.
-/
@[unconditional]
theorem frameCover_covariant (h g : GL (Fin 2) ℝ) (n : ℕ+) (x : InviolateCircle) :
    frameCover (h * g) n (h • x) = h • frameCover g n x := by
  apply (frameEquiv (h * g)).injective
  simp only [frameCover, Equiv.apply_symm_apply]
  rw [frameEquiv_covariant, frameEquiv_covariant, Equiv.apply_symm_apply]

/--
**Proved:** The covering map `frameCover` is invariant under nonzero scalar rescaling of its
frame: `frameCover (scalarGL c hc * g) n x = frameCover g n x`.

**Intuition:** The equivariant cover family descends from `GL₂(ℝ)` to the scale-free group
`PGL₂(ℝ)`.
-/
@[unconditional]
theorem frameCover_scalar_inv (c : ℝ) (hc : c ≠ 0) (g : GL (Fin 2) ℝ) (n : ℕ+)
    (x : InviolateCircle) :
    frameCover (scalarGL c hc * g) n x = frameCover g n x := by
  simp only [frameCover]
  have h1 : frameEquiv (scalarGL c hc * g) = frameEquiv g := by
    ext y
    exact congrArg Subtype.val (frameEquiv_scalar_inv c hc g y)
  rw [h1]

/-- Degree `1` acts as the identity in every projective frame `g`. -/
@[unconditional]
theorem frameCover_one (g : GL (Fin 2) ℝ) (x : InviolateCircle) :
    frameCover g 1 x = x := by
  simp [frameCover, coverMap_one]

/-- Composing covering maps in the same projective frame multiplies their degrees. -/
@[unconditional]
theorem frameCover_mul (g : GL (Fin 2) ℝ) (m n : ℕ+) (x : InviolateCircle) :
    frameCover g m (frameCover g n x) = frameCover g (m * n) x := by
  simp [frameCover, coverMap_mul]

/-- Every `frameCover g n` is surjective on `InviolateCircle`. -/
@[unconditional]
theorem frameCover_surjective (g : GL (Fin 2) ℝ) (n : ℕ+) :
    Function.Surjective (frameCover g n) :=
  (frameEquiv g).symm.surjective.comp ((coverMap_surjective n).comp (frameEquiv g).surjective)

/-- For every `n : ℕ+` with `2 ≤ (n : ℕ)`, `frameCover g n` fails to be injective on
`InviolateCircle`. -/
@[unconditional]
theorem frameCover_not_injective (g : GL (Fin 2) ℝ) (n : ℕ+) (hn : 2 ≤ (n : ℕ)) :
    ¬ Function.Injective (frameCover g n) := by
  intro hinj
  apply coverMap_not_injective n hn
  intro z₁ z₂ hz
  have hcov : frameCover g n ((frameEquiv g).symm z₁) =
      frameCover g n ((frameEquiv g).symm z₂) := by
    simp only [frameCover, Equiv.apply_symm_apply, hz]
  have hxeq := hinj hcov
  exact (frameEquiv g).symm.injective hxeq

/--
**Proved:** For every projective frame `g : GL (Fin 2) ℝ`, `frameCover g` defines a genuine
`NonInvertibleCoverAction InviolateCircle` (Principle I).

**Intuition:** Every frame equips the bare inviolate circle `C₀ ⊂ ℙ(𝔰𝔩₂(ℝ))` with a complete
multiplicative tower of surjective, strictly non-injective covering maps.
-/
@[unconditional]
noncomputable def frameCoverAction (g : GL (Fin 2) ℝ) :
    NonInvertibleCoverAction InviolateCircle where
  act := frameCover g
  act_one := frameCover_one g
  act_mul := frameCover_mul g
  act_surjective := frameCover_surjective g
  act_not_injective := frameCover_not_injective g

/-! ## Section 3: Frame-Independent Join to `D°(N)` (`DivisorIntersectionComplex`) -/

/-- Frame-independent factorization of `frameCover · N` through `frameCover · d` across all
projective frames `g : GL (Fin 2) ℝ`. -/
def CoversFactor (N d : ℕ+) : Prop :=
  ∃ k : ℕ+, ∀ (g : GL (Fin 2) ℝ) (x : InviolateCircle),
    frameCover g d (frameCover g k x) = frameCover g N x

/--
**Proved:** For all `N, d : ℕ+`, `CoversFactor N d` holds if and only if `(d : ℕ) ∣ (N : ℕ)`.

**Intuition:** The frame-independent factorization relation on the equivariant cover family
recovers exact integer divisibility with no residual dependence on the choice of frame.
-/
@[unconditional]
theorem coversFactor_iff_dvd (N d : ℕ+) :
    CoversFactor N d ↔ (d : ℕ) ∣ (N : ℕ) := by
  constructor
  · rintro ⟨k, hk⟩
    let M : ℕ := (d : ℕ) * (k : ℕ) + (N : ℕ) + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    let θ : ℝ := 2 * Real.pi / (M : ℝ)
    let z : RecursiveCoversAndSolenoid.CircleS1 :=
      ⟨Complex.exp ((θ : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I θ⟩
    have hcov := hk 1 ((frameEquiv 1).symm z)
    rw [frameCover_mul] at hcov
    have hmap : coverMap (d * k) z = coverMap N z := by
      have := congrArg (frameEquiv 1) hcov
      simpa [frameCover] using this
    have hpow : z.1 ^ ((d : ℕ) * (k : ℕ)) = z.1 ^ (N : ℕ) :=
      congrArg Subtype.val hmap
    have hexp : Complex.exp (↑((d : ℕ) * (k : ℕ)) * ((θ : ℂ) * Complex.I)) =
        Complex.exp (↑(N : ℕ) * ((θ : ℂ) * Complex.I)) := by
      simpa only [z, ← Complex.exp_nat_mul] using hpow
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hcancel_I : (↑((d : ℕ) * (k : ℕ)) : ℂ) * (θ : ℂ) =
        (↑(N : ℕ) : ℂ) * (θ : ℂ) + (m : ℂ) * (2 * Real.pi) := by
      apply mul_right_cancel₀ hI
      simpa [mul_assoc, add_mul] using hm
    have hreal : ((d : ℕ) * (k : ℕ) : ℝ) * θ = (N : ℝ) * θ + (m : ℝ) * (2 * Real.pi) := by
      exact_mod_cast hcancel_I
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hmulM : ((d : ℕ) * (k : ℕ) : ℝ) - (N : ℝ) = (m : ℝ) * (M : ℝ) := by
      have h1 : (2 * Real.pi) * (((d : ℕ) * (k : ℕ) : ℝ) - (N : ℝ)) =
          (2 * Real.pi) * ((m : ℝ) * (M : ℝ)) := by
        have hstep : (((d : ℕ) * (k : ℕ) : ℝ) - (N : ℝ)) * (2 * Real.pi / (M : ℝ)) =
            (m : ℝ) * (2 * Real.pi) := by
          dsimp only [θ] at hreal
          linarith
        have := congrArg (fun t : ℝ => t * (M : ℝ)) hstep
        field_simp [hM_ne] at this
        have hstep2 : ((d : ℕ) * (k : ℕ) : ℝ) - (N : ℝ) = (m : ℝ) * (M : ℝ) := by linarith
        exact congrArg ((2 * Real.pi) * ·) hstep2
      exact mul_left_cancel₀ hpi_ne h1
    have hZ : ((d : ℕ) * (k : ℕ) : ℤ) - (N : ℤ) = m * (M : ℤ) := by
      exact_mod_cast hmulM
    have hdk_lt : ((d : ℕ) * (k : ℕ) : ℤ) < (M : ℤ) := by
      exact_mod_cast (by omega : (d : ℕ) * (k : ℕ) < M)
    have hN_lt : (N : ℤ) < (M : ℤ) := by
      exact_mod_cast (by omega : (N : ℕ) < M)
    have hdk_nn : (0 : ℤ) ≤ ((d : ℕ) * (k : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le _
    have hN_nn : (0 : ℤ) ≤ (N : ℤ) := by exact_mod_cast Nat.zero_le _
    have hm_zero : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : m ≤ -1 := by omega
        have hM_nn : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
        nlinarith
      · have hge : 1 ≤ m := by omega
        have hM_nn : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
        nlinarith
    rw [hm_zero, zero_mul] at hZ
    have hEq : (d : ℕ) * (k : ℕ) = (N : ℕ) := by omega
    exact ⟨(k : ℕ), hEq.symm⟩
  · rintro ⟨k, hk⟩
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      exact N.ne_zero hk
    let k' : ℕ+ := ⟨k, hk_pos⟩
    refine ⟨k', fun g x => ?_⟩
    rw [frameCover_mul]
    have hdvd_eq : d * k' = N := PNat.eq hk.symm
    rw [hdvd_eq]

/--
**Proved:** For every `N : ℕ+` and `d : ℕ`, `d ∈ properDivs (N : ℕ)` holds if and only if
`d` is the degree of a proper intermediate cover `d' : ℕ+` satisfying `CoversFactor N d'`,
`1 < (d' : ℕ)`, and `(d' : ℕ) < (N : ℕ)`.

**Intuition:** Certifies the proper divisor poset `D°(N)` as the exact frame-independent
intermediate cover factorization poset of `InviolateCircle`.
-/
@[unconditional]
theorem properDivs_eq_intermediate_covers (N : ℕ+) (d : ℕ) :
    d ∈ properDivs (N : ℕ) ↔
      ∃ d' : ℕ+, (d' : ℕ) = d ∧ CoversFactor N d' ∧ 1 < (d' : ℕ) ∧ (d' : ℕ) < (N : ℕ) := by
  rw [mem_properDivs_iff N.ne_zero]
  constructor
  · rintro ⟨hdvd, h1, hlt⟩
    let d' : ℕ+ := ⟨d, by omega⟩
    exact ⟨d', rfl, (coversFactor_iff_dvd N d').mpr hdvd, h1, hlt⟩
  · rintro ⟨d', rfl, hfac, h1, hlt⟩
    exact ⟨(coversFactor_iff_dvd N d').mp hfac, h1, hlt⟩

/-! ## Section 4: Scale & Orientation-Reversal Invariance of Solenoid and 3-Point Clock -/

private lemma gl_det_ne_zero' (g : GL (Fin 2) ℝ) : Matrix.det g.1 ≠ 0 := by
  intro h
  have h1 : Matrix.det g.1 * Matrix.det g.inv = 1 := by
    rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
  rw [h, zero_mul] at h1
  norm_num at h1

private lemma scalarGL_det_pos (c : ℝ) (hc : c ≠ 0) :
    0 < Matrix.det (scalarGL c hc).1 := by
  change 0 < Matrix.det (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  rw [det_smul_sign, Matrix.det_one, mul_one]
  exact sq_pos_of_ne_zero hc

/-- Determinant-sign action of `GL (Fin 2) ℝ` on `SolenoidHistory`: orientation-preserving
elements act as the identity and orientation-reversing elements act by inversion `x ↦ x⁻¹`. -/
noncomputable def detSignAct (g : GL (Fin 2) ℝ) (x : SolenoidHistory) : SolenoidHistory :=
  if 0 < Matrix.det g.1 then x else x⁻¹

/-- The identity matrix acts trivially under `detSignAct`. -/
@[unconditional]
theorem detSignAct_one (x : SolenoidHistory) : detSignAct 1 x = x := by
  have hdet : 0 < Matrix.det (1 : GL (Fin 2) ℝ).1 := by
    change 0 < Matrix.det (1 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [Matrix.det_one]
    exact one_pos
  simp only [detSignAct, hdet, ↓reduceIte]

/-- `detSignAct` respects matrix multiplication in `GL (Fin 2) ℝ`. -/
@[unconditional]
theorem detSignAct_mul (g h : GL (Fin 2) ℝ) (x : SolenoidHistory) :
    detSignAct (g * h) x = detSignAct g (detSignAct h x) := by
  have hg_ne : Matrix.det g.1 ≠ 0 := gl_det_ne_zero' g
  have hh_ne : Matrix.det h.1 ≠ 0 := gl_det_ne_zero' h
  by_cases hg : 0 < Matrix.det g.1 <;> by_cases hh : 0 < Matrix.det h.1
  · simp [detSignAct, hg, hh, mul_pos hg hh]
  · have hh_neg : Matrix.det h.1 < 0 := lt_of_le_of_ne (not_lt.mp hh) hh_ne
    have hnot : ¬ 0 < Matrix.det g.1 * Matrix.det h.1 :=
      not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hg hh_neg))
    simp [detSignAct, hg, hh, hnot]
  · have hg_neg : Matrix.det g.1 < 0 := lt_of_le_of_ne (not_lt.mp hg) hg_ne
    have hnot : ¬ 0 < Matrix.det g.1 * Matrix.det h.1 :=
      not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos hg_neg hh))
    simp [detSignAct, hg, hh, hnot]
  · have hg_neg : Matrix.det g.1 < 0 := lt_of_le_of_ne (not_lt.mp hg) hg_ne
    have hh_neg : Matrix.det h.1 < 0 := lt_of_le_of_ne (not_lt.mp hh) hh_ne
    have hpos : 0 < Matrix.det g.1 * Matrix.det h.1 :=
      mul_pos_of_neg_of_neg hg_neg hh_neg
    simp [detSignAct, hg, hh, hpos]

/-- Induced `MulAction (GL (Fin 2) ℝ) SolenoidHistory` via determinant sign. -/
noncomputable instance : MulAction (GL (Fin 2) ℝ) SolenoidHistory where
  smul := detSignAct
  one_smul := detSignAct_one
  mul_smul := detSignAct_mul

/-- Nonzero scalar matrices act trivially under `detSignAct`. -/
@[unconditional]
theorem detSignAct_scalar_inv (c : ℝ) (hc : c ≠ 0) (x : SolenoidHistory) :
    detSignAct (scalarGL c hc) x = x := by
  simp [detSignAct, scalarGL_det_pos c hc]

/-- `detSignAct` fixes the solenoid identity `1`. -/
@[unconditional]
theorem detSignAct_fixes_one (g : GL (Fin 2) ℝ) :
    detSignAct g 1 = 1 := by
  by_cases hg : 0 < Matrix.det g.1 <;> simp [detSignAct, hg]

/-- `detSignAct` commutes with the forward power automorphism `alphaSol n`. -/
@[unconditional]
theorem detSignAct_comm_alphaSol (g : GL (Fin 2) ℝ) (n : ℕ+) (x : SolenoidHistory) :
    detSignAct g (alphaSol n x) = alphaSol n (detSignAct g x) := by
  by_cases hg : 0 < Matrix.det g.1
  · simp [detSignAct, hg]
  · simp only [detSignAct, hg, ↓reduceIte]
    ext d
    change (x.val d ^ (n : ℕ))⁻¹ = (x.val d)⁻¹ ^ (n : ℕ)
    exact (inv_pow _ _).symm

/-- `detSignAct` commutes with the inverse root-shift automorphism `betaSol n`. -/
@[unconditional]
theorem detSignAct_comm_betaSol (g : GL (Fin 2) ℝ) (n : ℕ+) (x : SolenoidHistory) :
    detSignAct g (betaSol n x) = betaSol n (detSignAct g x) := by
  by_cases hg : 0 < Matrix.det g.1
  · simp [detSignAct, hg]
  · simp only [detSignAct, hg, ↓reduceIte]
    ext d
    rfl

/-- Radial rescaling `(r, x) ↦ (lam * r, x)` fixing both poles of `CompactSusp`. -/
def radialRescale (lam : ℝ) : CompactSusp → CompactSusp
  | .poleZero => .poleZero
  | .poleInf => .poleInf
  | .finite r x => .finite (lam * r) x

/-- Orientation-reversal action of `GL (Fin 2) ℝ` on `CompactSusp`: orientation-preserving
elements act as the identity and orientation-reversing elements swap poles and send
`(r, x) ↦ (-r, x⁻¹)`. -/
noncomputable def suspOrientAct (g : GL (Fin 2) ℝ) : CompactSusp → CompactSusp :=
  fun q =>
    if 0 < Matrix.det g.1 then q
    else
      match q with
      | .poleZero => .poleInf
      | .poleInf => .poleZero
      | .finite r x => .finite (-r) x⁻¹

/-- The identity matrix acts trivially under `suspOrientAct`. -/
@[unconditional]
theorem suspOrientAct_one (q : CompactSusp) : suspOrientAct 1 q = q := by
  have hdet : 0 < Matrix.det (1 : GL (Fin 2) ℝ).1 := by
    change 0 < Matrix.det (1 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [Matrix.det_one]
    exact one_pos
  simp only [suspOrientAct, hdet, ↓reduceIte]

/-- `suspOrientAct` respects matrix multiplication in `GL (Fin 2) ℝ`. -/
@[unconditional]
theorem suspOrientAct_mul (g h : GL (Fin 2) ℝ) (q : CompactSusp) :
    suspOrientAct (g * h) q = suspOrientAct g (suspOrientAct h q) := by
  have hg_ne : Matrix.det g.1 ≠ 0 := gl_det_ne_zero' g
  have hh_ne : Matrix.det h.1 ≠ 0 := gl_det_ne_zero' h
  by_cases hg : 0 < Matrix.det g.1 <;> by_cases hh : 0 < Matrix.det h.1
  · simp [suspOrientAct, hg, hh, mul_pos hg hh]
  · have hh_neg : Matrix.det h.1 < 0 := lt_of_le_of_ne (not_lt.mp hh) hh_ne
    have hnot : ¬ 0 < Matrix.det g.1 * Matrix.det h.1 :=
      not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hg hh_neg))
    simp [suspOrientAct, hg, hh, hnot]
  · have hg_neg : Matrix.det g.1 < 0 := lt_of_le_of_ne (not_lt.mp hg) hg_ne
    have hnot : ¬ 0 < Matrix.det g.1 * Matrix.det h.1 :=
      not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos hg_neg hh))
    simp [suspOrientAct, hg, hh, hnot]
  · have hg_neg : Matrix.det g.1 < 0 := lt_of_le_of_ne (not_lt.mp hg) hg_ne
    have hh_neg : Matrix.det h.1 < 0 := lt_of_le_of_ne (not_lt.mp hh) hh_ne
    have hpos : 0 < Matrix.det g.1 * Matrix.det h.1 :=
      mul_pos_of_neg_of_neg hg_neg hh_neg
    cases q <;> simp [suspOrientAct, hg, hh, hpos]

/--
**Proved:** Radial rescaling `radialRescale lam` commutes with `compactSuspAct p` for every
`lam : ℝ`, `p : ℕ+`, and `q : CompactSusp`.

**Intuition:** Changing the radial scale leaves the dilation-power dynamics on the compactified
solenoid suspension completely unchanged.
-/
@[unconditional]
theorem radialRescale_comm_compactSuspAct (lam : ℝ) (p : ℕ+) (q : CompactSusp) :
    radialRescale lam (compactSuspAct p q) = compactSuspAct p (radialRescale lam q) := by
  cases q with
  | poleZero => rfl
  | poleInf => rfl
  | finite r x =>
    simp only [radialRescale, compactSuspAct]
    congr 1
    ring

/--
**Proved:** Radial rescaling fixes each of the three infinity-clock points
`poleZero`, `finite 0 1`, and `poleInf`.

**Intuition:** The three-point clock `{0, 1, ∞}` is intrinsically scale-free.
-/
@[unconditional]
theorem radialRescale_fixes_three_points (lam : ℝ) (q : CompactSusp)
    (hq : q = .poleZero ∨ q = .finite 0 1 ∨ q = .poleInf) :
    radialRescale lam q = q := by
  rcases hq with rfl | rfl | rfl
  · rfl
  · simp [radialRescale]
  · rfl

/--
**Proved:** Orientation-reversal `suspOrientAct g` commutes with `compactSuspAct p` for all
`g : GL (Fin 2) ℝ`, `p : ℕ+`, and `q : CompactSusp`.

**Intuition:** Both orientation-preserving and orientation-reversing symmetries of `PGL₂(ℝ)`
preserve the dilation-power dynamics on `Σ̃`.
-/
@[unconditional]
theorem suspOrientAct_comm_compactSuspAct (g : GL (Fin 2) ℝ) (p : ℕ+) (q : CompactSusp) :
    suspOrientAct g (compactSuspAct p q) = compactSuspAct p (suspOrientAct g q) := by
  by_cases hg : 0 < Matrix.det g.1
  · simp [suspOrientAct, hg]
  · cases q with
    | poleZero => simp [suspOrientAct, hg, compactSuspAct]
    | poleInf => simp [suspOrientAct, hg, compactSuspAct]
    | finite r x =>
      simp only [suspOrientAct, hg, ↓reduceIte, compactSuspAct]
      congr 1
      · ring
      · ext d
        change (x.val d ^ (p : ℕ))⁻¹ = (x.val d)⁻¹ ^ (p : ℕ)
        exact (inv_pow _ _).symm

/--
**Proved:** `suspOrientAct g` preserves membership in the three-point infinity clock
`{poleZero, finite 0 1, poleInf}` for every `g : GL (Fin 2) ℝ`.

**Intuition:** Orientation reversal swaps the two poles `0 ↔ ∞` while fixing the equatorial
identity `finite 0 1`, leaving the three-point clock invariant as a set.
-/
@[unconditional]
theorem suspOrientAct_preserves_three_points (g : GL (Fin 2) ℝ) (q : CompactSusp) :
    (q = .poleZero ∨ q = .finite 0 1 ∨ q = .poleInf) ↔
      (suspOrientAct g q = .poleZero ∨ suspOrientAct g q = .finite 0 1 ∨
        suspOrientAct g q = .poleInf) := by
  by_cases hg : 0 < Matrix.det g.1
  · simp [suspOrientAct, hg]
  · cases q with
    | poleZero => simp [suspOrientAct, hg]
    | poleInf => simp [suspOrientAct, hg]
    | finite r x =>
      simp only [suspOrientAct, hg, ↓reduceIte, reduceCtorEq, false_or, or_false,
        CompactSusp.finite.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨neg_zero, inv_one⟩
      · rintro ⟨hr, hx⟩
        exact ⟨neg_eq_zero.mp hr, inv_eq_one.mp hx⟩

/--
**Proved:** Every nonzero scalar matrix `scalarGL c hc` acts trivially under `suspOrientAct`.

**Intuition:** The orientation-reversal action on `CompactSusp` factors through `PGL₂(ℝ)`.
-/
@[unconditional]
theorem suspOrientAct_scalar_inv (c : ℝ) (hc : c ≠ 0) (q : CompactSusp) :
    suspOrientAct (scalarGL c hc) q = q := by
  simp [suspOrientAct, scalarGL_det_pos c hc]

/-! ## Section 5: Headline Bundled Theorem -/

/--
**Proved:** Bundles the complete unconditional certificate joining `InviolateCircle`, the
`GL₂(ℝ)`-equivariant covering family, the divisor poset `D°(N)`, and the scale- and
orientation-invariance of the solenoid and three-point suspension clock:
1. `cayleyEquiv` gives a purely algebraic bijection `RP1 ≃ RecursiveCoversAndSolenoid.CircleS1`.
2. `frameCover` is strictly `GL₂(ℝ)`-covariant, scalar-invariant, and defines a
   `NonInvertibleCoverAction InviolateCircle` in every projective frame `g`.
3. `CoversFactor N d ↔ (d : ℕ) ∣ (N : ℕ)`, and `properDivs (N : ℕ)` coincides identically with
   the proper intermediate cover degrees of `InviolateCircle`.
4. `detSignAct` preserves `1`, ignores scalars, and commutes with `alphaSol` and `betaSol`.
5. `radialRescale` and `suspOrientAct` commute with `compactSuspAct`, respect scalars, and
   preserve the three-point infinity clock `{poleZero, finite 0 1, poleInf}`.

**Intuition:** Unifies the projective founding circle, its equivariant non-invertible covers,
the intermediate divisor poset `D°(N)`, and the scale- and orientation-invariant solenoid clock in
one kernel-checked statement.
-/
@[unconditional]
theorem equivariant_covers_and_divisors_headline :
    Nonempty (RP1 ≃ RecursiveCoversAndSolenoid.CircleS1) ∧
    (∀ (h g : GL (Fin 2) ℝ) (n : ℕ+) (x : InviolateCircle),
      frameCover (h * g) n (h • x) = h • frameCover g n x) ∧
    (∀ (c : ℝ) (hc : c ≠ 0) (g : GL (Fin 2) ℝ) (n : ℕ+) (x : InviolateCircle),
      frameCover (scalarGL c hc * g) n x = frameCover g n x) ∧
    (∀ g : GL (Fin 2) ℝ, (frameCoverAction g).act = frameCover g) ∧
    (∀ N d : ℕ+, CoversFactor N d ↔ (d : ℕ) ∣ (N : ℕ)) ∧
    (∀ (N : ℕ+) (d : ℕ),
      d ∈ properDivs (N : ℕ) ↔
        ∃ d' : ℕ+, (d' : ℕ) = d ∧ CoversFactor N d' ∧ 1 < (d' : ℕ) ∧ (d' : ℕ) < (N : ℕ)) ∧
    (∀ (g : GL (Fin 2) ℝ) (n : ℕ+) (x : SolenoidHistory),
      detSignAct g 1 = 1 ∧
      detSignAct g (alphaSol n x) = alphaSol n (detSignAct g x) ∧
      detSignAct g (betaSol n x) = betaSol n (detSignAct g x)) ∧
    (∀ (c : ℝ) (hc : c ≠ 0) (x : SolenoidHistory),
      detSignAct (scalarGL c hc) x = x) ∧
    (∀ (lam : ℝ) (p : ℕ+) (q : CompactSusp),
      radialRescale lam (compactSuspAct p q) = compactSuspAct p (radialRescale lam q)) ∧
    (∀ (g : GL (Fin 2) ℝ) (p : ℕ+) (q : CompactSusp),
      suspOrientAct g (compactSuspAct p q) = compactSuspAct p (suspOrientAct g q)) ∧
    (∀ (g : GL (Fin 2) ℝ) (q : CompactSusp),
      (q = .poleZero ∨ q = .finite 0 1 ∨ q = .poleInf) ↔
        (suspOrientAct g q = .poleZero ∨ suspOrientAct g q = .finite 0 1 ∨
          suspOrientAct g q = .poleInf)) ∧
    (∀ (c : ℝ) (hc : c ≠ 0) (q : CompactSusp),
      suspOrientAct (scalarGL c hc) q = q) :=
  ⟨⟨cayleyEquiv⟩,
   frameCover_covariant,
   frameCover_scalar_inv,
   fun _ => rfl,
   coversFactor_iff_dvd,
   properDivs_eq_intermediate_covers,
   fun g n x =>
     ⟨detSignAct_fixes_one g, detSignAct_comm_alphaSol g n x, detSignAct_comm_betaSol g n x⟩,
   detSignAct_scalar_inv,
   radialRescale_comm_compactSuspAct,
   suspOrientAct_comm_compactSuspAct,
   suspOrientAct_preserves_three_points,
   suspOrientAct_scalar_inv⟩

end UniversalRelativityCert.FoundingObject.EquivariantCoversAndDivisors
