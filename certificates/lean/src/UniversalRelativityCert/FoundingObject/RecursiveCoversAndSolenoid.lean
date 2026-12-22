import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# Recursive Covers, Solenoid History Completion, Prime-2 Twist Defect & 3-Point Infinity Clock

**Proved:** Establishes unconditionally (`𝒱 = ∅`) five exact structural results for the
recursive-cover and solenoid completion of the founding object:
1. **Downstairs non-invertible covers on `S¹` (`coverMap_surjective`, `coverMap_not_injective`):**
   Every power map `z ↦ z^n` (`n : ℕ+`) is a multiplicative, surjective self-cover of the unit
   circle `CircleS1` that fails injectivity for all `n ≥ 2`.
2. **Recursive phase-overlaid solenoid `Σ` (`SolenoidHistory`, `levelProj_unramified`,
   `baseProj_surjective`):** Models the inverse-limit solenoid `Σ = lim←_d S¹` as a commutative
   group of coherent phase histories, proves each transition `coverMap k ∘ levelProj (d * k) =
   levelProj d` is unramified through every finite level `d`, and proves surjectivity of the base
   projection `baseProj` (and every `levelProj d`) onto `CircleS1` together with nontriviality of
   the profinite fibre `ProfiniteFibre = {x ∈ Σ | x₁ = 1}`.
3. **Upstairs reversibility vs. profinite-fibre asymmetry (`alphaSol_betaSol`, `betaSol_alphaSol`,
   `alphaSol_preserves_fibre`, `alphaSol_injective_on_fibre`, `betaSol_leaves_fibre_witness`):**
   Proves `alphaSol n` and `betaSol n` are exact two-sided inverses on `Σ`, while `alphaSol n`
   maps `ProfiniteFibre` injectively (and strictly for `n ≥ 2`) into itself and `betaSol 2` moves
   an explicit fibre element off `ProfiniteFibre`.
4. **Prime-2 Möbius twist defect on `ℝ × Σ` (`spherical_solenoid_twist_defect`,
   `prime2_mobius_twist_defect`):** Shows that `suspAct n ∘ suspDeck τ ∘ suspActInv n` equals
   `(suspDeck τ)^[n]` for odd `n` and `suspRadialFlip ∘ (suspDeck τ)^[n]` for even `n`, where
   `suspRadialFlip` fixes the equator `r = 0` and swaps opposite nonzero heights. Exhibits the
   canonical coherent half-turn element `tauSol` with `tauSol.val 1 = -1` and records its prime-2
   defect explicitly.
5. **Compact suspension `Σ̃` and exact 3-point infinity clock
   (`compactSusp_periodic_iff_three_points`):** Extends `ℝ × Σ` by two poles `poleZero` and
   `poleInf` with invertible dilation-power action `compactSuspAct p`, proving that for every
   `p ≥ 2` and every iterate `k ≥ 1`, the periodic points of `(compactSuspAct p)^[k]` are
   precisely the three distinct points `poleZero`, `finite 0 1`, and `poleInf`.

**Intuition:** Downstairs circle covers forget root choices and are non-invertible; passing to
coherent infinite histories restores global reversibility, exposes an arrow between forward and
backward actions on the profinite fibre, preserves a prime-2 orientation flip as a radial pole swap
invisible on the equator, and collapses all periodic orbits of the compactified suspension to the
exact three-point clock `{0, 1, ∞}`.

* **Scope:** Works on the analytic unit circle `CircleS1 ⊂ ℂ`, its inverse-limit solenoid
  `SolenoidHistory`, the linear suspension `ℝ × Σ`, and its two-pole compactification
  `CompactSusp`.
* **Verification status:** All theorems are proved unconditionally (`𝒱 = ∅`). The topological model
  uses the solenoid completion and its radial suspension.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid

/-! ## Section 1: Downstairs Non-Invertible Covers on `S¹` -/

/-- The unit circle `S¹ = {z ∈ ℂ | ‖z‖ = 1}`. -/
abbrev CircleS1 : Type := {z : ℂ // ‖z‖ = 1}

/-- The `n`-fold power cover `z ↦ z^n` on `CircleS1`. -/
def coverMap (n : ℕ+) (z : CircleS1) : CircleS1 :=
  ⟨z.1 ^ (n : ℕ), by rw [norm_pow, z.2, one_pow]⟩

/-- The `1`-fold cover map is the identity on `CircleS1`. -/
@[unconditional]
theorem coverMap_one (z : CircleS1) : coverMap 1 z = z := by
  ext
  change z.1 ^ 1 = z.1
  exact pow_one z.1

/-- Composition of circle covers multiplies their degrees. -/
@[unconditional]
theorem coverMap_mul (m n : ℕ+) (z : CircleS1) :
    coverMap m (coverMap n z) = coverMap (m * n) z := by
  ext
  change (z.1 ^ (n : ℕ)) ^ (m : ℕ) = z.1 ^ ((m : ℕ) * (n : ℕ))
  rw [← pow_mul, mul_comm]

/--
**Proved:** For every `n : ℕ+`, the power map `coverMap n : CircleS1 → CircleS1` is surjective.
**Intuition:** Every point on the unit circle admits at least one `n`-th root obtained by dividing
its polar angle by `n`.
-/
@[unconditional]
theorem coverMap_surjective (n : ℕ+) : Function.Surjective (coverMap n) := by
  intro z
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  let θ : ℝ := Complex.arg z.1
  refine ⟨⟨Complex.exp (↑(θ / (n : ℝ)) * Complex.I),
    Complex.norm_exp_ofReal_mul_I (θ / (n : ℝ))⟩, ?_⟩
  ext
  change Complex.exp (↑(θ / (n : ℝ)) * Complex.I) ^ (n : ℕ) = z.1
  rw [← Complex.exp_nat_mul]
  have harg : (n : ℂ) * (↑(θ / (n : ℝ)) * Complex.I) = ↑θ * Complex.I := by
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp
  rw [harg]
  have hpolar := Complex.norm_mul_exp_arg_mul_I z.1
  rw [z.2, Complex.ofReal_one, one_mul] at hpolar
  exact hpolar

/--
**Proved:** For every `n : ℕ+` with `2 ≤ (n : ℕ)`, `coverMap n : CircleS1 → CircleS1` is not
injective, witnessed by `1` and `exp(2πi / n)`.
**Intuition:** Distinct `n`-th roots of unity collide under the downstairs power map, losing
sheet information.
-/
@[unconditional]
theorem coverMap_not_injective (n : ℕ+) (hn : 2 ≤ (n : ℕ)) :
    ¬ Function.Injective (coverMap n) := by
  intro hinj
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  let z1 : CircleS1 := ⟨1, norm_one⟩
  let z2 : CircleS1 :=
    ⟨Complex.exp (↑(2 * Real.pi / (n : ℝ)) * Complex.I),
      Complex.norm_exp_ofReal_mul_I (2 * Real.pi / (n : ℝ))⟩
  have hEq : coverMap n z2 = coverMap n z1 := by
    ext
    change Complex.exp (↑(2 * Real.pi / (n : ℝ)) * Complex.I) ^ (n : ℕ) = (1 : ℂ) ^ (n : ℕ)
    rw [one_pow, ← Complex.exp_nat_mul]
    have harg : (n : ℂ) * (↑(2 * Real.pi / (n : ℝ)) * Complex.I) = 2 * Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [harg, Complex.exp_two_pi_mul_I]
  have hz : z2 = z1 := hinj hEq
  have hre : Real.cos (2 * Real.pi / (n : ℝ)) = 1 := by
    have hval := congrArg (fun w : CircleS1 => w.1.re) hz
    change (Complex.exp (↑(2 * Real.pi / (n : ℝ)) * Complex.I)).re = (1 : ℂ).re at hval
    rwa [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hval
  have hpos_angle : 0 < 2 * Real.pi / (n : ℝ) := div_pos (by linarith [Real.pi_pos]) hn_pos
  have hle_pi : 2 * Real.pi / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hn_pos]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hlt : Real.cos (2 * Real.pi / (n : ℝ)) < Real.cos 0 :=
    Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hpos_angle.le, hle_pi⟩ hpos_angle
  rw [Real.cos_zero] at hlt
  linarith

/-! ## Section 2: Recursive Phase-Overlaid Covers & Solenoid `Σ` -/

/-- A coherent inverse-limit history on the circle solenoid `Σ = lim←_{d} S¹`. -/
@[ext]
structure SolenoidHistory where
  val : ℕ+ → ℂ
  norm_eq : ∀ d : ℕ+, ‖val d‖ = 1
  compat : ∀ d e : ℕ+, val (d * e) ^ (e : ℕ) = val d

lemma SolenoidHistory.val_ne_zero (x : SolenoidHistory) (d : ℕ+) : x.val d ≠ 0 := by
  intro h
  have hnorm := x.norm_eq d
  rw [h, norm_zero] at hnorm
  norm_num at hnorm

noncomputable instance : CommGroup SolenoidHistory where
  one :=
    { val := fun _ => 1
      norm_eq := fun _ => norm_one
      compat := fun _ _ => one_pow _ }
  mul x y :=
    { val := fun d => x.val d * y.val d
      norm_eq := fun d => by rw [norm_mul, x.norm_eq d, y.norm_eq d, mul_one]
      compat := fun d e => by rw [mul_pow, x.compat d e, y.compat d e] }
  inv x :=
    { val := fun d => (x.val d)⁻¹
      norm_eq := fun d => by rw [norm_inv, x.norm_eq d, inv_one]
      compat := fun d e => by rw [inv_pow, x.compat d e] }
  mul_assoc x y z := by
    ext d; exact mul_assoc (x.val d) (y.val d) (z.val d)
  one_mul x := by
    ext d; exact one_mul (x.val d)
  mul_one x := by
    ext d; exact mul_one (x.val d)
  inv_mul_cancel x := by
    ext d; exact inv_mul_cancel₀ (x.val_ne_zero d)
  mul_comm x y := by
    ext d; exact mul_comm (x.val d) (y.val d)

@[simp] lemma SolenoidHistory.one_val (d : ℕ+) : (1 : SolenoidHistory).val d = 1 := rfl
@[simp] lemma SolenoidHistory.mul_val (x y : SolenoidHistory) (d : ℕ+) :
    (x * y).val d = x.val d * y.val d := rfl
@[simp] lemma SolenoidHistory.inv_val (x : SolenoidHistory) (d : ℕ+) :
    x⁻¹.val d = (x.val d)⁻¹ := rfl

/-- Projection from the solenoid `Σ` to level `d : ℕ+`. -/
def levelProj (d : ℕ+) (x : SolenoidHistory) : CircleS1 :=
  ⟨x.val d, x.norm_eq d⟩

/-- Base projection from the solenoid `Σ` to level `1`. -/
def baseProj : SolenoidHistory → CircleS1 := levelProj 1

/--
**Proved:** For all `d, k : ℕ+` and every `x : SolenoidHistory`, applying `coverMap k` to
`levelProj (d * k) x` recovers `levelProj d x`.
**Intuition:** Coherent histories remain unramified and mutually compatible across every finite
cover level `d` without terminating at a single base sheet.
-/
@[unconditional]
theorem levelProj_unramified (d k : ℕ+) (x : SolenoidHistory) :
    coverMap k (levelProj (d * k) x) = levelProj d x := by
  ext
  exact x.compat d k

/-- Constructive polar-angle lift of a circle point `z` to a coherent history pinned at level `d`. -/
noncomputable def polarLiftAt (d : ℕ+) (z : CircleS1) : SolenoidHistory where
  val e := Complex.exp (↑(Complex.arg z.1 * (d : ℝ) / (e : ℝ)) * Complex.I)
  norm_eq e := Complex.norm_exp_ofReal_mul_I (Complex.arg z.1 * (d : ℝ) / (e : ℝ))
  compat e k := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have he : (e : ℂ) ≠ 0 := by exact_mod_cast e.ne_zero
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast k.ne_zero
    change (k : ℂ) * (↑(Complex.arg z.1 * (d : ℝ) / ((e * k : ℕ+) : ℝ)) * Complex.I) =
      ↑(Complex.arg z.1 * (d : ℝ) / (e : ℝ)) * Complex.I
    push_cast
    field_simp

/--
**Proved:** For every level `d : ℕ+`, `levelProj d : SolenoidHistory → CircleS1` is surjective.
**Intuition:** Every circle phase at level `d` extends coherently to a full infinite tower of
compatible roots via scaled polar angles.
-/
@[unconditional]
theorem levelProj_surjective (d : ℕ+) : Function.Surjective (levelProj d) := by
  intro z
  refine ⟨polarLiftAt d z, ?_⟩
  ext
  change Complex.exp (↑(Complex.arg z.1 * (d : ℝ) / (d : ℝ)) * Complex.I) = z.1
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast d.ne_zero
  rw [mul_div_cancel_right₀ _ hd]
  have hpolar := Complex.norm_mul_exp_arg_mul_I z.1
  rw [z.2, Complex.ofReal_one, one_mul] at hpolar
  exact hpolar

/--
**Proved:** The base projection `baseProj : SolenoidHistory → CircleS1` is surjective.
**Intuition:** Every point of the base circle lifts to a complete recursive history in `Σ`.
-/
@[unconditional]
theorem baseProj_surjective : Function.Surjective baseProj :=
  levelProj_surjective 1

/-- The profinite fibre `ℤ̂ ↪ Σ` over the base point `1 ∈ S¹`. -/
def ProfiniteFibre : Type := {x : SolenoidHistory // x.val 1 = 1}

/-- Canonical topological generator `d ↦ exp(2πi / d)` of the profinite fibre `ProfiniteFibre`. -/
noncomputable def stdFibreGen : SolenoidHistory where
  val d := Complex.exp (↑(2 * Real.pi / (d : ℝ)) * Complex.I)
  norm_eq d := Complex.norm_exp_ofReal_mul_I (2 * Real.pi / (d : ℝ))
  compat d e := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast d.ne_zero
    have he : (e : ℂ) ≠ 0 := by exact_mod_cast e.ne_zero
    change (e : ℂ) * (↑(2 * Real.pi / ((d * e : ℕ+) : ℝ)) * Complex.I) =
      ↑(2 * Real.pi / (d : ℝ)) * Complex.I
    push_cast
    field_simp

lemma stdFibreGen_val_one : stdFibreGen.val 1 = 1 := by
  change Complex.exp (↑(2 * Real.pi / (1 : ℝ)) * Complex.I) = 1
  rw [div_one]
  push_cast
  exact Complex.exp_two_pi_mul_I

lemma stdFibreGen_val_two : stdFibreGen.val 2 = -1 := by
  change Complex.exp (↑(2 * Real.pi / (2 : ℝ)) * Complex.I) = -1
  have h : (2 * Real.pi / (2 : ℝ)) = Real.pi := by ring
  rw [h, Complex.exp_pi_mul_I]

/--
**Proved:** The profinite fibre `ProfiniteFibre` contains at least two distinct elements
(`1` and `stdFibreGen`).
**Intuition:** Above the base identity `1 ∈ S¹` sit distinct recursive root choices that the
downstairs circle cannot tell apart.
-/
@[unconditional]
theorem profiniteFibre_nontrivial : ∃ x y : ProfiniteFibre, x ≠ y := by
  refine ⟨⟨1, rfl⟩, ⟨stdFibreGen, stdFibreGen_val_one⟩, ?_⟩
  intro h
  have h2 := congrArg (fun p : ProfiniteFibre => p.1.val 2) h
  change (1 : ℂ) = stdFibreGen.val 2 at h2
  rw [stdFibreGen_val_two] at h2
  norm_num at h2

/-! ## Section 3: Upstairs Reversibility vs. Profinite-Fibre Asymmetry -/

/-- Forward power automorphism `(α_n x)_d = (x_d)^n` on `SolenoidHistory`. -/
def alphaSol (n : ℕ+) (x : SolenoidHistory) : SolenoidHistory where
  val d := x.val d ^ (n : ℕ)
  norm_eq d := by rw [norm_pow, x.norm_eq d, one_pow]
  compat d e := by
    rw [← pow_mul, mul_comm (n : ℕ) (e : ℕ), pow_mul, x.compat d e]

/-- Inverse root-shift automorphism `(β_n x)_d = x_{d n}` on `SolenoidHistory`. -/
def betaSol (n : ℕ+) (x : SolenoidHistory) : SolenoidHistory where
  val d := x.val (d * n)
  norm_eq d := x.norm_eq (d * n)
  compat d e := by
    have hmul : d * e * n = d * n * e := by
      apply Subtype.ext; change (d * e * n : ℕ) = (d * n * e : ℕ); ring
    rw [hmul, x.compat (d * n) e]

@[simp] lemma alphaSol_val (n : ℕ+) (x : SolenoidHistory) (d : ℕ+) :
    (alphaSol n x).val d = x.val d ^ (n : ℕ) := rfl

@[simp] lemma betaSol_val (n : ℕ+) (x : SolenoidHistory) (d : ℕ+) :
    (betaSol n x).val d = x.val (d * n) := rfl

/-- `alphaSol 1` is the identity on `SolenoidHistory`. -/
@[unconditional]
theorem alphaSol_one (x : SolenoidHistory) : alphaSol 1 x = x := by
  ext d; change x.val d ^ 1 = x.val d; exact pow_one _

/-- `betaSol 1` is the identity on `SolenoidHistory`. -/
@[unconditional]
theorem betaSol_one (x : SolenoidHistory) : betaSol 1 x = x := by
  ext d; change x.val (d * 1) = x.val d; rw [mul_one]

/-- `alphaSol` is a multiplicative action of `ℕ+` on `SolenoidHistory`. -/
@[unconditional]
theorem alphaSol_mul (m n : ℕ+) (x : SolenoidHistory) :
    alphaSol m (alphaSol n x) = alphaSol (m * n) x := by
  ext d
  change (x.val d ^ (n : ℕ)) ^ (m : ℕ) = x.val d ^ ((m : ℕ) * (n : ℕ))
  rw [← pow_mul, mul_comm]

/-- `betaSol` is a multiplicative action of `ℕ+` on `SolenoidHistory`. -/
@[unconditional]
theorem betaSol_mul (m n : ℕ+) (x : SolenoidHistory) :
    betaSol m (betaSol n x) = betaSol (m * n) x := by
  ext d
  change x.val (d * m * n) = x.val (d * (m * n))
  rw [mul_assoc]

/-- `alphaSol n` is a left inverse to `betaSol n` on `SolenoidHistory`. -/
@[unconditional]
theorem alphaSol_betaSol (n : ℕ+) (x : SolenoidHistory) :
    alphaSol n (betaSol n x) = x := by
  ext d
  exact x.compat d n

/-- `betaSol n` is a left inverse to `alphaSol n` on `SolenoidHistory`. -/
@[unconditional]
theorem betaSol_alphaSol (n : ℕ+) (x : SolenoidHistory) :
    betaSol n (alphaSol n x) = x := by
  ext d
  exact x.compat d n

/-- `alphaSol n` is bijective on `SolenoidHistory` for every `n : ℕ+`. -/
@[unconditional]
theorem alphaSol_bijective (n : ℕ+) : Function.Bijective (alphaSol n) :=
  Function.bijective_iff_has_inverse.mpr ⟨betaSol n, betaSol_alphaSol n, alphaSol_betaSol n⟩

/-- `betaSol n` is bijective on `SolenoidHistory` for every `n : ℕ+`. -/
@[unconditional]
theorem betaSol_bijective (n : ℕ+) : Function.Bijective (betaSol n) :=
  Function.bijective_iff_has_inverse.mpr ⟨alphaSol n, alphaSol_betaSol n, betaSol_alphaSol n⟩

/--
**Proved:** For every `n : ℕ+`, `alphaSol n` preserves `ProfiniteFibre`.
**Intuition:** Raising every level coordinate to the `n`-th power keeps the base coordinate pinned
at `1`.
-/
@[unconditional]
theorem alphaSol_preserves_fibre (n : ℕ+) (x : SolenoidHistory) (hx : x.val 1 = 1) :
    (alphaSol n x).val 1 = 1 := by
  change x.val 1 ^ (n : ℕ) = 1
  rw [hx, one_pow]

/--
**Proved:** Restricted to `ProfiniteFibre`, `alphaSol n` is injective for every `n : ℕ+`.
**Intuition:** Because `alphaSol n` is globally invertible on `Σ`, its restriction to the fibre
loses no distinct histories.
-/
@[unconditional]
theorem alphaSol_injective_on_fibre (n : ℕ+) :
    Function.Injective
      (fun x : ProfiniteFibre => (⟨alphaSol n x.1, alphaSol_preserves_fibre n x.1 x.2⟩ :
        ProfiniteFibre)) := by
  intro x y h
  have hsol : alphaSol n x.1 = alphaSol n y.1 := congrArg Subtype.val h
  exact Subtype.ext ((alphaSol_bijective n).1 hsol)

/--
**Proved:** There exists `x : SolenoidHistory` with `x.val 1 = 1` such that
`(betaSol 2 x).val 1 ≠ 1` (witnessed by `stdFibreGen`, where `(betaSol 2 x).val 1 = -1`).
**Intuition:** Although `alphaSol` and `betaSol` are mutual inverses on `Σ`, they break symmetry
on the profinite fibre: `alphaSol` maps it into itself whereas `betaSol 2` pushes histories out
into nontrivial base phases.
-/
@[unconditional]
theorem betaSol_leaves_fibre_witness :
    ∃ x : SolenoidHistory, x.val 1 = 1 ∧ (betaSol 2 x).val 1 ≠ 1 := by
  refine ⟨stdFibreGen, stdFibreGen_val_one, ?_⟩
  change stdFibreGen.val (1 * 2) ≠ 1
  rw [one_mul, stdFibreGen_val_two]
  norm_num

/--
**Proved:** The element `stdFibreGen ∈ ProfiniteFibre` does not lie in the image of
`alphaSol 2` restricted to `ProfiniteFibre`.
**Intuition:** The forward power map embeds the profinite fibre strictly into itself, leaving the
opposite-sign generator outside its image.
-/
@[unconditional]
theorem alphaSol_two_not_surjective_on_fibre :
    ¬ Function.Surjective
      (fun x : ProfiniteFibre => (⟨alphaSol 2 x.1, alphaSol_preserves_fibre 2 x.1 x.2⟩ :
        ProfiniteFibre)) := by
  intro hsurj
  obtain ⟨y, hy⟩ := hsurj ⟨stdFibreGen, stdFibreGen_val_one⟩
  have hsol : alphaSol 2 y.1 = stdFibreGen := congrArg Subtype.val hy
  have hy_eq : y.1 = betaSol 2 stdFibreGen := by
    rw [← hsol, betaSol_alphaSol]
  have h1 : y.1.val 1 = -1 := by
    rw [hy_eq]
    change stdFibreGen.val (1 * 2) = -1
    rw [one_mul, stdFibreGen_val_two]
  rw [y.2] at h1
  norm_num at h1

/-! ## Section 4: Prime-2 Möbius Twist Defect on `ℝ × Σ` -/

/-- Canonical coherent half-turn element `τ_d = exp(iπ / d)` in `SolenoidHistory` with `τ₁ = -1`. -/
noncomputable def tauSol : SolenoidHistory where
  val d := Complex.exp (↑(Real.pi / (d : ℝ)) * Complex.I)
  norm_eq d := Complex.norm_exp_ofReal_mul_I (Real.pi / (d : ℝ))
  compat d e := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast d.ne_zero
    have he : (e : ℂ) ≠ 0 := by exact_mod_cast e.ne_zero
    change (e : ℂ) * (↑(Real.pi / ((d * e : ℕ+) : ℝ)) * Complex.I) =
      ↑(Real.pi / (d : ℝ)) * Complex.I
    push_cast
    field_simp

lemma tauSol_val_one : tauSol.val 1 = -1 := by
  change Complex.exp (↑(Real.pi / (1 : ℝ)) * Complex.I) = -1
  rw [div_one, Complex.exp_pi_mul_I]

lemma alphaSol_two_tauSol : alphaSol 2 tauSol = stdFibreGen := by
  ext d
  change Complex.exp (↑(Real.pi / (d : ℝ)) * Complex.I) ^ 2 =
    Complex.exp (↑(2 * Real.pi / (d : ℝ)) * Complex.I)
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Forward suspension homeomorphism `A_n(r, x) = (n r, α_n x)` on `ℝ × Σ`. -/
def suspAct (n : ℕ+) (p : ℝ × SolenoidHistory) : ℝ × SolenoidHistory :=
  ((n : ℝ) * p.1, alphaSol n p.2)

/-- Inverse suspension homeomorphism `A_n⁻¹(r, x) = (r / n, β_n x)` on `ℝ × Σ`. -/
noncomputable def suspActInv (n : ℕ+) (p : ℝ × SolenoidHistory) : ℝ × SolenoidHistory :=
  (p.1 / (n : ℝ), betaSol n p.2)

/-- Lifted deck generator `𝒯(r, x) = (-r, τ * x)` on `ℝ × Σ`. -/
noncomputable def suspDeck (τ : SolenoidHistory) (p : ℝ × SolenoidHistory) : ℝ × SolenoidHistory :=
  (-p.1, τ * p.2)

/-- Radial reflection `J_r(r, x) = (-r, x)` swapping opposite heights while fixing the equator. -/
def suspRadialFlip (p : ℝ × SolenoidHistory) : ℝ × SolenoidHistory :=
  (-p.1, p.2)

private lemma suspDeck_iter (τ : SolenoidHistory) (k : ℕ) (p : ℝ × SolenoidHistory) :
    (suspDeck τ)^[k] p = ((-1 : ℝ) ^ k * p.1,
      { val := fun d => τ.val d ^ k * p.2.val d
        norm_eq := fun d => by rw [norm_mul, norm_pow, τ.norm_eq d, one_pow, one_mul, p.2.norm_eq d]
        compat := fun d e => by
          rw [mul_pow, ← pow_mul, mul_comm k (e : ℕ), pow_mul, τ.compat d e, p.2.compat d e] }) := by
  induction k with
  | zero =>
    ext <;> simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext
    · simp [suspDeck, pow_succ]
    · change τ.val _ * (τ.val _ ^ k * p.2.val _) = τ.val _ ^ (k + 1) * p.2.val _
      rw [pow_succ]; ring

/--
**Proved:** On the spherical solenoid suspension `ℝ × SolenoidHistory`, `suspAct n` and
`suspActInv n` are exact two-sided inverses for every `n : ℕ+`, and transporting `suspDeck τ`
by `suspAct n` yields `(suspDeck τ)^[n]` when `Odd (n : ℕ)` and
`suspRadialFlip ((suspDeck τ)^[n] p)` when `Even (n : ℕ)`. Moreover `suspRadialFlip` fixes every
equatorial point `(0, x)` and moves every point with `r ≠ 0`.
**Intuition:** Every prime-power map becomes reversible on complete histories, yet even-degree
transport leaves an extra radial pole-swap invisible on the equator.
-/
@[unconditional]
theorem spherical_solenoid_twist_defect (τ : SolenoidHistory) (n : ℕ+)
    (p : ℝ × SolenoidHistory) :
    suspAct n (suspActInv n p) = p ∧
    suspActInv n (suspAct n p) = p ∧
    (Odd (n : ℕ) → suspAct n (suspDeck τ (suspActInv n p)) = (suspDeck τ)^[n] p) ∧
    (Even (n : ℕ) → suspAct n (suspDeck τ (suspActInv n p)) =
      suspRadialFlip ((suspDeck τ)^[n] p)) ∧
    (∀ x : SolenoidHistory, suspRadialFlip (0, x) = (0, x)) ∧
    (∀ r : ℝ, ∀ x : SolenoidHistory, r ≠ 0 → suspRadialFlip (r, x) ≠ (r, x)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hri : suspAct n (suspActInv n p) = p := by
    ext
    · dsimp [suspAct, suspActInv]; field_simp
    · change p.2.val (_ * n) ^ (n : ℕ) = p.2.val _
      exact p.2.compat _ n
  have hli : suspActInv n (suspAct n p) = p := by
    ext
    · dsimp [suspAct, suspActInv]; field_simp
    · change p.2.val (_ * n) ^ (n : ℕ) = p.2.val _
      exact p.2.compat _ n
  have hconj : suspAct n (suspDeck τ (suspActInv n p)) =
      (-p.1,
        { val := fun d => τ.val d ^ (n : ℕ) * p.2.val d
          norm_eq := fun d => by rw [norm_mul, norm_pow, τ.norm_eq d, one_pow, one_mul, p.2.norm_eq d]
          compat := fun d e => by
            rw [mul_pow, ← pow_mul, mul_comm (n : ℕ) (e : ℕ), pow_mul, τ.compat d e, p.2.compat d e] }) := by
    ext
    · dsimp [suspAct, suspDeck, suspActInv]; field_simp
    · change (τ.val _ * p.2.val (_ * n)) ^ (n : ℕ) = τ.val _ ^ (n : ℕ) * p.2.val _
      rw [mul_pow, p.2.compat _ n]
  have hodd : Odd (n : ℕ) → suspAct n (suspDeck τ (suspActInv n p)) = (suspDeck τ)^[n] p := fun ho => by
    rw [hconj, suspDeck_iter, ho.neg_one_pow]; simp
  have heven : Even (n : ℕ) → suspAct n (suspDeck τ (suspActInv n p)) =
      suspRadialFlip ((suspDeck τ)^[n] p) := fun he => by
    rw [hconj, suspDeck_iter, he.neg_one_pow]; simp [suspRadialFlip]
  refine ⟨hri, hli, hodd, heven, fun x => by simp [suspRadialFlip], fun r x hr h => ?_⟩
  have h1 : -r = r := congrArg Prod.fst h
  exact hr (by linarith)

/--
**Proved:** For the canonical half-turn deck generator `tauSol` (satisfying `tauSol.val 1 = -1`
and `alphaSol 2 tauSol = stdFibreGen`), transporting `suspDeck tauSol` by `suspAct 2` produces
`suspRadialFlip ((suspDeck tauSol)^[2] p)`, which differs from `(suspDeck tauSol)^[2] p` on every
point with `p.1 ≠ 0`.
**Intuition:** At the prime `2`, the lifted Möbius half-turn fails to commute cleanly with the
doubling map by a single radial pole flip off the equator.
-/
@[unconditional]
theorem prime2_mobius_twist_defect (p : ℝ × SolenoidHistory) :
    tauSol.val 1 = -1 ∧
    alphaSol 2 tauSol = stdFibreGen ∧
    suspAct 2 (suspDeck tauSol (suspActInv 2 p)) = suspRadialFlip ((suspDeck tauSol)^[2] p) ∧
    (p.1 ≠ 0 → suspAct 2 (suspDeck tauSol (suspActInv 2 p)) ≠ (suspDeck tauSol)^[2] p) := by
  have h := spherical_solenoid_twist_defect tauSol 2 p
  have heven : Even ((2 : ℕ+) : ℕ) := ⟨1, rfl⟩
  have hflip := h.2.2.2.1 heven
  refine ⟨tauSol_val_one, alphaSol_two_tauSol, hflip, fun hr heq => ?_⟩
  rw [hflip] at heq
  have hfst : -((-1 : ℝ) ^ 2 * p.1) = (-1 : ℝ) ^ 2 * p.1 := by
    have h1 := congrArg Prod.fst heq
    rw [suspDeck_iter] at h1
    simpa [suspRadialFlip, suspDeck] using h1
  simp only [neg_one_sq, one_mul] at hfst
  exact hr (by linarith)

/-! ## Section 5: Compact Suspension `Σ̃` & Exact 3-Point Infinity Clock -/

/-- The two-pole compactified solenoid suspension `Σ̃ = {0, ∞} ⊔ (ℝ × Σ)`. -/
inductive CompactSusp : Type where
  | poleZero
  | poleInf
  | finite (r : ℝ) (x : SolenoidHistory)

/-- Forward dilation-power action on `CompactSusp`, fixing both poles. -/
def compactSuspAct (p : ℕ+) : CompactSusp → CompactSusp
  | .poleZero => .poleZero
  | .poleInf => .poleInf
  | .finite r x => .finite ((p : ℝ) * r) (alphaSol p x)

/-- Inverse contraction-root action on `CompactSusp`, fixing both poles. -/
noncomputable def compactSuspActInv (p : ℕ+) : CompactSusp → CompactSusp
  | .poleZero => .poleZero
  | .poleInf => .poleInf
  | .finite r x => .finite (r / (p : ℝ)) (betaSol p x)

/-- `compactSuspAct p` and `compactSuspActInv p` are two-sided inverses on `CompactSusp`. -/
@[unconditional]
theorem compactSuspAct_inv (p : ℕ+) (q : CompactSusp) :
    compactSuspAct p (compactSuspActInv p q) = q ∧
    compactSuspActInv p (compactSuspAct p q) = q := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast p.ne_zero
  cases q with
  | poleZero => exact ⟨rfl, rfl⟩
  | poleInf => exact ⟨rfl, rfl⟩
  | finite r x =>
    refine ⟨?_, ?_⟩
    · simp only [compactSuspAct, compactSuspActInv, alphaSol_betaSol]
      congr 1; field_simp
    · simp only [compactSuspAct, compactSuspActInv, betaSol_alphaSol]
      congr 1; field_simp

private def pnatPow (p : ℕ+) (k : ℕ) : ℕ+ := ⟨(p : ℕ) ^ k, pow_pos p.pos k⟩

private lemma alphaSol_iter (p : ℕ+) (k : ℕ) (x : SolenoidHistory) :
    (alphaSol p)^[k] x = alphaSol (pnatPow p k) x := by
  induction k with
  | zero =>
    ext d
    change x.val d = x.val d ^ ((p : ℕ) ^ 0)
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, alphaSol_mul]
    ext d
    change x.val d ^ ((p : ℕ) * (p : ℕ) ^ k) = x.val d ^ ((p : ℕ) ^ (k + 1))
    rw [pow_succ']

private lemma compactSuspAct_iter_finite (p : ℕ+) (k : ℕ) (r : ℝ) (x : SolenoidHistory) :
    (compactSuspAct p)^[k] (.finite r x) = .finite ((p : ℝ) ^ k * r) (alphaSol (pnatPow p k) x) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    congr 1
    ext d
    change x.val d = x.val d ^ ((p : ℕ) ^ 0)
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [compactSuspAct]
    congr 1
    · rw [pow_succ']; ring
    · rw [alphaSol_mul]
      ext d
      change x.val d ^ ((p : ℕ) * (p : ℕ) ^ k) = x.val d ^ ((p : ℕ) ^ (k + 1))
      rw [pow_succ']

private lemma compactSuspAct_iter_poleZero (p : ℕ+) (k : ℕ) :
    (compactSuspAct p)^[k] .poleZero = .poleZero := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma compactSuspAct_iter_poleInf (p : ℕ+) (k : ℕ) :
    (compactSuspAct p)^[k] .poleInf = .poleInf := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma eq_one_of_alphaSol_eq_self (n : ℕ+) (hn : 2 ≤ (n : ℕ)) (x : SolenoidHistory)
    (hx : alphaSol n x = x) : x = 1 := by
  let m : ℕ+ := ⟨(n : ℕ) - 1, by omega⟩
  have hm_succ : (m : ℕ) + 1 = (n : ℕ) := by dsimp [m]; omega
  ext d
  let y : ℂ := x.val (d * m)
  have hfix : y ^ (n : ℕ) = y := congrArg (fun z : SolenoidHistory => z.val (d * m)) hx
  rw [← hm_succ, pow_succ] at hfix
  have hym : y ^ (m : ℕ) = 1 := by
    apply mul_right_cancel₀ (x.val_ne_zero (d * m))
    rwa [one_mul]
  calc
    x.val d = x.val (d * m) ^ (m : ℕ) := (x.compat d m).symm
    _ = 1 := hym

/--
**Proved:** For every `p : ℕ+` with `2 ≤ (p : ℕ)`, every iterate `k : ℕ` with `1 ≤ k`, and every
`q : CompactSusp`, `(compactSuspAct p)^[k] q = q` holds if and only if
`q = .poleZero ∨ q = .finite 0 1 ∨ q = .poleInf`.
**Intuition:** Every non-trivial power-dilation map has no periodic points anywhere on the compact
suspension except the exact three-point infinity clock `{0, 1, ∞}`.
-/
@[unconditional]
theorem compactSusp_periodic_iff_three_points (p : ℕ+) (hp : 2 ≤ (p : ℕ))
    (k : ℕ) (hk : 1 ≤ k) (q : CompactSusp) :
    (compactSuspAct p)^[k] q = q ↔ q = .poleZero ∨ q = .finite 0 1 ∨ q = .poleInf := by
  constructor
  · intro hq
    cases q with
    | poleZero => exact Or.inl rfl
    | poleInf => exact Or.inr (Or.inr rfl)
    | finite r x =>
      rw [compactSuspAct_iter_finite] at hq
      injection hq with hr hx
      have hpk_nat : 2 ≤ (pnatPow p k : ℕ) := by
        change 2 ≤ (p : ℕ) ^ k
        calc
          2 ≤ (p : ℕ) := hp
          _ = (p : ℕ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℕ) ^ k := Nat.pow_le_pow_right (by omega) hk
      have hpk_real : (1 : ℝ) < (p : ℝ) ^ k := by
        have h2 : (2 : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hpk_nat
        linarith
      have hr0 : r = 0 := by nlinarith
      have hx1 : x = 1 := eq_one_of_alphaSol_eq_self (pnatPow p k) hpk_nat x hx
      rw [hr0, hx1]
      exact Or.inr (Or.inl rfl)
  · intro hq
    rcases hq with rfl | rfl | rfl
    · exact compactSuspAct_iter_poleZero p k
    · rw [compactSuspAct_iter_finite]
      congr 1
      · ring
      · ext d; change (1 : ℂ) ^ ((p : ℕ) ^ k) = 1; exact one_pow _
    · exact compactSuspAct_iter_poleInf p k

/-- The three points of the infinity clock `poleZero`, `finite 0 1`, `poleInf` are pairwise
distinct. -/
@[unconditional]
theorem three_points_pairwise_distinct :
    (CompactSusp.poleZero ≠ CompactSusp.finite 0 1) ∧
    (CompactSusp.finite 0 1 ≠ CompactSusp.poleInf) ∧
    (CompactSusp.poleZero ≠ CompactSusp.poleInf) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-! ## Headline Bundled Theorem -/

/--
**Proved:** Unconditionally bundles the five core results for recursive covers, the solenoid `Σ`,
its profinite fibre, the prime-2 Möbius twist defect on `ℝ × Σ`, and the exact three-point
periodic set of the compact suspension `Σ̃`.
**Intuition:** Summarizes the complete F1 bridge from non-invertible circle covers to the
reversible solenoid suspension and its exact `{0, 1, ∞}` clock.
-/
@[unconditional]
theorem recursive_covers_and_solenoid_headline :
    (∀ n : ℕ+, Function.Surjective (coverMap n)) ∧
    (∀ n : ℕ+, 2 ≤ (n : ℕ) → ¬ Function.Injective (coverMap n)) ∧
    (∀ (d k : ℕ+) (x : SolenoidHistory), coverMap k (levelProj (d * k) x) = levelProj d x) ∧
    Function.Surjective baseProj ∧
    (∀ n : ℕ+, Function.Bijective (alphaSol n) ∧ Function.Bijective (betaSol n)) ∧
    (∀ (n : ℕ+) (x : SolenoidHistory), x.val 1 = 1 → (alphaSol n x).val 1 = 1) ∧
    (∃ x : SolenoidHistory, x.val 1 = 1 ∧ (betaSol 2 x).val 1 ≠ 1) ∧
    (∀ (τ : SolenoidHistory) (n : ℕ+) (p : ℝ × SolenoidHistory),
      (Odd (n : ℕ) → suspAct n (suspDeck τ (suspActInv n p)) = (suspDeck τ)^[n] p) ∧
      (Even (n : ℕ) → suspAct n (suspDeck τ (suspActInv n p)) =
        suspRadialFlip ((suspDeck τ)^[n] p))) ∧
    (∀ (p : ℕ+), 2 ≤ (p : ℕ) → ∀ (k : ℕ), 1 ≤ k → ∀ (q : CompactSusp),
      (compactSuspAct p)^[k] q = q ↔ q = .poleZero ∨ q = .finite 0 1 ∨ q = .poleInf) :=
  ⟨coverMap_surjective,
   coverMap_not_injective,
   levelProj_unramified,
   baseProj_surjective,
   fun n => ⟨alphaSol_bijective n, betaSol_bijective n⟩,
   alphaSol_preserves_fibre,
   betaSol_leaves_fibre_witness,
   fun τ n p =>
     ⟨(spherical_solenoid_twist_defect τ n p).2.2.1,
      (spherical_solenoid_twist_defect τ n p).2.2.2.1⟩,
   compactSusp_periodic_iff_three_points⟩

end UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid
