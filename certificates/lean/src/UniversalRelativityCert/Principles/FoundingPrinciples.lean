import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# The Three Founding Principles (Standalone Certificate)

**Proved:** Establishes three self-contained formal certificates for the founding principles of
`UniversalRelativityCert`:
1. **Principle I (Non-invertibility downstairs & terminating vs. unramified dichotomy):** defines
   `NonInvertibleCoverAction`, proves that every action of degree `n ≥ 2` fails to be bijective
   and admits no left inverse, forces an infinite carrier `Infinite X`, separates non-injectivity
   from surjectivity via the identity-action negative control, and proves that every divisor
   relation `d ∣ m` in `ℕ+` falls into exactly one of the mutually exclusive cases
   `DivisorCoverStatus.terminating` or `DivisorCoverStatus.unramified`.
2. **Principle II (No scale & bare-circle non-naturality):** defines the unit circle `CircleS1`,
   rigid rotation `rot`, and power maps `powerMap n`; proves that every rotation-equivariant map
   `CircleS1 → CircleS1` is a rigid degree-one rotation (and therefore bijective), that no
   `powerMap n` with `n ≥ 2` is rotation-equivariant (via an explicit primitive `n`-th root of
   unity), that `powerMap` inhabits `NonInvertibleCoverAction CircleS1`, that fixed-point-free
   maps (including Boolean negation and the circle antipodal map) have empty fixed-point loci,
   and that `NoDistinguishedOriginOrScale` forbids global fixed points, forces at least three
   points, is witnessed by `Equiv.Perm (Fin 4)`, and fails for `Equiv.Perm Bool`.
3. **Principle III (Inviolate circle & self-contained pair comparison):** embeds `X` diagonally
   into `UnorderedPair X := Sym2 X`, proves permutation equivariance, proves that `s(x, y)` lies
   on the diagonal iff `x = y`, proves that every permutation preserves both the diagonal boundary
   and its distinct-pair interior (so no permutation crosses between them), and records the
   1-element vs. 2-element ordered-pair fiber dichotomy.

**Intuition:** Formalizes the structural core of the three founding principles—downstairs
non-invertibility across finite covering steps, absence of a distinguished origin or scale on a
bare circle, and invariance of the diagonal boundary inside the unordered-pair space (the
combinatorial prototype of `S¹ ↪ Sym²(S¹) ≅ Möbius`).
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Principles.FoundingPrinciples

/-! ## Principle I: Non-Invertibility Downstairs & Terminating vs. Unramified Dichotomy -/

/-- A multiplicative action of `ℕ+` on `X` by surjective maps that are strictly non-injective at
every degree `n ≥ 2`. -/
structure NonInvertibleCoverAction (X : Type*) where
  /-- The covering action of degree `n ∈ ℕ+`. -/
  act : ℕ+ → X → X
  /-- Degree `1` acts as the identity. -/
  act_one : ∀ x, act 1 x = x
  /-- Multiplicativity of covering degrees. -/
  act_mul : ∀ m n x, act m (act n x) = act (m * n) x
  /-- Every covering map is surjective. -/
  act_surjective : ∀ n, Function.Surjective (act n)
  /-- Every covering map of degree `n ≥ 2` fails to be injective. -/
  act_not_injective : ∀ n : ℕ+, 2 ≤ (n : ℕ) → ¬ Function.Injective (act n)

/--
**Proved:** For any `NonInvertibleCoverAction` on `X` and any degree `n : ℕ+` with `2 ≤ (n : ℕ)`,
the map `C.act n` is not bijective.

**Intuition:** A nontrivial covering step cannot be inverted as a point-to-point symmetry
downstairs.
-/
@[unconditional]
theorem not_bijective_of_nonInjective_cover {X : Type*} (C : NonInvertibleCoverAction X)
    (n : ℕ+) (hn : 2 ≤ (n : ℕ)) : ¬ Function.Bijective (C.act n) := by
  intro hbij
  exact C.act_not_injective n hn hbij.1

/--
**Proved:** For any `NonInvertibleCoverAction` on `X` and any degree `n : ℕ+` with `2 ≤ (n : ℕ)`,
the map `C.act n` admits no left inverse `s : X → X`.

**Intuition:** No single-valued section can undo a nontrivial covering projection on every point.
-/
@[unconditional]
theorem no_left_inverse_of_nonInjective_cover {X : Type*} (C : NonInvertibleCoverAction X)
    (n : ℕ+) (hn : 2 ≤ (n : ℕ)) : ¬ ∃ s : X → X, Function.LeftInverse s (C.act n) := by
  rintro ⟨s, hs⟩
  exact C.act_not_injective n hn hs.injective

/--
**Proved:** Any type `X` carrying a `NonInvertibleCoverAction` is infinite.

**Intuition:** Surjective self-maps that fail to be injective cannot live on a finite set;
non-invertibility downstairs forces an infinite state space.
-/
@[unconditional]
theorem infinite_of_nonInvertible_cover {X : Type*} (C : NonInvertibleCoverAction X) :
    Infinite X := by
  by_contra hnotinf
  have : Finite X := not_infinite_iff_finite.mp hnotinf
  let two : ℕ+ := ⟨2, by decide⟩
  have hinj : Function.Injective (C.act two) :=
    Finite.injective_iff_surjective.mpr (C.act_surjective two)
  exact C.act_not_injective two (by decide) hinj

/-- Negative control: the trivial identity action satisfies `act_one`, `act_mul`, and
`act_surjective`, yet violates `act_not_injective` at degree `2`. -/
@[unconditional]
theorem identity_action_not_nonInvertible (X : Type*) :
    ¬ ∃ C : NonInvertibleCoverAction X, ∀ n x, C.act n x = x := by
  rintro ⟨C, hC⟩
  let two : ℕ+ := ⟨2, by decide⟩
  have hinj : Function.Injective (C.act two) := by
    intro a b hab
    simpa [hC] using hab
  exact C.act_not_injective two (by decide) hinj

/-- Dichotomy for a divisor relation `d ∣ m` in `ℕ+`: either the step terminates at `m = d` or it
is an unramified proper covering with factor `k ≥ 2`. -/
inductive DivisorCoverStatus (d m : ℕ+) : Type
  /-- The covering terminates with trivial quotient factor `1` (`m = d`). -/
  | terminating (h : m = d)
  /-- The covering is unramified and proper with quotient factor `k ≥ 2` (`m = d * k`). -/
  | unramified (k : ℕ+) (hk : 2 ≤ (k : ℕ)) (hm : m = d * k)

/--
**Proved:** Every divisor relation `d ∣ m` in `ℕ+` admits a witness of
`DivisorCoverStatus d m` (either `m = d` or `m = d * k` with `2 ≤ (k : ℕ)`).

**Intuition:** Comparing two levels along a divisibility chain either reaches the terminal level
or exposes a genuine covering step of degree at least `2`.
-/
@[unconditional]
theorem terminating_or_unramified_of_dvd (d m : ℕ+) (hdvd : d ∣ m) :
    Nonempty (DivisorCoverStatus d m) := by
  rcases hdvd with ⟨k, rfl⟩
  by_cases hk : (k : ℕ) = 1
  · have hk1 : k = 1 := PNat.eq hk
    exact ⟨DivisorCoverStatus.terminating (by simp [hk1])⟩
  · have hk2 : 2 ≤ (k : ℕ) := by
      have hkpos : 1 ≤ (k : ℕ) := k.pos
      omega
    exact ⟨DivisorCoverStatus.unramified k hk2 rfl⟩

/--
**Proved:** The terminating and unramified cases of `DivisorCoverStatus d m` are mutually
exclusive: `m = d` contradicts the existence of `k : ℕ+` with `2 ≤ (k : ℕ)` and `m = d * k`.

**Intuition:** A divisibility step cannot simultaneously be trivial and a proper cover of degree
at least `2`.
-/
@[unconditional]
theorem terminating_not_unramified (d m : ℕ+) (ht : m = d) :
    ¬ ∃ k : ℕ+, 2 ≤ (k : ℕ) ∧ m = d * k := by
  rintro ⟨k, hk, hm⟩
  have heq : (d : ℕ) = (d : ℕ) * (k : ℕ) := by
    have := congrArg (fun x : ℕ+ => (x : ℕ)) (ht.symm.trans hm)
    simpa [PNat.mul_coe] using this
  have hdpos : 0 < (d : ℕ) := d.pos
  have hk1 : (k : ℕ) = 1 := by
    have hmul : (d : ℕ) * 1 = (d : ℕ) * (k : ℕ) := by simpa using heq
    exact (Nat.mul_left_cancel hdpos hmul).symm
  omega

/-- Mutual exclusivity directly on two `DivisorCoverStatus d m` terms. -/
@[unconditional]
theorem divisorCoverStatus_exclusive {d m : ℕ+}
    (s t : DivisorCoverStatus d m)
    (hs : ∃ h, s = DivisorCoverStatus.terminating h)
    (ht : ∃ k hk hm, t = DivisorCoverStatus.unramified k hk hm) : False := by
  rcases hs with ⟨h, _⟩
  rcases ht with ⟨k, hk, hm, _⟩
  exact terminating_not_unramified d m h ⟨k, hk, hm⟩

/-- Factorization of a covering action along a divisor status: terminating gives a bijective
identity step `C.act 1`, whereas unramified factors through a surjective non-bijective step
`C.act k`. -/
@[unconditional]
theorem cover_step_dichotomy {X : Type*} (C : NonInvertibleCoverAction X)
    {d m : ℕ+} (s : DivisorCoverStatus d m) :
    (m = d ∧ Function.Bijective (C.act 1)) ∨
    (∃ k : ℕ+, 2 ≤ (k : ℕ) ∧ (∀ x, C.act m x = C.act d (C.act k x)) ∧
      Function.Surjective (C.act k) ∧ ¬ Function.Bijective (C.act k)) := by
  cases s with
  | terminating h =>
      left
      refine ⟨h, ?_⟩
      have hid : C.act 1 = id := funext C.act_one
      rw [hid]
      exact Function.bijective_id
  | unramified k hk hm =>
      right
      refine ⟨k, hk, ?_, C.act_surjective k, not_bijective_of_nonInjective_cover C k hk⟩
      intro x
      rw [hm, C.act_mul]

/-- Concrete witnesses confirming both branches of `DivisorCoverStatus` are inhabited. -/
@[unconditional]
theorem divisorCoverStatus_witnesses :
    (∃ s : DivisorCoverStatus 1 1, ∃ h, s = DivisorCoverStatus.terminating h) ∧
    (∃ s : DivisorCoverStatus 1 ⟨2, by decide⟩,
      ∃ k hk hm, s = DivisorCoverStatus.unramified k hk hm) := by
  refine ⟨⟨DivisorCoverStatus.terminating rfl, rfl, rfl⟩,
    ⟨DivisorCoverStatus.unramified ⟨2, by decide⟩ (by decide) (by simp),
      ⟨2, by decide⟩, by decide, by simp, rfl⟩⟩

/-! ## Principle II: No Scale & Bare-Circle Non-Naturality -/

/-- The unit circle `S¹ = {z ∈ ℂ | ‖z‖ = 1}` with no preferred basepoint beyond the complex unit
used only for algebraic coordinates. -/
abbrev CircleS1 : Type := {z : ℂ // ‖z‖ = 1}

/-- Rigid rotation of the unit circle `S¹` by `u : CircleS1`. -/
def rot (u z : CircleS1) : CircleS1 :=
  ⟨u.1 * z.1, by simp [u.2, z.2]⟩

/-- The degree-`n` power map `z ↦ z^n` on `CircleS1`. -/
def powerMap (n : ℕ+) (z : CircleS1) : CircleS1 :=
  ⟨z.1 ^ (n : ℕ), by simp [norm_pow, z.2]⟩

/-- The identity element `1 ∈ CircleS1`. -/
def circleOne : CircleS1 := ⟨1, by simp⟩

/-- The antipodal element `-1 ∈ CircleS1`. -/
def circleNegOne : CircleS1 := ⟨-1, by simp⟩

/-- Basic algebraic laws for `rot`. -/
lemma rot_comm (u v : CircleS1) : rot u v = rot v u := by
  apply Subtype.ext
  exact mul_comm u.1 v.1

lemma rot_one_right (z : CircleS1) : rot z circleOne = z := by
  apply Subtype.ext
  simp [rot, circleOne]

lemma rot_one_left (z : CircleS1) : rot circleOne z = z := by
  apply Subtype.ext
  simp [rot, circleOne]

lemma rot_assoc (u v w : CircleS1) : rot (rot u v) w = rot u (rot v w) := by
  apply Subtype.ext
  exact mul_assoc u.1 v.1 w.1

lemma rot_inv_cancel_left (u z : CircleS1) :
    rot ⟨u.1⁻¹, by simp [u.2]⟩ (rot u z) = z := by
  apply Subtype.ext
  have hu : u.1 ≠ 0 := by
    intro h
    have := u.2
    simp [h] at this
  simp [rot, hu]

lemma rot_inv_cancel_right (u z : CircleS1) :
    rot u (rot ⟨u.1⁻¹, by simp [u.2]⟩ z) = z := by
  apply Subtype.ext
  have hu : u.1 ≠ 0 := by
    intro h
    have := u.2
    simp [h] at this
  simp [rot, hu]

/-- Standard primitive `n`-th root of unity `exp(2πi / n) ∈ CircleS1`. -/
noncomputable def primitiveRoot (n : ℕ+) : CircleS1 :=
  ⟨Complex.exp (((2 * Real.pi / (n : ℕ) : ℝ) : ℂ) * Complex.I),
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi / (n : ℕ))⟩

private lemma primitiveRoot_pow_eq_one (n : ℕ+) :
    (primitiveRoot n).1 ^ (n : ℕ) = 1 := by
  unfold primitiveRoot
  rw [← Complex.exp_nat_mul]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  have harg : (n : ℕ) * (((2 * Real.pi / (n : ℕ) : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I := by
    push_cast
    field_simp [hn]
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma primitiveRoot_ne_one (n : ℕ+) (hn : 2 ≤ (n : ℕ)) :
    primitiveRoot n ≠ circleOne := by
  intro h
  have hval : Complex.exp (((2 * Real.pi / (n : ℕ) : ℝ) : ℂ) * Complex.I) = 1 :=
    congrArg Subtype.val h
  rcases Complex.exp_eq_one_iff.mp hval with ⟨k, hk⟩
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hreal_c : (((2 * Real.pi / (n : ℕ) : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi : ℂ) := by
    have hk' : (((2 * Real.pi / (n : ℕ) : ℝ) : ℂ)) * Complex.I =
        ((k : ℂ) * (2 * Real.pi : ℂ)) * Complex.I := by
      simpa [mul_assoc] using hk
    exact mul_right_cancel₀ hI hk'
  have hreal : (2 * Real.pi / (n : ℕ) : ℝ) = (k : ℝ) * (2 * Real.pi) := by
    exact_mod_cast hreal_c
  have hfrac : (1 / (n : ℕ) : ℝ) = (k : ℝ) := by
    have hmul : (2 * Real.pi) * (1 / (n : ℕ) : ℝ) = (2 * Real.pi) * (k : ℝ) := by
      calc
        (2 * Real.pi) * (1 / (n : ℕ) : ℝ) = 2 * Real.pi / (n : ℕ) := by ring
        _ = (k : ℝ) * (2 * Real.pi) := hreal
        _ = (2 * Real.pi) * (k : ℝ) := by ring
    exact mul_left_cancel₀ hpi hmul
  have hn_pos : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hprod : (1 : ℝ) = (k : ℝ) * (n : ℕ) := by
    have := congrArg (fun t : ℝ => t * (n : ℕ)) hfrac
    field_simp [hn_pos.ne'] at this
    linarith
  have hprod_z : (1 : ℤ) = k * (n : ℕ) := by exact_mod_cast hprod
  have hlt : (1 : ℤ) < (n : ℕ) := by exact_mod_cast (by omega : 1 < (n : ℕ))
  have hdvd : ((n : ℕ) : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have hle : ((n : ℕ) : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hdvd
  omega

/--
**Proved:** For every `n : ℕ+` with `2 ≤ (n : ℕ)`, there exists a unit complex number
`u : CircleS1` such that `u.1 ^ ((n : ℕ) - 1) ≠ 1`.

**Intuition:** Every proper covering degree admits a phase that does not collapse under the
relative factor `u ↦ u^(n-1)`.
-/
@[unconditional]
theorem exists_unit_complex_pow_pred_ne_one (n : ℕ+) (hn : 2 ≤ (n : ℕ)) :
    ∃ u : CircleS1, u.1 ^ ((n : ℕ) - 1) ≠ 1 := by
  refine ⟨primitiveRoot n, ?_⟩
  intro hpred
  have hpow : (primitiveRoot n).1 ^ (n : ℕ) = (primitiveRoot n).1 := by
    have hsplit : (n : ℕ) = ((n : ℕ) - 1) + 1 := by
      have := n.pos
      omega
    conv_lhs => rw [hsplit, pow_succ, hpred, one_mul]
  have h1 : (primitiveRoot n).1 = 1 := by
    rw [← hpow, primitiveRoot_pow_eq_one n]
  exact primitiveRoot_ne_one n hn (Subtype.ext h1)

/--
**Proved:** Every rotation-equivariant map `q : CircleS1 → CircleS1` satisfying
`∀ u z, q (rot u z) = rot u (q z)` must equal the rigid degree-one rotation
`z ↦ rot (q ⟨1, by simp⟩) z`.

**Intuition:** Equivariance under the bare circle rotation group forces every self-map of `S¹`
to be a rigid rotation, ruling out all higher-degree maps.
-/
@[unconditional]
theorem rotation_equivariant_eq_degree_one (q : CircleS1 → CircleS1)
    (heq : ∀ u z : CircleS1, q (rot u z) = rot u (q z)) :
    ∀ z : CircleS1, q z = rot (q ⟨1, by simp⟩) z := by
  intro z
  have h1 : q (rot z ⟨1, by simp⟩) = rot z (q ⟨1, by simp⟩) := heq z ⟨1, by simp⟩
  have h2 : rot z ⟨1, by simp⟩ = z := rot_one_right z
  rw [h2, rot_comm] at h1
  exact h1

/-- Every rotation-equivariant self-map of `CircleS1` is automatically bijective. -/
@[unconditional]
theorem rotation_equivariant_bijective (q : CircleS1 → CircleS1)
    (heq : ∀ u z : CircleS1, q (rot u z) = rot u (q z)) :
    Function.Bijective q := by
  let c : CircleS1 := q ⟨1, by simp⟩
  have hq : ∀ z, q z = rot c z := rotation_equivariant_eq_degree_one q heq
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hrot : rot c a = rot c b := by rw [← hq a, ← hq b, hab]
    have := congrArg (rot ⟨c.1⁻¹, by simp [c.2]⟩) hrot
    simpa [rot_inv_cancel_left] using this
  · intro y
    refine ⟨rot ⟨c.1⁻¹, by simp [c.2]⟩ y, ?_⟩
    rw [hq, rot_inv_cancel_right]

/-- Positive control: the degree-`1` power map IS rotation-equivariant. -/
@[unconditional]
theorem power_map_one_rotation_equivariant :
    ∀ u z : CircleS1, powerMap 1 (rot u z) = rot u (powerMap 1 z) := by
  intro u z
  apply Subtype.ext
  simp [powerMap, rot]

/--
**Proved:** For every `n : ℕ+` with `2 ≤ (n : ℕ)`, the power map `powerMap n` on `CircleS1` is
not rotation-equivariant.

**Intuition:** No nontrivial covering map `z ↦ z^n` commutes with bare circle rotations; the
non-trivial degree cannot be derived from rotation equivariance alone.
-/
@[unconditional]
theorem power_map_not_rotation_equivariant (n : ℕ+) (hn : 2 ≤ (n : ℕ)) :
    ¬ (∀ u z : CircleS1, powerMap n (rot u z) = rot u (powerMap n z)) := by
  intro heq
  have hrigid := rotation_equivariant_eq_degree_one (powerMap n) heq
  rcases exists_unit_complex_pow_pred_ne_one n hn with ⟨u, hu⟩
  have hspec := congrArg Subtype.val (hrigid u)
  have hpow : u.1 ^ (n : ℕ) = u.1 := by
    simpa [powerMap, rot] using hspec
  have hsplit : (n : ℕ) = ((n : ℕ) - 1) + 1 := by
    have := n.pos
    omega
  have hmul : u.1 ^ ((n : ℕ) - 1) * u.1 = 1 * u.1 := by
    rw [← pow_succ, ← hsplit, hpow, one_mul]
  have hune : u.1 ≠ 0 := by
    intro h0
    have := u.2
    simp [h0] at this
  exact hu (mul_right_cancel₀ hune hmul)

/--
**Proved:** The power maps `powerMap` form a genuine `NonInvertibleCoverAction` on `CircleS1`.

**Intuition:** The unit circle's winding maps simultaneously witness Principle I's non-invertible
covering tower and Principle II's failure of rotation equivariance.
-/
noncomputable def circlePowerCoverAction : NonInvertibleCoverAction CircleS1 where
  act := powerMap
  act_one z := by
    apply Subtype.ext
    simp [powerMap]
  act_mul m n z := by
    apply Subtype.ext
    show (z.1 ^ (n : ℕ)) ^ (m : ℕ) = z.1 ^ ((m * n : ℕ+) : ℕ)
    rw [PNat.mul_coe, ← pow_mul, mul_comm]
  act_surjective n w := by
    let θ : ℝ := Complex.arg w.1 / (n : ℕ)
    let z : CircleS1 := ⟨Complex.exp ((θ : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I θ⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    show (Complex.exp ((θ : ℂ) * Complex.I)) ^ (n : ℕ) = w.1
    rw [← Complex.exp_nat_mul]
    have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
    have harg : (n : ℕ) * ((θ : ℂ) * Complex.I) = (Complex.arg w.1 : ℂ) * Complex.I := by
      simp only [θ]
      push_cast
      field_simp [hn]
    rw [harg]
    have := Complex.norm_mul_exp_arg_mul_I w.1
    simpa [w.2] using this
  act_not_injective n hn hinj := by
    have heq : powerMap n (primitiveRoot n) = powerMap n circleOne := by
      apply Subtype.ext
      simpa [powerMap, circleOne] using primitiveRoot_pow_eq_one n
    exact primitiveRoot_ne_one n hn (hinj heq)

/-- Non-vacuity certificate: `NonInvertibleCoverAction CircleS1` is inhabited. -/
@[unconditional]
theorem circle_nonInvertibleCoverAction_nonempty :
    Nonempty (NonInvertibleCoverAction CircleS1) :=
  ⟨circlePowerCoverAction⟩

/--
**Proved:** Any map `τ : X → X` with no fixed points (`∀ x, τ x ≠ x`) has an empty fixed-point
subtype `{x : X // τ x = x}`.

**Intuition:** A free involution removes any distinguished point that could serve as a fixed
origin or calibration mark.
-/
@[unconditional]
theorem free_involution_no_fixed_point {X : Type*} (τ : X → X) (hfree : ∀ x, τ x ≠ x) :
    IsEmpty {x : X // τ x = x} :=
  ⟨fun ⟨x, hx⟩ => hfree x hx⟩

/--
**Proved:** Boolean negation has no fixed points.

**Intuition:** The two-state sheet-swap witness exhibits a free involution with no fixed sheet.
-/
@[unconditional]
theorem bool_not_fixed_empty : IsEmpty {b : Bool // (!b) = b} :=
  free_involution_no_fixed_point (fun b : Bool => !b) (by decide)

/-- The antipodal rotation `z ↦ -z` on `CircleS1` has no fixed points. -/
@[unconditional]
theorem antipodal_no_fixed_point : IsEmpty {z : CircleS1 // rot circleNegOne z = z} := by
  refine free_involution_no_fixed_point (rot circleNegOne) ?_
  intro z hz
  have hval : (-1 : ℂ) * z.1 = z.1 := congrArg Subtype.val hz
  have hz0 : z.1 = 0 := by linear_combination -hval / 2
  have := z.2
  simp [hz0] at this

/-- A group action of `G` on `X` carrying neither a distinguished origin/pair (2-transitivity) nor
an intrinsic scale fixed by two distinct points (nontrivial 2-point stabilizer). -/
structure NoDistinguishedOriginOrScale (G X : Type*) [Group G] [MulAction G X] where
  /-- Any ordered pair of distinct points can be transported to any other. -/
  two_transitive : ∀ a b c d : X, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d
  /-- Every pair of distinct points admits a symmetry fixing both while moving a third point. -/
  nontrivial_two_point_stab :
    ∀ a b : X, a ≠ b → ∃ g : G, g • a = a ∧ g • b = b ∧ ∃ c : X, g • c ≠ c

/--
**Proved:** Under a `NoDistinguishedOriginOrScale` action on a type `X` containing at least two
distinct points, no point `x : X` is fixed by every `g : G`.

**Intuition:** Two-transitivity eliminates every distinguished origin on the space.
-/
@[unconditional]
theorem no_global_fixed_point_of_two_transitive {G X : Type*} [Group G] [MulAction G X]
    (H : NoDistinguishedOriginOrScale G X) (hpair : ∃ x y : X, x ≠ y) :
    ∀ x : X, ¬ (∀ g : G, g • x = x) := by
  intro x hfix
  rcases hpair with ⟨a, b, hab⟩
  by_cases hxa : x = a
  · subst hxa
    rcases H.two_transitive x b b x hab hab.symm with ⟨g, hgx, _⟩
    have := hfix g
    exact hab (this.symm.trans hgx)
  · rcases H.two_transitive x a a x hxa (Ne.symm hxa) with ⟨g, hgx, _⟩
    have := hfix g
    exact hxa (this.symm.trans hgx)

/-- Any `NoDistinguishedOriginOrScale` action on a space with two distinct points forces a third
distinct point. -/
@[unconditional]
theorem exists_third_point_of_no_scale {G X : Type*} [Group G] [MulAction G X]
    (H : NoDistinguishedOriginOrScale G X) {a b : X} (hab : a ≠ b) :
    ∃ c : X, c ≠ a ∧ c ≠ b := by
  rcases H.nontrivial_two_point_stab a b hab with ⟨g, hga, hgb, c, hgc⟩
  refine ⟨c, ?_, ?_⟩
  · intro hca; subst hca; exact hgc hga
  · intro hcb; subst hcb; exact hgc hgb

/-- Positive witness: `Equiv.Perm (Fin 4)` acting on `Fin 4` satisfies
`NoDistinguishedOriginOrScale`. -/
@[unconditional]
theorem perm_fin4_no_origin_or_scale :
    NoDistinguishedOriginOrScale (Equiv.Perm (Fin 4)) (Fin 4) where
  two_transitive := by
    intro a b c d hab hcd
    let g₁ : Equiv.Perm (Fin 4) := Equiv.swap a c
    let g₂ : Equiv.Perm (Fin 4) := Equiv.swap (g₁ b) d
    refine ⟨g₂ * g₁, ?_, ?_⟩
    · change g₂ (g₁ a) = c
      have hga : g₁ a = c := Equiv.swap_apply_left a c
      have hbne : g₁ b ≠ c := by
        rw [← hga]
        exact fun h => hab (g₁.injective h).symm
      rw [hga]
      exact Equiv.swap_apply_of_ne_of_ne hbne.symm hcd
    · change g₂ (g₁ b) = d
      exact Equiv.swap_apply_left (g₁ b) d
  nontrivial_two_point_stab := by
    intro a b hab
    have hrest : ∃ x y : Fin 4, x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ x ≠ y := by
      revert a b hab
      decide
    rcases hrest with ⟨x, y, hxa, hxb, hya, hyb, hxy⟩
    refine ⟨Equiv.swap x y, ?_, ?_, x, ?_⟩
    · exact Equiv.swap_apply_of_ne_of_ne hxa.symm hya.symm
    · exact Equiv.swap_apply_of_ne_of_ne hxb.symm hyb.symm
    · change Equiv.swap x y x ≠ x
      rw [Equiv.swap_apply_left]
      exact hxy.symm

/-- Negative control: `Equiv.Perm Bool` is 2-transitive on `Bool`, yet fails
`NoDistinguishedOriginOrScale` because fixing two distinct points fixes all of `Bool`. -/
@[unconditional]
theorem perm_bool_not_no_origin_or_scale :
    ¬ Nonempty (NoDistinguishedOriginOrScale (Equiv.Perm Bool) Bool) := by
  rintro ⟨H⟩
  rcases exists_third_point_of_no_scale H (a := false) (b := true) (by decide) with ⟨c, hcf, hct⟩
  cases c <;> contradiction

/-! ## Principle III: Inviolate Circle & Self-Contained Pair Comparison -/

/-- Unordered pairs of elements of `X`, modeled as `Sym2 X`. -/
abbrev UnorderedPair (X : Type*) : Type _ := Sym2 X

/-- The diagonal embedding `x ↦ s(x, x)` from `X` into `UnorderedPair X`. -/
def diagEmbed (X : Type*) : X ↪ UnorderedPair X where
  toFun x := s(x, x)
  inj' a b hab := by
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h

/--
**Proved:** The diagonal embedding `diagEmbed X` is equivariant under every permutation
`σ : Equiv.Perm X`: `Sym2.map σ (diagEmbed X x) = diagEmbed X (σ x)`.

**Intuition:** Every symmetry of the underlying circle carries the diagonal boundary to itself in
lockstep with its action on points.
-/
@[unconditional]
theorem diagEmbed_equivariant {X : Type*} (σ : Equiv.Perm X) (x : X) :
    Sym2.map σ (diagEmbed X x) = diagEmbed X (σ x) := rfl

/--
**Proved:** An unordered pair `s(x, y)` lies in the range of `diagEmbed X` if and only if
`x = y`.

**Intuition:** Coincident pairs form the boundary circle `S¹`, while distinct pairs form the
strict interior of `Sym²(S¹)`.
-/
@[unconditional]
theorem distinct_pair_not_on_diag {X : Type*} (x y : X) :
    s(x, y) ∈ Set.range (diagEmbed X) ↔ x = y := by
  constructor
  · rintro ⟨z, hz⟩
    change s(z, z) = s(x, y) at hz
    rw [Sym2.eq_iff] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.symm.trans h2
    · exact h2.symm.trans h1
  · intro hxy
    exact ⟨x, congrArg (fun t => s(x, t)) hxy⟩

/-- The range of `diagEmbed X` agrees identically with `Sym2.IsDiag`. -/
@[unconditional]
theorem range_diagEmbed_eq_isDiag (X : Type*) :
    Set.range (diagEmbed X) = {u : UnorderedPair X | u.IsDiag} := by
  ext u
  induction u using Sym2.ind with
  | _ x y =>
      change s(x, y) ∈ Set.range (diagEmbed X) ↔ Sym2.IsDiag s(x, y)
      rw [distinct_pair_not_on_diag, Sym2.mk_isDiag_iff]

/--
**Proved:** Every permutation `σ : Equiv.Perm X` preserves both the diagonal
`Set.range (diagEmbed X)` and its complement `{u : UnorderedPair X | u ∉ Set.range (diagEmbed X)}`.

**Intuition:** Symmetries of `X` keep the boundary circle inviolate and never mix coincident
boundary points with distinct interior pairs.
-/
@[unconditional]
theorem sym2_perm_preserves_diag_and_interior {X : Type*} (σ : Equiv.Perm X)
    (u : UnorderedPair X) :
    (Sym2.map σ u ∈ Set.range (diagEmbed X) ↔ u ∈ Set.range (diagEmbed X)) ∧
    (Sym2.map σ u ∉ Set.range (diagEmbed X) ↔ u ∉ Set.range (diagEmbed X)) := by
  have hmem : Sym2.map σ u ∈ Set.range (diagEmbed X) ↔ u ∈ Set.range (diagEmbed X) := by
    induction u using Sym2.ind with
    | _ x y =>
        change s(σ x, σ y) ∈ Set.range (diagEmbed X) ↔ s(x, y) ∈ Set.range (diagEmbed X)
        rw [distinct_pair_not_on_diag, distinct_pair_not_on_diag, σ.injective.eq_iff]
  exact ⟨hmem, not_congr hmem⟩

/-- Functorial transport law for `Sym2.map` under permutation composition and identity. -/
@[unconditional]
theorem sym2_perm_functorial {X : Type*} (σ τ : Equiv.Perm X) (u : UnorderedPair X) :
    Sym2.map (1 : Equiv.Perm X) u = u ∧
    Sym2.map (σ * τ) u = Sym2.map σ (Sym2.map τ u) := by
  induction u using Sym2.ind with
  | _ x y =>
      exact ⟨rfl, rfl⟩

/-- Negative control: no permutation can map a diagonal pair into the distinct-pair interior or
vice versa. -/
@[unconditional]
theorem no_perm_maps_diag_to_interior {X : Type*} (σ : Equiv.Perm X)
    (x y z : X) (hyz : y ≠ z) :
    Sym2.map σ (diagEmbed X x) ≠ s(y, z) := by
  intro h
  have hmem : s(y, z) ∈ Set.range (diagEmbed X) := by
    rw [← h, diagEmbed_equivariant]
    exact ⟨σ x, rfl⟩
  exact hyz ((distinct_pair_not_on_diag y z).mp hmem)

/-- Self-contained pair comparison: the fiber of `s(x, y)` in `X × X` is a singleton on the
diagonal (`x = y`) and the exact two-element swap orbit `{(x, y), (y, x)}` in the interior
(`x ≠ y`). -/
@[unconditional]
theorem pair_fiber_dichotomy {X : Type*} (x y : X) :
    (x = y → ∀ p : X × X, s(p.1, p.2) = s(x, y) ↔ p = (x, x)) ∧
    (x ≠ y → ∀ p : X × X, s(p.1, p.2) = s(x, y) ↔ p = (x, y) ∨ p = (y, x)) := by
  constructor
  · intro hxy p
    subst hxy
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact Prod.ext h1 h2
    · intro hp; left; subst hp; exact ⟨rfl, rfl⟩
  · intro _ p
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact Prod.ext h1 h2
      · right; exact Prod.ext h1 h2
    · rintro (hp | hp)
      · left; subst hp; exact ⟨rfl, rfl⟩
      · right; subst hp; exact ⟨rfl, rfl⟩

/-! ## Headline Summary Theorem -/

/--
**Proved:** Joint headline certificate combining the core unconditional results of the three
Founding Principles:
- **Principle I:** non-bijectivity of every `NonInvertibleCoverAction` at degree `n ≥ 2`, the
  existence and mutual exclusivity of `DivisorCoverStatus` for every `d ∣ m` in `ℕ+`, and
  non-vacuity on `CircleS1`.
- **Principle II:** rotation-equivariance rigidity on `CircleS1`, failure of rotation
  equivariance for every `powerMap n` with `n ≥ 2`, emptiness of fixed-point loci for Boolean
  negation and the circle antipodal map, and absence of global fixed points under any
  `NoDistinguishedOriginOrScale` action.
- **Principle III:** permutation equivariance of `diagEmbed`, exact characterization of the
  diagonal boundary `s(x, y) ∈ range (diagEmbed X) ↔ x = y`, and preservation of both diagonal
  and interior under every permutation of `X`.

**Intuition:** Summarizes the minimal founding triad in one auditable kernel statement:
non-invertible covering downstairs, absence of intrinsic scale on the bare circle, and invariance
of the circle boundary inside the unordered-pair comparison space.
-/
@[unconditional]
theorem founding_principles_headline :
    -- Principle I
    (∀ (X : Type*) (C : NonInvertibleCoverAction X) (n : ℕ+),
      2 ≤ (n : ℕ) → ¬ Function.Bijective (C.act n)) ∧
    (∀ d m : ℕ+, d ∣ m → Nonempty (DivisorCoverStatus d m)) ∧
    (∀ d m : ℕ+, m = d → ¬ ∃ k : ℕ+, 2 ≤ (k : ℕ) ∧ m = d * k) ∧
    Nonempty (NonInvertibleCoverAction CircleS1) ∧
    -- Principle II
    (∀ (q : CircleS1 → CircleS1), (∀ u z : CircleS1, q (rot u z) = rot u (q z)) →
      ∀ z : CircleS1, q z = rot (q ⟨1, by simp⟩) z) ∧
    (∀ n : ℕ+, 2 ≤ (n : ℕ) →
      ¬ (∀ u z : CircleS1, powerMap n (rot u z) = rot u (powerMap n z))) ∧
    IsEmpty {b : Bool // (!b) = b} ∧
    IsEmpty {z : CircleS1 // rot circleNegOne z = z} ∧
    (∀ (G X : Type*) [Group G] [MulAction G X],
      NoDistinguishedOriginOrScale G X → (∃ x y : X, x ≠ y) →
      ∀ x : X, ¬ (∀ g : G, g • x = x)) ∧
    -- Principle III
    (∀ (X : Type*) (σ : Equiv.Perm X) (x : X),
      Sym2.map σ (diagEmbed X x) = diagEmbed X (σ x)) ∧
    (∀ (X : Type*) (x y : X),
      s(x, y) ∈ Set.range (diagEmbed X) ↔ x = y) ∧
    (∀ (X : Type*) (σ : Equiv.Perm X) (u : UnorderedPair X),
      (Sym2.map σ u ∈ Set.range (diagEmbed X) ↔ u ∈ Set.range (diagEmbed X)) ∧
      (Sym2.map σ u ∉ Set.range (diagEmbed X) ↔ u ∉ Set.range (diagEmbed X))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X C n hn; exact not_bijective_of_nonInjective_cover C n hn
  · exact terminating_or_unramified_of_dvd
  · exact terminating_not_unramified
  · exact circle_nonInvertibleCoverAction_nonempty
  · exact rotation_equivariant_eq_degree_one
  · exact power_map_not_rotation_equivariant
  · exact bool_not_fixed_empty
  · exact antipodal_no_fixed_point
  · intro G X _ _ H hpair x; exact no_global_fixed_point_of_two_transitive H hpair x
  · intro X σ x; exact diagEmbed_equivariant σ x
  · intro X x y; exact distinct_pair_not_on_diag x y
  · intro X σ u; exact sym2_perm_preserves_diag_and_interior σ u

end UniversalRelativityCert.Principles.FoundingPrinciples
