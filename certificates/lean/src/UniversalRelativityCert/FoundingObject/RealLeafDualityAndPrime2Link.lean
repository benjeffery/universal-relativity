import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid

/-!
# Real Leaf Embedding, Pontryagin Self-Duality, and the Prime-2 Linked-Boundary Obstruction

**Proved:** Establishes unconditionally (`𝒱 = ∅`) three exact structural results building on
`RecursiveCoversAndSolenoid`:
1. **Real leaf embedding `ℝ ↪ Σ` and exact intersection with `ℤ̂`
   (`realLeaf_injective`, `alphaSol_realLeaf`, `betaSol_realLeaf`,
   `realLeaf_mem_profiniteFibre_iff`, `tauSol_eq_realLeaf_half`):** Defines the continuous
   one-parameter embedding `realLeaf : ℝ → SolenoidHistory`, proves it is an injective group
   homomorphism intertwining `alphaSol n` and `betaSol n` with multiplication and division by `n`,
   shows its intersection with `ProfiniteFibre` is precisely `ℤ`, and identifies the canonical
   half-turn `tauSol` with `realLeaf (1 / 2)`.
2. **Pontryagin self-duality of the real leaf (`realChar_symm`, `realChar_injective`,
   `continuous_hom_real_eq_realChar`):** Defines the symmetric pairing
   `realChar ξ t = exp(2πi ξ t)` into `CircleS1`, proves continuity, biadditivity, symmetry, and
   injectivity, and proves unconditionally by an elementary argument-function and dyadic-limit
   argument that every continuous homomorphism `χ : ℝ → CircleS1` equals `realChar ξ` for a unique
   `ξ : ℝ`.
3. **Uniqueness of the `p = 2` linked-boundary obstruction
   (`prime_linked_boundary_defect_iff`, `prime_unlinked_boundary_no_defect`):** Proves that for
   every prime `p` and every nonpolar suspension point `q` (`q.1 ≠ 0`), transporting the linked
   deck generator `suspDeck τ` by `suspAct p` agrees with `(suspDeck τ)^[p]` if and only if
   `p ≠ 2`. Provides the unlinked negative control `unlinkedDeck`, which commutes cleanly for
   every `n : ℕ+` including `n = 2`.

**Intuition:** Inside the solenoid `Σ`, the real leaf `ℝ` intersects the profinite fibre `ℤ̂`
exactly at the integers, is canonically self-dual via Fourier characters, and exhibits the
half-turn `τ = realLeaf (1/2)` whose linked radial twist uniquely obstructs `p = 2` while all
odd primes and unlinked boundaries commute without defect.

* **Scope:** Works on the analytic solenoid `SolenoidHistory`, its real leaf `realLeaf '' ℝ`,
  continuous characters `ℝ → CircleS1`, and the linear suspension `ℝ × SolenoidHistory`.
* **Verification status:** All theorems are proved unconditionally (`𝒱 = ∅`). The analytic
  comparison uses the real leaf and its suspension.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.FoundingObject.RealLeafDualityAndPrime2Link

open UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid

/-! ## Section 1: Real Leaf `ℝ ↪ Σ` and Exact Intersection with `ℤ̂` -/

/-- The canonical real-leaf embedding `t ↦ (d ↦ exp(2πi t / d))` into `SolenoidHistory`. -/
noncomputable def realLeaf (t : ℝ) : SolenoidHistory where
  val d := Complex.exp (↑(2 * Real.pi * t / (d : ℝ)) * Complex.I)
  norm_eq d := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t / (d : ℝ))
  compat d e := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast d.ne_zero
    have he : (e : ℂ) ≠ 0 := by exact_mod_cast e.ne_zero
    change (e : ℂ) * (↑(2 * Real.pi * t / ((d * e : ℕ+) : ℝ)) * Complex.I) =
      ↑(2 * Real.pi * t / (d : ℝ)) * Complex.I
    push_cast
    field_simp

/-- The real leaf sends `0` to the identity element of `SolenoidHistory`. -/
@[unconditional]
theorem realLeaf_zero : realLeaf 0 = 1 := by
  ext d
  change Complex.exp (↑(2 * Real.pi * 0 / (d : ℝ)) * Complex.I) = 1
  simp

/-- The real leaf turns real addition into multiplication in `SolenoidHistory`. -/
@[unconditional]
theorem realLeaf_add (s t : ℝ) : realLeaf (s + t) = realLeaf s * realLeaf t := by
  ext d
  change Complex.exp (↑(2 * Real.pi * (s + t) / (d : ℝ)) * Complex.I) =
    Complex.exp (↑(2 * Real.pi * s / (d : ℝ)) * Complex.I) *
      Complex.exp (↑(2 * Real.pi * t / (d : ℝ)) * Complex.I)
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The real leaf turns negation into group inversion in `SolenoidHistory`. -/
@[unconditional]
theorem realLeaf_neg (t : ℝ) : realLeaf (-t) = (realLeaf t)⁻¹ := by
  ext d
  change Complex.exp (↑(2 * Real.pi * (-t) / (d : ℝ)) * Complex.I) =
    (Complex.exp (↑(2 * Real.pi * t / (d : ℝ)) * Complex.I))⁻¹
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

private lemma exp_two_pi_mul_eq_one_iff (x : ℝ) :
    Complex.exp (↑(2 * Real.pi * x) * Complex.I) = 1 ↔ ∃ k : ℤ, (k : ℝ) = x := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      apply mul_ne_zero
      · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      · exact Complex.I_ne_zero
    have hmul : (x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      calc
        (x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = ↑(2 * Real.pi * x) * Complex.I := by
          push_cast; ring
        _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
    have hx : (x : ℂ) = (k : ℂ) := mul_right_cancel₀ h2piI hmul
    exact_mod_cast hx.symm
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

/--
**Proved:** The map `realLeaf : ℝ → SolenoidHistory` is injective.
**Intuition:** Choosing a cover level `d` larger than `|s - t|` places `(s - t) / d` strictly
inside `(-1, 1)`, where `exp(2πi ·) = 1` forces `s - t = 0`.
-/
@[unconditional]
theorem realLeaf_injective : Function.Injective realLeaf := by
  intro s t hst
  have hdiff : realLeaf (s - t) = 1 := by
    rw [sub_eq_add_neg, realLeaf_add, realLeaf_neg, hst, mul_inv_cancel]
  let d : ℕ+ := ⟨Nat.ceil |s - t| + 1, Nat.succ_pos _⟩
  have hval : Complex.exp (↑(2 * Real.pi * ((s - t) / (d : ℝ))) * Complex.I) = 1 := by
    have hd1 := congrArg (fun x : SolenoidHistory => x.val d) hdiff
    change Complex.exp (↑(2 * Real.pi * (s - t) / (d : ℝ)) * Complex.I) = 1 at hd1
    simpa [mul_div_assoc] using hd1
  obtain ⟨k, hk⟩ := (exp_two_pi_mul_eq_one_iff ((s - t) / (d : ℝ))).mp hval
  have hlt : |s - t| < (d : ℝ) := by
    have hceil : |s - t| ≤ (Nat.ceil |s - t| : ℝ) := Nat.le_ceil |s - t|
    have hd_eq : (d : ℝ) = (Nat.ceil |s - t| : ℝ) + 1 := by
      change ((Nat.ceil |s - t| + 1 : ℕ) : ℝ) = (Nat.ceil |s - t| : ℝ) + 1
      push_cast
      rfl
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast d.pos
  have hk_abs : |(k : ℝ)| < 1 := by
    rw [hk, abs_div, abs_of_pos hd_pos, div_lt_one hd_pos]
    exact hlt
  have hk_zero : k = 0 := by
    have hk_bounds : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp hk_abs
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_bounds.1
    have h2 : k < 1 := by exact_mod_cast hk_bounds.2
    omega
  rw [hk_zero, Int.cast_zero] at hk
  have hst0 : (s - t) / (d : ℝ) = 0 := hk.symm
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have : s - t = 0 := (div_eq_zero_iff.mp hst0).resolve_right hd_ne
  linarith

/--
**Proved:** For every `n : ℕ+` and `t : ℝ`, `alphaSol n (realLeaf t) = realLeaf ((n : ℝ) * t)`.
**Intuition:** The forward solenoid power map dilates the real-leaf parameter by `n`.
-/
@[unconditional]
theorem alphaSol_realLeaf (n : ℕ+) (t : ℝ) :
    alphaSol n (realLeaf t) = realLeaf ((n : ℝ) * t) := by
  ext d
  change Complex.exp (↑(2 * Real.pi * t / (d : ℝ)) * Complex.I) ^ (n : ℕ) =
    Complex.exp (↑(2 * Real.pi * ((n : ℝ) * t) / (d : ℝ)) * Complex.I)
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/--
**Proved:** For every `n : ℕ+` and `t : ℝ`, `betaSol n (realLeaf t) = realLeaf (t / (n : ℝ))`.
**Intuition:** The inverse root-shift map contracts the real-leaf parameter by `1 / n`.
-/
@[unconditional]
theorem betaSol_realLeaf (n : ℕ+) (t : ℝ) :
    betaSol n (realLeaf t) = realLeaf (t / (n : ℝ)) := by
  ext d
  change Complex.exp (↑(2 * Real.pi * t / ((d * n : ℕ+) : ℝ)) * Complex.I) =
    Complex.exp (↑(2 * Real.pi * (t / (n : ℝ)) / (d : ℝ)) * Complex.I)
  congr 1
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast d.ne_zero
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  push_cast
  field_simp

/--
**Proved:** A real-leaf point `realLeaf t` lies in `ProfiniteFibre` (`val 1 = 1`) if and only if
`t` is an integer.
**Intuition:** The real leaf `ℝ ↪ Σ` meets the profinite fibre `ℤ̂` precisely along the integer
lattice `ℤ`.
-/
@[unconditional]
theorem realLeaf_mem_profiniteFibre_iff (t : ℝ) :
    (realLeaf t).val 1 = 1 ↔ ∃ k : ℤ, (k : ℝ) = t := by
  change Complex.exp (↑(2 * Real.pi * t / (1 : ℝ)) * Complex.I) = 1 ↔ ∃ k : ℤ, (k : ℝ) = t
  rw [div_one]
  exact exp_two_pi_mul_eq_one_iff t

/--
**Proved:** The canonical half-turn deck generator `tauSol` equals `realLeaf (1 / 2)`.
**Intuition:** The prime-2 Möbius half-turn sits at the midpoint `t = 1/2` between adjacent
integers on the real leaf.
-/
@[unconditional]
theorem tauSol_eq_realLeaf_half : tauSol = realLeaf (1 / 2) := by
  ext d
  change Complex.exp (↑(Real.pi / (d : ℝ)) * Complex.I) =
    Complex.exp (↑(2 * Real.pi * (1 / 2) / (d : ℝ)) * Complex.I)
  congr 1
  push_cast
  ring

/-! ## Section 2: Pontryagin Self-Duality of the Real Leaf (`ℝ̂ ≅ ℝ`) -/

/-- The standard unitary character pairing `realChar ξ t = exp(2πi ξ t) ∈ CircleS1`. -/
noncomputable def realChar (ξ t : ℝ) : CircleS1 :=
  ⟨Complex.exp (↑(2 * Real.pi * ξ * t) * Complex.I),
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ξ * t)⟩

/-- Symmetry of the Pontryagin pairing on `ℝ`. -/
@[unconditional]
theorem realChar_symm (ξ t : ℝ) : realChar ξ t = realChar t ξ := by
  ext
  change Complex.exp (↑(2 * Real.pi * ξ * t) * Complex.I) =
    Complex.exp (↑(2 * Real.pi * t * ξ) * Complex.I)
  congr 1
  push_cast
  ring

/-- Additivity of `realChar` in the frequency argument `ξ`. -/
@[unconditional]
theorem realChar_add_left (ξ η t : ℝ) :
    (realChar (ξ + η) t).1 = (realChar ξ t).1 * (realChar η t).1 := by
  change Complex.exp (↑(2 * Real.pi * (ξ + η) * t) * Complex.I) =
    Complex.exp (↑(2 * Real.pi * ξ * t) * Complex.I) *
      Complex.exp (↑(2 * Real.pi * η * t) * Complex.I)
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Additivity of `realChar` in the time argument `t`. -/
@[unconditional]
theorem realChar_add_right (ξ s t : ℝ) :
    (realChar ξ (s + t)).1 = (realChar ξ s).1 * (realChar ξ t).1 := by
  change Complex.exp (↑(2 * Real.pi * ξ * (s + t)) * Complex.I) =
    Complex.exp (↑(2 * Real.pi * ξ * s) * Complex.I) *
      Complex.exp (↑(2 * Real.pi * ξ * t) * Complex.I)
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Every standard character `realChar ξ : ℝ → CircleS1` is continuous. -/
@[unconditional]
theorem realChar_continuous (ξ : ℝ) : Continuous (realChar ξ) := by
  refine Continuous.subtype_mk ?_ _
  refine Complex.continuous_exp.comp ?_
  refine Continuous.mul ?_ continuous_const
  refine Complex.continuous_ofReal.comp ?_
  exact continuous_const.mul continuous_id

/--
**Proved:** The map `realChar : ℝ → (ℝ → CircleS1)` is injective.
**Intuition:** Evaluating a character on the reciprocal cover levels `t = 1 / d` recovers the
embedded real-leaf point `realLeaf ξ`, which determines `ξ` uniquely.
-/
@[unconditional]
theorem realChar_injective : Function.Injective realChar := by
  intro ξ η h
  apply realLeaf_injective
  ext d
  have hd := congrArg (fun f : ℝ → CircleS1 => (f (1 / (d : ℝ))).1) h
  change Complex.exp (↑(2 * Real.pi * ξ * (1 / (d : ℝ))) * Complex.I) =
    Complex.exp (↑(2 * Real.pi * η * (1 / (d : ℝ))) * Complex.I) at hd
  change Complex.exp (↑(2 * Real.pi * ξ / (d : ℝ)) * Complex.I) =
    Complex.exp (↑(2 * Real.pi * η / (d : ℝ)) * Complex.I)
  simpa [mul_one_div, div_eq_mul_inv] using hd

private lemma circle_ne_zero (z : CircleS1) : z.1 ≠ 0 := by
  intro h
  have hn := z.2
  rw [h, norm_zero] at hn
  norm_num at hn

private lemma abs_arg_lt_pi_div_two_of_re_pos (z : ℂ) (hz : 0 < z.re) :
    |Complex.arg z| < Real.pi / 2 := by
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)

private lemma exp_arg_of_circle (z : CircleS1) :
    Complex.exp (↑(Complex.arg z.1) * Complex.I) = z.1 := by
  have h := Complex.norm_mul_exp_arg_mul_I z.1
  rw [z.2, Complex.ofReal_one, one_mul] at h
  exact h

private lemma real_hom_zero (χ : ℝ → CircleS1)
    (hhom : ∀ s t : ℝ, (χ (s + t)).1 = (χ s).1 * (χ t).1) : (χ 0).1 = 1 := by
  have h0 : (χ 0).1 = (χ 0).1 * (χ 0).1 := by simpa using hhom 0 0
  apply mul_left_cancel₀ (circle_ne_zero (χ 0))
  simpa [mul_one] using h0.symm

private lemma real_hom_neg (χ : ℝ → CircleS1)
    (hhom : ∀ s t : ℝ, (χ (s + t)).1 = (χ s).1 * (χ t).1) (t : ℝ) :
    (χ (-t)).1 = (χ t).1⁻¹ := by
  have h : (χ (-t)).1 * (χ t).1 = 1 := by
    rw [← hhom (-t) t, neg_add_cancel, real_hom_zero χ hhom]
  exact eq_inv_of_mul_eq_one_left h

private lemma real_hom_nat_mul (χ : ℝ → CircleS1)
    (hhom : ∀ s t : ℝ, (χ (s + t)).1 = (χ s).1 * (χ t).1) (n : ℕ) (t : ℝ) :
    (χ ((n : ℝ) * t)).1 = (χ t).1 ^ n := by
  induction n with
  | zero => simp [real_hom_zero χ hhom]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, hhom, ih, pow_succ]

private lemma arg_add_eq_of_re_pos {z w u : CircleS1} (hmul : u.1 = z.1 * w.1)
    (hz : 0 < z.1.re) (hw : 0 < w.1.re) (hu : 0 < u.1.re) :
    Complex.arg u.1 = Complex.arg z.1 + Complex.arg w.1 := by
  have hexp : Complex.exp (↑(Complex.arg u.1) * Complex.I) =
      Complex.exp (↑(Complex.arg z.1 + Complex.arg w.1) * Complex.I) := by
    calc
      Complex.exp (↑(Complex.arg u.1) * Complex.I) = u.1 := exp_arg_of_circle u
      _ = z.1 * w.1 := hmul
      _ = Complex.exp (↑(Complex.arg z.1) * Complex.I) *
            Complex.exp (↑(Complex.arg w.1) * Complex.I) := by
          rw [exp_arg_of_circle z, exp_arg_of_circle w]
      _ = Complex.exp (↑(Complex.arg z.1 + Complex.arg w.1) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hdiff : Complex.exp (↑(2 * Real.pi *
      ((Complex.arg u.1 - (Complex.arg z.1 + Complex.arg w.1)) / (2 * Real.pi))) * Complex.I) =
      1 := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hsub : 2 * Real.pi * ((Complex.arg u.1 - (Complex.arg z.1 + Complex.arg w.1)) /
        (2 * Real.pi)) = Complex.arg u.1 - (Complex.arg z.1 + Complex.arg w.1) := by
      field_simp
    rw [hsub]
    have hdiv : Complex.exp (↑(Complex.arg u.1 - (Complex.arg z.1 + Complex.arg w.1)) * Complex.I) =
        Complex.exp (↑(Complex.arg u.1) * Complex.I) /
          Complex.exp (↑(Complex.arg z.1 + Complex.arg w.1) * Complex.I) := by
      rw [← Complex.exp_sub]; congr 1; push_cast; ring
    rw [hdiv, hexp, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := (exp_two_pi_mul_eq_one_iff _).mp hdiff
  have hz_lt : |Complex.arg z.1| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos z.1 hz
  have hw_lt : |Complex.arg w.1| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos w.1 hw
  have hu_lt : |Complex.arg u.1| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos u.1 hu
  have hk_abs : |(k : ℝ)| < 1 := by
    rw [hk, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      div_lt_one (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have htri : |Complex.arg u.1 - (Complex.arg z.1 + Complex.arg w.1)| ≤
        |Complex.arg u.1| + (|Complex.arg z.1| + |Complex.arg w.1|) := by
      calc
        |Complex.arg u.1 - (Complex.arg z.1 + Complex.arg w.1)|
            ≤ |Complex.arg u.1| + |Complex.arg z.1 + Complex.arg w.1| := abs_sub _ _
        _ ≤ |Complex.arg u.1| + (|Complex.arg z.1| + |Complex.arg w.1|) := by
            linarith [abs_add_le (Complex.arg z.1) (Complex.arg w.1)]
    linarith [Real.pi_pos]
  have hk_zero : k = 0 := by
    have hb := abs_lt.mp hk_abs
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hb.1
    have h2 : k < 1 := by exact_mod_cast hb.2
    omega
  rw [hk_zero, Int.cast_zero] at hk
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hzero : Complex.arg u.1 - (Complex.arg z.1 + Complex.arg w.1) = 0 :=
    (div_eq_zero_iff.mp hk.symm).resolve_right h2pi_ne
  linarith

/--
**Proved:** Every continuous group homomorphism `χ : ℝ → CircleS1` equals `realChar ξ` for a
unique `ξ : ℝ`.
**Intuition:** Continuity near `0` keeps `χ` in the right half-plane where `Complex.arg ∘ χ` is
locally additive and continuous, hence linear on dyadic rationals and therefore globally a pure
oscillation `exp(2πi ξ t)`.
-/
@[unconditional]
theorem continuous_hom_real_eq_realChar (χ : ℝ → CircleS1) (hcont : Continuous χ)
    (hhom : ∀ s t : ℝ, (χ (s + t)).1 = (χ s).1 * (χ t).1) :
    ∃! ξ : ℝ, ∀ t : ℝ, χ t = realChar ξ t := by
  have hcont_re : Continuous (fun t : ℝ => (χ t).1.re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp hcont)
  have hre0 : (χ 0).1.re = 1 := by rw [real_hom_zero χ hhom, Complex.one_re]
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (hcont_re.continuousAt (x := 0)) (1 / 2) (by norm_num)
  let δ : ℝ := η / 2
  have hδ_pos : 0 < δ := by positivity
  have hre_pos : ∀ t : ℝ, |t| ≤ δ → 0 < (χ t).1.re := by
    intro t ht
    have hdist : dist t 0 < η := by
      rw [Real.dist_eq, sub_zero]
      dsimp [δ] at ht
      linarith
    have hval := hη hdist
    rw [Real.dist_eq, hre0] at hval
    have hlow := (abs_lt.mp hval).1
    linarith
  let a : ℝ := δ / 2
  have ha_pos : 0 < a := by positivity
  let g : ℝ → ℝ := fun u => Complex.arg (χ (a * u)).1
  have hg_re_pos : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 < (χ (a * u)).1.re := by
    intro u hu0 hu1
    apply hre_pos
    rw [abs_of_nonneg (mul_nonneg ha_pos.le hu0)]
    have : a * u ≤ a := by nlinarith
    dsimp [a] at this ⊢
    linarith
  have hg_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v ≤ 1 → g (u + v) = g u + g v := by
    intro u v hu hv huv
    have hre_u := hg_re_pos u hu (by linarith)
    have hre_v := hg_re_pos v hv (by linarith)
    have hre_uv := hg_re_pos (u + v) (by linarith) huv
    have hmul : (χ (a * (u + v))).1 = (χ (a * u)).1 * (χ (a * v)).1 := by
      rw [mul_add, hhom]
    exact arg_add_eq_of_re_pos hmul hre_u hre_v hre_uv
  have hg_nat_mul : ∀ (j n : ℕ), 0 < n → j ≤ n →
      g ((j : ℝ) / (n : ℝ)) = (j : ℝ) * g (1 / (n : ℝ)) := by
    intro j n hn hj
    induction j with
    | zero =>
      have h0 : g 0 = 0 := by
        change Complex.arg (χ (a * 0)).1 = 0
        rw [mul_zero, real_hom_zero χ hhom, Complex.arg_one]
      simpa using h0
    | succ j ih =>
      have hj_le : j ≤ n := Nat.le_of_succ_le hj
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsplit : ((j + 1 : ℕ) : ℝ) / (n : ℝ) = (j : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
        push_cast; ring
      have hsum_le : (j : ℝ) / (n : ℝ) + 1 / (n : ℝ) ≤ 1 := by
        rw [← hsplit, div_le_one hn_pos]
        exact_mod_cast hj
      rw [hsplit, hg_add _ _ (by positivity) (by positivity) hsum_le, ih hj_le]
      push_cast
      ring
  have hg_rat : ∀ (j n : ℕ), 0 < n → j ≤ n →
      g ((j : ℝ) / (n : ℝ)) = g 1 * ((j : ℝ) / (n : ℝ)) := by
    intro j n hn hj
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have h1 : g 1 = (n : ℝ) * g (1 / (n : ℝ)) := by
      have := hg_nat_mul n n hn (le_refl n)
      rwa [div_self hn_ne] at this
    rw [hg_nat_mul j n hn hj, h1]
    field_simp
  have hg_cont : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ContinuousAt g u := by
    intro u hu0 hu1
    have hslit : (χ (a * u)).1 ∈ Complex.slitPlane := Or.inl (hg_re_pos u hu0 hu1)
    have harg_cont : ContinuousAt Complex.arg (χ (a * u)).1 := Complex.continuousAt_arg hslit
    have hinner_cont : ContinuousAt (fun x : ℝ => (χ (a * x)).1) u :=
      (continuous_subtype_val.comp (hcont.comp (continuous_const.mul continuous_id))).continuousAt
    exact ContinuousAt.comp (g := Complex.arg) (f := fun x : ℝ => (χ (a * x)).1) harg_cont hinner_cont
  have hg_linear : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → g u = g 1 * u := by
    intro u hu0 hu1
    let seq : ℕ → ℝ := fun m => (Nat.floor (u * (2 : ℝ) ^ m) : ℝ) / (2 : ℝ) ^ m
    have hseq_eq : ∀ m : ℕ, g (seq m) = g 1 * seq m := by
      intro m
      have hpow_pos : 0 < 2 ^ m := pow_pos (by norm_num) m
      have hfl_le : Nat.floor (u * (2 : ℝ) ^ m) ≤ 2 ^ m := by
        apply Nat.floor_le_of_le
        have : u * (2 : ℝ) ^ m ≤ 1 * (2 : ℝ) ^ m := by gcongr
        simpa using this
      have := hg_rat (Nat.floor (u * (2 : ℝ) ^ m)) (2 ^ m) hpow_pos hfl_le
      simpa [seq] using this
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds u) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨M, fun m hm => ?_⟩
      rw [Real.dist_eq]
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hle : seq m ≤ u := by
        dsimp [seq]
        rw [div_le_iff₀ h2m_pos]
        exact Nat.floor_le (mul_nonneg hu0 h2m_pos.le)
      have hlt : u - 1 / (2 : ℝ) ^ m < seq m := by
        dsimp [seq]
        rw [lt_div_iff₀ h2m_pos, sub_mul, one_div_mul_cancel (ne_of_gt h2m_pos)]
        exact Nat.sub_one_lt_floor (u * (2 : ℝ) ^ m)
      have hpow_le : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ M :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      have hinv : 1 / (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
        rw [one_div_pow]
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hlim1 : Filter.Tendsto (fun m => g (seq m)) Filter.atTop (nhds (g u)) :=
      (hg_cont u hu0 hu1).tendsto.comp hseq_tendsto
    have hlim2 : Filter.Tendsto (fun m => g 1 * seq m) Filter.atTop (nhds (g 1 * u)) :=
      ((continuous_const.mul continuous_id).continuousAt.tendsto).comp hseq_tendsto
    have hfun_eq : (fun m => g (seq m)) = (fun m => g 1 * seq m) := funext hseq_eq
    rw [hfun_eq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  let c : ℝ := g 1 / a
  let ξ : ℝ := c / (2 * Real.pi)
  have hnonneg : ∀ t : ℝ, 0 ≤ t → χ t = realChar ξ t := by
    intro t ht
    let N : ℕ := Nat.ceil (t / a) + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hu0 : 0 ≤ t / ((N : ℝ) * a) := by positivity
    have hu1 : t / ((N : ℝ) * a) ≤ 1 := by
      rw [div_le_one (mul_pos hN_pos ha_pos)]
      have hceil : t / a ≤ (Nat.ceil (t / a) : ℝ) := Nat.le_ceil (t / a)
      have hN_ge : t / a ≤ (N : ℝ) := by
        change t / a ≤ ((Nat.ceil (t / a) + 1 : ℕ) : ℝ)
        push_cast
        linarith
      exact (div_le_iff₀ ha_pos).mp hN_ge
    have harg_eq : Complex.arg (χ (t / (N : ℝ))).1 = c * (t / (N : ℝ)) := by
      have ha_eq : a * (t / ((N : ℝ) * a)) = t / (N : ℝ) := by
        have ha_ne : a ≠ 0 := ne_of_gt ha_pos
        field_simp
      have hlin := hg_linear (t / ((N : ℝ) * a)) hu0 hu1
      change Complex.arg (χ (a * (t / ((N : ℝ) * a)))).1 = g 1 * (t / ((N : ℝ) * a)) at hlin
      rw [ha_eq] at hlin
      rw [hlin]
      dsimp [c]
      field_simp
    ext
    change (χ t).1 = Complex.exp (↑(2 * Real.pi * ξ * t) * Complex.I)
    have ht_eq : (N : ℝ) * (t / (N : ℝ)) = t := by field_simp
    calc
      (χ t).1 = (χ ((N : ℝ) * (t / (N : ℝ)))).1 := by rw [ht_eq]
      _ = (χ (t / (N : ℝ))).1 ^ N := real_hom_nat_mul χ hhom N (t / (N : ℝ))
      _ = Complex.exp (↑(Complex.arg (χ (t / (N : ℝ))).1) * Complex.I) ^ N := by
          rw [exp_arg_of_circle (χ (t / (N : ℝ)))]
      _ = Complex.exp (↑(c * (t / (N : ℝ))) * Complex.I) ^ N := by rw [harg_eq]
      _ = Complex.exp ((N : ℂ) * (↑(c * (t / (N : ℝ))) * Complex.I)) := by
          rw [← Complex.exp_nat_mul]
      _ = Complex.exp (↑(2 * Real.pi * ξ * t) * Complex.I) := by
          congr 1
          have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
            exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          have hNC_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_ne
          dsimp [ξ]
          push_cast
          field_simp
  have hall : ∀ t : ℝ, χ t = realChar ξ t := by
    intro t
    by_cases ht : 0 ≤ t
    · exact hnonneg t ht
    · have hnt : 0 ≤ -t := by linarith
      ext
      have hpos := congrArg Subtype.val (hnonneg (-t) hnt)
      change (χ (-t)).1 = Complex.exp (↑(2 * Real.pi * ξ * (-t)) * Complex.I) at hpos
      rw [real_hom_neg χ hhom t] at hpos
      have hinv : (χ t).1 = (Complex.exp (↑(2 * Real.pi * ξ * (-t)) * Complex.I))⁻¹ := by
        rw [← hpos, inv_inv]
      change (χ t).1 = Complex.exp (↑(2 * Real.pi * ξ * t) * Complex.I)
      rw [hinv, ← Complex.exp_neg]
      congr 1
      push_cast
      ring
  refine ⟨ξ, hall, fun ξ' hξ' => ?_⟩
  apply realChar_injective
  funext t
  rw [← hξ' t, hall t]

/-! ## Section 3: Uniqueness of the `p = 2` Linked-Boundary Obstruction -/

private lemma suspDeck_iter_fst (τ : SolenoidHistory) (k : ℕ) (q : ℝ × SolenoidHistory) :
    ((suspDeck τ)^[k] q).1 = (-1 : ℝ) ^ k * q.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change -((suspDeck τ)^[k] q).1 = (-1 : ℝ) ^ (k + 1) * q.1
    rw [ih, pow_succ]
    ring

/--
**Proved:** For every prime `p : ℕ` (`pNat := ⟨p, hp.pos⟩`), every `τ : SolenoidHistory`, and
every nonpolar suspension point `q : ℝ × SolenoidHistory` (`q.1 ≠ 0`),
`suspAct pNat (suspDeck τ (suspActInv pNat q)) = (suspDeck τ)^[p] q` holds if and only if
`p ≠ 2`.
**Intuition:** Every odd prime commutes cleanly with the linked radial deck twist, whereas `p = 2`
is the unique prime whose twist leaves a pole-swapping radial defect off the equator.
-/
@[unconditional]
theorem prime_linked_boundary_defect_iff (p : ℕ) (hp : p.Prime)
    (τ : SolenoidHistory) (q : ℝ × SolenoidHistory) (hq : q.1 ≠ 0) :
    let pNat : ℕ+ := ⟨p, hp.pos⟩
    suspAct pNat (suspDeck τ (suspActInv pNat q)) = (suspDeck τ)^[p] q ↔ p ≠ 2 := by
  let pNat : ℕ+ := ⟨p, hp.pos⟩
  have h := spherical_solenoid_twist_defect τ pNat q
  constructor
  · intro heq hp2
    subst hp2
    have heven : Even ((pNat : ℕ+) : ℕ) := ⟨1, rfl⟩
    have hflip := h.2.2.2.1 heven
    rw [hflip] at heq
    have hfst := congrArg Prod.fst heq
    change -(((suspDeck τ)^[2] q).1) = ((suspDeck τ)^[2] q).1 at hfst
    rw [suspDeck_iter_fst] at hfst
    simp only [neg_one_sq, one_mul] at hfst
    exact hq (by linarith)
  · intro hne
    have hmod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hne
    have hodd : Odd ((pNat : ℕ+) : ℕ) := Nat.odd_iff.mpr hmod
    exact h.2.2.1 hodd

/-- Negative control: unlinked boundary deck action `𝒯_unlinked(r, x) = (r, τ * x)` with no radial
flip between the two poles at `∞`. -/
noncomputable def unlinkedDeck (τ : SolenoidHistory) (q : ℝ × SolenoidHistory) :
    ℝ × SolenoidHistory :=
  (q.1, τ * q.2)

private lemma unlinkedDeck_iter (τ : SolenoidHistory) (k : ℕ) (q : ℝ × SolenoidHistory) :
    (unlinkedDeck τ)^[k] q = (q.1,
      { val := fun d => τ.val d ^ k * q.2.val d
        norm_eq := fun d => by
          rw [norm_mul, norm_pow, τ.norm_eq d, one_pow, one_mul, q.2.norm_eq d]
        compat := fun d e => by
          rw [mul_pow, ← pow_mul, mul_comm k (e : ℕ), pow_mul, τ.compat d e, q.2.compat d e] }) := by
  induction k with
  | zero =>
    ext <;> simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext
    · rfl
    · change τ.val _ * (τ.val _ ^ k * q.2.val _) = τ.val _ ^ (k + 1) * q.2.val _
      rw [pow_succ]
      ring

/--
**Proved:** For every `n : ℕ+` (including `n = 2`), every `τ : SolenoidHistory`, and every
`q : ℝ × SolenoidHistory`, `suspAct n (unlinkedDeck τ (suspActInv n q)) = (unlinkedDeck τ)^[n] q`.
**Intuition:** When the radial boundaries at `∞` are unlinked, the twist defect vanishes for all
degrees including `p = 2`, showing the obstruction arises specifically from the linked radial flip.
-/
@[unconditional]
theorem prime_unlinked_boundary_no_defect (n : ℕ+) (τ : SolenoidHistory)
    (q : ℝ × SolenoidHistory) :
    suspAct n (unlinkedDeck τ (suspActInv n q)) = (unlinkedDeck τ)^[n] q := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  rw [unlinkedDeck_iter]
  ext
  · dsimp [suspAct, unlinkedDeck, suspActInv]
    field_simp
  · change (τ.val _ * q.2.val (_ * n)) ^ (n : ℕ) = τ.val _ ^ (n : ℕ) * q.2.val _
    rw [mul_pow, q.2.compat _ n]

/-! ## Headline Bundled Theorem -/

/--
**Proved:** Unconditionally bundles the real-leaf embedding and its integer intersection with
`ProfiniteFibre`, Pontryagin self-duality of `ℝ`, the uniqueness of the `p = 2` linked-boundary
obstruction among all primes, and the defect-free unlinked negative control.
**Intuition:** Summarizes how the real leaf, its Fourier dual, and the linked half-turn single out
`p = 2` while separating this genuine geometric link from unlinked boundaries.
-/
@[unconditional]
theorem real_leaf_duality_and_prime2_link_headline :
    Function.Injective realLeaf ∧
    (∀ t : ℝ, (realLeaf t).val 1 = 1 ↔ ∃ k : ℤ, (k : ℝ) = t) ∧
    (tauSol = realLeaf (1 / 2)) ∧
    Function.Injective realChar ∧
    (∀ (χ : ℝ → CircleS1), Continuous χ →
      (∀ s t : ℝ, (χ (s + t)).1 = (χ s).1 * (χ t).1) →
      ∃! ξ : ℝ, ∀ t : ℝ, χ t = realChar ξ t) ∧
    (∀ (p : ℕ) (hp : p.Prime) (τ : SolenoidHistory) (q : ℝ × SolenoidHistory),
      q.1 ≠ 0 →
      let pNat : ℕ+ := ⟨p, hp.pos⟩
      suspAct pNat (suspDeck τ (suspActInv pNat q)) = (suspDeck τ)^[p] q ↔ p ≠ 2) ∧
    (∀ (n : ℕ+) (τ : SolenoidHistory) (q : ℝ × SolenoidHistory),
      suspAct n (unlinkedDeck τ (suspActInv n q)) = (unlinkedDeck τ)^[n] q) :=
  ⟨realLeaf_injective,
   realLeaf_mem_profiniteFibre_iff,
   tauSol_eq_realLeaf_half,
   realChar_injective,
   continuous_hom_real_eq_realChar,
   prime_linked_boundary_defect_iff,
   prime_unlinked_boundary_no_defect⟩

end UniversalRelativityCert.FoundingObject.RealLeafDualityAndPrime2Link
