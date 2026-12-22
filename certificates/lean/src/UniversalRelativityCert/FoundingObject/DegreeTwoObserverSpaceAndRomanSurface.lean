import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.FoundingObject.ComplexBallAndCircleFamily

/-!
# Degree-Two Observer Space, `PGL₂(ℂ)` Centraliser & Steiner's Roman Surface `ℝP²`

**Proved:** Unconditional (`𝒱 = ∅`) formalization of the log-radial linearisation `x ↦ n x`,
full phase-and-scale locking of commuting scaled power towers by degree `2`, the exact
`PGL₂(ℂ)` centraliser `μ_{n-1} ⋊ C₂` collapsing to `C₂` at `n = 2`, the pole-pair base
`ℂP² \ 𝒞 = PGL₂(ℂ) / (ℂˣ ⋊ C₂)`, and its compact core `SU(2) → SO(3)`, Steiner's Roman
surface / nematic `Q`-tensor embedding of `ℝP²`, and the `UT(ℝP²) ≅ SO(3) / C₂` identification:
1. **Log-radial linearisation & degree-2 tower locking:** for `c ≠ 0` and `n ≥ 2`, proves
   `logRadialCoord c n (‖c‖ * R^n) = n * logRadialCoord c n R` with the Julia circle at `x = 0`;
   shows `F_{b,2}` commuting with `F_{c,n}` forces `c = b^(n-1)`, isolating the unique nonzero
   fixed point `z_* = b⁻¹` in which `F_n` becomes `w ↦ w^n` covariantly under `ℂˣ` dilation and
   inversion `z ↦ z⁻¹`; contrasts with `m ≥ 3`, proving at least two distinct nonzero fixed
   points and `μ_{m-1}` phase ambiguity (concrete `m = 3, n = 5` witness `±z⁵`).
2. **Exact `PGL₂(ℂ)` centraliser of `w ↦ w^n`:** proves `projEq_iff_smul` and classifies all
   `g ∈ GL₂(ℂ)` commuting projectively with `powHom n` (`n ≥ 2`) as `d • !![λ, 0; 0, 1]` or
   `c • !![0, λ; 1, 0]` with `λ^(n-1) = 1`; at `n = 2`, this collapses to `C₂ = {id, 1/w}` with
   exact `SL₂(ℂ)`/`SU(2)` 4-fold lift `ℤ/4ℤ = {±1, ±iσ₁}`.
3. **Pole-pair base & twisted `ℂˣ`-fibre:** proves `symCongAct g S = g S gᵀ` preserves symmetry
   and scales `det` by `(det g)²`, has stabiliser `ℂˣ ⋊ C₂` at `poleSwapJ` (containing the `n = 2`
   centraliser `C₂`), and flips `log ‖λ‖ ↦ -log ‖λ‖` under pole swap.
4. **Compact core `SU(2) → SO(3)`, Roman surface `ℝP²` & `UT(ℝP²)`:** constructs the double
   cover `su2ToSO3` mapping `iσ₁` to `rotXPi = diag(1, -1, -1)`, proves `nematicQ` embeds `ℝP²`
   faithfully into traceless symmetric `3 × 3` matrices equivariantly under `O(3)` with
   `O(2)`-type axis stabiliser, proves `romanMap` satisfies the Roman quartic
   `x²y² + y²z² + z²x² - xyz = 0` with explicit triple-point and double-line witnesses separated
   by `nematicQ`, and conjugates `R · rotXPi` to the antipodal differential `R · rotYPi` on
   `UT(S²) = SO(3)`.

**Intuition:** Every observer carries a conjugate degree-`2` return defining their own pole pair
(infinity/origin) and unique repelling unit on their Julia circle; the space of all such
observer frames is `PGL₂(ℂ)/C₂`, a twisted `ℂˣ`-bundle over the pole-pair base retracting onto
Steiner's Roman surface `ℝP²` (equivalently the nematic `Q`-tensor) with compact core
`UT(ℝP²) ≅ SO(3)/C₂ ≅ L(4, 1)`.

* **Scope:** Treats `PGL₂(ℂ)`-conjugates of rational power towers, `2 × 2` complex
  matrices, and `3 × 3` real symmetric tensors.
* **Verification status:** All theorems are unconditional (`𝒱 = ∅`) from `[propext,
  Classical.choice, Quot.sound]`. The observer frame is a parameter.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface

open Matrix
open UniversalRelativityCert.FoundingObject.ComplexBallAndCircleFamily
open scoped Matrix

/-! ## Section 1: Log-Radial Linearisation & Degree-2 Full Tower Locking -/

/-- Relative logarithmic radial coordinate `x = log (R / R_*)` centred at the Julia circle. -/
noncomputable def logRadialCoord (c : ℂ) (n : ℕ) (R : ℝ) : ℝ :=
  Real.log (R / juliaRadius c n)

/-- **Proved:** In the relative logarithmic coordinate `x = log (R / R_*)`, the radial map
`R ↦ ‖c‖ R^n` (`c ≠ 0`, `n ≥ 2`) linearises identically to `x ↦ n x`, with the Julia circle at
`x = 0`, contracting `x < 0` toward `−∞` and expanding `x > 0` toward `+∞`.
**Intuition:** Places the additive real leaf `x ↦ n x` and the multiplicative circle cover
`θ ↦ n θ + arg c` on the two polar coordinates of the same non-invertible complex return. -/
@[unconditional]
theorem logRadial_linear_and_trichotomy {c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    {R : ℝ} (hR : 0 < R) :
    logRadialCoord c n (‖c‖ * R ^ n) = (n : ℝ) * logRadialCoord c n R ∧
    (∀ z : ℂ, z ≠ 0 →
      logRadialCoord c n ‖scaledPow c n z‖ = (n : ℝ) * logRadialCoord c n ‖z‖) ∧
    (logRadialCoord c n R = 0 ↔ R = juliaRadius c n) ∧
    (logRadialCoord c n R < 0 ↔ R < juliaRadius c n) ∧
    (0 < logRadialCoord c n R ↔ juliaRadius c n < R) ∧
    (R < juliaRadius c n → logRadialCoord c n (‖c‖ * R ^ n) < logRadialCoord c n R) ∧
    (juliaRadius c n < R → logRadialCoord c n R < logRadialCoord c n (‖c‖ * R ^ n)) := by
  have ⟨hRs_pos, hfix, _, hlt, hgt, _, _⟩ := spontaneous_julia_circle hc hn
  have hRs_ne : juliaRadius c n ≠ 0 := ne_of_gt hRs_pos
  have hlin : ∀ r : ℝ, 0 < r →
      logRadialCoord c n (‖c‖ * r ^ n) = (n : ℝ) * logRadialCoord c n r := by
    intro r hr
    unfold logRadialCoord
    have hratio : ‖c‖ * r ^ n / juliaRadius c n = (r / juliaRadius c n) ^ n := by
      rw [div_pow, eq_div_iff (pow_ne_zero n hRs_ne)]
      calc ‖c‖ * r ^ n / juliaRadius c n * juliaRadius c n ^ n
          = (‖c‖ * juliaRadius c n ^ n) * r ^ n / juliaRadius c n := by ring
        _ = juliaRadius c n * r ^ n / juliaRadius c n := by rw [hfix]
        _ = r ^ n := by field_simp [hRs_ne]
    rw [hratio, Real.log_pow]
  have hq_pos : 0 < R / juliaRadius c n := div_pos hR hRs_pos
  have hzero : logRadialCoord c n R = 0 ↔ R = juliaRadius c n := by
    unfold logRadialCoord
    rw [Real.log_eq_zero]
    constructor
    · rintro (h | h | h)
      · linarith
      · exact (div_eq_one_iff_eq hRs_ne).mp h
      · linarith
    · intro h; right; left; exact (div_eq_one_iff_eq hRs_ne).mpr h
  have hneg : logRadialCoord c n R < 0 ↔ R < juliaRadius c n := by
    unfold logRadialCoord
    rw [Real.log_neg_iff hq_pos, div_lt_one hRs_pos]
  have hpos : 0 < logRadialCoord c n R ↔ juliaRadius c n < R := by
    unfold logRadialCoord
    rw [Real.log_pos_iff hq_pos.le, one_lt_div hRs_pos]
  refine ⟨hlin R hR, ?_, hzero, hneg, hpos, ?_, ?_⟩
  · intro z hz
    have hnorm : ‖scaledPow c n z‖ = ‖c‖ * ‖z‖ ^ n := by
      unfold scaledPow; rw [norm_mul, norm_pow]
    rw [hnorm]
    exact hlin ‖z‖ (norm_pos_iff.mpr hz)
  · intro hRlt
    unfold logRadialCoord
    have h1 : 0 < ‖c‖ * R ^ n := mul_pos (norm_pos_iff.mpr hc) (pow_pos hR n)
    exact Real.log_lt_log (div_pos h1 hRs_pos) ((div_lt_div_iff_of_pos_right hRs_pos).mpr (hlt R hR hRlt))
  · intro hRgt
    unfold logRadialCoord
    exact Real.log_lt_log hq_pos ((div_lt_div_iff_of_pos_right hRs_pos).mpr (hgt R hRgt))

/-- **Proved:** A scaled power map `scaledPow c n` (`b, c ≠ 0`, `n ≥ 1`) commutes with the
degree-`2` return `scaledPow b 2` iff `c = b^(n-1)`. This uniquely selects the nonzero fixed
point `z_* = b⁻¹` (with Julia radius `‖b⁻¹‖` for `n ≥ 2`), normalises every `F_n` to `w ↦ w^n`
in `w = b z`, and transforms covariantly under complex dilation and pole inversion `z ↦ z⁻¹`.
**Intuition:** Retaining degree `2` locks both magnitude and phase across every degree at once,
so a compatible return family generates its own relative origin `z_*` with no external ruler. -/
@[unconditional]
theorem degree_two_locks_tower_and_relative_coord {b c : ℂ} (hb : b ≠ 0) (hc : c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ((∀ z : ℂ, scaledPow b 2 (scaledPow c n z) = scaledPow c n (scaledPow b 2 z)) ↔
      c = b ^ (n - 1)) ∧
    (∀ z : ℂ, z ≠ 0 → (scaledPow b 2 z = z ↔ z = b⁻¹)) ∧
    scaledPow (b ^ (n - 1)) n b⁻¹ = b⁻¹ ∧
    (2 ≤ n → juliaRadius (b ^ (n - 1)) n = ‖b⁻¹‖) ∧
    (∀ z : ℂ, b * scaledPow (b ^ (n - 1)) n z = (b * z) ^ n) ∧
    (∀ w : ℂ, scaledPow (b ^ (n - 1)) n (b⁻¹ * w) = b⁻¹ * w ^ n) ∧
    (∀ (lam : ℂ), lam ≠ 0 → ∀ z : ℂ,
      lam * scaledPow (b ^ (n - 1)) n (lam⁻¹ * z) =
        scaledPow ((b * lam⁻¹) ^ (n - 1)) n z) ∧
    (∀ z : ℂ, (scaledPow (b ^ (n - 1)) n z⁻¹)⁻¹ = scaledPow ((b⁻¹) ^ (n - 1)) n z) := by
  have hn_split : n = (n - 1) + 1 := by omega
  have hb_pow_succ : b ^ n = b ^ (n - 1) * b := by conv_lhs => rw [hn_split, pow_succ]
  have hcomm_iff :
      (∀ z : ℂ, scaledPow b 2 (scaledPow c n z) = scaledPow c n (scaledPow b 2 z)) ↔
        c = b ^ (n - 1) := by
    constructor
    · intro hcomm
      have h1 : b * c ^ 2 = c * b ^ n := by simpa [scaledPow] using hcomm 1
      have hbc : b * c ≠ 0 := mul_ne_zero hb hc
      have h2 : (b * c) * c = (b * c) * b ^ (n - 1) := by
        calc (b * c) * c = b * c ^ 2 := by ring
          _ = c * b ^ n := h1
          _ = c * (b ^ (n - 1) * b) := by rw [hb_pow_succ]
          _ = (b * c) * b ^ (n - 1) := by ring
      exact mul_left_cancel₀ hbc h2
    · rintro rfl z
      unfold scaledPow
      rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul, show n * 2 = 2 * n by ring,
        hb_pow_succ]
      ring
  have hfix2 : ∀ z : ℂ, z ≠ 0 → (scaledPow b 2 z = z ↔ z = b⁻¹) := by
    intro z hz
    unfold scaledPow
    constructor
    · intro h
      have h1 : z * (b * z) = z * 1 := by
        calc z * (b * z) = b * z ^ 2 := by ring
          _ = z := h
          _ = z * 1 := by ring
      have hbz : b * z = 1 := mul_left_cancel₀ hz h1
      exact (eq_inv_of_mul_eq_one_right hbz)
    · rintro rfl
      field_simp [hb]
  have hfix_n : scaledPow (b ^ (n - 1)) n b⁻¹ = b⁻¹ := by
    unfold scaledPow
    rw [inv_pow, hb_pow_succ]
    have hpow_ne : b ^ (n - 1) ≠ 0 := pow_ne_zero _ hb
    field_simp [hb, hpow_ne]
  have hrad : 2 ≤ n → juliaRadius (b ^ (n - 1)) n = ‖b⁻¹‖ := by
    intro hn2
    have hcn_ne : b ^ (n - 1) ≠ 0 := pow_ne_zero _ hb
    have huniq := (spontaneous_julia_circle hcn_ne hn2).2.2.1
    have hnorm_fix : ‖b ^ (n - 1)‖ * ‖b⁻¹‖ ^ n = ‖b⁻¹‖ := by
      have := congrArg (fun z : ℂ => ‖z‖) hfix_n
      simpa [scaledPow, norm_mul, norm_pow] using this
    exact ((huniq ‖b⁻¹‖ (norm_pos_iff.mpr (inv_ne_zero hb))).mp hnorm_fix).symm
  have hrel1 : ∀ z : ℂ, b * scaledPow (b ^ (n - 1)) n z = (b * z) ^ n := by
    intro z; unfold scaledPow; rw [mul_pow, hb_pow_succ]; ring
  have hrel2 : ∀ w : ℂ, scaledPow (b ^ (n - 1)) n (b⁻¹ * w) = b⁻¹ * w ^ n := by
    intro w; unfold scaledPow; rw [mul_pow, inv_pow, hb_pow_succ]
    have hpow_ne : b ^ (n - 1) ≠ 0 := pow_ne_zero _ hb
    field_simp [hb, hpow_ne]
  have hdil : ∀ (lam : ℂ), lam ≠ 0 → ∀ z : ℂ,
      lam * scaledPow (b ^ (n - 1)) n (lam⁻¹ * z) =
        scaledPow ((b * lam⁻¹) ^ (n - 1)) n z := by
    intro lam hlam z
    unfold scaledPow
    have hlpow : lam ^ n = lam ^ (n - 1) * lam := by conv_lhs => rw [hn_split, pow_succ]
    have hlp_ne : lam ^ (n - 1) ≠ 0 := pow_ne_zero _ hlam
    calc lam * (b ^ (n - 1) * (lam⁻¹ * z) ^ n)
        = b ^ (n - 1) * (lam * (lam⁻¹) ^ n) * z ^ n := by rw [mul_pow]; ring
      _ = b ^ (n - 1) * (lam⁻¹) ^ (n - 1) * z ^ n := by
          congr 2; rw [inv_pow, inv_pow, hlpow]; field_simp [hlam, hlp_ne]
      _ = (b * lam⁻¹) ^ (n - 1) * z ^ n := by rw [mul_pow]
  have hinv : ∀ z : ℂ, (scaledPow (b ^ (n - 1)) n z⁻¹)⁻¹ = scaledPow ((b⁻¹) ^ (n - 1)) n z := by
    intro z
    unfold scaledPow
    rw [inv_pow, mul_inv, inv_inv, inv_pow]
  exact ⟨hcomm_iff, hfix2, hfix_n, hrad, hrel1, hrel2, hdil, hinv⟩

/-- **Proved:** Contrasts `m ≥ 3` against `m = 2`: every `scaledPow c n` (`c ≠ 0`, `n ≥ 3`) has
at least two distinct nonzero fixed points; commutation with `scaledPow c₁ m` (`m ≥ 3`) is
invariant under multiplying `c₂` by any `ζ ∈ μ_{m-1}` (witnessed at `m = 3, n = 5` by `z⁵` and
`-z⁵`, which both share `R_* = 1` while `-z⁵` fails to commute with `z²`); and two degree-`2`
maps commute iff they coincide (`b₁ = b₂`).
**Intuition:** Only at degree `2` does `m - 1 = 1` erase the `μ_{m-1}` phase ambiguity and
single out one unique nonzero fixed point by itself. -/
@[unconditional]
theorem degree_ge_three_phase_ambiguity_and_fixed_points :
    (∀ (c : ℂ), c ≠ 0 → ∀ n : ℕ, 3 ≤ n →
      ∃ z₁ z₂ : ℂ, z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ z₁ ≠ z₂ ∧
        scaledPow c n z₁ = z₁ ∧ scaledPow c n z₂ = z₂) ∧
    (∀ (c₁ c₂ ζ : ℂ), c₁ ≠ 0 → c₂ ≠ 0 → ∀ (m n : ℕ), 3 ≤ m → 2 ≤ n →
      ζ ^ (m - 1) = 1 →
      (∀ z : ℂ, scaledPow c₁ m (scaledPow c₂ n z) = scaledPow c₂ n (scaledPow c₁ m z)) →
      (∀ z : ℂ,
        scaledPow c₁ m (scaledPow (ζ * c₂) n z) = scaledPow (ζ * c₂) n (scaledPow c₁ m z))) ∧
    ((∀ z : ℂ, scaledPow 1 3 (scaledPow 1 5 z) = scaledPow 1 5 (scaledPow 1 3 z)) ∧
     (∀ z : ℂ, scaledPow 1 3 (scaledPow (-1) 5 z) = scaledPow (-1) 5 (scaledPow 1 3 z)) ∧
     juliaRadius 1 5 = 1 ∧ juliaRadius (-1) 5 = 1 ∧
     scaledPow (-1) 5 1 = -1 ∧
     ¬ (∀ z : ℂ, scaledPow 1 2 (scaledPow (-1) 5 z) = scaledPow (-1) 5 (scaledPow 1 2 z))) ∧
    (∀ b₁ b₂ : ℂ, b₁ ≠ 0 → b₂ ≠ 0 →
      ((∀ z : ℂ, scaledPow b₁ 2 (scaledPow b₂ 2 z) = scaledPow b₂ 2 (scaledPow b₁ 2 z)) ↔
        b₁ = b₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc n hn
    have hn2 : 2 ≤ n := by omega
    have hRs_pos : 0 < juliaRadius c n := (spontaneous_julia_circle hc hn2).1
    have hfixR : ‖c‖ * juliaRadius c n ^ n = juliaRadius c n := (spontaneous_julia_circle hc hn2).2.1
    have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hm_ne_c : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_split : n = (n - 1) + 1 := by omega
    have hpow_r : juliaRadius c n ^ (n - 1) * juliaRadius c n = juliaRadius c n ^ n := by
      rw [← pow_succ]; congr 1; omega
    have hnorm_pow : ‖c‖ * juliaRadius c n ^ (n - 1) = 1 := by
      have h1 : (‖c‖ * juliaRadius c n ^ (n - 1)) * juliaRadius c n = 1 * juliaRadius c n := by
        calc (‖c‖ * juliaRadius c n ^ (n - 1)) * juliaRadius c n
            = ‖c‖ * (juliaRadius c n ^ (n - 1) * juliaRadius c n) := by ring
          _ = ‖c‖ * juliaRadius c n ^ n := by rw [hpow_r]
          _ = juliaRadius c n := hfixR
          _ = 1 * juliaRadius c n := by ring
      exact mul_right_cancel₀ (ne_of_gt hRs_pos) h1
    let φ : ℝ := -(Complex.arg c / ((n - 1 : ℕ) : ℝ))
    let z₁ : ℂ := (juliaRadius c n : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
    let θ : ℝ := 2 * Real.pi / ((n - 1 : ℕ) : ℝ)
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let z₂ : ℂ := z₁ * ζ
    have hz₁_ne : z₁ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hRs_pos)) (Complex.exp_ne_zero _)
    have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
    have hζ_pow : ζ ^ (n - 1) = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : ((n - 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
        dsimp only [θ]; push_cast; field_simp [hm_ne_c]
      rw [harg, Complex.exp_two_pi_mul_I]
    have hz₁_pow : c * z₁ ^ (n - 1) = 1 := by
      have hc_polar : (‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I) = c :=
        Complex.norm_mul_exp_arg_mul_I c
      calc c * z₁ ^ (n - 1)
          = ((‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I)) *
              ((juliaRadius c n : ℂ) ^ (n - 1) * Complex.exp ((φ : ℂ) * Complex.I) ^ (n - 1)) := by
              rw [hc_polar]; dsimp only [z₁]; rw [mul_pow]
        _ = ((‖c‖ * juliaRadius c n ^ (n - 1) : ℝ) : ℂ) *
              (Complex.exp ((Complex.arg c : ℂ) * Complex.I) *
                Complex.exp (((n - 1 : ℕ) : ℂ) * ((φ : ℂ) * Complex.I))) := by
              rw [← Complex.exp_nat_mul]; push_cast; ring
        _ = 1 * Complex.exp 0 := by
              rw [hnorm_pow, Complex.ofReal_one, ← Complex.exp_add]
              congr 2; dsimp only [φ]; push_cast; field_simp [hm_ne_c]; ring
        _ = 1 := by simp
    have hfix1 : scaledPow c n z₁ = z₁ := by
      unfold scaledPow
      conv_lhs => rw [hn_split, pow_succ]
      rw [← mul_assoc, hz₁_pow, one_mul]
    have hfix2 : scaledPow c n z₂ = z₂ := by
      unfold scaledPow
      conv_lhs => rw [hn_split, pow_succ]
      dsimp only [z₂]
      rw [mul_pow]
      calc c * (z₁ ^ (n - 1) * ζ ^ (n - 1) * (z₁ * ζ))
          = (c * z₁ ^ (n - 1)) * ζ ^ (n - 1) * (z₁ * ζ) := by ring
        _ = 1 * 1 * (z₁ * ζ) := by rw [hz₁_pow, hζ_pow]
        _ = z₁ * ζ := by ring
    have hθ_pos : 0 < θ := div_pos (by positivity) hm_pos
    have hθ_le : θ ≤ Real.pi := by
      dsimp only [θ]
      rw [div_le_iff₀ hm_pos]
      have hm2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
      nlinarith [Real.pi_pos]
    have hζ_ne_one : ζ ≠ 1 := by
      intro h1
      have hre := congrArg Complex.re h1
      dsimp only [ζ] at hre
      rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
      have hcos_lt : Real.cos θ < 1 := by
        calc Real.cos θ < Real.cos 0 :=
              Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_le⟩ hθ_pos
          _ = 1 := Real.cos_zero
      linarith
    have hne : z₁ ≠ z₂ := by
      intro heq
      have h1 : z₁ * 1 = z₁ * ζ := by dsimp only [z₂] at heq; simpa using heq
      exact hζ_ne_one (mul_left_cancel₀ hz₁_ne h1).symm
    exact ⟨z₁, z₂, hz₁_ne, mul_ne_zero hz₁_ne hζ_ne, hne, hfix1, hfix2⟩
  · intro c₁ c₂ ζ hc₁ hc₂ m n hm hn hζ hcomm z
    have heq := (commuting_covers_share_julia_radius hc₁ hc₂ (by omega) hn hcomm).1
    have hζ_pow : ζ ^ m = ζ := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      rw [hζ, one_mul]
    unfold scaledPow
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, show n * m = m * n by ring]
    calc c₁ * (ζ ^ m * c₂ ^ m * z ^ (m * n))
        = (c₁ * c₂ ^ m) * ζ ^ m * z ^ (m * n) := by ring
      _ = (c₂ * c₁ ^ n) * ζ * z ^ (m * n) := by rw [heq, hζ_pow]
      _ = ζ * c₂ * (c₁ ^ n * z ^ (m * n)) := by ring
  · refine ⟨fun z => by simp [scaledPow]; ring,
      fun z => by simp [scaledPow]; ring,
      by simp [juliaRadius],
      by simp [juliaRadius],
      by simp [scaledPow],
      fun h => by
        have h1 := h 1
        simp [scaledPow] at h1
        norm_num at h1⟩
  · intro b₁ b₂ hb₁ hb₂
    have h := (degree_two_locks_tower_and_relative_coord hb₁ hb₂ (by omega : 1 ≤ 2)).1
    simpa [pow_one, eq_comm] using h

/-! ## Section 2: Exact `PGL₂(ℂ)` Centraliser of `w ↦ w^n` & Collapse to `C₂` at `n = 2` -/

/-- Homogeneous degree-`n` power map `[x₀ : x₁] ↦ [x₀^n : x₁^n]` on `ℂP¹`. -/
def powHom (n : ℕ) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![x 0 ^ n, x 1 ^ n]

/-- Projective commutation relation `g ∘ (·)^n = (·)^n ∘ g` on `ℂP¹`. -/
def projCommutesWithPow (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ x : Fin 2 → ℂ,
    (g.mulVec (powHom n x) 0) * (powHom n (g.mulVec x) 1) =
    (g.mulVec (powHom n x) 1) * (powHom n (g.mulVec x) 0)

/-- Pole-swap involution matrix `!![0, 1; 1, 0]` implementing `w ↦ 1/w` on `ℂP¹`. -/
def poleSwapJ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Unitary lift `i σ₁ = !![0, i; i, 0] ∈ SU(2)` of the pole swap `w ↦ 1/w`. -/
def iSigma1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I; Complex.I, 0]

/-- **Proved:** Two homogeneous vectors `u, v` (`v ≠ 0`) satisfy the projective cross-product
equation `u₀ v₁ = u₁ v₀` iff `u` is a scalar multiple of `v`.
**Intuition:** Confirms `projCommutesWithPow` expresses exact equality of maps on `ℂP¹`. -/
@[unconditional]
theorem projEq_iff_smul (u v : Fin 2 → ℂ) (hv : v ≠ 0) :
    u 0 * v 1 = u 1 * v 0 ↔ ∃ μ : ℂ, u = μ • v := by
  constructor
  · intro h
    by_cases h0 : v 0 ≠ 0
    · refine ⟨u 0 / v 0, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]; field_simp [h0]
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]; field_simp [h0]; exact h.symm
    · push Not at h0
      have h1 : v 1 ≠ 0 := by
        intro hv1; apply hv; ext i; fin_cases i <;> simp [h0, hv1]
      refine ⟨u 1 / v 1, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]; field_simp [h1]; exact h
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]; field_simp [h1]
  · rintro ⟨μ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma power_comm_zero_and_deriv {p q r s : ℂ} {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ z : ℂ, (p * z ^ n + q) * (r * z + s) ^ n = (r * z ^ n + s) * (p * z + q) ^ n) :
    q * s ^ n = s * q ^ n ∧ q * r * s ^ (n - 1) = p * s * q ^ (n - 1) := by
  have h0 : q * s ^ n = s * q ^ n := by
    have := h 0
    rw [zero_pow (by omega : n ≠ 0)] at this
    simpa using this
  have hlin_d : ∀ a b : ℂ, HasDerivAt (fun z : ℂ => a * z + b) a 0 := fun a b => by
    have h1 : HasDerivAt (fun z : ℂ => a * z + b) (a * 1) 0 :=
      (HasDerivAt.const_mul a (hasDerivAt_id' (0 : ℂ))).add_const b
    simpa using h1
  have hpow_d : ∀ a b : ℂ, HasDerivAt (fun z : ℂ => a * z ^ n + b) 0 0 := fun a b => by
    have h1 : HasDerivAt (fun z : ℂ => a * z ^ n + b) (a * ((n : ℂ) * (0 : ℂ) ^ (n - 1))) 0 :=
      (HasDerivAt.const_mul a (hasDerivAt_pow n (0 : ℂ))).add_const b
    rw [zero_pow (by omega : n - 1 ≠ 0)] at h1
    simpa using h1
  have hL : HasDerivAt (fun z : ℂ => (p * z ^ n + q) * (r * z + s) ^ n)
      (q * ((n : ℂ) * s ^ (n - 1) * r)) 0 := by
    have h1 := HasDerivAt.fun_mul (hpow_d p q) ((hlin_d r s).fun_pow n)
    rw [zero_pow (by omega : n ≠ 0)] at h1
    simpa using h1
  have hR : HasDerivAt (fun z : ℂ => (r * z ^ n + s) * (p * z + q) ^ n)
      (s * ((n : ℂ) * q ^ (n - 1) * p)) 0 := by
    have h1 := HasDerivAt.fun_mul (hpow_d r s) ((hlin_d p q).fun_pow n)
    rw [zero_pow (by omega : n ≠ 0)] at h1
    simpa using h1
  have hfun : (fun z : ℂ => (p * z ^ n + q) * (r * z + s) ^ n) =
      (fun z : ℂ => (r * z ^ n + s) * (p * z + q) ^ n) := funext h
  have hd : q * ((n : ℂ) * s ^ (n - 1) * r) = s * ((n : ℂ) * q ^ (n - 1) * p) :=
    hL.unique (hfun ▸ hR)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd' : (n : ℂ) * (q * r * s ^ (n - 1)) = (n : ℂ) * (p * s * q ^ (n - 1)) := by
    linear_combination hd
  exact ⟨h0, mul_left_cancel₀ hn_ne hd'⟩

/-- **Proved:** Exact classification of the `PGL₂(ℂ)` centraliser of `w ↦ w^n` (`n ≥ 2`):
every `g ∈ GL₂(ℂ)` commuting projectively with `powHom n` is either `d • !![λ, 0; 0, 1]` or
`c • !![0, λ; 1, 0]` with `λ^(n-1) = 1` (exact group `μ_{n-1} ⋊ C₂ ≅ D_{n-1}` of order
`2(n - 1)`).
**Intuition:** Only `{0, ∞}` have a single preimage under `w^n`, so any commuting Möbius map
must fix or swap the two poles and act by an `(n-1)`-st root of unity. -/
@[unconditional]
theorem pgl2_centraliser_power_map {n : ℕ} (hn : 2 ≤ n) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : g.det ≠ 0) :
    projCommutesWithPow n g ↔
      (∃ d lam : ℂ, d ≠ 0 ∧ lam ^ (n - 1) = 1 ∧ g = d • !![lam, 0; 0, 1]) ∨
      (∃ c lam : ℂ, c ≠ 0 ∧ lam ^ (n - 1) = 1 ∧ g = c • !![0, lam; 1, 0]) := by
  have hn_split : n = (n - 1) + 1 := by omega
  constructor
  · intro hcomm
    set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
    have hdet' : a * d - b * c ≠ 0 := by
      simpa [Matrix.det_fin_two] using hdet
    have hpoly1 : ∀ z : ℂ, (a * z ^ n + b) * (c * z + d) ^ n = (c * z ^ n + d) * (a * z + b) ^ n := by
      intro z
      simpa [powHom, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hcomm ![z, 1]
    have hpoly2 : ∀ w : ℂ, (b * w ^ n + a) * (d * w + c) ^ n = (d * w ^ n + c) * (b * w + a) ^ n := by
      intro w
      simpa [powHom, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm, mul_comm] using
        hcomm ![1, w]
    have ⟨hbd0, hbd1⟩ := power_comm_zero_and_deriv hn hpoly1
    have ⟨hac0, hac1⟩ := power_comm_zero_and_deriv hn hpoly2
    have hbd_zero : b = 0 ∨ d = 0 := by
      by_contra hne; push Not at hne
      have hpow_eq : d ^ (n - 1) = b ^ (n - 1) := by
        apply mul_left_cancel₀ (mul_ne_zero hne.1 hne.2)
        calc (b * d) * d ^ (n - 1) = b * (d ^ (n - 1) * d) := by ring
          _ = b * d ^ n := by congr 1; conv_rhs => rw [hn_split, pow_succ]
          _ = d * b ^ n := hbd0
          _ = d * (b ^ (n - 1) * b) := by congr 1; conv_lhs => rw [hn_split, pow_succ]
          _ = (b * d) * b ^ (n - 1) := by ring
      have hdet_zero : (a * d - b * c) * b ^ (n - 1) = 0 := by
        calc (a * d - b * c) * b ^ (n - 1)
            = a * d * b ^ (n - 1) - b * c * b ^ (n - 1) := by ring
          _ = a * d * b ^ (n - 1) - b * c * d ^ (n - 1) := by rw [hpow_eq]
          _ = 0 := by linear_combination -hbd1
      exact mul_ne_zero hdet' (pow_ne_zero _ hne.1) hdet_zero
    have hac_zero : a = 0 ∨ c = 0 := by
      by_contra hne; push Not at hne
      have hpow_eq : c ^ (n - 1) = a ^ (n - 1) := by
        apply mul_left_cancel₀ (mul_ne_zero hne.1 hne.2)
        calc (a * c) * c ^ (n - 1) = a * (c ^ (n - 1) * c) := by ring
          _ = a * c ^ n := by congr 1; conv_rhs => rw [hn_split, pow_succ]
          _ = c * a ^ n := hac0
          _ = c * (a ^ (n - 1) * a) := by congr 1; conv_lhs => rw [hn_split, pow_succ]
          _ = (a * c) * a ^ (n - 1) := by ring
      have hdet_zero : (a * d - b * c) * a ^ (n - 1) = 0 := by
        calc (a * d - b * c) * a ^ (n - 1)
            = a * d * a ^ (n - 1) - b * c * a ^ (n - 1) := by ring
          _ = a * d * c ^ (n - 1) - b * c * a ^ (n - 1) := by rw [hpow_eq]
          _ = 0 := by linear_combination hac1
      exact mul_ne_zero hdet' (pow_ne_zero _ hne.1) hdet_zero
    rcases hac_zero with ha0 | hc0 <;> rcases hbd_zero with hb0 | hd0
    · exfalso; exact hdet' (by simp [ha0, hb0])
    · right
      have hb_ne : b ≠ 0 := fun h => hdet' (by simp [ha0, h])
      have hc_ne : c ≠ 0 := fun h => hdet' (by simp [hd0, h])
      have h1 : b * c ^ n = c * b ^ n := by
        have := hpoly1 1; simp [ha0, hd0] at this; exact this
      have hlam_pow : (b / c) ^ (n - 1) = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hc_ne)]
        apply mul_left_cancel₀ (mul_ne_zero hb_ne hc_ne)
        calc (b * c) * b ^ (n - 1) = c * (b ^ (n - 1) * b) := by ring
          _ = c * b ^ n := by congr 1; conv_rhs => rw [hn_split, pow_succ]
          _ = b * c ^ n := h1.symm
          _ = b * (c ^ (n - 1) * c) := by congr 1; conv_lhs => rw [hn_split, pow_succ]
          _ = (b * c) * c ^ (n - 1) := by ring
      refine ⟨c, b / c, hc_ne, hlam_pow, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha0, hd0, mul_div_cancel₀ _ hc_ne]
    · left
      have ha_ne : a ≠ 0 := fun h => hdet' (by simp [hb0, h])
      have hd_ne : d ≠ 0 := fun h => hdet' (by simp [hc0, h])
      have h1 : a * d ^ n = d * a ^ n := by
        have := hpoly1 1; simp [hb0, hc0] at this; exact this
      have hlam_pow : (a / d) ^ (n - 1) = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hd_ne)]
        apply mul_left_cancel₀ (mul_ne_zero ha_ne hd_ne)
        calc (a * d) * a ^ (n - 1) = d * (a ^ (n - 1) * a) := by ring
          _ = d * a ^ n := by congr 1; conv_rhs => rw [hn_split, pow_succ]
          _ = a * d ^ n := h1.symm
          _ = a * (d ^ (n - 1) * d) := by congr 1; conv_lhs => rw [hn_split, pow_succ]
          _ = (a * d) * d ^ (n - 1) := by ring
      refine ⟨d, a / d, hd_ne, hlam_pow, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hb0, hc0, mul_div_cancel₀ _ hd_ne]
    · exfalso; exact hdet' (by simp [hc0, hd0])
  · rintro (⟨d, lam, _, hlam, rfl⟩ | ⟨c, lam, _, hlam, rfl⟩) x
    · have hlp : lam ^ n = lam := by
        conv_lhs => rw [hn_split, pow_succ]; rw [hlam, one_mul]
      simp [powHom, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_pow, hlp]; ring
    · have hlp : lam ^ n = lam := by
        conv_lhs => rw [hn_split, pow_succ]; rw [hlam, one_mul]
      simp [powHom, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_pow, hlp]; ring

/-- **Proved:** At degree `n = 2`, the `PGL₂(ℂ)` centraliser collapses to `C₂ = {id, poleSwapJ}`
(since `μ₁ = {1}`), `poleSwapJ` inverts diagonal dilations (`J diag(λ, 1) J = λ diag(λ⁻¹, 1)`),
and its `SL₂(ℂ)`/`SU(2)` lift is exactly the cyclic group `ℤ/4ℤ = {1, -1, iσ₁, -iσ₁}`.
**Intuition:** Inside a single observer's degree-`2` frame, no rotation or dilation survives;
the only residual symmetry is swapping the observer's origin and infinity (`0 ↔ ∞`). -/
@[unconditional]
theorem pgl2_centraliser_deg2_is_C2_and_dihedral_law :
    (∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det ≠ 0 →
      (projCommutesWithPow 2 g ↔
        (∃ d : ℂ, d ≠ 0 ∧ g = d • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∨
        (∃ c : ℂ, c ≠ 0 ∧ g = c • poleSwapJ))) ∧
    poleSwapJ * poleSwapJ = 1 ∧
    (∀ lam : ℂ, lam ≠ 0 →
      poleSwapJ * !![lam, 0; 0, 1] * poleSwapJ = lam • !![lam⁻¹, 0; 0, 1]) ∧
    (iSigma1 * iSigma1ᴴ = 1 ∧ iSigma1.det = 1 ∧ iSigma1 ^ 2 = -1 ∧ iSigma1 ^ 4 = 1) ∧
    (∀ U : Matrix (Fin 2) (Fin 2) ℂ, U.det = 1 →
      (projCommutesWithPow 2 U ↔ U = 1 ∨ U = -1 ∨ U = iSigma1 ∨ U = -iSigma1)) := by
  have hC2 : ∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det ≠ 0 →
      (projCommutesWithPow 2 g ↔
        (∃ d : ℂ, d ≠ 0 ∧ g = d • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∨
        (∃ c : ℂ, c ≠ 0 ∧ g = c • poleSwapJ)) := by
    intro g hdet
    rw [pgl2_centraliser_power_map (by omega : 2 ≤ 2) g hdet]
    constructor
    · rintro (⟨d, lam, hd, hlam, rfl⟩ | ⟨c, lam, hc, hlam, rfl⟩)
      · left; have hl : lam = 1 := by simpa using hlam
        subst hl; exact ⟨d, hd, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
      · right; have hl : lam = 1 := by simpa using hlam
        subst hl; exact ⟨c, hc, by ext i j; fin_cases i <;> fin_cases j <;> simp [poleSwapJ]⟩
    · rintro (⟨d, hd, rfl⟩ | ⟨c, hc, rfl⟩)
      · left; exact ⟨d, 1, hd, by norm_num, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
      · right; exact ⟨c, 1, hc, by norm_num, by ext i j; fin_cases i <;> fin_cases j <;> simp [poleSwapJ]⟩
  have hJsq : poleSwapJ * poleSwapJ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [poleSwapJ, Matrix.mul_apply, Fin.sum_univ_two]
  have hdih : ∀ lam : ℂ, lam ≠ 0 →
      poleSwapJ * !![lam, 0; 0, 1] * poleSwapJ = lam • !![lam⁻¹, 0; 0, 1] := by
    intro lam hlam
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [poleSwapJ, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hlam]
  have hiS_unit : iSigma1 * iSigma1ᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [iSigma1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_I]
  have hiS_det : iSigma1.det = 1 := by simp [iSigma1, Matrix.det_fin_two]
  have hiS_sq : iSigma1 ^ 2 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two, iSigma1, Matrix.mul_apply, Fin.sum_univ_two]
  have hiS_4 : iSigma1 ^ 4 = 1 := by
    calc iSigma1 ^ 4 = (iSigma1 ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (-1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 := by rw [hiS_sq]
      _ = 1 := by simp
  have hlift : ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U.det = 1 →
      (projCommutesWithPow 2 U ↔ U = 1 ∨ U = -1 ∨ U = iSigma1 ∨ U = -iSigma1) := by
    intro U hdet
    rw [hC2 U (by rw [hdet]; norm_num)]
    constructor
    · rintro (⟨d, _, rfl⟩ | ⟨c, _, rfl⟩)
      · have hd2 : d ^ 2 = 1 := by
          simpa [Matrix.det_fin_two, pow_two] using hdet
        rcases sq_eq_one_iff.mp hd2 with rfl | rfl
        · left; simp
        · right; left; simp
      · have hc2 : c ^ 2 = -1 := by
          have : -(c ^ 2) = 1 := by simpa [poleSwapJ, Matrix.det_fin_two, pow_two] using hdet
          linear_combination -this
        have hfac : (c - Complex.I) * (c + Complex.I) = 0 := by
          linear_combination hc2 - Complex.I_sq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · right; right; left
          have hc : c = Complex.I := sub_eq_zero.mp h1
          subst hc; ext i j; fin_cases i <;> fin_cases j <;> simp [poleSwapJ, iSigma1]
        · right; right; right
          have hc : c = -Complex.I := eq_neg_of_add_eq_zero_left h2
          subst hc; ext i j; fin_cases i <;> fin_cases j <;> simp [poleSwapJ, iSigma1]
    · rintro (rfl | rfl | rfl | rfl)
      · left; exact ⟨1, one_ne_zero, by simp⟩
      · left; exact ⟨-1, by norm_num, by simp⟩
      · right; exact ⟨Complex.I, Complex.I_ne_zero, by
          ext i j; fin_cases i <;> fin_cases j <;> simp [poleSwapJ, iSigma1]⟩
      · right; exact ⟨-Complex.I, neg_ne_zero.mpr Complex.I_ne_zero, by
          ext i j; fin_cases i <;> fin_cases j <;> simp [poleSwapJ, iSigma1]⟩
  exact ⟨hC2, hJsq, hdih, ⟨hiS_unit, hiS_det, hiS_sq, hiS_4⟩, hlift⟩

/-! ## Section 3: Pole-Pair Base `ℂP² \ 𝒞` & Twisted `ℂˣ`-Fibre -/

/-- Symmetric congruence action `g S gᵀ` of `GL₂(ℂ)` on binary quadratic forms (`Sym²(ℂP¹)`). -/
def symCongAct (g S : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  g * S * gᵀ

/-- **Proved:** `symCongAct` preserves symmetry and scales `det` by `(det g)²`, its projective
stabiliser at the unordered pole pair `poleSwapJ` (`z₀ z₁ = 0`) is exactly `ℂˣ ⋊ C₂`, it
contains the degree-`2` centraliser `C₂` as a normal subgroup, and swapping poles inverts the
fibre coordinate `log ‖λ⁻¹‖ = -log ‖λ‖`.
**Intuition:** Realises the `6`-dimensional observer space `PGL₂(ℂ)/C₂` as a twisted `ℂˣ`-bundle
over the unordered pole-pair base `Sym²(ℂP¹) \ Δ = ℂP² \ 𝒞`. -/
@[unconditional]
theorem pole_pair_base_stabiliser_and_twisted_fibre :
    (∀ g S : Matrix (Fin 2) (Fin 2) ℂ, Sᵀ = S →
      (symCongAct g S)ᵀ = symCongAct g S ∧ (symCongAct g S).det = g.det ^ 2 * S.det) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det ≠ 0 →
      ((∃ μ : ℂ, μ ≠ 0 ∧ symCongAct g poleSwapJ = μ • poleSwapJ) ↔
        (∃ d lam : ℂ, d ≠ 0 ∧ lam ≠ 0 ∧ g = d • !![lam, 0; 0, 1]) ∨
        (∃ c lam : ℂ, c ≠ 0 ∧ lam ≠ 0 ∧ g = c • !![0, lam; 1, 0]))) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det ≠ 0 → projCommutesWithPow 2 g →
      ∃ μ : ℂ, μ ≠ 0 ∧ symCongAct g poleSwapJ = μ • poleSwapJ) ∧
    (∀ lam : ℂ, lam ≠ 0 → Real.log ‖lam⁻¹‖ = -Real.log ‖lam‖) := by
  have hstab : ∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det ≠ 0 →
      ((∃ μ : ℂ, μ ≠ 0 ∧ symCongAct g poleSwapJ = μ • poleSwapJ) ↔
        (∃ d lam : ℂ, d ≠ 0 ∧ lam ≠ 0 ∧ g = d • !![lam, 0; 0, 1]) ∨
        (∃ c lam : ℂ, c ≠ 0 ∧ lam ≠ 0 ∧ g = c • !![0, lam; 1, 0])) := by
    intro g hdet
    constructor
    · rintro ⟨μ, hμ, heq⟩
      set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
      have h00 : 2 * a * b = 0 := by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) heq
        simp only [symCongAct, poleSwapJ, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] at this
        linear_combination this
      have h11 : 2 * c * d = 0 := by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) heq
        simp only [symCongAct, poleSwapJ, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] at this
        linear_combination this
      have hab : a = 0 ∨ b = 0 := by
        rw [mul_assoc] at h00
        exact mul_eq_zero.mp ((mul_eq_zero.mp h00).resolve_left (by norm_num))
      have hcd : c = 0 ∨ d = 0 := by
        rw [mul_assoc] at h11
        exact mul_eq_zero.mp ((mul_eq_zero.mp h11).resolve_left (by norm_num))
      have hdet' : a * d - b * c ≠ 0 := by simpa [Matrix.det_fin_two] using hdet
      rcases hab with ha0 | hb0 <;> rcases hcd with hc0 | hd0
      · exfalso; exact hdet' (by simp [ha0, hc0])
      · right
        have hb_ne : b ≠ 0 := fun h => hdet' (by simp [ha0, h])
        have hc_ne : c ≠ 0 := fun h => hdet' (by simp [hd0, h])
        refine ⟨c, b / c, hc_ne, div_ne_zero hb_ne hc_ne, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha0, hd0, mul_div_cancel₀ _ hc_ne]
      · left
        have ha_ne : a ≠ 0 := fun h => hdet' (by simp [hb0, h])
        have hd_ne : d ≠ 0 := fun h => hdet' (by simp [hc0, h])
        refine ⟨d, a / d, hd_ne, div_ne_zero ha_ne hd_ne, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hb0, hc0, mul_div_cancel₀ _ hd_ne]
      · exfalso; exact hdet' (by simp [hb0, hd0])
    · rintro (⟨d, lam, hd, hlam, rfl⟩ | ⟨c, lam, hc, hlam, rfl⟩)
      · refine ⟨d ^ 2 * lam, mul_ne_zero (pow_ne_zero 2 hd) hlam, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [symCongAct, poleSwapJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      · refine ⟨c ^ 2 * lam, mul_ne_zero (pow_ne_zero 2 hc) hlam, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [symCongAct, poleSwapJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨fun g S hS => ⟨by simp [symCongAct, hS, Matrix.transpose_mul, Matrix.mul_assoc],
      by simp [symCongAct, Matrix.det_mul, Matrix.det_transpose]; ring⟩,
    hstab,
    fun g hdet hcomm => by
      have hC2 := (pgl2_centraliser_deg2_is_C2_and_dihedral_law.1 g hdet).mp hcomm
      rw [hstab g hdet]
      rcases hC2 with ⟨d, hd, rfl⟩ | ⟨c, hc, rfl⟩
      · left; exact ⟨d, 1, hd, one_ne_zero, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
      · right; exact ⟨c, 1, hc, one_ne_zero, by
          ext i j; fin_cases i <;> fin_cases j <;> simp [poleSwapJ]⟩,
    fun lam _ => by rw [norm_inv, Real.log_inv]⟩

/-! ## Section 4: Compact Core `SU(2) → SO(3)`, Roman Surface `ℝP²` & `UT(ℝP²)` -/

/-- Traceless `2 × 2` Hermitian matrix `x σ₁ + y σ₂ + z σ₃` associated to `v ∈ ℝ³`. -/
def pauliHerm (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermMat 0 (v 0) (v 1) (v 2)

/-- Standard Pauli basis matrices `σ₁, σ₂, σ₃`. -/
def pauliBasis (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliHerm (Pi.single j 1)

/-- Coordinate readout from a traceless Hermitian matrix back to `ℝ³`. -/
def extractVec3 (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  ![(M 1 0).re, (M 1 0).im, (M 0 0).re]

/-- Double-cover homomorphism `SU(2) → SO(3)` induced by `U H Uᴴ` on `pauliHerm`. -/
def su2ToSO3 (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => extractVec3 (congAct U (pauliBasis j)) i

/-- `180°` rotation `diag(1, -1, -1)` about the `x`-axis (image of `iσ₁`). -/
def rotXPi : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, -1, 0; 0, 0, -1]

/-- `180°` rotation `diag(-1, 1, -1)` about the `y`-axis (antipodal differential on `UT(S²)`). -/
def rotYPi : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- `90°` rotation about the `z`-axis conjugating `rotXPi` to `rotYPi`. -/
def rotZQuarter : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -1, 0; 1, 0, 0; 0, 0, 1]

/-- Unit sphere `S² ⊂ ℝ³`. -/
def unitS2 (n : Fin 3 → ℝ) : Prop :=
  n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1

/-- Traceless symmetric nematic `Q`-tensor `S_{ij} = n_i n_j - δ_{ij}/3` (Veronese `ℝP²`). -/
noncomputable def nematicQ (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => n i * n j - if i = j then (1 : ℝ) / 3 else 0

/-- Steiner's Roman surface projection `n ↦ (n₁ n₂, n₂ n₀, n₀ n₁)` of `ℝP²` into `ℝ³`. -/
def romanMap (n : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![n 1 * n 2, n 2 * n 0, n 0 * n 1]

private lemma su2_params {U : Matrix (Fin 2) (Fin 2) ℂ} (hunit : U * Uᴴ = 1) (hdet : U.det = 1) :
    U 0 0 = star (U 1 1) ∧ U 0 1 = -star (U 1 0) ∧
    (U 0 0).re ^ 2 + (U 0 0).im ^ 2 + (U 1 0).re ^ 2 + (U 1 0).im ^ 2 = 1 := by
  have h1 : congAct U 1 = 1 := by simpa [congAct] using hunit
  have ⟨h00, h01⟩ := ((stab_centre_eq_SU2 U).1.trans ((stab_centre_eq_SU2 U).2 hdet)).mp h1
  have hdet' : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have h11 : U 1 1 = star (U 0 0) := by simpa using congrArg star h00.symm
  rw [h11, h01] at hdet'
  have hns := congrArg Complex.re hdet'
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.one_re] at hns
  exact ⟨h00, h01, by linarith⟩

private lemma su2ToSO3_explicit {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hunit : U * Uᴴ = 1) (hdet : U.det = 1) :
    let a := (U 0 0).re; let b := (U 0 0).im; let c := (U 1 0).re; let d := (U 1 0).im
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 ∧
    su2ToSO3 U =
      !![a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2, 2 * (a * b - c * d), 2 * (a * c + b * d);
         -2 * (a * b + c * d), a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2, 2 * (a * d - b * c);
         -2 * (a * c - b * d), -2 * (a * d + b * c), a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2] := by
  have ⟨h00, h01, hns⟩ := su2_params hunit hdet
  have h11 : U 1 1 = star (U 0 0) := by simpa using congrArg star h00.symm
  refine ⟨hns, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2ToSO3, extractVec3, congAct, pauliBasis, pauliHerm, hermMat,
      Matrix.mul_apply, Fin.sum_univ_two, h11, h01,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

private lemma su2ToSO3_equiv {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hunit : U * Uᴴ = 1) (hdet : U.det = 1) (v : Fin 3 → ℝ) :
    congAct U (pauliHerm v) = pauliHerm ((su2ToSO3 U).mulVec v) := by
  have ⟨_, hmat⟩ := su2ToSO3_explicit hunit hdet
  have ⟨h00, h01, _⟩ := su2_params hunit hdet
  have h11 : U 1 1 = star (U 0 0) := by simpa using congrArg star h00.symm
  rw [hmat]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [congAct, pauliHerm, hermMat, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, h11, h01,
      pow_two, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

/-- **Proved:** `su2ToSO3` is a group homomorphism `SU(2) → SO(3)` with exact kernel `{±1}`
intertwining `congAct U` on `pauliHerm`, and sends the `SU(2)` pole-swap lift `iSigma1` to the
`180°` rotation `rotXPi = diag(1, -1, -1)` fixing the unique degree-`2` point `e₁` and swapping
the poles `±e₃`.
**Intuition:** Connects the observer-frame symmetry `SU(2)/{±1} ≅ SO(3)` directly to the
degree-`2` involution `0 ↔ ∞` on the celestial sphere `S²`. -/
@[unconditional]
theorem su2_to_so3_and_C2_involution :
    (∀ U : Matrix (Fin 2) (Fin 2) ℂ, U * Uᴴ = 1 → U.det = 1 →
      (∀ v : Fin 3 → ℝ, congAct U (pauliHerm v) = pauliHerm ((su2ToSO3 U).mulVec v)) ∧
      (su2ToSO3 U)ᵀ * su2ToSO3 U = 1 ∧
      su2ToSO3 U * (su2ToSO3 U)ᵀ = 1 ∧
      (su2ToSO3 U).det = 1 ∧
      (su2ToSO3 U = 1 ↔ U = 1 ∨ U = -1)) ∧
    (∀ U V : Matrix (Fin 2) (Fin 2) ℂ,
      U * Uᴴ = 1 → U.det = 1 → V * Vᴴ = 1 → V.det = 1 →
      su2ToSO3 (U * V) = su2ToSO3 U * su2ToSO3 V) ∧
    (su2ToSO3 iSigma1 = rotXPi ∧ rotXPi * rotXPi = 1 ∧ rotXPi.det = 1 ∧
      rotXPi.mulVec ![0, 0, 1] = -![0, 0, 1] ∧ rotXPi.mulVec ![1, 0, 0] = ![1, 0, 0]) := by
  have hmain : ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U * Uᴴ = 1 → U.det = 1 →
      (∀ v : Fin 3 → ℝ, congAct U (pauliHerm v) = pauliHerm ((su2ToSO3 U).mulVec v)) ∧
      (su2ToSO3 U)ᵀ * su2ToSO3 U = 1 ∧
      su2ToSO3 U * (su2ToSO3 U)ᵀ = 1 ∧
      (su2ToSO3 U).det = 1 ∧
      (su2ToSO3 U = 1 ↔ U = 1 ∨ U = -1) := by
    intro U hunit hdet
    have ⟨hns, hmat⟩ := su2ToSO3_explicit hunit hdet
    have ⟨h00, h01, _⟩ := su2_params hunit hdet
    have h11 : U 1 1 = star (U 0 0) := by simpa using congrArg star h00.symm
    set a := (U 0 0).re; set b := (U 0 0).im; set c := (U 1 0).re; set d := (U 1 0).im
    refine ⟨su2ToSO3_equiv hunit hdet, ?_, ?_, ?_, ?_⟩
    · rw [hmat]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith [hns]
    · rw [hmat]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith [hns]
    · rw [hmat, Matrix.det_fin_three]
      have hsq : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 3 = 1 := by rw [hns]; norm_num
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination hsq
    · constructor
      · intro hR
        rw [hmat] at hR
        have h00' : a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2 = 1 := by
          simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hR
        have h11' : a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2 = 1 := by
          simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) hR
        have h22' : a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 = 1 := by
          simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) hR
        have hb0 : b = 0 := by nlinarith [hns, h00', h11']
        have hc0 : c = 0 := by nlinarith [hns, h11', h22']
        have hd0 : d = 0 := by nlinarith [hns, h00', h22']
        have ha2 : a ^ 2 = 1 := by nlinarith [hns, hb0, hc0, hd0]
        have hU00_im : (U 0 0).im = 0 := hb0
        have hU10 : U 1 0 = 0 := Complex.ext hc0 hd0
        have hU01 : U 0 1 = 0 := by rw [h01, hU10]; simp
        rcases sq_eq_one_iff.mp ha2 with ha1 | ham1
        · left
          have hU00 : U 0 0 = 1 := Complex.ext ha1 hU00_im
          have hU11 : U 1 1 = 1 := by rw [h11, hU00]; simp
          ext i j; fin_cases i <;> fin_cases j <;> simp [hU00, hU01, hU10, hU11]
        · right
          have hU00 : U 0 0 = -1 := Complex.ext ham1 hU00_im
          have hU11 : U 1 1 = -1 := by rw [h11, hU00]; simp
          ext i j; fin_cases i <;> fin_cases j <;> simp [hU00, hU01, hU10, hU11]
      · rintro (rfl | rfl)
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [su2ToSO3, extractVec3, congAct, pauliBasis, pauliHerm, hermMat]
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [su2ToSO3, extractVec3, congAct, pauliBasis, pauliHerm, hermMat]
  refine ⟨hmain, ?_, ?_⟩
  · intro U V hUu hUd hVu hVd
    have hUVu : (U * V) * (U * V)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ Uᴴ, hVu,
        Matrix.one_mul, hUu]
    have hUVd : (U * V).det = 1 := by rw [Matrix.det_mul, hUd, hVd, mul_one]
    ext i j
    have hEq := su2ToSO3_equiv hUVu hUVd (Pi.single j 1)
    have hcomp : congAct (U * V) (pauliHerm (Pi.single j 1)) =
        pauliHerm ((su2ToSO3 U * su2ToSO3 V).mulVec (Pi.single j 1)) := by
      calc congAct (U * V) (pauliHerm (Pi.single j 1))
          = congAct U (congAct V (pauliHerm (Pi.single j 1))) := by
              simp [congAct, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = congAct U (pauliHerm ((su2ToSO3 V).mulVec (Pi.single j 1))) := by
              rw [su2ToSO3_equiv hVu hVd]
        _ = pauliHerm ((su2ToSO3 U).mulVec ((su2ToSO3 V).mulVec (Pi.single j 1))) := by
              rw [su2ToSO3_equiv hUu hUd]
        _ = pauliHerm ((su2ToSO3 U * su2ToSO3 V).mulVec (Pi.single j 1)) := by
              rw [Matrix.mulVec_mulVec]
    have hpauli_eq := hEq.symm.trans hcomp
    have hvec : (su2ToSO3 (U * V)).mulVec (Pi.single j 1) =
        (su2ToSO3 U * su2ToSO3 V).mulVec (Pi.single j 1) := by
      ext k
      fin_cases k
      · simpa [pauliHerm, hermMat] using
          congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 0).re) hpauli_eq
      · simpa [pauliHerm, hermMat] using
          congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 0).im) hpauli_eq
      · simpa [pauliHerm, hermMat] using
          congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hpauli_eq
    simpa [Matrix.mulVec_single] using congrFun hvec i
  · have ⟨hiS_u, hiS_d, _, _⟩ := pgl2_centraliser_deg2_is_C2_and_dihedral_law.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [(su2ToSO3_explicit hiS_u hiS_d).2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [iSigma1, rotXPi]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotXPi, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [rotXPi, Matrix.det_fin_three]
    · ext i; fin_cases i <;> simp [rotXPi, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ext i; fin_cases i <;> simp [rotXPi, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Proved:** The nematic `Q`-tensor `S_{ij} = n_i n_j - δ_{ij}/3` is a faithful `O(3)`-
equivariant embedding of `ℝP² = S² / {±1}` into traceless symmetric `3 × 3` matrices with
`O(2)`-type axis stabiliser; Steiner's Roman surface projection `romanMap n = (n₁n₂, n₂n₀, n₀n₁)`
factors through `ℝP²`, satisfies the quartic `x²y² + y²z² + z²x² - xyz = 0`, and exhibits both
the origin triple point and the double line `(0, 0, 12/25)` where `nematicQ` separates distinct
`ℝP²` points.
**Intuition:** Shows `ℝP²` is simultaneously the compact core of the pole-pair axis base and the
nematic director order parameter, while Steiner's Roman surface is its self-intersecting `ℝ³`
projection. -/
@[unconditional]
theorem nematicQ_and_roman_surface_properties :
    (∀ n : Fin 3 → ℝ, unitS2 n → (nematicQ n)ᵀ = nematicQ n ∧ (nematicQ n).trace = 0) ∧
    (∀ n m : Fin 3 → ℝ, unitS2 n → unitS2 m →
      (nematicQ n = nematicQ m ↔ m = n ∨ m = -n)) ∧
    (∀ (R : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ), R * Rᵀ = 1 → unitS2 n →
      nematicQ (R.mulVec n) = R * nematicQ n * Rᵀ) ∧
    (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 →
      (R * nematicQ ![0, 0, 1] * Rᵀ = nematicQ ![0, 0, 1] ↔
        R.mulVec ![0, 0, 1] = ![0, 0, 1] ∨ R.mulVec ![0, 0, 1] = -![0, 0, 1])) ∧
    (∀ n : Fin 3 → ℝ, unitS2 n →
      romanMap (-n) = romanMap n ∧
      (let p := romanMap n
       p 0 ^ 2 * p 1 ^ 2 + p 1 ^ 2 * p 2 ^ 2 + p 2 ^ 2 * p 0 ^ 2 - p 0 * p 1 * p 2 = 0)) ∧
    (romanMap ![1, 0, 0] = 0 ∧ romanMap ![0, 1, 0] = 0 ∧ romanMap ![0, 0, 1] = 0 ∧
      nematicQ ![1, 0, 0] ≠ nematicQ ![0, 1, 0] ∧
      nematicQ ![1, 0, 0] ≠ nematicQ ![0, 0, 1] ∧
      nematicQ ![0, 1, 0] ≠ nematicQ ![0, 0, 1]) ∧
    (let n₁ : Fin 3 → ℝ := ![3 / 5, 4 / 5, 0]
     let n₂ : Fin 3 → ℝ := ![4 / 5, 3 / 5, 0]
     unitS2 n₁ ∧ unitS2 n₂ ∧
     romanMap n₁ = ![0, 0, 12 / 25] ∧ romanMap n₂ = ![0, 0, 12 / 25] ∧
     nematicQ n₁ ≠ nematicQ n₂) := by
  have hfaith : ∀ n m : Fin 3 → ℝ, unitS2 n → unitS2 m →
      (nematicQ n = nematicQ m ↔ m = n ∨ m = -n) := by
    intro n m _ _
    constructor
    · intro h
      have hij : ∀ i j : Fin 3, n i * n j = m i * m j := by
        intro i j
        have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) h
        simp only [nematicQ, Matrix.of_apply] at this
        linarith
      have hsq : ∀ i : Fin 3, m i = n i ∨ m i = -n i := fun i =>
        sq_eq_sq_iff_eq_or_eq_neg.mp (by have := hij i i; simpa [pow_two] using this.symm)
      by_cases hn0 : n 0 ≠ 0
      · rcases hsq 0 with hm0 | hm0
        · left; ext i; have := hij 0 i; rw [hm0] at this; exact (mul_left_cancel₀ hn0 this).symm
        · right; ext i; have := hij 0 i; rw [hm0] at this
          have h1 : n 0 * n i = n 0 * (-m i) := by linarith
          have := mul_left_cancel₀ hn0 h1; simp [Pi.neg_apply]; linarith
      · push Not at hn0
        have hm0 : m 0 = 0 := by rcases hsq 0 with h | h <;> linarith
        by_cases hn1 : n 1 ≠ 0
        · rcases hsq 1 with hm1 | hm1
          · left; ext i; fin_cases i
            · simp [hn0, hm0]
            · simp [hm1]
            · have := hij 1 2; rw [hm1] at this; exact (mul_left_cancel₀ hn1 this).symm
          · right; ext i; fin_cases i
            · simp [hn0, hm0]
            · simp [hm1]
            · have := hij 1 2; rw [hm1] at this
              have h1 : n 1 * n 2 = n 1 * (-m 2) := by linarith
              have := mul_left_cancel₀ hn1 h1; simp [Pi.neg_apply]; linarith
        · push Not at hn1
          have hm1 : m 1 = 0 := by rcases hsq 1 with h | h <;> linarith
          rcases hsq 2 with hm2 | hm2
          · left; ext i; fin_cases i <;> simp [hn0, hm0, hn1, hm1, hm2]
          · right; ext i; fin_cases i <;> simp [hn0, hm0, hn1, hm1, hm2]
    · rintro (rfl | rfl) <;> (ext i j; simp [nematicQ])
  have hequiv : ∀ (R : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ), R * Rᵀ = 1 → unitS2 n →
      nematicQ (R.mulVec n) = R * nematicQ n * Rᵀ := by
    intro R n hR _
    ext i j
    have hRR : (R * Rᵀ) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by rw [hR]
    have houter : (R * Matrix.of (fun a b => n a * n b) * Rᵀ) i j =
        R.mulVec n i * R.mulVec n j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
      ring
    have hsplit : nematicQ n =
        Matrix.of (fun a b => n a * n b) - ((1 : ℝ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext a b
      by_cases h : a = b
      · subst h; simp [nematicQ]
      · simp [nematicQ, h]
    rw [hsplit, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hR, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, houter]
    by_cases h : i = j
    · subst h; simp [nematicQ]
    · simp [nematicQ, h]
  have hnorm_orth : ∀ (R : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ),
      R * Rᵀ = 1 → unitS2 n → unitS2 (R.mulVec n) := by
    intro R n hR hn
    have hRtR : Rᵀ * R = 1 := mul_eq_one_comm.mp hR
    have hdot : dotProduct (R.mulVec n) (R.mulVec n) = dotProduct n n := by
      calc dotProduct (R.mulVec n) (R.mulVec n)
          = dotProduct n ((Rᵀ * R).mulVec n) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
                Fin.sum_univ_three]
              ring
        _ = dotProduct n n := by rw [hRtR, Matrix.one_mulVec]
    have hnn : dotProduct n n = 1 := by
      simpa [unitS2, dotProduct, Fin.sum_univ_three, pow_two] using hn
    simpa [unitS2, dotProduct, Fin.sum_univ_three, pow_two] using hdot.trans hnn
  refine ⟨fun n hn => ⟨by ext i j; simp [nematicQ, eq_comm, mul_comm],
      by simp [Matrix.trace, Fin.sum_univ_three, nematicQ]; unfold unitS2 at hn; linarith [hn]⟩,
    hfaith,
    hequiv,
    fun R hR => by
      have he3 : unitS2 ![0, 0, 1] := by simp [unitS2]
      rw [← hequiv R ![0, 0, 1] hR he3]
      exact (hfaith (R.mulVec ![0, 0, 1]) ![0, 0, 1] (hnorm_orth R _ hR he3) he3).trans
        (by constructor
            · rintro (h | h)
              · left; exact h.symm
              · right; exact neg_eq_iff_eq_neg.mp h.symm
            · rintro (h | h)
              · left; exact h.symm
              · right; exact (neg_eq_iff_eq_neg.mpr h).symm),
    fun n hn => ⟨by ext i; fin_cases i <;> simp [romanMap], by
      simp only [romanMap, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hfactor :
          (n 1 * n 2) ^ 2 * (n 2 * n 0) ^ 2 +
          (n 2 * n 0) ^ 2 * (n 0 * n 1) ^ 2 +
          (n 0 * n 1) ^ 2 * (n 1 * n 2) ^ 2 -
          (n 1 * n 2) * (n 2 * n 0) * (n 0 * n 1) =
          (n 0 * n 1 * n 2) ^ 2 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 - 1) := by ring
      rw [hfactor, hn]; ring⟩,
    ⟨by ext i; fin_cases i <;> simp [romanMap],
     by ext i; fin_cases i <;> simp [romanMap],
     by ext i; fin_cases i <;> simp [romanMap],
     fun h => by
       have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
       simp [nematicQ] at this,
     fun h => by
       have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
       simp [nematicQ] at this,
     fun h => by
       have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h
       simp [nematicQ] at this⟩,
    by
      dsimp only
      refine ⟨by norm_num [unitS2], by norm_num [unitS2],
        by ext i; fin_cases i <;> norm_num [romanMap],
        by ext i; fin_cases i <;> norm_num [romanMap],
        fun h => by
          have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
          norm_num [nematicQ] at this⟩⟩

/-- **Proved:** `rotZQuarter ∈ SO(3)` conjugates `rotXPi` to `rotYPi`, intertwining the right
`C₂`-action of `rotXPi` on `SO(3)` with the antipodal differential `(n, u) ↦ (-n, -u)` on
`UT(S²) = SO(3)` (identifying `SO(3)/C₂ ≅ UT(ℝP²)`).
**Intuition:** Exhibits the compact core of the `6`-dimensional observer space `PGL₂(ℂ)/C₂`
explicitly as the unit tangent bundle `UT(ℝP²) ≅ L(4, 1)` of Steiner's Roman surface. -/
@[unconditional]
theorem ut_rp2_eq_so3_mod_C2 :
    (rotZQuarterᵀ * rotZQuarter = 1 ∧ rotZQuarter * rotZQuarterᵀ = 1 ∧ rotZQuarter.det = 1) ∧
    rotZQuarter * rotXPi * rotZQuarterᵀ = rotYPi ∧
    (∀ R : Matrix (Fin 3) (Fin 3) ℝ,
      (R * rotXPi) * rotZQuarterᵀ = (R * rotZQuarterᵀ) * rotYPi) ∧
    (∀ R : Matrix (Fin 3) (Fin 3) ℝ,
      (R * rotYPi).mulVec ![0, 0, 1] = -(R.mulVec ![0, 0, 1]) ∧
      (R * rotYPi).mulVec ![1, 0, 0] = -(R.mulVec ![1, 0, 0]) ∧
      (R * rotYPi).mulVec ![0, 1, 0] = R.mulVec ![0, 1, 0]) := by
  have hQ1 : rotZQuarterᵀ * rotZQuarter = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotZQuarter, Matrix.mul_apply, Fin.sum_univ_three]
  have hQ2 : rotZQuarter * rotZQuarterᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotZQuarter, Matrix.mul_apply, Fin.sum_univ_three]
  have hQd : rotZQuarter.det = 1 := by simp [rotZQuarter, Matrix.det_fin_three]
  have hconj : rotZQuarter * rotXPi * rotZQuarterᵀ = rotYPi := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotZQuarter, rotXPi, rotYPi, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨⟨hQ1, hQ2, hQd⟩, hconj, ?_, ?_⟩
  · intro R
    calc (R * rotXPi) * rotZQuarterᵀ
        = R * (rotZQuarterᵀ * rotZQuarter) * rotXPi * rotZQuarterᵀ := by
            rw [hQ1, Matrix.mul_one]
      _ = (R * rotZQuarterᵀ) * (rotZQuarter * rotXPi * rotZQuarterᵀ) := by
            simp [Matrix.mul_assoc]
      _ = (R * rotZQuarterᵀ) * rotYPi := by rw [hconj]
  · intro R
    refine ⟨?_, ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec]
      have h : rotYPi.mulVec ![0, 0, 1] = -![0, 0, 1] := by
        ext i; fin_cases i <;> simp [rotYPi, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [h, Matrix.mulVec_neg]
    · rw [← Matrix.mulVec_mulVec]
      have h : rotYPi.mulVec ![1, 0, 0] = -![1, 0, 0] := by
        ext i; fin_cases i <;> simp [rotYPi, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [h, Matrix.mulVec_neg]
    · rw [← Matrix.mulVec_mulVec]
      have h : rotYPi.mulVec ![0, 1, 0] = ![0, 1, 0] := by
        ext i; fin_cases i <;> simp [rotYPi, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [h]

/-! ## Section 5: Headline Bundled Certificate -/

/-- **Proved:** Unconditional (`𝒱 = ∅`) headline certificate uniting the log-radial linearisation
`x ↦ n x`, degree-`2` full tower locking `c_n = b^(n-1)`, `m ≥ 3` phase-ambiguity contrast, exact
`PGL₂(ℂ)` centraliser `μ_{n-1} ⋊ C₂` collapsing to `C₂` at `n = 2` (lift `ℤ/4ℤ`), pole-pair base
stabiliser `ℂˣ ⋊ C₂`, `SU(2) → SO(3)` double cover mapping `iσ₁ ↦ rotXPi`, faithful Roman-surface
/ nematic `Q`-tensor embedding of `ℝP²`, and `SO(3)/C₂ ≅ UT(ℝP²)`.
**Intuition:** Summarises how every observer's conjugate degree-`2` return builds the
`6`-dimensional Lorentz frame spacetime `PGL₂(ℂ)/C₂` over Steiner's Roman surface `ℝP²`. -/
@[unconditional]
theorem observer_space_and_roman_surface_headline :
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
  ⟨fun _ hc _ hn _ hR => (logRadial_linear_and_trichotomy hc hn hR).1,
   fun _ _ hb hc _ hn => (degree_two_locks_tower_and_relative_coord hb hc hn).1,
   degree_ge_three_phase_ambiguity_and_fixed_points.2.1,
   pgl2_centraliser_deg2_is_C2_and_dihedral_law.1,
   pole_pair_base_stabiliser_and_twisted_fibre.2.1,
   ⟨su2_to_so3_and_C2_involution.2.2.1,
    nematicQ_and_roman_surface_properties.2.1,
    fun n hn => (nematicQ_and_roman_surface_properties.2.2.2.2.1 n hn).2,
    ut_rp2_eq_so3_mod_C2.2.2.1⟩⟩

end UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface
