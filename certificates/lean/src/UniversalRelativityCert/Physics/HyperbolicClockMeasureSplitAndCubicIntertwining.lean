import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Physics.RadialGaugeH3And2PNTest

set_option autoImplicit false

/-!
# Directional Hyperbolic Clock Law, Presence-vs-Weight Divergence, and Cubic-Fibre Carrier Intertwining

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of three coupled algebraic and
analytic results, reusing `omegaC` directly from
`UniversalRelativityCert.Physics.RadialGaugeH3And2PNTest`:
1. **Directional Hyperbolic Clock Law & Degree-2 Uniqueness:**
   Defines `rOfRho ρ = (exp ρ - 1) / (exp ρ + 1)` (`= tanh(ρ / 2)`) and the degree-`k` Poisson
   speed `bSpeedK k q s = 1 + k (1 - q²) / (1 - 2 q s + q²)`. Proves that for every `ρ : ℝ`,
   `r = rOfRho ρ` lies in `(-1, 1)` and satisfies `(1 - r) / (1 + r) = exp (-ρ)`,
   `bSpeedK 1 r (-1) / bSpeedK 1 r 1 = exp (-ρ)`, and
   `-log (bSpeedK 1 r (-1) / bSpeedK 1 r 1) = ρ`. Proves the exact degree-`k` discrepancy
   formula
   `bSpeedK k q (-1) / bSpeedK k q 1 - (1 - q) / (1 + q) = -(2 q (k - 1) (1 - q)) / ((1 + q) ((k + 1) + (k - 1) q))`,
   strict inequality `< (1 - q) / (1 + q)` for all `k ≥ 2` and `0 < q < 1`, uniqueness
   `bSpeedK k q (-1) / bSpeedK k q 1 = (1 - q) / (1 + q) ↔ k = 1`, and exact rational checks at
   `q = 1 / 2` (`k = 1 → 1 / 3`, `k = 2 → 5 / 21`, `k = 3 → 1 / 5`, `k = 4 → 7 / 39`,
   `k = 5 → 1 / 6 ≠ 2 / 11`).
2. **Presence-vs-Weight Binary Divergence & Cylinder Decay:**
   Defines the asymmetric two-symbol probabilities `pObsPos r = (1 - r) / 2` and
   `pObsNeg r = (1 + r) / 2` and the binary Kullback–Leibler divergence
   `klDiv r = pObsPos r * log (1 - r) + pObsNeg r * log (1 + r)` relative to the uniform
   reference `(1 / 2, 1 / 2)`. Proves `klDiv 0 = 0`, `pObsPos r + pObsNeg r = 1`,
   `pObsPos r / pObsNeg r = (1 - r) / (1 + r)`, `0 < pObsPos r < pObsNeg r`, strict positivity
   `0 < klDiv r` (via `Real.log_lt_sub_one_of_pos`, without differentiation), the exact
   `n`-step cylinder ratio `((1 - r) / 2) ^ n / (1 / 2) ^ n = (1 - r) ^ n`, and strict
   exponential decay `(1 - r) ^ (n + 1) < (1 - r) ^ n` for all `0 < r < 1` and `n : ℕ`.
3. **Cubic-Fibre Carrier Intertwining & Galois Conjugation:**
   Reusing `omegaC = ⟨-1 / 2, √3 / 2⟩ : ℂ` and defining `carrierL c = !![0, c; c⁻¹, 0]`,
   proves `omegaC ^ 3 = 1`, `star omegaC = omegaC ^ 2`, `(carrierL c).map star = carrierL (star c)`,
   and the exact mod-3 prime-action trichotomy on `(carrierL 1, carrierL (omegaC ^ p), carrierL ((omegaC ^ 2) ^ p))`:
   ramified collapse to `(carrierL 1, carrierL 1, carrierL 1)` when `p % 3 = 0`, pointwise
   identity when `p % 3 = 1`, and exact complex-conjugation / Galois intertwining
   `τ : ω ↦ ω²` when `p % 3 = 2` (plus the prime specialization distinguishing `p = 3` from
   `p % 3 = 1` and `p % 3 = 2`). Also proves the `2 × 2` carrier/torus-factor obstruction
   `carrierL omegaC ≠ carrierL (omegaC ^ 2)`,
   `carrierL (omegaC ^ 2) = torusFactor * carrierL omegaC` with
   `torusFactor = !![omegaC, 0; 0, omegaC ^ 2]`, `torusFactor ^ 3 = 1`, and non-commutativity
   of `carrierL omegaC` and `carrierL (omegaC ^ 2)`.

**Intuition:** Only the degree-1 Poisson speed factor (`k = 1`, a degree-2 Blaschke map
with one interior zero off the origin) recovers the exact hyperbolic clock ratio `exp (-ρ)`
between antipodal directions; off-centre weighting separates presence from probability with
strictly positive KL divergence and exponentially decaying fixed-point cylinder ratio; and
prime-power Frobenius shifts on the cubic-fibre triple `(1, ω, ω²)` either collapse to the
trivial triple (`p = 3`), fix it pointwise (`p ≡ 1 (mod 3)`), or act by complex conjugation
`τ : ω ↦ ω²` (`p ≡ 2 (mod 3)`).

* **Scope:** Covers exact real, complex, rational, and `2 × 2` matrix identities.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations. Interpreting `ρ` as hyperbolic rapidity, `klDiv r` as a
  physical presence-vs-weight defect, or `carrierL` as an `E₈` generator lift remains
  prospective and requires derivation from the founding datum.
-/

namespace UniversalRelativityCert.Physics.HyperbolicClockMeasureSplitAndCubicIntertwining

open scoped Matrix
open UniversalRelativityCert.Physics.RadialGaugeH3And2PNTest (omegaC)

/-!
## Section 1: Directional Hyperbolic Clock Law & Degree-2 Uniqueness
-/

/--
Hyperbolic Poincaré radius `r(ρ) = (e^ρ - 1) / (e^ρ + 1) = tanh(ρ / 2)`.
-/
noncomputable def rOfRho (ρ : ℝ) : ℝ :=
  (Real.exp ρ - 1) / (Real.exp ρ + 1)

/--
Generalized directional Poisson dilation factor of degree `k + 1` at radius `q` and cosine `s`:
`1 + k (1 - q²) / (1 - 2 q s + q²)`.
-/
noncomputable def bSpeedK (k : ℕ) (q s : ℝ) : ℝ :=
  1 + (k : ℝ) * (1 - q ^ 2) / (1 - 2 * q * s + q ^ 2)

private lemma rOfRho_mem_Ioo (ρ : ℝ) : -1 < rOfRho ρ ∧ rOfRho ρ < 1 := by
  have he : 0 < Real.exp ρ := Real.exp_pos ρ
  have hd : 0 < Real.exp ρ + 1 := by linarith
  constructor
  · rw [rOfRho, lt_div_iff₀ hd]; linarith
  · rw [rOfRho, div_lt_iff₀ hd]; linarith

private lemma one_sub_div_one_add_rOfRho (ρ : ℝ) :
    (1 - rOfRho ρ) / (1 + rOfRho ρ) = Real.exp (-ρ) := by
  have he : 0 < Real.exp ρ := Real.exp_pos ρ
  have hd : Real.exp ρ + 1 ≠ 0 := by linarith
  rw [rOfRho, Real.exp_neg]
  field_simp [hd, he.ne']
  ring

private lemma bSpeedK_neg_one (k : ℕ) {q : ℝ} (hq : 1 + q ≠ 0) :
    bSpeedK k q (-1) = (((k : ℝ) + 1) - ((k : ℝ) - 1) * q) / (1 + q) := by
  have hden : 1 - 2 * q * (-1) + q ^ 2 = (1 + q) ^ 2 := by ring
  rw [bSpeedK, hden]
  field_simp [hq]
  ring

private lemma bSpeedK_one (k : ℕ) {q : ℝ} (hq : 1 - q ≠ 0) :
    bSpeedK k q 1 = (((k : ℝ) + 1) + ((k : ℝ) - 1) * q) / (1 - q) := by
  have hden : 1 - 2 * q * 1 + q ^ 2 = (1 - q) ^ 2 := by ring
  rw [bSpeedK, hden]
  field_simp [hq]
  ring

private lemma bSpeedK_ratio (k : ℕ) {q : ℝ} (hpos : 1 + q ≠ 0) (hneg : 1 - q ≠ 0) :
    bSpeedK k q (-1) / bSpeedK k q 1 =
      ((1 - q) * (((k : ℝ) + 1) - ((k : ℝ) - 1) * q)) /
        ((1 + q) * (((k : ℝ) + 1) + ((k : ℝ) - 1) * q)) := by
  rw [bSpeedK_neg_one k hpos, bSpeedK_one k hneg]
  have hplus_ne : (((k : ℝ) + 1) + ((k : ℝ) - 1) * q) ≠ 0 →
      ((((k : ℝ) + 1) - ((k : ℝ) - 1) * q) / (1 + q)) /
        ((((k : ℝ) + 1) + ((k : ℝ) - 1) * q) / (1 - q)) =
        ((1 - q) * (((k : ℝ) + 1) - ((k : ℝ) - 1) * q)) /
          ((1 + q) * (((k : ℝ) + 1) + ((k : ℝ) - 1) * q)) := by
    intro hp
    field_simp [hpos, hneg, hp]
  by_cases hp : (((k : ℝ) + 1) + ((k : ℝ) - 1) * q) = 0
  · simp [hp]
  · exact hplus_ne hp

private lemma bSpeedK_one_ratio {q : ℝ} (hpos : 1 + q ≠ 0) (hneg : 1 - q ≠ 0) :
    bSpeedK 1 q (-1) / bSpeedK 1 q 1 = (1 - q) / (1 + q) := by
  rw [bSpeedK_ratio 1 hpos hneg]
  norm_num
  field_simp [hpos]

private lemma bSpeedK_denom_pos (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < ((k : ℝ) + 1) + ((k : ℝ) - 1) * q := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/--
Directional hyperbolic clock law for the degree-2 (`k = 1`) Poisson speed factor.

**Proved:** For every `ρ : ℝ`, setting `r = rOfRho ρ = (e^ρ - 1) / (e^ρ + 1)`, we have
`-1 < r < 1`, `(1 - r) / (1 + r) = e^(-ρ)`, `bSpeedK 1 r (-1) / bSpeedK 1 r 1 = e^(-ρ)`,
and `-log (bSpeedK 1 r (-1) / bSpeedK 1 r 1) = ρ`.

**Intuition:** Evaluating the degree-2 Poisson speed at antipodal directions `s = ±1`
recovers the hyperbolic rapidity `ρ` exactly with zero distortion.
-/
@[unconditional]
theorem directional_hyperbolic_clock_law (ρ : ℝ) :
    let r := rOfRho ρ
    (-1 < r ∧ r < 1) ∧
    (1 - r) / (1 + r) = Real.exp (-ρ) ∧
    bSpeedK 1 r (-1) / bSpeedK 1 r 1 = Real.exp (-ρ) ∧
    -Real.log (bSpeedK 1 r (-1) / bSpeedK 1 r 1) = ρ := by
  intro r
  have hmem : -1 < r ∧ r < 1 := rOfRho_mem_Ioo ρ
  have hpos : 1 + r ≠ 0 := by linarith
  have hneg : 1 - r ≠ 0 := by linarith
  have hmob : (1 - r) / (1 + r) = Real.exp (-ρ) := one_sub_div_one_add_rOfRho ρ
  have hrat : bSpeedK 1 r (-1) / bSpeedK 1 r 1 = Real.exp (-ρ) := by
    rw [bSpeedK_one_ratio hpos hneg, hmob]
  have hlog : -Real.log (bSpeedK 1 r (-1) / bSpeedK 1 r 1) = ρ := by
    rw [hrat, Real.log_exp, neg_neg]
  exact ⟨hmem, hmob, hrat, hlog⟩

/--
Exact discrepancy formula and strict deficit for higher Poisson degrees `k ≥ 2`.

**Proved:** For every `k : ℕ` with `2 ≤ k` and every `q : ℝ` with `0 < q < 1`,
`bSpeedK k q (-1) / bSpeedK k q 1 - (1 - q) / (1 + q)` equals
`-(2 q (k - 1) (1 - q)) / ((1 + q) ((k + 1) + (k - 1) q))`, and consequently
`bSpeedK k q (-1) / bSpeedK k q 1 < (1 - q) / (1 + q)` (hence strictly unequal).

**Intuition:** Adding extra off-centre zeros (`k ≥ 2`) systematically depresses the
antipodal speed ratio below the hyperbolic Möbius law `(1 - q) / (1 + q)`.
-/
@[unconditional]
theorem degree2_uniqueness_directional_ratio (k : ℕ) (hk : 2 ≤ k) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    bSpeedK k q (-1) / bSpeedK k q 1 - (1 - q) / (1 + q) =
      -(2 * q * ((k : ℝ) - 1) * (1 - q)) /
        ((1 + q) * (((k : ℝ) + 1) + ((k : ℝ) - 1) * q)) ∧
    bSpeedK k q (-1) / bSpeedK k q 1 < (1 - q) / (1 + q) ∧
    bSpeedK k q (-1) / bSpeedK k q 1 ≠ (1 - q) / (1 + q) := by
  have hpos : 0 < 1 + q := by linarith
  have hneg : 0 < 1 - q := by linarith
  have hden : 0 < ((k : ℝ) + 1) + ((k : ℝ) - 1) * q := bSpeedK_denom_pos k hq0 hq1
  have hdiff :
      bSpeedK k q (-1) / bSpeedK k q 1 - (1 - q) / (1 + q) =
        -(2 * q * ((k : ℝ) - 1) * (1 - q)) /
          ((1 + q) * (((k : ℝ) + 1) + ((k : ℝ) - 1) * q)) := by
    rw [bSpeedK_ratio k hpos.ne' hneg.ne']
    rw [div_sub_div _ _ (mul_ne_zero hpos.ne' hden.ne') hpos.ne']
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hpos.ne' hden.ne') hpos.ne')
      (mul_ne_zero hpos.ne' hden.ne')]
    ring
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnum_pos : 0 < 2 * q * ((k : ℝ) - 1) * (1 - q) := by
    have hk1 : 0 < (k : ℝ) - 1 := by linarith
    positivity
  have hden_pos : 0 < (1 + q) * (((k : ℝ) + 1) + ((k : ℝ) - 1) * q) :=
    mul_pos hpos hden
  have hdiff_neg : bSpeedK k q (-1) / bSpeedK k q 1 - (1 - q) / (1 + q) < 0 := by
    rw [hdiff, neg_div]
    exact neg_lt_zero.mpr (div_pos hnum_pos hden_pos)
  have hlt : bSpeedK k q (-1) / bSpeedK k q 1 < (1 - q) / (1 + q) :=
    sub_neg.mp hdiff_neg
  exact ⟨hdiff, hlt, hlt.ne⟩

/--
Rigidity characterization of `k = 1` across all natural numbers `k : ℕ`.

**Proved:** For any `q : ℝ` with `0 < q < 1` and any `k : ℕ`,
`bSpeedK k q (-1) / bSpeedK k q 1 = (1 - q) / (1 + q)` holds if and only if `k = 1`.

**Intuition:** Both the trivial constant case `k = 0` (ratio `1`) and all higher degrees
`k ≥ 2` fail the directional Möbius law; only `k = 1` passes.
-/
@[unconditional]
theorem bSpeedK_ratio_eq_mobius_iff (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    bSpeedK k q (-1) / bSpeedK k q 1 = (1 - q) / (1 + q) ↔ k = 1 := by
  constructor
  · intro h
    match k with
    | 0 =>
      have hpos : 1 + q ≠ 0 := by linarith
      have h0 : bSpeedK 0 q (-1) / bSpeedK 0 q 1 = 1 := by simp [bSpeedK]
      rw [h0] at h
      have hmul : 1 + q = 1 - q := by
        have := (eq_div_iff hpos).mp h
        linarith
      linarith
    | 1 => rfl
    | k + 2 =>
      exact absurd h (degree2_uniqueness_directional_ratio (k + 2) (by omega) hq0 hq1).2.2
  · rintro rfl
    exact bSpeedK_one_ratio (by linarith) (by linarith)

/--
Exact rational evaluations of the directional speed ratio at `q = 1 / 2` for `k = 1, ..., 5`.

**Proved:** At `q = 1 / 2`, the ratio `bSpeedK k (1 / 2) (-1) / bSpeedK k (1 / 2) 1` equals
`1 / 3` (`k = 1`), `5 / 21` (`k = 2`), `1 / 5` (`k = 3`), `7 / 39` (`k = 4`), and `1 / 6`
(`k = 5`), with `1 / 6 ≠ 2 / 11`.

**Intuition:** Explicit rational spot checks witness strict monotone depression below `1 / 3`
and certify the exact `k = 5` value `1 / 6`, separating it from `2 / 11`.
-/
@[unconditional]
theorem bSpeedK_ratio_at_half_samples :
    bSpeedK 1 (1 / 2) (-1) / bSpeedK 1 (1 / 2) 1 = 1 / 3 ∧
    bSpeedK 2 (1 / 2) (-1) / bSpeedK 2 (1 / 2) 1 = 5 / 21 ∧
    bSpeedK 3 (1 / 2) (-1) / bSpeedK 3 (1 / 2) 1 = 1 / 5 ∧
    bSpeedK 4 (1 / 2) (-1) / bSpeedK 4 (1 / 2) 1 = 7 / 39 ∧
    bSpeedK 5 (1 / 2) (-1) / bSpeedK 5 (1 / 2) 1 = 1 / 6 ∧
    bSpeedK 5 (1 / 2) (-1) / bSpeedK 5 (1 / 2) 1 ≠ 2 / 11 := by
  have h1 : bSpeedK 1 (1 / 2) (-1) / bSpeedK 1 (1 / 2) 1 = 1 / 3 := by
    norm_num [bSpeedK]
  have h2 : bSpeedK 2 (1 / 2) (-1) / bSpeedK 2 (1 / 2) 1 = 5 / 21 := by
    norm_num [bSpeedK]
  have h3 : bSpeedK 3 (1 / 2) (-1) / bSpeedK 3 (1 / 2) 1 = 1 / 5 := by
    norm_num [bSpeedK]
  have h4 : bSpeedK 4 (1 / 2) (-1) / bSpeedK 4 (1 / 2) 1 = 7 / 39 := by
    norm_num [bSpeedK]
  have h5 : bSpeedK 5 (1 / 2) (-1) / bSpeedK 5 (1 / 2) 1 = 1 / 6 := by
    norm_num [bSpeedK]
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [h5]
  norm_num

/-!
## Section 2: Presence-vs-Weight Binary Divergence & Cylinder Decay
-/

/--
Positive-branch observation probability `p₊(r) = (1 - r) / 2`.
-/
noncomputable def pObsPos (r : ℝ) : ℝ := (1 - r) / 2

/--
Negative-branch observation probability `p₋(r) = (1 + r) / 2`.
-/
noncomputable def pObsNeg (r : ℝ) : ℝ := (1 + r) / 2

/--
Binary Kullback–Leibler divergence of `(pObsPos r, pObsNeg r)` from the uniform presence
measure `(1 / 2, 1 / 2)`: `((1 - r) / 2) log (1 - r) + ((1 + r) / 2) log (1 + r)`.
-/
noncomputable def klDiv (r : ℝ) : ℝ :=
  ((1 - r) / 2) * Real.log (1 - r) + ((1 + r) / 2) * Real.log (1 + r)

private lemma klDiv_zero : klDiv 0 = 0 := by
  simp [klDiv]

private lemma klDiv_pos_of_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < klDiv r := by
  have hm_pos : 0 < 1 - r := by linarith
  have hp_pos : 0 < 1 + r := by linarith
  have hxm_pos : 0 < (1 - r)⁻¹ := inv_pos.mpr hm_pos
  have hxp_pos : 0 < (1 + r)⁻¹ := inv_pos.mpr hp_pos
  have hxm_ne : (1 - r)⁻¹ ≠ 1 := by
    intro h
    have : 1 - r = 1 := inv_eq_one.mp h
    linarith
  have hxp_ne : (1 + r)⁻¹ ≠ 1 := by
    intro h
    have : 1 + r = 1 := inv_eq_one.mp h
    linarith
  have hlog_m : Real.log (1 - r)⁻¹ < (1 - r)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos hxm_pos hxm_ne
  have hlog_p : Real.log (1 + r)⁻¹ < (1 + r)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos hxp_pos hxp_ne
  have hw_m : 0 < (1 - r) / 2 := by linarith
  have hw_p : 0 < (1 + r) / 2 := by linarith
  have hterm_m : ((1 - r) / 2) * Real.log (1 - r)⁻¹ < ((1 - r) / 2) * ((1 - r)⁻¹ - 1) :=
    mul_lt_mul_of_pos_left hlog_m hw_m
  have hterm_p : ((1 + r) / 2) * Real.log (1 + r)⁻¹ < ((1 + r) / 2) * ((1 + r)⁻¹ - 1) :=
    mul_lt_mul_of_pos_left hlog_p hw_p
  have hsum_zero : ((1 - r) / 2) * ((1 - r)⁻¹ - 1) + ((1 + r) / 2) * ((1 + r)⁻¹ - 1) = 0 := by
    field_simp [hm_pos.ne', hp_pos.ne']
    ring
  have hneg_kl :
      -klDiv r = ((1 - r) / 2) * Real.log (1 - r)⁻¹ + ((1 + r) / 2) * Real.log (1 + r)⁻¹ := by
    rw [klDiv, Real.log_inv, Real.log_inv]
    ring
  linarith

/--
Presence-vs-weight binary probability split, strict KL divergence positivity, and `n`-step
fixed-point cylinder decay.

**Proved:** Shows `klDiv 0 = 0`, and for every `0 < r < 1`:
1. `pObsPos r + pObsNeg r = 1`, `pObsPos r / pObsNeg r = (1 - r) / (1 + r)`,
   `0 < pObsPos r`, and `pObsPos r < pObsNeg r`;
2. `klDiv r = pObsPos r * log (pObsPos r / (1 / 2)) + pObsNeg r * log (pObsNeg r / (1 / 2))`
   and strictly `0 < klDiv r`;
3. for every `n : ℕ`, `((1 - r) / 2) ^ n / (1 / 2) ^ n = (1 - r) ^ n` and
   `(1 - r) ^ (n + 1) < (1 - r) ^ n`.

**Intuition:** Any nonzero displacement `r ∈ (0, 1)` separates the biased transfer weight
`μ_B` from uniform presence counting `m` with strictly positive relative entropy `D_KL > 0`
and exponentially decaying fixed-point cylinder weight `(1 - r) ^ n`.
-/
@[unconditional]
theorem presence_vs_weight_kl_and_cylinder_decay {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    klDiv 0 = 0 ∧
    (pObsPos r + pObsNeg r = 1 ∧
      pObsPos r / pObsNeg r = (1 - r) / (1 + r) ∧
      0 < pObsPos r ∧
      pObsPos r < pObsNeg r) ∧
    (klDiv r =
      pObsPos r * Real.log (pObsPos r / (1 / 2)) +
        pObsNeg r * Real.log (pObsNeg r / (1 / 2)) ∧
      0 < klDiv r) ∧
    (∀ n : ℕ, ((1 - r) / 2) ^ n / ((1 / 2 : ℝ) ^ n) = (1 - r) ^ n) ∧
    (∀ n : ℕ, (1 - r) ^ (n + 1) < (1 - r) ^ n) := by
  have hsum : pObsPos r + pObsNeg r = 1 := by
    rw [pObsPos, pObsNeg]; ring
  have hrat : pObsPos r / pObsNeg r = (1 - r) / (1 + r) := by
    rw [pObsPos, pObsNeg]
    have hp : 1 + r ≠ 0 := by linarith
    field_simp [hp]
  have hpos : 0 < pObsPos r := by rw [pObsPos]; linarith
  have hlt : pObsPos r < pObsNeg r := by rw [pObsPos, pObsNeg]; linarith
  have hkl_form :
      klDiv r =
        pObsPos r * Real.log (pObsPos r / (1 / 2)) +
          pObsNeg r * Real.log (pObsNeg r / (1 / 2)) := by
    rw [klDiv, pObsPos, pObsNeg]
    congr 1 <;> congr 2 <;> ring
  have hcyl : ∀ n : ℕ, ((1 - r) / 2) ^ n / ((1 / 2 : ℝ) ^ n) = (1 - r) ^ n := by
    intro n
    have hrew : (1 - r) / 2 = (1 - r) * (1 / 2 : ℝ) := by ring
    rw [hrew, mul_pow]
    have hhalf_ne : ((1 / 2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    exact mul_div_cancel_right₀ ((1 - r) ^ n) hhalf_ne
  have hdec : ∀ n : ℕ, (1 - r) ^ (n + 1) < (1 - r) ^ n := by
    intro n
    have hm_pos : 0 < 1 - r := by linarith
    have hm_lt : 1 - r < 1 := by linarith
    have hpow_pos : 0 < (1 - r) ^ n := pow_pos hm_pos n
    rw [pow_succ]
    nlinarith
  exact ⟨klDiv_zero, ⟨hsum, hrat, hpos, hlt⟩, ⟨hkl_form, klDiv_pos_of_Ioo hr0 hr1⟩, hcyl, hdec⟩

/--
Symmetry of binary KL divergence and strict positivity on the full punctured interval
`(-1, 1) \ {0}`.

**Proved:** For every `r : ℝ` with `-1 < r < 1`, `klDiv (-r) = klDiv r` and
`klDiv r = 0 ↔ r = 0`.

**Intuition:** Reversing the displacement swaps the two branches and leaves the divergence
from uniform counting unchanged, so `klDiv r = 0` holds on `(-1, 1)` only at `r = 0`.
-/
@[unconditional]
theorem klDiv_eq_zero_iff_zero {r : ℝ} (hlo : -1 < r) (hhi : r < 1) :
    klDiv (-r) = klDiv r ∧ (klDiv r = 0 ↔ r = 0) := by
  have heven : klDiv (-r) = klDiv r := by
    rw [klDiv, klDiv]
    have h1 : 1 - -r = 1 + r := by ring
    have h2 : 1 + -r = 1 - r := by ring
    rw [h1, h2]
    ring
  refine ⟨heven, ?_⟩
  constructor
  · intro h0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 0 < klDiv (-r) := klDiv_pos_of_Ioo (by linarith) (by linarith)
      rw [heven] at hp
      linarith
    · have hp : 0 < klDiv r := klDiv_pos_of_Ioo hgt hhi
      linarith
  · rintro rfl
    exact klDiv_zero

/-!
## Section 3: Cubic-Fibre Carrier Intertwining & Galois Conjugation
-/

/--
Endpoint exchange carrier matrix `L(c) = !![0, c; c⁻¹, 0]` on `ℂ²`.
-/
noncomputable def carrierL (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, c; c⁻¹, 0]

/--
Diagonal order-3 torus phase factor `diag(ω, ω²)` relating `carrierL omegaC` and
`carrierL (omegaC ^ 2)`.
-/
noncomputable def torusFactor : Matrix (Fin 2) (Fin 2) ℂ :=
  !![omegaC, 0; 0, omegaC ^ 2]

private lemma omegaC_sq : omegaC ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [omegaC, pow_two]; linarith
  · simp [omegaC, pow_two]; ring

private lemma omegaC_cube : omegaC ^ 3 = 1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 := omegaC_sq
  have h3 : omegaC ^ 3 = omegaC ^ 2 * omegaC := by ring
  rw [h3, h2]
  apply Complex.ext
  · simp [omegaC]; linarith
  · simp [omegaC]; ring

private lemma omegaC_ne_sq : omegaC ≠ omegaC ^ 2 := by
  intro h
  have him := congrArg Complex.im h
  rw [omegaC_sq] at him
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  simp [omegaC] at him
  linarith

private lemma star_omegaC : star omegaC = omegaC ^ 2 := by
  rw [omegaC_sq]
  apply Complex.ext <;> simp [omegaC]

private lemma star_omegaC_sq : star (omegaC ^ 2) = omegaC := by
  rw [omegaC_sq]
  apply Complex.ext <;> simp [omegaC]

private lemma inv_omegaC : omegaC⁻¹ = omegaC ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  calc
    omegaC * omegaC ^ 2 = omegaC ^ 3 := by ring
    _ = 1 := omegaC_cube

private lemma inv_omegaC_sq : (omegaC ^ 2)⁻¹ = omegaC := by
  apply inv_eq_of_mul_eq_one_right
  calc
    omegaC ^ 2 * omegaC = omegaC ^ 3 := by ring
    _ = 1 := omegaC_cube

private lemma omegaC_pow_mod (p : ℕ) : omegaC ^ p = omegaC ^ (p % 3) := by
  have hdiv : 3 * (p / 3) + p % 3 = p := Nat.div_add_mod p 3
  calc
    omegaC ^ p = omegaC ^ (3 * (p / 3) + p % 3) := by rw [hdiv]
    _ = (omegaC ^ 3) ^ (p / 3) * omegaC ^ (p % 3) := by rw [pow_add, pow_mul]
    _ = omegaC ^ (p % 3) := by rw [omegaC_cube, one_pow, one_mul]

private lemma omegaC_sq_pow_mod (p : ℕ) : (omegaC ^ 2) ^ p = (omegaC ^ 2) ^ (p % 3) := by
  have hcube : (omegaC ^ 2) ^ 3 = 1 := by
    calc
      (omegaC ^ 2) ^ 3 = (omegaC ^ 3) ^ 2 := by ring
      _ = 1 := by rw [omegaC_cube, one_pow]
  have hdiv : 3 * (p / 3) + p % 3 = p := Nat.div_add_mod p 3
  calc
    (omegaC ^ 2) ^ p = (omegaC ^ 2) ^ (3 * (p / 3) + p % 3) := by rw [hdiv]
    _ = ((omegaC ^ 2) ^ 3) ^ (p / 3) * (omegaC ^ 2) ^ (p % 3) := by rw [pow_add, pow_mul]
    _ = (omegaC ^ 2) ^ (p % 3) := by rw [hcube, one_pow, one_mul]

private lemma omegaC_pow_four : omegaC ^ 4 = omegaC := by
  calc
    omegaC ^ 4 = omegaC ^ 3 * omegaC := by ring
    _ = omegaC := by rw [omegaC_cube, one_mul]

private lemma starRingEnd_omegaC : (starRingEnd ℂ) omegaC = omegaC ^ 2 := star_omegaC

private lemma starRingEnd_omegaC_sq : (starRingEnd ℂ) (omegaC ^ 2) = omegaC := star_omegaC_sq

private lemma carrierL_map_star (c : ℂ) : (carrierL c).map star = carrierL (star c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [carrierL]

/--
Cubic-fibre carrier prime-power action and exact Galois conjugation intertwining (`τ : ω ↦ ω²`).

**Proved:** For every `p : ℕ`, the triple
`(carrierL 1, carrierL (omegaC ^ p), carrierL ((omegaC ^ 2) ^ p))` satisfies:
- when `p % 3 = 0`: equals `(carrierL 1, carrierL 1, carrierL 1)` (ramified collapse);
- when `p % 3 = 1`: equals `(carrierL 1, carrierL omegaC, carrierL (omegaC ^ 2))` (identity);
- when `p % 3 = 2`: equals `(carrierL 1, carrierL (omegaC ^ 2), carrierL omegaC)` and equals
  `((carrierL 1).map star, (carrierL omegaC).map star, (carrierL (omegaC ^ 2)).map star)`
  (exact complex-conjugation / Galois intertwining).

**Intuition:** Raising the cubic-fibre moduli `(1, ω, ω²)` to the `p`-th power realizes the
cyclotomic splitting law at `3`: ramified collapse at `3 ∣ p`, trivial action for
`p ≡ 1 (mod 3)`, and exact Galois conjugation `τ : ω ↦ ω²` for `p ≡ 2 (mod 3)`.
-/
@[unconditional]
theorem carrierL_galois_and_prime_action (p : ℕ) :
    (p % 3 = 0 →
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
          (carrierL (omegaC ^ 2)).map star)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rw [omegaC_pow_mod p, omegaC_sq_pow_mod p, h0]
    simp
  · intro h1
    rw [omegaC_pow_mod p, omegaC_sq_pow_mod p, h1]
    simp
  · intro h2
    have hpow2 : (omegaC ^ 2) ^ 2 = omegaC := by
      calc
        (omegaC ^ 2) ^ 2 = omegaC ^ 4 := by ring
        _ = omegaC := omegaC_pow_four
    have htrip :
        (carrierL 1, carrierL (omegaC ^ p), carrierL ((omegaC ^ 2) ^ p)) =
          (carrierL 1, carrierL (omegaC ^ 2), carrierL omegaC) := by
      rw [omegaC_pow_mod p, omegaC_sq_pow_mod p, h2, hpow2]
    have hstar :
        (carrierL 1, carrierL (omegaC ^ 2), carrierL omegaC) =
          ((carrierL 1).map star, (carrierL omegaC).map star,
            (carrierL (omegaC ^ 2)).map star) := by
      rw [carrierL_map_star, carrierL_map_star, carrierL_map_star,
        star_one, star_omegaC, star_omegaC_sq]
    exact ⟨htrip, hstar⟩

/--
Prime specialization of the cubic-fibre mod-3 trichotomy.

**Proved:** For every prime `p : ℕ`, exactly one of three mutually exclusive regimes occurs:
`p = 3` (ramified collapse to `(carrierL 1, carrierL 1, carrierL 1)`), `p % 3 = 1` (pointwise
identity), or `p % 3 = 2` (exact entrywise complex conjugation `star`).

**Intuition:** Among all primes, `3` is the unique ramified prime collapsing the equilateral
cubic fibre to the trivial triple; every other prime acts as the identity or as `τ`.
-/
@[unconditional]
theorem carrierL_prime_trichotomy {p : ℕ} (hp : Nat.Prime p) :
    (p = 3 ∧
      (carrierL 1, carrierL (omegaC ^ p), carrierL ((omegaC ^ 2) ^ p)) =
        (carrierL 1, carrierL 1, carrierL 1)) ∨
    (p % 3 = 1 ∧
      (carrierL 1, carrierL (omegaC ^ p), carrierL ((omegaC ^ 2) ^ p)) =
        (carrierL 1, carrierL omegaC, carrierL (omegaC ^ 2))) ∨
    (p % 3 = 2 ∧
      (carrierL 1, carrierL (omegaC ^ p), carrierL ((omegaC ^ 2) ^ p)) =
        ((carrierL 1).map star, (carrierL omegaC).map star,
          (carrierL (omegaC ^ 2)).map star)) := by
  have hact := carrierL_galois_and_prime_action p
  have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · left
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have hpeq : p = 3 := by
      rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h
      · norm_num at h
      · exact h.symm
    exact ⟨hpeq, hact.1 h0⟩
  · exact Or.inr (Or.inl ⟨h1, hact.2.1 h1⟩)
  · have hpair := hact.2.2 h2
    exact Or.inr (Or.inr ⟨h2, hpair.1.trans hpair.2⟩)

/--
Exact `2 × 2` carrier separation and torus-factor quotient.

**Proved:** Proves `carrierL omegaC ≠ carrierL (omegaC ^ 2)`, the exact left-factorization
`carrierL (omegaC ^ 2) = torusFactor * carrierL omegaC`, the exact product
`carrierL (omegaC ^ 2) * carrierL omegaC = torusFactor`, the non-commutativity
`carrierL (omegaC ^ 2) * carrierL omegaC ≠ carrierL omegaC * carrierL (omegaC ^ 2)`,
`torusFactor ^ 3 = 1`, `torusFactor ≠ 1`, and `torusFactor.map star = torusFactor ^ 2`.

**Intuition:** The two conjugate carriers `L(ω)` and `L(ω²)` are distinct and non-commuting,
differing by the nontrivial order-3 diagonal phase factor `diag(ω, ω²)` inverted by `τ`.
-/
@[unconditional]
theorem carrierL_torus_obstruction :
    carrierL omegaC ≠ carrierL (omegaC ^ 2) ∧
    carrierL (omegaC ^ 2) = torusFactor * carrierL omegaC ∧
    carrierL (omegaC ^ 2) * carrierL omegaC = torusFactor ∧
    carrierL (omegaC ^ 2) * carrierL omegaC ≠ carrierL omegaC * carrierL (omegaC ^ 2) ∧
    torusFactor ^ 3 = 1 ∧
    torusFactor ≠ 1 ∧
    torusFactor.map star = torusFactor ^ 2 := by
  have hne : carrierL omegaC ≠ carrierL (omegaC ^ 2) := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [carrierL] at h01
    exact omegaC_ne_sq h01
  have hfac : carrierL (omegaC ^ 2) = torusFactor * carrierL omegaC := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [carrierL, torusFactor, Matrix.mul_apply, Fin.sum_univ_two, inv_omegaC, inv_omegaC_sq]
    · ring
    · exact (by ring : omegaC ^ 2 * omegaC ^ 2 = omegaC ^ 4).trans omegaC_pow_four |>.symm
  have hprod : carrierL (omegaC ^ 2) * carrierL omegaC = torusFactor := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [carrierL, torusFactor, Matrix.mul_apply, Fin.sum_univ_two, inv_omegaC, inv_omegaC_sq]
    · exact (by ring : omegaC ^ 2 * omegaC ^ 2 = omegaC ^ 4).trans omegaC_pow_four
    · ring
  have hrev : carrierL omegaC * carrierL (omegaC ^ 2) = torusFactor ^ 2 := by
    rw [sq torusFactor]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [carrierL, torusFactor, Matrix.mul_apply, Fin.sum_univ_two, inv_omegaC, inv_omegaC_sq]
  have ht2_ne : torusFactor ≠ torusFactor ^ 2 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [sq torusFactor] at h00
    simp [torusFactor, Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact omegaC_ne_sq (by simpa [pow_two] using h00)
  have hnoncomm :
      carrierL (omegaC ^ 2) * carrierL omegaC ≠ carrierL omegaC * carrierL (omegaC ^ 2) := by
    rw [hprod, hrev]
    exact ht2_ne
  have ht3 : torusFactor ^ 3 = 1 := by
    rw [pow_succ torusFactor 2, sq torusFactor]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [torusFactor, Matrix.mul_apply, Fin.sum_univ_two]
    · exact (by ring : omegaC * omegaC * omegaC = omegaC ^ 3).trans omegaC_cube
    · calc
        omegaC ^ 2 * omegaC ^ 2 * omegaC ^ 2 = (omegaC ^ 3) ^ 2 := by ring
        _ = 1 := by rw [omegaC_cube, one_pow]
  have htne1 : torusFactor ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [torusFactor] at h00
    have hre := congrArg Complex.re h00
    simp [omegaC] at hre
    norm_num at hre
  have htstar : torusFactor.map star = torusFactor ^ 2 := by
    rw [sq torusFactor]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [torusFactor, Matrix.mul_apply, Fin.sum_univ_two,
        starRingEnd_omegaC, starRingEnd_omegaC_sq]
    · ring
    · exact (by ring : omegaC ^ 2 * omegaC ^ 2 = omegaC ^ 4).trans omegaC_pow_four |>.symm
  exact ⟨hne, hfac, hprod, hnoncomm, ht3, htne1, htstar⟩

/-!
## Section 4: Headline Theorem
-/

/--
Combined headline theorem uniting the directional hyperbolic clock law (`k = 1` uniqueness),
presence-vs-weight KL positivity and cylinder decay, and cubic-fibre carrier Galois intertwining.

**Proved:** Simultaneously asserts:
1. `directional_hyperbolic_clock_law ρ` for every `ρ : ℝ`;
2. `bSpeedK_ratio_eq_mobius_iff k hq0 hq1` for all `k : ℕ` and `0 < q < 1`, plus exact
   `q = 1 / 2` sample checks including `k = 5 → 1 / 6 ≠ 2 / 11`;
3. `presence_vs_weight_kl_and_cylinder_decay hr0 hr1` for all `0 < r < 1`;
4. `carrierL_galois_and_prime_action p` for every `p : ℕ` and `carrierL_torus_obstruction`.

**Intuition:** Packages the three unconditional structural verifications into a single
kernel-checked entry point linking hyperbolic clock readout, biased-measure divergence, and
cubic-fibre Galois conjugation.
-/
@[unconditional]
theorem hyperbolic_clock_measure_split_and_cubic_intertwining_headline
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
      torusFactor.map star = torusFactor ^ 2) := by
  have h1 := directional_hyperbolic_clock_law ρ
  have h2 := bSpeedK_ratio_eq_mobius_iff k hq0 hq1
  have h3 := bSpeedK_ratio_at_half_samples
  have h4 := presence_vs_weight_kl_and_cylinder_decay hr0 hr1
  have h5 := carrierL_galois_and_prime_action p
  have h6 := carrierL_torus_obstruction
  exact ⟨h1, h2, ⟨h3.2.2.2.2.1, h3.2.2.2.2.2⟩,
    ⟨h4.1, h4.2.2.1.2, h4.2.2.2.1, h4.2.2.2.2⟩, h5,
    ⟨h6.1, h6.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2.2⟩⟩

end UniversalRelativityCert.Physics.HyperbolicClockMeasureSplitAndCubicIntertwining
