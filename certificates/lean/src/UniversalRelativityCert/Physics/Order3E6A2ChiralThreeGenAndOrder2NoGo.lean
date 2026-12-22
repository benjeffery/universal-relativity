import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Physics.E8LorentzAndSMCentralizerDescent

set_option autoImplicit false

/-!
# Order-3 `E₆' × A₂(D)` Chiral 3-Generation Projection vs. Order-2 Vector-Like No-Go

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of three exact algebraic
results comparing order-2 and order-3 cyclic gradings:
1. **Universal Order-2 Chiral No-Go (`∀ m : ℕ`):** `r = -r ↔ 2 * r = 0` in `ZMod m`
   (`m ≥ 1`), exact parity dichotomy (odd `m`: zero nontrivial self-conjugate residues; even
   `m`: unique residue `m / 2`), chiral index `0` for any finite negation-closed
   `ℤ/2ℤ`-graded set, unique minimality of `m = 3` (`m ≥ 2`), modular census for `m = 1..6`,
   and complex cube-root separation `‖ω - ω²‖ = √3` for `ω = exp(2πi/3)`.
2. **Exact 240-Root `E₈ → E₆' × A₂(D)` Order-3 Grading & Kac-Label-2 Controls:** Reusing
   `R8`, `ip4`, `neg8`, `add8`, `refl8`, `d8Roots`, `halfRoots`, `e8Roots`, and
   `e8_roots_240_valid` from `UniversalRelativityCert.Physics.E8LorentzAndSMCentralizerDescent`,
   defines `v₃ = ⟨2, 4, 2, 0, 0, 0, 0, 0⟩ = s₀ + 2 s₁`, `ω₇ = -v₃`,
   `ω₈ = ⟨-2, -2, 0, 0, 0, 0, 0, 0⟩`, and `ω₁ = ⟨-2, -2, -2, 0, 0, 0, 0, 2⟩`.
   Proves the raw `ip4 v₃ α / 4` histogram (`-3:2, -2:27, -1:54, 0:74, +1:54, +2:27, +3:2`),
   mod-3 partition (`78 = 72 E₆' ⊔ 6 A₂(D)`, `81 = 3 × 27` chiral slices with zero `27̄`,
   `81 = -grade 1`), `432` vanishing cross inner products, `grade 0` and slice closure,
   the transitive `A₂(D)` Weyl 3-cycle on `e8Roots`, chirality flip under `ω₇ = -v₃`, and
   self-conjugate Kac-2 controls (`ω₈`: `128 + 112`; `ω₁`: `112 + 128`).
3. **Ibáñez–Ross Discrete `ℤ₃` / `B₃` Anomaly Theorem (`∀ Ng : ℕ`):** Selection rules for
   `B₃ = (0, 2, 1, 2, 2, 0; 1, 2)` mod `3` (Yukawas, `μ`, Weinberg vanish; `ΔB = 1`
   operators nonzero), closed forms `A₃₃ = 3 Ng`, `A₂₂ = 2 Ng`, `A_grav = 15 Ng`,
   `A_ZZZ = 51 Ng`, representative-shift invariance mod `9`, equivalence of `A₂₂`, linear,
   Green–Schwarz, and cubic `mod 9` cancellation with `3 ∣ Ng`, and the full `ℤ₃²`
   classification (`9/9` survive iff `3 ∣ Ng`, `1/9` otherwise).

**Intuition:** An order-2 involution forces every nontrivial eigenspace to be self-conjugate
(`χ = 0`), whereas order `3` is the unique minimal cyclic order separating `R` from `R̄`,
producing `E₈ → E₆' × A₂(D)` with chiral index `+3` and `B₃` forcing `3 ∣ N_g`.
-/

namespace UniversalRelativityCert.Physics.Order3E6A2ChiralThreeGenAndOrder2NoGo

open UniversalRelativityCert.Physics.E8LorentzAndSMCentralizerDescent

/-!
## Section 1: Universal Order-2 Chiral No-Go vs. Minimal Order-3 Separation
-/

/--
**Proved:** For any `m ≥ 1` and `r : ZMod m`, `r = -r ↔ 2 * r = 0`.

**Intuition:** Self-conjugacy modulo `m` characterizes exactly the `2`-torsion subgroup of
`ZMod m`.
-/
@[unconditional]
theorem zmod_self_conj_iff (m : ℕ) [NeZero m] (r : ZMod m) :
    r = -r ↔ 2 * r = 0 := by
  constructor
  · intro h; calc 2 * r = r + r := two_mul r
      _ = r + (-r) := by rw [← h]
      _ = 0 := add_neg_cancel r
  · intro h; exact eq_neg_of_add_eq_zero_left (by rwa [← two_mul])

/--
**Proved:** Exact parity dichotomy for nontrivial self-conjugate residues in `ZMod m` for
all `m ≥ 1`: odd `m` has none, and even `m` has the unique residue `m / 2`.

**Intuition:** Only even cyclic orders contain a unique order-2 element (`ζ_m^{m/2} = -1`).
-/
@[unconditional]
theorem zmod_self_conj_parity_dichotomy (m : ℕ) (hm : 1 ≤ m) :
    (Odd m → ¬ ∃ r : ZMod m, r ≠ 0 ∧ r = -r) ∧
    (Even m → ∀ r : ZMod m, (r ≠ 0 ∧ r = -r) ↔ r = ((m / 2 : ℕ) : ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨k, hk⟩ ⟨r, hr0, hrr⟩
    have h2 : ((2 * r.val : ℕ) : ZMod m) = 0 := by
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using (zmod_self_conj_iff m r).mp hrr
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (2 * r.val) m).mp h2
    have hpos : 0 < r.val := Nat.pos_of_ne_zero fun hv =>
      hr0 (by rw [← ZMod.natCast_zmod_val r, hv, Nat.cast_zero])
    have ht_lt : t < 2 := by nlinarith [r.val_lt]
    have ht_pos : 0 < t := by nlinarith
    have ht1 : t = 1 := by omega
    rw [ht1, mul_one] at ht; omega
  · rintro ⟨k, hk⟩ r
    have hhalf : m / 2 = k := by omega
    have hkpos : 0 < k := by omega
    rw [hhalf]; constructor
    · rintro ⟨hr0, hrr⟩
      have h2 : ((2 * r.val : ℕ) : ZMod m) = 0 := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using (zmod_self_conj_iff m r).mp hrr
      obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (2 * r.val) m).mp h2
      have hpos : 0 < r.val := Nat.pos_of_ne_zero fun hv =>
        hr0 (by rw [← ZMod.natCast_zmod_val r, hv, Nat.cast_zero])
      have ht_lt : t < 2 := by nlinarith [r.val_lt]
      have ht_pos : 0 < t := by nlinarith
      have ht1 : t = 1 := by omega
      rw [ht1, mul_one] at ht
      have hrk : r.val = k := by omega
      rw [← ZMod.natCast_zmod_val r, hrk]
    · intro hr; subst hr
      refine ⟨fun h0 => ?_, (zmod_self_conj_iff m (k : ZMod m)).mpr ?_⟩
      · have := Nat.le_of_dvd hkpos ((ZMod.natCast_eq_zero_iff k m).mp h0); omega
      · have hcast : ((2 * k : ℕ) : ZMod m) = 0 := by
          rw [show 2 * k = m by omega]; exact ZMod.natCast_self m
        simpa [Nat.cast_mul] using hcast

/--
**Proved:** For any finite set `ι` with an involution `θ`, an antisymmetric
`ℤ/2ℤ`-grading `g (θ x) = -g x`, and a chirality predicate `isR` swapped by `θ`
(`isR (θ x) ↔ ¬ isR x`), grade `1` is self-conjugate and has exact chiral index `0`.

**Intuition:** Every `R` state in grade `1` is paired bijectively with an `R̄` state in
grade `1`, forcing a strictly vector-like spectrum.
-/
@[unconditional]
theorem order2_chiral_index_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ι) (hθ : ∀ x, θ (θ x) = x)
    (g : ι → ZMod 2) (hg : ∀ x, g (θ x) = -g x)
    (isR : ι → Prop) [DecidablePred isR]
    (hswap : ∀ x, isR (θ x) ↔ ¬ isR x) :
    let g1R := Finset.univ.filter (fun x => g x = 1 ∧ isR x)
    let g1Rbar := Finset.univ.filter (fun x => g x = 1 ∧ ¬ isR x)
    (∀ x, g x = 1 → g (θ x) = 1) ∧
    g1R.card = g1Rbar.card ∧
    ((g1R.card : ℤ) - (g1Rbar.card : ℤ) = 0) := by
  dsimp only
  have hpres : ∀ x, g x = 1 → g (θ x) = 1 := fun x hx => by rw [hg x, hx]; decide
  have hcard :
      (Finset.univ.filter (fun x => g x = 1 ∧ isR x)).card =
      (Finset.univ.filter (fun x => g x = 1 ∧ ¬ isR x)).card := by
    refine Finset.card_bij (fun x _ => θ x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hpres x hx.1, fun h => ((hswap x).mp h) hx.2⟩
    · intro x₁ _ x₂ _ h; have := congrArg θ h; rwa [hθ x₁, hθ x₂] at this
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨θ y, ?_, hθ y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpres y hy.1, (hswap y).mpr hy.2⟩
  exact ⟨hpres, hcard, by omega⟩

/--
**Proved:** `m = 3` is the unique minimal cyclic order `m ≥ 2` having a nontrivial
conjugate pair `r ≠ 0 ∧ r ≠ -r` in `ZMod m`.

**Intuition:** Order `2` cannot distinguish `R` from `R̄`; order `3` is the smallest order
that can.
-/
@[unconditional]
theorem m3_unique_minimal_conjugate_pair :
    (∀ r : ZMod 2, r ≠ 0 → r = -r) ∧
    (∃ r : ZMod 3, r ≠ 0 ∧ r ≠ -r) ∧
    (∀ m : ℕ, 2 ≤ m → (∃ r : ZMod m, r ≠ 0 ∧ r ≠ -r) → 3 ≤ m) := by
  have h2 : ∀ r : ZMod 2, r ≠ 0 → r = -r := by decide
  refine ⟨h2, ⟨1, by decide, by decide⟩, fun m hm hpair => ?_⟩
  by_contra hlt
  have : m = 2 := by omega
  subst this
  obtain ⟨r, hr0, hnr⟩ := hpair
  exact hnr (h2 r hr0)

/--
Modular conjugacy census `(nontrivial, self_conjugate, conjugate_pairs)` for `ZMod m`.
-/
def zmodConjCensus (m : ℕ) : ℕ × ℕ × ℕ :=
  let nontriv := (List.range m).filter (fun r => r ≠ 0)
  (nontriv.length,
   (nontriv.filter (fun r => r = (m - r) % m)).length,
   (nontriv.filter (fun r => r < (m - r) % m)).length)

/--
**Proved:** Exact conjugacy census `(nontrivial, self_conjugate, conjugate_pairs)` for
`ZMod m` with `m = 1..6`.

**Intuition:** Tabulates the parity alternation directly for small cyclic orders, showing
`m = 3` is the first entry with a conjugate pair and zero self-conjugate residues.
-/
@[unconditional]
theorem zmod_conjugacy_census_1_to_6 :
    zmodConjCensus 1 = (0, 0, 0) ∧ zmodConjCensus 2 = (1, 1, 0) ∧
    zmodConjCensus 3 = (2, 0, 1) ∧ zmodConjCensus 4 = (3, 1, 1) ∧
    zmodConjCensus 5 = (4, 0, 2) ∧ zmodConjCensus 6 = (5, 1, 2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/--
Canonical primitive cube root of unity `ω = exp(2πi / 3) ∈ ℂ`.
-/
noncomputable def omega : ℂ := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)

/--
**Proved:** `ω = exp(2πi / 3)` satisfies `ω = -1/2 + (√3/2)i`, `ω² = -1/2 - (√3/2)i`,
`ω³ = 1`, `ω ≠ 1`, `ω² ≠ 1`, `ω ≠ ω²`, `conj ω = ω²`, `Im ω > 0`, `Im (ω²) < 0`, and
`‖ω - ω²‖ = √3`.

**Intuition:** Strictly separates grade `1` (`ω`) from grade `2` (`ω²`) in `ℂ`.
-/
@[unconditional]
theorem omega_primitive_cube_root_separation :
    omega.re = -1 / 2 ∧ omega.im = Real.sqrt 3 / 2 ∧
    (omega ^ 2).re = -1 / 2 ∧ (omega ^ 2).im = -(Real.sqrt 3 / 2) ∧
    omega ^ 3 = 1 ∧ omega ≠ 1 ∧ omega ^ 2 ≠ 1 ∧ omega ≠ omega ^ 2 ∧
    starRingEnd ℂ omega = omega ^ 2 ∧ 0 < omega.im ∧ (omega ^ 2).im < 0 ∧
    ‖omega - omega ^ 2‖ = Real.sqrt 3 := by
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h := Real.cos_pi_sub (Real.pi / 3)
    rw [show Real.pi - Real.pi / 3 = 2 * Real.pi / 3 by ring, Real.cos_pi_div_three] at h
    linarith
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have h := Real.sin_pi_sub (Real.pi / 3)
    rw [show Real.pi - Real.pi / 3 = 2 * Real.pi / 3 by ring, Real.sin_pi_div_three] at h
    exact h
  have hre : omega.re = -1 / 2 := by unfold omega; rw [Complex.exp_ofReal_mul_I_re, hcos]
  have him : omega.im = Real.sqrt 3 / 2 := by unfold omega; rw [Complex.exp_ofReal_mul_I_im, hsin]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hre2 : (omega ^ 2).re = -1 / 2 := by rw [pow_two, Complex.mul_re, hre, him]; nlinarith
  have him2 : (omega ^ 2).im = -(Real.sqrt 3 / 2) := by rw [pow_two, Complex.mul_im, hre, him]; ring
  have hcube : omega ^ 3 = 1 := by
    rw [show omega ^ 3 = omega ^ 2 * omega by ring]
    apply Complex.ext
    · rw [Complex.mul_re, hre2, him2, hre, him, Complex.one_re]; nlinarith
    · rw [Complex.mul_im, hre2, him2, hre, him, Complex.one_im]; ring
  have hne1 : omega ≠ 1 := fun h => by
    have := congrArg Complex.im h; rw [him, Complex.one_im] at this; linarith
  have h2ne1 : omega ^ 2 ≠ 1 := fun h => by
    have := congrArg Complex.im h; rw [him2, Complex.one_im] at this; linarith
  have hne : omega ≠ omega ^ 2 := fun h => by
    have := congrArg Complex.im h; rw [him, him2] at this; linarith
  have hconj : starRingEnd ℂ omega = omega ^ 2 := by
    apply Complex.ext <;> simp [hre, him, hre2, him2]
  have hnorm : ‖omega - omega ^ 2‖ = Real.sqrt 3 := by
    have hdiff : omega - omega ^ 2 = ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, hre, him, hre2, him2]
    rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (le_of_lt hpos3)]
  exact ⟨hre, him, hre2, him2, hcube, hne1, h2ne1, hne, hconj, by linarith, by linarith, hnorm⟩

/-!
## Section 2: Exact 240-Root `E₈ → E₆' × A₂(D)` Order-3 Grading & Kac-Label-2 Controls
-/

/--
Exact `E₈` inner product `ip4 u v / 4` on `2×`-scaled `ℤ⁸` coordinates.
-/
def ipE8 (u v : R8) : ℤ := ip4 u v / 4

/--
`A₂(D)` simple roots `s₀, s₁`, Kac-3 `v₃ = s₀ + 2 s₁`, `ω₇ = -v₃`, and Kac-2 `ω₈, ω₁`.
-/
def a2s0 : R8 := ⟨2, 0, -2, 0, 0, 0, 0, 0⟩
def a2s1 : R8 := ⟨0, 2, 2, 0, 0, 0, 0, 0⟩
def v3 : R8 := ⟨2, 4, 2, 0, 0, 0, 0, 0⟩
def omega7 : R8 := neg8 v3
def omega8 : R8 := ⟨-2, -2, 0, 0, 0, 0, 0, 0⟩
def omega1 : R8 := ⟨-2, -2, -2, 0, 0, 0, 0, 2⟩

/--
The `6` roots of `A₂(D)` in `2×`-scaled coordinates.
-/
def a2dRoots : List R8 :=
  [⟨-2, -2, 0, 0, 0, 0, 0, 0⟩, ⟨-2, 0, 2, 0, 0, 0, 0, 0⟩,
   ⟨0, -2, -2, 0, 0, 0, 0, 0⟩, ⟨0, 2, 2, 0, 0, 0, 0, 0⟩,
   ⟨2, 0, -2, 0, 0, 0, 0, 0⟩, ⟨2, 2, 0, 0, 0, 0, 0, 0⟩]

def gradeMod3 (w α : R8) : ℤ := ipE8 w α % 3
def gradeMod2 (w α : R8) : ℤ := ipE8 w α % 2
def grade3Slice (w : R8) (r : ℤ) : List R8 := e8Roots.filter (fun α => gradeMod3 w α == r)
def grade2Slice (w : R8) (r : ℤ) : List R8 := e8Roots.filter (fun α => gradeMod2 w α == r)
def e6pRoots : List R8 := e8Roots.filter (fun α => ip4 a2s0 α == 0 && ip4 a2s1 α == 0)
def g1WeightSlice (w0 w1 : ℤ) : List R8 :=
  (grade3Slice v3 1).filter (fun α => ipE8 a2s0 α == w0 && ipE8 a2s1 α == w1)
def a2Cyc (u : R8) : R8 := refl8 a2s0 (refl8 a2s1 u)

private lemma list_split4 (l : List R8) (n : ℕ) :
    l = l.take n ++ ((l.drop n).take n ++ ((l.drop (2 * n)).take n ++ l.drop (3 * n))) := by
  have h1 : (l.drop (2 * n)).take n ++ l.drop (3 * n) = l.drop (2 * n) := by
    have : l.drop (3 * n) = (l.drop (2 * n)).drop n := by rw [List.drop_drop]; congr 1; omega
    rw [this, List.take_append_drop]
  have h2 : (l.drop n).take n ++ l.drop (2 * n) = l.drop n := by
    have : l.drop (2 * n) = (l.drop n).drop n := by rw [List.drop_drop]; congr 1; omega
    rw [this, List.take_append_drop]
  rw [h1, h2, List.take_append_drop]

private lemma e8_countP_eq_slices (p : R8 → Bool) :
    e8Roots.countP p =
      (d8Roots.take 28).countP p + ((d8Roots.drop 28).take 28).countP p +
      ((d8Roots.drop 56).take 28).countP p + (d8Roots.drop 84).countP p +
      ((halfRoots.take 32).countP p + ((halfRoots.drop 32).take 32).countP p +
      ((halfRoots.drop 64).take 32).countP p + (halfRoots.drop 96).countP p) := by
  have hd := list_split4 d8Roots 28
  have hh := list_split4 halfRoots 32
  norm_num at hd hh
  show (d8Roots ++ halfRoots).countP p = _
  rw [List.countP_append]
  conv_lhs => rw [hd, hh]
  simp only [List.countP_append]; omega

private lemma e8_all_eq_slices (p : R8 → Bool)
    (hd0 : (d8Roots.take 28).all p = true) (hd1 : ((d8Roots.drop 28).take 28).all p = true)
    (hd2 : ((d8Roots.drop 56).take 28).all p = true) (hd3 : (d8Roots.drop 84).all p = true)
    (hh0 : (halfRoots.take 32).all p = true) (hh1 : ((halfRoots.drop 32).take 32).all p = true)
    (hh2 : ((halfRoots.drop 64).take 32).all p = true) (hh3 : (halfRoots.drop 96).all p = true) :
    e8Roots.all p = true := by
  have hd := list_split4 d8Roots 28
  have hh := list_split4 halfRoots 32
  norm_num at hd hh
  show (d8Roots ++ halfRoots).all p = true
  rw [List.all_append, hd, hh]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨hd0, hd1, hd2, hd3⟩, ⟨hh0, hh1, hh2, hh3⟩⟩

private lemma ip4_add8_right (w u v : R8) : ip4 w (add8 u v) = ip4 w u + ip4 w v := by
  unfold ip4 add8; dsimp only; ring
private lemma ip4_neg8_right (w u : R8) : ip4 w (neg8 u) = -ip4 w u := by
  unfold ip4 neg8; dsimp only; ring
private lemma ip4_neg8_left (w u : R8) : ip4 (neg8 w) u = -ip4 w u := by
  unfold ip4 neg8; dsimp only; ring

private lemma ip4_div4_all :
    ∀ α ∈ e8Roots,
      4 ∣ ip4 v3 α ∧ 4 ∣ ip4 a2s0 α ∧ 4 ∣ ip4 a2s1 α ∧ 4 ∣ ip4 omega8 α ∧ 4 ∣ ip4 omega1 α := by
  have hall : e8Roots.all (fun α =>
      ip4 v3 α % 4 == 0 && ip4 a2s0 α % 4 == 0 && ip4 a2s1 α % 4 == 0 &&
      ip4 omega8 α % 4 == 0 && ip4 omega1 α % 4 == 0) = true :=
    e8_all_eq_slices _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  intro α hα
  have h := List.all_eq_true.mp hall α hα
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨Int.dvd_of_emod_eq_zero h.1.1.1.1, Int.dvd_of_emod_eq_zero h.1.1.1.2,
    Int.dvd_of_emod_eq_zero h.1.1.2, Int.dvd_of_emod_eq_zero h.1.2, Int.dvd_of_emod_eq_zero h.2⟩

/--
**Proved:** Basic `A₂(D)` and Kac-vector identities in `2×`-scaled `ℤ⁸`: `v₃ = s₀ + 2 s₁`,
`ip4 v₃ v₃ = 24`, `ip4 s₀ s₀ = ip4 s₁ s₁ = 8`, `ip4 s₀ s₁ = -4`, `ip4 ω₈ ω₈ = 8`,
`ip4 ω₁ ω₁ = 16`, and all `6` distinct `a2dRoots` lie in `e8Roots` at `grade 0` under `v₃`.

**Intuition:** Confirms `v₃` is the dominant fundamental coweight of the embedded `A₂(D)`
sub-root system, while `ω₈` and `ω₁` realize the Kac-label-2 grading vectors.
-/
@[unconditional]
theorem kac_vectors_and_a2d_basics :
    v3 = add8 a2s0 (smul8 2 a2s1) ∧ omega7 = neg8 v3 ∧
    ip4 v3 v3 = 24 ∧ ip4 a2s0 a2s0 = 8 ∧ ip4 a2s1 a2s1 = 8 ∧ ip4 a2s0 a2s1 = -4 ∧
    ip4 omega8 omega8 = 8 ∧ ip4 omega1 omega1 = 16 ∧
    a2dRoots.length = 6 ∧ a2dRoots.Nodup ∧
    (∀ β ∈ a2dRoots, β ∈ e8Roots ∧ gradeMod3 v3 β = 0) := by
  refine ⟨by decide, rfl, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  have hmem : a2dRoots.all (fun β => d8Roots.contains β && gradeMod3 v3 β == 0) = true := by
    decide
  intro β hβ
  have h := List.all_eq_true.mp hmem β hβ
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨List.mem_append_left halfRoots h.1, h.2⟩

/--
**Proved:** Exact raw `ipE8 v₃ α` histogram over all `240` roots of `E₈`:
`-3: 2, -2: 27, -1: 54, 0: 74, +1: 54, +2: 27, +3: 2`, with every root in `[-3, +3]`.

**Intuition:** Exhibits the `ℤ`-grading multiplicities induced by the Kac-label-3 vector
`v₃` before reducing modulo `3`.
-/
@[unconditional]
theorem kac3_raw_histogram_240 :
    e8Roots.countP (fun α => ipE8 v3 α == -3) = 2 ∧
    e8Roots.countP (fun α => ipE8 v3 α == -2) = 27 ∧
    e8Roots.countP (fun α => ipE8 v3 α == -1) = 54 ∧
    e8Roots.countP (fun α => ipE8 v3 α == 0) = 74 ∧
    e8Roots.countP (fun α => ipE8 v3 α == 1) = 54 ∧
    e8Roots.countP (fun α => ipE8 v3 α == 2) = 27 ∧
    e8Roots.countP (fun α => ipE8 v3 α == 3) = 2 ∧
    (∀ α ∈ e8Roots, -3 ≤ ipE8 v3 α ∧ ipE8 v3 α ≤ 3) := by
  have hbnd : e8Roots.all (fun α => decide (-3 ≤ ipE8 v3 α ∧ ipE8 v3 α ≤ 3)) = true :=
    e8_all_eq_slices _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨by rw [e8_countP_eq_slices]; decide, by rw [e8_countP_eq_slices]; decide,
    by rw [e8_countP_eq_slices]; decide, by rw [e8_countP_eq_slices]; decide,
    by rw [e8_countP_eq_slices]; decide, by rw [e8_countP_eq_slices]; decide,
    by rw [e8_countP_eq_slices]; decide,
    fun α hα => of_decide_eq_true (List.all_eq_true.mp hbnd α hα)⟩

/--
**Proved:** Exact mod-3 partition of `e8Roots` under `v₃`: `grade 0 = 78` (`e6pRoots` `72`
⊔ `a2dRoots` `6`), `grade 1 = 81` (three disjoint `A₂(D)`-weight slices `(-1, 1)`, `(0, -1)`,
`(1, 0)` of `27` roots each), `grade 2 = 81 = -grade 1`, zero `27̄` roots in `grade 1`
(chiral index `+3`), and `v₃ ↦ ω₇ = -v₃` swaps `grade 1 ↔ grade 2` (chiral index `-3`).

**Intuition:** Realizes `248 = (78, 1) ⊕ (1, 8) ⊕ (27, 3) ⊕ (27̄, 3̄)` with three chiral `27`s.
-/
@[unconditional]
theorem kac3_mod3_partition_and_chiral_slices :
    (grade3Slice v3 0).length = 78 ∧ (grade3Slice v3 1).length = 81 ∧
    (grade3Slice v3 2).length = 81 ∧ e6pRoots.length = 72 ∧ a2dRoots.length = 6 ∧
    (g1WeightSlice (-1) 1).length = 27 ∧ (g1WeightSlice 0 (-1)).length = 27 ∧
    (g1WeightSlice 1 0).length = 27 ∧
    (∀ α ∈ e8Roots, α ∈ grade3Slice v3 0 ↔ (α ∈ e6pRoots ∨ α ∈ a2dRoots)) ∧
    (∀ α ∈ e6pRoots, α ∉ a2dRoots) ∧
    (∀ α ∈ e8Roots, α ∈ grade3Slice v3 1 ↔
      α ∈ g1WeightSlice (-1) 1 ∨ α ∈ g1WeightSlice 0 (-1) ∨ α ∈ g1WeightSlice 1 0) ∧
    (∀ α ∈ e8Roots, α ∈ grade3Slice v3 2 ↔ neg8 α ∈ grade3Slice v3 1) ∧
    (∀ α ∈ grade3Slice v3 1, neg8 α ∉ grade3Slice v3 1) ∧
    (∀ α ∈ e8Roots,
      (α ∈ grade3Slice omega7 1 ↔ α ∈ grade3Slice v3 2) ∧
      (α ∈ grade3Slice omega7 2 ↔ α ∈ grade3Slice v3 1)) := by
  have hg0 : (grade3Slice v3 0).length = 78 := by
    unfold grade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hg1 : (grade3Slice v3 1).length = 81 := by
    unfold grade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hg2 : (grade3Slice v3 2).length = 81 := by
    unfold grade3Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have he6 : e6pRoots.length = 72 := by
    unfold e6pRoots; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hsa : (g1WeightSlice (-1) 1).length = 27 := by
    unfold g1WeightSlice grade3Slice
    rw [List.filter_filter, ← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hsb : (g1WeightSlice 0 (-1)).length = 27 := by
    unfold g1WeightSlice grade3Slice
    rw [List.filter_filter, ← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hsc : (g1WeightSlice 1 0).length = 27 := by
    unfold g1WeightSlice grade3Slice
    rw [List.filter_filter, ← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have hp0 : e8Roots.all (fun α =>
      (gradeMod3 v3 α == 0) == ((ip4 a2s0 α == 0 && ip4 a2s1 α == 0) || a2dRoots.contains α)) =
      true :=
    e8_all_eq_slices _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hp1 : e8Roots.all (fun α =>
      !(gradeMod3 v3 α == 1) ||
        ((ipE8 a2s0 α == -1 && ipE8 a2s1 α == 1) ||
         (ipE8 a2s0 α == 0 && ipE8 a2s1 α == -1) ||
         (ipE8 a2s0 α == 1 && ipE8 a2s1 α == 0))) = true :=
    e8_all_eq_slices _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hdisj_b : a2dRoots.all (fun β => !(ip4 a2s0 β == 0 && ip4 a2s1 β == 0)) = true := by decide
  have hneg_valid := e8_roots_240_valid.2.2.2.2.2
  have hneg_g : ∀ α ∈ e8Roots, ipE8 v3 (neg8 α) = -ipE8 v3 α := fun α hα => by
    obtain ⟨k, hk⟩ := (ip4_div4_all α hα).1; unfold ipE8; rw [ip4_neg8_right, hk]; omega
  have hflip_g : ∀ α ∈ e8Roots, ipE8 omega7 α = -ipE8 v3 α := fun α hα => by
    obtain ⟨k, hk⟩ := (ip4_div4_all α hα).1; unfold ipE8 omega7; rw [ip4_neg8_left, hk]; omega
  refine ⟨hg0, hg1, hg2, he6, by decide, hsa, hsb, hsc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    have hb := beq_iff_eq.mp (List.all_eq_true.mp hp0 α hα)
    simp only [grade3Slice, e6pRoots, List.mem_filter, Bool.and_eq_true, beq_iff_eq, hα, true_and]
    rw [← beq_iff_eq, hb]; simp [List.contains_eq_mem]
  · intro α hα ha2
    have hd := List.all_eq_true.mp hdisj_b α ha2
    simp only [e6pRoots, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hα
    simp [hα.2.1, hα.2.2] at hd
  · intro α hα
    have hb := List.all_eq_true.mp hp1 α hα
    simp only [g1WeightSlice, grade3Slice, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
      hα, true_and]
    constructor
    · intro h1
      simp only [h1, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with (ha | hb') | hc
      · exact Or.inl ⟨h1, ha⟩
      · exact Or.inr (Or.inl ⟨h1, hb'⟩)
      · exact Or.inr (Or.inr ⟨h1, hc⟩)
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
  · intro α hα
    simp only [grade3Slice, List.mem_filter, beq_iff_eq, hα, hneg_valid α hα, true_and,
      gradeMod3, hneg_g α hα]
    omega
  · intro α hα hn
    simp only [grade3Slice, List.mem_filter, beq_iff_eq, gradeMod3] at hα hn
    rw [hneg_g α hα.1] at hn; omega
  · intro α hα
    simp only [grade3Slice, List.mem_filter, beq_iff_eq, hα, true_and,
      gradeMod3, hflip_g α hα]
    constructor <;> omega

/--
**Proved:** Structural decoupling, closure, and Weyl 3-cycle for `E₆' × A₂(D)`:
all `72 × 6 = 432` cross inner products vanish; `grade 0` is closed under `E₈` root sums;
each `27`-slice is closed under `e6pRoots` root sums; and `a2Cyc = refl8 s₀ ∘ refl8 s₁`
equals `⟨-x₁, -x₂, x₀, x₃, x₄, x₅, x₆, x₇⟩` on `e8Roots`, has order `3`, and cycles the
three `27`-slices transitively as `(-1, 1) ↦ (0, -1) ↦ (1, 0) ↦ (-1, 1)` inside `grade 1`.

**Intuition:** Proves algebraically (zero quadratic pair enumeration) that `E₆'` and
`A₂(D)` commute, each `27` is `E₆'`-invariant, and `A₂(D)` transitively permutes them.
-/
@[unconditional]
theorem e6p_a2d_orthogonality_closure_and_3cycle :
    e6pRoots.length * a2dRoots.length = 432 ∧
    (∀ α ∈ e6pRoots, ∀ β ∈ a2dRoots, ip4 α β = 0) ∧
    (∀ α ∈ grade3Slice v3 0, ∀ β ∈ grade3Slice v3 0,
      add8 α β ∈ e8Roots → add8 α β ∈ grade3Slice v3 0) ∧
    (∀ r ∈ e6pRoots, ∀ w0 w1 : ℤ, ∀ α ∈ g1WeightSlice w0 w1,
      add8 r α ∈ e8Roots → add8 r α ∈ g1WeightSlice w0 w1) ∧
    (∀ α ∈ e8Roots, a2Cyc α = ⟨-α.x1, -α.x2, α.x0, α.x3, α.x4, α.x5, α.x6, α.x7⟩) ∧
    (∀ α ∈ e8Roots, a2Cyc (a2Cyc (a2Cyc α)) = α) ∧
    (∀ α ∈ g1WeightSlice (-1) 1,
      ipE8 a2s0 (a2Cyc α) = 0 ∧ ipE8 a2s1 (a2Cyc α) = -1 ∧ gradeMod3 v3 (a2Cyc α) = 1) ∧
    (∀ α ∈ g1WeightSlice 0 (-1),
      ipE8 a2s0 (a2Cyc α) = 1 ∧ ipE8 a2s1 (a2Cyc α) = 0 ∧ gradeMod3 v3 (a2Cyc α) = 1) ∧
    (∀ α ∈ g1WeightSlice 1 0,
      ipE8 a2s0 (a2Cyc α) = -1 ∧ ipE8 a2s1 (a2Cyc α) = 1 ∧ gradeMod3 v3 (a2Cyc α) = 1) := by
  have he6 : e6pRoots.length = 72 := by
    unfold e6pRoots; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide
  have horth : ∀ α ∈ e6pRoots, ∀ β ∈ a2dRoots, ip4 α β = 0 := by
    intro α hα β hβ
    simp only [e6pRoots, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hα
    have hs0 : ip4 a2s0 α = 0 := hα.2.1
    have hs1 : ip4 a2s1 α = 0 := hα.2.2
    simp only [ip4, a2s0, a2s1] at hs0 hs1
    simp only [a2dRoots, List.mem_cons, List.not_mem_nil, or_false] at hβ
    rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold ip4; dsimp only; omega)
  have hcl0 : ∀ α ∈ grade3Slice v3 0, ∀ β ∈ grade3Slice v3 0,
      add8 α β ∈ e8Roots → add8 α β ∈ grade3Slice v3 0 := by
    intro α hα β hβ hab
    simp only [grade3Slice, List.mem_filter, beq_iff_eq, gradeMod3] at hα hβ ⊢
    obtain ⟨ka, hka⟩ := (ip4_div4_all α hα.1).1
    obtain ⟨kb, hkb⟩ := (ip4_div4_all β hβ.1).1
    refine ⟨hab, ?_⟩
    unfold ipE8 at hα hβ ⊢; rw [ip4_add8_right, hka, hkb]; rw [hka] at hα; rw [hkb] at hβ; omega
  have hcl_sl : ∀ r ∈ e6pRoots, ∀ w0 w1 : ℤ, ∀ α ∈ g1WeightSlice w0 w1,
      add8 r α ∈ e8Roots → add8 r α ∈ g1WeightSlice w0 w1 := by
    intro r hr w0 w1 α hα hra
    simp only [e6pRoots, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hr
    have hs0r : ip4 a2s0 r = 0 := hr.2.1
    have hs1r : ip4 a2s1 r = 0 := hr.2.2
    have hv3r : ip4 v3 r = 0 := by
      simp only [ip4, v3, a2s0, a2s1] at hs0r hs1r ⊢; omega
    simp only [g1WeightSlice, grade3Slice, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
      gradeMod3] at hα ⊢
    exact ⟨⟨hra, by unfold ipE8 at hα ⊢; rw [ip4_add8_right, hv3r, zero_add]; exact hα.1.2⟩,
      by unfold ipE8 at hα ⊢; rw [ip4_add8_right, hs0r, zero_add]; exact hα.2.1,
      by unfold ipE8 at hα ⊢; rw [ip4_add8_right, hs1r, zero_add]; exact hα.2.2⟩
  have hcyc_eq : ∀ α ∈ e8Roots,
      a2Cyc α = ⟨-α.x1, -α.x2, α.x0, α.x3, α.x4, α.x5, α.x6, α.x7⟩ := by
    intro α hα
    obtain ⟨k0, hk0⟩ := (ip4_div4_all α hα).2.1
    obtain ⟨k1, hk1⟩ := (ip4_div4_all α hα).2.2.1
    simp only [ip4, a2s0, a2s1] at hk0 hk1
    unfold a2Cyc refl8 sub8 add8 neg8 smul8 ip4 a2s0 a2s1
    ext <;> dsimp only <;> omega
  have hcyc3 : ∀ α ∈ e8Roots, a2Cyc (a2Cyc (a2Cyc α)) = α := by
    intro α hα
    have h1 := hcyc_eq α hα
    have hd : ∀ u : R8,
        (u.x0 - u.x2) % 2 = 0 → (u.x1 + u.x2) % 2 = 0 →
        a2Cyc u = ⟨-u.x1, -u.x2, u.x0, u.x3, u.x4, u.x5, u.x6, u.x7⟩ := by
      intro u hu0 hu1; unfold a2Cyc refl8 sub8 add8 neg8 smul8 ip4 a2s0 a2s1
      ext <;> dsimp only <;> omega
    obtain ⟨k0, hk0⟩ := (ip4_div4_all α hα).2.1
    obtain ⟨k1, hk1⟩ := (ip4_div4_all α hα).2.2.1
    simp only [ip4, a2s0, a2s1] at hk0 hk1
    have h2 : a2Cyc (a2Cyc α) = ⟨α.x2, -α.x0, -α.x1, α.x3, α.x4, α.x5, α.x6, α.x7⟩ := by
      rw [h1, hd _ (by dsimp only; omega) (by dsimp only; omega)]; ext <;> dsimp only; omega
    rw [h2, hd _ (by dsimp only; omega) (by dsimp only; omega)]; ext <;> dsimp only <;> omega
  have hcyc_step : ∀ w0 w1 : ℤ, ∀ α ∈ g1WeightSlice w0 w1,
      ipE8 a2s0 (a2Cyc α) = -w0 - w1 ∧ ipE8 a2s1 (a2Cyc α) = w0 ∧
      gradeMod3 v3 (a2Cyc α) = 1 := by
    intro w0 w1 α hα
    simp only [g1WeightSlice, grade3Slice, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
      gradeMod3] at hα
    obtain ⟨kv, hkv⟩ := (ip4_div4_all α hα.1.1).1
    obtain ⟨k0, hk0⟩ := (ip4_div4_all α hα.1.1).2.1
    obtain ⟨k1, hk1⟩ := (ip4_div4_all α hα.1.1).2.2.1
    have hvw : kv = k0 + 2 * k1 := by
      simp only [ip4, v3, a2s0, a2s1] at hkv hk0 hk1; omega
    have hw0 : k0 = w0 := by unfold ipE8 at hα; rw [hk0] at hα; omega
    have hw1 : k1 = w1 := by unfold ipE8 at hα; rw [hk1] at hα; omega
    have hg1 : kv % 3 = 1 := by unfold ipE8 at hα; rw [hkv] at hα; omega
    rw [hcyc_eq α hα.1.1]
    simp only [ip4, a2s0, a2s1] at hk0 hk1
    simp only [ipE8, gradeMod3, ip4, v3, a2s0, a2s1]
    exact ⟨by omega, by omega, by omega⟩
  exact ⟨by rw [he6]; decide, horth, hcl0, hcl_sl, hcyc_eq, hcyc3,
    fun α hα => by have := hcyc_step (-1) 1 α hα; omega,
    fun α hα => by have := hcyc_step 0 (-1) α hα; omega,
    fun α hα => by have := hcyc_step 1 0 α hα; omega⟩

/--
**Proved:** Kac-label-2 vector-like controls inside `e8Roots`:
- `ω₈` (`E₇ × A₁`): `grade 0 = 128` (`126` orthogonal + `2` equal to `±ω₈`), `grade 1 = 112`
  (`-1: 56, +1: 56`), strictly self-conjugate (`χ = 0`).
- `ω₁` (`D₈`): `grade 0 = 112`, `grade 1 = 128` (`-1: 64, +1: 64`), self-conjugate (`χ = 0`).

**Intuition:** Both Kac-label-2 order-2 gradings of `E₈` yield strictly negation-closed
odd eigenspaces and therefore vanish in chiral index, contrasting with Kac-label-3 `v₃`.
-/
@[unconditional]
theorem kac2_controls_e7a1_and_d8_self_conjugate :
    (grade2Slice omega8 0).length = 128 ∧ (grade2Slice omega8 1).length = 112 ∧
    e8Roots.countP (fun α => ipE8 omega8 α == 0) = 126 ∧
    e8Roots.countP (fun α => ipE8 omega8 α == -2 || ipE8 omega8 α == 2) = 2 ∧
    e8Roots.countP (fun α => ipE8 omega8 α == -1) = 56 ∧
    e8Roots.countP (fun α => ipE8 omega8 α == 1) = 56 ∧
    (∀ α ∈ grade2Slice omega8 1, neg8 α ∈ grade2Slice omega8 1) ∧
    (grade2Slice omega1 0).length = 112 ∧ (grade2Slice omega1 1).length = 128 ∧
    e8Roots.countP (fun α => ipE8 omega1 α == -1) = 64 ∧
    e8Roots.countP (fun α => ipE8 omega1 α == 1) = 64 ∧
    (∀ α ∈ grade2Slice omega1 1, neg8 α ∈ grade2Slice omega1 1) := by
  have hneg_valid := e8_roots_240_valid.2.2.2.2.2
  have hsc8 : ∀ α ∈ grade2Slice omega8 1, neg8 α ∈ grade2Slice omega8 1 := fun α hα => by
    simp only [grade2Slice, List.mem_filter, beq_iff_eq, gradeMod2] at hα ⊢
    obtain ⟨k, hk⟩ := (ip4_div4_all α hα.1).2.2.2.1
    exact ⟨hneg_valid α hα.1, by unfold ipE8 at hα ⊢; rw [ip4_neg8_right, hk]; rw [hk] at hα; omega⟩
  have hsc1 : ∀ α ∈ grade2Slice omega1 1, neg8 α ∈ grade2Slice omega1 1 := fun α hα => by
    simp only [grade2Slice, List.mem_filter, beq_iff_eq, gradeMod2] at hα ⊢
    obtain ⟨k, hk⟩ := (ip4_div4_all α hα.1).2.2.2.2
    exact ⟨hneg_valid α hα.1, by unfold ipE8 at hα ⊢; rw [ip4_neg8_right, hk]; rw [hk] at hα; omega⟩
  exact ⟨by unfold grade2Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide,
    by unfold grade2Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide,
    by rw [e8_countP_eq_slices]; decide, by rw [e8_countP_eq_slices]; decide,
    by rw [e8_countP_eq_slices]; decide, by rw [e8_countP_eq_slices]; decide, hsc8,
    by unfold grade2Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide,
    by unfold grade2Slice; rw [← List.countP_eq_length_filter, e8_countP_eq_slices]; decide,
    by rw [e8_countP_eq_slices]; decide, by rw [e8_countP_eq_slices]; decide, hsc1⟩

/-!
## Section 3: Ibáñez–Ross Discrete `ℤ₃` / `B₃` Anomaly Theorem (`∀ Ng : ℕ`)
-/

/--
Baryon triality `B₃` charges mod `3` on `(Q, u^c, d^c, L, e^c, ν^c, H_u, H_d)`.
-/
def b3Q : ℤ := 0
def b3u : ℤ := 2
def b3d : ℤ := 1
def b3L : ℤ := 2
def b3e : ℤ := 2
def b3nu : ℤ := 0
def b3Hu : ℤ := 1
def b3Hd : ℤ := 2

def anomA33 (Ng : ℕ) (qQ qu qd : ℤ) : ℤ := (Ng : ℤ) * (2 * qQ + qu + qd)
def anomA22 (Ng : ℕ) (qQ qL : ℤ) : ℤ := (Ng : ℤ) * (3 * qQ + qL)
def anomAgrav (Ng : ℕ) (qQ qu qd qL qe : ℤ) : ℤ :=
  (Ng : ℤ) * (6 * qQ + 3 * qu + 3 * qd + 2 * qL + qe)
def anomAZZZ (Ng : ℕ) (qQ qu qd qL qe : ℤ) : ℤ :=
  (Ng : ℤ) * (6 * qQ ^ 3 + 3 * qu ^ 3 + 3 * qd ^ 3 + 2 * qL ^ 3 + qe ^ 3)

/--
**Proved:** Under `B₃ = (0, 2, 1, 2, 2, 0; 1, 2)` mod `3`, all Yukawa, `μ`, and Weinberg
operators vanish mod `3`, while all `ΔB = 1` operators (`QQQL = 2`,
`u^c u^c d^c e^c = 1`, `u^c d^c d^c = 1`) are nonzero mod `3`; shifting `H_u ↦ H_u + 1`
breaks `Q u^c H_u`.

**Intuition:** Baryon triality preserves all allowed mass and Yukawa couplings while
forbidding baryon-number-violating dimension-4 and dimension-5 operators.
-/
@[unconditional]
theorem b3_selection_rules_and_proton_stability :
    (b3Q + b3u + b3Hu) % 3 = 0 ∧ (b3Q + b3d + b3Hd) % 3 = 0 ∧
    (b3L + b3e + b3Hd) % 3 = 0 ∧ (b3L + b3nu + b3Hu) % 3 = 0 ∧
    (b3Hu + b3Hd) % 3 = 0 ∧ (2 * b3L + 2 * b3Hu) % 3 = 0 ∧
    (3 * b3Q + b3L) % 3 = 2 ∧ (2 * b3u + b3d + b3e) % 3 = 1 ∧
    (b3u + 2 * b3d) % 3 = 1 ∧ (b3Q + b3u + (b3Hu + 1)) % 3 ≠ 0 := by decide

/--
**Proved:** Representative-shift invariance of `anomAZZZ` mod `9` under `q_i ↦ q_i + 3 k_i`
for every `Ng : ℕ` and arbitrary integers `q_i, k_i : ℤ`.

**Intuition:** Ensures the cubic `ℤ₃³` anomaly condition modulo `9` depends only on the
residue classes of the charges modulo `3`.
-/
@[unconditional]
theorem anomAZZZ_shift_invariant_mod9 (Ng : ℕ) (qQ qu qd qL qe kQ ku kd kL ke : ℤ) :
    anomAZZZ Ng (qQ + 3 * kQ) (qu + 3 * ku) (qd + 3 * kd) (qL + 3 * kL) (qe + 3 * ke) % 9 =
    anomAZZZ Ng qQ qu qd qL qe % 9 := by
  unfold anomAZZZ
  suffices h :
      (Ng : ℤ) * (6 * (qQ + 3 * kQ) ^ 3 + 3 * (qu + 3 * ku) ^ 3 + 3 * (qd + 3 * kd) ^ 3 +
        2 * (qL + 3 * kL) ^ 3 + (qe + 3 * ke) ^ 3) -
      (Ng : ℤ) * (6 * qQ ^ 3 + 3 * qu ^ 3 + 3 * qd ^ 3 + 2 * qL ^ 3 + qe ^ 3) =
      9 * ((Ng : ℤ) * (6 * (qQ ^ 2 * kQ + 3 * qQ * kQ ^ 2 + 3 * kQ ^ 3) +
        3 * (qu ^ 2 * ku + 3 * qu * ku ^ 2 + 3 * ku ^ 3) +
        3 * (qd ^ 2 * kd + 3 * qd * kd ^ 2 + 3 * kd ^ 3) +
        2 * (qL ^ 2 * kL + 3 * qL * kL ^ 2 + 3 * kL ^ 3) +
        (qe ^ 2 * ke + 3 * qe * ke ^ 2 + 3 * ke ^ 3))) by omega
  ring

/--
**Proved:** Exact Ibáñez–Ross `B₃` anomaly theorem for all `Ng : ℕ`:
`A₃₃ = 3 Ng`, `A₂₂ = 2 Ng`, `A_grav = 15 Ng`, `A_ZZZ = 51 Ng`, and each of `A₂₂ % 3 = 0`,
linear cancellation, Green–Schwarz universality, and `A_ZZZ % 9 = 0` holds iff `3 ∣ Ng`.

**Intuition:** Every anomaly-cancellation criterion for baryon triality `B₃` selects `3 ∣ N_g`.
-/
@[unconditional]
theorem ibanez_ross_b3_anomaly_iff_dvd3 (Ng : ℕ) :
    anomA33 Ng b3Q b3u b3d = 3 * (Ng : ℤ) ∧
    anomA22 Ng b3Q b3L = 2 * (Ng : ℤ) ∧
    anomAgrav Ng b3Q b3u b3d b3L b3e = 15 * (Ng : ℤ) ∧
    anomAZZZ Ng b3Q b3u b3d b3L b3e = 51 * (Ng : ℤ) ∧
    (anomA22 Ng b3Q b3L % 3 = 0 ↔ 3 ∣ Ng) ∧
    ((anomA33 Ng b3Q b3u b3d % 3 = 0 ∧ anomA22 Ng b3Q b3L % 3 = 0 ∧
        anomAgrav Ng b3Q b3u b3d b3L b3e % 3 = 0) ↔ 3 ∣ Ng) ∧
    ((anomA33 Ng b3Q b3u b3d % 3 = anomA22 Ng b3Q b3L % 3 ∧
        anomA22 Ng b3Q b3L % 3 = anomAgrav Ng b3Q b3u b3d b3L b3e % 3) ↔ 3 ∣ Ng) ∧
    (anomAZZZ Ng b3Q b3u b3d b3L b3e % 9 = 0 ↔ 3 ∣ Ng) := by
  have h33 : anomA33 Ng b3Q b3u b3d = 3 * (Ng : ℤ) := by unfold anomA33 b3Q b3u b3d; ring
  have h22 : anomA22 Ng b3Q b3L = 2 * (Ng : ℤ) := by unfold anomA22 b3Q b3L; ring
  have hgr : anomAgrav Ng b3Q b3u b3d b3L b3e = 15 * (Ng : ℤ) := by
    unfold anomAgrav b3Q b3u b3d b3L b3e; ring
  have hzz : anomAZZZ Ng b3Q b3u b3d b3L b3e = 51 * (Ng : ℤ) := by
    unfold anomAZZZ b3Q b3u b3d b3L b3e; ring
  exact ⟨h33, h22, hgr, hzz, by rw [h22]; omega, by rw [h33, h22, hgr]; omega,
    by rw [h33, h22, hgr]; omega, by rw [hzz]; omega⟩

/--
**Proved:** Complete `ℤ₃²` classification (no `ν^c`) across all `9` Yukawa-preserving
families `(a, b) ∈ Fin 3 × Fin 3`: all `9` survive iff `3 ∣ Ng`, and only `(0, 0)`
survives iff `¬ 3 ∣ Ng`.

**Intuition:** Shows that the entire nontrivial family of Yukawa-preserving `ℤ₃` symmetries
requires `3 ∣ N_g` for anomaly cancellation.
-/
@[unconditional]
theorem ibanez_ross_full_z3sq_classification (Ng : ℕ) :
    let ok (a b : Fin 3) : Prop :=
      anomA33 Ng 0 (-(a : ℤ)) (a : ℤ) % 3 = 0 ∧
      anomA22 Ng 0 (b : ℤ) % 3 = 0 ∧
      anomAgrav Ng 0 (-(a : ℤ)) (a : ℤ) (b : ℤ) ((a : ℤ) - (b : ℤ)) % 3 = 0
    (3 ∣ Ng → ∀ a b : Fin 3, ok a b) ∧
    (¬ 3 ∣ Ng → ∀ a b : Fin 3, ok a b ↔ a = 0 ∧ b = 0) := by
  dsimp only
  constructor
  · rintro ⟨k, hk⟩ a b
    unfold anomA33 anomA22 anomAgrav
    rw [hk, Nat.cast_mul, Nat.cast_ofNat]
    have hmul3 : ∀ x : ℤ, 3 * (k : ℤ) * x % 3 = 0 := fun x => by
      rw [mul_assoc]; exact Int.mul_emod_right 3 ((k : ℤ) * x)
    exact ⟨hmul3 _, hmul3 _, hmul3 _⟩
  · intro hnd a b
    unfold anomA33 anomA22 anomAgrav
    fin_cases a <;> fin_cases b <;> dsimp only <;> norm_num <;> omega

/-!
## Section 4: Master Headline Theorem
-/

/--
**Proved:** Unconditional (`𝒱 = ∅`) synthesis theorem combining the universal `ZMod m`
parity dichotomy, unique minimality of `m = 3`, `‖ω - ω²‖ = √3`, the exact `240`-root
`E₈ → E₆' × A₂(D)` partition (`78 = 72 + 6`, `81 = 3 × 27`, `81 = -grade 1`, `432`
vanishing cross inner products, zero `27̄` roots in grade `1`), Kac-2 vector-like controls
(`ω₈`: `128 + 112`, `ω₁`: `112 + 128`), and Ibáñez–Ross `B₃` anomaly selection of `3 ∣ Ng`
(`A₂₂`, Green–Schwarz, and cubic `mod 9`).

**Intuition:** Establishes the exact discrete algebraic core distinguishing chiral order-3
projection (`E₆' × A₂(D)`, `B₃`) from vector-like order-2 involutions (`χ = 0`).
-/
@[unconditional]
theorem order3_e6_a2_chiral_3gen_and_order2_nogo_headline :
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
      (anomAZZZ Ng b3Q b3u b3d b3L b3e % 9 = 0 ↔ 3 ∣ Ng)) := by
  obtain ⟨hg0, hg1, hg2, he6, ha2, hsa, hsb, hsc, _, _, _, _, hno27b, _⟩ :=
    kac3_mod3_partition_and_chiral_slices
  obtain ⟨_, horth, _⟩ := e6p_a2d_orthogonality_closure_and_3cycle
  obtain ⟨hw8_0, hw8_1, _, _, _, _, _, hw1_0, hw1_1, _⟩ := kac2_controls_e7a1_and_d8_self_conjugate
  obtain ⟨h2, h3, _⟩ := m3_unique_minimal_conjugate_pair
  refine ⟨⟨fun m hm => zmod_self_conj_parity_dichotomy m hm, h2, h3,
      omega_primitive_cube_root_separation.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hg0, hg1, hg2, he6, ha2, hsa, hsb, hsc, horth, hno27b, hw8_0, hw8_1, hw1_0, hw1_1⟩,
    fun Ng => by
      obtain ⟨_, _, _, _, ha22, _, hgs, hzz⟩ := ibanez_ross_b3_anomaly_iff_dvd3 Ng
      exact ⟨ha22, hgs, hzz⟩⟩

end UniversalRelativityCert.Physics.Order3E6A2ChiralThreeGenAndOrder2NoGo
