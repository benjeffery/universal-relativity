import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
import UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes

set_option autoImplicit false

/-!
# `W_{70k}^{(7,{3,7})}` Analytic Reduction, `M = 110k` Torsion Tower & Weil Fourfold Probe

**Proved:**
Unconditional (`𝒱 = ∅`) standalone formalization importing
`UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy` and
`UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes`:
1. **Analytical `∀ M` reduction of `W_M^{(7,{3,7})}` on `isHodge M 2`:**
   For every `M` with `7 ∣ M`, factored as `M = 3^{v₃} · 7^{v₇} · B` (`1 ≤ v₇`,
   `Nat.Coprime B 21`, `M₀ = 3^{v₃} · 7^{v₇}`):
   - Proves exact equivalence `inW737 M v₇ B x ↔ B ∣ x ∧ inW737 M₀ v₇ 1 (x / B)` alongside the
     order characterization `7 ∣ ordMod M x ∧ ordMod M x ∣ M₀`.
   - Proves `|I| = 0` yields `countW737 = 0`, `|I| = 3` is impossible whenever `∑ s_i ≡ 0 (mod M)`,
     and `|I| = 4` reduces identically (via CRT unit lifting) to `isHodge M₀ 2`, `pairFree M₀`,
     and `countW737 M₀ v₇ 1`.
   - Proves negation invariance of `W_M^{(7,{3,7})}` and even parity (`∈ {0, 2, 4}`) on every
     zero-sum-pair 4-tuple for all `M`.
   - Proves analytically that all three infinite pair-free families (`Fam1`, `Fam2` for `2 ∣ M`;
     `Fam3` for `3 ∣ M`) have strictly even `countW737` (`∈ {0, 2}` for `Fam1, Fam2`, `∈ {0, 4}`
     for `Fam3`) for **all** `M` with `7 ∣ M`.
   - Proves the `M₀ = 7` base case: zero pair-free `isHodge 7 2` surfaces exist.
2. **Exact `M = 110` identities, functorial `∀ k ≥ 1` lifts (`M = 110k`), and negative control:**
   - Proves the exact 3-term `ℤ`-identity `orbA110 - orbB110 = R(24) + R(48) - H4(31,48,55,86)`
     (zero `HD` terms), plus the exact 26-term `2 · orbA110` (`HD`), 26-term `2 · orbA110`
     (`HD_notail`), and 25-term `2 · orbB110` (`HD`) integer identities.
   - Verifies every referenced `H4` (17 distinct tuples) satisfies `isHodge 110 2 ∧ pairFree 110`
     and pairs to `0 : ZMod 2` against `w110Vec`.
   - Lifts all four identities functorially to **all** `k ≥ 1` via `scaleVecZ k`.
   - Combines with `w110Vec` at `k = 1` to establish unconditional exact order-`2` torsion on
     both `orbA110` and `orbB110` relative to `span_ℤ(R, HD, h4All110)` (and `HD_notail` for
     `orbA110`).
   - Proves the explicit honesty negative control that the naive point-lift `2 • w110Supp` at
     `M = 220` (`k = 2`) fails to vanish mod `2` on `HD(2, 23)` and `HD_notail(2, 23)`.
3. **Algebraic Weil-type fourfold character distinction (`K = ℚ(√-d)`):**
   - Proves the exact quadratic multiplication formula `α⁴ = (a⁴ - 6 d a² b² + d² b⁴,
     4 a³ b - 4 d a b³)` versus `N_{K/ℚ}(α)² = ((a² + d b²)², 0)`.
   - Evaluates explicitly at `α = 1 + √-d` for `d ∈ {1, 3, 7}`:
     `(-4, 0) ≠ (4, 0)`, `(-8, -8) ≠ (16, 0)`, and `(8, -24) ≠ (64, 0)`.
   - Proves for **every** `ℚ`-vector space `V`, every `T : V →ₗ[ℚ] V`, and every `d > 0`
     (in particular `d ∈ {1, 3, 7}`) that the `N(α)²`-eigenspace (`Div⁴_K`) and the `α⁴`-minimal
     polynomial kernel (`W_K`) intersect trivially (`div4 ⊓ weil = ⊥`), because the resultant
     evaluation equals `16 d (1 + d)² > 0`.

**Intuition:**
Reduces the `W_{70k}^{(7,{3,7})}` vanishing problem analytically to `M₀ = 3^{v₃} 7^{v₇}` and
sporadic families, lifts the `M = 110` order-`2` torsion relations up the entire `110k` cover
tower while isolating why the naive `w110Supp` lift fails at `k = 2`, and cleanly separates the
Weil determinant character `α⁴` from the divisor character `N(α)²`.

* **Inputs:** Finite modular arithmetic and linear algebra over the integers and rationals.
* **Scope:** The Lean proof of exact order-`2` torsion at `M = 110` uses the 17-element family
  `h4All110`. The separate vanishing calculation uses all 108 elements of `H4_pf(110)`.
* **Verification status:** Moduli, character tuples, `w110Supp`, and quadratic field
  parameters `d ∈ {1, 3, 7}` are supplied explicitly.
-/

namespace UniversalRelativityCert.Frontiers.Hodge.W70kAllKAnalyticAndM110kTorsionTower

open scoped BigOperators
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
open UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes

/-! ## Part 1 — Analytical `∀ M` Reduction of `W_M^{(7,{3,7})}` on `isHodge M 2` -/

/-- Count of entries divisible by `B` (the subset `I = {i : B ∣ s_i}`). -/
def countI (B : ℕ) (s : Fin 4 → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 => B ∣ s i).card

/-- Count of entries whose residue modulo `M` lies in `W_M^{(7,{3,7})}`. -/
def countW737 (M a7 B : ℕ) (s : Fin 4 → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 => inW737 M a7 B (s i % M)).card

/--
**Proved:**
For any `M = 3^{v₃} · 7^{v₇} · B` with `Nat.Coprime B 21` and `1 ≤ x < M`, proves that
`inW737 M v₇ B x` holds iff `B ∣ x ∧ inW737 (3^{v₃} · 7^{v₇}) v₇ 1 (x / B)` and iff
`7 ∣ ordMod M x ∧ ordMod M x ∣ 3^{v₃} · 7^{v₇}`.

**Intuition:**
Dividing by the coprime factor `B` reduces membership in `W_M^{(7,{3,7})}` directly to the
`{3, 7}`-primary modulus `M₀ = 3^{v₃} · 7^{v₇}`.
-/
@[unconditional]
theorem w737_div_B_equiv {M v3 v7 B x : ℕ}
    (hM : M = 3 ^ v3 * 7 ^ v7 * B) (hB : Nat.Coprime B 21) (hx1 : 1 ≤ x) (hx2 : x < M) :
    (inW737 M v7 B x ↔ B ∣ x ∧ inW737 (3 ^ v3 * 7 ^ v7) v7 1 (x / B)) ∧
    (inW737 M v7 B x ↔ 7 ∣ ordMod M x ∧ ordMod M x ∣ 3 ^ v3 * 7 ^ v7) := by
  have hBpos : 0 < B := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hB
  refine ⟨⟨fun ⟨_, _, hBx, h7Bx⟩ => ?_, fun ⟨hBx, _, hlt, _, h7q⟩ => ?_⟩,
    inW737_iff_ordMod hM hB hx1 hx2⟩
  · obtain ⟨q, rfl⟩ := hBx
    rw [Nat.mul_div_right q hBpos]
    have hqpos : 1 ≤ q := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hx1
    have hqlt : q < 3 ^ v3 * 7 ^ v7 := by
      rw [hM, mul_comm _ B] at hx2; exact Nat.lt_of_mul_lt_mul_left hx2
    refine ⟨dvd_mul_right B q, hqpos, hqlt, one_dvd q, fun h7q => h7Bx ?_⟩
    rw [mul_one] at h7q; obtain ⟨t, rfl⟩ := h7q
    exact ⟨t, by ring⟩
  · obtain ⟨q, rfl⟩ := hBx
    rw [Nat.mul_div_right q hBpos] at hlt h7q
    refine ⟨hx1, hx2, dvd_mul_right B q, fun h7Bx => h7q ?_⟩
    rw [mul_one]
    obtain ⟨t, ht⟩ := h7Bx
    exact ⟨t, Nat.eq_of_mul_eq_mul_left hBpos (by linarith)⟩

/--
**Proved:**
Every positive `M` divisible by `7` admits a factorization `M = 3^{v₃} · 7^{v₇} · B` with
`1 ≤ v₇` and `Nat.Coprime B 21` for which both equivalences of `w737_div_B_equiv` hold on all
`1 ≤ x < M`.

**Intuition:**
Packages the canonical `{3, 7}`-primary splitting of `M` together with its `W_M^{(7,{3,7})}`
reduction.
-/
@[unconditional]
theorem w737_exists_factor_div_B {M : ℕ} (hMpos : 0 < M) (h7 : 7 ∣ M) :
    ∃ v3 v7 B : ℕ, M = 3 ^ v3 * 7 ^ v7 * B ∧ 1 ≤ v7 ∧ Nat.Coprime B 21 ∧
      ∀ x : ℕ, 1 ≤ x → x < M →
        (inW737 M v7 B x ↔ B ∣ x ∧ inW737 (3 ^ v3 * 7 ^ v7) v7 1 (x / B)) ∧
        (inW737 M v7 B x ↔ 7 ∣ ordMod M x ∧ ordMod M x ∣ 3 ^ v3 * 7 ^ v7) := by
  obtain ⟨v3, v7, B, hM, hv7, hB⟩ := exists_factor_3_7 hMpos h7
  exact ⟨v3, v7, B, hM, hv7, hB, fun _ hx1 hx2 => w737_div_B_equiv hM hB hx1 hx2⟩

/--
**Proved:**
For any `M = 3^{v₃} · 7^{v₇} · B` with `0 < M` and any `s : Fin 4 → ℕ`, if `countI B s = 0`
then `countW737 M v₇ B s = 0`.

**Intuition:**
If no entry of the 4-tuple is divisible by `B`, the tuple misses `W_M^{(7,{3,7})}` entirely.
-/
@[unconditional]
theorem w737_cardI_zero {M v3 v7 B : ℕ} {s : Fin 4 → ℕ}
    (hM : M = 3 ^ v3 * 7 ^ v7 * B) (hMpos : 0 < M) (hI : countI B s = 0) :
    countW737 M v7 B s = 0 := by
  have hnone : ∀ i : Fin 4, ¬ B ∣ s i := fun i h => by
    have : i ∈ Finset.univ.filter fun j : Fin 4 => B ∣ s j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    have hpos := Finset.card_pos.mpr ⟨i, this⟩
    unfold countI at hI; omega
  rw [countW737, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hw
  exact hnone i ((inW737_mod_iff hM hMpos).mp hw).1

/--
**Proved:**
Whenever `B ∣ M` and `(∑ i : Fin 4, s i) % M = 0`, we have `countI B s ≠ 3`.

**Intuition:**
If three entries of a zero-sum 4-tuple are divisible by `B`, the fourth must be as well.
-/
@[unconditional]
theorem w737_cardI_three_impossible {M B : ℕ} {s : Fin 4 → ℕ}
    (hBM : B ∣ M) (hsum : (∑ i : Fin 4, s i) % M = 0) :
    countI B s ≠ 3 := by
  intro h3
  set S := Finset.univ.filter fun i : Fin 4 => B ∣ s i
  have hSc : Sᶜ.card = 1 := by
    have := Finset.card_add_card_compl S
    change S.card = 3 at h3; simp only [Fintype.card_fin] at this; omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hSc
  have hnotj : ¬ B ∣ s j := by
    have : j ∈ Sᶜ := hj ▸ Finset.mem_singleton_self j
    simpa [S] using this
  have hrest : ∀ i ∈ Finset.univ.erase j, B ∣ s i := fun i hi => by
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    by_contra hni
    have : i ∈ Sᶜ := by simp [S, hni]
    rw [hj, Finset.mem_singleton] at this
    exact hne this
  have hBsum : B ∣ ∑ i : Fin 4, s i := hBM.trans (Nat.dvd_of_mod_eq_zero hsum)
  have hBerase : B ∣ ∑ i ∈ Finset.univ.erase j, s i := Finset.dvd_sum hrest
  have hsplit : ∑ i : Fin 4, s i = s j + ∑ i ∈ Finset.univ.erase j, s i :=
    (Finset.add_sum_erase Finset.univ s (Finset.mem_univ j)).symm
  rw [hsplit] at hBsum
  exact hnotj ((Nat.dvd_add_left hBerase).mp hBsum)

/--
**Proved:**
For `M = 3^{v₃} · 7^{v₇} · B` with `Nat.Coprime B 21` and `countI B s = 4`, the predicates
`isHodge M 2 s`, `pairFree M s`, and the count `countW737 M v₇ B s` agree identically with
`isHodge M₀ 2 (s / B)`, `pairFree M₀ (s / B)`, and `countW737 M₀ v₇ 1 (s / B)`, where
`M₀ = 3^{v₃} · 7^{v₇}`.

**Intuition:**
Using CRT unit lifting, a 4-tuple wholly divisible by `B` descends without loss to the
`{3, 7}`-primary modulus `M₀`.
-/
@[unconditional]
theorem w737_cardI_four_reduces_to_M0 {M v3 v7 B : ℕ} {s : Fin 4 → ℕ}
    (hM : M = 3 ^ v3 * 7 ^ v7 * B) (hB : Nat.Coprime B 21) (hI : countI B s = 4) :
    (isHodge M 2 s ↔ isHodge (3 ^ v3 * 7 ^ v7) 2 (fun i => s i / B)) ∧
    (pairFree M s ↔ pairFree (3 ^ v3 * 7 ^ v7) (fun i => s i / B)) ∧
    countW737 M v7 B s = countW737 (3 ^ v3 * 7 ^ v7) v7 1 (fun i => s i / B) := by
  set M0 := 3 ^ v3 * 7 ^ v7
  have hBpos : 0 < B := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hB
  have hM0pos : 0 < M0 := Nat.mul_pos (by positivity) (by positivity)
  have hMpos : 0 < M := hM ▸ Nat.mul_pos hM0pos hBpos
  have hall : ∀ i : Fin 4, B ∣ s i := fun i => by
    have hEq : (Finset.univ.filter fun j : Fin 4 => B ∣ s j) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [countI] using hI)
    have hmem : i ∈ Finset.univ.filter fun j : Fin 4 => B ∣ s j := by
      rw [hEq]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hmem).2
  let s' : Fin 4 → ℕ := fun i => s i / B
  have hse : ∀ i : Fin 4, s i = B * s' i := fun i => (Nat.mul_div_cancel' (hall i)).symm
  have hM' : M = B * M0 := by rw [hM, mul_comm]
  have hcop : Nat.Coprime M0 B :=
    (((hB.coprime_dvd_right (by decide : 3 ∣ 21)).symm.pow_left v3).mul_left
      ((hB.coprime_dvd_right (by decide : 7 ∣ 21)).symm.pow_left v7))
  have hhodge : isHodge M 2 s ↔ isHodge M0 2 s' := by
    refine ⟨fun ⟨_, hnz, hsum, hres⟩ => ⟨hM0pos, ?_, ?_, ?_⟩, fun hs' => ?_⟩
    · intro i hi
      exact hnz i (by rw [hse i, hM', Nat.mul_mod_mul_left, hi, mul_zero])
    · have : (∑ i : Fin 4, s i) = B * ∑ i : Fin 4, s' i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hse i
      rw [this, hM', Nat.mul_mod_mul_left] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left hBpos.ne'
    · intro t0 ht0
      have hc := Nat.chineseRemainder hcop t0 1
      set t := hc.val
      have htM0 : Nat.Coprime t M0 := by
        rw [Nat.Coprime, Nat.gcd_comm t M0, Nat.gcd_rec M0 t,
            show t % M0 = t0 % M0 from hc.property.1, ← Nat.gcd_rec M0 t0, Nat.gcd_comm]; exact ht0
      have htB : Nat.Coprime t B := by
        rw [Nat.Coprime, Nat.gcd_comm t B, Nat.gcd_rec B t,
            show t % B = 1 % B from hc.property.2, ← Nat.gcd_rec B 1, Nat.gcd_comm]
        exact Nat.coprime_one_left B
      have htM : Nat.Coprime t M := hM' ▸ htB.mul_right htM0
      have hrt : resSum M t s = B * resSum M0 t0 s' := by
        unfold resSum; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hse i, hM', show t * (B * s' i) = B * (t * s' i) by ring, Nat.mul_mod_mul_left]
        congr 1; rw [Nat.mul_mod, hc.property.1, ← Nat.mul_mod]
      have hval := hres t htM
      rw [hrt, hM'] at hval
      exact Nat.eq_of_mul_eq_mul_left hBpos (by linarith)
    · have hl := isHodge_mul_lift (c := B) hBpos hs'
      rw [← hM'] at hl
      convert hl using 1
      exact funext hse
  have hpf : pairFree M s ↔ pairFree M0 s' := by
    refine ⟨fun h i j hij hz => h i j hij ?_, fun h i j hij => ?_⟩
    · rw [hse i, hse j, ← Nat.mul_add, hM', Nat.mul_mod_mul_left, hz, mul_zero]
    · rw [hse i, hse j, ← Nat.mul_add, hM', Nat.mul_mod_mul_left]
      exact Nat.mul_ne_zero hBpos.ne' (h i j hij)
  have hcnt : countW737 M v7 B s = countW737 M0 v7 1 s' := by
    unfold countW737; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [inW737_mod_iff hM hMpos, inW737_mod_iff (by simp [M0] : M0 = 3 ^ v3 * 7 ^ v7 * 1) hM0pos]
    unfold inW737Mod
    rw [hse i, mul_one]
    refine ⟨fun ⟨_, hnd⟩ => ⟨one_dvd _, fun ⟨t, ht⟩ => hnd ⟨t, by rw [ht]; ring⟩⟩,
            fun ⟨_, hnd⟩ => ⟨dvd_mul_right B _, fun ⟨t, ht⟩ =>
              hnd ⟨t, Nat.eq_of_mul_eq_mul_left hBpos (by rw [ht]; ring)⟩⟩⟩
  exact ⟨hhodge, hpf, hcnt⟩

/--
**Proved:**
For `M = 3^{v₃} · 7^{v₇} · B` with `Nat.Coprime B 21` and `1 ≤ x < M`, proves
`inW737 M v₇ B (M - x) ↔ inW737 M v₇ B x`.

**Intuition:**
Negation modulo `M` preserves the additive order and therefore preserves `W_M^{(7,{3,7})}`.
-/
@[unconditional]
theorem w737_neg_invariant {M v3 v7 B x : ℕ}
    (hM : M = 3 ^ v3 * 7 ^ v7 * B) (hB : Nat.Coprime B 21) (hx1 : 1 ≤ x) (hx2 : x < M) :
    inW737 M v7 B (M - x) ↔ inW737 M v7 B x := by
  rw [inW737_iff_ordMod hM hB (by omega) (by omega), inW737_iff_ordMod hM hB hx1 hx2,
      ordMod_sub_self (le_of_lt hx2)]

/--
**Proved:**
For any `M = 3^{v₃} · 7^{v₇} · B` with `Nat.Coprime B 21` and any 4-tuple `s : Fin 4 → ℕ` with
`(∑ i : Fin 4, s i) % M = 0` containing a pair `i ≠ j` with `(s i + s j) % M = 0`, proves
`countW737 M v₇ B s % 2 = 0` and `countW737 M v₇ B s ∈ {0, 2, 4}`.

**Intuition:**
A zero-sum pair splits the 4-tuple into two negation pairs, each contributing `0` or `2` to the
`W_M^{(7,{3,7})}` count.
-/
@[unconditional]
theorem w737_zero_sum_pair_even {M v3 v7 B : ℕ} {s : Fin 4 → ℕ}
    (hM : M = 3 ^ v3 * 7 ^ v7 * B) (hB : Nat.Coprime B 21)
    (hsum : (∑ i : Fin 4, s i) % M = 0)
    (hpair : ∃ i j : Fin 4, i ≠ j ∧ (s i + s j) % M = 0) :
    countW737 M v7 B s % 2 = 0 ∧ countW737 M v7 B s ∈ ({0, 2, 4} : Finset ℕ) := by
  have hBpos : 0 < B := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hB
  have hMpos : 0 < M := hM ▸ Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hBpos
  have hneg_eq : ∀ a b : ℕ, (a + b) % M = 0 →
      (inW737 M v7 B (a % M) ↔ inW737 M v7 B (b % M)) := fun a b hab => by
    have hBM : B ∣ M := hM ▸ dvd_mul_left B _
    have h7BM : 7 ^ v7 * B ∣ M := hM ▸ (by ring : 3 ^ v3 * 7 ^ v7 * B = 3 ^ v3 * (7 ^ v7 * B)) ▸ dvd_mul_left _ _
    have hdM : M ∣ a + b := Nat.dvd_of_mod_eq_zero hab
    rw [inW737_mod_iff hM hMpos, inW737_mod_iff hM hMpos]
    unfold inW737Mod
    exact ⟨fun ⟨h1, h2⟩ => ⟨(Nat.dvd_add_right h1).mp (hBM.trans hdM),
            fun hb7 => h2 ((Nat.dvd_add_left hb7).mp (h7BM.trans hdM))⟩,
           fun ⟨h1, h2⟩ => ⟨(Nat.dvd_add_left h1).mp (hBM.trans hdM),
            fun ha7 => h2 ((Nat.dvd_add_right ha7).mp (h7BM.trans hdM))⟩⟩
  obtain ⟨i, j, hij, hAB⟩ := hpair
  have hrest_pair : ∀ k l : Fin 4, k ≠ l → k ≠ i → k ≠ j → l ≠ i → l ≠ j →
      (s k + s l) % M = 0 := fun k l hkl hki hkj hli hlj => by
    have hsum4 : s i + s j + (s k + s l) = ∑ m : Fin 4, s m := by
      have hsub : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm, hli.symm]),
              Finset.card_insert_of_notMem (by simp [hkj.symm, hlj.symm]),
              Finset.card_insert_of_notMem (by simp [hkl]), Finset.card_singleton]; decide)
      rw [← hsub, Finset.sum_insert (by simp [hij, hki.symm, hli.symm]),
          Finset.sum_insert (by simp [hkj.symm, hlj.symm]),
          Finset.sum_insert (by simp [hkl]), Finset.sum_singleton]; ring
    have hd1 : M ∣ s i + s j := Nat.dvd_of_mod_eq_zero hAB
    have hd2 : M ∣ s i + s j + (s k + s l) := hsum4 ▸ Nat.dvd_of_mod_eq_zero hsum
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right hd1).mp hd2)
  have hpair_card : ∀ k l : Fin 4,
      i ≠ j → k ≠ l → k ≠ i → k ≠ j → l ≠ i → l ≠ j →
      countW737 M v7 B s =
        (if inW737 M v7 B (s i % M) then 2 else 0) +
        (if inW737 M v7 B (s k % M) then 2 else 0) := fun k l hij' hkl hki hkj hli hlj => by
    have heq1 := hneg_eq (s i) (s j) hAB
    have heq2 := hneg_eq (s k) (s l) (hrest_pair k l hkl hki hkj hli hlj)
    have huniv : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} :=
      (Finset.eq_univ_of_card _ (by
        rw [Finset.card_insert_of_notMem (by simp [hij', hki.symm, hli.symm]),
            Finset.card_insert_of_notMem (by simp [hkj.symm, hlj.symm]),
            Finset.card_insert_of_notMem (by simp [hkl]), Finset.card_singleton]; decide)).symm
    unfold countW737
    rw [Finset.card_filter, huniv,
        Finset.sum_insert (by simp [hij', hki.symm, hli.symm]),
        Finset.sum_insert (by simp [hkj.symm, hlj.symm]),
        Finset.sum_insert (by simp [hkl]), Finset.sum_singleton]
    have h1 : (if inW737 M v7 B (s j % M) then (1 : ℕ) else 0) =
        if inW737 M v7 B (s i % M) then 1 else 0 := by simp [heq1]
    have h2 : (if inW737 M v7 B (s l % M) then (1 : ℕ) else 0) =
        if inW737 M v7 B (s k % M) then 1 else 0 := by simp [heq2]
    rw [h1, h2]
    by_cases hi : inW737 M v7 B (s i % M) <;> by_cases hk : inW737 M v7 B (s k % M) <;>
      simp [hi, hk]
  have hc : countW737 M v7 B s = 0 ∨ countW737 M v7 B s = 2 ∨ countW737 M v7 B s = 4 := by
    have hex : ∃ k l : Fin 4, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
        (first | exact ⟨2, 3, by decide⟩ | exact ⟨1, 3, by decide⟩ | exact ⟨1, 2, by decide⟩ |
                 exact ⟨0, 3, by decide⟩ | exact ⟨0, 2, by decide⟩ | exact ⟨0, 1, by decide⟩)
    obtain ⟨k, l, hkl, hki, hkj, hli, hlj⟩ := hex
    rw [hpair_card k l hij hkl hki hkj hli hlj]
    split_ifs <;> decide
  rcases hc with h | h | h <;> simp [h]

private lemma inW737Mod_mul_coprime {v7 B m x : ℕ}
    (hmB : Nat.Coprime m B) (hm7 : Nat.Coprime m 7) :
    inW737Mod v7 B (m * x) ↔ inW737Mod v7 B x := by
  have hm7B : Nat.Coprime m (7 ^ v7 * B) := (hm7.pow_right v7).mul_right hmB
  unfold inW737Mod
  rw [hmB.symm.dvd_mul_left, hm7B.symm.dvd_mul_left]

private lemma inW737Mod_neg_mod {M v3 v7 B x : ℕ}
    (hM : M = 3 ^ v3 * 7 ^ v7 * B) (hMpos : 0 < M) :
    inW737Mod v7 B ((M - x % M) % M) ↔ inW737Mod v7 B x := by
  have hBM : B ∣ M := hM ▸ dvd_mul_left B _
  have h7BM : 7 ^ v7 * B ∣ M := hM ▸ (by ring : 3 ^ v3 * 7 ^ v7 * B = 3 ^ v3 * (7 ^ v7 * B)) ▸ dvd_mul_left _ _
  unfold inW737Mod
  have hsub' : ∀ d : ℕ, d ∣ M → (d ∣ (M - x % M) % M ↔ d ∣ x) := fun d hd => by
    rw [Nat.dvd_mod_iff hd]
    have hle : x % M ≤ M := le_of_lt (Nat.mod_lt x hMpos)
    refine ⟨fun h => (Nat.dvd_mod_iff hd).mp ((show M - (M - x % M) = x % M by omega) ▸ Nat.dvd_sub hd h),
            fun h => Nat.dvd_sub hd ((Nat.dvd_mod_iff hd).mpr h)⟩
  rw [hsub' B hBM, hsub' (7 ^ v7 * B) h7BM]

private lemma half_split_pos {B M0 r : ℕ} (hBpos : 0 < B) (h2B : 2 ∣ B) (hM0odd : Odd M0) :
    ¬ (B ∣ r ∧ B ∣ r + M0 * (B / 2)) ∧ (B ∣ 2 * r → B ∣ r ∨ B ∣ r + M0 * (B / 2)) := by
  obtain ⟨b, rfl⟩ := h2B
  have hbpos : 0 < b := by omega
  simp only [Nat.mul_div_cancel_left b (by decide : 0 < 2)]
  refine ⟨fun ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩ => ?_, fun ⟨t, ht⟩ => ?_⟩
  · have h1 : b * M0 = b * (2 * (t2 - t1)) := by
      have : b * M0 + 2 * b * t1 = 2 * b * t2 := by linarith
      have hle : t1 ≤ t2 := by nlinarith
      zify [hle]; linarith
    have hev : M0 = 2 * (t2 - t1) := Nat.eq_of_mul_eq_mul_left hbpos h1
    obtain ⟨k, hk⟩ := hM0odd; omega
  · have hb : b ∣ r := ⟨t, by linarith⟩
    obtain ⟨q, rfl⟩ := hb
    rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨k, by ring⟩
    · obtain ⟨m, rfl⟩ := hM0odd
      exact Or.inr ⟨k + m + 1, by ring⟩

/-- First infinite pair-free `isHodge M 2` family (`2 ∣ M`). -/
def fam1 (M r : ℕ) : Fin 4 → ℕ := ![r, (r + M / 2) % M, M / 2, (M - (2 * r) % M) % M]
/-- Second infinite pair-free `isHodge M 2` family (`2 ∣ M`). -/
def fam2 (M s r : ℕ) : Fin 4 → ℕ := ![s, r, (r + M / 2) % M, (M - (2 * s) % M) % M]
/-- Third infinite pair-free `isHodge M 2` family (`3 ∣ M`). -/
def fam3 (M r : ℕ) : Fin 4 → ℕ := ![r, (r + M / 3) % M, (r + 2 * (M / 3)) % M, (M - (3 * r) % M) % M]

private lemma card_fin4_filter (p : Fin 4 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p 0 then 1 else 0) + (if p 1 then 1 else 0) +
      (if p 2 then 1 else 0) + (if p 3 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_four]

private lemma odd_M0 (v3 v7 : ℕ) : Odd (3 ^ v3 * 7 ^ v7) :=
  Odd.mul (Odd.pow (by decide)) (Odd.pow (by decide))

/--
**Proved:**
For every `M = 3^{v₃} · 7^{v₇} · B` with `Nat.Coprime B 21` and `2 ∣ M`, and every `r : ℕ`,
proves `countW737 M v₇ B (fam1 M r) ∈ {0, 2}` and `countW737 M v₇ B (fam1 M r) % 2 = 0`.

**Intuition:**
In `Fam1`, the half-period entry `M / 2` never lies in `W_M^{(7,{3,7})}` while the remaining
three entries enter in pairs controlled by `B ∣ r` versus `B ∣ r + M / 2`.
-/
@[unconditional]
theorem fam1_w737_even_all_M {M v3 v7 B : ℕ} (r : ℕ)
    (hM : M = 3 ^ v3 * 7 ^ v7 * B) (hB : Nat.Coprime B 21) (h2M : 2 ∣ M) :
    countW737 M v7 B (fam1 M r) ∈ ({0, 2} : Finset ℕ) ∧ countW737 M v7 B (fam1 M r) % 2 = 0 := by
  set M0 := 3 ^ v3 * 7 ^ v7
  have hBpos : 0 < B := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hB
  have hMpos : 0 < M := hM ▸ Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hBpos
  have hM0odd : Odd M0 := odd_M0 v3 v7
  have h2B : 2 ∣ B := by
    have hc : Nat.Coprime 2 M0 := (by decide : Nat.Coprime 2 3).pow_right v3 |>.mul_right
      ((by decide : Nat.Coprime 2 7).pow_right v7)
    exact hc.dvd_of_dvd_mul_left (hM ▸ h2M)
  have hhalf : M / 2 = M0 * (B / 2) := by
    obtain ⟨b, rfl⟩ := h2B
    rw [hM, show M0 * (2 * b) = 2 * (M0 * b) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have h7dvd : 7 ^ v7 ∣ M / 2 := by rw [hhalf]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h7_add : ∀ x, 7 ^ v7 ∣ x + M / 2 ↔ 7 ^ v7 ∣ x := fun x =>
    ⟨fun h => (Nat.dvd_add_left h7dvd).mp h, fun h => dvd_add h h7dvd⟩
  have h7_2 : ∀ x, 7 ^ v7 ∣ 2 * x ↔ 7 ^ v7 ∣ x := fun x =>
    ((by decide : Nat.Coprime 2 7).pow_right v7).symm.dvd_mul_left
  have hB7 : ∀ x, B ∣ x → (7 ^ v7 * B ∣ x ↔ 7 ^ v7 ∣ x) := fun x hBx =>
    ⟨fun h => (dvd_mul_right _ _).trans h,
     fun h7 => ((hB.coprime_dvd_right (by decide : 7 ∣ 21)).symm.pow_left v7).mul_dvd_of_dvd_of_dvd h7 hBx⟩
  have hsplit := half_split_pos (r := r) hBpos h2B hM0odd
  have hnot_half : ¬ B ∣ M / 2 := fun h => by
    have := hsplit.1; rw [hhalf] at h
    exact (half_split_pos (r := 0) hBpos h2B hM0odd).1 ⟨dvd_zero B, by simpa [hhalf] using h⟩
  have hrew : ∀ i : Fin 4, inW737 M v7 B (fam1 M r i % M) ↔ inW737Mod v7 B (fam1 M r i) :=
    fun i => inW737_mod_iff hM hMpos
  have hp0 : inW737Mod v7 B r ↔ B ∣ r ∧ ¬ 7 ^ v7 ∣ r := by
    unfold inW737Mod; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((hB7 r h1).mpr h)⟩,
                             fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((hB7 r h1).mp h)⟩⟩
  have hp1 : inW737Mod v7 B ((r + M / 2) % M) ↔ B ∣ r + M / 2 ∧ ¬ 7 ^ v7 ∣ r := by
    have hBM : B ∣ M := hM ▸ dvd_mul_left B _
    have h7BM : 7 ^ v7 * B ∣ M := hM ▸ (by ring : 3 ^ v3 * 7 ^ v7 * B = 3 ^ v3 * (7 ^ v7 * B)) ▸ dvd_mul_left _ _
    unfold inW737Mod; rw [Nat.dvd_mod_iff hBM, Nat.dvd_mod_iff h7BM]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((hB7 _ h1).mpr ((h7_add r).mpr h))⟩,
           fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((h7_add r).mp ((hB7 _ h1).mp h))⟩⟩
  have hp2 : ¬ inW737Mod v7 B (M / 2) := fun ⟨h, _⟩ => hnot_half h
  have hp3 : inW737Mod v7 B ((M - (2 * r) % M) % M) ↔ B ∣ 2 * r ∧ ¬ 7 ^ v7 ∣ r := by
    rw [inW737Mod_neg_mod hM hMpos]; unfold inW737Mod
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((hB7 _ h1).mpr ((h7_2 r).mpr h))⟩,
           fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((h7_2 r).mp ((hB7 _ h1).mp h))⟩⟩
  have hmem : countW737 M v7 B (fam1 M r) ∈ ({0, 2} : Finset ℕ) := by
    have heq : countW737 M v7 B (fam1 M r) =
        (if inW737Mod v7 B r then 1 else 0) +
        (if inW737Mod v7 B ((r + M / 2) % M) then 1 else 0) +
        (if inW737Mod v7 B (M / 2) then 1 else 0) +
        (if inW737Mod v7 B ((M - (2 * r) % M) % M) then 1 else 0) := by
      unfold countW737; rw [card_fin4_filter]
      have h0 : (if inW737 M v7 B (fam1 M r 0 % M) then 1 else 0) = if inW737Mod v7 B r then 1 else 0 :=
        if_congr (by simpa [fam1] using hrew 0) rfl rfl
      have h1 : (if inW737 M v7 B (fam1 M r 1 % M) then 1 else 0) = if inW737Mod v7 B ((r + M / 2) % M) then 1 else 0 :=
        if_congr (by simpa [fam1] using hrew 1) rfl rfl
      have h2 : (if inW737 M v7 B (fam1 M r 2 % M) then 1 else 0) = if inW737Mod v7 B (M / 2) then 1 else 0 :=
        if_congr (by simpa [fam1] using hrew 2) rfl rfl
      have h3 : (if inW737 M v7 B (fam1 M r 3 % M) then 1 else 0) = if inW737Mod v7 B ((M - (2 * r) % M) % M) then 1 else 0 :=
        if_congr (by simpa [fam1] using hrew 3) rfl rfl
      rw [h0, h1, h2, h3]
    rw [heq]
    simp only [hp0, hp1, hp2, hp3, ite_false]
    by_cases hBr : B ∣ r
    · have hBnr : ¬ B ∣ r + M / 2 := fun h => hsplit.1 ⟨hBr, by rwa [← hhalf]⟩
      have hB2r : B ∣ 2 * r := dvd_mul_of_dvd_right hBr 2
      by_cases h7r : 7 ^ v7 ∣ r <;> simp [hBr, hBnr, hB2r, h7r]
    · by_cases hBrm : B ∣ r + M / 2
      · have hB2r : B ∣ 2 * r := by
          have h1 : B ∣ 2 * (r + M / 2) := dvd_mul_of_dvd_right hBrm 2
          rw [mul_add, Nat.mul_div_cancel' h2M] at h1
          exact (Nat.dvd_add_left (hM ▸ dvd_mul_left B _)).mp h1
        by_cases h7r : 7 ^ v7 ∣ r <;> simp [hBr, hBrm, hB2r, h7r]
      · have hBn2r : ¬ B ∣ 2 * r := fun h2r => by
          rcases hsplit.2 h2r with h | h
          · exact hBr h
          · exact hBrm (by rwa [hhalf])
        simp [hBr, hBrm, hBn2r]
  refine ⟨hmem, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h <;> simp [h]

/--
**Proved:**
For every `M = 3^{v₃} · 7^{v₇} · B` with `Nat.Coprime B 21` and `2 ∣ M`, and every `s, r : ℕ`
satisfying `(2 * r) % M = (s + M / 2) % M`, proves `countW737 M v₇ B (fam2 M s r) ∈ {0, 2}`
and `countW737 M v₇ B (fam2 M s r) % 2 = 0`.

**Intuition:**
The congruence `2r ≡ s + M/2 (mod M)` locks the `7^{v₇}`-divisibility of all four entries
together and forces `B`-divisibility to occur on either `0` or `2` entries.
-/
@[unconditional]
theorem fam2_w737_even_all_M {M v3 v7 B : ℕ} (s r : ℕ)
    (hM : M = 3 ^ v3 * 7 ^ v7 * B) (hB : Nat.Coprime B 21) (h2M : 2 ∣ M)
    (hrel : (2 * r) % M = (s + M / 2) % M) :
    countW737 M v7 B (fam2 M s r) ∈ ({0, 2} : Finset ℕ) ∧ countW737 M v7 B (fam2 M s r) % 2 = 0 := by
  set M0 := 3 ^ v3 * 7 ^ v7
  have hBpos : 0 < B := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hB
  have hMpos : 0 < M := hM ▸ Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hBpos
  have hM0odd : Odd M0 := odd_M0 v3 v7
  have h2B : 2 ∣ B :=
    (((by decide : Nat.Coprime 2 3).pow_right v3).mul_right
      ((by decide : Nat.Coprime 2 7).pow_right v7)).dvd_of_dvd_mul_left (hM ▸ h2M)
  have hhalf : M / 2 = M0 * (B / 2) := by
    obtain ⟨b, rfl⟩ := h2B
    rw [hM, show M0 * (2 * b) = 2 * (M0 * b) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hBM : B ∣ M := hM ▸ dvd_mul_left B _
  have h7BM : 7 ^ v7 * B ∣ M := hM ▸ (by ring : 3 ^ v3 * 7 ^ v7 * B = 3 ^ v3 * (7 ^ v7 * B)) ▸ dvd_mul_left _ _
  have h7M : 7 ^ v7 ∣ M := (dvd_mul_right _ _).trans h7BM
  have h7dvd : 7 ^ v7 ∣ M / 2 := by rw [hhalf]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h7_add : ∀ x, 7 ^ v7 ∣ x + M / 2 ↔ 7 ^ v7 ∣ x := fun x =>
    ⟨fun h => (Nat.dvd_add_left h7dvd).mp h, fun h => dvd_add h h7dvd⟩
  have h7_2 : ∀ x, 7 ^ v7 ∣ 2 * x ↔ 7 ^ v7 ∣ x := fun x =>
    ((by decide : Nat.Coprime 2 7).pow_right v7).symm.dvd_mul_left
  have h7_eq : 7 ^ v7 ∣ r ↔ 7 ^ v7 ∣ s := by
    rw [← h7_2 r, ← Nat.dvd_mod_iff h7M, hrel, Nat.dvd_mod_iff h7M, h7_add s]
  have hB_2r : B ∣ 2 * r ↔ B ∣ s + M / 2 := by
    rw [← Nat.dvd_mod_iff hBM, hrel, Nat.dvd_mod_iff hBM]
  have hB7 : ∀ x, B ∣ x → (7 ^ v7 * B ∣ x ↔ 7 ^ v7 ∣ x) := fun x hBx =>
    ⟨fun h => (dvd_mul_right _ _).trans h,
     fun h7 => ((hB.coprime_dvd_right (by decide : 7 ∣ 21)).symm.pow_left v7).mul_dvd_of_dvd_of_dvd h7 hBx⟩
  have hsplit_r := half_split_pos (r := r) hBpos h2B hM0odd
  have hsplit_s := half_split_pos (r := s) hBpos h2B hM0odd
  have hnot_half : ¬ B ∣ M / 2 := fun h =>
    (half_split_pos (r := 0) hBpos h2B hM0odd).1 ⟨dvd_zero B, by simpa [hhalf] using h⟩
  have hrew : ∀ i : Fin 4, inW737 M v7 B (fam2 M s r i % M) ↔ inW737Mod v7 B (fam2 M s r i) :=
    fun i => inW737_mod_iff hM hMpos
  have hp0 : inW737Mod v7 B s ↔ B ∣ s ∧ ¬ 7 ^ v7 ∣ s := by
    unfold inW737Mod; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((hB7 s h1).mpr h)⟩,
                             fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((hB7 s h1).mp h)⟩⟩
  have hp1 : inW737Mod v7 B r ↔ B ∣ r ∧ ¬ 7 ^ v7 ∣ s := by
    unfold inW737Mod; rw [← h7_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((hB7 r h1).mpr h)⟩,
           fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((hB7 r h1).mp h)⟩⟩
  have hp2 : inW737Mod v7 B ((r + M / 2) % M) ↔ B ∣ r + M / 2 ∧ ¬ 7 ^ v7 ∣ s := by
    unfold inW737Mod; rw [Nat.dvd_mod_iff hBM, Nat.dvd_mod_iff h7BM, ← h7_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((hB7 _ h1).mpr ((h7_add r).mpr h))⟩,
           fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((h7_add r).mp ((hB7 _ h1).mp h))⟩⟩
  have hp3 : inW737Mod v7 B ((M - (2 * s) % M) % M) ↔ B ∣ 2 * s ∧ ¬ 7 ^ v7 ∣ s := by
    rw [inW737Mod_neg_mod hM hMpos]; unfold inW737Mod
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((hB7 _ h1).mpr ((h7_2 s).mpr h))⟩,
           fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ((h7_2 s).mp ((hB7 _ h1).mp h))⟩⟩
  have hmem : countW737 M v7 B (fam2 M s r) ∈ ({0, 2} : Finset ℕ) := by
    have heq : countW737 M v7 B (fam2 M s r) =
        (if inW737Mod v7 B s then 1 else 0) +
        (if inW737Mod v7 B r then 1 else 0) +
        (if inW737Mod v7 B ((r + M / 2) % M) then 1 else 0) +
        (if inW737Mod v7 B ((M - (2 * s) % M) % M) then 1 else 0) := by
      unfold countW737; rw [card_fin4_filter]
      have h0 : (if inW737 M v7 B (fam2 M s r 0 % M) then 1 else 0) = if inW737Mod v7 B s then 1 else 0 :=
        if_congr (by simpa [fam2] using hrew 0) rfl rfl
      have h1 : (if inW737 M v7 B (fam2 M s r 1 % M) then 1 else 0) = if inW737Mod v7 B r then 1 else 0 :=
        if_congr (by simpa [fam2] using hrew 1) rfl rfl
      have h2 : (if inW737 M v7 B (fam2 M s r 2 % M) then 1 else 0) = if inW737Mod v7 B ((r + M / 2) % M) then 1 else 0 :=
        if_congr (by simpa [fam2] using hrew 2) rfl rfl
      have h3 : (if inW737 M v7 B (fam2 M s r 3 % M) then 1 else 0) = if inW737Mod v7 B ((M - (2 * s) % M) % M) then 1 else 0 :=
        if_congr (by simpa [fam2] using hrew 3) rfl rfl
      rw [h0, h1, h2, h3]
    rw [heq]
    simp only [hp0, hp1, hp2, hp3]
    by_cases hBs : B ∣ s
    · have hB2s : B ∣ 2 * s := dvd_mul_of_dvd_right hBs 2
      have hBn2r : ¬ B ∣ 2 * r := fun h => hnot_half ((Nat.dvd_add_right hBs).mp (hB_2r.mp h))
      have hBnr : ¬ B ∣ r := fun h => hBn2r (dvd_mul_of_dvd_right h 2)
      have hBnrm : ¬ B ∣ r + M / 2 := fun h => hBn2r (by
        have h1 : B ∣ 2 * (r + M / 2) := dvd_mul_of_dvd_right h 2
        rw [mul_add, Nat.mul_div_cancel' h2M] at h1; exact (Nat.dvd_add_left hBM).mp h1)
      by_cases h7s : 7 ^ v7 ∣ s <;> simp [hBs, hB2s, hBnr, hBnrm, h7s]
    · by_cases hB2s : B ∣ 2 * s
      · have hBsm : B ∣ s + M / 2 := by
          rcases hsplit_s.2 hB2s with h | h
          · exact (hBs h).elim
          · rwa [hhalf]
        have hB2r : B ∣ 2 * r := hB_2r.mpr hBsm
        rcases hsplit_r.2 hB2r with hBr | hBrm
        · have hBnrm : ¬ B ∣ r + M / 2 := fun h => hsplit_r.1 ⟨hBr, by rwa [← hhalf]⟩
          by_cases h7s : 7 ^ v7 ∣ s <;> simp [hBs, hB2s, hBr, hBnrm, h7s]
        · have hBrm' : B ∣ r + M / 2 := by rwa [hhalf]
          have hBnr : ¬ B ∣ r := fun h => hsplit_r.1 ⟨h, hBrm⟩
          by_cases h7s : 7 ^ v7 ∣ s <;> simp [hBs, hB2s, hBnr, hBrm', h7s]
      · have hBn2r : ¬ B ∣ 2 * r := fun h => hB2s (by
          have h1 : B ∣ 2 * (s + M / 2) := dvd_mul_of_dvd_right (hB_2r.mp h) 2
          rw [mul_add, Nat.mul_div_cancel' h2M] at h1; exact (Nat.dvd_add_left hBM).mp h1)
        have hBnr : ¬ B ∣ r := fun h => hBn2r (dvd_mul_of_dvd_right h 2)
        have hBnrm : ¬ B ∣ r + M / 2 := fun h => hBn2r (by
          have h1 : B ∣ 2 * (r + M / 2) := dvd_mul_of_dvd_right h 2
          rw [mul_add, Nat.mul_div_cancel' h2M] at h1; exact (Nat.dvd_add_left hBM).mp h1)
        simp [hBs, hB2s, hBnr, hBnrm]
  refine ⟨hmem, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h <;> simp [h]

/--
**Proved:**
For every `M = 3^{v₃} · 7^{v₇} · B` with `Nat.Coprime B 21` and `3 ∣ M`, and every `r : ℕ`,
proves `countW737 M v₇ B (fam3 M r) ∈ {0, 4}` and `countW737 M v₇ B (fam3 M r) % 2 = 0`.

**Intuition:**
Because `7^{v₇} · B ∣ M / 3` and `3` is coprime to `7^{v₇} · B`, all four entries of `Fam3`
have identical membership in `W_M^{(7,{3,7})}`.
-/
@[unconditional]
theorem fam3_w737_even_all_M {M v3 v7 B : ℕ} (r : ℕ)
    (hM : M = 3 ^ v3 * 7 ^ v7 * B) (hB : Nat.Coprime B 21) (h3M : 3 ∣ M) :
    countW737 M v7 B (fam3 M r) ∈ ({0, 4} : Finset ℕ) ∧ countW737 M v7 B (fam3 M r) % 2 = 0 := by
  have hBpos : 0 < B := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hB
  have hMpos : 0 < M := hM ▸ Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hBpos
  have hv3 : 1 ≤ v3 := by
    by_contra h
    have hv30 : v3 = 0 := by omega
    rw [hv30, pow_zero, one_mul] at hM
    have hc : Nat.Coprime 3 (7 ^ v7 * B) :=
      ((by decide : Nat.Coprime 3 7).pow_right v7).mul_right
        (hB.coprime_dvd_right (by decide : 3 ∣ 21)).symm
    exact (by decide : ¬ (3 : ℕ) ∣ 1) (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 3) (hM ▸ h3M))
  have hBM : B ∣ M := hM ▸ dvd_mul_left B _
  have h7BM : 7 ^ v7 * B ∣ M := hM ▸ (by ring : 3 ^ v3 * 7 ^ v7 * B = 3 ^ v3 * (7 ^ v7 * B)) ▸ dvd_mul_left _ _
  have h7B_third : 7 ^ v7 * B ∣ M / 3 := by
    refine ⟨3 ^ (v3 - 1), ?_⟩
    have hpow : 3 ^ v3 = 3 * 3 ^ (v3 - 1) := by
      conv_lhs => rw [show v3 = (v3 - 1) + 1 by omega, pow_succ']
    have hMeq : M = 3 * (7 ^ v7 * B * 3 ^ (v3 - 1)) := by rw [hM, hpow]; ring
    rw [hMeq, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have hB_third : B ∣ M / 3 := (dvd_mul_left B _).trans h7B_third
  have hadd : ∀ c : ℕ, inW737Mod v7 B ((r + c * (M / 3)) % M) ↔ inW737Mod v7 B r := fun c => by
    unfold inW737Mod; rw [Nat.dvd_mod_iff hBM, Nat.dvd_mod_iff h7BM]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(Nat.dvd_add_left (dvd_mul_of_dvd_right hB_third c)).mp h1,
            fun h => h2 (dvd_add h (dvd_mul_of_dvd_right h7B_third c))⟩,
           fun ⟨h1, h2⟩ => ⟨dvd_add h1 (dvd_mul_of_dvd_right hB_third c),
            fun h => h2 ((Nat.dvd_add_left (dvd_mul_of_dvd_right h7B_third c)).mp h)⟩⟩
  have hneg3 : inW737Mod v7 B ((M - (3 * r) % M) % M) ↔ inW737Mod v7 B r := by
    rw [inW737Mod_neg_mod hM hMpos]
    exact inW737Mod_mul_coprime (hB.coprime_dvd_right (by decide : 3 ∣ 21)).symm (by decide)
  have hrew : ∀ i : Fin 4, inW737 M v7 B (fam3 M r i % M) ↔ inW737Mod v7 B (fam3 M r i) :=
    fun i => inW737_mod_iff hM hMpos
  have hmem : countW737 M v7 B (fam3 M r) ∈ ({0, 4} : Finset ℕ) := by
    have heq : countW737 M v7 B (fam3 M r) =
        (if inW737Mod v7 B r then 1 else 0) +
        (if inW737Mod v7 B ((r + M / 3) % M) then 1 else 0) +
        (if inW737Mod v7 B ((r + 2 * (M / 3)) % M) then 1 else 0) +
        (if inW737Mod v7 B ((M - (3 * r) % M) % M) then 1 else 0) := by
      unfold countW737; rw [card_fin4_filter]
      have h0 : (if inW737 M v7 B (fam3 M r 0 % M) then 1 else 0) = if inW737Mod v7 B r then 1 else 0 :=
        if_congr (by simpa [fam3] using hrew 0) rfl rfl
      have h1 : (if inW737 M v7 B (fam3 M r 1 % M) then 1 else 0) = if inW737Mod v7 B ((r + M / 3) % M) then 1 else 0 :=
        if_congr (by simpa [fam3] using hrew 1) rfl rfl
      have h2 : (if inW737 M v7 B (fam3 M r 2 % M) then 1 else 0) = if inW737Mod v7 B ((r + 2 * (M / 3)) % M) then 1 else 0 :=
        if_congr (by simpa [fam3] using hrew 2) rfl rfl
      have h3 : (if inW737 M v7 B (fam3 M r 3 % M) then 1 else 0) = if inW737Mod v7 B ((M - (3 * r) % M) % M) then 1 else 0 :=
        if_congr (by simpa [fam3] using hrew 3) rfl rfl
      rw [h0, h1, h2, h3]
    rw [heq]
    have h1 := hadd 1; simp only [one_mul] at h1
    have h2 := hadd 2
    by_cases hr : inW737Mod v7 B r <;> simp [hr, h1, h2, hneg3]
  refine ⟨hmem, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h <;> simp [h]

/--
**Proved:**
Exhaustive verification that no `s : Fin 4 → ℕ` satisfies `isHodge 7 2 s ∧ pairFree 7 s`.

**Intuition:**
Establishes the `M₀ = 7` base case of the reduced `{3, 7}`-primary classification.
-/
@[unconditional]
theorem no_pairFree_isHodge_7_2 :
    ∀ s : Fin 4 → ℕ, ¬ (isHodge 7 2 s ∧ pairFree 7 s) := by
  have hcheck : (List.range 6).all (fun a => (List.range 6).all (fun b =>
      (List.range 6).all (fun c => (List.range 6).all (fun d =>
        let s : Fin 4 → ℕ := ![a + 1, b + 1, c + 1, d + 1]
        !(isHodgeBool 7 2 s && pairFreeBool 7 s))))) = true := by decide
  intro s ⟨hh, hp⟩
  have hbd : ∀ i : Fin 4, 1 ≤ s i % 7 ∧ s i % 7 ≤ 6 := fun i => by
    have hne := hh.2.1 i; have hlt := Nat.mod_lt (s i) (by decide : 0 < 7); omega
  let a := s 0 % 7 - 1; let b := s 1 % 7 - 1; let c := s 2 % 7 - 1; let d := s 3 % 7 - 1
  have hsm : (fun i : Fin 4 => s i % 7) = ![a + 1, b + 1, c + 1, d + 1] := funext fun i => by
    fin_cases i
    · have := (hbd 0).1; simp [a]; omega
    · have := (hbd 1).1; simp [b]; omega
    · have := (hbd 2).1; simp [c]; omega
    · have := (hbd 3).1; simp [d]; omega
  have hhm : isHodge 7 2 ![a + 1, b + 1, c + 1, d + 1] := by
    rw [← hsm]
    refine ⟨hh.1, fun i => by simpa using hh.2.1 i, ?_, ?_⟩
    · have : (∑ i : Fin 4, s i % 7) % 7 = (∑ i : Fin 4, s i) % 7 := by
        rw [Fin.sum_univ_four, Fin.sum_univ_four]; omega
      rw [this]; exact hh.2.2.1
    · intro t ht
      have : resSum 7 t (fun i => s i % 7) = resSum 7 t s :=
        Finset.sum_congr rfl fun i _ => by simp [Nat.mul_mod]
      rw [this]; exact hh.2.2.2 t ht
  have hpm : pairFree 7 ![a + 1, b + 1, c + 1, d + 1] := by
    rw [← hsm]; intro i j hij
    have := hp i j hij; rwa [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  have hf := (List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp
    ((List.all_eq_true.mp hcheck) a (List.mem_range.mpr (by have := hbd 0; omega))))
    b (List.mem_range.mpr (by have := hbd 1; omega))))
    c (List.mem_range.mpr (by have := hbd 2; omega))))
    d (List.mem_range.mpr (by have := hbd 3; omega))
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hf
  rcases hf with h1 | h2
  · exact absurd ((isHodgeBool_eq_true_iff 7 2 _).mpr hhm) (by simp [h1])
  · exact absurd ((pairFreeBool_eq_true_iff 7 _).mpr hpm) (by simp [h2])

/-! ## Part 2 — Exact `M = 110` Identities, Functorial `∀ k ≥ 1` Lifts & `M = 220` Control -/

/-- Exact compact term in a `ℤ`-linear relation `∑ c · gen` at `M = 110`. -/
inductive Id110Term where
  | refl (coeff : ℤ) (x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ 55)
  | hd (coeff : ℤ) (p r : ℕ) (hp : p.Prime) (hpm : p ∣ 110) (hr1 : 1 ≤ r) (hr2 : r < 110 / p)
  | hdNoTail (coeff : ℤ) (p r : ℕ) (hp : p.Prime) (hpm : p ∣ 110) (hr1 : 1 ≤ r) (hr2 : r < 110 / p)
  | h4 (coeff : ℤ) (t : Fin 4 → ℕ)

/-- Evaluate a term into `ℕ → ℤ` at `M = 110`. -/
def eval110Term : Id110Term → (ℕ → ℤ)
  | .refl c x hx1 hx2 => c • relVecZ 110 (.refl x hx1 hx2)
  | .hd c p r hp hpm hr1 hr2 => c • relVecZ 110 (.hd p r hp hpm hr1 hr2)
  | .hdNoTail c p r hp hpm hr1 hr2 => c • relVecZ 110 (.hdNoTail p r hp hpm hr1 hr2)
  | .h4 c t => c • charVecModZ 110 t

/-- Evaluate a list of terms as a sum in `ℕ → ℤ` at `M = 110`. -/
def eval110Terms (ts : List Id110Term) : ℕ → ℤ :=
  ts.foldl (fun acc tm => acc + eval110Term tm) 0

private lemma scaleVecZ_eval110Terms {k : ℕ} (ts : List Id110Term) :
    scaleVecZ k (eval110Terms ts) =
      ts.foldl (fun acc tm => acc + scaleVecZ k (eval110Term tm)) 0 := by
  have hgen : ∀ (l : List Id110Term) (init : ℕ → ℤ),
      scaleVecZ k (l.foldl (fun acc tm => acc + eval110Term tm) init) =
      l.foldl (fun acc tm => acc + scaleVecZ k (eval110Term tm)) (scaleVecZ k init) := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons x xs ih => intro init; simp only [List.foldl, ih, scaleVecZ_add]
  have hz : scaleVecZ k 0 = 0 := funext fun _ => by simp [scaleVecZ]
  unfold eval110Terms; rw [hgen, hz]

private lemma support_lt_110_char {n : ℕ} (s : Fin n → ℕ) {i : ℕ} (hi : 110 ≤ i) :
    charVecModZ 110 s i = 0 :=
  Finset.sum_eq_zero fun j _ => by
    have := Nat.mod_lt (s j) (by decide : 0 < 110); simp [show i ≠ s j % 110 by omega]

private lemma support_lt_110_hd_body (p r : ℕ) {i : ℕ} (hi : 110 ≤ i) :
    (∑ j : Fin p, if i = (r + j.val * (110 / p)) % 110 then (1 : ℤ) else 0) -
    (if i = (p * r) % 110 then 1 else 0) = 0 := by
  have h1 : (∑ j : Fin p, if i = (r + j.val * (110 / p)) % 110 then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have := Nat.mod_lt (r + j.val * (110 / p)) (by decide : 0 < 110)
      simp [show i ≠ (r + j.val * (110 / p)) % 110 by omega]
  have h2 : (if i = (p * r) % 110 then (1 : ℤ) else 0) = 0 := by
    have := Nat.mod_lt (p * r) (by decide : 0 < 110)
    simp [show i ≠ (p * r) % 110 by omega]
  rw [h1, h2, sub_zero]

private lemma support_lt_110_hd_tail (p : ℕ) (hp : p.Prime) (hpm : p ∣ 110) {i : ℕ} (hi : 110 ≤ i) :
    (∑ j : Fin p, if 1 ≤ j.val ∧ i = j.val * (110 / p) then (1 : ℤ) else 0) = 0 :=
  Finset.sum_eq_zero fun j _ => by
    have hq : p * (110 / p) = 110 := Nat.mul_div_cancel' hpm
    have hqp : 0 < 110 / p := Nat.div_pos (Nat.le_of_dvd (by decide) hpm) hp.pos
    have hlt : j.val * (110 / p) < 110 := by
      have h := Nat.mul_lt_mul_of_pos_right j.isLt hqp; omega
    simp [show i ≠ j.val * (110 / p) by omega]

private lemma support_lt_110_rel (g : RelGen 110) {i : ℕ} (hi : 110 ≤ i) : relVecZ 110 g i = 0 := by
  cases g with
  | refl x hx1 hx2 =>
      simp only [relVecZ]; simp [show i ≠ x by omega, show i ≠ 110 - x by omega]
  | hd p r hp hpm _ _ =>
      simp only [relVecZ]; rw [support_lt_110_hd_body p r hi, support_lt_110_hd_tail p hp hpm hi, sub_zero]
  | hdNoTail p r hp hpm _ _ =>
      simp only [relVecZ]; rw [support_lt_110_hd_body p r hi]
      split_ifs
      · simp
      · rw [support_lt_110_hd_tail p hp hpm hi, sub_zero]

private lemma support_lt_110_eval (ts : List Id110Term) {i : ℕ} (hi : 110 ≤ i) :
    eval110Terms ts i = 0 := by
  have hgen : ∀ (l : List Id110Term) (init : ℕ → ℤ), init i = 0 →
      l.foldl (fun acc tm => acc + eval110Term tm) init i = 0 := fun l => by
    induction l with
    | nil => intro _ h; exact h
    | cons x xs ih =>
        intro init h
        refine ih _ ?_
        simp only [Pi.add_apply, h, zero_add]
        cases x with
        | refl c x hx1 hx2 => simp [eval110Term, support_lt_110_rel _ hi]
        | hd c p r hp hpm hr1 hr2 => simp [eval110Term, support_lt_110_rel _ hi]
        | hdNoTail c p r hp hpm hr1 hr2 => simp [eval110Term, support_lt_110_rel _ hi]
        | h4 c t => simp [eval110Term, support_lt_110_char _ hi]
  exact hgen ts 0 rfl

private def eval110TermB (tm : Id110Term) (i : ℕ) : ℤ :=
  match tm with
  | .refl c x _ _ => c * ((if i = x then 1 else 0) + (if i = 110 - x then 1 else 0))
  | .hd c p r _ _ _ _ =>
      let q := 110 / p
      c * (((List.finRange p).foldl (fun a j => a + if i = (r + j.val * q) % 110 then 1 else 0) 0 : ℤ) -
           (if i = (p * r) % 110 then 1 else 0) -
           ((List.finRange p).foldl (fun a j => a + if 1 ≤ j.val ∧ i = j.val * q then 1 else 0) 0 : ℤ))
  | .hdNoTail c p r _ _ _ _ =>
      let q := 110 / p
      c * (((List.finRange p).foldl (fun a j => a + if i = (r + j.val * q) % 110 then 1 else 0) 0 : ℤ) -
           (if i = (p * r) % 110 then 1 else 0) -
           (if p = 2 then 0 else
            ((List.finRange p).foldl (fun a j => a + if 1 ≤ j.val ∧ i = j.val * q then 1 else 0) 0 : ℤ)))
  | .h4 c t =>
      c * ((List.finRange 4).foldl (fun a j => a + if i = t j % 110 then 1 else 0) 0 : ℤ)

private lemma foldl_add_finRange_int {n : ℕ} (f : Fin n → ℤ) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i := by
  have hgen : ∀ (l : List (Fin n)) (s : ℤ),
      l.foldl (fun acc i => acc + f i) s = s + (l.map f).sum := fun l => by
    induction l with
    | nil => intro s; simp
    | cons x xs ih => intro s; simp [List.foldl, List.map, List.sum_cons, ih, add_assoc]
  rw [hgen, zero_add, ← Fin.sum_univ_def]

private lemma eval110TermB_eq (tm : Id110Term) (i : ℕ) :
    eval110TermB tm i = eval110Term tm i := by
  cases tm <;> simp [eval110TermB, eval110Term, relVecZ, charVecModZ, foldl_add_finRange_int]

private lemma eval110Terms_eq_fast (ts : List Id110Term) (i : ℕ) :
    ts.foldl (fun acc tm => acc + eval110TermB tm i) 0 = eval110Terms ts i := by
  have hgen : ∀ (l : List Id110Term) (s : ℤ) (init : ℕ → ℤ), s = init i →
      l.foldl (fun acc tm => acc + eval110TermB tm i) s =
      l.foldl (fun acc tm => acc + eval110Term tm) init i := fun l => by
    induction l with
    | nil => intro _ _ h; exact h
    | cons x xs ih => intro s init h; exact ih _ _ (by simp [h, eval110TermB_eq])
  exact hgen ts 0 0 rfl

private lemma charVecModZ_eq_fast {n : ℕ} (s : Fin n → ℕ) (i : ℕ) :
    (List.finRange n).foldl (fun a j => a + if i = s j % 110 then (1 : ℤ) else 0) 0 =
    charVecModZ 110 s i := foldl_add_finRange_int _

private def mkH4 (a b c d : ℕ) : Fin 4 → ℕ := ![a, b, c, d]

/-- The 17 distinct `H4` tuples referenced across `diffId110`, `id2A_hd110`, `id2A_nt110`, and `id2B_hd110`. -/
def h4All110 : List (Fin 4 → ℕ) :=
  [mkH4 31 48 55 86,
   mkH4 1 56 57 106, mkH4 6 26 81 107, mkH4 8 63 71 78, mkH4 15 50 70 85,
   mkH4 17 36 76 91, mkH4 17 42 72 89, mkH4 20 45 50 105,
   mkH4 8 51 55 106, mkH4 13 58 68 81, mkH4 21 55 68 76, mkH4 24 55 62 79,
   mkH4 25 55 60 80, mkH4 28 41 55 96, mkH4 35 40 55 90,
   mkH4 15 35 80 90, mkH4 27 41 56 96]

/--
**Proved:**
Every tuple `t` in the 17-element list `h4All110` satisfies `isHodge 110 2 t`, `pairFree 110 t`,
and `pairF2 110 w110Vec (f2Red (charVecModZ 110 t)) = 0`.

**Intuition:**
Confirms that every `H4` generator appearing in the `M = 110` relations is valid, pair-free,
and orthogonal mod `2` to `w110Vec`.
-/
@[unconditional]
theorem h4All110_valid_and_w110_zero :
    ∀ t ∈ h4All110,
      isHodge 110 2 t ∧ pairFree 110 t ∧
      pairF2 110 w110Vec (f2Red (charVecModZ 110 t)) = 0 := by
  have hv : h4All110.all (fun t =>
      isHodgeBool 110 2 t && pairFreeBool 110 t &&
      ((List.finRange 4).foldl (fun a j => a + if w110List.contains (t j % 110) then 1 else 0) 0 % 2 == 0)) = true := by
    decide
  intro t ht
  have h := List.all_eq_true.mp hv t ht
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hh := (isHodgeBool_eq_true_iff 110 2 t).mp h.1.1
  have hp := (pairFreeBool_eq_true_iff 110 t).mp h.1.2
  have hnz : ∀ j : Fin 4, 1 ≤ t j % 110 ∧ t j % 110 < 110 := fun j =>
    ⟨Nat.pos_of_ne_zero (hh.2.1 j), Nat.mod_lt _ (by decide)⟩
  refine ⟨hh, hp, ?_⟩
  rw [pairF2_charVecMod 110 w110Vec t hnz]
  have hfold : (List.finRange 4).foldl (fun a j => a + if w110List.contains (t j % 110) then 1 else 0) 0 =
      ∑ j : Fin 4, if w110List.contains (t j % 110) then 1 else 0 := by
    have hg : ∀ (l : List (Fin 4)) (s : ℕ),
        l.foldl (fun a j => a + if w110List.contains (t j % 110) then 1 else 0) s =
        s + (l.map fun j => if w110List.contains (t j % 110) then 1 else 0).sum := fun l => by
      induction l with
      | nil => intro s; simp
      | cons x xs ih =>
          intro s
          rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.add_assoc]
    rw [hg, zero_add, ← Fin.sum_univ_def]
  rw [hfold] at h
  have hcast : (∑ j : Fin 4, w110Vec (t j % 110)) =
      (((∑ j : Fin 4, if w110List.contains (t j % 110) then 1 else 0) : ℕ) : ZMod 2) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold w110Vec
    have hm : t j % 110 ∈ w110Supp ↔ w110List.contains (t j % 110) = true := by
      rw [List.contains_iff_mem]; simp [w110Supp, w110List]
    simp only [hm]; cases w110List.contains (t j % 110) <;> simp
  rw [hcast]; exact (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero h.2)

/-- Exact 3-term `ℤ`-identity (0 `HD`): `orbA110 - orbB110 = R(24) + R(48) - H4(31,48,55,86)`. -/
def diffId110 : List Id110Term :=
  [.h4 (-1) (mkH4 31 48 55 86),
   .refl 1 24 (by decide) (by decide),
   .refl 1 48 (by decide) (by decide)]

/-- Exact 26-term `ℤ`-identity: `2 · orbA110 ∈ span_ℤ(R, HD, H4)`. -/
def id2A_hd110 : List Id110Term :=
  [.h4 1 (mkH4 1 56 57 106), .h4 1 (mkH4 6 26 81 107), .h4 1 (mkH4 8 63 71 78),
   .h4 1 (mkH4 15 50 70 85), .h4 1 (mkH4 17 36 76 91), .h4 (-1) (mkH4 17 42 72 89),
   .h4 (-1) (mkH4 20 45 50 105),
   .hd (-1) 2 2 (by decide) (by decide) (by decide) (by decide),
   .hd (-1) 2 12 (by decide) (by decide) (by decide) (by decide),
   .hd 1 2 16 (by decide) (by decide) (by decide) (by decide),
   .hd (-1) 2 23 (by decide) (by decide) (by decide) (by decide),
   .hd 1 2 26 (by decide) (by decide) (by decide) (by decide),
   .hd 1 2 41 (by decide) (by decide) (by decide) (by decide),
   .hd 1 5 1 (by decide) (by decide) (by decide) (by decide),
   .hd (-1) 5 4 (by decide) (by decide) (by decide) (by decide),
   .hd (-1) 5 19 (by decide) (by decide) (by decide) (by decide),
   .hd 1 11 2 (by decide) (by decide) (by decide) (by decide),
   .hd (-1) 11 6 (by decide) (by decide) (by decide) (by decide),
   .refl 1 5 (by decide) (by decide), .refl (-1) 8 (by decide) (by decide),
   .refl (-1) 15 (by decide) (by decide), .refl 1 19 (by decide) (by decide),
   .refl (-1) 22 (by decide) (by decide), .refl 1 24 (by decide) (by decide),
   .refl (-1) 44 (by decide) (by decide), .refl 1 48 (by decide) (by decide)]

/-- Exact 26-term `ℤ`-identity: `2 · orbA110 ∈ span_ℤ(R, HD_notail, H4)`. -/
def id2A_nt110 : List Id110Term :=
  [.h4 1 (mkH4 1 56 57 106), .h4 (-1) (mkH4 8 51 55 106), .h4 1 (mkH4 13 58 68 81),
   .h4 1 (mkH4 17 36 76 91), .h4 1 (mkH4 20 45 50 105), .h4 (-1) (mkH4 21 55 68 76),
   .h4 1 (mkH4 24 55 62 79), .h4 1 (mkH4 25 55 60 80), .h4 (-1) (mkH4 28 41 55 96),
   .h4 1 (mkH4 35 40 55 90),
   .hdNoTail 1 2 28 (by decide) (by decide) (by decide) (by decide),
   .hdNoTail (-1) 2 31 (by decide) (by decide) (by decide) (by decide),
   .hdNoTail 1 5 8 (by decide) (by decide) (by decide) (by decide),
   .hdNoTail (-1) 5 13 (by decide) (by decide) (by decide) (by decide),
   .hdNoTail (-1) 5 17 (by decide) (by decide) (by decide) (by decide),
   .hdNoTail 1 11 1 (by decide) (by decide) (by decide) (by decide),
   .refl 1 10 (by decide) (by decide), .refl (-1) 22 (by decide) (by decide),
   .refl 1 24 (by decide) (by decide), .refl (-1) 25 (by decide) (by decide),
   .refl (-1) 36 (by decide) (by decide), .refl 1 39 (by decide) (by decide),
   .refl 1 40 (by decide) (by decide), .refl (-1) 44 (by decide) (by decide),
   .refl (-1) 45 (by decide) (by decide), .refl (-1) 52 (by decide) (by decide)]

/-- Exact 25-term `ℤ`-identity: `2 · orbB110 ∈ span_ℤ(R, HD, H4)`. -/
def id2B_hd110 : List Id110Term :=
  [.h4 1 (mkH4 1 56 57 106), .h4 (-1) (mkH4 8 51 55 106), .h4 1 (mkH4 13 58 68 81),
   .h4 1 (mkH4 15 35 80 90), .h4 1 (mkH4 17 36 76 91), .h4 1 (mkH4 20 45 50 105),
   .h4 (-1) (mkH4 27 41 56 96),
   .hd (-1) 2 15 (by decide) (by decide) (by decide) (by decide),
   .hd (-1) 2 21 (by decide) (by decide) (by decide) (by decide),
   .hd (-1) 2 30 (by decide) (by decide) (by decide) (by decide),
   .hd 1 5 8 (by decide) (by decide) (by decide) (by decide),
   .hd (-1) 5 13 (by decide) (by decide) (by decide) (by decide),
   .hd (-1) 5 17 (by decide) (by decide) (by decide) (by decide),
   .hd 1 11 1 (by decide) (by decide) (by decide) (by decide),
   .refl 1 10 (by decide) (by decide), .refl (-1) 22 (by decide) (by decide),
   .refl 1 27 (by decide) (by decide), .refl 1 31 (by decide) (by decide),
   .refl (-1) 36 (by decide) (by decide), .refl 1 39 (by decide) (by decide),
   .refl 2 40 (by decide) (by decide), .refl (-1) 42 (by decide) (by decide),
   .refl (-1) 44 (by decide) (by decide), .refl (-1) 45 (by decide) (by decide),
   .refl (-1) 52 (by decide) (by decide)]

/--
**Proved:**
Verifies entrywise across all `i : ℕ` the four exact `ℤ`-vector identities at `M = 110`:
`orbA110 - orbB110 = eval110Terms diffId110`, `2 • orbA110 = eval110Terms id2A_hd110`,
`2 • orbA110 = eval110Terms id2A_nt110`, and `2 • orbB110 = eval110Terms id2B_hd110`.

**Intuition:**
Provides the exact integer witnesses linking `orbA110` and `orbB110` and exhibiting their
doubled classes in the relation spans at `M = 110`.
-/
@[unconditional]
theorem m110_exact_integer_identities :
    charVecModZ 110 orbA110 - charVecModZ 110 orbB110 = eval110Terms diffId110 ∧
    (2 : ℤ) • charVecModZ 110 orbA110 = eval110Terms id2A_hd110 ∧
    (2 : ℤ) • charVecModZ 110 orbA110 = eval110Terms id2A_nt110 ∧
    (2 : ℤ) • charVecModZ 110 orbB110 = eval110Terms id2B_hd110 := by
  have hd : (List.range 110).all (fun i =>
      (List.finRange 6).foldl (fun a j => a + if i = orbA110 j % 110 then (1 : ℤ) else 0) 0 -
      (List.finRange 6).foldl (fun a j => a + if i = orbB110 j % 110 then (1 : ℤ) else 0) 0 ==
      diffId110.foldl (fun a tm => a + eval110TermB tm i) 0) = true := by decide
  have h2Ahd : (List.range 110).all (fun i =>
      2 * (List.finRange 6).foldl (fun a j => a + if i = orbA110 j % 110 then (1 : ℤ) else 0) 0 ==
      id2A_hd110.foldl (fun a tm => a + eval110TermB tm i) 0) = true := by decide
  have h2Ant : (List.range 110).all (fun i =>
      2 * (List.finRange 6).foldl (fun a j => a + if i = orbA110 j % 110 then (1 : ℤ) else 0) 0 ==
      id2A_nt110.foldl (fun a tm => a + eval110TermB tm i) 0) = true := by decide
  have h2Bhd : (List.range 110).all (fun i =>
      2 * (List.finRange 6).foldl (fun a j => a + if i = orbB110 j % 110 then (1 : ℤ) else 0) 0 ==
      id2B_hd110.foldl (fun a tm => a + eval110TermB tm i) 0) = true := by decide
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · by_cases hi : i < 110
    · have h := beq_iff_eq.mp (List.all_eq_true.mp hd i (List.mem_range.mpr hi))
      simpa [charVecModZ_eq_fast, eval110Terms_eq_fast] using h
    · have hge : 110 ≤ i := by omega
      simp [support_lt_110_char _ hge, support_lt_110_eval _ hge]
  · by_cases hi : i < 110
    · have h := beq_iff_eq.mp (List.all_eq_true.mp h2Ahd i (List.mem_range.mpr hi))
      simpa [charVecModZ_eq_fast, eval110Terms_eq_fast, smul_eq_mul] using h
    · have hge : 110 ≤ i := by omega
      simp [support_lt_110_char _ hge, support_lt_110_eval _ hge]
  · by_cases hi : i < 110
    · have h := beq_iff_eq.mp (List.all_eq_true.mp h2Ant i (List.mem_range.mpr hi))
      simpa [charVecModZ_eq_fast, eval110Terms_eq_fast, smul_eq_mul] using h
    · have hge : 110 ≤ i := by omega
      simp [support_lt_110_char _ hge, support_lt_110_eval _ hge]
  · by_cases hi : i < 110
    · have h := beq_iff_eq.mp (List.all_eq_true.mp h2Bhd i (List.mem_range.mpr hi))
      simpa [charVecModZ_eq_fast, eval110Terms_eq_fast, smul_eq_mul] using h
    · have hge : 110 ≤ i := by omega
      simp [support_lt_110_char _ hge, support_lt_110_eval _ hge]

/-- `ℤ`-span of `R`, `HD`, and `k • h4All110` at `M = 110 * k`. -/
def m110kHDSpanZ (k : ℕ) : Submodule ℤ (ℕ → ℤ) :=
  Submodule.span ℤ
    ({v | ∃ g : RelGen (110 * k), ¬ isNoTailGen g ∧ relVecZ (110 * k) g = v} ∪
     {v | ∃ t ∈ h4All110, charVecModZ (110 * k) (fun i => k * t i) = v})

/-- `ℤ`-span of `R`, `HD_notail`, and `k • h4All110` at `M = 110 * k`. -/
def m110kHDNoTailSpanZ (k : ℕ) : Submodule ℤ (ℕ → ℤ) :=
  Submodule.span ℤ
    ({v | ∃ g : RelGen (110 * k), ¬ isTailedGen g ∧ relVecZ (110 * k) g = v} ∪
     {v | ∃ t ∈ h4All110, charVecModZ (110 * k) (fun i => k * t i) = v})

/-- `ℤ`-span of `R`, `HD`, `HD_notail`, and `h4All110` at `M = 110`. -/
def m110AllSpanZ : Submodule ℤ (ℕ → ℤ) :=
  Submodule.span ℤ
    (Set.range (relVecZ 110) ∪ {v | ∃ t ∈ h4All110, charVecModZ 110 t = v})

/-- `𝔽₂`-span of `R`, `HD`, `HD_notail`, and `f2Red (h4All110)` at `M = 110`. -/
def m110AllSpanF2 : Submodule (ZMod 2) (ℕ → ZMod 2) :=
  Submodule.span (ZMod 2)
    (Set.range (relVecF2 110) ∪ {v | ∃ t ∈ h4All110, f2Red (charVecModZ 110 t) = v})

private def castRel {M N : ℕ} (h : M = N) : RelGen M → RelGen N := fun g => h ▸ g

private lemma relVecZ_castRel {M N : ℕ} (h : M = N) (g : RelGen M) :
    relVecZ N (castRel h g) = relVecZ M g := by subst h; rfl

private lemma isNoTail_castRel {M N : ℕ} (h : M = N) (g : RelGen M) :
    isNoTailGen (castRel h g) ↔ isNoTailGen g := by subst h; rfl

private lemma isTailed_castRel {M N : ℕ} (h : M = N) (g : RelGen M) :
    isTailedGen (castRel h g) ↔ isTailedGen g := by subst h; rfl

private lemma scale_mem_foldl {k : ℕ} (S : Submodule ℤ (ℕ → ℤ)) (ts : List Id110Term)
    (hmem : ∀ tm ∈ ts, scaleVecZ k (eval110Term tm) ∈ S) :
    scaleVecZ k (eval110Terms ts) ∈ S := by
  rw [scaleVecZ_eval110Terms]
  have hgen : ∀ (l : List Id110Term) (init : ℕ → ℤ),
      init ∈ S → (∀ tm ∈ l, scaleVecZ k (eval110Term tm) ∈ S) →
      l.foldl (fun acc tm => acc + scaleVecZ k (eval110Term tm)) init ∈ S := fun l => by
    induction l with
    | nil => intro _ hi _; exact hi
    | cons x xs ih =>
        intro init hi hl
        exact ih _ (Submodule.add_mem _ hi (hl x (by simp))) (fun tm hm => hl tm (by simp [hm]))
  exact hgen ts 0 (Submodule.zero_mem _) hmem

private def isOkHD : Id110Term → Prop
  | .hdNoTail _ _ _ _ _ _ _ => False
  | .h4 _ t => t ∈ h4All110
  | _ => True

private def isOkNT : Id110Term → Prop
  | .hd _ _ _ _ _ _ _ => False
  | .h4 _ t => t ∈ h4All110
  | _ => True

private lemma scale_eval110Term_mem_hd {k : ℕ} (hk : 1 ≤ k) (tm : Id110Term) (hok : isOkHD tm) :
    scaleVecZ k (eval110Term tm) ∈ m110kHDSpanZ k := by
  have hmul : k * 110 = 110 * k := by ring
  cases tm with
  | refl c x hx1 hx2 =>
      simp only [eval110Term, scaleVecZ_smul]
      refine Submodule.smul_mem _ c ?_
      have h := scaleVecZ_relVecZ hk (RelGen.refl x hx1 hx2 : RelGen 110)
      rw [← relVecZ_castRel hmul] at h
      rw [h]; exact Submodule.subset_span (Or.inl ⟨_, by rw [isNoTail_castRel]; simp [scaleRelGen, isNoTailGen], rfl⟩)
  | hd c p r hp hpm hr1 hr2 =>
      simp only [eval110Term, scaleVecZ_smul]
      refine Submodule.smul_mem _ c ?_
      have h := scaleVecZ_relVecZ hk (RelGen.hd p r hp hpm hr1 hr2 : RelGen 110)
      rw [← relVecZ_castRel hmul] at h
      rw [h]; exact Submodule.subset_span (Or.inl ⟨_, by rw [isNoTail_castRel]; simp [scaleRelGen, isNoTailGen], rfl⟩)
  | hdNoTail _ _ _ _ _ _ _ => exact hok.elim
  | h4 c t =>
      simp only [eval110Term, scaleVecZ_smul]
      refine Submodule.smul_mem _ c ?_
      have h := scaleVecZ_charVecModZ (M := 110) (k := k) hk t
      rw [hmul] at h; rw [h]
      exact Submodule.subset_span (Or.inr ⟨t, hok, rfl⟩)

private lemma scale_eval110Term_mem_nt {k : ℕ} (hk : 1 ≤ k) (tm : Id110Term) (hok : isOkNT tm) :
    scaleVecZ k (eval110Term tm) ∈ m110kHDNoTailSpanZ k := by
  have hmul : k * 110 = 110 * k := by ring
  cases tm with
  | refl c x hx1 hx2 =>
      simp only [eval110Term, scaleVecZ_smul]
      refine Submodule.smul_mem _ c ?_
      have h := scaleVecZ_relVecZ hk (RelGen.refl x hx1 hx2 : RelGen 110)
      rw [← relVecZ_castRel hmul] at h
      rw [h]; exact Submodule.subset_span (Or.inl ⟨_, by rw [isTailed_castRel]; simp [scaleRelGen, isTailedGen], rfl⟩)
  | hd _ _ _ _ _ _ _ => exact hok.elim
  | hdNoTail c p r hp hpm hr1 hr2 =>
      simp only [eval110Term, scaleVecZ_smul]
      refine Submodule.smul_mem _ c ?_
      have h := scaleVecZ_relVecZ hk (RelGen.hdNoTail p r hp hpm hr1 hr2 : RelGen 110)
      rw [← relVecZ_castRel hmul] at h
      rw [h]; exact Submodule.subset_span (Or.inl ⟨_, by rw [isTailed_castRel]; simp [scaleRelGen, isTailedGen], rfl⟩)
  | h4 c t =>
      simp only [eval110Term, scaleVecZ_smul]
      refine Submodule.smul_mem _ c ?_
      have h := scaleVecZ_charVecModZ (M := 110) (k := k) hk t
      rw [hmul] at h; rw [h]
      exact Submodule.subset_span (Or.inr ⟨t, hok, rfl⟩)

/--
**Proved:**
For every `k : ℕ` with `1 ≤ k`, proves that `k • orbA110 - k • orbB110`, `2 • (k • orbA110)`,
and `2 • (k • orbB110)` belong to `m110kHDSpanZ k`, and that `2 • (k • orbA110)` belongs to
`m110kHDNoTailSpanZ k`.

**Intuition:**
Pushforward by `scaleVecZ k` lifts all four `M = 110` integer relations functorially up the
entire `M = 110 * k` cover tower.
-/
@[unconditional]
theorem m110k_all_four_identities_lifted {k : ℕ} (hk : 1 ≤ k) :
    (charVecModZ (110 * k) (fun i => k * orbA110 i) -
     charVecModZ (110 * k) (fun i => k * orbB110 i) ∈ m110kHDSpanZ k) ∧
    ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbA110 i) ∈ m110kHDSpanZ k) ∧
    ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbA110 i) ∈ m110kHDNoTailSpanZ k) ∧
    ((2 : ℤ) • charVecModZ (110 * k) (fun i => k * orbB110 i) ∈ m110kHDSpanZ k) := by
  have hmul : k * 110 = 110 * k := by ring
  obtain ⟨hdiff, h2Ahd, h2Ant, h2Bhd⟩ := m110_exact_integer_identities
  have hsc : ∀ s : Fin 6 → ℕ,
      scaleVecZ k (charVecModZ 110 s) = charVecModZ (110 * k) (fun i => k * s i) := fun s => by
    have := scaleVecZ_charVecModZ (M := 110) (k := k) hk s; rwa [hmul] at this
  have hok_diff : ∀ tm ∈ diffId110, isOkHD tm := by
    simp [diffId110, isOkHD, h4All110]
  have hok_2Ahd : ∀ tm ∈ id2A_hd110, isOkHD tm := by
    simp [id2A_hd110, isOkHD, h4All110]
  have hok_2Ant : ∀ tm ∈ id2A_nt110, isOkNT tm := by
    simp [id2A_nt110, isOkNT, h4All110]
  have hok_2Bhd : ∀ tm ∈ id2B_hd110, isOkHD tm := by
    simp [id2B_hd110, isOkHD, h4All110]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hsc, ← hsc, ← scaleVecZ_sub, hdiff]
    exact scale_mem_foldl _ _ fun tm hm => scale_eval110Term_mem_hd hk tm (hok_diff tm hm)
  · rw [← hsc, ← scaleVecZ_smul, h2Ahd]
    exact scale_mem_foldl _ _ fun tm hm => scale_eval110Term_mem_hd hk tm (hok_2Ahd tm hm)
  · rw [← hsc, ← scaleVecZ_smul, h2Ant]
    exact scale_mem_foldl _ _ fun tm hm => scale_eval110Term_mem_nt hk tm (hok_2Ant tm hm)
  · rw [← hsc, ← scaleVecZ_smul, h2Bhd]
    exact scale_mem_foldl _ _ fun tm hm => scale_eval110Term_mem_hd hk tm (hok_2Bhd tm hm)

/--
**Proved:**
At `M = 110`, proves that `2 • orbA110 ∈ m110kHDSpanZ 1 ⊓ m110kHDNoTailSpanZ 1` and
`2 • orbB110 ∈ m110kHDSpanZ 1`, while neither `orbA110` nor `orbB110` lies in `m110AllSpanZ`
(nor does its mod-`2` reduction lie in `m110AllSpanF2`).

**Intuition:**
Pairing with `w110Vec` separates both `orbA110` and `orbB110` from the `M = 110` relation span
while their doubled classes vanish in it, establishing exact order-`2` torsion relative to
`h4All110`.
-/
@[unconditional]
theorem m110_exact_order2_torsion_orbA_orbB :
    ((2 : ℤ) • charVecModZ 110 orbA110 ∈ m110kHDSpanZ 1 ∧
     (2 : ℤ) • charVecModZ 110 orbA110 ∈ m110kHDNoTailSpanZ 1 ∧
     (2 : ℤ) • charVecModZ 110 orbB110 ∈ m110kHDSpanZ 1) ∧
    (f2Red (charVecModZ 110 orbA110) ∉ m110AllSpanF2 ∧
     charVecModZ 110 orbA110 ∉ m110AllSpanZ) ∧
    (f2Red (charVecModZ 110 orbB110) ∉ m110AllSpanF2 ∧
     charVecModZ 110 orbB110 ∉ m110AllSpanZ) := by
  have hl := m110k_all_four_identities_lifted (k := 1) (le_refl 1)
  simp only [mul_one, one_mul] at hl
  have hvan : ∀ v ∈ m110AllSpanF2, pairF2 110 w110Vec v = 0 := fun v hv =>
    Submodule.span_induction
      (by rintro _ (⟨g, rfl⟩ | ⟨t, ht, rfl⟩)
          · exact w110Vec_vanishes_on_relGen g
          · exact (h4All110_valid_and_w110_zero t ht).2.2)
      (by unfold pairF2; simp)
      (fun _ _ _ _ hx hy => by rw [pairF2_add, hx, hy, add_zero])
      (fun _ _ _ hx => by rw [pairF2_smul, hx, mul_zero]) hv
  have hred : ∀ v ∈ m110AllSpanZ, f2Red v ∈ m110AllSpanF2 := fun v hv =>
    Submodule.span_induction
      (by rintro _ (⟨g, rfl⟩ | ⟨t, ht, rfl⟩)
          · exact Submodule.subset_span (Or.inl ⟨g, rfl⟩)
          · exact Submodule.subset_span (Or.inr ⟨t, ht, rfl⟩))
      (by rw [show f2Red 0 = 0 from funext fun _ => by simp [f2Red]]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy => by
        rw [show f2Red (x + y) = f2Red x + f2Red y from funext fun _ => by simp [f2Red]]
        exact Submodule.add_mem _ hx hy)
      (fun c x _ hx => by
        rw [show f2Red (c • x) = (c : ZMod 2) • f2Red x from funext fun _ => by simp [f2Red]]
        exact Submodule.smul_mem _ _ hx) hv
  have hnzA : ∀ j : Fin 6, 1 ≤ orbA110 j % 110 ∧ orbA110 j % 110 < 110 := fun j => by fin_cases j <;> decide
  have hnzB : ∀ j : Fin 6, 1 ≤ orbB110 j % 110 ∧ orbB110 j % 110 < 110 := fun j => by fin_cases j <;> decide
  have hA1 : pairF2 110 w110Vec (f2Red (charVecModZ 110 orbA110)) = 1 := by
    rw [pairF2_charVecMod 110 w110Vec orbA110 hnzA]
    have hlt : ∀ j : Fin 6, orbA110 j % 110 = orbA110 j := fun j =>
      Nat.mod_eq_of_lt (by fin_cases j <;> decide)
    simp_rw [hlt]; exact w110Vec_pair_all_conjugates.2.1
  have hB1 : pairF2 110 w110Vec (f2Red (charVecModZ 110 orbB110)) = 1 := by
    rw [pairF2_charVecMod 110 w110Vec orbB110 hnzB]
    have hlt : ∀ j : Fin 6, orbB110 j % 110 = orbB110 j := fun j =>
      Nat.mod_eq_of_lt (by fin_cases j <;> decide)
    simp_rw [hlt]; exact w110Vec_pair_all_conjugates.2.2
  have hnotA : f2Red (charVecModZ 110 orbA110) ∉ m110AllSpanF2 := fun hm =>
    (by decide : (1 : ZMod 2) ≠ 0) (hA1 ▸ hvan _ hm)
  have hnotB : f2Red (charVecModZ 110 orbB110) ∉ m110AllSpanF2 := fun hm =>
    (by decide : (1 : ZMod 2) ≠ 0) (hB1 ▸ hvan _ hm)
  exact ⟨⟨hl.2.1, hl.2.2.1, hl.2.2.2⟩,
         ⟨hnotA, fun hz => hnotA (hred _ hz)⟩,
         ⟨hnotB, fun hz => hnotB (hred _ hz)⟩⟩

/-- Naive point-lift `2 • w110Supp` at `M = 220` (`k = 2`). -/
def w220NaiveVec (i : ℕ) : ZMod 2 := if 2 ∣ i then w110Vec (i / 2) else 0

/--
**Proved:**
At `M = 220` (`k = 2`), the naive point-lift `w220NaiveVec` pairs to `1 : ZMod 2` against both
`HD_{220}(2, 23)` and `HD_notail_{220}(2, 23)`.

**Intuition:**
Negative control showing that naive support-doubling does not lift the `M = 110` obstruction
functional `w110Vec` to `M = 220`.
-/
@[unconditional]
theorem w220Naive_fails_on_hd_2_23 :
    pairF2 220 w220NaiveVec (relVecF2 220 (.hd 2 23 (by decide) (by decide) (by decide) (by decide))) = 1 ∧
    pairF2 220 w220NaiveVec (relVecF2 220 (.hdNoTail 2 23 (by decide) (by decide) (by decide) (by decide))) = 1 := by
  have hind : ∀ a : ℕ, 1 ≤ a → a < 220 →
      (∑ i ∈ Finset.Ico 1 220, w220NaiveVec i * ((if i = a then (1 : ℤ) else 0 : ℤ) : ZMod 2)) =
      w220NaiveVec a := fun a ha1 ha2 => by
    rw [Finset.sum_eq_single a (fun _ _ h => by simp [h])
        (fun h => (h (Finset.mem_Ico.mpr ⟨ha1, ha2⟩)).elim)]; simp
  have hval : w220NaiveVec 23 + w220NaiveVec 133 + w220NaiveVec 46 = 1 := by
    unfold w220NaiveVec w110Vec
    have h23 : ¬ 2 ∣ (23 : ℕ) := by decide
    have h133 : ¬ 2 ∣ (133 : ℕ) := by decide
    have h46 : (2 : ℕ) ∣ 46 := by decide
    have hmem : (46 / 2 : ℕ) ∈ w110Supp := by decide
    simp [h23, h133, h46, hmem]
  have h110 : w220NaiveVec 110 = 0 := by
    unfold w220NaiveVec w110Vec
    have h2 : (2 : ℕ) ∣ 110 := by decide
    have hnm : (110 / 2 : ℕ) ∉ w110Supp := by decide
    simp [h2, hnm]
  have hbody : ∀ (withTail : Bool),
      pairF2 220 w220NaiveVec (f2Red (fun i =>
        (∑ j : Fin 2, if i = (23 + j.val * 110) % 220 then (1 : ℤ) else 0) -
        (if i = 46 then 1 else 0) -
        (if withTail then ∑ j : Fin 2, if 1 ≤ j.val ∧ i = j.val * 110 then (1 : ℤ) else 0 else 0))) = 1 := by
    intro wt
    unfold pairF2 f2Red
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_mul, add_zero, one_mul,
      show (23 + 110) % 220 = 133 by decide, show (23 : ℕ) % 220 = 23 by decide,
      show ¬ (1 ≤ (0 : ℕ)) by decide, false_and, ite_false, le_refl, true_and, zero_add,
      Int.cast_sub, Int.cast_add, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hind 23 (by decide) (by decide), hind 133 (by decide) (by decide), hind 46 (by decide) (by decide)]
    cases wt
    · simp only [Bool.false_eq_true, ite_false, Int.cast_zero, mul_zero, Finset.sum_const_zero, sub_zero]
      simp only [sub_eq_add_neg, CharTwo.neg_eq]; exact hval
    · simp only [ite_true]; rw [hind 110 (by decide) (by decide), h110, sub_zero]
      simp only [sub_eq_add_neg, CharTwo.neg_eq]; exact hval
  exact ⟨by simpa [relVecF2, relVecZ] using hbody true,
         by simpa [relVecF2, relVecZ] using hbody false⟩

/-! ## Part 3 — Algebraic Weil-Type Fourfold Character Distinction (`K = ℚ(√-d)`) -/

/-- Multiplication in `ℤ[√-d]` represented as pairs `(a, b) ↦ a + b√-d`. -/
def quadMul (d : ℤ) (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Norm `N_{K/ℚ}(a + b√-d) = a² + d b²`. -/
def quadNorm (d : ℤ) (x : ℤ × ℤ) : ℤ := x.1 ^ 2 + d * x.2 ^ 2

/-- Fourth power `α⁴` in `ℤ[√-d]`. -/
def quadPow4 (d : ℤ) (x : ℤ × ℤ) : ℤ × ℤ :=
  quadMul d (quadMul d x x) (quadMul d x x)

/--
**Proved:**
For all integers `d, a, b : ℤ`, proves
`quadPow4 d (a, b) = (a⁴ - 6 d a² b² + d² b⁴, 4 a³ b - 4 d a b³)`.

**Intuition:**
Computes the exact coordinates of `(a + b√-d)⁴` in `ℤ[√-d]`.
-/
@[unconditional]
theorem quadPow4_formula (d a b : ℤ) :
    quadPow4 d (a, b) =
      (a ^ 4 - 6 * d * a ^ 2 * b ^ 2 + d ^ 2 * b ^ 4,
       4 * a ^ 3 * b - 4 * d * a * b ^ 3) := by
  unfold quadPow4 quadMul
  ext <;> ring

/--
**Proved:**
Evaluates `quadPow4 d (1, 1)` versus `(quadNorm d (1, 1)², 0)` for `d ∈ {1, 3, 7}`, verifying
`(-4, 0) ≠ (4, 0)`, `(-8, -8) ≠ (16, 0)`, and `(8, -24) ≠ (64, 0)`.

**Intuition:**
Shows concretely that the Weil determinant character `α⁴` differs from the divisor character
`N_{K/ℚ}(α)²` at `α = 1 + √-d` for `d ∈ {1, 3, 7}`.
-/
@[unconditional]
theorem weil_alpha4_ne_normSq_d137 :
    (quadPow4 1 (1, 1) = (-4, 0) ∧ ((quadNorm 1 (1, 1)) ^ 2, (0 : ℤ)) = (4, 0) ∧
     quadPow4 1 (1, 1) ≠ ((quadNorm 1 (1, 1)) ^ 2, 0)) ∧
    (quadPow4 3 (1, 1) = (-8, -8) ∧ ((quadNorm 3 (1, 1)) ^ 2, (0 : ℤ)) = (16, 0) ∧
     quadPow4 3 (1, 1) ≠ ((quadNorm 3 (1, 1)) ^ 2, 0)) ∧
    (quadPow4 7 (1, 1) = (8, -24) ∧ ((quadNorm 7 (1, 1)) ^ 2, (0 : ℤ)) = (64, 0) ∧
     quadPow4 7 (1, 1) ≠ ((quadNorm 7 (1, 1)) ^ 2, 0)) := by
  decide

/-- Eigenspace `Div⁴_K` where `α = 1 + √-d` acts by scalar `N(α)² = (1 + d)²`. -/
def div4Eigenspace {V : Type*} [AddCommGroup V] [Module ℚ V] (T : V →ₗ[ℚ] V) (d : ℤ) :
    Submodule ℚ V :=
  LinearMap.ker (T - ((1 + d) ^ 2 : ℚ) • LinearMap.id)

/-- Subspace `W_K` where `α = 1 + √-d` satisfies the characteristic polynomial of `α⁴`:
    `X² - 2 (1 - 6 d + d²) X + (1 + d)⁴ = 0`. -/
def weilEigenspace {V : Type*} [AddCommGroup V] [Module ℚ V] (T : V →ₗ[ℚ] V) (d : ℤ) :
    Submodule ℚ V :=
  LinearMap.ker
    (T.comp T - (2 * (1 - 6 * d + d ^ 2) : ℚ) • T + ((1 + d) ^ 4 : ℚ) • LinearMap.id)

/--
**Proved:**
For every `ℚ`-vector space `V`, every linear endomorphism `T : V →ₗ[ℚ] V`, and every `d : ℤ`
with `0 < d`, proves `div4Eigenspace T d ⊓ weilEigenspace T d = ⊥`.

**Intuition:**
Evaluating the characteristic polynomial of `α⁴` at `N(α)² = (1 + d)²` yields
`16 d (1 + d)² > 0`, forcing the divisor and Weil eigenspaces to intersect trivially.
-/
@[unconditional]
theorem weil_disjoint_div4 {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : V →ₗ[ℚ] V) {d : ℤ} (hd : 0 < d) :
    div4Eigenspace T d ⊓ weilEigenspace T d = ⊥ := by
  rw [eq_bot_iff]
  intro v ⟨hdiv, hweil⟩
  simp only [SetLike.mem_coe, div4Eigenspace, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hdiv
  simp only [SetLike.mem_coe, weilEigenspace, LinearMap.mem_ker, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hweil
  rw [hdiv, map_smul, hdiv, smul_smul, smul_smul] at hweil
  have hcomb : (((1 + d) ^ 2 : ℚ) * ((1 + d) ^ 2 : ℚ) -
      (2 * (1 - 6 * d + d ^ 2) : ℚ) * ((1 + d) ^ 2 : ℚ) + ((1 + d) ^ 4 : ℚ)) • v = 0 := by
    rwa [← sub_smul, ← add_smul] at hweil
  have hfactor : (((1 + d) ^ 2 : ℚ) * ((1 + d) ^ 2 : ℚ) -
      (2 * (1 - 6 * d + d ^ 2) : ℚ) * ((1 + d) ^ 2 : ℚ) + ((1 + d) ^ 4 : ℚ)) =
      (16 * d * (1 + d) ^ 2 : ℚ) := by ring
  rw [hfactor] at hcomb
  have hne : (16 * d * (1 + d) ^ 2 : ℚ) ≠ 0 := by
    have hq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    positivity
  exact (smul_eq_zero.mp hcomb).resolve_left hne

/--
**Proved:**
Specializes `weil_disjoint_div4` to `d ∈ {1, 3, 7}`, yielding
`div4Eigenspace T d ⊓ weilEigenspace T d = ⊥` for every `ℚ`-linear endomorphism `T`.

**Intuition:**
Confirms trivial intersection of the divisor and Weil eigenspaces for the three concrete
imaginary quadratic parameters `d ∈ {1, 3, 7}`.
-/
@[unconditional]
theorem weil_disjoint_div4_d137 {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : V →ₗ[ℚ] V) :
    div4Eigenspace T 1 ⊓ weilEigenspace T 1 = ⊥ ∧
    div4Eigenspace T 3 ⊓ weilEigenspace T 3 = ⊥ ∧
    div4Eigenspace T 7 ⊓ weilEigenspace T 7 = ⊥ :=
  ⟨weil_disjoint_div4 T (by decide),
   weil_disjoint_div4 T (by decide),
   weil_disjoint_div4 T (by decide)⟩

/-! ## Part 4 — Master Headline Theorem -/

/--
**Proved:**
Unconditional master theorem combining:
1. Analytical `∀ M` reduction of `W_M^{(7,{3,7})}` (`B`-divisibility equivalence, `|I| = 3`
   impossibility, zero-sum-pair evenness, even parity of all three infinite families
   `Fam1, Fam2, Fam3`, and zero pair-free `isHodge 7 2` surfaces).
2. Functorial `∀ k ≥ 1` lifts of the four exact `M = 110` identities to `M = 110 * k`,
   unconditional exact order-`2` torsion on `orbA110` and `orbB110` at `M = 110` relative to
   `h4All110`, and the explicit `M = 220` honesty catch showing the naive lift `2 • w110Supp`
   fails mod `2` on `HD(2, 23)` and `HD_notail(2, 23)`.
3. Exact algebraic Weil-type fourfold character distinction `α⁴ ≠ N_{K/ℚ}(α)²` for
   `d ∈ {1, 3, 7}`.

**Intuition:**
Captures the exact kernel-checkable core of the analytical `W_{70k}` reduction, the lifted
`M = 110k` order-`2` torsion with its naive-lift obstruction, and the `α⁴` vs `N(α)²`
character separation on Weil fourfolds.
-/
@[unconditional]
theorem w70k_all_k_analytic_and_m110k_torsion_tower_headline :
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
  ⟨fun _ _ _ _ _ hM hB hx1 hx2 => w737_div_B_equiv hM hB hx1 hx2,
   fun _ _ _ hBM hsum => w737_cardI_three_impossible hBM hsum,
   fun _ _ _ _ _ hM hB hsum hp => w737_zero_sum_pair_even hM hB hsum hp,
   fun _ _ _ _ r hM hB h2M => (fam1_w737_even_all_M r hM hB h2M).1,
   fun _ _ _ _ s r hM hB h2M hrel => (fam2_w737_even_all_M s r hM hB h2M hrel).1,
   fun _ _ _ _ r hM hB h3M => (fam3_w737_even_all_M r hM hB h3M).1,
   no_pairFree_isHodge_7_2,
   fun _ hk => m110k_all_four_identities_lifted hk,
   m110_exact_order2_torsion_orbA_orbB,
   w220Naive_fails_on_hd_2_23,
   weil_alpha4_ne_normSq_d137⟩

end UniversalRelativityCert.Frontiers.Hodge.W70kAllKAnalyticAndM110kTorsionTower
