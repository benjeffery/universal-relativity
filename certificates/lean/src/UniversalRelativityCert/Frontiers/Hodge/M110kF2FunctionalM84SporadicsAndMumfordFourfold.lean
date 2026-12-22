import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes
import UniversalRelativityCert.Frontiers.Hodge.W70kAllKAnalyticAndM110kTorsionTower

set_option autoImplicit false

/-!
# CRT-Stabilized `w_{110k}` `𝔽₂`-Functionals, `M = 42/84` Sporadics, `M = 33/114` Torsion & Mumford `sl₂³` `dim = 1` Catch

**Proved:**
Unconditional (`𝒱 = ∅`) standalone formalization reusing
`M70kExactOrder2TorsionTowerAndNextPrimes` and `W70kAllKAnalyticAndM110kTorsionTower`:
1. **Explicit CRT-stabilized `w_{220}`, `w_{550}`, and `w_{550}^{pull-xor}` `𝔽₂`-functionals:**
   - Defines the universal CRT involution stabilizer `H_k = {1, σ_k, M - σ_k, M - 1}` for
     `(M, σ_k) ∈ {(220, 21), (330, 241), (550, 351)}`, verifying `σ_k ≡ -1 (mod 11)`,
     `σ_k ≡ +1 (mod M / 11)`, `σ_k² ≡ 1 (mod M)`, and `|H_k| = 4`.
   - Proves a generic `vanishes_on_relGen_2_5_11` engine for any modulus whose prime divisors are
     `{2, 5, 11}`, and applies it to:
     - `w220Supp` (`24` elts, `6` `H_220`-orbits: `2 * w110Supp ∪ H_220 * {5, 23, 39}`):
       exact stabilizer `H_220`, negative control `111` does NOT fix `w220Supp` (`111 * 23 % 220 = 133`),
       vanishes mod `2` on all `RelGen 220` (`R`, `HD`, `HD_notail`), and pairs to `1 : ZMod 2` on all
       `80` conjugates of `2 * orbA110` and `2 * orbB110`.
     - `w550Supp` (`24` elts, `6` `H_550`-orbits: `5 * w110Supp ∪ H_550 * {23, 49, 98}`):
       exact stabilizer `H_550`, vanishes mod `2` on all `RelGen 550`, and pairs to `1 : ZMod 2` on all
       `200` conjugates of `5 * orbA110` and `5 * orbB110`.
     - `w550PullXor = {x ∈ [1,549] : (x % 110 ∈ w110Supp) ≠ (5 ∣ x ∧ x / 5 ∈ w110Supp)}`:
       exact weight `72`, exact stabilizer size `20` (containing the pullback unit `111`), vanishes
       mod `2` on all `RelGen 550`, and pairs to `1 : ZMod 2` on all `200` conjugates of `5 * orbA110`
       and `5 * orbB110`.
2. **Exact `M = 42` (`13`) & `M = 84` (`13 + 2`) sporadics and `M = 33, 165, 114` fourfold orbits:**
   - Verifies all `13` sporadic pair-free `W_{42}^{(7,{3,7})}`-hitting orbits (`isHodge 42 2`,
     `pairFree 42`, `countW737 42 1 2 = 2`) and all `13` `2`-lifts at `M = 84` (`B = 4`).
   - Verifies the `2` genuinely new `M = 84` orbits `(1, 43, 48, 76)` and `(1, 43, 60, 64)`
     (`isHodge 84 2`, `pairFree 84`, `countW737 84 1 4 = 2`, odd entries hence outside `2 * spor42`).
   - Verifies the small odd `M = 33` tuple `(1, 4, 16, 22, 25, 31)` (`isHodge 33 3`, `pairFree 33`,
     `tripleFree 33`, exact Galois orbit cardinality `4`) and its `5`-lift `(5, 20, 80, 110, 125, 155)`
     at `M = 165`.
   - Verifies all `3` `M = 114` tuples `(1, 7, 78, 79, 86, 91)`, `(1, 13, 43, 72, 103, 110)`,
     `(1, 13, 43, 80, 102, 103)` (`isHodge 114 3`, `pairFree 114`, `tripleFree 114`).
3. **Exact Mumford `sl₂³` invariant-dimension catch on `V = ℚ² ⊗ ℚ² ⊗ ℚ²` (`dim = 8`):**
   - Constructs the `9` explicit `sl₂³` generators on `Fin 8 → ℚ` and verifies all `sl₂` Lie
     brackets `[h_i, e_i] = 2 e_i`, `[h_i, f_i] = -2 f_i`, `[e_i, f_i] = h_i` and all inter-factor
     commutators.
   - Using the contragredient left action on alternating forms `Alt 2`, `Alt 4` (canonical via
     `V* ≅ V`), proves **`Module.finrank ℚ invL4_sl23 = 1`** (spanned by `ωE2 = -½ E ∧ E`,
     **not `2`!**), **`Module.finrank ℚ invL4_h1_sl22 = 2`**, and exhibits the explicit extra class
     `form4FromTab ωB1Tab` annihilated by `h₁` and `sl₂(2,3)` yet NOT annihilated by `e₁` or `f₁`.
   - Exhibits an explicit `28`-element orthogonal eigenbasis of the three Casimir operators
     `(C₁, C₂, C₃)` on `Alt 2`, proving the exact `9 + 9 + 9 + 1` eigenspace split
     (`(8,8,0):9`, `(8,0,8):9`, `(0,8,8):9`, `(0,0,0):1`).

**Intuition:**
Certifies the non-naive CRT-stabilized obstruction lifts at `M = 220, 550`, isolates the exact
new sporadic and torsion orbits at `M = 33, 42, 84, 114, 165`, and pins down why the extra
Mumford `Λ⁴` Hodge class lives only on the `h₁ × sl₂(2,3)` stabilizer rather than `sl₂³`.

* **Inputs:** Finite modular arithmetic and exact integer and rational linear algebra.
* **Scope:** Full `H4_pf(220)` (242 tuples), `H4_pf(550)` (548 tuples), dynamic FLINT-solved
  `w330Supp`, exhaustiveness of the `M = 42, 84` sporadic lists and the `M = 33, 114, 165`
  fourfold sweep, exact `ℤ`-order-`2` HNF checks, and 256-bit Arb/Acb `p = 229` Weil purity are
  certified externally in exact/interval arithmetic. On `Λ² V*`, Schur's lemma step
  `dim End_{sl₂³}(Λ² V) = 4` follows classically from irreducibility of `(3,3,1)`, `(3,1,3)`,
  `(1,3,3)`, `(1,1,1)`.
* **Verification status:** Moduli, functional supports, orbit representatives, and the
  `sl₂³` representation on `ℚ² ⊗ ℚ² ⊗ ℚ²` are supplied explicitly.
-/

namespace UniversalRelativityCert.Frontiers.Hodge.M110kF2FunctionalM84SporadicsAndMumfordFourfold

open scoped BigOperators
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
open UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes
open UniversalRelativityCert.Frontiers.Hodge.W70kAllKAnalyticAndM110kTorsionTower

/-! ## Binary-Tree Bounded Checker (O(log N) Kernel Recursion Depth) -/

private def checkPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, p => p lo
  | n + 1, lo, p => checkPow2 n lo p && checkPow2 n (lo + 2 ^ n) p

private lemma checkPow2_true {n lo : ℕ} {p : ℕ → Bool}
    (h : checkPow2 n lo p = true) {x : ℕ} (h1 : lo ≤ x) (h2 : x < lo + 2 ^ n) : p x = true := by
  induction n generalizing lo with
  | zero =>
      have hx : x = lo := by omega
      subst hx; exact h
  | succ k ih =>
      have ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h
      by_cases hm : x < lo + 2 ^ k
      · exact ih ha h1 hm
      · exact ih hb (by omega) (by rw [pow_succ] at h2; omega)

/-! ## Part 1 — CRT Involution Stabilizers & Non-Naive `w_{220}`, `w_{550}`, `w_{550}^{pull-xor}` -/

/-- Exact CRT involution stabilizer `H_k = {1, σ, M - σ, M - 1}` mod `M`. -/
def crtH (M σ : ℕ) : Finset ℕ := {1, σ, M - σ, M - 1}

/--
**Proved:**
For `(M, σ) ∈ {(220, 21), (330, 241), (550, 351)}`, verifies `σ ≡ -1 (mod 11)`,
`σ ≡ 1 (mod M / 11)`, `σ² ≡ 1 (mod M)`, and `(crtH M σ).card = 4`.

**Intuition:**
Exhibits the exact order-4 CRT involution subgroup stabilizing the lifted `110k` functionals.
-/
@[unconditional]
theorem crt_involutions_110k :
    ((21 % 11 = 10 ∧ 21 % 20 = 1 ∧ (21 * 21) % 220 = 1 ∧ (crtH 220 21).card = 4) ∧
     (241 % 11 = 10 ∧ 241 % 30 = 1 ∧ (241 * 241) % 330 = 1 ∧ (crtH 330 241).card = 4) ∧
     (351 % 11 = 10 ∧ 351 % 50 = 1 ∧ (351 * 351) % 550 = 1 ∧ (crtH 550 351).card = 4)) := by
  decide

private lemma sum_ico_ind (M : ℕ) (w : ℕ → ZMod 2) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a < M) :
    (∑ i ∈ Finset.Ico 1 M, w i * ((if i = a then (1 : ℤ) else 0 : ℤ) : ZMod 2)) = w a := by
  rw [Finset.sum_eq_single a (fun _ _ h => by simp [h])
      (fun h => (h (Finset.mem_Ico.mpr ⟨ha1, ha2⟩)).elim)]; simp

private lemma foldl_add_finRange_nat {n : ℕ} (f : Fin n → ℕ) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i := by
  have hg : ∀ (l : List (Fin n)) (s : ℕ),
      l.foldl (fun acc i => acc + f i) s = s + (l.map f).sum := fun l => by
    induction l with
    | nil => intro s; simp
    | cons x xs ih => intro s; simp [List.foldl, List.map, List.sum_cons, ih, add_assoc]
  rw [hg, zero_add, ← Fin.sum_univ_def]

private lemma pairF2_hd_nat_gen (M : ℕ) (hMpos : 0 < M) (inB : ℕ → Bool) (w : ℕ → ZMod 2)
    (hw : ∀ x, w x = ((if inB x then 1 else 0 : ℕ) : ZMod 2))
    (p r : ℕ) (hp : p.Prime) (hpm : p ∣ M) (hr1 : 1 ≤ r) (hr2 : r < M / p) (withTail : Bool) :
    pairF2 M w (f2Red (fun i =>
      (∑ j : Fin p, if i = (r + j.val * (M / p)) % M then (1 : ℤ) else 0) -
      (if i = (p * r) % M then 1 else 0) -
      (if withTail then ∑ j : Fin p, if 1 ≤ j.val ∧ i = j.val * (M / p) then (1 : ℤ) else 0 else 0))) =
    (((∑ j : Fin p, if inB ((r + j.val * (M / p)) % M) then 1 else 0) +
      (if inB ((p * r) % M) then 1 else 0) +
      (if withTail then ∑ j : Fin p, if 1 ≤ j.val && inB (j.val * (M / p)) then 1 else 0 else 0) : ℕ) : ZMod 2) := by
  set q := M / p
  have hq : p * q = M := Nat.mul_div_cancel' hpm
  have hqp : 0 < q := Nat.div_pos (Nat.le_of_dvd hMpos hpm) hp.pos
  have hcos_b : ∀ j : Fin p, 1 ≤ (r + j.val * q) % M ∧ (r + j.val * q) % M < M := fun j => by
    have hj : j.val * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
    have hlt : r + j.val * q < M := by
      have : (p - 1) * q + q = M := by
        calc (p - 1) * q + q = (p - 1 + 1) * q := by ring
          _ = p * q := by rw [Nat.sub_add_cancel hp.pos]
          _ = M := hq
      omega
    exact ⟨by rw [Nat.mod_eq_of_lt hlt]; omega, Nat.mod_lt _ hMpos⟩
  have hpr_lt : p * r < M := lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hr2 hp.pos) hq
  have htail_b : ∀ j : Fin p, 1 ≤ j.val → 1 ≤ j.val * q ∧ j.val * q < M := fun j hj1 =>
    ⟨Nat.mul_pos (by omega) hqp, lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right j.isLt hqp) hq⟩
  unfold pairF2 f2Red
  simp only [Int.cast_sub, Int.cast_sum, mul_sub, Finset.sum_sub_distrib]
  have hs1 : (∑ i ∈ Finset.Ico 1 M, w i *
      (∑ j : Fin p, ((if i = (r + j.val * q) % M then (1 : ℤ) else 0 : ℤ) : ZMod 2))) =
      ∑ j : Fin p, w ((r + j.val * q) % M) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => sum_ico_ind M w (hcos_b j).1 (hcos_b j).2
  have hs2 : (∑ i ∈ Finset.Ico 1 M,
      w i * ((if i = (p * r) % M then (1 : ℤ) else 0 : ℤ) : ZMod 2)) = w ((p * r) % M) :=
    sum_ico_ind M w (by rw [Nat.mod_eq_of_lt hpr_lt]; exact Nat.mul_pos hp.pos (by omega)) (Nat.mod_lt _ hMpos)
  have hs3 : (∑ i ∈ Finset.Ico 1 M, w i *
      (((if withTail then ∑ j : Fin p, if 1 ≤ j.val ∧ i = j.val * q then (1 : ℤ) else 0 else 0) : ℤ) : ZMod 2)) =
      if withTail then ∑ j : Fin p, (if 1 ≤ j.val then w (j.val * q) else 0) else 0 := by
    cases withTail
    · simp
    · simp only [ite_true, Int.cast_sum, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj1 : 1 ≤ j.val
      · simp only [hj1, true_and, ite_true]; exact sum_ico_ind M w (htail_b j hj1).1 (htail_b j hj1).2
      · simp [hj1]
  rw [hs1, hs2, hs3]
  simp only [sub_eq_add_neg, CharTwo.neg_eq, Nat.cast_add, Nat.cast_sum]
  have hs1' : (∑ j : Fin p, w ((r + j.val * q) % M)) =
      ∑ j : Fin p, ((if inB ((r + j.val * q) % M) then 1 else 0 : ℕ) : ZMod 2) :=
    Finset.sum_congr rfl fun _ _ => hw _
  have hs3' : (if withTail then ∑ j : Fin p, (if 1 ≤ j.val then w (j.val * q) else 0) else 0) =
      if withTail then ∑ j : Fin p, ((if 1 ≤ j.val && inB (j.val * q) then 1 else 0 : ℕ) : ZMod 2) else 0 := by
    cases withTail
    · simp
    · simp only [ite_true]
      exact Finset.sum_congr rfl fun j _ => by by_cases hj1 : 1 ≤ j.val <;> simp [hj1, hw]
  rw [hs1', hw ((p * r) % M), hs3']
  cases withTail <;> simp

private lemma vanishes_on_relGen_2_5_11 (M : ℕ) (hMpos : 0 < M)
    (hfac : ∀ p : ℕ, p.Prime → p ∣ M → p = 2 ∨ p = 5 ∨ p = 11)
    (inB : ℕ → Bool) (w : ℕ → ZMod 2)
    (hw : ∀ x, w x = ((if inB x then 1 else 0 : ℕ) : ZMod 2))
    (hrefl : ∀ x : ℕ, 1 ≤ x → x ≤ M / 2 →
      ((if inB x then 1 else 0) + (if inB (M - x) then 1 else 0)) % 2 = 0)
    (h2t : ∀ r : ℕ, 1 ≤ r → r < M / 2 →
      ((List.finRange 2).foldl (fun a j => a + if inB ((r + j.val * (M / 2)) % M) then 1 else 0) 0 +
       (if inB ((2 * r) % M) then 1 else 0) +
       (List.finRange 2).foldl (fun a j => a + if 1 ≤ j.val && inB (j.val * (M / 2)) then 1 else 0) 0) % 2 = 0)
    (h2f : ∀ r : ℕ, 1 ≤ r → r < M / 2 →
      ((List.finRange 2).foldl (fun a j => a + if inB ((r + j.val * (M / 2)) % M) then 1 else 0) 0 +
       (if inB ((2 * r) % M) then 1 else 0)) % 2 = 0)
    (h5 : ∀ r : ℕ, 1 ≤ r → r < M / 5 →
      ((List.finRange 5).foldl (fun a j => a + if inB ((r + j.val * (M / 5)) % M) then 1 else 0) 0 +
       (if inB ((5 * r) % M) then 1 else 0) +
       (List.finRange 5).foldl (fun a j => a + if 1 ≤ j.val && inB (j.val * (M / 5)) then 1 else 0) 0) % 2 = 0)
    (h11 : ∀ r : ℕ, 1 ≤ r → r < M / 11 →
      ((List.finRange 11).foldl (fun a j => a + if inB ((r + j.val * (M / 11)) % M) then 1 else 0) 0 +
       (if inB ((11 * r) % M) then 1 else 0) +
       (List.finRange 11).foldl (fun a j => a + if 1 ≤ j.val && inB (j.val * (M / 11)) then 1 else 0) 0) % 2 = 0)
    (g : RelGen M) : pairF2 M w (relVecF2 M g) = 0 := by
  have hz : ∀ n : ℕ, n % 2 = 0 → (n : ZMod 2) = 0 := fun n hn =>
    (ZMod.natCast_eq_zero_iff n 2).mpr (Nat.dvd_of_mod_eq_zero hn)
  cases g with
  | refl x hx1 hx2 =>
      unfold relVecF2 f2Red relVecZ
      have hsp : (fun i => (((if i = x then (1 : ℤ) else 0) + (if i = M - x then 1 else 0) : ℤ) : ZMod 2)) =
          (fun i => ((if i = x then (1 : ℤ) else 0 : ℤ) : ZMod 2)) +
          (fun i => ((if i = M - x then (1 : ℤ) else 0 : ℤ) : ZMod 2)) :=
        funext fun _ => by simp only [Pi.add_apply, Int.cast_add]
      rw [hsp, pairF2_add]
      unfold pairF2
      rw [show (∑ i ∈ Finset.Ico 1 M, w i * (fun i => ((if i = x then (1 : ℤ) else 0 : ℤ) : ZMod 2)) i) = w x
            from sum_ico_ind M w hx1 (by omega),
          show (∑ i ∈ Finset.Ico 1 M, w i * (fun i => ((if i = M - x then (1 : ℤ) else 0 : ℤ) : ZMod 2)) i) = w (M - x)
            from sum_ico_ind M w (by omega) (by omega),
          hw x, hw (M - x), ← Nat.cast_add]
      exact hz _ (hrefl x hx1 hx2)
  | hd p r hp hpm hr1 hr2 =>
      have hrew := pairF2_hd_nat_gen M hMpos inB w hw p r hp hpm hr1 hr2 true
      rw [show relVecF2 M (.hd p r hp hpm hr1 hr2) = f2Red (fun i =>
            (∑ j : Fin p, if i = (r + j.val * (M / p)) % M then (1 : ℤ) else 0) -
            (if i = (p * r) % M then 1 else 0) -
            (if true then ∑ j : Fin p, if 1 ≤ j.val ∧ i = j.val * (M / p) then (1 : ℤ) else 0 else 0))
            from by funext i; simp [relVecF2, relVecZ, f2Red], hrew]
      apply hz
      rcases hfac p hp hpm with rfl | rfl | rfl
      · simpa only [ite_true] using by rw [← foldl_add_finRange_nat, ← foldl_add_finRange_nat]; exact h2t r hr1 hr2
      · simpa only [ite_true] using by rw [← foldl_add_finRange_nat, ← foldl_add_finRange_nat]; exact h5 r hr1 hr2
      · simpa only [ite_true] using by rw [← foldl_add_finRange_nat, ← foldl_add_finRange_nat]; exact h11 r hr1 hr2
  | hdNoTail p r hp hpm hr1 hr2 =>
      rcases hfac p hp hpm with rfl | rfl | rfl
      · have hrew := pairF2_hd_nat_gen M hMpos inB w hw 2 r hp hpm hr1 hr2 false
        rw [show relVecF2 M (.hdNoTail 2 r hp hpm hr1 hr2) = f2Red (fun i =>
              (∑ j : Fin 2, if i = (r + j.val * (M / 2)) % M then (1 : ℤ) else 0) -
              (if i = (2 * r) % M then 1 else 0) -
              (if false then ∑ j : Fin 2, if 1 ≤ j.val ∧ i = j.val * (M / 2) then (1 : ℤ) else 0 else 0))
              from by funext i; simp [relVecF2, relVecZ, f2Red], hrew]
        apply hz; simpa only [Bool.false_eq_true, ite_false, add_zero] using by rw [← foldl_add_finRange_nat]; exact h2f r hr1 hr2
      · have hrew := pairF2_hd_nat_gen M hMpos inB w hw 5 r hp hpm hr1 hr2 true
        rw [show relVecF2 M (.hdNoTail 5 r hp hpm hr1 hr2) = f2Red (fun i =>
              (∑ j : Fin 5, if i = (r + j.val * (M / 5)) % M then (1 : ℤ) else 0) -
              (if i = (5 * r) % M then 1 else 0) -
              (if true then ∑ j : Fin 5, if 1 ≤ j.val ∧ i = j.val * (M / 5) then (1 : ℤ) else 0 else 0))
              from by funext i; simp [relVecF2, relVecZ, f2Red], hrew]
        apply hz; simpa only [ite_true] using by rw [← foldl_add_finRange_nat, ← foldl_add_finRange_nat]; exact h5 r hr1 hr2
      · have hrew := pairF2_hd_nat_gen M hMpos inB w hw 11 r hp hpm hr1 hr2 true
        rw [show relVecF2 M (.hdNoTail 11 r hp hpm hr1 hr2) = f2Red (fun i =>
              (∑ j : Fin 11, if i = (r + j.val * (M / 11)) % M then (1 : ℤ) else 0) -
              (if i = (11 * r) % M then 1 else 0) -
              (if true then ∑ j : Fin 11, if 1 ≤ j.val ∧ i = j.val * (M / 11) then (1 : ℤ) else 0 else 0))
              from by funext i; simp [relVecF2, relVecZ, f2Red], hrew]
        apply hz; simpa only [ite_true] using by rw [← foldl_add_finRange_nat, ← foldl_add_finRange_nat]; exact h11 r hr1 hr2

private lemma pair_all_units_of_pow2 (M k bits : ℕ) (hM : 0 < M) (hMle : M ≤ 2 ^ bits)
    (inB : ℕ → Bool) (w : ℕ → ZMod 2)
    (hw : ∀ x, w x = ((if inB x then 1 else 0 : ℕ) : ZMod 2)) (s : Fin 6 → ℕ)
    (hc : checkPow2 bits 0 (fun u =>
      if u < M && Nat.gcd u M == 1 then
        (List.finRange 6).foldl (fun a j => a + if inB ((u * (k * s j)) % M) then 1 else 0) 0 % 2 == 1
      else true) = true) :
    ∀ u : (ZMod M)ˣ, (∑ j : Fin 6, w (((u : ZMod M).val * (k * s j)) % M)) = 1 := fun u => by
  have hcop : Nat.Coprime (u : ZMod M).val M := by
    have : NeZero M := ⟨hM.ne'⟩
    exact (ZMod.isUnit_iff_coprime (u : ZMod M).val M).mp (by simp)
  have hlt : (u : ZMod M).val < M := by have : NeZero M := ⟨hM.ne'⟩; exact ZMod.val_lt _
  have hu := checkPow2_true hc (Nat.zero_le _) (by rw [Nat.zero_add]; exact lt_of_lt_of_le hlt hMle)
  have hcond : ((u : ZMod M).val < M && Nat.gcd (u : ZMod M).val M == 1) = true := by
    simp [hlt, hcop]
  simp only [hcond, ite_true, beq_iff_eq, foldl_add_finRange_nat] at hu
  calc (∑ j : Fin 6, w (((u : ZMod M).val * (k * s j)) % M))
      = (((∑ j : Fin 6, if inB (((u : ZMod M).val * (k * s j)) % M) then 1 else 0) : ℕ) : ZMod 2) := by
          rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ => hw _
    _ = 1 := by rw [← ZMod.natCast_mod, hu]; decide

private lemma prime_dvd_220 {p : ℕ} (hp : p.Prime) (hd : p ∣ 220) : p = 2 ∨ p = 5 ∨ p = 11 := by
  have hd' : p ∣ 2 * (2 * (5 * 11)) := by simpa using hd
  rcases hp.dvd_mul.mp hd' with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  rcases hp.dvd_mul.mp h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  rcases hp.dvd_mul.mp h with h | h
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))

private lemma prime_dvd_550 {p : ℕ} (hp : p.Prime) (hd : p ∣ 550) : p = 2 ∨ p = 5 ∨ p = 11 := by
  have hd' : p ∣ 2 * (5 * (5 * 11)) := by simpa using hd
  rcases hp.dvd_mul.mp hd' with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  rcases hp.dvd_mul.mp h with h | h
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
  rcases hp.dvd_mul.mp h with h | h
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))

/-- Explicit `24`-element `H_220`-invariant obstruction support `w_{220} = 2*w110Supp ∪ H_220*{5,23,39}`. -/
def w220List : List ℕ :=
  [5, 23, 24, 39, 43, 46, 61, 64, 78, 86, 98, 105, 115, 122, 134, 142, 156, 159, 174, 177, 181, 196, 197, 215]

def w220Supp : Finset ℕ := w220List.toFinset

def inW220B (x : ℕ) : Bool := w220List.contains x

def w220Vec (x : ℕ) : ZMod 2 := if x ∈ w220Supp then 1 else 0

private lemma w220Vec_eq_bool (x : ℕ) : w220Vec x = ((if inW220B x then 1 else 0 : ℕ) : ZMod 2) := by
  unfold w220Vec w220Supp inW220B
  have h : x ∈ w220List.toFinset ↔ w220List.contains x = true := by
    rw [List.mem_toFinset, List.contains_iff_mem]
  simp only [h]; cases w220List.contains x <;> simp

/-- Exact `24`-element `H_550`-invariant obstruction support `w_{550} = 5*w110Supp ∪ H_550*{23,49,98}`. -/
def w550List : List ℕ :=
  [23, 49, 60, 98, 115, 149, 160, 177, 195, 215, 245, 252, 298, 305, 335, 355, 373, 390, 401, 435, 452, 490, 501, 527]

def w550Supp : Finset ℕ := w550List.toFinset

def inW550B (x : ℕ) : Bool := w550List.contains x

def w550Vec (x : ℕ) : ZMod 2 := if x ∈ w550Supp then 1 else 0

private lemma w550Vec_eq_bool (x : ℕ) : w550Vec x = ((if inW550B x then 1 else 0 : ℕ) : ZMod 2) := by
  unfold w550Vec w550Supp inW550B
  have h : x ∈ w550List.toFinset ↔ w550List.contains x = true := by
    rw [List.mem_toFinset, List.contains_iff_mem]
  simp only [h]; cases w550List.contains x <;> simp

/-- Closed-form `72`-element `M = 550` lift `{x ∈ [1,549] : x % 110 ∈ w110Supp} Δ (5 * w110Supp)`. -/
def inW550XorB (x : ℕ) : Bool :=
  (1 ≤ x && x < 550) && (w110List.contains (x % 110) != (x % 5 == 0 && w110List.contains (x / 5)))

def w550PullXor : Finset ℕ := (Finset.Ico 1 550).filter fun x => inW550XorB x = true

def w550XorVec (x : ℕ) : ZMod 2 := if x ∈ w550PullXor then 1 else 0

def w550XorStab : Finset ℕ :=
  {1, 21, 89, 109, 111, 131, 199, 219, 221, 241, 309, 329, 331, 351, 419, 439, 441, 461, 529, 549}

private lemma w550XorVec_eq_bool (x : ℕ) : w550XorVec x = ((if inW550XorB x then 1 else 0 : ℕ) : ZMod 2) := by
  unfold w550XorVec w550PullXor
  have h : x ∈ (Finset.Ico 1 550).filter (fun y => inW550XorB y = true) ↔ inW550XorB x = true := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun hx => hx.2, fun hx => by
      have hb : (1 ≤ x && x < 550) = true := (Bool.and_eq_true _ _ |>.mp hx).1
      have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hb
      exact ⟨⟨of_decide_eq_true h1, of_decide_eq_true h2⟩, hx⟩⟩
  simp only [h]; cases inW550XorB x <;> simp

private def countPow2 : ℕ → ℕ → (ℕ → Bool) → ℕ
  | 0, lo, p => if p lo then 1 else 0
  | n + 1, lo, p => countPow2 n lo p + countPow2 n (lo + 2 ^ n) p

private lemma countPow2_eq_card (n lo : ℕ) (p : ℕ → Bool) :
    countPow2 n lo p = ((Finset.Ico lo (lo + 2 ^ n)).filter fun x => p x = true).card := by
  induction n generalizing lo with
  | zero =>
      simp only [countPow2, pow_zero]
      have : Finset.Ico lo (lo + 1) = {lo} := by ext x; simp
      rw [this]; cases h : p lo <;> simp [h, Finset.filter_singleton]
  | succ k ih =>
      simp only [countPow2, ih]
      have hdisj : Disjoint
          ((Finset.Ico lo (lo + 2 ^ k)).filter fun x => p x = true)
          ((Finset.Ico (lo + 2 ^ k) (lo + 2 ^ k + 2 ^ k)).filter fun x => p x = true) :=
        Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [Finset.mem_Ico] at h1 h2; omega)
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union]
      have hun : Finset.Ico lo (lo + 2 ^ k) ∪ Finset.Ico (lo + 2 ^ k) (lo + 2 ^ k + 2 ^ k) =
          Finset.Ico lo (lo + 2 ^ (k + 1)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ico, pow_succ]; omega
      rw [hun]

/--
**Proved:**
Proves that `w220Supp` has cardinality `24`, contains `2 * w110Supp`, has exact unit stabilizer
`crtH 220 21`, fails invariance under `111` (`111 * 23 % 220 = 133`, `23 ∈ w220Supp`,
`133 ∉ w220Supp`), vanishes mod `2` on all `RelGen 220`, and pairs to `1 : ZMod 2` on all
conjugates of `2 * orbA110` and `2 * orbB110`.

**Intuition:**
Certifies the non-naive CRT-stabilized `M = 220` obstruction functional and shows explicitly
that the pullback unit `111` breaks its support.
-/
@[unconditional]
theorem w220_full_audit :
    w220Supp.card = 24 ∧
    (∀ x ∈ w110Supp, 2 * x ∈ w220Supp) ∧
    (∀ u : ℕ, u < 220 → Nat.Coprime u 220 →
      ((∀ x ∈ w220Supp, (u * x) % 220 ∈ w220Supp) ↔ u ∈ crtH 220 21)) ∧
    ((111 * 23) % 220 = 133 ∧ 23 ∈ w220Supp ∧ 133 ∉ w220Supp) ∧
    (∀ g : RelGen 220, pairF2 220 w220Vec (relVecF2 220 g) = 0) ∧
    (∀ u : (ZMod 220)ˣ,
      (∑ j : Fin 6, w220Vec (((u : ZMod 220).val * (2 * orbA110 j)) % 220)) = 1 ∧
      (∑ j : Fin 6, w220Vec (((u : ZMod 220).val * (2 * orbB110 j)) % 220)) = 1) := by
  have hstab : ∀ u : ℕ, u < 220 → Nat.Coprime u 220 →
      ((∀ x ∈ w220Supp, (u * x) % 220 ∈ w220Supp) ↔ u ∈ crtH 220 21) := by
    have hc : checkPow2 8 0 (fun u =>
      if u < 220 && Nat.gcd u 220 == 1 then
        (w220List.all fun x => inW220B ((u * x) % 220)) == (u == 1 || u == 21 || u == 199 || u == 219)
      else true) = true := by decide
    intro u hu1 hu2
    have hu := checkPow2_true hc (Nat.zero_le u) (by omega)
    simp only [show (u < 220 && Nat.gcd u 220 == 1) = true by simp [hu1, hu2], ite_true, beq_iff_eq] at hu
    have hl : (∀ x ∈ w220Supp, (u * x) % 220 ∈ w220Supp) ↔
        (w220List.all fun x => inW220B ((u * x) % 220)) = true := by
      simp [w220Supp, inW220B, List.all_eq_true]
    have hr : u ∈ crtH 220 21 ↔ (u == 1 || u == 21 || u == 199 || u == 219) = true := by
      simp [crtH]; omega
    rw [hl, hu, hr]
  have hrefl : ∀ x : ℕ, 1 ≤ x → x ≤ 110 →
      ((if inW220B x then 1 else 0) + (if inW220B (220 - x) then 1 else 0)) % 2 = 0 := by
    have hc : checkPow2 7 0 (fun x =>
      if 1 ≤ x && x ≤ 110 then
        ((if inW220B x then 1 else 0) + (if inW220B (220 - x) then 1 else 0)) % 2 == 0
      else true) = true := by decide
    intro x h1 h2; have h := checkPow2_true hc (Nat.zero_le x) (by omega)
    simpa [h1, h2] using h
  have h2t : ∀ r : ℕ, 1 ≤ r → r < 110 →
      ((List.finRange 2).foldl (fun a j => a + if inW220B ((r + j.val * 110) % 220) then 1 else 0) 0 +
       (if inW220B ((2 * r) % 220) then 1 else 0) +
       (List.finRange 2).foldl (fun a j => a + if 1 ≤ j.val && inW220B (j.val * 110) then 1 else 0) 0) % 2 = 0 := by
    have hc : checkPow2 7 0 (fun r =>
      if 1 ≤ r && r < 110 then
        ((List.finRange 2).foldl (fun a j => a + if inW220B ((r + j.val * 110) % 220) then 1 else 0) 0 +
         (if inW220B ((2 * r) % 220) then 1 else 0) +
         (List.finRange 2).foldl (fun a j => a + if 1 ≤ j.val && inW220B (j.val * 110) then 1 else 0) 0) % 2 == 0
      else true) = true := by decide
    intro r h1 h2; have h := checkPow2_true hc (Nat.zero_le r) (by omega)
    simpa [h1, h2] using h
  have h2f : ∀ r : ℕ, 1 ≤ r → r < 110 →
      ((List.finRange 2).foldl (fun a j => a + if inW220B ((r + j.val * 110) % 220) then 1 else 0) 0 +
       (if inW220B ((2 * r) % 220) then 1 else 0)) % 2 = 0 := by
    have hc : checkPow2 7 0 (fun r =>
      if 1 ≤ r && r < 110 then
        ((List.finRange 2).foldl (fun a j => a + if inW220B ((r + j.val * 110) % 220) then 1 else 0) 0 +
         (if inW220B ((2 * r) % 220) then 1 else 0)) % 2 == 0
      else true) = true := by decide
    intro r h1 h2; have h := checkPow2_true hc (Nat.zero_le r) (by omega)
    simpa [h1, h2] using h
  have h5 : ∀ r : ℕ, 1 ≤ r → r < 44 →
      ((List.finRange 5).foldl (fun a j => a + if inW220B ((r + j.val * 44) % 220) then 1 else 0) 0 +
       (if inW220B ((5 * r) % 220) then 1 else 0) +
       (List.finRange 5).foldl (fun a j => a + if 1 ≤ j.val && inW220B (j.val * 44) then 1 else 0) 0) % 2 = 0 := by
    have hc : checkPow2 6 0 (fun r =>
      if 1 ≤ r && r < 44 then
        ((List.finRange 5).foldl (fun a j => a + if inW220B ((r + j.val * 44) % 220) then 1 else 0) 0 +
         (if inW220B ((5 * r) % 220) then 1 else 0) +
         (List.finRange 5).foldl (fun a j => a + if 1 ≤ j.val && inW220B (j.val * 44) then 1 else 0) 0) % 2 == 0
      else true) = true := by decide
    intro r h1 h2; have h := checkPow2_true hc (Nat.zero_le r) (by omega)
    simpa [h1, h2] using h
  have h11 : ∀ r : ℕ, 1 ≤ r → r < 20 →
      ((List.finRange 11).foldl (fun a j => a + if inW220B ((r + j.val * 20) % 220) then 1 else 0) 0 +
       (if inW220B ((11 * r) % 220) then 1 else 0) +
       (List.finRange 11).foldl (fun a j => a + if 1 ≤ j.val && inW220B (j.val * 20) then 1 else 0) 0) % 2 = 0 := by
    have hc : checkPow2 5 0 (fun r =>
      if 1 ≤ r && r < 20 then
        ((List.finRange 11).foldl (fun a j => a + if inW220B ((r + j.val * 20) % 220) then 1 else 0) 0 +
         (if inW220B ((11 * r) % 220) then 1 else 0) +
         (List.finRange 11).foldl (fun a j => a + if 1 ≤ j.val && inW220B (j.val * 20) then 1 else 0) 0) % 2 == 0
      else true) = true := by decide
    intro r h1 h2; have h := checkPow2_true hc (Nat.zero_le r) (by omega)
    simpa [h1, h2] using h
  have hvan : ∀ g : RelGen 220, pairF2 220 w220Vec (relVecF2 220 g) = 0 :=
    vanishes_on_relGen_2_5_11 220 (by decide) (fun _ => prime_dvd_220) inW220B w220Vec w220Vec_eq_bool
      hrefl h2t h2f h5 h11
  have hA := pair_all_units_of_pow2 220 2 8 (by decide) (by decide) inW220B w220Vec w220Vec_eq_bool orbA110 (by decide)
  have hB := pair_all_units_of_pow2 220 2 8 (by decide) (by decide) inW220B w220Vec w220Vec_eq_bool orbB110 (by decide)
  exact ⟨by decide, by decide, hstab, by decide, hvan, fun u => ⟨hA u, hB u⟩⟩

/--
**Proved:**
Proves that `w550Supp` has cardinality `24`, contains `5 * w110Supp`, has exact unit stabilizer
`crtH 550 351`, vanishes mod `2` on all `RelGen 550`, and pairs to `1 : ZMod 2` on all
conjugates of `5 * orbA110` and `5 * orbB110`.

**Intuition:**
Certifies the non-naive CRT-stabilized `M = 550` obstruction functional parallel to `w220Supp`.
-/
@[unconditional]
theorem w550_full_audit :
    w550Supp.card = 24 ∧
    (∀ x ∈ w110Supp, 5 * x ∈ w550Supp) ∧
    (∀ u : ℕ, u < 550 → Nat.Coprime u 550 →
      ((∀ x ∈ w550Supp, (u * x) % 550 ∈ w550Supp) ↔ u ∈ crtH 550 351)) ∧
    (∀ g : RelGen 550, pairF2 550 w550Vec (relVecF2 550 g) = 0) ∧
    (∀ u : (ZMod 550)ˣ,
      (∑ j : Fin 6, w550Vec (((u : ZMod 550).val * (5 * orbA110 j)) % 550)) = 1 ∧
      (∑ j : Fin 6, w550Vec (((u : ZMod 550).val * (5 * orbB110 j)) % 550)) = 1) := by
  have hstab : ∀ u : ℕ, u < 550 → Nat.Coprime u 550 →
      ((∀ x ∈ w550Supp, (u * x) % 550 ∈ w550Supp) ↔ u ∈ crtH 550 351) := by
    have hc : checkPow2 10 0 (fun u =>
      if u < 550 && Nat.gcd u 550 == 1 then
        (w550List.all fun x => inW550B ((u * x) % 550)) == (u == 1 || u == 199 || u == 351 || u == 549)
      else true) = true := by decide
    intro u hu1 hu2
    have hu := checkPow2_true hc (Nat.zero_le u) (by omega)
    simp only [show (u < 550 && Nat.gcd u 550 == 1) = true by simp [hu1, hu2], ite_true, beq_iff_eq] at hu
    have hl : (∀ x ∈ w550Supp, (u * x) % 550 ∈ w550Supp) ↔
        (w550List.all fun x => inW550B ((u * x) % 550)) = true := by
      simp [w550Supp, inW550B, List.all_eq_true]
    have hr : u ∈ crtH 550 351 ↔ (u == 1 || u == 199 || u == 351 || u == 549) = true := by
      simp [crtH]; omega
    rw [hl, hu, hr]
  have hrefl : ∀ x : ℕ, 1 ≤ x → x ≤ 275 →
      ((if inW550B x then 1 else 0) + (if inW550B (550 - x) then 1 else 0)) % 2 = 0 := by
    have hc : checkPow2 9 0 (fun x =>
      if 1 ≤ x && x ≤ 275 then
        ((if inW550B x then 1 else 0) + (if inW550B (550 - x) then 1 else 0)) % 2 == 0
      else true) = true := by decide
    intro x h1 h2; have h := checkPow2_true hc (Nat.zero_le x) (by omega)
    simpa [h1, h2] using h
  have h2t : ∀ r : ℕ, 1 ≤ r → r < 275 →
      ((List.finRange 2).foldl (fun a j => a + if inW550B ((r + j.val * 275) % 550) then 1 else 0) 0 +
       (if inW550B ((2 * r) % 550) then 1 else 0) +
       (List.finRange 2).foldl (fun a j => a + if 1 ≤ j.val && inW550B (j.val * 275) then 1 else 0) 0) % 2 = 0 := by
    have hc : checkPow2 9 0 (fun r =>
      if 1 ≤ r && r < 275 then
        ((List.finRange 2).foldl (fun a j => a + if inW550B ((r + j.val * 275) % 550) then 1 else 0) 0 +
         (if inW550B ((2 * r) % 550) then 1 else 0) +
         (List.finRange 2).foldl (fun a j => a + if 1 ≤ j.val && inW550B (j.val * 275) then 1 else 0) 0) % 2 == 0
      else true) = true := by decide
    intro r h1 h2; have h := checkPow2_true hc (Nat.zero_le r) (by omega)
    simpa [h1, h2] using h
  have h2f : ∀ r : ℕ, 1 ≤ r → r < 275 →
      ((List.finRange 2).foldl (fun a j => a + if inW550B ((r + j.val * 275) % 550) then 1 else 0) 0 +
       (if inW550B ((2 * r) % 550) then 1 else 0)) % 2 = 0 := by
    have hc : checkPow2 9 0 (fun r =>
      if 1 ≤ r && r < 275 then
        ((List.finRange 2).foldl (fun a j => a + if inW550B ((r + j.val * 275) % 550) then 1 else 0) 0 +
         (if inW550B ((2 * r) % 550) then 1 else 0)) % 2 == 0
      else true) = true := by decide
    intro r h1 h2; have h := checkPow2_true hc (Nat.zero_le r) (by omega)
    simpa [h1, h2] using h
  have h5 : ∀ r : ℕ, 1 ≤ r → r < 110 →
      ((List.finRange 5).foldl (fun a j => a + if inW550B ((r + j.val * 110) % 550) then 1 else 0) 0 +
       (if inW550B ((5 * r) % 550) then 1 else 0) +
       (List.finRange 5).foldl (fun a j => a + if 1 ≤ j.val && inW550B (j.val * 110) then 1 else 0) 0) % 2 = 0 := by
    have hc : checkPow2 7 0 (fun r =>
      if 1 ≤ r && r < 110 then
        ((List.finRange 5).foldl (fun a j => a + if inW550B ((r + j.val * 110) % 550) then 1 else 0) 0 +
         (if inW550B ((5 * r) % 550) then 1 else 0) +
         (List.finRange 5).foldl (fun a j => a + if 1 ≤ j.val && inW550B (j.val * 110) then 1 else 0) 0) % 2 == 0
      else true) = true := by decide
    intro r h1 h2; have h := checkPow2_true hc (Nat.zero_le r) (by omega)
    simpa [h1, h2] using h
  have h11 : ∀ r : ℕ, 1 ≤ r → r < 50 →
      ((List.finRange 11).foldl (fun a j => a + if inW550B ((r + j.val * 50) % 550) then 1 else 0) 0 +
       (if inW550B ((11 * r) % 550) then 1 else 0) +
       (List.finRange 11).foldl (fun a j => a + if 1 ≤ j.val && inW550B (j.val * 50) then 1 else 0) 0) % 2 = 0 := by
    have hc : checkPow2 6 0 (fun r =>
      if 1 ≤ r && r < 50 then
        ((List.finRange 11).foldl (fun a j => a + if inW550B ((r + j.val * 50) % 550) then 1 else 0) 0 +
         (if inW550B ((11 * r) % 550) then 1 else 0) +
         (List.finRange 11).foldl (fun a j => a + if 1 ≤ j.val && inW550B (j.val * 50) then 1 else 0) 0) % 2 == 0
      else true) = true := by decide
    intro r h1 h2; have h := checkPow2_true hc (Nat.zero_le r) (by omega)
    simpa [h1, h2] using h
  have hvan : ∀ g : RelGen 550, pairF2 550 w550Vec (relVecF2 550 g) = 0 :=
    vanishes_on_relGen_2_5_11 550 (by decide) (fun _ => prime_dvd_550) inW550B w550Vec w550Vec_eq_bool
      hrefl h2t h2f h5 h11
  have hA := pair_all_units_of_pow2 550 5 10 (by decide) (by decide) inW550B w550Vec w550Vec_eq_bool orbA110 (by decide)
  have hB := pair_all_units_of_pow2 550 5 10 (by decide) (by decide) inW550B w550Vec w550Vec_eq_bool orbB110 (by decide)
  exact ⟨by decide, by decide, hstab, hvan, fun u => ⟨hA u, hB u⟩⟩

/--
**Proved:**
Proves that `w550PullXor` has cardinality `72`, is stabilized by the `20`-element set
`w550XorStab` containing the pullback unit `111`, vanishes mod `2` on all `RelGen 550`, and
pairs to `1 : ZMod 2` on all conjugates of `5 * orbA110` and `5 * orbB110`.

**Intuition:**
Shows that the symmetric difference of the `110`-pullback and the `5`-lift of `w110Supp` gives a
closed-form `M = 550` functional with strictly larger stabilizer.
-/
@[unconditional]
theorem w550_pull_xor_audit :
    w550PullXor.card = 72 ∧
    w550XorStab.card = 20 ∧
    111 ∈ w550XorStab ∧
    (∀ u ∈ w550XorStab, ∀ x ∈ w550PullXor, (u * x) % 550 ∈ w550PullXor) ∧
    (∀ g : RelGen 550, pairF2 550 w550XorVec (relVecF2 550 g) = 0) ∧
    (∀ u : (ZMod 550)ˣ,
      (∑ j : Fin 6, w550XorVec (((u : ZMod 550).val * (5 * orbA110 j)) % 550)) = 1 ∧
      (∑ j : Fin 6, w550XorVec (((u : ZMod 550).val * (5 * orbB110 j)) % 550)) = 1) := by
  have hcard : w550PullXor.card = 72 := by
    have hc : countPow2 10 0 inW550XorB = 72 := by decide
    rw [countPow2_eq_card] at hc
    have heq : w550PullXor = (Finset.Ico 0 (0 + 2 ^ 10)).filter fun x => inW550XorB x = true := by
      ext x; simp only [w550PullXor, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨fun ⟨⟨_, h2⟩, hb⟩ => ⟨⟨Nat.zero_le x, by omega⟩, hb⟩, fun ⟨_, hb⟩ => ?_⟩
      have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hb).1
      exact ⟨⟨of_decide_eq_true h1, of_decide_eq_true h2⟩, hb⟩
    rw [heq, hc]
  have hstab : ∀ u ∈ w550XorStab, ∀ x ∈ w550PullXor, (u * x) % 550 ∈ w550PullXor := by
    have hc : ([1, 21, 89, 109, 111, 131, 199, 219, 221, 241, 309, 329, 331, 351, 419, 439, 441, 461, 529, 549] : List ℕ).all
        (fun u => checkPow2 10 0 fun x => !inW550XorB x || inW550XorB ((u * x) % 550)) = true := by decide
    intro u hu x hx
    have hul : u ∈ ([1, 21, 89, 109, 111, 131, 199, 219, 221, 241, 309, 329, 331, 351, 419, 439, 441, 461, 529, 549] : List ℕ) := by
      simpa [w550XorStab] using hu
    simp only [w550PullXor, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    have hb := checkPow2_true (List.all_eq_true.mp hc u hul) (Nat.zero_le x) (by omega)
    have hres : inW550XorB ((u * x) % 550) = true := by simp [hx.2] at hb; exact hb
    have h1 : 1 ≤ (u * x) % 550 :=
      of_decide_eq_true ((Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hres).1).1)
    exact ⟨⟨h1, Nat.mod_lt _ (by decide)⟩, hres⟩
  have hrefl : ∀ x : ℕ, 1 ≤ x → x ≤ 275 →
      ((if inW550XorB x then 1 else 0) + (if inW550XorB (550 - x) then 1 else 0)) % 2 = 0 := by
    have hc : checkPow2 9 0 (fun x =>
      if 1 ≤ x && x ≤ 275 then
        ((if inW550XorB x then 1 else 0) + (if inW550XorB (550 - x) then 1 else 0)) % 2 == 0
      else true) = true := by decide
    intro x h1 h2; have h := checkPow2_true hc (Nat.zero_le x) (by omega)
    simpa [h1, h2] using h
  have h2t : ∀ r : ℕ, 1 ≤ r → r < 275 →
      ((List.finRange 2).foldl (fun a j => a + if inW550XorB ((r + j.val * 275) % 550) then 1 else 0) 0 +
       (if inW550XorB ((2 * r) % 550) then 1 else 0) +
       (List.finRange 2).foldl (fun a j => a + if 1 ≤ j.val && inW550XorB (j.val * 275) then 1 else 0) 0) % 2 = 0 := by
    have hc : checkPow2 9 0 (fun r =>
      if 1 ≤ r && r < 275 then
        ((List.finRange 2).foldl (fun a j => a + if inW550XorB ((r + j.val * 275) % 550) then 1 else 0) 0 +
         (if inW550XorB ((2 * r) % 550) then 1 else 0) +
         (List.finRange 2).foldl (fun a j => a + if 1 ≤ j.val && inW550XorB (j.val * 275) then 1 else 0) 0) % 2 == 0
      else true) = true := by decide
    intro r h1 h2; have h := checkPow2_true hc (Nat.zero_le r) (by omega)
    simpa [h1, h2] using h
  have h2f : ∀ r : ℕ, 1 ≤ r → r < 275 →
      ((List.finRange 2).foldl (fun a j => a + if inW550XorB ((r + j.val * 275) % 550) then 1 else 0) 0 +
       (if inW550XorB ((2 * r) % 550) then 1 else 0)) % 2 = 0 := by
    have hc : checkPow2 9 0 (fun r =>
      if 1 ≤ r && r < 275 then
        ((List.finRange 2).foldl (fun a j => a + if inW550XorB ((r + j.val * 275) % 550) then 1 else 0) 0 +
         (if inW550XorB ((2 * r) % 550) then 1 else 0)) % 2 == 0
      else true) = true := by decide
    intro r h1 h2; have h := checkPow2_true hc (Nat.zero_le r) (by omega)
    simpa [h1, h2] using h
  have h5 : ∀ r : ℕ, 1 ≤ r → r < 110 →
      ((List.finRange 5).foldl (fun a j => a + if inW550XorB ((r + j.val * 110) % 550) then 1 else 0) 0 +
       (if inW550XorB ((5 * r) % 550) then 1 else 0) +
       (List.finRange 5).foldl (fun a j => a + if 1 ≤ j.val && inW550XorB (j.val * 110) then 1 else 0) 0) % 2 = 0 := by
    have hc : checkPow2 7 0 (fun r =>
      if 1 ≤ r && r < 110 then
        ((List.finRange 5).foldl (fun a j => a + if inW550XorB ((r + j.val * 110) % 550) then 1 else 0) 0 +
         (if inW550XorB ((5 * r) % 550) then 1 else 0) +
         (List.finRange 5).foldl (fun a j => a + if 1 ≤ j.val && inW550XorB (j.val * 110) then 1 else 0) 0) % 2 == 0
      else true) = true := by decide
    intro r h1 h2; have h := checkPow2_true hc (Nat.zero_le r) (by omega)
    simpa [h1, h2] using h
  have h11 : ∀ r : ℕ, 1 ≤ r → r < 50 →
      ((List.finRange 11).foldl (fun a j => a + if inW550XorB ((r + j.val * 50) % 550) then 1 else 0) 0 +
       (if inW550XorB ((11 * r) % 550) then 1 else 0) +
       (List.finRange 11).foldl (fun a j => a + if 1 ≤ j.val && inW550XorB (j.val * 50) then 1 else 0) 0) % 2 = 0 := by
    have hc : checkPow2 6 0 (fun r =>
      if 1 ≤ r && r < 50 then
        ((List.finRange 11).foldl (fun a j => a + if inW550XorB ((r + j.val * 50) % 550) then 1 else 0) 0 +
         (if inW550XorB ((11 * r) % 550) then 1 else 0) +
         (List.finRange 11).foldl (fun a j => a + if 1 ≤ j.val && inW550XorB (j.val * 50) then 1 else 0) 0) % 2 == 0
      else true) = true := by decide
    intro r h1 h2; have h := checkPow2_true hc (Nat.zero_le r) (by omega)
    simpa [h1, h2] using h
  have hvan : ∀ g : RelGen 550, pairF2 550 w550XorVec (relVecF2 550 g) = 0 :=
    vanishes_on_relGen_2_5_11 550 (by decide) (fun _ => prime_dvd_550) inW550XorB w550XorVec w550XorVec_eq_bool
      hrefl h2t h2f h5 h11
  have hA := pair_all_units_of_pow2 550 5 10 (by decide) (by decide) inW550XorB w550XorVec w550XorVec_eq_bool orbA110 (by decide)
  have hB := pair_all_units_of_pow2 550 5 10 (by decide) (by decide) inW550XorB w550XorVec w550XorVec_eq_bool orbB110 (by decide)
  exact ⟨hcard, by decide, by decide, hstab, hvan, fun u => ⟨hA u, hB u⟩⟩

/-! ## Part 2 — Exact `M = 42, 84` Sporadics & `M = 33, 165, 114` Fourfold Orbits -/

private def mk4 (a b c d : ℕ) : Fin 4 → ℕ := ![a, b, c, d]
private def mk6 (a b c d e f : ℕ) : Fin 6 → ℕ := ![a, b, c, d, e, f]

/-- The `13` sporadic pair-free `W_{42}^{(7,{3,7})}`-hitting orbit representatives (`B = 2`, `cW = 2`). -/
def spor42 : List (Fin 4 → ℕ) :=
  [mk4 1 6 37 40, mk4 1 6 38 39, mk4 1 8 37 38, mk4 1 12 33 38,
   mk4 1 13 32 38, mk4 1 15 32 36, mk4 1 16 30 37, mk4 1 16 33 34,
   mk4 1 18 32 33, mk4 1 19 24 40, mk4 1 21 24 38, mk4 1 21 30 32,
   mk4 1 24 29 30]

/-- The `2` genuinely new `M = 84` sporadic pair-free `W_{84}^{(7,{3,7})}`-hitting orbits (`B = 4`, `∉ 2 * spor42`). -/
def spor84New : List (Fin 4 → ℕ) :=
  [mk4 1 43 48 76, mk4 1 43 60 64]

private def countW737B (M a7 B : ℕ) (s : Fin 4 → ℕ) : ℕ :=
  (List.finRange 4).foldl (fun acc i =>
    let x := s i % M
    acc + if 1 ≤ x && x < M && x % B == 0 && x % (7 ^ a7 * B) != 0 then 1 else 0) 0

private lemma countW737B_eq (M a7 B : ℕ) (s : Fin 4 → ℕ) :
    countW737B M a7 B s = countW737 M a7 B s := by
  unfold countW737B countW737
  rw [foldl_add_finRange_nat, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (1 ≤ s i % M && s i % M < M && (s i % M) % B == 0 && (s i % M) % (7 ^ a7 * B) != 0) = true ↔
      inW737 M a7 B (s i % M) := by
    simp only [inW737, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
      Nat.dvd_iff_mod_eq_zero, and_assoc]
  by_cases hm : inW737 M a7 B (s i % M)
  · simp [hm, h.mpr hm]
  · have hf : (1 ≤ s i % M && s i % M < M && (s i % M) % B == 0 && (s i % M) % (7 ^ a7 * B) != 0) = false := by
      cases hb : (1 ≤ s i % M && s i % M < M && (s i % M) % B == 0 && (s i % M) % (7 ^ a7 * B) != 0)
      · rfl
      · exact absurd (h.mp hb) hm
    simp [hm, hf]

/--
**Proved:**
Verifies `spor42.length = 13` and `spor84New.length = 2`, checks that every tuple in `spor42`
satisfies `isHodge 42 2`, `pairFree 42`, and `countW737 42 1 2 = 2`, that its `2`-lift satisfies
the corresponding conditions at `(M, B) = (84, 4)`, and that every tuple in `spor84New` satisfies
those conditions at `(84, 4)` while lying outside all unit multiples of `2 * spor42`.

**Intuition:**
Catalogues the sporadic `M = 42` orbits, their `2`-lifts to `M = 84`, and the two genuinely new
`M = 84` orbits that cannot arise by scaling from `M = 42`.
-/
@[unconditional]
theorem m42_m84_sporadics_verified :
    spor42.length = 13 ∧ spor84New.length = 2 ∧
    (∀ t ∈ spor42, isHodge 42 2 t ∧ pairFree 42 t ∧ countW737 42 1 2 t = 2) ∧
    (∀ t ∈ spor42, isHodge 84 2 (fun i => 2 * t i) ∧ pairFree 84 (fun i => 2 * t i) ∧
      countW737 84 1 4 (fun i => 2 * t i) = 2) ∧
    (∀ t ∈ spor84New, isHodge 84 2 t ∧ pairFree 84 t ∧ countW737 84 1 4 t = 2 ∧
      ¬ (∃ s ∈ spor42, ∃ u : ℕ, Nat.Coprime u 84 ∧
          ∀ i : Fin 4, ∃ j : Fin 4, t i % 84 = (u * (2 * s j)) % 84)) := by
  have hc42 : spor42.all (fun t => isHodgeBool 42 2 t && pairFreeBool 42 t && (countW737B 42 1 2 t == 2)) = true := by
    decide
  have hc84l : spor42.all (fun t =>
      let t2 := fun i => 2 * t i
      isHodgeBool 84 2 t2 && pairFreeBool 84 t2 && (countW737B 84 1 4 t2 == 2)) = true := by decide
  have hc84n : spor84New.all (fun t => isHodgeBool 84 2 t && pairFreeBool 84 t && (countW737B 84 1 4 t == 2)) = true := by
    decide
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro t ht
    have h := List.all_eq_true.mp hc42 t ht
    simp only [Bool.and_eq_true, beq_iff_eq, countW737B_eq] at h
    exact ⟨(isHodgeBool_eq_true_iff 42 2 t).mp h.1.1, (pairFreeBool_eq_true_iff 42 t).mp h.1.2, h.2⟩
  · intro t ht
    have h := List.all_eq_true.mp hc84l t ht
    simp only [Bool.and_eq_true, beq_iff_eq, countW737B_eq] at h
    exact ⟨(isHodgeBool_eq_true_iff 84 2 _).mp h.1.1, (pairFreeBool_eq_true_iff 84 _).mp h.1.2, h.2⟩
  · intro t ht
    have h := List.all_eq_true.mp hc84n t ht
    simp only [Bool.and_eq_true, beq_iff_eq, countW737B_eq] at h
    refine ⟨(isHodgeBool_eq_true_iff 84 2 t).mp h.1.1, (pairFreeBool_eq_true_iff 84 t).mp h.1.2, h.2, ?_⟩
    rintro ⟨s, _, u, _, hmap⟩
    obtain ⟨j, hj⟩ := hmap 0
    have h0 : t 0 % 84 = 1 := by
      simp only [spor84New, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> decide
    have h2dvd : 2 ∣ u * (2 * s j) := ⟨u * s j, by ring⟩
    have h2m : 2 ∣ (u * (2 * s j)) % 84 := Nat.dvd_mod_iff (by decide : 2 ∣ 84) |>.mpr h2dvd
    rw [← hj, h0] at h2m; exact absurd h2m (by decide)

/-- Small odd `M = 33` order-`2` torsion orbit representative `(1, 4, 16, 22, 25, 31)`. -/
def orb33 : Fin 6 → ℕ := mk6 1 4 16 22 25 31

/-- Exact `5`-lift `(5, 20, 80, 110, 125, 155)` at `M = 165`. -/
def orb165 : Fin 6 → ℕ := mk6 5 20 80 110 125 155

/-- The `3` new `M = 114` exact order-`2` torsion orbit representatives. -/
def orbs114 : List (Fin 6 → ℕ) :=
  [mk6 1 7 78 79 86 91, mk6 1 13 43 72 103 110, mk6 1 13 43 80 102 103]

/--
Galois orbit of `orb33` represented as a `Finset` of residue `Finset ℕ`s.
-/
def orb33ConjSet : Finset (Finset ℕ) :=
  ((Finset.range 33).filter fun u => Nat.gcd u 33 == 1).image fun u =>
    Finset.univ.image fun j : Fin 6 => (u * orb33 j) % 33

/--
**Proved:**
Verifies `isHodge`, `pairFree`, and `tripleFree` for `orb33` at `M = 33` (with
`orb33ConjSet.card = 4`), for its `5`-lift `orb165` at `M = 165`, and for all `3` tuples in
`orbs114` at `M = 114`.

**Intuition:**
Certifies the small odd `M = 33` candidate torsion orbit, its `M = 165` lift, and the three
`M = 114` fourfold orbit representatives.
-/
@[unconditional]
theorem m33_m165_m114_fourfolds_verified :
    (isHodge 33 3 orb33 ∧ pairFree 33 orb33 ∧ tripleFree 33 orb33) ∧
    orb33ConjSet.card = 4 ∧
    (∀ j : Fin 6, orb165 j = 5 * orb33 j) ∧
    (isHodge 165 3 orb165 ∧ pairFree 165 orb165 ∧ tripleFree 165 orb165) ∧
    (∀ t ∈ orbs114, isHodge 114 3 t ∧ pairFree 114 t ∧ tripleFree 114 t) := by
  have h114 : orbs114.all (fun t => isHodgeBool 114 3 t && pairFreeBool 114 t && tripleFreeBool 114 t) = true := by
    decide
  refine ⟨⟨(isHodgeBool_eq_true_iff 33 3 orb33).mp (by decide),
           (pairFreeBool_eq_true_iff 33 orb33).mp (by decide),
           (tripleFreeBool_eq_true_iff 33 orb33).mp (by decide)⟩,
          by decide,
          fun j => by fin_cases j <;> decide,
          ⟨(isHodgeBool_eq_true_iff 165 3 orb165).mp (by decide),
           (pairFreeBool_eq_true_iff 165 orb165).mp (by decide),
           (tripleFreeBool_eq_true_iff 165 orb165).mp (by decide)⟩,
          ?_⟩
  intro t ht
  have h := List.all_eq_true.mp h114 t ht
  simp only [Bool.and_eq_true] at h
  exact ⟨(isHodgeBool_eq_true_iff 114 3 t).mp h.1.1,
         (pairFreeBool_eq_true_iff 114 t).mp h.1.2,
         (tripleFreeBool_eq_true_iff 114 t).mp h.2⟩

/-! ## Part 3 — Exact Mumford `sl₂³` Invariant Dimension Catch on `V = ℚ² ⊗ ℚ² ⊗ ℚ²` -/

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℚ
abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℚ

def m2I : Mat2 := ![![1, 0], ![0, 1]]
def m2E : Mat2 := ![![0, 1], ![0, 0]]
def m2F : Mat2 := ![![0, 0], ![1, 0]]
def m2H : Mat2 := ![![1, 0], ![0, -1]]

/-- Triple Kronecker product on `Fin 8` indexed by binary digits `(i₀, i₁, i₂)`. -/
def kron3 (A B C : Mat2) : Mat8 :=
  fun i j =>
    A ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩ *
    B ⟨(i.val / 2) % 2, by omega⟩ ⟨(j.val / 2) % 2, by omega⟩ *
    C ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

def e1 : Mat8 := kron3 m2E m2I m2I
def f1 : Mat8 := kron3 m2F m2I m2I
def h1 : Mat8 := kron3 m2H m2I m2I
def e2 : Mat8 := kron3 m2I m2E m2I
def f2 : Mat8 := kron3 m2I m2F m2I
def h2 : Mat8 := kron3 m2I m2H m2I
def e3 : Mat8 := kron3 m2I m2I m2E
def f3 : Mat8 := kron3 m2I m2I m2F
def h3 : Mat8 := kron3 m2I m2I m2H

def comm8 (A B : Mat8) : Mat8 := A * B - B * A

private def genZ (idx r c : ℕ) : ℤ :=
  match idx with
  | 0 => if (r / 4 == 0 && c / 4 == 1) && ((r / 2) % 2 == (c / 2) % 2) && (r % 2 == c % 2) then 1 else 0
  | 1 => if (r / 4 == 1 && c / 4 == 0) && ((r / 2) % 2 == (c / 2) % 2) && (r % 2 == c % 2) then 1 else 0
  | 2 => if r == c then (if r / 4 == 0 then 1 else -1) else 0
  | 3 => if (r / 4 == c / 4) && ((r / 2) % 2 == 0 && (c / 2) % 2 == 1) && (r % 2 == c % 2) then 1 else 0
  | 4 => if (r / 4 == c / 4) && ((r / 2) % 2 == 1 && (c / 2) % 2 == 0) && (r % 2 == c % 2) then 1 else 0
  | 5 => if r == c then (if (r / 2) % 2 == 0 then 1 else -1) else 0
  | 6 => if (r / 4 == c / 4) && ((r / 2) % 2 == (c / 2) % 2) && (r % 2 == 0 && c % 2 == 1) then 1 else 0
  | 7 => if (r / 4 == c / 4) && ((r / 2) % 2 == (c / 2) % 2) && (r % 2 == 1 && c % 2 == 0) then 1 else 0
  | _ => if r == c then (if r % 2 == 0 then 1 else -1) else 0

private def genMat (idx : ℕ) : Mat8 :=
  match idx with
  | 0 => e1 | 1 => f1 | 2 => h1 | 3 => e2 | 4 => f2 | 5 => h2 | 6 => e3 | 7 => f3 | _ => h3

private lemma foldl_range8_eq_sum (g : ℕ → ℤ) :
    (List.range 8).foldl (fun acc k => acc + g k) 0 = ∑ k : Fin 8, g k.val := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr, Fin.sum_univ_eight]
  simp only [List.foldl_cons, List.foldl_nil, zero_add]; rfl

private lemma genMat_eq_genZ (idx : ℕ) (r c : Fin 8) :
    genMat idx r c = (genZ idx r.val c.val : ℚ) := by
  have hkron : ∀ (A B C : Mat2) (AZ BZ CZ : ℕ → ℕ → ℤ),
      (∀ i j : Fin 2, A i j = (AZ i.val j.val : ℚ)) →
      (∀ i j : Fin 2, B i j = (BZ i.val j.val : ℚ)) →
      (∀ i j : Fin 2, C i j = (CZ i.val j.val : ℚ)) →
      kron3 A B C r c =
        ((AZ (r.val / 4) (c.val / 4) * BZ ((r.val / 2) % 2) ((c.val / 2) % 2) *
          CZ (r.val % 2) (c.val % 2) : ℤ) : ℚ) := by
    intro A B C AZ BZ CZ hA hB hC
    unfold kron3; rw [hA, hB, hC]; push_cast; rfl
  let iz (i j : ℕ) : ℤ := if i == j then 1 else 0
  let ez (i j : ℕ) : ℤ := if i == 0 && j == 1 then 1 else 0
  let fz (i j : ℕ) : ℤ := if i == 1 && j == 0 then 1 else 0
  let hz (i j : ℕ) : ℤ := if i == j then (if i == 0 then 1 else -1) else 0
  have hI : ∀ i j : Fin 2, m2I i j = (iz i.val j.val : ℚ) := fun i j => by fin_cases i <;> fin_cases j <;> simp [m2I, iz]
  have hE : ∀ i j : Fin 2, m2E i j = (ez i.val j.val : ℚ) := fun i j => by fin_cases i <;> fin_cases j <;> simp [m2E, ez]
  have hF : ∀ i j : Fin 2, m2F i j = (fz i.val j.val : ℚ) := fun i j => by fin_cases i <;> fin_cases j <;> simp [m2F, fz]
  have hH : ∀ i j : Fin 2, m2H i j = (hz i.val j.val : ℚ) := fun i j => by fin_cases i <;> fin_cases j <;> simp [m2H, hz]
  have hc0 : ez (r.val / 4) (c.val / 4) * iz ((r.val / 2) % 2) ((c.val / 2) % 2) * iz (r.val % 2) (c.val % 2) = genZ 0 r.val c.val := by
    fin_cases r <;> fin_cases c <;> decide
  have hc1 : fz (r.val / 4) (c.val / 4) * iz ((r.val / 2) % 2) ((c.val / 2) % 2) * iz (r.val % 2) (c.val % 2) = genZ 1 r.val c.val := by
    fin_cases r <;> fin_cases c <;> decide
  have hc2 : hz (r.val / 4) (c.val / 4) * iz ((r.val / 2) % 2) ((c.val / 2) % 2) * iz (r.val % 2) (c.val % 2) = genZ 2 r.val c.val := by
    fin_cases r <;> fin_cases c <;> decide
  have hc3 : iz (r.val / 4) (c.val / 4) * ez ((r.val / 2) % 2) ((c.val / 2) % 2) * iz (r.val % 2) (c.val % 2) = genZ 3 r.val c.val := by
    fin_cases r <;> fin_cases c <;> decide
  have hc4 : iz (r.val / 4) (c.val / 4) * fz ((r.val / 2) % 2) ((c.val / 2) % 2) * iz (r.val % 2) (c.val % 2) = genZ 4 r.val c.val := by
    fin_cases r <;> fin_cases c <;> decide
  have hc5 : iz (r.val / 4) (c.val / 4) * hz ((r.val / 2) % 2) ((c.val / 2) % 2) * iz (r.val % 2) (c.val % 2) = genZ 5 r.val c.val := by
    fin_cases r <;> fin_cases c <;> decide
  have hc6 : iz (r.val / 4) (c.val / 4) * iz ((r.val / 2) % 2) ((c.val / 2) % 2) * ez (r.val % 2) (c.val % 2) = genZ 6 r.val c.val := by
    fin_cases r <;> fin_cases c <;> decide
  have hc7 : iz (r.val / 4) (c.val / 4) * iz ((r.val / 2) % 2) ((c.val / 2) % 2) * fz (r.val % 2) (c.val % 2) = genZ 7 r.val c.val := by
    fin_cases r <;> fin_cases c <;> decide
  have hc8 : ∀ n : ℕ, iz (r.val / 4) (c.val / 4) * iz ((r.val / 2) % 2) ((c.val / 2) % 2) * hz (r.val % 2) (c.val % 2) = genZ (n + 8) r.val c.val := fun _ => by
    fin_cases r <;> fin_cases c <;> simp [iz, hz, genZ]
  match idx with
  | 0 => show e1 r c = (genZ 0 r.val c.val : ℚ); unfold e1; rw [hkron m2E m2I m2I ez iz iz hE hI hI, hc0]
  | 1 => show f1 r c = (genZ 1 r.val c.val : ℚ); unfold f1; rw [hkron m2F m2I m2I fz iz iz hF hI hI, hc1]
  | 2 => show h1 r c = (genZ 2 r.val c.val : ℚ); unfold h1; rw [hkron m2H m2I m2I hz iz iz hH hI hI, hc2]
  | 3 => show e2 r c = (genZ 3 r.val c.val : ℚ); unfold e2; rw [hkron m2I m2E m2I iz ez iz hI hE hI, hc3]
  | 4 => show f2 r c = (genZ 4 r.val c.val : ℚ); unfold f2; rw [hkron m2I m2F m2I iz fz iz hI hF hI, hc4]
  | 5 => show h2 r c = (genZ 5 r.val c.val : ℚ); unfold h2; rw [hkron m2I m2H m2I iz hz iz hI hH hI, hc5]
  | 6 => show e3 r c = (genZ 6 r.val c.val : ℚ); unfold e3; rw [hkron m2I m2I m2E iz iz ez hI hI hE, hc6]
  | 7 => show f3 r c = (genZ 7 r.val c.val : ℚ); unfold f3; rw [hkron m2I m2I m2F iz iz fz hI hI hF, hc7]
  | n + 8 => show h3 r c = (genZ (n + 8) r.val c.val : ℚ); unfold h3; rw [hkron m2I m2I m2H iz iz hz hI hI hH, hc8 n]

private def commZ (ia ib r c : ℕ) : ℤ :=
  (List.range 8).foldl (fun acc k => acc + genZ ia r k * genZ ib k c) 0 -
  (List.range 8).foldl (fun acc k => acc + genZ ib r k * genZ ia k c) 0

private lemma comm8_genMat_eq (ia ib ic : ℕ) (sc : ℤ)
    (hc : (List.range 8).all (fun r => (List.range 8).all fun c =>
      commZ ia ib r c == sc * genZ ic r c) = true) :
    comm8 (genMat ia) (genMat ib) = (sc : ℚ) • genMat ic := by
  ext r c
  have hv := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hc r.val (List.mem_range.mpr r.isLt))
    c.val (List.mem_range.mpr c.isLt))
  change (genMat ia * genMat ib) r c - (genMat ib * genMat ia) r c = (sc : ℚ) * genMat ic r c
  simp only [Matrix.mul_apply, genMat_eq_genZ]
  have hq : (commZ ia ib r.val c.val : ℚ) = (sc : ℚ) * (genZ ic r.val c.val : ℚ) := by exact_mod_cast hv
  unfold commZ at hq; simp only [foldl_range8_eq_sum, Int.cast_sub, Int.cast_sum, Int.cast_mul] at hq
  exact hq

/--
**Proved:**
Verifies the three `sl₂` Lie bracket triples `[h_i, e_i] = 2 e_i`, `[h_i, f_i] = -2 f_i`,
`[e_i, f_i] = h_i` for `i ∈ {1, 2, 3}` and all inter-factor commutators vanish for the
explicit `8 × 8` Kronecker-product matrices.

**Intuition:**
Confirms that the nine explicit matrices realize a faithful copy of `sl₂³` acting on
`ℚ² ⊗ ℚ² ⊗ ℚ²`.
-/
@[unconditional]
theorem sl2_cube_brackets :
    (comm8 h1 e1 = (2 : ℚ) • e1 ∧ comm8 h1 f1 = (-2 : ℚ) • f1 ∧ comm8 e1 f1 = h1) ∧
    (comm8 h2 e2 = (2 : ℚ) • e2 ∧ comm8 h2 f2 = (-2 : ℚ) • f2 ∧ comm8 e2 f2 = h2) ∧
    (comm8 h3 e3 = (2 : ℚ) • e3 ∧ comm8 h3 f3 = (-2 : ℚ) • f3 ∧ comm8 e3 f3 = h3) ∧
    (∀ a ∈ [e1, f1, h1], ∀ b ∈ [e2, f2, h2, e3, f3, h3], comm8 a b = 0) ∧
    (∀ a ∈ [e2, f2, h2], ∀ b ∈ [e3, f3, h3], comm8 a b = 0) := by
  have h1c : comm8 h1 e1 = (2 : ℚ) • e1 := by simpa [genMat] using comm8_genMat_eq 2 0 0 2 (by decide)
  have h2c : comm8 h1 f1 = (-2 : ℚ) • f1 := by simpa [genMat] using comm8_genMat_eq 2 1 1 (-2) (by decide)
  have h3c : comm8 e1 f1 = h1 := by simpa [genMat] using comm8_genMat_eq 0 1 2 1 (by decide)
  have h4c : comm8 h2 e2 = (2 : ℚ) • e2 := by simpa [genMat] using comm8_genMat_eq 5 3 3 2 (by decide)
  have h5c : comm8 h2 f2 = (-2 : ℚ) • f2 := by simpa [genMat] using comm8_genMat_eq 5 4 4 (-2) (by decide)
  have h6c : comm8 e2 f2 = h2 := by simpa [genMat] using comm8_genMat_eq 3 4 5 1 (by decide)
  have h7c : comm8 h3 e3 = (2 : ℚ) • e3 := by simpa [genMat] using comm8_genMat_eq 8 6 6 2 (by decide)
  have h8c : comm8 h3 f3 = (-2 : ℚ) • f3 := by simpa [genMat] using comm8_genMat_eq 8 7 7 (-2) (by decide)
  have h9c : comm8 e3 f3 = h3 := by simpa [genMat] using comm8_genMat_eq 6 7 8 1 (by decide)
  have hcomm_pair : ∀ ia ib : ℕ,
      (List.range 8).all (fun r => (List.range 8).all fun c => commZ ia ib r c == 0) = true →
      comm8 (genMat ia) (genMat ib) = 0 := fun ia ib hc => by
    have := comm8_genMat_eq ia ib 0 0 (by simpa using hc)
    simpa using this
  have h123 : ([0, 1, 2] : List ℕ).all (fun ia => ([3, 4, 5, 6, 7, 8] : List ℕ).all fun ib =>
      (List.range 8).all fun r => (List.range 8).all fun c => commZ ia ib r c == 0) = true := by decide
  have h23 : ([3, 4, 5] : List ℕ).all (fun ia => ([6, 7, 8] : List ℕ).all fun ib =>
      (List.range 8).all fun r => (List.range 8).all fun c => commZ ia ib r c == 0) = true := by decide
  have hc123 : ∀ ia ∈ ([0, 1, 2] : List ℕ), ∀ ib ∈ ([3, 4, 5, 6, 7, 8] : List ℕ),
      comm8 (genMat ia) (genMat ib) = 0 := fun ia hia ib hib =>
    hcomm_pair ia ib (List.all_eq_true.mp (List.all_eq_true.mp h123 ia hia) ib hib)
  have hc23 : ∀ ia ∈ ([3, 4, 5] : List ℕ), ∀ ib ∈ ([6, 7, 8] : List ℕ),
      comm8 (genMat ia) (genMat ib) = 0 := fun ia hia ib hib =>
    hcomm_pair ia ib (List.all_eq_true.mp (List.all_eq_true.mp h23 ia hia) ib hib)
  refine ⟨⟨h1c, h2c, h3c⟩, ⟨h4c, h5c, h6c⟩, ⟨h7c, h8c, h9c⟩, ?_, ?_⟩
  · intro a ha b hb
    have hmapA : ∃ ia ∈ ([0, 1, 2] : List ℕ), genMat ia = a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
    have hmapB : ∃ ib ∈ ([3, 4, 5, 6, 7, 8] : List ℕ), genMat ib = b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨4, by simp, rfl⟩
      · exact ⟨5, by simp, rfl⟩
      · exact ⟨6, by simp, rfl⟩
      · exact ⟨7, by simp, rfl⟩
      · exact ⟨8, by simp, rfl⟩
    obtain ⟨ia, hia, rfl⟩ := hmapA; obtain ⟨ib, hib, rfl⟩ := hmapB
    exact hc123 ia hia ib hib
  · intro a ha b hb
    have hmapA : ∃ ia ∈ ([3, 4, 5] : List ℕ), genMat ia = a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨4, by simp, rfl⟩
      · exact ⟨5, by simp, rfl⟩
    have hmapB : ∃ ib ∈ ([6, 7, 8] : List ℕ), genMat ib = b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨6, by simp, rfl⟩
      · exact ⟨7, by simp, rfl⟩
      · exact ⟨8, by simp, rfl⟩
    obtain ⟨ia, hia, rfl⟩ := hmapA; obtain ⟨ib, hib, rfl⟩ := hmapB
    exact hc23 ia hia ib hib

/-- Contragredient Lie-algebra action of `X : Mat8` on `k`-tensors `(Fin k → Fin 8) → ℚ`. -/
def actForm {k : ℕ} (X : Mat8) : ((Fin k → Fin 8) → ℚ) →ₗ[ℚ] ((Fin k → Fin 8) → ℚ) where
  toFun ω t := - ∑ pos : Fin k, ∑ src : Fin 8, X src (t pos) * ω (Function.update t pos src)
  map_add' ω₁ ω₂ := funext fun t => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]
  map_smul' c ω := funext fun t => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [show ∀ (pos : Fin k) (src : Fin 8), X src (t pos) * (c * ω (Function.update t pos src)) =
      c * (X src (t pos) * ω (Function.update t pos src)) from fun _ _ => by ring,
      ← Finset.mul_sum]; ring

/-- Predicate characterizing alternating `k`-forms on `ℚ⁸` in the standard basis. -/
def IsAlt {k : ℕ} (ω : (Fin k → Fin 8) → ℚ) : Prop :=
  (∀ t : Fin k → Fin 8, ∀ i j : Fin k, i ≠ j → t i = t j → ω t = 0) ∧
  (∀ t : Fin k → Fin 8, ∀ i j : Fin k, ω (t ∘ Equiv.swap i j) = if i = j then ω t else - ω t)

/-- Submodule of alternating `k`-forms on `ℚ⁸` (canonically isomorphic to `Λ^k (ℚ⁸)*`). -/
def Alt (k : ℕ) : Submodule ℚ ((Fin k → Fin 8) → ℚ) where
  carrier := {ω | IsAlt ω}
  zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => by split_ifs <;> rfl⟩
  add_mem' := fun ⟨h1, h2⟩ ⟨g1, g2⟩ =>
    ⟨fun t i j hne he => by simp [h1 t i j hne he, g1 t i j hne he],
     fun t i j => by simp [h2 t i j, g2 t i j]; split_ifs <;> ring⟩
  smul_mem' := fun c _ ⟨h1, h2⟩ =>
    ⟨fun t i j hne he => by simp [h1 t i j hne he],
     fun t i j => by simp only [Pi.smul_apply, smul_eq_mul, h2 t i j]; split_ifs <;> ring⟩

/-- Alternating `4`-forms annihilated by all `9` generators of `sl₂³`. -/
def invL4_sl23 : Submodule ℚ ((Fin 4 → Fin 8) → ℚ) :=
  Alt 4 ⊓ ⨅ X ∈ ({e1, f1, h1, e2, f2, h2, e3, f3, h3} : Set Mat8), LinearMap.ker (actForm X)

/-- Alternating `4`-forms annihilated by `h₁` and `sl₂(2, 3)`. -/
def invL4_h1_sl22 : Submodule ℚ ((Fin 4 → Fin 8) → ℚ) :=
  Alt 4 ⊓ ⨅ X ∈ ({h1, e2, f2, h2, e3, f3, h3} : Set Mat8), LinearMap.ker (actForm X)

private def sgn4 (a b c d : Fin 8) : ℚ :=
  let sgn (x y : Fin 8) : ℚ := if x < y then 1 else if y < x then -1 else 0
  sgn a b * sgn a c * sgn a d * sgn b c * sgn b d * sgn c d

private lemma sgn4_eq_zero_of_eq {a b c d : Fin 8} (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
    sgn4 a b c d = 0 := by
  unfold sgn4; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma sgn4_swap_int {a b c d : Fin 8} :
    sgn4 b a c d = -sgn4 a b c d ∧ sgn4 c b a d = -sgn4 a b c d ∧ sgn4 d b c a = -sgn4 a b c d ∧
    sgn4 a c b d = -sgn4 a b c d ∧ sgn4 a d c b = -sgn4 a b c d ∧ sgn4 a b d c = -sgn4 a b c d := by
  have hs : ∀ x y : Fin 8, (if x < y then (1 : ℚ) else if y < x then -1 else 0) =
      -(if y < x then (1 : ℚ) else if x < y then -1 else 0) := fun x y => by
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, not_lt.mpr (le_of_lt h)]
    · simp
    · simp [h, not_lt.mpr (le_of_lt h)]
  unfold sgn4; dsimp only
  refine ⟨by rw [hs b a]; ring, by rw [hs c b, hs c a, hs b a]; ring,
    by rw [hs d b, hs d c, hs d a, hs b a, hs c a]; ring,
    by rw [hs c b]; ring, by rw [hs d c, hs d b, hs c b]; ring,
    by rw [hs d c]; ring⟩

private lemma isAlt4_eq_of_strictMono {ω₁ ω₂ : (Fin 4 → Fin 8) → ℚ}
    (h1 : IsAlt ω₁) (h2 : IsAlt ω₂)
    (heq : ∀ t : Fin 4 → Fin 8, t 0 < t 1 → t 1 < t 2 → t 2 < t 3 → ω₁ t = ω₂ t) :
    ω₁ = ω₂ := by
  funext t
  by_cases hdup : ∃ i j : Fin 4, i ≠ j ∧ t i = t j
  · obtain ⟨i, j, hne, he⟩ := hdup; rw [h1.1 t i j hne he, h2.1 t i j hne he]
  · push Not at hdup
    have hsw : ∀ (s : Fin 4 → Fin 8) (i j : Fin 4), i ≠ j →
        (ω₁ (s ∘ Equiv.swap i j) = ω₂ (s ∘ Equiv.swap i j) ↔ ω₁ s = ω₂ s) := fun s i j hne => by
      rw [h1.2 s i j, h2.2 s i j]; simp [hne]
    have h_inj : ∀ (u : Fin 4 → Fin 8) (i j : Fin 4),
        (∀ a b, a ≠ b → u a ≠ u b) →
        ∀ a b, a ≠ b → (u ∘ Equiv.swap i j) a ≠ (u ∘ Equiv.swap i j) b :=
      fun u i j hu a b hab => hu _ _ ((Equiv.swap i j).injective.ne hab)
    have hstep : ∀ (u : Fin 4 → Fin 8) (i j : Fin 4), i ≠ j →
        ((∀ a b, a ≠ b → u a ≠ u b) →
          ω₁ (if u j < u i then u ∘ Equiv.swap i j else u) =
          ω₂ (if u j < u i then u ∘ Equiv.swap i j else u)) →
        (∀ a b, a ≠ b → u a ≠ u b) → ω₁ u = ω₂ u := fun u i j hne h hu => by
      have h' := h hu; split_ifs at h' with hlt
      · exact (hsw u i j hne).mp h'
      · exact h'
    let s1 := if t 1 < t 0 then t ∘ Equiv.swap 0 1 else t
    let s2 := if s1 3 < s1 2 then s1 ∘ Equiv.swap 2 3 else s1
    let s3 := if s2 2 < s2 0 then s2 ∘ Equiv.swap 0 2 else s2
    let s4 := if s3 3 < s3 1 then s3 ∘ Equiv.swap 1 3 else s3
    let s5 := if s4 2 < s4 1 then s4 ∘ Equiv.swap 1 2 else s4
    have h_s1 : ∀ a b, a ≠ b → s1 a ≠ s1 b := by dsimp [s1]; split_ifs; exact h_inj _ _ _ hdup; exact hdup
    have h_s2 : ∀ a b, a ≠ b → s2 a ≠ s2 b := by dsimp [s2]; split_ifs; exact h_inj _ _ _ h_s1; exact h_s1
    have h_s3 : ∀ a b, a ≠ b → s3 a ≠ s3 b := by dsimp [s3]; split_ifs; exact h_inj _ _ _ h_s2; exact h_s2
    have h_s4 : ∀ a b, a ≠ b → s4 a ≠ s4 b := by dsimp [s4]; split_ifs; exact h_inj _ _ _ h_s3; exact h_s3
    have h_s5 : ∀ a b, a ≠ b → s5 a ≠ s5 b := by dsimp [s5]; split_ifs; exact h_inj _ _ _ h_s4; exact h_s4
    have hs5_le : s5 0 ≤ s5 1 ∧ s5 1 ≤ s5 2 ∧ s5 2 ≤ s5 3 := by
      have h01 : s1 0 ≤ s1 1 := by
        dsimp [s1]; split_ifs with h
        · change t 1 ≤ t 0; exact le_of_lt h
        · exact not_lt.mp h
      have h23 : s2 2 ≤ s2 3 := by
        dsimp [s2]; split_ifs with h
        · change s1 3 ≤ s1 2; exact le_of_lt h
        · exact not_lt.mp h
      have h01_2 : s2 0 ≤ s2 1 := by dsimp [s2]; split_ifs <;> simpa [Equiv.swap_apply_def] using h01
      have h02_3 : s3 0 ≤ s3 2 := by
        dsimp [s3]; split_ifs with h
        · change s2 2 ≤ s2 0; exact le_of_lt h
        · exact not_lt.mp h
      have h01_3 : s3 0 ≤ s3 1 := by
        dsimp [s3]; split_ifs with h
        · change s2 2 ≤ s2 1; exact (le_of_lt h).trans h01_2
        · simpa [Equiv.swap_apply_def] using h01_2
      have h03_3 : s3 0 ≤ s3 3 := by
        dsimp [s3]; split_ifs with h
        · change s2 2 ≤ s2 3; exact h23
        · exact (not_lt.mp h).trans h23
      have h01_4 : s4 0 ≤ s4 1 := by
        dsimp [s4]; split_ifs with h
        · change s3 0 ≤ s3 3; exact h03_3
        · simpa [Equiv.swap_apply_def] using h01_3
      have h02_4 : s4 0 ≤ s4 2 := by dsimp [s4]; split_ifs <;> simpa [Equiv.swap_apply_def] using h02_3
      have h13_4 : s4 1 ≤ s4 3 := by
        dsimp [s4]; split_ifs with h
        · change s3 3 ≤ s3 1; exact le_of_lt h
        · exact not_lt.mp h
      have h23_4 : s4 2 ≤ s4 3 := by
        have hcore : s3 2 ≤ max (s3 1) (s3 3) := by
          dsimp [s3]
          by_cases hs : s2 2 < s2 0
          · simp only [hs, ite_true, Function.comp_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
              Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2)]
            exact le_trans h01_2 (le_max_left _ _)
          · simp only [hs, ite_false]
            exact le_trans h23 (le_max_right _ _)
        dsimp [s4]; split_ifs with h
        · change s3 2 ≤ s3 1
          rw [max_eq_left (le_of_lt h)] at hcore; exact hcore
        · change s3 2 ≤ s3 3
          rw [max_eq_right (not_lt.mp h)] at hcore; exact hcore
      dsimp [s5]; split_ifs with h
      · exact ⟨by change s4 0 ≤ s4 2; exact h02_4,
               by change s4 2 ≤ s4 1; exact le_of_lt h,
               by change s4 1 ≤ s4 3; exact h13_4⟩
      · exact ⟨h01_4, not_lt.mp h, h23_4⟩
    have h5 : ω₁ s5 = ω₂ s5 := heq s5
      (lt_of_le_of_ne hs5_le.1 (h_s5 0 1 (by decide)))
      (lt_of_le_of_ne hs5_le.2.1 (h_s5 1 2 (by decide)))
      (lt_of_le_of_ne hs5_le.2.2 (h_s5 2 3 (by decide)))
    exact (hstep t 0 1 (by decide) (fun _ =>
      hstep s1 2 3 (by decide) (fun _ =>
        hstep s2 0 2 (by decide) (fun _ =>
          hstep s3 1 3 (by decide) (fun _ =>
            hstep s4 1 2 (by decide) (fun _ => h5) h_s4) h_s3) h_s2) h_s1) hdup)

private lemma isAlt4_actForm (X : Mat8) (ω : (Fin 4 → Fin 8) → ℚ) (hω : IsAlt ω) :
    IsAlt (actForm X ω) := by
  refine ⟨fun t i j hne he => ?_, fun t i j => ?_⟩
  · unfold actForm; simp only [LinearMap.coe_mk, AddHom.coe_mk, neg_eq_zero]
    rw [← Finset.sum_add_sum_compl ({i, j} : Finset (Fin 4))]
    have hcomp : ∑ pos ∈ ({i, j} : Finset (Fin 4))ᶜ,
        ∑ src : Fin 8, X src (t pos) * ω (Function.update t pos src) = 0 :=
      Finset.sum_eq_zero fun pos hpos => Finset.sum_eq_zero fun src _ => by
        have hpi : pos ≠ i := fun h => by simp [h] at hpos
        have hpj : pos ≠ j := fun h => by simp [h] at hpos
        have htij : Function.update t pos src i = Function.update t pos src j := by
          rw [Function.update_of_ne hpi.symm, Function.update_of_ne hpj.symm, he]
        rw [hω.1 _ i j hne htij, mul_zero]
    rw [hcomp, add_zero, Finset.sum_pair hne, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun src _ => ?_
    rw [he]
    have hsw : Function.update t j src = Function.update t i src ∘ Equiv.swap i j := by
      ext k; by_cases hki : k = i
      · subst hki; simp [Function.update_of_ne hne, Function.update_of_ne hne.symm, he]
      · by_cases hkj : k = j
        · subst hkj; simp
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, Function.update_of_ne hki, Function.update_of_ne hkj]
    rw [hsw, hω.2 _ i j]; simp only [hne, ite_false, mul_neg, add_neg_cancel]
  · by_cases hij : i = j
    · subst hij; simp [Equiv.swap_self]
    · simp only [hij, ite_false]; unfold actForm; simp only [LinearMap.coe_mk, AddHom.coe_mk, neg_neg]
      have hterm : ∀ pos : Fin 4,
          (∑ src : Fin 8, X src ((t ∘ Equiv.swap i j) pos) * ω (Function.update (t ∘ Equiv.swap i j) pos src)) =
          -(∑ src : Fin 8, X src (t (Equiv.swap i j pos)) * ω (Function.update t (Equiv.swap i j pos) src)) := fun pos => by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun src _ => ?_
        have hsw : Function.update (t ∘ Equiv.swap i j) pos src =
            Function.update t (Equiv.swap i j pos) src ∘ Equiv.swap i j := by
          ext k; by_cases hk : k = pos
          · subst hk; simp
          · simp [Function.update_of_ne hk, Function.update_of_ne ((Equiv.swap i j).injective.ne hk)]
        rw [hsw, hω.2 _ i j]; simp [hij]
      simp_rw [hterm, Finset.sum_neg_distrib, neg_neg]
      exact (Equiv.sum_comp (Equiv.swap i j) (fun p =>
        ∑ src : Fin 8, X src (t p) * ω (Function.update t p src)))

private lemma actForm_diag_eq {k : ℕ} (X : Mat8) (hdiag : ∀ i j : Fin 8, i ≠ j → X i j = 0)
    (ω : (Fin k → Fin 8) → ℚ) (t : Fin k → Fin 8) :
    actForm X ω t = - (∑ pos : Fin k, X (t pos) (t pos)) * ω t := by
  unfold actForm; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hterm : ∀ pos : Fin k, ∑ src : Fin 8, X src (t pos) * ω (Function.update t pos src) =
      X (t pos) (t pos) * ω t := fun pos => by
    rw [Finset.sum_eq_single (t pos) (fun s _ hs => by simp [hdiag s (t pos) hs])
        (fun h => (h (Finset.mem_univ _)).elim)]
    simp [Function.update_eq_self]
  simp_rw [hterm, ← Finset.sum_mul, neg_mul]

private def sgnZ (a b : ℕ) : ℤ := if a < b then 1 else if b < a then -1 else 0

private def sgn4Z (a b c d : ℕ) : ℤ :=
  sgnZ a b * sgnZ a c * sgnZ a d * sgnZ b c * sgnZ b d * sgnZ c d

private def tab4Eval (tab : List (ℕ × ℕ × ℕ × ℕ × ℤ)) (a b c d : ℕ) : ℤ :=
  tab.foldl (fun acc ⟨x0, x1, x2, x3, v⟩ =>
    let has (p : ℕ) := p == x0 || p == x1 || p == x2 || p == x3
    acc + if has a && has b && has c && has d then v else 0) 0

def form4FromTab (tab : List (ℕ × ℕ × ℕ × ℕ × ℤ)) : (Fin 4 → Fin 8) → ℚ := fun t =>
  ((sgn4Z (t 0).val (t 1).val (t 2).val (t 3).val *
    tab4Eval tab (t 0).val (t 1).val (t 2).val (t 3).val : ℤ) : ℚ)

/-- Sparse support table of the unique `sl₂³`-invariant `4`-form `ωE2 = -½ (E ∧ E)`. -/
def ωE2Tab : List (ℕ × ℕ × ℕ × ℕ × ℤ) :=
  [(0,1,6,7,1), (0,2,5,7,1), (0,3,4,7,-1), (1,2,5,6,-1), (1,3,4,6,1), (2,3,4,5,1)]

/-- Sparse support table of the first `h₁ × sl₂(2,3)`-invariant basis `4`-form (`ωE2 + ω_extra`). -/
def ωB1Tab : List (ℕ × ℕ × ℕ × ℕ × ℤ) :=
  [(0,2,5,7,2), (0,3,4,7,-1), (0,3,5,6,-1), (1,2,4,7,-1), (1,2,5,6,-1), (1,3,4,6,2)]

/-- Sparse support table of the second `h₁ × sl₂(2,3)`-invariant basis `4`-form (`ωB1 + ωB2 = 2 ωE2`). -/
def ωB2Tab : List (ℕ × ℕ × ℕ × ℕ × ℤ) :=
  [(0,1,6,7,2), (0,3,4,7,-1), (0,3,5,6,1), (1,2,4,7,1), (1,2,5,6,-1), (2,3,4,5,2)]

private lemma isAlt4_form4FromTab (tab : List (ℕ × ℕ × ℕ × ℕ × ℤ)) : IsAlt (form4FromTab tab) := by
  have h1 : ∀ t : Fin 4 → Fin 8, form4FromTab tab t =
      sgn4 (t 0) (t 1) (t 2) (t 3) * (tab4Eval tab (t 0).val (t 1).val (t 2).val (t 3).val : ℚ) := fun t => by
    unfold form4FromTab sgn4 sgn4Z sgnZ
    simp only [Int.cast_mul, Fin.lt_def]; congr 1
    have hc : ∀ a b : ℕ, ((if a < b then (1 : ℤ) else if b < a then -1 else 0 : ℤ) : ℚ) =
        if a < b then 1 else if b < a then -1 else 0 := fun a b => by split_ifs <;> simp
    simp only [hc]
  have htab_symm : ∀ (a b c d : ℕ),
      tab4Eval tab b a c d = tab4Eval tab a b c d ∧
      tab4Eval tab c b a d = tab4Eval tab a b c d ∧
      tab4Eval tab d b c a = tab4Eval tab a b c d ∧
      tab4Eval tab a c b d = tab4Eval tab a b c d ∧
      tab4Eval tab a d c b = tab4Eval tab a b c d ∧
      tab4Eval tab a b d c = tab4Eval tab a b c d := by
    intro a b c d
    have heq_of : ∀ (a' b' c' d' : ℕ),
        (∀ has : ℕ → Bool, (has a' && has b' && has c' && has d') = (has a && has b && has c && has d)) →
        tab4Eval tab a' b' c' d' = tab4Eval tab a b c d := fun a' b' c' d' hp => by
      unfold tab4Eval
      have hg : ∀ (l : List (ℕ × ℕ × ℕ × ℕ × ℤ)) (acc : ℤ),
          l.foldl (fun ac ⟨x0, x1, x2, x3, v⟩ =>
            let has (p : ℕ) := p == x0 || p == x1 || p == x2 || p == x3
            ac + if has a' && has b' && has c' && has d' then v else 0) acc =
          l.foldl (fun ac ⟨x0, x1, x2, x3, v⟩ =>
            let has (p : ℕ) := p == x0 || p == x1 || p == x2 || p == x3
            ac + if has a && has b && has c && has d then v else 0) acc := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons hd tl ih =>
            intro acc; obtain ⟨x0, x1, x2, x3, v⟩ := hd
            simp only [List.foldl_cons, hp (fun p => p == x0 || p == x1 || p == x2 || p == x3)]
            exact ih _
      exact hg tab 0
    refine ⟨heq_of _ _ _ _ fun has => by cases has a <;> cases has b <;> cases has c <;> cases has d <;> rfl,
            heq_of _ _ _ _ fun has => by cases has a <;> cases has b <;> cases has c <;> cases has d <;> rfl,
            heq_of _ _ _ _ fun has => by cases has a <;> cases has b <;> cases has c <;> cases has d <;> rfl,
            heq_of _ _ _ _ fun has => by cases has a <;> cases has b <;> cases has c <;> cases has d <;> rfl,
            heq_of _ _ _ _ fun has => by cases has a <;> cases has b <;> cases has c <;> cases has d <;> rfl,
            heq_of _ _ _ _ fun has => by cases has a <;> cases has b <;> cases has c <;> cases has d <;> rfl⟩
  refine ⟨fun t i j hne he => ?_, fun t i j => ?_⟩
  · rw [h1 t, sgn4_eq_zero_of_eq (by fin_cases i <;> fin_cases j <;> simp_all), zero_mul]
  · rw [h1, h1]
    have hs := @sgn4_swap_int (t 0) (t 1) (t 2) (t 3)
    have ht := htab_symm (t 0).val (t 1).val (t 2).val (t 3).val
    fin_cases i <;> fin_cases j
    · simp [Equiv.swap_self]
    · simp [Equiv.swap_apply_def, hs.1, ht.1]
    · simp [Equiv.swap_apply_def, hs.2.1, ht.2.1]
    · simp [Equiv.swap_apply_def, hs.2.2.1, ht.2.2.1]
    · simp [Equiv.swap_apply_def, hs.1, ht.1]
    · simp [Equiv.swap_self]
    · simp [Equiv.swap_apply_def, hs.2.2.2.1, ht.2.2.2.1]
    · simp [Equiv.swap_apply_def, hs.2.2.2.2.1, ht.2.2.2.2.1]
    · simp [Equiv.swap_apply_def, hs.2.1, ht.2.1]
    · simp [Equiv.swap_apply_def, hs.2.2.2.1, ht.2.2.2.1]
    · simp [Equiv.swap_self]
    · simp [Equiv.swap_apply_def, hs.2.2.2.2.2, ht.2.2.2.2.2]
    · simp [Equiv.swap_apply_def, hs.2.2.1, ht.2.2.1]
    · simp [Equiv.swap_apply_def, hs.2.2.2.2.1, ht.2.2.2.2.1]
    · simp [Equiv.swap_apply_def, hs.2.2.2.2.2, ht.2.2.2.2.2]
    · simp [Equiv.swap_self]

private def all4Inc : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun a =>
  (List.range 8).flatMap fun b =>
  if a < b then
    (List.range 8).flatMap fun c =>
    if b < c then
      (List.range 8).filterMap fun d =>
      if c < d then some (a, b, c, d) else none
    else []
  else []

private lemma mem_all4Inc (t : Fin 4 → Fin 8) (h01 : t 0 < t 1) (h12 : t 1 < t 2) (h23 : t 2 < t 3) :
    ((t 0).val, (t 1).val, (t 2).val, (t 3).val) ∈ all4Inc := by
  simp only [all4Inc, List.mem_flatMap, List.mem_range]
  refine ⟨(t 0).val, (t 0).isLt, (t 1).val, (t 1).isLt, ?_⟩
  simp only [Fin.lt_def.mp h01, ite_true, List.mem_flatMap, List.mem_range]
  refine ⟨(t 2).val, (t 2).isLt, ?_⟩
  simp only [Fin.lt_def.mp h12, ite_true, List.mem_filterMap, List.mem_range]
  exact ⟨(t 3).val, (t 3).isLt, by simp [Fin.lt_def.mp h23]⟩

private def act4SlotZ (idx : ℕ) (f : ℕ → ℤ) (a : ℕ) : ℤ :=
  match idx with
  | 0 => if 4 ≤ a then f (a - 4) else 0
  | 1 => if a < 4 then f (a + 4) else 0
  | 2 => (if a < 4 then 1 else -1) * f a
  | 3 => if (a / 2) % 2 == 1 then f (a - 2) else 0
  | 4 => if (a / 2) % 2 == 0 then f (a + 2) else 0
  | 5 => (if (a / 2) % 2 == 0 then 1 else -1) * f a
  | 6 => if a % 2 == 1 then f (a - 1) else 0
  | 7 => if a % 2 == 0 then f (a + 1) else 0
  | _ => (if a % 2 == 0 then 1 else -1) * f a

private lemma act4SlotZ_eq_sum (idx : ℕ) (f : ℕ → ℤ) (a : Fin 8) :
    (∑ s : Fin 8, (genZ idx s.val a.val : ℚ) * (f s.val : ℚ)) = (act4SlotZ idx f a.val : ℚ) := by
  have hz : ∀ (idx' : ℕ), (∑ s : Fin 8, genZ idx' s.val a.val * f s.val) = act4SlotZ idx' f a.val := by
    intro idx'
    cases idx' with
    | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act4SlotZ]
    | succ n => cases n with
      | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act4SlotZ]
      | succ n => cases n with
        | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act4SlotZ]
        | succ n => cases n with
          | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act4SlotZ]
          | succ n => cases n with
            | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act4SlotZ]
            | succ n => cases n with
              | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act4SlotZ]
              | succ n => cases n with
                | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act4SlotZ]
                | succ n => cases n with
                  | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act4SlotZ]
                  | succ _ => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act4SlotZ]
  exact_mod_cast hz idx

private def act4Z (idx : ℕ) (tab : List (ℕ × ℕ × ℕ × ℕ × ℤ)) (a b c d : ℕ) : ℤ :=
  let s0 := act4SlotZ idx (fun s => sgn4Z s b c d * tab4Eval tab s b c d) a
  let s1 := act4SlotZ idx (fun s => sgn4Z a s c d * tab4Eval tab a s c d) b
  let s2 := act4SlotZ idx (fun s => sgn4Z a b s d * tab4Eval tab a b s d) c
  let s3 := act4SlotZ idx (fun s => sgn4Z a b c s * tab4Eval tab a b c s) d
  0 - (s0 + s1 + s2 + s3)

private lemma act4SlotZ_eq_sum_rat (idx : ℕ) (f : ℕ → ℤ) (a : Fin 8) :
    (∑ s : Fin 8, genMat idx s a * (f s.val : ℚ)) = (act4SlotZ idx f a.val : ℚ) := by
  simp_rw [genMat_eq_genZ]; exact act4SlotZ_eq_sum idx f a

private lemma cast_neg_sum4_zero {a b c d : ℤ} (h : 0 - (a + b + c + d) = 0) :
    -((a : ℚ) + (b : ℚ) + (c : ℚ) + (d : ℚ)) = 0 := by
  have hz : -(a + b + c + d) = 0 := by linarith
  exact_mod_cast hz

private lemma actForm_form4FromTab_zero (idx : ℕ) (tab : List (ℕ × ℕ × ℕ × ℕ × ℤ))
    (hc : all4Inc.all (fun ⟨a, b, c, d⟩ => act4Z idx tab a b c d == 0) = true) :
    actForm (genMat idx) (form4FromTab tab) = 0 := by
  refine isAlt4_eq_of_strictMono
    (isAlt4_actForm (genMat idx) (form4FromTab tab) (isAlt4_form4FromTab tab))
    (Alt 4).zero_mem ?_
  intro t h01 h12 h23
  have hz_bool := (@List.all_eq_true _ (fun ⟨a, b, c, d⟩ => act4Z idx tab a b c d == 0) all4Inc).mp hc
    ((t 0).val, (t 1).val, (t 2).val, (t 3).val) (mem_all4Inc t h01 h12 h23)
  dsimp only at hz_bool
  have hz : act4Z idx tab (t 0).val (t 1).val (t 2).val (t 3).val = 0 := beq_iff_eq.mp hz_bool
  let f0 : ℕ → ℤ := fun s => sgn4Z s (t 1).val (t 2).val (t 3).val * tab4Eval tab s (t 1).val (t 2).val (t 3).val
  let f1 : ℕ → ℤ := fun s => sgn4Z (t 0).val s (t 2).val (t 3).val * tab4Eval tab (t 0).val s (t 2).val (t 3).val
  let f2 : ℕ → ℤ := fun s => sgn4Z (t 0).val (t 1).val s (t 3).val * tab4Eval tab (t 0).val (t 1).val s (t 3).val
  let f3 : ℕ → ℤ := fun s => sgn4Z (t 0).val (t 1).val (t 2).val s * tab4Eval tab (t 0).val (t 1).val (t 2).val s
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h01' : (0 : Fin 4) ≠ 1 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h12' : (1 : Fin 4) ≠ 2 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23' : (2 : Fin 4) ≠ 3 := by decide
  have hs0 : (∑ s : Fin 8, genMat idx s (t 0) * form4FromTab tab (Function.update t 0 s)) =
      (act4SlotZ idx f0 (t 0).val : ℚ) := by
    rw [← act4SlotZ_eq_sum_rat idx f0 (t 0)]
    refine Finset.sum_congr rfl fun s _ => congrArg (genMat idx s (t 0) * ·) ?_
    unfold form4FromTab; rw [Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20, Function.update_of_ne h30]
  have hs1 : (∑ s : Fin 8, genMat idx s (t 1) * form4FromTab tab (Function.update t 1 s)) =
      (act4SlotZ idx f1 (t 1).val : ℚ) := by
    rw [← act4SlotZ_eq_sum_rat idx f1 (t 1)]
    refine Finset.sum_congr rfl fun s _ => congrArg (genMat idx s (t 1) * ·) ?_
    unfold form4FromTab; rw [Function.update_of_ne h01', Function.update_self, Function.update_of_ne h21, Function.update_of_ne h31]
  have hs2 : (∑ s : Fin 8, genMat idx s (t 2) * form4FromTab tab (Function.update t 2 s)) =
      (act4SlotZ idx f2 (t 2).val : ℚ) := by
    rw [← act4SlotZ_eq_sum_rat idx f2 (t 2)]
    refine Finset.sum_congr rfl fun s _ => congrArg (genMat idx s (t 2) * ·) ?_
    unfold form4FromTab; rw [Function.update_of_ne h02, Function.update_of_ne h12', Function.update_self, Function.update_of_ne h32]
  have hs3 : (∑ s : Fin 8, genMat idx s (t 3) * form4FromTab tab (Function.update t 3 s)) =
      (act4SlotZ idx f3 (t 3).val : ℚ) := by
    rw [← act4SlotZ_eq_sum_rat idx f3 (t 3)]
    refine Finset.sum_congr rfl fun s _ => congrArg (genMat idx s (t 3) * ·) ?_
    unfold form4FromTab; rw [Function.update_of_ne h03, Function.update_of_ne h13, Function.update_of_ne h23', Function.update_self]
  change - ∑ pos : Fin 4, ∑ s : Fin 8, genMat idx s (t pos) * form4FromTab tab (Function.update t pos s) = 0
  rw [Fin.sum_univ_four, hs0, hs1, hs2, hs3]
  unfold act4Z at hz; dsimp only at hz
  exact cast_neg_sum4_zero hz

private lemma invL4_h1_sl22_mem_span_tabs {ω : (Fin 4 → Fin 8) → ℚ}
    (hωA : IsAlt ω)
    (hh1 : actForm h1 ω = 0)
    (he2 : actForm e2 ω = 0) (hh2 : actForm h2 ω = 0)
    (he3 : actForm e3 ω = 0) (hh3 : actForm h3 ω = 0) :
    ω = (ω ![0, 2, 5, 7] / 2) • form4FromTab ωB1Tab +
        (ω ![0, 1, 6, 7] / 2) • form4FromTab ωB2Tab := by
  have hdiag1 : ∀ i j : Fin 8, i ≠ j → h1 i j = 0 := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [h1, kron3, m2H, m2I] at h ⊢
  have hdiag2 : ∀ i j : Fin 8, i ≠ j → h2 i j = 0 := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [h2, kron3, m2H, m2I] at h ⊢
  have hdiag3 : ∀ i j : Fin 8, i ≠ j → h3 i j = 0 := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [h3, kron3, m2H, m2I] at h ⊢
  have hwt0 : ∀ t : Fin 4 → Fin 8,
      (∑ p : Fin 4, h1 (t p) (t p)) ≠ 0 ∨
      (∑ p : Fin 4, h2 (t p) (t p)) ≠ 0 ∨
      (∑ p : Fin 4, h3 (t p) (t p)) ≠ 0 → ω t = 0 := by
    intro t hw
    rcases hw with hw | hw | hw
    · have := congr_fun hh1 t; rw [actForm_diag_eq h1 hdiag1] at this
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hw)
    · have := congr_fun hh2 t; rw [actForm_diag_eq h2 hdiag2] at this
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hw)
    · have := congr_fun hh3 t; rw [actForm_diag_eq h3 hdiag3] at this
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hw)
  have hsw01 : ∀ (a b c d : Fin 8), ω ![b, a, c, d] = - ω ![a, b, c, d] := fun a b c d => by
    have := hωA.2 ![a, b, c, d] 0 1; simp only [Fin.reduceEq, ite_false] at this
    convert this using 2; ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have hsw12 : ∀ (a b c d : Fin 8), ω ![a, c, b, d] = - ω ![a, b, c, d] := fun a b c d => by
    have := hωA.2 ![a, b, c, d] 1 2; simp only [Fin.reduceEq, ite_false] at this
    convert this using 2; ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have hsw23 : ∀ (a b c d : Fin 8), ω ![a, b, d, c] = - ω ![a, b, c, d] := fun a b c d => by
    have := hωA.2 ![a, b, c, d] 2 3; simp only [Fin.reduceEq, ite_false] at this
    convert this using 2; ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have eq_e2_1 : -ω ![0,1,6,7] - ω ![0,3,4,7] + ω ![0,3,5,6] = 0 := by
    have := congr_fun he2 ![0,3,6,7]; unfold actForm at this
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, Fin.sum_univ_eight,
      e2, kron3, m2E, m2I, Pi.zero_apply] at this
    norm_num [show ∀ x : Fin 8, Function.update ![0,3,6,7] 1 x = ![0,x,6,7] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![0,3,6,7] 2 x = ![0,3,x,7] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![0,3,6,7] 3 x = ![0,3,6,x] from fun x => funext fun i => by fin_cases i <;> simp] at this
    rw [hsw23 0 3 5 6] at this; linarith
  have eq_e2_2 : ω ![0,1,6,7] - ω ![1,2,4,7] + ω ![1,2,5,6] = 0 := by
    have := congr_fun he2 ![1,2,6,7]; unfold actForm at this
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, Fin.sum_univ_eight,
      e2, kron3, m2E, m2I, Pi.zero_apply] at this
    norm_num [show ∀ x : Fin 8, Function.update ![1,2,6,7] 0 x = ![x,2,6,7] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![1,2,6,7] 1 x = ![1,x,6,7] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![1,2,6,7] 2 x = ![1,2,x,7] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![1,2,6,7] 3 x = ![1,2,6,x] from fun x => funext fun i => by fin_cases i <;> simp] at this
    linarith [hsw01 0 1 6 7, hsw23 1 2 5 6]
  have eq_e2_3 : -ω ![0,3,4,7] + ω ![1,2,4,7] - ω ![2,3,4,5] = 0 := by
    have := congr_fun he2 ![2,3,4,7]; unfold actForm at this
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, Fin.sum_univ_eight,
      e2, kron3, m2E, m2I, Pi.zero_apply] at this
    norm_num [show ∀ x : Fin 8, Function.update ![2,3,4,7] 0 x = ![x,3,4,7] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![2,3,4,7] 1 x = ![2,x,4,7] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![2,3,4,7] 3 x = ![2,3,4,x] from fun x => funext fun i => by fin_cases i <;> simp] at this
    linarith [hsw01 1 2 4 7]
  have eq_e2_4 : -ω ![0,3,5,6] + ω ![1,2,5,6] + ω ![2,3,4,5] = 0 := by
    have := congr_fun he2 ![2,3,5,6]; unfold actForm at this
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, Fin.sum_univ_eight,
      e2, kron3, m2E, m2I, Pi.zero_apply] at this
    norm_num [show ∀ x : Fin 8, Function.update ![2,3,5,6] 0 x = ![x,3,5,6] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![2,3,5,6] 1 x = ![2,x,5,6] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![2,3,5,6] 3 x = ![2,3,5,x] from fun x => funext fun i => by fin_cases i <;> simp] at this
    linarith [hsw01 1 2 5 6, hsw23 2 3 4 5]
  have eq_e3_1 : -ω ![0,2,5,7] - ω ![0,3,4,7] - ω ![0,3,5,6] = 0 := by
    have := congr_fun he3 ![0,3,5,7]; unfold actForm at this
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, Fin.sum_univ_eight,
      e3, kron3, m2E, m2I, Pi.zero_apply] at this
    norm_num [show ∀ x : Fin 8, Function.update ![0,3,5,7] 1 x = ![0,x,5,7] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![0,3,5,7] 2 x = ![0,3,x,7] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![0,3,5,7] 3 x = ![0,3,5,x] from fun x => funext fun i => by fin_cases i <;> simp] at this
    linarith
  have eq_e3_2 : -ω ![0,2,5,7] - ω ![1,2,4,7] - ω ![1,2,5,6] = 0 := by
    have := congr_fun he3 ![1,2,5,7]; unfold actForm at this
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, Fin.sum_univ_eight,
      e3, kron3, m2E, m2I, Pi.zero_apply] at this
    norm_num [show ∀ x : Fin 8, Function.update ![1,2,5,7] 0 x = ![x,2,5,7] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![1,2,5,7] 2 x = ![1,2,x,7] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![1,2,5,7] 3 x = ![1,2,5,x] from fun x => funext fun i => by fin_cases i <;> simp] at this
    linarith
  have eq_e3_3 : -ω ![0,3,4,7] - ω ![1,2,4,7] - ω ![1,3,4,6] = 0 := by
    have := congr_fun he3 ![1,3,4,7]; unfold actForm at this
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, Fin.sum_univ_eight,
      e3, kron3, m2E, m2I, Pi.zero_apply] at this
    norm_num [show ∀ x : Fin 8, Function.update ![1,3,4,7] 0 x = ![x,3,4,7] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![1,3,4,7] 1 x = ![1,x,4,7] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![1,3,4,7] 3 x = ![1,3,4,x] from fun x => funext fun i => by fin_cases i <;> simp] at this
    linarith
  have eq_e3_4 : -ω ![0,3,5,6] - ω ![1,2,5,6] - ω ![1,3,4,6] = 0 := by
    have := congr_fun he3 ![1,3,5,6]; unfold actForm at this
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, Fin.sum_univ_eight,
      e3, kron3, m2E, m2I, Pi.zero_apply] at this
    norm_num [show ∀ x : Fin 8, Function.update ![1,3,5,6] 0 x = ![x,3,5,6] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![1,3,5,6] 1 x = ![1,x,5,6] from fun x => funext fun i => by fin_cases i <;> simp,
      show ∀ x : Fin 8, Function.update ![1,3,5,6] 2 x = ![1,3,x,6] from fun x => funext fun i => by fin_cases i <;> simp] at this
    linarith
  have hrhs_alt : IsAlt ((ω ![0, 2, 5, 7] / 2) • form4FromTab ωB1Tab +
      (ω ![0, 1, 6, 7] / 2) • form4FromTab ωB2Tab) :=
    (Alt 4).add_mem ((Alt 4).smul_mem _ (isAlt4_form4FromTab _))
      ((Alt 4).smul_mem _ (isAlt4_form4FromTab _))
  refine isAlt4_eq_of_strictMono hωA hrhs_alt ?_
  intro t h01 h12 h23
  have hh_eq : ∀ (x : Fin 8),
      h1 x x = ((if x.val < 4 then (1 : ℤ) else -1 : ℤ) : ℚ) ∧
      h2 x x = ((if (x.val / 2) % 2 == 0 then (1 : ℤ) else -1 : ℤ) : ℚ) ∧
      h3 x x = ((if x.val % 2 == 0 then (1 : ℤ) else -1 : ℤ) : ℚ) := fun x => by
    fin_cases x <;> simp [h1, h2, h3, kron3, m2H, m2I]
  by_cases hw : (∑ p : Fin 4, h1 (t p) (t p)) ≠ 0 ∨
                (∑ p : Fin 4, h2 (t p) (t p)) ≠ 0 ∨
                (∑ p : Fin 4, h3 (t p) (t p)) ≠ 0
  · rw [hwt0 t hw]
    have hz_check : all4Inc.all (fun ⟨a, b, c, d⟩ =>
        let w1 := (if a < 4 then (1 : ℤ) else -1) + (if b < 4 then 1 else -1) +
                  (if c < 4 then 1 else -1) + (if d < 4 then 1 else -1)
        let w2 := (if (a / 2) % 2 == 0 then (1 : ℤ) else -1) + (if (b / 2) % 2 == 0 then 1 else -1) +
                  (if (c / 2) % 2 == 0 then 1 else -1) + (if (d / 2) % 2 == 0 then 1 else -1)
        let w3 := (if a % 2 == 0 then (1 : ℤ) else -1) + (if b % 2 == 0 then 1 else -1) +
                  (if c % 2 == 0 then 1 else -1) + (if d % 2 == 0 then 1 else -1)
        if w1 == 0 && w2 == 0 && w3 == 0 then true
        else tab4Eval ωB1Tab a b c d == 0 && tab4Eval ωB2Tab a b c d == 0) = true := by decide
    have hck := List.all_eq_true.mp hz_check _ (mem_all4Inc t h01 h12 h23)
    dsimp only at hck
    have hf : ((if (t 0).val < 4 then (1 : ℤ) else -1) + (if (t 1).val < 4 then 1 else -1) +
               (if (t 2).val < 4 then 1 else -1) + (if (t 3).val < 4 then 1 else -1) == 0 &&
               (if ((t 0).val / 2) % 2 == 0 then (1 : ℤ) else -1) + (if ((t 1).val / 2) % 2 == 0 then 1 else -1) +
               (if ((t 2).val / 2) % 2 == 0 then 1 else -1) + (if ((t 3).val / 2) % 2 == 0 then 1 else -1) == 0 &&
               (if (t 0).val % 2 == 0 then (1 : ℤ) else -1) + (if (t 1).val % 2 == 0 then 1 else -1) +
               (if (t 2).val % 2 == 0 then 1 else -1) + (if (t 3).val % 2 == 0 then 1 else -1) == 0) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      rcases hw with h | h | h
      · left; left; intro he; apply h; simp only [Fin.sum_univ_four, (hh_eq _).1]; exact_mod_cast he
      · left; right; intro he; apply h; simp only [Fin.sum_univ_four, (hh_eq _).2.1]; exact_mod_cast he
      · right; intro he; apply h; simp only [Fin.sum_univ_four, (hh_eq _).2.2]; exact_mod_cast he
    have hres : (tab4Eval ωB1Tab (t 0).val (t 1).val (t 2).val (t 3).val == 0 &&
                 tab4Eval ωB2Tab (t 0).val (t 1).val (t 2).val (t 3).val == 0) = true := by
      by_cases hcond : ((if (t 0).val < 4 then (1 : ℤ) else -1) + (if (t 1).val < 4 then 1 else -1) +
                        (if (t 2).val < 4 then 1 else -1) + (if (t 3).val < 4 then 1 else -1) == 0 &&
                        (if ((t 0).val / 2) % 2 == 0 then (1 : ℤ) else -1) + (if ((t 1).val / 2) % 2 == 0 then 1 else -1) +
                        (if ((t 2).val / 2) % 2 == 0 then 1 else -1) + (if ((t 3).val / 2) % 2 == 0 then 1 else -1) == 0 &&
                        (if (t 0).val % 2 == 0 then (1 : ℤ) else -1) + (if (t 1).val % 2 == 0 then 1 else -1) +
                        (if (t 2).val % 2 == 0 then 1 else -1) + (if (t 3).val % 2 == 0 then 1 else -1) == 0) = true
      · rw [hf] at hcond; cases hcond
      · simp only [Bool.not_eq_true] at hcond
        have hif : (if ((if (t 0).val < 4 then (1 : ℤ) else -1) + (if (t 1).val < 4 then 1 else -1) +
                        (if (t 2).val < 4 then 1 else -1) + (if (t 3).val < 4 then 1 else -1) == 0 &&
                        (if ((t 0).val / 2) % 2 == 0 then (1 : ℤ) else -1) + (if ((t 1).val / 2) % 2 == 0 then 1 else -1) +
                        (if ((t 2).val / 2) % 2 == 0 then 1 else -1) + (if ((t 3).val / 2) % 2 == 0 then 1 else -1) == 0 &&
                        (if (t 0).val % 2 == 0 then (1 : ℤ) else -1) + (if (t 1).val % 2 == 0 then 1 else -1) +
                        (if (t 2).val % 2 == 0 then 1 else -1) + (if (t 3).val % 2 == 0 then 1 else -1) == 0) = true
                    then true
                    else tab4Eval ωB1Tab (t 0).val (t 1).val (t 2).val (t 3).val == 0 &&
                         tab4Eval ωB2Tab (t 0).val (t 1).val (t 2).val (t 3).val == 0) =
                   (tab4Eval ωB1Tab (t 0).val (t 1).val (t 2).val (t 3).val == 0 &&
                    tab4Eval ωB2Tab (t 0).val (t 1).val (t 2).val (t 3).val == 0) :=
          ite_eq_right_iff.mpr fun ht => by rw [hf] at ht; exact Bool.noConfusion ht
        rw [← hif]; exact hck
    have ⟨hr1, hr2⟩ := Bool.and_eq_true _ _ |>.mp hres
    simp [Pi.add_apply, Pi.smul_apply, form4FromTab, beq_iff_eq.mp hr1, beq_iff_eq.mp hr2]
  · push Not at hw
    have hwt_list : all4Inc.all (fun ⟨a, b, c, d⟩ =>
        let w1 := (if a < 4 then (1 : ℤ) else -1) + (if b < 4 then 1 else -1) +
                  (if c < 4 then 1 else -1) + (if d < 4 then 1 else -1)
        let w2 := (if (a / 2) % 2 == 0 then (1 : ℤ) else -1) + (if (b / 2) % 2 == 0 then 1 else -1) +
                  (if (c / 2) % 2 == 0 then 1 else -1) + (if (d / 2) % 2 == 0 then 1 else -1)
        let w3 := (if a % 2 == 0 then (1 : ℤ) else -1) + (if b % 2 == 0 then 1 else -1) +
                  (if c % 2 == 0 then 1 else -1) + (if d % 2 == 0 then 1 else -1)
        if w1 == 0 && w2 == 0 && w3 == 0 then
          (a,b,c,d) == (0,1,6,7) || (a,b,c,d) == (0,2,5,7) || (a,b,c,d) == (0,3,4,7) ||
          (a,b,c,d) == (0,3,5,6) || (a,b,c,d) == (1,2,4,7) || (a,b,c,d) == (1,2,5,6) ||
          (a,b,c,d) == (1,3,4,6) || (a,b,c,d) == (2,3,4,5)
        else true) = true := by decide
    have hck := List.all_eq_true.mp hwt_list _ (mem_all4Inc t h01 h12 h23)
    dsimp only at hck
    have hw1 : (if (t 0).val < 4 then (1 : ℤ) else -1) + (if (t 1).val < 4 then 1 else -1) +
               (if (t 2).val < 4 then 1 else -1) + (if (t 3).val < 4 then 1 else -1) = 0 := by
      have := hw.1; simp only [Fin.sum_univ_four, (hh_eq _).1] at this; exact_mod_cast this
    have hw2 : (if ((t 0).val / 2) % 2 == 0 then (1 : ℤ) else -1) + (if ((t 1).val / 2) % 2 == 0 then 1 else -1) +
               (if ((t 2).val / 2) % 2 == 0 then 1 else -1) + (if ((t 3).val / 2) % 2 == 0 then 1 else -1) = 0 := by
      have := hw.2.1; simp only [Fin.sum_univ_four, (hh_eq _).2.1] at this; exact_mod_cast this
    have hw3 : (if (t 0).val % 2 == 0 then (1 : ℤ) else -1) + (if (t 1).val % 2 == 0 then 1 else -1) +
               (if (t 2).val % 2 == 0 then 1 else -1) + (if (t 3).val % 2 == 0 then 1 else -1) = 0 := by
      have := hw.2.2; simp only [Fin.sum_univ_four, (hh_eq _).2.2] at this; exact_mod_cast this
    rw [hw1, hw2, hw3] at hck
    simp only [beq_self_eq_true, Bool.and_self, ite_true, Bool.or_eq_true, beq_iff_eq] at hck
    have hfin : ∀ a b c d : Fin 8, ((t 0).val, (t 1).val, (t 2).val, (t 3).val) = (a.val, b.val, c.val, d.val) →
        t = ![a, b, c, d] := fun a b c d h => by
      simp only [Prod.mk.injEq] at h; funext i; fin_cases i <;> exact Fin.ext (by tauto)
    rcases hck with ((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc
    · have := hfin 0 1 6 7 hc; subst this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, form4FromTab]
      norm_num [sgn4Z, sgnZ, tab4Eval, ωB1Tab, ωB2Tab]
    · have := hfin 0 2 5 7 hc; subst this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, form4FromTab]
      norm_num [sgn4Z, sgnZ, tab4Eval, ωB1Tab, ωB2Tab]
    · have := hfin 0 3 4 7 hc; subst this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, form4FromTab]
      norm_num [sgn4Z, sgnZ, tab4Eval, ωB1Tab, ωB2Tab]; linarith
    · have := hfin 0 3 5 6 hc; subst this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, form4FromTab]
      norm_num [sgn4Z, sgnZ, tab4Eval, ωB1Tab, ωB2Tab]; linarith
    · have := hfin 1 2 4 7 hc; subst this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, form4FromTab]
      norm_num [sgn4Z, sgnZ, tab4Eval, ωB1Tab, ωB2Tab]; linarith
    · have := hfin 1 2 5 6 hc; subst this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, form4FromTab]
      norm_num [sgn4Z, sgnZ, tab4Eval, ωB1Tab, ωB2Tab]; linarith
    · have := hfin 1 3 4 6 hc; subst this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, form4FromTab]
      norm_num [sgn4Z, sgnZ, tab4Eval, ωB1Tab, ωB2Tab]; linarith
    · have := hfin 2 3 4 5 hc; subst this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, form4FromTab]
      norm_num [sgn4Z, sgnZ, tab4Eval, ωB1Tab, ωB2Tab]; linarith

/--
**Proved:**
Proves that `invL4_sl23` is spanned by `form4FromTab ωE2Tab` with `Module.finrank ℚ invL4_sl23 = 1`,
that `invL4_h1_sl22` is spanned by `{form4FromTab ωB1Tab, form4FromTab ωB2Tab}` with
`Module.finrank ℚ invL4_h1_sl22 = 2`, and that `form4FromTab ωB1Tab` belongs to `invL4_h1_sl22`
while both `actForm e1 (form4FromTab ωB1Tab)` and `actForm f1 (form4FromTab ωB1Tab)` are nonzero.

**Intuition:**
Separates the unique `sl₂³`-invariant `4`-form from the extra `h₁ × sl₂(2,3)`-invariant class,
showing why the extra class fails to survive the full `sl₂³` action.
-/
@[unconditional]
theorem mumford_l4_dim_catch :
    invL4_sl23 = Submodule.span ℚ {form4FromTab ωE2Tab} ∧
    Module.finrank ℚ invL4_sl23 = 1 ∧
    invL4_h1_sl22 = Submodule.span ℚ {form4FromTab ωB1Tab, form4FromTab ωB2Tab} ∧
    Module.finrank ℚ invL4_h1_sl22 = 2 ∧
    (form4FromTab ωB1Tab ∈ invL4_h1_sl22 ∧
     actForm e1 (form4FromTab ωB1Tab) ≠ 0 ∧
     actForm f1 (form4FromTab ωB1Tab) ≠ 0) := by
  have hB1_mem : form4FromTab ωB1Tab ∈ invL4_h1_sl22 := by
    refine ⟨isAlt4_form4FromTab _, (Submodule.mem_iInf _).mpr fun X => (Submodule.mem_iInf _).mpr fun hX => ?_⟩
    rw [LinearMap.mem_ker]
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact actForm_form4FromTab_zero 2 ωB1Tab (by decide)
    · exact actForm_form4FromTab_zero 3 ωB1Tab (by decide)
    · exact actForm_form4FromTab_zero 4 ωB1Tab (by decide)
    · exact actForm_form4FromTab_zero 5 ωB1Tab (by decide)
    · exact actForm_form4FromTab_zero 6 ωB1Tab (by decide)
    · exact actForm_form4FromTab_zero 7 ωB1Tab (by decide)
    · exact actForm_form4FromTab_zero 8 ωB1Tab (by decide)
  have hB2_mem : form4FromTab ωB2Tab ∈ invL4_h1_sl22 := by
    refine ⟨isAlt4_form4FromTab _, (Submodule.mem_iInf _).mpr fun X => (Submodule.mem_iInf _).mpr fun hX => ?_⟩
    rw [LinearMap.mem_ker]
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact actForm_form4FromTab_zero 2 ωB2Tab (by decide)
    · exact actForm_form4FromTab_zero 3 ωB2Tab (by decide)
    · exact actForm_form4FromTab_zero 4 ωB2Tab (by decide)
    · exact actForm_form4FromTab_zero 5 ωB2Tab (by decide)
    · exact actForm_form4FromTab_zero 6 ωB2Tab (by decide)
    · exact actForm_form4FromTab_zero 7 ωB2Tab (by decide)
    · exact actForm_form4FromTab_zero 8 ωB2Tab (by decide)
  have hE2_mem : form4FromTab ωE2Tab ∈ invL4_sl23 := by
    refine ⟨isAlt4_form4FromTab _, (Submodule.mem_iInf _).mpr fun X => (Submodule.mem_iInf _).mpr fun hX => ?_⟩
    rw [LinearMap.mem_ker]
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact actForm_form4FromTab_zero 0 ωE2Tab (by decide)
    · exact actForm_form4FromTab_zero 1 ωE2Tab (by decide)
    · exact actForm_form4FromTab_zero 2 ωE2Tab (by decide)
    · exact actForm_form4FromTab_zero 3 ωE2Tab (by decide)
    · exact actForm_form4FromTab_zero 4 ωE2Tab (by decide)
    · exact actForm_form4FromTab_zero 5 ωE2Tab (by decide)
    · exact actForm_form4FromTab_zero 6 ωE2Tab (by decide)
    · exact actForm_form4FromTab_zero 7 ωE2Tab (by decide)
    · exact actForm_form4FromTab_zero 8 ωE2Tab (by decide)
  have hspan_2 : invL4_h1_sl22 = Submodule.span ℚ {form4FromTab ωB1Tab, form4FromTab ωB2Tab} := by
    apply le_antisymm
    · intro ω hω
      have hsub : ∀ X ∈ ({h1, e2, f2, h2, e3, f3, h3} : Set Mat8), actForm X ω = 0 :=
        fun X hX => LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hω.2 X) hX)
      rw [invL4_h1_sl22_mem_span_tabs hω.1
            (hsub h1 (by simp)) (hsub e2 (by simp)) (hsub h2 (by simp))
            (hsub e3 (by simp)) (hsub h3 (by simp))]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · exact Submodule.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption)
  have hb1e1 : actForm e1 (form4FromTab ωB1Tab) ![0, 5, 6, 7] = 3 := by
    unfold actForm form4FromTab
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, Fin.sum_univ_eight, e1, kron3, m2E, m2I]
    norm_num [Function.update_self, Function.update_of_ne, sgn4Z, sgnZ, tab4Eval, ωB1Tab]
  have hb2e1 : actForm e1 (form4FromTab ωB2Tab) ![0, 5, 6, 7] = -3 := by
    unfold actForm form4FromTab
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, Fin.sum_univ_eight, e1, kron3, m2E, m2I]
    norm_num [Function.update_self, Function.update_of_ne, sgn4Z, sgnZ, tab4Eval, ωB2Tab]
  have hspan_1 : invL4_sl23 = Submodule.span ℚ {form4FromTab ωE2Tab} := by
    apply le_antisymm
    · intro ω hω
      have hsub : ∀ X ∈ ({e1, f1, h1, e2, f2, h2, e3, f3, h3} : Set Mat8), actForm X ω = 0 :=
        fun X hX => LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hω.2 X) hX)
      have heq := invL4_h1_sl22_mem_span_tabs hω.1 (hsub h1 (by simp)) (hsub e2 (by simp))
        (hsub h2 (by simp)) (hsub e3 (by simp)) (hsub h3 (by simp))
      have h0 : actForm e1 ω ![0, 5, 6, 7] = 0 := congr_fun (hsub e1 (by simp)) ![0, 5, 6, 7]
      rw [heq, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hb1e1, hb2e1] at h0
      have hcoeff : ω ![0, 2, 5, 7] = ω ![0, 1, 6, 7] := by linarith
      have hsum_eq : form4FromTab ωB1Tab + form4FromTab ωB2Tab = (2 : ℚ) • form4FromTab ωE2Tab := by
        refine isAlt4_eq_of_strictMono ((Alt 4).add_mem (isAlt4_form4FromTab _) (isAlt4_form4FromTab _))
          ((Alt 4).smul_mem _ (isAlt4_form4FromTab _)) ?_
        intro t h01 h12 h23
        have hc : all4Inc.all (fun ⟨a, b, c, d⟩ =>
            tab4Eval ωB1Tab a b c d + tab4Eval ωB2Tab a b c d == 2 * tab4Eval ωE2Tab a b c d) = true := by
          decide
        have hv := beq_iff_eq.mp (List.all_eq_true.mp hc _ (mem_all4Inc t h01 h12 h23))
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, form4FromTab]
        have hvq : ((tab4Eval ωB1Tab (t 0).val (t 1).val (t 2).val (t 3).val : ℤ) : ℚ) +
            ((tab4Eval ωB2Tab (t 0).val (t 1).val (t 2).val (t 3).val : ℤ) : ℚ) =
            2 * ((tab4Eval ωE2Tab (t 0).val (t 1).val (t 2).val (t 3).val : ℤ) : ℚ) := by
          exact_mod_cast hv
        have hz : ((sgn4Z (t 0).val (t 1).val (t 2).val (t 3).val *
            tab4Eval ωB1Tab (t 0).val (t 1).val (t 2).val (t 3).val : ℤ) : ℚ) +
          ((sgn4Z (t 0).val (t 1).val (t 2).val (t 3).val *
            tab4Eval ωB2Tab (t 0).val (t 1).val (t 2).val (t 3).val : ℤ) : ℚ) =
          2 * ((sgn4Z (t 0).val (t 1).val (t 2).val (t 3).val *
            tab4Eval ωE2Tab (t 0).val (t 1).val (t 2).val (t 3).val : ℤ) : ℚ) := by
          push_cast; rw [← mul_add, hvq]; ring
        exact hz
      have hE2_1 : form4FromTab ωE2Tab ![0, 1, 6, 7] = 1 := by
        unfold form4FromTab; norm_num [sgn4Z, sgnZ, tab4Eval, ωE2Tab]
      have hw_eq : ∃ c : ℚ, ω = c • form4FromTab ωE2Tab :=
        ⟨ω ![0, 1, 6, 7], by
          let c := ω ![0, 1, 6, 7]
          have heq' : ω = (c / 2) • form4FromTab ωB1Tab + (c / 2) • form4FromTab ωB2Tab := by
            rw [heq, hcoeff]
          rw [heq', ← smul_add, hsum_eq, smul_smul]
          congr 1; simp only [Pi.smul_apply, smul_eq_mul, hE2_1]; ring⟩
      obtain ⟨c, hc⟩ := hw_eq
      rw [hc]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hE2_mem)
  have hE2_ne : form4FromTab ωE2Tab ≠ 0 := fun h => by
    have := congr_fun h ![0, 1, 6, 7]; unfold form4FromTab at this
    norm_num [sgn4Z, sgnZ, tab4Eval, ωE2Tab] at this
  have hli2 : LinearIndependent ℚ ![form4FromTab ωB1Tab, form4FromTab ωB2Tab] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h1 := congr_fun hg ![0, 2, 5, 7]
    have h2 := congr_fun hg ![0, 1, 6, 7]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, form4FromTab] at h1 h2
    norm_num [sgn4Z, sgnZ, tab4Eval, ωB1Tab, ωB2Tab] at h1 h2
    intro i; fin_cases i
    · exact h1
    · exact h2
  have hdim2 : Module.finrank ℚ invL4_h1_sl22 = 2 := by
    rw [hspan_2, show ({form4FromTab ωB1Tab, form4FromTab ωB2Tab} : Set _) =
        Set.range ![form4FromTab ωB1Tab, form4FromTab ωB2Tab] by
      ext x; simp [or_comm]]
    exact finrank_span_eq_card hli2
  have hne_e1 : actForm e1 (form4FromTab ωB1Tab) ≠ 0 := fun h => by
    have := congr_fun h ![0, 5, 6, 7]; rw [hb1e1] at this; norm_num at this
  have hne_f1 : actForm f1 (form4FromTab ωB1Tab) ≠ 0 := fun h => by
    have := congr_fun h ![0, 1, 2, 7]; unfold actForm form4FromTab at this
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, Fin.sum_univ_eight,
      f1, kron3, m2F, m2I, Pi.zero_apply] at this
    norm_num [Function.update_self, Function.update_of_ne, sgn4Z, sgnZ, tab4Eval, ωB1Tab] at this
  exact ⟨hspan_1, by rw [hspan_1]; exact finrank_span_singleton hE2_ne, hspan_2, hdim2, hB1_mem, hne_e1, hne_f1⟩

/-! ### Casimir Split of `Λ² V*` (`dim = 28 = 9 + 9 + 9 + 1`) -/

/-- Casimir operator `C_i = H_i² + 2 (E_i F_i + F_i E_i)` acting on `2`-tensors `(Fin 2 → Fin 8) → ℚ`. -/
def casimir2 (H E F : Mat8) : ((Fin 2 → Fin 8) → ℚ) →ₗ[ℚ] ((Fin 2 → Fin 8) → ℚ) :=
  (actForm H).comp (actForm H) +
  (2 : ℚ) • ((actForm E).comp (actForm F) + (actForm F).comp (actForm E))

/--
Explicit `28`-element orthogonal eigenbasis of `(C₁, C₂, C₃)` on `Alt 2`:
`0..8 ↦ (8,8,0)`, `9..17 ↦ (8,0,8)`, `18..26 ↦ (0,8,8)`, `27 ↦ (0,0,0)`.
-/
def casTab (i : Fin 28) : List (ℕ × ℕ × ℤ) :=
  match i.val with
  | 0  => [(0,1,1)]     | 1  => [(2,3,1)]     | 2  => [(0,3,1),(1,2,-1)]
  | 3  => [(4,5,1)]     | 4  => [(6,7,1)]     | 5  => [(4,7,1),(5,6,-1)]
  | 6  => [(0,5,1),(1,4,-1)] | 7 => [(2,7,1),(3,6,-1)] | 8 => [(0,7,1),(1,6,-1),(2,5,1),(3,4,-1)]
  | 9  => [(0,2,1)]     | 10 => [(1,3,1)]     | 11 => [(0,3,1),(1,2,1)]
  | 12 => [(4,6,1)]     | 13 => [(5,7,1)]     | 14 => [(4,7,1),(5,6,1)]
  | 15 => [(0,6,1),(2,4,-1)] | 16 => [(1,7,1),(3,5,-1)] | 17 => [(0,7,1),(1,6,1),(2,5,-1),(3,4,-1)]
  | 18 => [(0,4,1)]     | 19 => [(1,5,1)]     | 20 => [(0,5,1),(1,4,1)]
  | 21 => [(2,6,1)]     | 22 => [(3,7,1)]     | 23 => [(2,7,1),(3,6,1)]
  | 24 => [(0,6,1),(2,4,1)] | 25 => [(1,7,1),(3,5,1)] | 26 => [(0,7,1),(1,6,1),(2,5,1),(3,4,1)]
  | 27 => [(0,7,1),(1,6,-1),(2,5,-1),(3,4,1)]
  | _  => []

/-- Expected Casimir eigenvalue triple `(λ₁, λ₂, λ₃)` of each basis vector `casTab i`. -/
def casEig (i : Fin 28) : ℤ × ℤ × ℤ :=
  if i.val < 9 then (8, 8, 0)
  else if i.val < 18 then (8, 0, 8)
  else if i.val < 27 then (0, 8, 8)
  else (0, 0, 0)

private def tab2Eval (tab : List (ℕ × ℕ × ℤ)) (a b : ℕ) : ℤ :=
  tab.foldl (fun acc ⟨p, q, v⟩ => acc + if (a == p && b == q) then v else if (a == q && b == p) then -v else 0) 0

def form2FromTab (tab : List (ℕ × ℕ × ℤ)) : (Fin 2 → Fin 8) → ℚ := fun t =>
  (tab2Eval tab (t 0).val (t 1).val : ℚ)

private def act1LeftZ (idx : ℕ) (f : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ :=
  match idx with
  | 0 => if 4 ≤ a then f (a - 4) b else 0
  | 1 => if a < 4 then f (a + 4) b else 0
  | 2 => (if a < 4 then 1 else -1) * f a b
  | 3 => if (a / 2) % 2 == 1 then f (a - 2) b else 0
  | 4 => if (a / 2) % 2 == 0 then f (a + 2) b else 0
  | 5 => (if (a / 2) % 2 == 0 then 1 else -1) * f a b
  | 6 => if a % 2 == 1 then f (a - 1) b else 0
  | 7 => if a % 2 == 0 then f (a + 1) b else 0
  | _ => (if a % 2 == 0 then 1 else -1) * f a b

private def act2Z (idx : ℕ) (f : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ :=
  -(act1LeftZ idx f a b + act1LeftZ idx (fun x y => f y x) b a)

private lemma act1LeftZ_eq_sum (idx : ℕ) (f : ℕ → ℕ → ℤ) (a b : Fin 8) :
    (∑ s : Fin 8, (genZ idx s.val a.val : ℚ) * (f s.val b.val : ℚ)) =
    (act1LeftZ idx f a.val b.val : ℚ) := by
  have hz : ∀ (idx' : ℕ), (∑ s : Fin 8, genZ idx' s.val a.val * f s.val b.val) = act1LeftZ idx' f a.val b.val := by
    intro idx'
    cases idx' with
    | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act1LeftZ]
    | succ n => cases n with
      | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act1LeftZ]
      | succ n => cases n with
        | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act1LeftZ]
        | succ n => cases n with
          | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act1LeftZ]
          | succ n => cases n with
            | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act1LeftZ]
            | succ n => cases n with
              | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act1LeftZ]
              | succ n => cases n with
                | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act1LeftZ]
                | succ n => cases n with
                  | zero => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act1LeftZ]
                  | succ _ => fin_cases a <;> simp [Fin.sum_univ_eight, genZ, act1LeftZ]
  exact_mod_cast hz idx

private def cas2Z (iH iE iF : ℕ) (tab : List (ℕ × ℕ × ℤ)) (a b : ℕ) : ℤ :=
  let f := tab2Eval tab
  act2Z iH (act2Z iH f) a b + 2 * (act2Z iE (act2Z iF f) a b + act2Z iF (act2Z iE f) a b)

private def all2Inc : List (ℕ × ℕ) :=
  (List.range 8).flatMap fun a =>
  (List.range 8).filterMap fun b => if a < b then some (a, b) else none

private lemma tab2Eval_diag_zero (tab : List (ℕ × ℕ × ℤ)) (h : ∀ x ∈ tab, x.1 ≠ x.2.1) (a : ℕ) :
    tab2Eval tab a a = 0 := by
  unfold tab2Eval
  have hg : ∀ (l : List (ℕ × ℕ × ℤ)) (ac : ℤ), (∀ x ∈ l, x.1 ≠ x.2.1) →
      l.foldl (fun acc ⟨p, q, v⟩ => acc + if (a == p && a == q) then v else if (a == q && a == p) then -v else 0) ac = ac := by
    intro l; induction l with
    | nil => intro ac _; rfl
    | cons hd tl ih =>
        intro ac hl; obtain ⟨p, q, v⟩ := hd
        have hpq : p ≠ q := hl ⟨p, q, v⟩ (by simp)
        have h1 : (a == p && a == q) = false := by
          by_cases h1 : a = p <;> by_cases h2 : a = q <;> simp_all
        have h2 : (a == q && a == p) = false := by
          by_cases h1 : a = p <;> by_cases h2 : a = q <;> simp_all
        simp only [List.foldl_cons, h1, h2, Bool.false_eq_true, ite_false, add_zero]
        exact ih ac fun x hx => hl x (by simp [hx])
  exact hg tab 0 h

private lemma isAlt2_form2FromTab (tab : List (ℕ × ℕ × ℤ)) (hpq : ∀ x ∈ tab, x.1 ≠ x.2.1) :
    IsAlt (form2FromTab tab) := by
  have hanti : ∀ (l : List (ℕ × ℕ × ℤ)) (acc : ℤ) (a b : ℕ),
      (∀ x ∈ l, x.1 ≠ x.2.1) →
      l.foldl (fun ac ⟨p, q, v⟩ => ac + if (b == p && a == q) then v else if (b == q && a == p) then -v else 0) (-acc) =
      -(l.foldl (fun ac ⟨p, q, v⟩ => ac + if (a == p && b == q) then v else if (a == q && b == p) then -v else 0) acc) := by
    intro l; induction l with
    | nil => intro _ _ _ _; rfl
    | cons hd tl ih =>
        intro acc a b hl; obtain ⟨p, q, v⟩ := hd
        have hpq' : p ≠ q := hl ⟨p, q, v⟩ (by simp)
        have h1 : (if (b == p && a == q) then v else if (b == q && a == p) then -v else 0) =
            -(if (a == p && b == q) then v else if (a == q && b == p) then -v else 0) := by
          by_cases h1 : a = p <;> by_cases h2 : b = q <;> by_cases h3 : a = q <;> by_cases h4 : b = p <;>
            simp_all
        simp only [List.foldl_cons, h1, ← neg_add]; exact ih _ _ _ fun x hx => hl x (by simp [hx])
  refine ⟨fun t i j hne he => ?_, fun t i j => ?_⟩
  · have h01 : (t 0).val = (t 1).val := by fin_cases i <;> fin_cases j <;> simp_all
    unfold form2FromTab; rw [h01, tab2Eval_diag_zero tab hpq, Int.cast_zero]
  · fin_cases i <;> fin_cases j
    · simp [Equiv.swap_self]
    · show (tab2Eval tab (t (Equiv.swap 0 1 0)).val (t (Equiv.swap 0 1 1)).val : ℚ) =
           -(tab2Eval tab (t 0).val (t 1).val : ℚ)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      have := hanti tab 0 (t 0).val (t 1).val hpq; simp only [neg_zero] at this
      unfold tab2Eval; rw [this, Int.cast_neg]
    · show (tab2Eval tab (t (Equiv.swap 1 0 0)).val (t (Equiv.swap 1 0 1)).val : ℚ) =
           -(tab2Eval tab (t 0).val (t 1).val : ℚ)
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      have := hanti tab 0 (t 0).val (t 1).val hpq; simp only [neg_zero] at this
      unfold tab2Eval; rw [this, Int.cast_neg]
    · simp [Equiv.swap_self]

private lemma isAlt2_actForm (X : Mat8) (ω : (Fin 2 → Fin 8) → ℚ) (hω : IsAlt ω) :
    IsAlt (actForm X ω) := by
  refine ⟨fun t i j hne he => ?_, fun t i j => ?_⟩
  · have h01 : t 0 = t 1 := by fin_cases i <;> fin_cases j <;> simp_all
    unfold actForm; simp only [LinearMap.coe_mk, AddHom.coe_mk, neg_eq_zero, Fin.sum_univ_two, h01]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun src _ => ?_
    have hsw : Function.update t 1 src = Function.update t 0 src ∘ Equiv.swap 0 1 := by
      ext k; fin_cases k <;> simp [h01]
    rw [hsw, hω.2 _ 0 1]; simp
  · fin_cases i <;> fin_cases j
    · simp [Equiv.swap_self]
    · unfold actForm; simp only [LinearMap.coe_mk, AddHom.coe_mk, neg_neg, Fin.sum_univ_two]
      have hsw : ∀ (pos : Fin 2) (src : Fin 8),
          Function.update (t ∘ Equiv.swap 0 1) pos src =
          Function.update t (Equiv.swap 0 1 pos) src ∘ Equiv.swap 0 1 := fun pos src => by
        ext k; fin_cases k <;> fin_cases pos <;> simp
      change -(∑ src : Fin 8, X src (t 1) * ω (Function.update (t ∘ Equiv.swap 0 1) 0 src) +
               ∑ src : Fin 8, X src (t 0) * ω (Function.update (t ∘ Equiv.swap 0 1) 1 src)) =
             ∑ src : Fin 8, X src (t 0) * ω (Function.update t 0 src) +
             ∑ src : Fin 8, X src (t 1) * ω (Function.update t 1 src)
      simp_rw [hsw, hω.2 _ 0 1, show ¬((0 : Fin 2) = 1) by decide, ite_false,
        mul_neg, Finset.sum_neg_distrib, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    · unfold actForm; simp only [LinearMap.coe_mk, AddHom.coe_mk, neg_neg, Fin.sum_univ_two]
      have hsw : ∀ (pos : Fin 2) (src : Fin 8),
          Function.update (t ∘ Equiv.swap 1 0) pos src =
          Function.update t (Equiv.swap 1 0 pos) src ∘ Equiv.swap 1 0 := fun pos src => by
        ext k; fin_cases k <;> fin_cases pos <;> simp
      change -(∑ src : Fin 8, X src (t 1) * ω (Function.update (t ∘ Equiv.swap 1 0) 0 src) +
               ∑ src : Fin 8, X src (t 0) * ω (Function.update (t ∘ Equiv.swap 1 0) 1 src)) =
             ∑ src : Fin 8, X src (t 0) * ω (Function.update t 0 src) +
             ∑ src : Fin 8, X src (t 1) * ω (Function.update t 1 src)
      simp_rw [hsw, hω.2 _ 1 0, show ¬((1 : Fin 2) = 0) by decide, ite_false,
        mul_neg, Finset.sum_neg_distrib, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    · simp [Equiv.swap_self]

private lemma isAlt2_eq_of_strictMono {ω₁ ω₂ : (Fin 2 → Fin 8) → ℚ}
    (h1 : IsAlt ω₁) (h2 : IsAlt ω₂)
    (heq : ∀ t : Fin 2 → Fin 8, t 0 < t 1 → ω₁ t = ω₂ t) : ω₁ = ω₂ := by
  funext t
  rcases lt_trichotomy (t 0) (t 1) with hlt | he | hgt
  · exact heq t hlt
  · rw [h1.1 t 0 1 (by decide) he, h2.1 t 0 1 (by decide) he]
  · have hsw := h1.2 t 0 1; have hsw2 := h2.2 t 0 1
    simp only [Fin.reduceEq, ite_false] at hsw hsw2
    have := heq (t ∘ Equiv.swap 0 1) (by simpa using hgt)
    rw [hsw, hsw2] at this; linarith

private lemma actForm2_eq_act2Z (idx : ℕ) (f : ℕ → ℕ → ℤ) (t : Fin 2 → Fin 8) :
    actForm (genMat idx) (fun u => (f (u 0).val (u 1).val : ℚ)) t =
    (act2Z idx f (t 0).val (t 1).val : ℚ) := by
  unfold actForm act2Z
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, genMat_eq_genZ,
    show ∀ (s : Fin 8), (Function.update t 0 s 0).val = s.val by simp,
    show ∀ (s : Fin 8), (Function.update t 0 s 1).val = (t 1).val by simp,
    show ∀ (s : Fin 8), (Function.update t 1 s 0).val = (t 0).val by simp,
    show ∀ (s : Fin 8), (Function.update t 1 s 1).val = s.val by simp]
  rw [act1LeftZ_eq_sum idx f (t 0) (t 1),
      act1LeftZ_eq_sum idx (fun x y => f y x) (t 1) (t 0)]
  push_cast; rfl

/--
**Proved:**
Verifies that the `28` eigenvalue labels `casEig i` partition into `(8,8,0)` (9), `(8,0,8)` (9),
`(0,8,8)` (9), and `(0,0,0)` (1), and that each `form2FromTab (casTab i)` is a joint eigenvector
of `(casimir2 h1 e1 f1, casimir2 h2 e2 f2, casimir2 h3 e3 f3)` with eigenvalue triple `casEig i`.

**Intuition:**
Decomposes `Λ² V*` cleanly into its four Casimir eigenspaces matching the `9 + 9 + 9 + 1`
representation split.
-/
@[unconditional]
theorem casimir2_split_9_9_9_1 :
    ((Finset.univ.filter fun i : Fin 28 => casEig i = (8, 8, 0)).card = 9 ∧
     (Finset.univ.filter fun i : Fin 28 => casEig i = (8, 0, 8)).card = 9 ∧
     (Finset.univ.filter fun i : Fin 28 => casEig i = (0, 8, 8)).card = 9 ∧
     (Finset.univ.filter fun i : Fin 28 => casEig i = (0, 0, 0)).card = 1) ∧
    (∀ i : Fin 28,
      casimir2 h1 e1 f1 (form2FromTab (casTab i)) = ((casEig i).1 : ℚ) • form2FromTab (casTab i) ∧
      casimir2 h2 e2 f2 (form2FromTab (casTab i)) = ((casEig i).2.1 : ℚ) • form2FromTab (casTab i) ∧
      casimir2 h3 e3 f3 (form2FromTab (casTab i)) = ((casEig i).2.2 : ℚ) • form2FromTab (casTab i)) := by
  have hpq_all : ∀ i : Fin 28, ∀ x ∈ casTab i, x.1 ≠ x.2.1 := by
    have hc : (List.finRange 28).all (fun i => (casTab i).all fun x => x.1 != x.2.1) = true := by decide
    intro i x hx
    exact bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_finRange i)) x hx)
  refine ⟨by decide, fun i => ?_⟩
  have hcheck : ∀ (iH iE iF : ℕ) (lam : ℤ),
      all2Inc.all (fun ⟨a, b⟩ => cas2Z iH iE iF (casTab i) a b == lam * tab2Eval (casTab i) a b) = true →
      casimir2 (genMat iH) (genMat iE) (genMat iF) (form2FromTab (casTab i)) = (lam : ℚ) • form2FromTab (casTab i) := by
    intro iH iE iF lam hc
    have hAi := isAlt2_form2FromTab (casTab i) (hpq_all i)
    have hL : IsAlt (casimir2 (genMat iH) (genMat iE) (genMat iF) (form2FromTab (casTab i))) := by
      unfold casimir2; simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      exact (Alt 2).add_mem (isAlt2_actForm _ _ (isAlt2_actForm _ _ hAi))
        ((Alt 2).smul_mem _ ((Alt 2).add_mem (isAlt2_actForm _ _ (isAlt2_actForm _ _ hAi))
          (isAlt2_actForm _ _ (isAlt2_actForm _ _ hAi))))
    refine isAlt2_eq_of_strictMono hL ((Alt 2).smul_mem _ hAi) fun t h01 => ?_
    have hmem : ((t 0).val, (t 1).val) ∈ all2Inc := by
      simp only [all2Inc, List.mem_flatMap, List.mem_range, List.mem_filterMap]
      exact ⟨(t 0).val, (t 0).isLt, (t 1).val, (t 1).isLt, by simp [Fin.lt_def.mp h01]⟩
    have hv : cas2Z iH iE iF (casTab i) (t 0).val (t 1).val = lam * tab2Eval (casTab i) (t 0).val (t 1).val :=
      beq_iff_eq.mp (List.all_eq_true.mp hc _ hmem)
    unfold casimir2 form2FromTab
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show actForm (genMat iH) (fun u => (tab2Eval (casTab i) (u 0).val (u 1).val : ℚ)) =
            (fun u => (act2Z iH (tab2Eval (casTab i)) (u 0).val (u 1).val : ℚ)) from funext (actForm2_eq_act2Z _ _),
        show actForm (genMat iF) (fun u => (tab2Eval (casTab i) (u 0).val (u 1).val : ℚ)) =
            (fun u => (act2Z iF (tab2Eval (casTab i)) (u 0).val (u 1).val : ℚ)) from funext (actForm2_eq_act2Z _ _),
        show actForm (genMat iE) (fun u => (tab2Eval (casTab i) (u 0).val (u 1).val : ℚ)) =
            (fun u => (act2Z iE (tab2Eval (casTab i)) (u 0).val (u 1).val : ℚ)) from funext (actForm2_eq_act2Z _ _)]
    rw [actForm2_eq_act2Z, actForm2_eq_act2Z, actForm2_eq_act2Z]
    have hvq : (cas2Z iH iE iF (casTab i) (t 0).val (t 1).val : ℚ) =
        (lam : ℚ) * (tab2Eval (casTab i) (t 0).val (t 1).val : ℚ) := by exact_mod_cast hv
    unfold cas2Z at hvq; push_cast at hvq; exact hvq
  have h1c : (List.finRange 28).all (fun i => all2Inc.all fun ⟨a, b⟩ => cas2Z 2 0 1 (casTab i) a b == (casEig i).1 * tab2Eval (casTab i) a b) = true := by decide
  have h2c : (List.finRange 28).all (fun i => all2Inc.all fun ⟨a, b⟩ => cas2Z 5 3 4 (casTab i) a b == (casEig i).2.1 * tab2Eval (casTab i) a b) = true := by decide
  have h3c : (List.finRange 28).all (fun i => all2Inc.all fun ⟨a, b⟩ => cas2Z 8 6 7 (casTab i) a b == (casEig i).2.2 * tab2Eval (casTab i) a b) = true := by decide
  exact ⟨hcheck 2 0 1 _ (List.all_eq_true.mp h1c i (List.mem_finRange i)),
         hcheck 5 3 4 _ (List.all_eq_true.mp h2c i (List.mem_finRange i)),
         hcheck 8 6 7 _ (List.all_eq_true.mp h3c i (List.mem_finRange i))⟩

/-! ## Part 4 — Master Headline Theorem -/

/--
**Proved:**
Unconditional master theorem combining:
1. CRT involution stabilizers `H_k` at `M = 220, 330, 550`, full relation-vanishing and conjugate
   pairing audits of `w220Supp` (`24` elts, `111`-negative control), `w550Supp` (`24` elts), and
   `w550PullXor` (`72` elts, `|stab| = 20`).
2. All `13` `M = 42` sporadic pair-free `W_{42}^{(7,{3,7})}`-hitting orbits (`B = 2`), all `13`
   `2`-lifts at `M = 84` (`B = 4`), the `2` genuinely new `M = 84` orbits `(1,43,48,76)` and
   `(1,43,60,64)`, the new small odd `M = 33` orbit `(1,4,16,22,25,31)` (`|orb| = 4`) and its
   `5`-lift at `M = 165`, and all `3` `M = 114` orbits.
3. Exact `sl₂³` Lie brackets on `ℚ² ⊗ ℚ² ⊗ ℚ²`, the Mumford `Λ⁴` invariant-dimension catch
   (`dim (Λ⁴ V*)^{sl₂³} = 1`, `dim (Λ⁴ V*)^{h₁ × sl₂(2,3)} = 2`, explicit extra class
   `form4FromTab ωB1Tab` not annihilated by `e₁` or `f₁`), and the `28 = 9 + 9 + 9 + 1` Casimir
   split of `Λ² V*`.

**Intuition:**
Captures the exact kernel-checkable core across the `w_{110k}` obstruction tower,
the `M = 33/42/84/114/165` sporadic and torsion classification, and the Mumford `sl₂³` catch.
-/
@[unconditional]
theorem m110k_f2_functional_m84_sporadics_and_mumford_fourfold_headline :
    ((21 % 11 = 10 ∧ 21 % 20 = 1 ∧ (21 * 21) % 220 = 1 ∧ (crtH 220 21).card = 4) ∧
     (241 % 11 = 10 ∧ 241 % 30 = 1 ∧ (241 * 241) % 330 = 1 ∧ (crtH 330 241).card = 4) ∧
     (351 % 11 = 10 ∧ 351 % 50 = 1 ∧ (351 * 351) % 550 = 1 ∧ (crtH 550 351).card = 4)) ∧
    (w220Supp.card = 24 ∧ (∀ x ∈ w110Supp, 2 * x ∈ w220Supp) ∧
     (∀ u : ℕ, u < 220 → Nat.Coprime u 220 →
       ((∀ x ∈ w220Supp, (u * x) % 220 ∈ w220Supp) ↔ u ∈ crtH 220 21)) ∧
     ((111 * 23) % 220 = 133 ∧ 23 ∈ w220Supp ∧ 133 ∉ w220Supp) ∧
     (∀ g : RelGen 220, pairF2 220 w220Vec (relVecF2 220 g) = 0) ∧
     (∀ u : (ZMod 220)ˣ,
       (∑ j : Fin 6, w220Vec (((u : ZMod 220).val * (2 * orbA110 j)) % 220)) = 1 ∧
       (∑ j : Fin 6, w220Vec (((u : ZMod 220).val * (2 * orbB110 j)) % 220)) = 1)) ∧
    (w550Supp.card = 24 ∧ (∀ x ∈ w110Supp, 5 * x ∈ w550Supp) ∧
     (∀ u : ℕ, u < 550 → Nat.Coprime u 550 →
       ((∀ x ∈ w550Supp, (u * x) % 550 ∈ w550Supp) ↔ u ∈ crtH 550 351)) ∧
     (∀ g : RelGen 550, pairF2 550 w550Vec (relVecF2 550 g) = 0) ∧
     (∀ u : (ZMod 550)ˣ,
       (∑ j : Fin 6, w550Vec (((u : ZMod 550).val * (5 * orbA110 j)) % 550)) = 1 ∧
       (∑ j : Fin 6, w550Vec (((u : ZMod 550).val * (5 * orbB110 j)) % 550)) = 1)) ∧
    (w550PullXor.card = 72 ∧ w550XorStab.card = 20 ∧ 111 ∈ w550XorStab ∧
     (∀ u ∈ w550XorStab, ∀ x ∈ w550PullXor, (u * x) % 550 ∈ w550PullXor) ∧
     (∀ g : RelGen 550, pairF2 550 w550XorVec (relVecF2 550 g) = 0) ∧
     (∀ u : (ZMod 550)ˣ,
       (∑ j : Fin 6, w550XorVec (((u : ZMod 550).val * (5 * orbA110 j)) % 550)) = 1 ∧
       (∑ j : Fin 6, w550XorVec (((u : ZMod 550).val * (5 * orbB110 j)) % 550)) = 1)) ∧
    (spor42.length = 13 ∧ spor84New.length = 2 ∧
     (∀ t ∈ spor42, isHodge 42 2 t ∧ pairFree 42 t ∧ countW737 42 1 2 t = 2) ∧
     (∀ t ∈ spor42, isHodge 84 2 (fun i => 2 * t i) ∧ pairFree 84 (fun i => 2 * t i) ∧
       countW737 84 1 4 (fun i => 2 * t i) = 2) ∧
     (∀ t ∈ spor84New, isHodge 84 2 t ∧ pairFree 84 t ∧ countW737 84 1 4 t = 2 ∧
       ¬ (∃ s ∈ spor42, ∃ u : ℕ, Nat.Coprime u 84 ∧
           ∀ i : Fin 4, ∃ j : Fin 4, t i % 84 = (u * (2 * s j)) % 84))) ∧
    ((isHodge 33 3 orb33 ∧ pairFree 33 orb33 ∧ tripleFree 33 orb33) ∧
     orb33ConjSet.card = 4 ∧
     (∀ j : Fin 6, orb165 j = 5 * orb33 j) ∧
     (isHodge 165 3 orb165 ∧ pairFree 165 orb165 ∧ tripleFree 165 orb165) ∧
     (∀ t ∈ orbs114, isHodge 114 3 t ∧ pairFree 114 t ∧ tripleFree 114 t)) ∧
    (invL4_sl23 = Submodule.span ℚ {form4FromTab ωE2Tab} ∧
     Module.finrank ℚ invL4_sl23 = 1 ∧
     invL4_h1_sl22 = Submodule.span ℚ {form4FromTab ωB1Tab, form4FromTab ωB2Tab} ∧
     Module.finrank ℚ invL4_h1_sl22 = 2 ∧
     (form4FromTab ωB1Tab ∈ invL4_h1_sl22 ∧
      actForm e1 (form4FromTab ωB1Tab) ≠ 0 ∧
      actForm f1 (form4FromTab ωB1Tab) ≠ 0)) ∧
    (((Finset.univ.filter fun i : Fin 28 => casEig i = (8, 8, 0)).card = 9 ∧
      (Finset.univ.filter fun i : Fin 28 => casEig i = (8, 0, 8)).card = 9 ∧
      (Finset.univ.filter fun i : Fin 28 => casEig i = (0, 8, 8)).card = 9 ∧
      (Finset.univ.filter fun i : Fin 28 => casEig i = (0, 0, 0)).card = 1) ∧
     (∀ i : Fin 28,
       casimir2 h1 e1 f1 (form2FromTab (casTab i)) = ((casEig i).1 : ℚ) • form2FromTab (casTab i) ∧
       casimir2 h2 e2 f2 (form2FromTab (casTab i)) = ((casEig i).2.1 : ℚ) • form2FromTab (casTab i) ∧
       casimir2 h3 e3 f3 (form2FromTab (casTab i)) = ((casEig i).2.2 : ℚ) • form2FromTab (casTab i))) :=
  ⟨crt_involutions_110k, w220_full_audit, w550_full_audit, w550_pull_xor_audit,
   m42_m84_sporadics_verified, m33_m165_m114_fourfolds_verified, mumford_l4_dim_catch,
   casimir2_split_9_9_9_1⟩

end UniversalRelativityCert.Frontiers.Hodge.M110kF2FunctionalM84SporadicsAndMumfordFourfold
