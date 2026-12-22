import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy

set_option autoImplicit false

/-!
# Universal `M = 70k` Exact Order-2 Torsion Tower & `M = 110` Next-Prime Ledger

**Proved:**
Unconditional (`𝒱 = ∅`) standalone formalization importing
`UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy`:
1. **Universal `∀ k ≥ 1` Hodge scaling functor & `ℤ`-pushforward:**
   For all `M, d, k : ℕ` with `1 ≤ k`, proves `isHodge M d s → isHodge (k * M) d (k • s)` and
   `pairFree M s → pairFree (k * M) (k • s)`. Defines the linear pushforward
   `scaleVecZ k v i := if k ∣ i then v (i / k) else 0` and proves exact `k`-scaling of
   `charVecModZ`, `R_M(x)`, `HD_M(p, r)`, and `HD_notail_M(p, r)`.
2. **Exact minimal 16-term `2 · a₇₀ ∈ span_ℤ(R, HD, H4)` identity lifted to all `k ≥ 1`:**
   Verifies `H4_70 := ![1, 35, 36, 68]` satisfies `isHodge 70 2 H4_70 ∧ pairFree 70 H4_70`
   (hence `k • H4_70` does at `70 * k` for all `k ≥ 1`), proves entrywise for all `i : ℕ` the
   exact 16-term integer identity (and the 17-term `HD_notail` variant replacing
   `2 · HD(2, 26)` by `2 · HD_notail(2, 26) - R(35)`), lifts both to all `k ≥ 1` via
   `scaleVecZ k`, proves `W_{70k}^{(7, {3, 7})}` vanishes mod `2` on `k • H4_70` and pairs to
   `1 : ZMod 2` on `k · a₇₀`, and combines with
   `M70kUniversalF2ObstructionDichotomy.u_ka70_not_in_relSpanF2_and_relSpanZ` to establish exact
   order-`2` torsion on `k · a₇₀` relative to `span_ℤ(R, HD, k • H4_70)` (and `HD_notail`) for
   **all** `k ≥ 1`. Includes a negative control perturbing `+2 · H4_70` to `+1 · H4_70` (`i = 35`).
3. **New `M = 110` order-2 torsion discovery & next-prime ledger:**
   Verifies `orbA110 := ![1, 24, 62, 71, 81, 91]` and `orbB110 := ![1, 31, 55, 71, 81, 91]` are
   `isHodge 110 3`, `pairFree 110`, and `tripleFree 110`. For
   `w110Supp := {12, 23, 32, 39, 43, 49, 61, 67, 71, 78, 87, 98}`, proves its **exact stabilizer**
   in `(ZMod 110)ˣ` is `{1, 21, 89, 109}` (order `4`, with negative control `u = 3`:
   `3 * 12 = 36 ∉ w110Supp`), proves `w110Vec` pairs to `1 : ZMod 2` on **all `40` Galois
   conjugates** of both `orbA110` and `orbB110`, proves `w110Vec` vanishes mod `2` on **all**
   `R`, `HD`, and `HD_notail` generators at `M = 110` (hence all conjugates lie outside
   `relSpanF2 110` and `relSpanZ 110`), and records the externally checked next-prime ledger
   across `M ∈ {70, 77, 78, 84, 90, 105, 110}`.

**Intuition:**
Lifts the single `M = 70` relation for `2 · a₇₀` functorially up the entire `M = 70k` cover
tower to produce an infinite family of exact order-`2` torsion classes, while isolating the
next prime-product obstruction at `M = 110` via an explicit 12-element functional with a
proper stabilizer subgroup.

* **Inputs:** Finite modular arithmetic over `ℕ`, `ℤ` and `ZMod 2`.
* **Scope:** Exact order-`2` torsion for `k · a₇₀` is proved unconditionally in Lean for all
  `k ≥ 1` relative to `span_ℤ(R, HD, k • H4_70)` (and `HD_notail`). Full vanishing of
  `W_{70k}^{(7, {3, 7})}` on **all** `isHodge (70k) 2` 4-tuples is checked externally across
  the `17` tested moduli (`k = 1..35`). Likewise, external exact
  linear algebra shows `a₇₀ ∉ span_ℚ(R, H4)` without `HD` (`rk_Q = 52` vs `53`), so `HD` is
  strictly required in the identity, and checks the exhaustive fourfold sweep ledger across
  `M ∈ {70, 77, 78, 84, 90, 105, 110}`.
* **Verification status:** Moduli, character tuples (`a₇₀`, `H4_70`, `orbA110`, `orbB110`),
  and obstruction support `w110Supp` are supplied explicitly.
-/

namespace UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes

open scoped BigOperators
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy

/-! ## Part 1 — Universal `∀ k ≥ 1` Hodge Scaling Functor & `ℤ`-Pushforward -/

/-- No three distinct indices sum to `0 (mod M)`. -/
def tripleFree (M : ℕ) {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∀ i j l : Fin n, i ≠ j → i ≠ l → j ≠ l → (a i + a j + a l) % M ≠ 0

/-- Decidable `Bool` checker for `tripleFree`. -/
def tripleFreeBool (M : ℕ) {n : ℕ} (a : Fin n → ℕ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => (List.finRange n).all fun l =>
    if i == j || i == l || j == l then true else (a i + a j + a l) % M != 0

lemma tripleFreeBool_eq_true_iff (M : ℕ) {n : ℕ} (a : Fin n → ℕ) :
    tripleFreeBool M a = true ↔ tripleFree M a := by
  simp only [tripleFreeBool, List.all_eq_true, List.mem_finRange, true_implies, tripleFree]
  refine ⟨fun h i j l hij hil hjl => by simpa [hij, hil, hjl] using h i j l,
          fun h i j l => by
            split_ifs with heq
            · rfl
            · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at heq
              exact bne_iff_ne.mpr (h i j l heq.1.1 heq.1.2 heq.2)⟩

private lemma foldl_add_finRange' {n : ℕ} (f : Fin n → ℕ) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i := by
  have hgen : ∀ (l : List (Fin n)) (s : ℕ),
      l.foldl (fun acc i => acc + f i) s = s + (l.map f).sum := fun l => by
    induction l with
    | nil => intro s; simp
    | cons x xs ih => intro s; simp [List.foldl, List.map, List.sum_cons, ih, Nat.add_assoc]
  rw [hgen, zero_add, ← Fin.sum_univ_def]

/--
**Proved:**
For all `M, d, k : ℕ` with `1 ≤ k` and any `s : Fin (2 * d) → ℕ`, proves
`isHodge M d s → isHodge (k * M) d (fun i => k * s i)`.

**Intuition:**
Pulling back a Hodge character tuple along the `k`-fold cover `ℤ/(kM) → ℤ/M` preserves the
exact Hodge `(d, d)` balance condition.
-/
@[unconditional]
theorem isHodge_scale {M d k : ℕ} {s : Fin (2 * d) → ℕ}
    (hk : 1 ≤ k) (hs : isHodge M d s) : isHodge (k * M) d (fun i => k * s i) :=
  isHodge_mul_lift hk hs

/--
**Proved:**
For all `M, k, n : ℕ` with `1 ≤ k` and any `s : Fin n → ℕ`, proves
`pairFree M s → pairFree (k * M) (fun i => k * s i)`.

**Intuition:**
Multiplying all residues and the modulus by `k ≥ 1` introduces no new zero-sum pairs.
-/
@[unconditional]
theorem pairFree_scale {M k n : ℕ} {s : Fin n → ℕ}
    (hk : 1 ≤ k) (hs : pairFree M s) : pairFree (k * M) (fun i => k * s i) :=
  pairFree_mul_lift hk hs

/-- Pushforward embedding `(ℕ → ℤ) → (ℕ → ℤ)` mapping `e_x ↦ e_{k * x}`. -/
def scaleVecZ (k : ℕ) (v : ℕ → ℤ) : ℕ → ℤ := fun i => if k ∣ i then v (i / k) else 0

lemma scaleVecZ_add (k : ℕ) (u v : ℕ → ℤ) :
    scaleVecZ k (u + v) = scaleVecZ k u + scaleVecZ k v :=
  funext fun _ => by simp only [scaleVecZ, Pi.add_apply]; split_ifs <;> simp

lemma scaleVecZ_sub (k : ℕ) (u v : ℕ → ℤ) :
    scaleVecZ k (u - v) = scaleVecZ k u - scaleVecZ k v :=
  funext fun _ => by simp only [scaleVecZ, Pi.sub_apply]; split_ifs <;> simp

lemma scaleVecZ_smul (k : ℕ) (c : ℤ) (v : ℕ → ℤ) :
    scaleVecZ k (c • v) = c • scaleVecZ k v :=
  funext fun _ => by simp only [scaleVecZ, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma scaleVecZ_ind {k a i : ℕ} (hk : 1 ≤ k) :
    (if k ∣ i then (if i / k = a then (1 : ℤ) else 0) else 0) = if i = k * a then 1 else 0 := by
  by_cases hd : k ∣ i
  · obtain ⟨q, rfl⟩ := hd
    simp only [dvd_mul_right, ite_true, Nat.mul_div_right q (by omega : 0 < k)]
    by_cases hqa : q = a
    · simp [hqa]
    · simp [hqa, show k * q ≠ k * a from fun h => hqa (Nat.eq_of_mul_eq_mul_left (by omega) h)]
  · simp [hd, show i ≠ k * a from fun h => hd (h ▸ dvd_mul_right k a)]

/--
**Proved:**
For all `M, k, n : ℕ` with `1 ≤ k` and any `s : Fin n → ℕ`, proves
`scaleVecZ k (charVecModZ M s) = charVecModZ (k * M) (fun j => k * s j)`.

**Intuition:**
The `k`-fold pushforward sends the indicator vector of a character tuple modulo `M` directly
to the indicator vector of its scaled tuple modulo `kM`.
-/
@[unconditional]
theorem scaleVecZ_charVecModZ {M k n : ℕ} (hk : 1 ≤ k) (s : Fin n → ℕ) :
    scaleVecZ k (charVecModZ M s) = charVecModZ (k * M) (fun j => k * s j) :=
  funext fun i => by
    unfold scaleVecZ charVecModZ
    rw [show (if k ∣ i then ∑ j : Fin n, if i / k = s j % M then (1 : ℤ) else 0 else 0) =
        ∑ j : Fin n, if k ∣ i then (if i / k = s j % M then (1 : ℤ) else 0) else 0 by
      split_ifs <;> simp]
    exact Finset.sum_congr rfl fun _ _ => by rw [scaleVecZ_ind hk, Nat.mul_mod_mul_left]

/--
**Proved:**
For all `M, k, x : ℕ` with `1 ≤ k`, `1 ≤ x`, and `x ≤ M / 2`, proves that `scaleVecZ k` maps
the Stickelberger reflection generator `R_M(x)` identically to `R_{kM}(k * x)`.

**Intuition:**
Antipodal residue pairs `{x, M - x}` scale cleanly to `{kx, kM - kx}` along the `k`-fold
cover.
-/
@[unconditional]
theorem scaleVecZ_relVecZ_refl {M k x : ℕ} (hk : 1 ≤ k) (hx1 : 1 ≤ x) (hx2 : x ≤ M / 2) :
    scaleVecZ k (relVecZ M (.refl x hx1 hx2)) =
      relVecZ (k * M) (.refl (k * x) (Nat.mul_pos hk hx1)
        (by have h2 : 2 * x ≤ M := by omega
            have : 2 * (k * x) ≤ k * M := by nlinarith
            omega)) :=
  funext fun i => by
    unfold scaleVecZ relVecZ
    have hsub : k * (M - x) = k * M - k * x := Nat.mul_sub k M x
    by_cases hd : k ∣ i
    · have h1 := scaleVecZ_ind (k := k) (a := x) (i := i) hk
      have h2 := scaleVecZ_ind (k := k) (a := M - x) (i := i) hk
      simp only [hd, ite_true] at h1 h2 ⊢; rw [h1, h2, hsub]
    · simp [hd, show i ≠ k * x from fun h => hd (h ▸ dvd_mul_right k x),
            show i ≠ k * M - k * x from fun h => hd (h ▸ hsub ▸ dvd_mul_right k (M - x))]

private lemma mul_div_prime_eq {M k p : ℕ} (hp : p.Prime) (hpm : p ∣ M) :
    k * M / p = k * (M / p) := by
  obtain ⟨q, rfl⟩ := hpm
  rw [show k * (p * q) = p * (k * q) by ring, Nat.mul_div_right _ hp.pos, Nat.mul_div_right _ hp.pos]

private lemma scaleVecZ_hd_body {M k p r : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hpm : p ∣ M) :
    scaleVecZ k (fun i =>
      (∑ j : Fin p, if i = (r + j.val * (M / p)) % M then (1 : ℤ) else 0) -
      (if i = (p * r) % M then 1 else 0)) =
    fun i =>
      (∑ j : Fin p, if i = (k * r + j.val * (k * M / p)) % (k * M) then (1 : ℤ) else 0) -
      (if i = (p * (k * r)) % (k * M) then 1 else 0) :=
  funext fun i => by
    have hq := mul_div_prime_eq (k := k) hp hpm
    have hsub : ∀ j : Fin p, k * ((r + j.val * (M / p)) % M) =
        (k * r + j.val * (k * M / p)) % (k * M) := fun j => by
      rw [hq, ← Nat.mul_mod_mul_left,
          show k * (r + j.val * (M / p)) = k * r + j.val * (k * (M / p)) by ring]
    have hpr : k * ((p * r) % M) = (p * (k * r)) % (k * M) := by
      rw [← Nat.mul_mod_mul_left, show k * (p * r) = p * (k * r) by ring]
    unfold scaleVecZ
    by_cases hd : k ∣ i
    · simp only [hd, ite_true]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have h := scaleVecZ_ind (k := k) (a := (r + j.val * (M / p)) % M) (i := i) hk
        simp only [hd, ite_true] at h; rw [h, hsub j]
      · have h := scaleVecZ_ind (k := k) (a := (p * r) % M) (i := i) hk
        simp only [hd, ite_true] at h; rw [h, hpr]
    · simp only [hd, ite_false]
      have h1 : (∑ j : Fin p, if i = (k * r + j.val * (k * M / p)) % (k * M) then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [show i ≠ _ from fun h => hd (h ▸ hsub j ▸ dvd_mul_right k _)]
      have h2 : (if i = (p * (k * r)) % (k * M) then (1 : ℤ) else 0) = 0 := by
        simp [show i ≠ _ from fun h => hd (h ▸ hpr ▸ dvd_mul_right k _)]
      rw [h1, h2, sub_zero]

private lemma scaleVecZ_hd_tail {M k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hpm : p ∣ M) :
    scaleVecZ k (fun i =>
      ∑ j : Fin p, if 1 ≤ j.val ∧ i = j.val * (M / p) then (1 : ℤ) else 0) =
    fun i =>
      ∑ j : Fin p, if 1 ≤ j.val ∧ i = j.val * (k * M / p) then (1 : ℤ) else 0 :=
  funext fun i => by
    have hq := mul_div_prime_eq (k := k) hp hpm
    unfold scaleVecZ
    by_cases hd : k ∣ i
    · simp only [hd, ite_true]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : 1 ≤ j.val
      · have h := scaleVecZ_ind (k := k) (a := j.val * (M / p)) (i := i) hk
        simp only [hd, ite_true] at h
        simp only [hj, true_and, h, hq, show k * (j.val * (M / p)) = j.val * (k * (M / p)) by ring]
      · simp [hj]
    · simp only [hd, ite_false]
      exact (Finset.sum_eq_zero fun j _ => by
        by_cases hj : 1 ≤ j.val
        · simp [hj, show i ≠ j.val * (k * M / p) from fun h =>
            hd (h ▸ hq ▸ (by ring : j.val * (k * (M / p)) = k * (j.val * (M / p))) ▸ dvd_mul_right _ _)]
        · simp [hj]).symm

/--
**Proved:**
For all `M, k, p, r : ℕ` with `1 ≤ k`, `p` prime, `p ∣ M`, `1 ≤ r`, and `r < M / p`, proves
that `scaleVecZ k` maps the Hasse–Davenport generator `HD_M(p, r)` to `HD_{kM}(p, k * r)`.

**Intuition:**
Every `p`-coset relation and its torsion tail stretch uniformly by the factor `k` under the
pushforward `e_x ↦ e_{kx}`.
-/
@[unconditional]
theorem scaleVecZ_relVecZ_hd {M k p r : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpm : p ∣ M) (hr1 : 1 ≤ r) (hr2 : r < M / p) :
    scaleVecZ k (relVecZ M (.hd p r hp hpm hr1 hr2)) =
      relVecZ (k * M) (.hd p (k * r) hp (dvd_mul_of_dvd_right hpm k)
        (Nat.mul_pos hk hr1) (by rw [mul_div_prime_eq hp hpm]; exact Nat.mul_lt_mul_of_pos_left hr2 hk)) := by
  have hb := scaleVecZ_hd_body (M := M) (k := k) (p := p) (r := r) hk hp hpm
  have ht := scaleVecZ_hd_tail (M := M) (k := k) (p := p) hk hp hpm
  calc scaleVecZ k (relVecZ M (.hd p r hp hpm hr1 hr2))
      = scaleVecZ k (fun i =>
          (∑ j : Fin p, if i = (r + j.val * (M / p)) % M then (1 : ℤ) else 0) -
          (if i = (p * r) % M then 1 else 0)) -
        scaleVecZ k (fun i =>
          ∑ j : Fin p, if 1 ≤ j.val ∧ i = j.val * (M / p) then (1 : ℤ) else 0) :=
          scaleVecZ_sub k _ _
    _ = _ := by rw [hb, ht]; rfl

/--
**Proved:**
For all `M, k, p, r : ℕ` with `1 ≤ k`, `p` prime, `p ∣ M`, `1 ≤ r`, and `r < M / p`, proves
that `scaleVecZ k` maps the no-tail Hasse–Davenport generator `HD_notail_M(p, r)` to
`HD_notail_{kM}(p, k * r)`.

**Intuition:**
Omitting the `p = 2` tail commutes with multiplication by `k`, so no-tail generators push
forward functorially as well.
-/
@[unconditional]
theorem scaleVecZ_relVecZ_hdNoTail {M k p r : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpm : p ∣ M) (hr1 : 1 ≤ r) (hr2 : r < M / p) :
    scaleVecZ k (relVecZ M (.hdNoTail p r hp hpm hr1 hr2)) =
      relVecZ (k * M) (.hdNoTail p (k * r) hp (dvd_mul_of_dvd_right hpm k)
        (Nat.mul_pos hk hr1) (by rw [mul_div_prime_eq hp hpm]; exact Nat.mul_lt_mul_of_pos_left hr2 hk)) := by
  by_cases hp2 : p = 2
  · funext i; simpa [relVecZ, hp2] using congrFun (scaleVecZ_hd_body hk hp hpm) i
  · have h1 : relVecZ M (.hdNoTail p r hp hpm hr1 hr2) = relVecZ M (.hd p r hp hpm hr1 hr2) :=
      funext fun _ => by simp [relVecZ, hp2]
    have h2 : relVecZ (k * M) (.hdNoTail p (k * r) hp (dvd_mul_of_dvd_right hpm k)
        (Nat.mul_pos hk hr1) (by rw [mul_div_prime_eq hp hpm]; exact Nat.mul_lt_mul_of_pos_left hr2 hk)) =
        relVecZ (k * M) (.hd p (k * r) hp (dvd_mul_of_dvd_right hpm k)
        (Nat.mul_pos hk hr1) (by rw [mul_div_prime_eq hp hpm]; exact Nat.mul_lt_mul_of_pos_left hr2 hk)) :=
      funext fun _ => by simp [relVecZ, hp2]
    rw [h1, h2]; exact scaleVecZ_relVecZ_hd hk hp hpm hr1 hr2

/-- Functorial lift of `RelGen M` to `RelGen (k * M)` via multiplication by `k`. -/
def scaleRelGen {M : ℕ} (k : ℕ) (hk : 1 ≤ k) : RelGen M → RelGen (k * M)
  | .refl x hx1 hx2 => .refl (k * x) (Nat.mul_pos hk hx1)
      (by have h2 : 2 * x ≤ M := by omega
          have : 2 * (k * x) ≤ k * M := by nlinarith
          omega)
  | .hd p r hp hpm hr1 hr2 => .hd p (k * r) hp (dvd_mul_of_dvd_right hpm k)
      (Nat.mul_pos hk hr1) (by rw [mul_div_prime_eq hp hpm]; exact Nat.mul_lt_mul_of_pos_left hr2 hk)
  | .hdNoTail p r hp hpm hr1 hr2 => .hdNoTail p (k * r) hp (dvd_mul_of_dvd_right hpm k)
      (Nat.mul_pos hk hr1) (by rw [mul_div_prime_eq hp hpm]; exact Nat.mul_lt_mul_of_pos_left hr2 hk)

lemma scaleVecZ_relVecZ {M k : ℕ} (hk : 1 ≤ k) (g : RelGen M) :
    scaleVecZ k (relVecZ M g) = relVecZ (k * M) (scaleRelGen k hk g) := by
  cases g with
  | refl x hx1 hx2 => exact scaleVecZ_relVecZ_refl hk hx1 hx2
  | hd p r hp hpm hr1 hr2 => exact scaleVecZ_relVecZ_hd hk hp hpm hr1 hr2
  | hdNoTail p r hp hpm hr1 hr2 => exact scaleVecZ_relVecZ_hdNoTail hk hp hpm hr1 hr2

private def castRelGen {M N : ℕ} (h : M = N) : RelGen M → RelGen N := fun g => h ▸ g

private lemma relVecZ_castRelGen {M N : ℕ} (h : M = N) (g : RelGen M) :
    relVecZ N (castRelGen h g) = relVecZ M g := by subst h; rfl

/-! ## Part 2 — Exact 16-Term `2 · a₇₀ ∈ span_ℤ(R, HD, H4)` Identity & Order-2 Torsion Tower -/

/-- Explicit `H4` generator `(1, 35, 36, 68)` at `M = 70` and its `k`-lifts `k • H4_70`. -/
def H4_70 : Fin 4 → ℕ := ![1, 35, 36, 68]
def kH4_70 (k : ℕ) : Fin 4 → ℕ := fun i => k * H4_70 i

/--
**Proved:**
Verifies directly that `H4_70 := ![1, 35, 36, 68]` satisfies both `isHodge 70 2 H4_70` and
`pairFree 70 H4_70`.

**Intuition:**
Provides a valid pair-free Hodge `(2, 2)` witness at `M = 70` whose `k`-fold lifts supply the
`H4` term in the `M = 70k` torsion identity.
-/
@[unconditional]
theorem isHodge_pairFree_H4_70 : isHodge 70 2 H4_70 ∧ pairFree 70 H4_70 :=
  ⟨(isHodgeBool_eq_true_iff 70 2 H4_70).mp (by decide),
   (pairFreeBool_eq_true_iff 70 H4_70).mp (by decide)⟩

/-- Explicit 16-term `ℤ`-linear combination of `H4_70`, `HD`, and `R` at `M = 70`. -/
def rhs16_70 : ℕ → ℤ :=
  (2 : ℤ) • charVecModZ 70 H4_70
  + (2 : ℤ) • relVecZ 70 (.hd 2 26 (by decide) (by decide) (by decide) (by decide))
  - relVecZ 70 (.hd 5 4 (by decide) (by decide) (by decide) (by decide))
  + relVecZ 70 (.hd 5 6 (by decide) (by decide) (by decide) (by decide))
  - relVecZ 70 (.hd 5 12 (by decide) (by decide) (by decide) (by decide))
  + relVecZ 70 (.hd 7 2 (by decide) (by decide) (by decide) (by decide))
  - relVecZ 70 (.hd 7 6 (by decide) (by decide) (by decide) (by decide))
  - relVecZ 70 (.refl 2 (by decide) (by decide))
  + relVecZ 70 (.refl 4 (by decide) (by decide))
  + relVecZ 70 (.refl 16 (by decide) (by decide))
  + relVecZ 70 (.refl 18 (by decide) (by decide))
  - relVecZ 70 (.refl 22 (by decide) (by decide))
  + (2 : ℤ) • relVecZ 70 (.refl 24 (by decide) (by decide))
  - relVecZ 70 (.refl 28 (by decide) (by decide))
  + relVecZ 70 (.refl 30 (by decide) (by decide))
  - relVecZ 70 (.refl 34 (by decide) (by decide))

/-- Explicit 17-term `HD_notail` variant replacing `2·HD(2,26)` with `2·HD_notail(2,26) - R(35)`. -/
def rhs17nt_70 : ℕ → ℤ :=
  (2 : ℤ) • charVecModZ 70 H4_70
  + (2 : ℤ) • relVecZ 70 (.hdNoTail 2 26 (by decide) (by decide) (by decide) (by decide))
  - relVecZ 70 (.refl 35 (by decide) (by decide))
  - relVecZ 70 (.hdNoTail 5 4 (by decide) (by decide) (by decide) (by decide))
  + relVecZ 70 (.hdNoTail 5 6 (by decide) (by decide) (by decide) (by decide))
  - relVecZ 70 (.hdNoTail 5 12 (by decide) (by decide) (by decide) (by decide))
  + relVecZ 70 (.hdNoTail 7 2 (by decide) (by decide) (by decide) (by decide))
  - relVecZ 70 (.hdNoTail 7 6 (by decide) (by decide) (by decide) (by decide))
  - relVecZ 70 (.refl 2 (by decide) (by decide))
  + relVecZ 70 (.refl 4 (by decide) (by decide))
  + relVecZ 70 (.refl 16 (by decide) (by decide))
  + relVecZ 70 (.refl 18 (by decide) (by decide))
  - relVecZ 70 (.refl 22 (by decide) (by decide))
  + (2 : ℤ) • relVecZ 70 (.refl 24 (by decide) (by decide))
  - relVecZ 70 (.refl 28 (by decide) (by decide))
  + relVecZ 70 (.refl 30 (by decide) (by decide))
  - relVecZ 70 (.refl 34 (by decide) (by decide))

/-- Exact bridge `2 · HD_70(2, 26) = 2 · HD_notail_70(2, 26) - R_70(35)`. -/
lemma hd2_26_eq_notail_sub_refl35 :
    (2 : ℤ) • relVecZ 70 (.hd 2 26 (by decide) (by decide) (by decide) (by decide)) =
      (2 : ℤ) • relVecZ 70 (.hdNoTail 2 26 (by decide) (by decide) (by decide) (by decide)) -
      relVecZ 70 (.refl 35 (by decide) (by decide)) :=
  funext fun i => by
    unfold relVecZ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      ite_true, show (70 : ℕ) / 2 = 35 by decide, show (70 : ℕ) - 35 = 35 by decide]
    by_cases hi : i = 35 <;> simp [hi]

private lemma support_lt_70_char {n : ℕ} (s : Fin n → ℕ) {i : ℕ} (hi : 70 ≤ i) :
    charVecModZ 70 s i = 0 :=
  Finset.sum_eq_zero fun j _ => by
    have := Nat.mod_lt (s j) (by decide : 0 < 70)
    simp [show i ≠ s j % 70 by omega]

private lemma support_lt_70_hd_body (p r : ℕ) {i : ℕ} (hi : 70 ≤ i) :
    (∑ j : Fin p, if i = (r + j.val * (70 / p)) % 70 then (1 : ℤ) else 0) -
    (if i = (p * r) % 70 then 1 else 0) = 0 := by
  have h1 : (∑ j : Fin p, if i = (r + j.val * (70 / p)) % 70 then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have := Nat.mod_lt (r + j.val * (70 / p)) (by decide : 0 < 70)
      simp [show i ≠ (r + j.val * (70 / p)) % 70 by omega]
  have h2 : (if i = (p * r) % 70 then (1 : ℤ) else 0) = 0 := by
    have := Nat.mod_lt (p * r) (by decide : 0 < 70)
    simp [show i ≠ (p * r) % 70 by omega]
  rw [h1, h2, sub_zero]

private lemma support_lt_70_hd_tail (p : ℕ) (hp : p.Prime) (hpm : p ∣ 70) {i : ℕ} (hi : 70 ≤ i) :
    (∑ j : Fin p, if 1 ≤ j.val ∧ i = j.val * (70 / p) then (1 : ℤ) else 0) = 0 :=
  Finset.sum_eq_zero fun j _ => by
    have hq : p * (70 / p) = 70 := Nat.mul_div_cancel' hpm
    have hqp : 0 < 70 / p := Nat.div_pos (Nat.le_of_dvd (by decide) hpm) hp.pos
    have hlt : j.val * (70 / p) < 70 := by
      have h := Nat.mul_lt_mul_of_pos_right j.isLt hqp; omega
    simp [show i ≠ j.val * (70 / p) by omega]

private lemma support_lt_70_rel (g : RelGen 70) {i : ℕ} (hi : 70 ≤ i) : relVecZ 70 g i = 0 := by
  cases g with
  | refl x hx1 hx2 =>
      simp only [relVecZ]; simp [show i ≠ x by omega, show i ≠ 70 - x by omega]
  | hd p r hp hpm _ _ =>
      simp only [relVecZ]
      rw [support_lt_70_hd_body p r hi, support_lt_70_hd_tail p hp hpm hi, sub_zero]
  | hdNoTail p r hp hpm _ _ =>
      simp only [relVecZ]; rw [support_lt_70_hd_body p r hi]
      split_ifs
      · simp
      · rw [support_lt_70_hd_tail p hp hpm hi, sub_zero]

/--
**Proved:**
Verifies entrywise for all `i : ℕ` that `(2 : ℤ) • charVecModZ 70 a70 = rhs16_70`, expressing
`2 · a₇₀` as an exact 16-term `ℤ`-linear combination of `H4_70`, `HD`, and `R` generators.

**Intuition:**
Exhibits an explicit integer certificate showing that `2 · a₇₀` becomes trivial once `H4_70` is
adjoined to the Stickelberger and Hasse–Davenport relations.
-/
@[unconditional]
theorem two_a70_eq_rhs16_70 : (2 : ℤ) • charVecModZ 70 a70 = rhs16_70 := by
  have hfin : (List.range 70).all (fun i => ((2 : ℤ) • charVecModZ 70 a70) i == rhs16_70 i) = true := by
    decide
  funext i
  by_cases hi : i < 70
  · exact beq_iff_eq.mp ((List.all_eq_true.mp hfin) i (List.mem_range.mpr hi))
  · have hge : 70 ≤ i := by omega
    simp [rhs16_70, support_lt_70_char _ hge, support_lt_70_rel _ hge]

/--
**Proved:**
Verifies entrywise for all `i : ℕ` that `(2 : ℤ) • charVecModZ 70 a70 = rhs17nt_70`, replacing
`2 · HD(2, 26)` by `2 · HD_notail(2, 26) - R(35)`.

**Intuition:**
Confirms the exact `2 · a₇₀` relation holds under the no-tail Hasse–Davenport convention as
well, isolating the single reflection term `R(35)` that absorbs the `p = 2` tail.
-/
@[unconditional]
theorem two_a70_eq_rhs17nt_70 : (2 : ℤ) • charVecModZ 70 a70 = rhs17nt_70 := by
  rw [two_a70_eq_rhs16_70]
  unfold rhs16_70 rhs17nt_70
  have h5 : ∀ r (hr1 : 1 ≤ r) (hr2 : r < 70 / 5),
      relVecZ 70 (.hd 5 r (by decide) (by decide) hr1 hr2) =
      relVecZ 70 (.hdNoTail 5 r (by decide) (by decide) hr1 hr2) := fun _ _ _ =>
    funext fun _ => by simp [relVecZ]
  have h7 : ∀ r (hr1 : 1 ≤ r) (hr2 : r < 70 / 7),
      relVecZ 70 (.hd 7 r (by decide) (by decide) hr1 hr2) =
      relVecZ 70 (.hdNoTail 7 r (by decide) (by decide) hr1 hr2) := fun _ _ _ =>
    funext fun _ => by simp [relVecZ]
  rw [hd2_26_eq_notail_sub_refl35, h5 4 _ _, h5 6 _ _, h5 12 _ _, h7 2 _ _, h7 6 _ _]
  abel

/--
**Proved:**
Shows that `((2 : ℤ) • charVecModZ 70 a70) 35 ≠ (rhs16_70 - charVecModZ 70 H4_70) 35`.

**Intuition:**
Serves as a negative control confirming that altering the coefficient of `H4_70` from `+2` to
`+1` breaks the exact 16-term identity at residue `35`.
-/
@[unconditional]
theorem rhs16_70_perturb_coeff_fails :
    ((2 : ℤ) • charVecModZ 70 a70) 35 ≠ (rhs16_70 - charVecModZ 70 H4_70) 35 := by
  have h1 : ((2 : ℤ) • charVecModZ 70 a70) 35 = 0 := by decide
  have h2 : rhs16_70 35 = 0 := by rw [← two_a70_eq_rhs16_70]; exact h1
  have h3 : charVecModZ 70 H4_70 35 = 1 := by decide
  simp only [Pi.sub_apply, h1, h2, h3]; omega

/-- `ℤ`-span of `R`, `HD`, `HD_notail` together with `k • H4_70` at `70 * k`. -/
def relWithH4SpanZ (k : ℕ) : Submodule ℤ (ℕ → ℤ) :=
  Submodule.span ℤ (Set.range (relVecZ (70 * k)) ∪ {charVecModZ (70 * k) (kH4_70 k)})

/-- `𝔽₂`-span of `R`, `HD`, `HD_notail` together with `f2Red (k • H4_70)` at `70 * k`. -/
def relWithH4SpanF2 (k : ℕ) : Submodule (ZMod 2) (ℕ → ZMod 2) :=
  Submodule.span (ZMod 2)
    (Set.range (relVecF2 (70 * k)) ∪ {f2Red (charVecModZ (70 * k) (kH4_70 k))})

def isNoTailGen {M : ℕ} : RelGen M → Prop
  | .hdNoTail _ _ _ _ _ _ => True
  | _ => False

def isTailedGen {M : ℕ} : RelGen M → Prop
  | .hd _ _ _ _ _ _ => True
  | _ => False

/-- `ℤ`-span of `R`, `HD`, and `k • H4_70` at `70 * k`. -/
def relHDSpanWithH4Z (k : ℕ) : Submodule ℤ (ℕ → ℤ) :=
  Submodule.span ℤ
    ({v | ∃ g : RelGen (70 * k), ¬ isNoTailGen g ∧ relVecZ (70 * k) g = v} ∪
     {charVecModZ (70 * k) (kH4_70 k)})

/-- `ℤ`-span of `R`, `HD_notail`, and `k • H4_70` at `70 * k`. -/
def relHDNoTailSpanWithH4Z (k : ℕ) : Submodule ℤ (ℕ → ℤ) :=
  Submodule.span ℤ
    ({v | ∃ g : RelGen (70 * k), ¬ isTailedGen g ∧ relVecZ (70 * k) g = v} ∪
     {charVecModZ (70 * k) (kH4_70 k)})

private lemma isNoTailGen_cast {M N : ℕ} (h : M = N) (g : RelGen M) :
    isNoTailGen (castRelGen h g) ↔ isNoTailGen g := by subst h; rfl

private lemma isTailedGen_cast {M N : ℕ} (h : M = N) (g : RelGen M) :
    isTailedGen (castRelGen h g) ↔ isTailedGen g := by subst h; rfl

/--
**Proved:**
For every `k : ℕ` with `1 ≤ k`, proves that `(2 : ℤ) • charVecModZ (70 * k) (ka70 k)` lies in
`relHDSpanWithH4Z k`, `relHDNoTailSpanWithH4Z k`, and `relWithH4SpanZ k`.

**Intuition:**
Pushing the single `M = 70` relation forward by `scaleVecZ k` produces a uniform `2`-torsion
relation for `k · a₇₀` at every level `70k` of the tower.
-/
@[unconditional]
theorem two_ka70_mem_spans_all_k {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDSpanWithH4Z k ∧
    (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDNoTailSpanWithH4Z k ∧
    (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relWithH4SpanZ k := by
  have hmul : k * 70 = 70 * k := by ring
  have hscale_char : ∀ {n} (s : Fin n → ℕ),
      scaleVecZ k (charVecModZ 70 s) = charVecModZ (70 * k) (fun j => k * s j) := fun s => by
    have := scaleVecZ_charVecModZ (M := 70) (k := k) hk s; rwa [hmul] at this
  have hscale_rel : ∀ (g : RelGen 70),
      ∃ g' : RelGen (70 * k),
        scaleVecZ k (relVecZ 70 g) = relVecZ (70 * k) g' ∧
        (isNoTailGen g' ↔ isNoTailGen g) ∧ (isTailedGen g' ↔ isTailedGen g) := fun g =>
    ⟨castRelGen hmul (scaleRelGen k hk g),
     by rw [relVecZ_castRelGen, scaleVecZ_relVecZ hk g],
     by rw [isNoTailGen_cast]; cases g <;> simp [scaleRelGen, isNoTailGen],
     by rw [isTailedGen_cast]; cases g <;> simp [scaleRelGen, isTailedGen]⟩
  have h16_mem : (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDSpanWithH4Z k := by
    rw [show (2 : ℤ) • charVecModZ (70 * k) (ka70 k) = scaleVecZ k rhs16_70 by
      rw [← two_a70_eq_rhs16_70, scaleVecZ_smul, hscale_char]; rfl]
    unfold rhs16_70
    have hs : ∀ g : RelGen 70, ¬ isNoTailGen g → scaleVecZ k (relVecZ 70 g) ∈ relHDSpanWithH4Z k :=
      fun g hg => by
        obtain ⟨g', heq, hnt, _⟩ := hscale_rel g
        rw [heq]; exact Submodule.subset_span (Or.inl ⟨g', by rwa [hnt], rfl⟩)
    have hh4 : scaleVecZ k (charVecModZ 70 H4_70) ∈ relHDSpanWithH4Z k := by
      rw [hscale_char]; exact Submodule.subset_span (Or.inr rfl)
    repeat (first | rw [scaleVecZ_add] | rw [scaleVecZ_sub] | rw [scaleVecZ_smul])
    repeat' (first
      | apply Submodule.sub_mem
      | apply Submodule.add_mem
      | apply Submodule.smul_mem
      | exact hh4
      | exact hs _ (by simp [isNoTailGen]))
  have h17_mem : (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDNoTailSpanWithH4Z k := by
    rw [show (2 : ℤ) • charVecModZ (70 * k) (ka70 k) = scaleVecZ k rhs17nt_70 by
      rw [← two_a70_eq_rhs17nt_70, scaleVecZ_smul, hscale_char]; rfl]
    unfold rhs17nt_70
    have hs : ∀ g : RelGen 70, ¬ isTailedGen g → scaleVecZ k (relVecZ 70 g) ∈ relHDNoTailSpanWithH4Z k :=
      fun g hg => by
        obtain ⟨g', heq, _, ht⟩ := hscale_rel g
        rw [heq]; exact Submodule.subset_span (Or.inl ⟨g', by rwa [ht], rfl⟩)
    have hh4 : scaleVecZ k (charVecModZ 70 H4_70) ∈ relHDNoTailSpanWithH4Z k := by
      rw [hscale_char]; exact Submodule.subset_span (Or.inr rfl)
    repeat (first | rw [scaleVecZ_add] | rw [scaleVecZ_sub] | rw [scaleVecZ_smul])
    repeat' (first
      | apply Submodule.sub_mem
      | apply Submodule.add_mem
      | apply Submodule.smul_mem
      | exact hh4
      | exact hs _ (by simp [isTailedGen]))
  have hfull : relHDSpanWithH4Z k ≤ relWithH4SpanZ k :=
    Submodule.span_mono fun _ hv => hv.elim (fun ⟨g, _, h⟩ => Or.inl ⟨g, h⟩) Or.inr
  exact ⟨h16_mem, h17_mem, hfull h16_mem⟩

/--
**Proved:**
Proves at `M = 70` that `pairF2 70 (w737Vec 70 1 10) (f2Red (charVecModZ 70 H4_70)) = 0` and
`pairF2 70 (w737Vec 70 1 10) (f2Red (charVecModZ 70 a70)) = 1`.

**Intuition:**
Checks directly that the mod-`2` obstruction functional kills the adjoined `H4_70` generator
while detecting `a₇₀`.
-/
@[unconditional]
theorem w737_70_control_H4_vs_a70 :
    pairF2 70 (w737Vec 70 1 10) (f2Red (charVecModZ 70 H4_70)) = 0 ∧
    pairF2 70 (w737Vec 70 1 10) (f2Red (charVecModZ 70 a70)) = 1 := by
  have hH4 : ∀ j : Fin 4, 1 ≤ H4_70 j % 70 ∧ H4_70 j % 70 < 70 := fun j => by fin_cases j <;> decide
  have ha : ∀ j : Fin 6, 1 ≤ a70 j % 70 ∧ a70 j % 70 < 70 := fun j => by fin_cases j <;> decide
  rw [pairF2_charVecMod _ _ _ hH4, pairF2_charVecMod _ _ _ ha]
  decide

private lemma w737_pair_kH4_70_eq_zero {k a3 a7 B : ℕ}
    (hk : 1 ≤ k) (hM : 70 * k = 3 ^ a3 * 7 ^ a7 * B) (hB : Nat.Coprime B 21) :
    pairF2 (70 * k) (w737Vec (70 * k) a7 B) (f2Red (charVecModZ (70 * k) (kH4_70 k))) = 0 := by
  have hnz : ∀ j : Fin 4, 1 ≤ kH4_70 k j % (70 * k) ∧ kH4_70 k j % (70 * k) < 70 * k := fun j => by
    unfold kH4_70
    have hlt : H4_70 j < 70 := by fin_cases j <;> decide
    have hpos : 1 ≤ H4_70 j := by fin_cases j <;> decide
    rw [show 70 * k = k * 70 by ring, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hlt]
    exact ⟨Nat.mul_pos hk hpos, Nat.mul_lt_mul_of_pos_left hlt hk⟩
  rw [pairF2_charVecMod _ _ _ hnz]
  have hnd : ∀ p : ℕ, Nat.Coprime p 3 → Nat.Coprime p 7 → ¬ p ∣ 1 → ¬ p ∣ 3 ^ a3 * 7 ^ a7 :=
    fun p h3 h7 h1 hd => h1 (((h3.pow_right a3).mul_right (h7.pow_right a7)).gcd_eq_one ▸
      Nat.dvd_gcd (dvd_refl p) hd)
  refine Finset.sum_eq_zero fun j _ => ?_
  have hnot : ¬ inW737 (70 * k) a7 B (kH4_70 k j % (70 * k)) := by
    rw [inW737_iff_ordMod hM hB (hnz j).1 (hnz j).2]
    have hord : ordMod (70 * k) (kH4_70 k j % (70 * k)) = ordMod 70 (H4_70 j) := by
      unfold ordMod kH4_70
      rw [Nat.mod_mod, show 70 * k = k * 70 by ring, Nat.mul_mod_mul_left,
          Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hk]
    rw [hord]; fin_cases j
    · intro ⟨_, hd⟩; exact hnd 2 (by decide) (by decide) (by decide)
        ((by decide : 2 ∣ ordMod 70 (H4_70 0)).trans hd)
    · intro ⟨hd, _⟩; exact (by decide : ¬ 7 ∣ ordMod 70 (H4_70 1)) hd
    · intro ⟨_, hd⟩; exact hnd 5 (by decide) (by decide) (by decide)
        ((by decide : 5 ∣ ordMod 70 (H4_70 2)).trans hd)
    · intro ⟨_, hd⟩; exact hnd 5 (by decide) (by decide) (by decide)
        ((by decide : 5 ∣ ordMod 70 (H4_70 3)).trans hd)
  simp [w737Vec, hnot]

/--
**Proved:**
For every `k : ℕ` with `1 ≤ k`, proves that `(2 : ℤ) • charVecModZ (70 * k) (ka70 k)` lies in
both `relHDSpanWithH4Z k` and `relHDNoTailSpanWithH4Z k`, while `k · a₇₀` itself lies outside
`relWithH4SpanF2 k`, `relWithH4SpanZ k`, `relSpanF2 (70 * k)`, and `relSpanZ (70 * k)`.

**Intuition:**
Establishes exact order-`2` torsion for `k · a₇₀` across the entire infinite `M = 70k` tower:
twice the class vanishes in the relation-plus-`k • H4_70` lattice, yet the class itself is
blocked mod `2` by `W_{70k}^{(7, {3, 7})}`.
-/
@[unconditional]
theorem ka70_exact_order2_torsion_tower {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDSpanWithH4Z k ∧
    (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDNoTailSpanWithH4Z k ∧
    f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relWithH4SpanF2 k ∧
    charVecModZ (70 * k) (ka70 k) ∉ relWithH4SpanZ k ∧
    f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relSpanF2 (70 * k) ∧
    charVecModZ (70 * k) (ka70 k) ∉ relSpanZ (70 * k) := by
  obtain ⟨h16, h17, _⟩ := two_ka70_mem_spans_all_k hk
  obtain ⟨a3, a7, B, hM, ha7, hB⟩ := exists_factor_3_7 (M := 70 * k) (by omega) (by omega)
  have : Fact (1 < 70 * k) := ⟨by omega⟩
  have hv1 : ((1 : (ZMod (70 * k))ˣ) : ZMod (70 * k)).val = 1 := by simp [ZMod.val_one]
  have hvan : ∀ v ∈ relWithH4SpanF2 k, pairF2 (70 * k) (w737Vec (70 * k) a7 B) v = 0 := fun v hv =>
    Submodule.span_induction
      (by rintro _ (⟨g, rfl⟩ | rfl)
          · exact w737_vanishes_on_relGen hM ha7 hB g
          · exact w737_pair_kH4_70_eq_zero hk hM hB)
      (by unfold pairF2; simp)
      (fun _ _ _ _ hx hy => by rw [pairF2_add, hx, hy, add_zero])
      (fun _ _ _ hx => by rw [pairF2_smul, hx, mul_zero]) hv
  have hnz : ∀ j : Fin 6, 1 ≤ ka70 k j % (70 * k) ∧ ka70 k j % (70 * k) < 70 * k := fun j => by
    unfold ka70
    have hlt : a70 j < 70 := by fin_cases j <;> decide
    have hpos : 1 ≤ a70 j := by fin_cases j <;> decide
    rw [show 70 * k = k * 70 by ring, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hlt]
    exact ⟨Nat.mul_pos hk hpos, Nat.mul_lt_mul_of_pos_left hlt hk⟩
  have hpair : pairF2 (70 * k) (w737Vec (70 * k) a7 B) (f2Red (charVecModZ (70 * k) (ka70 k))) = 1 := by
    rw [pairF2_charVecMod _ _ _ hnz]
    have h1 := w737_pair_u_ka70 (1 : (ZMod (70 * k))ˣ) hk hM ha7 hB
    simpa [hv1, ZMod.val_one, one_mul] using h1
  have hnotF2 : f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relWithH4SpanF2 k := fun hm =>
    (by decide : (1 : ZMod 2) ≠ 0) (hpair ▸ hvan _ hm)
  have hred : ∀ v ∈ relWithH4SpanZ k, f2Red v ∈ relWithH4SpanF2 k := fun v hv =>
    Submodule.span_induction
      (by rintro _ (⟨g, rfl⟩ | rfl)
          · exact Submodule.subset_span (Or.inl ⟨g, rfl⟩)
          · exact Submodule.subset_span (Or.inr rfl))
      (by rw [show f2Red 0 = 0 from funext fun _ => by simp [f2Red]]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy => by
        rw [show f2Red (x + y) = f2Red x + f2Red y from funext fun _ => by simp [f2Red]]
        exact Submodule.add_mem _ hx hy)
      (fun c x _ hx => by
        rw [show f2Red (c • x) = (c : ZMod 2) • f2Red x from funext fun _ => by simp [f2Red]]
        exact Submodule.smul_mem _ _ hx) hv
  have hu1 := u_ka70_not_in_relSpanF2_and_relSpanZ hk (1 : (ZMod (70 * k))ˣ)
  have hsc : scaleMod (70 * k) 1 (ka70 k) = ka70 k := funext fun j => by
    unfold scaleMod; rw [one_mul, Nat.mod_eq_of_lt (by
      unfold ka70; have hj : a70 j < 70 := by fin_cases j <;> decide
      have hmul : k * a70 j < k * 70 := Nat.mul_lt_mul_of_pos_left hj hk
      linarith)]
  rw [hv1, hsc] at hu1
  exact ⟨h16, h17, hnotF2, fun hz => hnotF2 (hred _ hz), hu1.1, hu1.2⟩

/-! ## Part 3 — New `M = 110` Order-2 Torsion Discovery & Exact Stabilizer -/

/-- The two `M = 110` order-2 torsion orbit representatives (`|orb| = 40` and `|orb| = 8`). -/
def orbA110 : Fin 6 → ℕ := ![1, 24, 62, 71, 81, 91]
def orbB110 : Fin 6 → ℕ := ![1, 31, 55, 71, 81, 91]

/-- Explicit 12-element mod-`2` obstruction support `w_{110}^*` and its exact stabilizer. -/
def w110List : List ℕ := [12, 23, 32, 39, 43, 49, 61, 67, 71, 78, 87, 98]
def w110StabList : List ℕ := [1, 21, 89, 109]
def w110Supp : Finset ℕ := {12, 23, 32, 39, 43, 49, 61, 67, 71, 78, 87, 98}
def w110Stab : Finset ℕ := {1, 21, 89, 109}

/-- `ZMod 2` indicator vector of `w110Supp`. -/
def w110Vec (i : ℕ) : ZMod 2 := if i ∈ w110Supp then 1 else 0

private lemma mem_w110Supp_iff (x : ℕ) : x ∈ w110Supp ↔ x ∈ w110List := by
  simp [w110Supp, w110List]

private lemma mem_w110Stab_iff (x : ℕ) : x ∈ w110Stab ↔ x ∈ w110StabList := by
  simp [w110Stab, w110StabList]

private def inW110B (x : ℕ) : Bool := w110List.contains x

private lemma inW110B_iff (x : ℕ) : inW110B x = true ↔ x ∈ w110Supp := by
  rw [inW110B, List.contains_iff_mem, mem_w110Supp_iff]

/--
**Proved:**
Verifies that both `orbA110 := ![1, 24, 62, 71, 81, 91]` and
`orbB110 := ![1, 31, 55, 71, 81, 91]` satisfy `isHodge 110 3`, `pairFree 110`, and
`tripleFree 110`.

**Intuition:**
Confirms that both candidate `M = 110` torsion orbit representatives are genuine primitive
Hodge `(3, 3)` tuples without zero-sum pairs or triples.
-/
@[unconditional]
theorem orbA110_orbB110_valid :
    (isHodge 110 3 orbA110 ∧ pairFree 110 orbA110 ∧ tripleFree 110 orbA110) ∧
    (isHodge 110 3 orbB110 ∧ pairFree 110 orbB110 ∧ tripleFree 110 orbB110) :=
  ⟨⟨(isHodgeBool_eq_true_iff 110 3 orbA110).mp (by decide),
    (pairFreeBool_eq_true_iff 110 orbA110).mp (by decide),
    (tripleFreeBool_eq_true_iff 110 orbA110).mp (by decide)⟩,
   ⟨(isHodgeBool_eq_true_iff 110 3 orbB110).mp (by decide),
    (pairFreeBool_eq_true_iff 110 orbB110).mp (by decide),
    (tripleFreeBool_eq_true_iff 110 orbB110).mp (by decide)⟩⟩

/--
**Proved:**
Proves `w110Supp.card = 12`, `w110Stab.card = 4`, that a unit residue `u < 110` coprime to
`110` stabilizes `w110Supp` under multiplication mod `110` if and only if `u ∈ w110Stab`, and
exhibits the negative control `u = 3` (`3 * 12 = 36 ∉ w110Supp`).

**Intuition:**
Contrasts the `M = 110` obstruction support against the fully Galois-invariant `W_{70k}`
support: `w110Supp` is invariant only under the proper order-`4` subgroup `{1, 21, 89, 109}`
of `(ZMod 110)ˣ`.
-/
@[unconditional]
theorem w110Supp_exact_stabilizer :
    w110Supp.card = 12 ∧ w110Stab.card = 4 ∧
    (∀ u : ℕ, u < 110 → Nat.Coprime u 110 →
      ((∀ x ∈ w110Supp, (u * x) % 110 ∈ w110Supp) ↔ u ∈ w110Stab)) ∧
    (Nat.Coprime 3 110 ∧ 12 ∈ w110Supp ∧ (3 * 12) % 110 ∉ w110Supp) := by
  have hcheck : (List.range 110).all (fun u =>
      if Nat.gcd u 110 == 1 then
        (w110List.all fun x => inW110B ((u * x) % 110)) == w110StabList.contains u
      else true) = true := by decide
  refine ⟨by decide, by decide, fun u hu hc => ?_, by decide⟩
  have h := (List.all_eq_true.mp hcheck) u (List.mem_range.mpr hu)
  simp only [Nat.Coprime] at hc
  simp only [hc, beq_self_eq_true, ite_true, beq_iff_eq] at h
  have hall : (∀ x ∈ w110Supp, (u * x) % 110 ∈ w110Supp) ↔
      (w110List.all fun x => inW110B ((u * x) % 110)) = true := by
    simp [List.all_eq_true, mem_w110Supp_iff, inW110B_iff]
  rw [hall, h, List.contains_iff_mem, mem_w110Stab_iff]

/--
**Proved:**
Verifies that `w110Vec` pairs to `1 : ZMod 2` on `u · orbA110` and `u · orbB110` for every unit
`u : (ZMod 110)ˣ`, as well as on the unscaled representatives `orbA110` and `orbB110`.

**Intuition:**
Even though `w110Supp` itself is not invariant under all of `(ZMod 110)ˣ`, its mod-`2` pairing
remains `1` across every Galois conjugate of both `M = 110` orbits.
-/
@[unconditional]
theorem w110Vec_pair_all_conjugates :
    (∀ u : (ZMod 110)ˣ,
      (∑ j : Fin 6, w110Vec (((u : ZMod 110).val * orbA110 j) % 110)) = 1 ∧
      (∑ j : Fin 6, w110Vec (((u : ZMod 110).val * orbB110 j) % 110)) = 1) ∧
    ((∑ j : Fin 6, w110Vec (orbA110 j)) = 1 ∧ (∑ j : Fin 6, w110Vec (orbB110 j)) = 1) := by
  have hcheck : (List.range 110).all (fun u =>
      if Nat.gcd u 110 == 1 then
        ((List.finRange 6).foldl (fun acc j => acc + (if inW110B ((u * orbA110 j) % 110) then 1 else 0)) 0 % 2 == 1) &&
        ((List.finRange 6).foldl (fun acc j => acc + (if inW110B ((u * orbB110 j) % 110) then 1 else 0)) 0 % 2 == 1)
      else true) = true := by decide
  have hcast : ∀ (u : ℕ) (s : Fin 6 → ℕ),
      (∑ j : Fin 6, w110Vec ((u * s j) % 110)) =
      (((∑ j : Fin 6, if inW110B ((u * s j) % 110) then 1 else 0) : ℕ) : ZMod 2) :=
    fun u s => by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => by
        unfold w110Vec; simp only [← inW110B_iff]; cases inW110B ((u * s j) % 110) <;> simp
  have h1 : ∀ n : ℕ, n % 2 = 1 → (n : ZMod 2) = 1 := fun n hn => by
    have := ZMod.natCast_mod n 2; rw [← this, hn]; rfl
  refine ⟨fun u => ?_, ?_, ?_⟩
  · have h := (List.all_eq_true.mp hcheck) (u : ZMod 110).val (List.mem_range.mpr (ZMod.val_lt _))
    have hc : Nat.gcd (u : ZMod 110).val 110 = 1 := zmod_unit_coprime (by decide) u
    simp only [hc, beq_self_eq_true, ite_true, Bool.and_eq_true, beq_iff_eq, foldl_add_finRange'] at h
    exact ⟨by rw [hcast]; exact h1 _ h.1, by rw [hcast]; exact h1 _ h.2⟩
  · have : (∑ j : Fin 6, w110Vec (orbA110 j)) =
        (((∑ j : Fin 6, if inW110B (orbA110 j) then 1 else 0) : ℕ) : ZMod 2) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun j _ => by
        unfold w110Vec; simp only [← inW110B_iff]; cases inW110B (orbA110 j) <;> simp
    rw [this]; exact h1 _ (by decide)
  · have : (∑ j : Fin 6, w110Vec (orbB110 j)) =
        (((∑ j : Fin 6, if inW110B (orbB110 j) then 1 else 0) : ℕ) : ZMod 2) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun j _ => by
        unfold w110Vec; simp only [← inW110B_iff]; cases inW110B (orbB110 j) <;> simp
    rw [this]; exact h1 _ (by decide)

private lemma sum_ico_ind' (M : ℕ) (w : ℕ → ZMod 2) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a < M) :
    (∑ i ∈ Finset.Ico 1 M, w i * (if i = a then (1 : ZMod 2) else 0)) = w a := by
  rw [Finset.sum_eq_single a (fun _ _ h => by simp [h])
      (fun h => (h (Finset.mem_Ico.mpr ⟨ha1, ha2⟩)).elim)]; simp

private lemma w110_pair_hd_nat (p r : ℕ) (hp : p.Prime) (hpm : p ∣ 110)
    (hr1 : 1 ≤ r) (hr2 : r < 110 / p) (withTail : Bool) :
    pairF2 110 w110Vec (f2Red (fun i =>
      (∑ j : Fin p, if i = (r + j.val * (110 / p)) % 110 then (1 : ℤ) else 0) -
      (if i = (p * r) % 110 then 1 else 0) -
      (if withTail then ∑ j : Fin p, if 1 ≤ j.val ∧ i = j.val * (110 / p) then (1 : ℤ) else 0 else 0))) =
    (((∑ j : Fin p, if inW110B ((r + j.val * (110 / p)) % 110) then 1 else 0) +
      (if inW110B ((p * r) % 110) then 1 else 0) +
      (if withTail then ∑ j : Fin p, if 1 ≤ j.val && inW110B (j.val * (110 / p)) then 1 else 0 else 0) : ℕ) : ZMod 2) := by
  set q := 110 / p; have hq : p * q = 110 := Nat.mul_div_cancel' hpm
  have hcos_b : ∀ j : Fin p, 1 ≤ (r + j.val * q) % 110 ∧ (r + j.val * q) % 110 < 110 := fun j =>
    ⟨by by_contra h0
        have hqr : q ∣ r := (Nat.dvd_add_left (dvd_mul_left q j.val)).mp
          ((dvd_mul_left q p).trans (hq ▸ Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos h0)))
        exact (not_le_of_gt hr2) (Nat.le_of_dvd (by omega) hqr), Nat.mod_lt _ (by decide)⟩
  have hpr_lt : p * r < 110 := hq ▸ Nat.mul_lt_mul_of_pos_left hr2 hp.pos
  have htail_b : ∀ j : Fin p, 1 ≤ j.val → 1 ≤ j.val * q ∧ j.val * q < 110 := fun j hj1 =>
    ⟨Nat.mul_pos (by omega) (by omega), hq ▸ Nat.mul_lt_mul_of_pos_right j.isLt (by omega)⟩
  have hind : ∀ a : ℕ, 1 ≤ a → a < 110 →
      (∑ i ∈ Finset.Ico 1 110, w110Vec i * ((if i = a then (1 : ℤ) else 0 : ℤ) : ZMod 2)) = w110Vec a :=
    fun a ha1 ha2 => by
      rw [show (∑ i ∈ Finset.Ico 1 110, w110Vec i * ((if i = a then (1 : ℤ) else 0 : ℤ) : ZMod 2)) =
          ∑ i ∈ Finset.Ico 1 110, w110Vec i * (if i = a then 1 else 0) from
        Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp]
      exact sum_ico_ind' 110 w110Vec ha1 ha2
  unfold pairF2 f2Red
  simp_rw [Int.cast_sub, Int.cast_sum, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs1 : (∑ j : Fin p, ∑ i ∈ Finset.Ico 1 110,
      w110Vec i * ((if i = (r + j.val * q) % 110 then (1 : ℤ) else 0 : ℤ) : ZMod 2)) =
      ∑ j : Fin p, w110Vec ((r + j.val * q) % 110) :=
    Finset.sum_congr rfl fun j _ => hind _ (hcos_b j).1 (hcos_b j).2
  have hs2 : (∑ i ∈ Finset.Ico 1 110,
      w110Vec i * ((if i = (p * r) % 110 then (1 : ℤ) else 0 : ℤ) : ZMod 2)) =
      w110Vec ((p * r) % 110) :=
    hind _ (by rw [Nat.mod_eq_of_lt hpr_lt]; exact Nat.mul_pos hp.pos (by omega)) (Nat.mod_lt _ (by decide))
  have hs3 : (∑ i ∈ Finset.Ico 1 110, w110Vec i *
      (((if withTail then ∑ j : Fin p, if 1 ≤ j.val ∧ i = j.val * q then (1 : ℤ) else 0 else 0) : ℤ) : ZMod 2)) =
      if withTail then ∑ j : Fin p, (if 1 ≤ j.val then w110Vec (j.val * q) else 0) else 0 := by
    cases withTail
    · simp
    · simp only [ite_true, Int.cast_sum, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj1 : 1 ≤ j.val
      · simp only [hj1, true_and, ite_true]; exact hind _ (htail_b j hj1).1 (htail_b j hj1).2
      · simp [hj1]
  rw [hs1, hs2, hs3]
  simp only [sub_eq_add_neg, CharTwo.neg_eq, Nat.cast_add, Nat.cast_sum]
  have hw : ∀ x, w110Vec x = ((if inW110B x then 1 else 0 : ℕ) : ZMod 2) := fun x => by
    unfold w110Vec; simp only [← inW110B_iff]; cases inW110B x <;> simp
  have hs1' : (∑ j : Fin p, w110Vec ((r + j.val * q) % 110)) =
      ∑ j : Fin p, ((if inW110B ((r + j.val * q) % 110) then 1 else 0 : ℕ) : ZMod 2) :=
    Finset.sum_congr rfl fun _ _ => hw _
  have hs3' : (if withTail then ∑ j : Fin p, (if 1 ≤ j.val then w110Vec (j.val * q) else 0) else 0) =
      if withTail then ∑ j : Fin p, ((if 1 ≤ j.val && inW110B (j.val * q) then 1 else 0 : ℕ) : ZMod 2) else 0 := by
    cases withTail
    · simp
    · simp only [ite_true]
      exact Finset.sum_congr rfl fun j _ => by
        by_cases hj1 : 1 ≤ j.val
        · simp [hj1, hw]
        · simp [hj1]
  rw [hs1', hw ((p * r) % 110), hs3']
  cases withTail <;> simp

private lemma prime_dvd_110_cases {p : ℕ} (hp : p.Prime) (hd : p ∣ 110) :
    p = 2 ∨ p = 5 ∨ p = 11 := by
  have hd' : p ∣ 2 * (5 * 11) := by simpa using hd
  rcases hp.dvd_mul.mp hd' with h2 | h511
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2)
  · rcases hp.dvd_mul.mp h511 with h5 | h11
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h11))

private lemma w110_vanishes_hd_case (p r : ℕ) (hp : p.Prime) (hpm : p ∣ 110)
    (hr1 : 1 ≤ r) (hr2 : r < 110 / p) (withTail : Bool)
    (hbool : (p = 2 ∧ withTail = true) ∨ (p = 2 ∧ withTail = false) ∨
             (p = 5 ∧ withTail = true) ∨ (p = 11 ∧ withTail = true)) :
    pairF2 110 w110Vec (f2Red (fun i =>
      (∑ j : Fin p, if i = (r + j.val * (110 / p)) % 110 then (1 : ℤ) else 0) -
      (if i = (p * r) % 110 then 1 else 0) -
      (if withTail then ∑ j : Fin p, if 1 ≤ j.val ∧ i = j.val * (110 / p) then (1 : ℤ) else 0 else 0))) = 0 := by
  rw [w110_pair_hd_nat p r hp hpm hr1 hr2 withTail]
  have hz : ∀ n : ℕ, n % 2 = 0 → (n : ZMod 2) = 0 := fun n hn =>
    (ZMod.natCast_eq_zero_iff n 2).mpr (Nat.dvd_of_mod_eq_zero hn)
  apply hz
  rcases hbool with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hc : (List.range 55).all (fun r =>
        if 1 ≤ r then
          ((List.finRange 2).foldl (fun a j => a + if inW110B ((r + j.val * 55) % 110) then 1 else 0) 0 +
           (if inW110B ((2 * r) % 110) then 1 else 0) +
           (List.finRange 2).foldl (fun a j => a + if 1 ≤ j.val && inW110B (j.val * 55) then 1 else 0) 0) % 2 == 0
        else true) = true := by decide
    have hr := (List.all_eq_true.mp hc) r (List.mem_range.mpr (by omega))
    simp only [hr1, ite_true, beq_iff_eq, foldl_add_finRange'] at hr
    simpa [show (110 : ℕ) / 2 = 55 by decide] using hr
  · have hc : (List.range 55).all (fun r =>
        if 1 ≤ r then
          ((List.finRange 2).foldl (fun a j => a + if inW110B ((r + j.val * 55) % 110) then 1 else 0) 0 +
           (if inW110B ((2 * r) % 110) then 1 else 0)) % 2 == 0
        else true) = true := by decide
    have hr := (List.all_eq_true.mp hc) r (List.mem_range.mpr (by omega))
    simp only [hr1, ite_true, beq_iff_eq, foldl_add_finRange'] at hr
    simpa [show (110 : ℕ) / 2 = 55 by decide] using hr
  · have hc : (List.range 22).all (fun r =>
        if 1 ≤ r then
          ((List.finRange 5).foldl (fun a j => a + if inW110B ((r + j.val * 22) % 110) then 1 else 0) 0 +
           (if inW110B ((5 * r) % 110) then 1 else 0) +
           (List.finRange 5).foldl (fun a j => a + if 1 ≤ j.val && inW110B (j.val * 22) then 1 else 0) 0) % 2 == 0
        else true) = true := by decide
    have hr := (List.all_eq_true.mp hc) r (List.mem_range.mpr (by omega))
    simp only [hr1, ite_true, beq_iff_eq, foldl_add_finRange'] at hr
    simpa [show (110 : ℕ) / 5 = 22 by decide] using hr
  · have hc : (List.range 10).all (fun r =>
        if 1 ≤ r then
          ((List.finRange 11).foldl (fun a j => a + if inW110B ((r + j.val * 10) % 110) then 1 else 0) 0 +
           (if inW110B ((11 * r) % 110) then 1 else 0) +
           (List.finRange 11).foldl (fun a j => a + if 1 ≤ j.val && inW110B (j.val * 10) then 1 else 0) 0) % 2 == 0
        else true) = true := by decide
    have hr := (List.all_eq_true.mp hc) r (List.mem_range.mpr (by omega))
    simp only [hr1, ite_true, beq_iff_eq, foldl_add_finRange'] at hr
    simpa [show (110 : ℕ) / 11 = 10 by decide] using hr

/--
**Proved:**
For every relation generator `g : RelGen 110` (covering all `R`, `HD`, and `HD_notail`
generators at `M = 110`), proves `pairF2 110 w110Vec (relVecF2 110 g) = 0`.

**Intuition:**
Establishes that `w110Vec` defines a genuine linear functional vanishing mod `2` on the entire
relation space at `M = 110`.
-/
@[unconditional]
theorem w110Vec_vanishes_on_relGen (g : RelGen 110) :
    pairF2 110 w110Vec (relVecF2 110 g) = 0 := by
  cases g with
  | refl x hx1 hx2 =>
      have hrefl : (List.range 56).all (fun x =>
          if 1 ≤ x then ((if inW110B x then 1 else 0) + (if inW110B (110 - x) then 1 else 0)) % 2 == 0
          else true) = true := by decide
      have h := (List.all_eq_true.mp hrefl) x (List.mem_range.mpr (by omega))
      simp only [hx1, ite_true, beq_iff_eq] at h
      unfold relVecF2 f2Red relVecZ
      rw [show (fun i => (((if i = x then (1 : ℤ) else 0) + (if i = 110 - x then 1 else 0) : ℤ) : ZMod 2)) =
          (fun i => if i = x then 1 else 0) + (fun i => if i = 110 - x then 1 else 0) from
        funext fun _ => by simp only [Pi.add_apply, Int.cast_add]; split_ifs <;> simp, pairF2_add]
      unfold pairF2
      rw [sum_ico_ind' 110 w110Vec hx1 (by omega), sum_ico_ind' 110 w110Vec (by omega) (by omega)]
      have hc : w110Vec x + w110Vec (110 - x) =
          (((if inW110B x then 1 else 0) + (if inW110B (110 - x) then 1 else 0) : ℕ) : ZMod 2) := by
        unfold w110Vec; simp only [← inW110B_iff]
        cases inW110B x <;> cases inW110B (110 - x) <;> decide
      rw [hc]; exact (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero h)
  | hd p r hp hpm hr1 hr2 =>
      rcases prime_dvd_110_cases hp hpm with rfl | rfl | rfl
      · simpa [relVecF2, relVecZ] using w110_vanishes_hd_case 2 r hp hpm hr1 hr2 true (Or.inl ⟨rfl, rfl⟩)
      · simpa [relVecF2, relVecZ] using w110_vanishes_hd_case 5 r hp hpm hr1 hr2 true (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · simpa [relVecF2, relVecZ] using w110_vanishes_hd_case 11 r hp hpm hr1 hr2 true (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  | hdNoTail p r hp hpm hr1 hr2 =>
      rcases prime_dvd_110_cases hp hpm with rfl | rfl | rfl
      · simpa [relVecF2, relVecZ] using w110_vanishes_hd_case 2 r hp hpm hr1 hr2 false (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · simpa [relVecF2, relVecZ] using w110_vanishes_hd_case 5 r hp hpm hr1 hr2 true (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · simpa [relVecF2, relVecZ] using w110_vanishes_hd_case 11 r hp hpm hr1 hr2 true (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

/--
**Proved:**
For every unit `u : (ZMod 110)ˣ`, proves that both `u · orbA110` and `u · orbB110` lie outside
both `relSpanF2 110` and `relSpanZ 110`.

**Intuition:**
Because `w110Vec` annihilates every relation generator mod `2` yet evaluates to `1` on every
Galois conjugate of `orbA110` and `orbB110`, neither orbit lies in the relation span over
`𝔽₂` or `ℤ`.
-/
@[unconditional]
theorem u_orbA110_u_orbB110_not_in_relSpan (u : (ZMod 110)ˣ) :
    (f2Red (charVecModZ 110 (scaleMod 110 (u : ZMod 110).val orbA110)) ∉ relSpanF2 110 ∧
     charVecModZ 110 (scaleMod 110 (u : ZMod 110).val orbA110) ∉ relSpanZ 110) ∧
    (f2Red (charVecModZ 110 (scaleMod 110 (u : ZMod 110).val orbB110)) ∉ relSpanF2 110 ∧
     charVecModZ 110 (scaleMod 110 (u : ZMod 110).val orbB110) ∉ relSpanZ 110) := by
  have hvan : ∀ v ∈ relSpanF2 110, pairF2 110 w110Vec v = 0 := fun v hv =>
    Submodule.span_induction (by rintro _ ⟨g, rfl⟩; exact w110Vec_vanishes_on_relGen g)
      (by unfold pairF2; simp)
      (fun _ _ _ _ hx hy => by rw [pairF2_add, hx, hy, add_zero])
      (fun _ _ _ hx => by rw [pairF2_smul, hx, mul_zero]) hv
  have hred : ∀ v ∈ relSpanZ 110, f2Red v ∈ relSpanF2 110 := fun v hv =>
    Submodule.span_induction (by rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨g, rfl⟩)
      (by rw [show f2Red 0 = 0 from funext fun _ => by simp [f2Red]]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy => by
        rw [show f2Red (x + y) = f2Red x + f2Red y from funext fun _ => by simp [f2Red]]
        exact Submodule.add_mem _ hx hy)
      (fun c x _ hx => by
        rw [show f2Red (c • x) = (c : ZMod 2) • f2Red x from funext fun _ => by simp [f2Red]]
        exact Submodule.smul_mem _ _ hx) hv
  have hu : Nat.Coprime (u : ZMod 110).val 110 := zmod_unit_coprime (by decide) u
  have hexcl : ∀ (s : Fin 6 → ℕ), (∀ j, 1 ≤ s j ∧ s j < 110) →
      (∑ j : Fin 6, w110Vec (((u : ZMod 110).val * s j) % 110)) = 1 →
      f2Red (charVecModZ 110 (scaleMod 110 (u : ZMod 110).val s)) ∉ relSpanF2 110 ∧
      charVecModZ 110 (scaleMod 110 (u : ZMod 110).val s) ∉ relSpanZ 110 := fun s hs hp => by
    have hnz : ∀ j, 1 ≤ scaleMod 110 (u : ZMod 110).val s j % 110 ∧
        scaleMod 110 (u : ZMod 110).val s j % 110 < 110 := fun j => by
      unfold scaleMod; rw [Nat.mod_mod]
      refine ⟨?_, Nat.mod_lt _ (by decide)⟩
      by_contra h0
      have hd : 110 ∣ s j := hu.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos h0))
      exact (not_le_of_gt (hs j).2) (Nat.le_of_dvd (by have := (hs j).1; omega) hd)
    have hnot : f2Red (charVecModZ 110 (scaleMod 110 (u : ZMod 110).val s)) ∉ relSpanF2 110 := by
      intro hm
      have h1 := pairF2_charVecMod 110 w110Vec _ hnz
      rw [show (∑ j : Fin 6, w110Vec (scaleMod 110 (u : ZMod 110).val s j % 110)) = 1 by
        simpa [scaleMod, Nat.mod_mod] using hp] at h1
      exact (by decide : (1 : ZMod 2) ≠ 0) (h1 ▸ hvan _ hm)
    exact ⟨hnot, fun hz => hnot (hred _ hz)⟩
  obtain ⟨hpA, hpB⟩ := w110Vec_pair_all_conjugates.1 u
  exact ⟨hexcl orbA110 (fun j => by fin_cases j <;> decide) hpA,
         hexcl orbB110 (fun j => by fin_cases j <;> decide) hpB⟩

/-! ## Part 4 — Externally Checked Next-Prime Classification Ledger -/

/-- Externally checked sweep counts across `M ∈ {70, 77, 78, 84, 90, 105, 110}`. -/
def nextPrimeModuli : List ℕ := [70, 77, 78, 84, 90, 105, 110]
def nextPrimeH4Pf : List ℕ := [70, 0, 130, 368, 262, 54, 108]
def nextPrimeH6Pftf : List ℕ := [658, 0, 2388, 6228, 4286, 60, 1468]
def nextPrimeOrbits : List ℕ := [33, 0, 123, 530, 304, 5, 43]
def nextPrimeOrd1 : List ℕ := [32, 0, 123, 530, 304, 5, 41]
def nextPrimeOrd2 : List ℕ := [1, 0, 0, 0, 0, 0, 2]

/--
**Proved:**
Verifies list lengths (`7`), componentwise additivity `ord1 + ord2 = orbits`, totals
(`1038` orbits and `3` order-`2` orbits), and the positive-count filter
`[(70, 1), (110, 2)]` on the recorded next-prime ledger tables.

**Intuition:**
Checks internal arithmetic consistency of the external sweep table recording that `M = 70`
and `M = 110` carry the only order-`2` torsion orbits among the seven scanned moduli.
-/
@[unconditional]
theorem nextPrime_ledger_exact_summary :
    nextPrimeModuli.length = 7 ∧ nextPrimeOrbits.length = 7 ∧ nextPrimeOrd2.length = 7 ∧
    List.zipWith (· + ·) nextPrimeOrd1 nextPrimeOrd2 = nextPrimeOrbits ∧
    nextPrimeOrbits.sum = 1038 ∧ nextPrimeOrd2.sum = 3 ∧
    (List.zip nextPrimeModuli nextPrimeOrd2).filter (fun p => 0 < p.2) = [(70, 1), (110, 2)] := by
  decide

/-! ## Part 5 — Master Theorem -/

/--
**Proved:**
Unconditional master theorem combining:
1. Universal `∀ k ≥ 1` Hodge/pair-free scaling functor and exact `k`-scaling of `charVecModZ`,
   `R_M(x)`, `HD_M(p, r)`, and `HD_notail_M(p, r)` via `scaleVecZ k`.
2. Exact 16-term `2 · a₇₀ ∈ span_ℤ(R, HD, H4)` identity (and 17-term `HD_notail` variant),
   lifted unconditionally to all `k ≥ 1`, paired with `W_{70k}^{(7, {3, 7})}` controls on `k • H4_70`
   and `k · a₇₀` to prove exact order-`2` torsion across the entire `M = 70k` tower (plus
   single-coefficient perturbation negative control at `i = 35`).
3. New `M = 110` order-`2` torsion discovery (`orbA110`, `orbB110`, exact stabilizer
   `{1, 21, 89, 109}` of `w110Supp`, negative control `u = 3`, pairing `1 : ZMod 2` on all `40`
   Galois conjugates, vanishing mod `2` on all `R`, `HD`, `HD_notail` generators, and
   `relSpanF2 110` / `relSpanZ 110` exclusion), plus the externally checked next-prime ledger
   across `M ∈ {70, 77, 78, 84, 90, 105, 110}`.

**Intuition:**
Establishes the infinite `M = 70k` order-`2` torsion tower functorially from one exact 16-term
identity, and certifies the next order-`2` torsion orbits at `M = 110` via an explicit
12-element functional.
-/
@[unconditional]
theorem hodge_m70k_exact_order2_torsion_tower_and_next_primes_master :
    (∀ M d k : ℕ, 1 ≤ k → ∀ s : Fin (2 * d) → ℕ,
      isHodge M d s → isHodge (k * M) d (fun i => k * s i)) ∧
    (∀ M k n : ℕ, 1 ≤ k → ∀ s : Fin n → ℕ,
      pairFree M s → pairFree (k * M) (fun i => k * s i)) ∧
    (∀ M k : ℕ, ∀ hk : 1 ≤ k, ∀ g : RelGen M,
      scaleVecZ k (relVecZ M g) = relVecZ (k * M) (scaleRelGen k hk g)) ∧
    (isHodge 70 2 H4_70 ∧ pairFree 70 H4_70) ∧
    ((2 : ℤ) • charVecModZ 70 a70 = rhs16_70 ∧ (2 : ℤ) • charVecModZ 70 a70 = rhs17nt_70) ∧
    (((2 : ℤ) • charVecModZ 70 a70) 35 ≠ (rhs16_70 - charVecModZ 70 H4_70) 35) ∧
    (pairF2 70 (w737Vec 70 1 10) (f2Red (charVecModZ 70 H4_70)) = 0 ∧
     pairF2 70 (w737Vec 70 1 10) (f2Red (charVecModZ 70 a70)) = 1) ∧
    (∀ k : ℕ, 1 ≤ k →
      (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDSpanWithH4Z k ∧
      (2 : ℤ) • charVecModZ (70 * k) (ka70 k) ∈ relHDNoTailSpanWithH4Z k ∧
      f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relWithH4SpanF2 k ∧
      charVecModZ (70 * k) (ka70 k) ∉ relWithH4SpanZ k ∧
      f2Red (charVecModZ (70 * k) (ka70 k)) ∉ relSpanF2 (70 * k) ∧
      charVecModZ (70 * k) (ka70 k) ∉ relSpanZ (70 * k)) ∧
    ((isHodge 110 3 orbA110 ∧ pairFree 110 orbA110 ∧ tripleFree 110 orbA110) ∧
     (isHodge 110 3 orbB110 ∧ pairFree 110 orbB110 ∧ tripleFree 110 orbB110)) ∧
    (∀ u : ℕ, u < 110 → Nat.Coprime u 110 →
      ((∀ x ∈ w110Supp, (u * x) % 110 ∈ w110Supp) ↔ u ∈ w110Stab)) ∧
    (∀ u : (ZMod 110)ˣ,
      (f2Red (charVecModZ 110 (scaleMod 110 (u : ZMod 110).val orbA110)) ∉ relSpanF2 110 ∧
       charVecModZ 110 (scaleMod 110 (u : ZMod 110).val orbA110) ∉ relSpanZ 110) ∧
      (f2Red (charVecModZ 110 (scaleMod 110 (u : ZMod 110).val orbB110)) ∉ relSpanF2 110 ∧
       charVecModZ 110 (scaleMod 110 (u : ZMod 110).val orbB110) ∉ relSpanZ 110)) ∧
    (nextPrimeModuli = [70, 77, 78, 84, 90, 105, 110] ∧
     nextPrimeOrbits = [33, 0, 123, 530, 304, 5, 43] ∧
     nextPrimeOrd2 = [1, 0, 0, 0, 0, 0, 2]) :=
  ⟨fun _ _ _ hk _ hs => isHodge_scale hk hs,
   fun _ _ _ hk _ hs => pairFree_scale hk hs,
   fun _ _ hk g => scaleVecZ_relVecZ hk g,
   isHodge_pairFree_H4_70,
   ⟨two_a70_eq_rhs16_70, two_a70_eq_rhs17nt_70⟩,
   rhs16_70_perturb_coeff_fails,
   w737_70_control_H4_vs_a70,
   fun _ hk => ka70_exact_order2_torsion_tower hk,
   orbA110_orbB110_valid,
   w110Supp_exact_stabilizer.2.2.1,
   u_orbA110_u_orbB110_not_in_relSpan,
   ⟨rfl, rfl, rfl⟩⟩

end UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes
