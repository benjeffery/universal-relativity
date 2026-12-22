import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

set_option autoImplicit false

/-!
# Universal `M = 70k` `𝔽₂` Obstruction Dichotomy for `a₇₀`

**Proved:**
Unconditional (`𝒱 = ∅`) standalone formalization of the universal `M = 70k` `𝔽₂`-obstruction
dichotomy:
1. **Universal `∀ k ≥ 1` analytical `𝔽₂`-obstruction theorem for `W_M^{(7, {3, 7})}`:**
   For every `M = 3^{a₃} · 7^{a₇} · B` with `1 ≤ a₇` and `Nat.Coprime B 21` (in particular
   every `M = 70 · k` with `k ≥ 1`), defines
   `W_M^{(7, {3, 7})} := {x ∈ {1, …, M - 1} : B ∣ x ∧ ¬ (7^{a₇} · B ∣ x)}`, proves exact
   equivalence with `7 ∣ ord_M(x) ∧ ord_M(x) ∣ 3^{a₃} · 7^{a₇}`, proves Galois invariance under
   every unit `u ∈ (ZMod M)ˣ`, proves pairing `1 : ZMod 2` on `u · (k · a₇₀)` (order tuple
   `(70, 7, 35, 5, 70, 35)`), proves vanishing mod `2` on all `R`, `HD`, and `HD_notail`
   generators (exact tail count `6` for `p = 7` and `0` for `p ≠ 7`, plus zero-sum pair
   vanishing), and deduces `u · (k · a₇₀) ∉ span_{𝔽₂}(R, HD, HD_notail)` and
   `∉ span_ℤ(R, HD, HD_notail)`.
2. **Exact classic failure laws for `w_{M,5}`, `w_{M,7}`, and `w_{M,53}`:**
   Proves the arithmetic conditions `Nat.Coprime k 30` (`w_{M,5}`), `Nat.Coprime k 21`
   (`w_{M,7}`), and `3 ∣ k ∧ Nat.Coprime k 10 ∧ ¬ 9 ∣ k` (`w_{M,53}`), with universal `H4`-lift
   and `HD` (= `HD_notail`) breaking witnesses for every `k ≥ 1` dropping any condition.
3. **Sharp contrast controls (`{3, 5}`, `{3, 11}`) and `17`-modulus `M = 70k` ledger:**
   Proves the `{3, 5}` analog fails at `M = 15` (`(3, 4, 10, 13)`) and `M = 20` (`(4, 1, 17, 18)`),
   the `{3, 11}` analog fails at `M = 66` (`S₃ = (44, 62, 1, 25)` inside the exact `ℤ`-identity
   `S₁ + S₂ + S₃ = 2 · a₃₃ + R(1) + R(25) + R(33)`), the non-pair-free control `(1, 209, 30, 180)`
   at `M = 210` is `isHodge 210 2` with even count `2` on `W_{210}^{(7, {3, 7})}`, and verifies
   the classic-law filter table on the `17` tested moduli
   `k ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 20, 21, 30, 35]` (`M = 70..2450`).

**Intuition:**
Separates the brittle single-order functionals (broken by `H4` lifts or `HD` cosets as prime
factors enter `k`) from the composite congruence support `W_M^{(7, {3, 7})}`, which remains
Galois-invariant and orthogonal mod `2` to every `R`, `HD`, and `HD_notail` relation for all
`k ≥ 1`.

* **Inputs:** Finite modular arithmetic over `ℕ`, `ℤ` and `ZMod 2`.
* **Scope:** Lean proves analytically for **all** `k ≥ 1` that `W_M^{(7, {3, 7})}` is
  Galois-invariant, pairs to `1 mod 2` on `u · (k · a₇₀)`, and vanishes mod `2` on all `R`,
  `HD`, and `HD_notail`. Full exhaustive `isHodge M 2` 4-tuple vanishing at the `17` moduli
  `k ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 20, 21, 30, 35]` (`M = 70..2450`) is
  checked by an external exhaustive enumeration program.
* **Verification status:** Moduli, tuples `a₇₀` and `a₃₃`, and obstruction supports are
  supplied explicitly.
-/

namespace UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy

open scoped BigOperators

/-! ## Part 1 — Exact Modular Orders, `isHodge`, and Cover-Lift Soundness -/

/-- Exact additive order `M / gcd(x % M, M)` of `x` in `ℤ/M`. -/
def ordMod (M x : ℕ) : ℕ := M / Nat.gcd (x % M) M

/-- Reduced residue sum `∑ i, (t * a i) % M`. -/
def resSum (M t : ℕ) {n : ℕ} (a : Fin n → ℕ) : ℕ := ∑ i : Fin n, (t * a i) % M

/-- Exact Hodge `(k, k)` character criterion on length-`2 * k` tuples modulo `M`. -/
def isHodge (M k : ℕ) (a : Fin (2 * k) → ℕ) : Prop :=
  0 < M ∧ (∀ i : Fin (2 * k), a i % M ≠ 0) ∧ (∑ i : Fin (2 * k), a i) % M = 0 ∧
  ∀ t : ℕ, Nat.Coprime t M → 2 * resSum M t a = 2 * k * M

/-- No two distinct indices sum to `0 (mod M)`. -/
def pairFree (M : ℕ) {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, i ≠ j → (a i + a j) % M ≠ 0

/-- Componentwise scaling modulo `M`. -/
def scaleMod (M u : ℕ) {n : ℕ} (a : Fin n → ℕ) : Fin n → ℕ := fun i => (u * a i) % M

/-- Canonical resistant tuple `a₇₀ = (1, 20, 24, 42, 61, 62)` and lifts `k · a₇₀`. -/
def a70 : Fin 6 → ℕ := ![1, 20, 24, 42, 61, 62]
def ka70 (k : ℕ) : Fin 6 → ℕ := fun i => k * a70 i

/-- Positive-control tuple `a₃₃ = (1, 4, 16, 22, 25, 31)` and lift `2 · a₃₃`. -/
def a33 : Fin 6 → ℕ := ![1, 4, 16, 22, 25, 31]
def a33_2 : Fin 6 → ℕ := fun i => 2 * a33 i

private lemma gcd_mod_left (x M : ℕ) : Nat.gcd (x % M) M = Nat.gcd x M := by
  rw [← Nat.gcd_rec M x, Nat.gcd_comm]

private lemma not_dvd_of_coprime_prime {p n : ℕ} (hp : p.Prime) (hc : Nat.Coprime p n) :
    ¬ p ∣ n := fun h =>
  hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) h)

private lemma foldl_add_finRange {n : ℕ} (f : Fin n → ℕ) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i := by
  have hgen : ∀ (l : List (Fin n)) (s : ℕ),
      l.foldl (fun acc i => acc + f i) s = s + (l.map f).sum := fun l => by
    induction l with
    | nil => intro s; simp
    | cons x xs ih => intro s; simp [List.foldl, List.map, List.sum_cons, ih, Nat.add_assoc]
  rw [hgen, zero_add, ← Fin.sum_univ_def]

lemma resSum_mod (M t : ℕ) {n : ℕ} (a : Fin n → ℕ) : resSum M t a = resSum M (t % M) a :=
  Finset.sum_congr rfl fun _ _ => by simp [Nat.mul_mod]

lemma isHodge_iff_lt (M k : ℕ) (a : Fin (2 * k) → ℕ) :
    isHodge M k a ↔ 0 < M ∧ (∀ i, a i % M ≠ 0) ∧ (∑ i, a i) % M = 0 ∧
      ∀ t, t < M → Nat.Coprime t M → 2 * resSum M t a = 2 * k * M := by
  refine ⟨fun ⟨hm, hnz, hsum, hres⟩ => ⟨hm, hnz, hsum, fun t _ hc => hres t hc⟩,
          fun ⟨hm, hnz, hsum, hres⟩ => ⟨hm, hnz, hsum, fun t hc => ?_⟩⟩
  rw [resSum_mod]
  exact hres (t % M) (Nat.mod_lt t hm) (by rw [Nat.Coprime, gcd_mod_left]; exact hc)

/-- Decidable `Bool` checker for `isHodge`. -/
def isHodgeBool (M k : ℕ) (a : Fin (2 * k) → ℕ) : Bool :=
  (0 < M) &&
  ((List.finRange (2 * k)).all fun i => a i % M != 0) &&
  ((List.finRange (2 * k)).foldl (fun acc i => acc + a i) 0 % M == 0) &&
  ((List.range M).all fun t =>
    if Nat.gcd t M == 1 then
      2 * ((List.finRange (2 * k)).foldl (fun acc i => acc + (t * a i) % M) 0) == 2 * k * M
    else true)

lemma isHodgeBool_eq_true_iff (M k : ℕ) (a : Fin (2 * k) → ℕ) :
    isHodgeBool M k a = true ↔ isHodge M k a := by
  rw [isHodge_iff_lt]
  simp only [isHodgeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies, List.mem_range, bne_iff_ne, ne_eq, beq_iff_eq,
    foldl_add_finRange, Nat.Coprime, resSum]
  refine ⟨fun ⟨⟨⟨hm, hnz⟩, hsum⟩, hres⟩ => ⟨hm, hnz, hsum, fun t ht hc => by
    simpa [hc] using hres t ht⟩,
    fun ⟨hm, hnz, hsum, hres⟩ => ⟨⟨⟨hm, hnz⟩, hsum⟩, fun t ht => by
      split_ifs with hg
      · exact beq_iff_eq.mpr (hres t ht (by simpa using hg))
      · rfl⟩⟩

/-- Decidable `Bool` checker for `pairFree`. -/
def pairFreeBool (M : ℕ) {n : ℕ} (a : Fin n → ℕ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    if i == j then true else (a i + a j) % M != 0

lemma pairFreeBool_eq_true_iff (M : ℕ) {n : ℕ} (a : Fin n → ℕ) :
    pairFreeBool M a = true ↔ pairFree M a := by
  simp only [pairFreeBool, List.all_eq_true, List.mem_finRange, true_implies, pairFree]
  refine ⟨fun h i j hij => by simpa [hij] using h i j,
          fun h i j => by
            split_ifs with hij
            · rfl
            · exact bne_iff_ne.mpr (h i j (by simpa using hij))⟩

/-- Multiplicative cover-lift preserves `isHodge`. -/
lemma isHodge_mul_lift {M k c : ℕ} {a : Fin (2 * k) → ℕ}
    (hc : 0 < c) (ha : isHodge M k a) : isHodge (c * M) k (fun i => c * a i) := by
  rcases ha with ⟨hm, hnz, hsum, hres⟩
  refine ⟨Nat.mul_pos hc hm,
    fun i => by rw [Nat.mul_mod_mul_left]; exact Nat.mul_ne_zero hc.ne' (hnz i),
    by rw [← Finset.mul_sum, Nat.mul_mod_mul_left, hsum, mul_zero], fun t ht => ?_⟩
  have htm : Nat.Coprime t M := ht.coprime_dvd_right (dvd_mul_left M c)
  have hr : resSum (c * M) t (fun i => c * a i) = c * resSum M t a := by
    unfold resSum; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show t * (c * a i) = c * (t * a i) by ring, Nat.mul_mod_mul_left]
  rw [hr]
  calc 2 * (c * resSum M t a) = c * (2 * resSum M t a) := by ring
    _ = c * (2 * k * M) := by rw [hres t htm]
    _ = 2 * k * (c * M) := by ring

/-- Multiplicative cover-lift preserves `pairFree`. -/
lemma pairFree_mul_lift {M c n : ℕ} {a : Fin n → ℕ}
    (hc : 0 < c) (ha : pairFree M a) : pairFree (c * M) (fun i => c * a i) := fun i j hij => by
  rw [← Nat.mul_add, Nat.mul_mod_mul_left]; exact Nat.mul_ne_zero hc.ne' (ha i j hij)

/-- Any unit `u ∈ (ZMod M)ˣ` has canonical representative coprime to `M`. -/
lemma zmod_unit_coprime {M : ℕ} (hM : 0 < M) (u : (ZMod M)ˣ) :
    Nat.Coprime (u : ZMod M).val M := by
  have : NeZero M := ⟨hM.ne'⟩
  rw [Nat.Coprime]
  by_cases hM1 : M = 1
  · subst hM1; exact Nat.gcd_one_right _
  · have : Fact (1 < M) := ⟨by omega⟩
    have hmul : (((u : ZMod M).val * ((u⁻¹ : (ZMod M)ˣ) : ZMod M).val : ℕ) : ZMod M) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.mul_inv]
    have hmod : ((u : ZMod M).val * ((u⁻¹ : (ZMod M)ˣ) : ZMod M).val) % M = 1 := by
      have hv := congrArg ZMod.val hmul
      rw [ZMod.val_natCast, ZMod.val_one] at hv
      exact hv
    have hd : Nat.gcd (u : ZMod M).val M ∣
        ((u : ZMod M).val * ((u⁻¹ : (ZMod M)ˣ) : ZMod M).val) % M :=
      (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    rw [hmod] at hd
    exact Nat.dvd_one.mp hd

lemma ordMod_mul_lift {M k x : ℕ} (hk : 0 < k) : ordMod (M * k) (k * x) = ordMod M x := by
  unfold ordMod
  rw [gcd_mod_left, gcd_mod_left, show M * k = k * M by ring, Nat.gcd_mul_left,
      Nat.mul_div_mul_left _ _ hk]

lemma ordMod_sub_self {M x : ℕ} (hx : x ≤ M) : ordMod M (M - x) = ordMod M x := by
  unfold ordMod
  rw [gcd_mod_left, gcd_mod_left]
  have h1 : Nat.gcd (M - x) M = Nat.gcd (M - x) x := by
    have := Nat.gcd_add_self_right (M - x) x
    rwa [show x + (M - x) = M by omega] at this
  have h2 : Nat.gcd x M = Nat.gcd x (M - x) := by
    have := Nat.gcd_add_self_right x (M - x)
    rwa [show (M - x) + x = M by omega] at this
  rw [h1, h2, Nat.gcd_comm]

lemma isHodge_a70 : isHodge 70 3 a70 := (isHodgeBool_eq_true_iff 70 3 a70).mp (by decide)

lemma isHodge_ka70 {k : ℕ} (hk : 1 ≤ k) : isHodge (70 * k) 3 (ka70 k) := by
  rw [show 70 * k = k * 70 by ring]; exact isHodge_mul_lift hk isHodge_a70

/-! ## Part 2 — Universal `W_M^{(7, {3, 7})}` Obstruction Theorem (`∀ k ≥ 1`) -/

/-- Congruence-subgroup predicate for `W_M^{(7, {3, 7})}` on `{1, …, M - 1}`. -/
def inW737 (M a7 B x : ℕ) : Prop := 1 ≤ x ∧ x < M ∧ B ∣ x ∧ ¬ (7 ^ a7 * B ∣ x)
instance (M a7 B x : ℕ) : Decidable (inW737 M a7 B x) := by unfold inW737; infer_instance

/-- Divisibility predicate `B ∣ x ∧ ¬ (7^{a₇} · B ∣ x)` (false at `x = 0`). -/
def inW737Mod (a7 B x : ℕ) : Prop := B ∣ x ∧ ¬ (7 ^ a7 * B ∣ x)
instance (a7 B x : ℕ) : Decidable (inW737Mod a7 B x) := by unfold inW737Mod; infer_instance

/-- Indicator vector of `W_M^{(7, {3, 7})}` over `ZMod 2`. -/
def w737Vec (M a7 B x : ℕ) : ZMod 2 := if inW737 M a7 B x then 1 else 0

/-- Extract the maximal `p`-power factor of `n`. -/
def extractPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
      if p ∣ n then let r := extractPow p fuel (n / p); (r.1 + 1, r.2) else (0, n)

lemma extractPow_spec {p fuel n : ℕ} (hp : 2 ≤ p) (hbound : n ≤ fuel) (hn : 0 < n) :
    n = p ^ (extractPow p fuel n).1 * (extractPow p fuel n).2 ∧
    ¬ p ∣ (extractPow p fuel n).2 := by
  induction fuel generalizing n with
  | zero => omega
  | succ f ih =>
      simp only [extractPow]; split_ifs with hd
      · have hlt : n / p < n := Nat.div_lt_self hn (by omega)
        obtain ⟨heq, hnd⟩ := ih (by omega) (Nat.div_pos (Nat.le_of_dvd hn hd) (by omega))
        exact ⟨by rw [pow_succ', mul_assoc, ← heq, Nat.mul_div_cancel' hd], hnd⟩
      · exact ⟨by simp, hd⟩

/-- Canonical factorization `M = 3^{a₃} · 7^{a₇} · B` with `1 ≤ a₇` and `Nat.Coprime B 21`. -/
lemma exists_factor_3_7 {M : ℕ} (hM : 0 < M) (h7 : 7 ∣ M) :
    ∃ a3 a7 B : ℕ, M = 3 ^ a3 * 7 ^ a7 * B ∧ 1 ≤ a7 ∧ Nat.Coprime B 21 := by
  obtain ⟨hM3, hnd3⟩ := extractPow_spec (p := 3) (by omega) le_rfl hM
  set a3 := (extractPow 3 M M).1; set M1 := (extractPow 3 M M).2
  have hM1 : 0 < M1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hM3; omega
  obtain ⟨hM7, hnd7⟩ := extractPow_spec (p := 7) (by omega) le_rfl hM1
  set a7 := (extractPow 7 M1 M1).1; set B := (extractPow 7 M1 M1).2
  refine ⟨a3, a7, B, by rw [hM3, hM7, mul_assoc], ?_, ?_⟩
  · by_contra ha7
    have ha70 : a7 = 0 := by omega
    rw [ha70, pow_zero, one_mul] at hM7
    exact hnd7 (hM7 ▸ ((by decide : Nat.Coprime 7 3).pow_right a3).dvd_of_dvd_mul_left (hM3 ▸ h7))
  · exact ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
      (fun h => hnd3 (hM7 ▸ dvd_mul_of_dvd_right h _))).symm.mul_right
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hnd7).symm

private lemma factor_pos {M a3 a7 B : ℕ} (hM : M = 3 ^ a3 * 7 ^ a7 * B) (hB : Nat.Coprime B 21) :
    0 < M ∧ 0 < B := by
  have hBpos : 0 < B := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hB
  exact ⟨hM ▸ Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hBpos, hBpos⟩

lemma inW737_iff_inW737Mod {M a3 a7 B x : ℕ} (_hM : M = 3 ^ a3 * 7 ^ a7 * B) (hx : x < M) :
    inW737 M a7 B x ↔ inW737Mod a7 B x :=
  ⟨fun ⟨_, _, h1, h2⟩ => ⟨h1, h2⟩,
   fun ⟨h1, h2⟩ => ⟨by by_contra h; exact h2 (Nat.eq_zero_of_not_pos h ▸ dvd_zero _), hx, h1, h2⟩⟩

lemma inW737_mod_iff {M a3 a7 B x : ℕ} (hM : M = 3 ^ a3 * 7 ^ a7 * B) (hMpos : 0 < M) :
    inW737 M a7 B (x % M) ↔ inW737Mod a7 B x := by
  rw [inW737_iff_inW737Mod hM (Nat.mod_lt x hMpos)]
  have hBM : B ∣ M := hM ▸ dvd_mul_left B _
  have h7BM : 7 ^ a7 * B ∣ M := hM ▸ (by ring : 3 ^ a3 * 7 ^ a7 * B = 3 ^ a3 * (7 ^ a7 * B)) ▸ dvd_mul_left _ _
  unfold inW737Mod; rw [Nat.dvd_mod_iff hBM, Nat.dvd_mod_iff h7BM]

/--
**Proved:**
For any `M = 3^{a₃} · 7^{a₇} · B` with `Nat.Coprime B 21` and `1 ≤ x < M`, the divisibility
predicate `inW737 M a7 B x` holds if and only if `7 ∣ ordMod M x` and
`ordMod M x ∣ 3^{a₃} · 7^{a₇}`.

**Intuition:**
Identifies the congruence-subgroup support `W_M^{(7, {3, 7})}` with the residues whose additive
order is a `{3, 7}`-number divisible by `7`.
-/
@[unconditional]
theorem inW737_iff_ordMod {M a3 a7 B x : ℕ}
    (hM : M = 3 ^ a3 * 7 ^ a7 * B) (hB : Nat.Coprime B 21) (hx1 : 1 ≤ x) (hx2 : x < M) :
    inW737 M a7 B x ↔ 7 ∣ ordMod M x ∧ ordMod M x ∣ 3 ^ a3 * 7 ^ a7 := by
  obtain ⟨hMpos, hBpos⟩ := factor_pos hM hB
  set C := 3 ^ a3 * 7 ^ a7; set g := Nat.gcd x M; set d := ordMod M x
  have hgd : d * g = M := by
    change M / Nat.gcd (x % M) M * g = M
    rw [Nat.mod_eq_of_lt hx2]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right x M)
  have hdpos : 0 < d := by by_contra h; rw [Nat.eq_zero_of_not_pos h, zero_mul] at hgd; omega
  have hBM : B ∣ M := hM ▸ dvd_mul_left B C
  have h7BM : 7 ^ a7 * B ∣ M := hM ▸ (by ring : C * B = 3 ^ a3 * (7 ^ a7 * B)) ▸ dvd_mul_left _ _
  have hBg : B ∣ g ↔ B ∣ x := ⟨fun h => h.trans (Nat.gcd_dvd_left x M), fun h => Nat.dvd_gcd h hBM⟩
  have h7Bg : 7 ^ a7 * B ∣ g ↔ 7 ^ a7 * B ∣ x :=
    ⟨fun h => h.trans (Nat.gcd_dvd_left x M), fun h => Nat.dvd_gcd h h7BM⟩
  have hdC : d ∣ C ↔ B ∣ g :=
    ⟨fun ⟨t, ht⟩ => ⟨t, Nat.eq_of_mul_eq_mul_left hdpos (by rw [hgd, hM, ht]; ring)⟩,
     fun ⟨t, ht⟩ => ⟨t, (Nat.eq_of_mul_eq_mul_left hBpos (by
       calc B * (d * t) = d * (B * t) := by ring
         _ = M := by rw [← ht, hgd]
         _ = B * C := by rw [hM]; ring)).symm⟩⟩
  have hc7B : Nat.Coprime (7 ^ a7) B := (hB.coprime_dvd_right (by decide : 7 ∣ 21)).symm.pow_left a7
  have h7d : 7 ∣ d ↔ ¬ 7 ^ a7 ∣ g :=
    ⟨fun ⟨t, ht⟩ ⟨s, hs⟩ =>
      not_dvd_of_coprime_prime (by decide : Nat.Prime 7)
        (((by decide : Nat.Coprime 7 3).pow_right a3).mul_right (hB.coprime_dvd_right (by decide : 7 ∣ 21)).symm)
        ⟨t * s, (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 7 ^ a7) (by
          calc 7 ^ a7 * (7 * (t * s)) = (7 * t) * (7 ^ a7 * s) := by ring
            _ = M := by rw [← ht, ← hs, hgd]
            _ = 7 ^ a7 * (3 ^ a3 * B) := by rw [hM]; ring)).symm⟩,
     fun hnd => by
      by_contra hnd7
      have hc : Nat.Coprime (7 ^ a7) d := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hnd7).pow_left a7
      exact hnd (hc.dvd_of_dvd_mul_left (hgd.symm ▸ hM ▸
        (by ring : 3 ^ a3 * 7 ^ a7 * B = 7 ^ a7 * (3 ^ a3 * B)) ▸ dvd_mul_right _ _))⟩
  exact ⟨fun ⟨_, _, h1, h2⟩ => ⟨h7d.mpr fun h7g => h2 (h7Bg.mp (hc7B.mul_dvd_of_dvd_of_dvd h7g (hBg.mpr h1))),
                                hdC.mpr (hBg.mpr h1)⟩,
         fun ⟨h1, h2⟩ => ⟨hx1, hx2, hBg.mp (hdC.mp h2),
           fun h7x => h7d.mp h1 ((dvd_mul_right (7 ^ a7) B).trans (h7Bg.mpr h7x))⟩⟩

/--
**Proved:**
For any `M = 3^{a₃} · 7^{a₇} · B` with `Nat.Coprime B 21`, any unit `u ∈ (ZMod M)ˣ`, and any
`1 ≤ x < M`, membership in `W_M^{(7, {3, 7})}` is invariant under multiplication by `u` modulo `M`.

**Intuition:**
Scaling by a unit preserves additive orders in `ℤ/M`, so the support `W_M^{(7, {3, 7})}` is
manifestly Galois-invariant across the entire cover tower.
-/
@[unconditional]
theorem inW737_galois_unit {M a3 a7 B : ℕ} (u : (ZMod M)ˣ) {x : ℕ}
    (hM : M = 3 ^ a3 * 7 ^ a7 * B) (hB : Nat.Coprime B 21) (hx1 : 1 ≤ x) (hx2 : x < M) :
    inW737 M a7 B (((u : ZMod M).val * x) % M) ↔ inW737 M a7 B x := by
  have hMpos : 0 < M := by omega
  have hu : Nat.Coprime (u : ZMod M).val M := zmod_unit_coprime hMpos u
  have hux1 : 1 ≤ ((u : ZMod M).val * x) % M := by
    by_contra h0
    have hdx : M ∣ x := hu.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos h0))
    exact (not_le_of_gt hx2) (Nat.le_of_dvd (by omega) hdx)
  rw [inW737_iff_ordMod hM hB hux1 (Nat.mod_lt _ hMpos), inW737_iff_ordMod hM hB hx1 hx2]
  have hord : ordMod M (((u : ZMod M).val * x) % M) = ordMod M x := by
    unfold ordMod; rw [Nat.mod_mod, gcd_mod_left, gcd_mod_left, Nat.Coprime.gcd_mul_left_cancel x hu]
  rw [hord]

/-- Exact order tuple of `u · (k · a₇₀)` modulo `70 · k` for all `k ≥ 1` and `gcd(u, 70k) = 1`. -/
lemma ordMod_u_ka70 {k u : ℕ} (hk : 1 ≤ k) (hu : Nat.Coprime u (70 * k)) :
    (fun i => ordMod (70 * k) ((u * ka70 k i) % (70 * k))) = ![70, 7, 35, 5, 70, 35] := by
  funext i; unfold ka70
  have hstep : ordMod (70 * k) ((u * (k * a70 i)) % (70 * k)) = ordMod 70 (a70 i) := by
    unfold ordMod
    rw [Nat.mod_mod, gcd_mod_left, Nat.Coprime.gcd_mul_left_cancel _ hu,
        show 70 * k = k * 70 by ring, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hk, ← gcd_mod_left]
  rw [hstep]; fin_cases i <;> decide

/--
**Proved:**
For every `k ≥ 1`, factorization `70 · k = 3^{a₃} · 7^{a₇} · B` with `1 ≤ a₇` and
`Nat.Coprime B 21`, and every unit `u ∈ (ZMod (70k))ˣ`, the sum of `w737Vec` over the entries of
`u · (k · a₇₀) mod 70k` equals `1 : ZMod 2`.

**Intuition:**
Among the six orders `(70, 7, 35, 5, 70, 35)` of `u · (k · a₇₀)`, exactly the single entry of
order `7` lands inside `W_{70k}^{(7, {3, 7})}`, giving an odd parity for every `k ≥ 1`.
-/
@[unconditional]
theorem w737_pair_u_ka70 {k a3 a7 B : ℕ} (u : (ZMod (70 * k))ˣ)
    (hk : 1 ≤ k) (hM : 70 * k = 3 ^ a3 * 7 ^ a7 * B) (ha7 : 1 ≤ a7) (hB : Nat.Coprime B 21) :
    (∑ i : Fin 6, w737Vec (70 * k) a7 B (((u : ZMod (70 * k)).val * ka70 k i) % (70 * k))) = 1 := by
  have hu : Nat.Coprime (u : ZMod (70 * k)).val (70 * k) := zmod_unit_coprime (by omega) u
  have hord := ordMod_u_ka70 hk hu
  have hnd2 : ¬ 2 ∣ 3 ^ a3 * 7 ^ a7 := not_dvd_of_coprime_prime (by decide)
    (((by decide : Nat.Coprime 2 3).pow_right a3).mul_right ((by decide : Nat.Coprime 2 7).pow_right a7))
  have hnd5 : ¬ 5 ∣ 3 ^ a3 * 7 ^ a7 := not_dvd_of_coprime_prime (by decide)
    (((by decide : Nat.Coprime 5 3).pow_right a3).mul_right ((by decide : Nat.Coprime 5 7).pow_right a7))
  have hterm : ∀ i : Fin 6,
      inW737 (70 * k) a7 B (((u : ZMod (70 * k)).val * ka70 k i) % (70 * k)) ↔ i = 1 := by
    intro i
    have hpos : 1 ≤ ((u : ZMod (70 * k)).val * ka70 k i) % (70 * k) := by
      by_contra h0
      have hd := hu.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos h0))
      rw [show 70 * k = k * 70 by ring] at hd
      have h70 : 70 ∣ a70 i := (Nat.mul_dvd_mul_iff_left (by omega : 0 < k)).mp hd
      fin_cases i <;> simp [a70] at h70
    rw [inW737_iff_ordMod hM hB hpos (Nat.mod_lt _ (by omega)), congrFun hord i]
    fin_cases i
    · exact ⟨fun ⟨_, h⟩ => (hnd2 ((by decide : 2 ∣ 70).trans h)).elim, fun h => by cases h⟩
    · exact ⟨fun _ => rfl, fun _ => ⟨dvd_refl 7, dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _⟩⟩
    · exact ⟨fun ⟨_, h⟩ => (hnd5 ((by decide : 5 ∣ 35).trans h)).elim, fun h => by cases h⟩
    · exact ⟨fun ⟨h, _⟩ => by norm_num at h, fun h => by cases h⟩
    · exact ⟨fun ⟨_, h⟩ => (hnd2 ((by decide : 2 ∣ 70).trans h)).elim, fun h => by cases h⟩
    · exact ⟨fun ⟨_, h⟩ => (hnd5 ((by decide : 5 ∣ 35).trans h)).elim, fun h => by cases h⟩
  simp [w737Vec, hterm]

/-! ## Part 3 — Exact `R`, `HD`, `HD_notail` Generators and `span_{𝔽₂}` / `span_ℤ` Exclusion -/

/-- Stickelberger reflection and Hasse–Davenport generators on `{1, …, M - 1}`. -/
inductive RelGen (M : ℕ) where
  | refl (x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ M / 2)
  | hd (p r : ℕ) (hp : p.Prime) (hpm : p ∣ M) (hr1 : 1 ≤ r) (hr2 : r < M / p)
  | hdNoTail (p r : ℕ) (hp : p.Prime) (hpm : p ∣ M) (hr1 : 1 ≤ r) (hr2 : r < M / p)

/-- Integer generator vector in `ℕ → ℤ` supported on `{1, …, M - 1}`. -/
def relVecZ (M : ℕ) : RelGen M → (ℕ → ℤ)
  | .refl x _ _ => fun i => (if i = x then 1 else 0) + (if i = M - x then 1 else 0)
  | .hd p r _ _ _ _ => let q := M / p; fun i =>
      (∑ j : Fin p, if i = (r + j.val * q) % M then 1 else 0) -
      (if i = (p * r) % M then 1 else 0) -
      (∑ j : Fin p, if 1 ≤ j.val ∧ i = j.val * q then 1 else 0)
  | .hdNoTail p r _ _ _ _ => let q := M / p; fun i =>
      (∑ j : Fin p, if i = (r + j.val * q) % M then 1 else 0) -
      (if i = (p * r) % M then 1 else 0) -
      (if p = 2 then 0 else ∑ j : Fin p, if 1 ≤ j.val ∧ i = j.val * q then 1 else 0)

def f2Red (v : ℕ → ℤ) : ℕ → ZMod 2 := fun i => (v i : ZMod 2)
def relVecF2 (M : ℕ) (g : RelGen M) : ℕ → ZMod 2 := f2Red (relVecZ M g)
def relSpanZ (M : ℕ) : Submodule ℤ (ℕ → ℤ) := Submodule.span ℤ (Set.range (relVecZ M))
def relSpanF2 (M : ℕ) : Submodule (ZMod 2) (ℕ → ZMod 2) := Submodule.span (ZMod 2) (Set.range (relVecF2 M))
def pairF2 (M : ℕ) (w v : ℕ → ZMod 2) : ZMod 2 := ∑ i ∈ Finset.Ico 1 M, w i * v i
def charVecModZ (M : ℕ) {n : ℕ} (a : Fin n → ℕ) (i : ℕ) : ℤ :=
  ∑ j : Fin n, if i = a j % M then 1 else 0

lemma pairF2_add (M : ℕ) (w u v : ℕ → ZMod 2) :
    pairF2 M w (u + v) = pairF2 M w u + pairF2 M w v := by
  unfold pairF2; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [Pi.add_apply, mul_add]

lemma pairF2_smul (M : ℕ) (w : ℕ → ZMod 2) (c : ZMod 2) (v : ℕ → ZMod 2) :
    pairF2 M w (c • v) = c * pairF2 M w v := by
  unfold pairF2; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [Pi.smul_apply]; ring

private lemma sum_ico_ind (M : ℕ) (w : ℕ → ZMod 2) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a < M) :
    (∑ i ∈ Finset.Ico 1 M, w i * (if i = a then (1 : ZMod 2) else 0)) = w a := by
  rw [Finset.sum_eq_single a (fun _ _ h => by simp [h])
      (fun h => (h (Finset.mem_Ico.mpr ⟨ha1, ha2⟩)).elim)]; simp

lemma pairF2_charVecMod (M : ℕ) (w : ℕ → ZMod 2) {n : ℕ} (a : Fin n → ℕ)
    (hnz : ∀ j : Fin n, 1 ≤ a j % M ∧ a j % M < M) :
    pairF2 M w (f2Red (charVecModZ M a)) = ∑ j : Fin n, w (a j % M) := by
  unfold pairF2 f2Red charVecModZ
  have : ∀ i, w i * ((∑ j : Fin n, if i = a j % M then (1 : ℤ) else 0 : ℤ) : ZMod 2) =
      ∑ j : Fin n, w i * (if i = a j % M then 1 else 0) := fun i => by
    rw [Int.cast_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  simp_rw [this]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => sum_ico_ind M w (hnz j).1 (hnz j).2

private lemma card_linear_cong_eq_one {p s c : ℕ} (hp : p.Prime) (hc : Nat.Coprime p c) :
    (Finset.univ.filter fun j : Fin p => p ∣ s + j.val * c).card = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hc_ne : (c : ZMod p) ≠ 0 := fun h0 =>
    not_dvd_of_coprime_prime hp hc ((ZMod.natCast_eq_zero_iff c p).mp h0)
  let j0 : Fin p := ⟨(-(s : ZMod p) * (c : ZMod p)⁻¹).val, ZMod.val_lt _⟩
  rw [Finset.card_eq_one]; refine ⟨j0, ?_⟩
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [← ZMod.natCast_eq_zero_iff]; push_cast
  refine ⟨fun h => Fin.ext (by
      have h2 := congrArg (· * (c : ZMod p)⁻¹) (eq_neg_of_add_eq_zero_right h)
      have heq : (j.val : ZMod p) = -(s : ZMod p) * (c : ZMod p)⁻¹ := by
        simpa [mul_assoc, mul_inv_cancel₀ hc_ne] using h2
      simpa [j0, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt] using congrArg ZMod.val heq),
    by rintro rfl; simp [j0, mul_assoc, inv_mul_cancel₀ hc_ne]⟩

private lemma div_prime_factor {M a3 a7 B p : ℕ} (hM : M = 3 ^ a3 * 7 ^ a7 * B)
    (hB : Nat.Coprime B 21) (hp : p.Prime) (hpm : p ∣ M) :
    (p = 3 → 1 ≤ a3 ∧ M / 3 = 3 ^ (a3 - 1) * 7 ^ a7 * B) ∧
    (p = 7 → 1 ≤ a7 → M / 7 = 3 ^ a3 * 7 ^ (a7 - 1) * B) ∧
    (p ≠ 3 → p ≠ 7 → ∃ B', B = p * B' ∧ 0 < B' ∧ M / p = 3 ^ a3 * 7 ^ a7 * B') := by
  have hBpos := (factor_pos hM hB).2
  refine ⟨fun hp3 => ?_, fun _ ha7 => ?_, fun hp3 hp7 => ?_⟩
  · subst hp3
    have ha3 : 1 ≤ a3 := by
      by_contra h0; have hz : a3 = 0 := by omega
      rw [hz, pow_zero, one_mul] at hM
      exact not_dvd_of_coprime_prime (by decide)
        (((by decide : Nat.Coprime 3 7).pow_right a7).mul_right
          (hB.coprime_dvd_right (by decide : 3 ∣ 21)).symm) (hM ▸ hpm)
    refine ⟨ha3, ?_⟩
    rw [hM, show 3 ^ a3 * 7 ^ a7 * B = 3 * (3 ^ (a3 - 1) * 7 ^ a7 * B) by
      conv_lhs => rw [show a3 = (a3 - 1) + 1 by omega, pow_succ]
      ring]; exact Nat.mul_div_right _ (by omega)
  · rw [hM, show 3 ^ a3 * 7 ^ a7 * B = 7 * (3 ^ a3 * 7 ^ (a7 - 1) * B) by
      conv_lhs => rw [show a7 = (a7 - 1) + 1 by omega, pow_succ]
      ring]; exact Nat.mul_div_right _ (by omega)
  · have hc3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr fun h =>
      hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
    have hc7 : Nat.Coprime p 7 := hp.coprime_iff_not_dvd.mpr fun h =>
      hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
    obtain ⟨B', hB'⟩ := ((hc3.pow_right a3).mul_right (hc7.pow_right a7)).dvd_of_dvd_mul_left (hM ▸ hpm)
    refine ⟨B', hB', by by_contra h; rw [Nat.eq_zero_of_not_pos h, mul_zero] at hB'; omega, ?_⟩
    rw [hM, hB', show 3 ^ a3 * 7 ^ a7 * (p * B') = p * (3 ^ a3 * 7 ^ a7 * B') by ring]
    exact Nat.mul_div_right _ hp.pos

/-- Exact tail count of `W_M^{(7, {3, 7})}` on `HD(p, r)`: `6` if `p = 7`, `0` otherwise. -/
lemma w737_tail_count {M a3 a7 B p : ℕ}
    (hM : M = 3 ^ a3 * 7 ^ a7 * B) (ha7 : 1 ≤ a7) (hB : Nat.Coprime B 21)
    (hp : p.Prime) (hpm : p ∣ M) :
    (∑ j : Fin p, if 1 ≤ j.val ∧ inW737Mod a7 B (j.val * (M / p)) then (1 : ℕ) else 0) =
      if p = 7 then 6 else 0 := by
  have hc7B : Nat.Coprime (7 ^ a7) B := (hB.coprime_dvd_right (by decide : 7 ∣ 21)).symm.pow_left a7
  have hBpos := (factor_pos hM hB).2
  have hf := div_prime_factor hM hB hp hpm
  by_cases hp7 : p = 7
  · subst hp7; simp only [ite_true]
    have hq := hf.2.1 rfl ha7
    have hpred : ∀ j : Fin 7, inW737Mod a7 B (j.val * (M / 7)) ↔ 1 ≤ j.val := fun j => by
      unfold inW737Mod; rw [hq]
      refine ⟨fun ⟨_, hnd⟩ => by by_contra h0; exact hnd (by simp [Nat.eq_zero_of_not_pos h0]),
        fun hj1 => ⟨dvd_mul_of_dvd_right (dvd_mul_left B _) _, fun hd => by
          have h7j : 7 ∣ j.val * 3 ^ a3 := (Nat.mul_dvd_mul_iff_left
            (Nat.mul_pos (by positivity) hBpos : 0 < 7 ^ (a7 - 1) * B)).mp (by
              convert hd using 1
              · conv_rhs => rw [show a7 = (a7 - 1) + 1 by omega, pow_succ]
                ring
              · ring)
          have h7 := Nat.le_of_dvd (by omega) (((by decide : Nat.Coprime 7 3).pow_right a3).dvd_of_dvd_mul_right h7j)
          omega⟩⟩
    simp_rw [hpred]; decide
  · simp only [hp7, ite_false]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · rcases h with ⟨_, hBj, hnd⟩; exfalso; apply hnd
      by_cases hp3 : p = 3
      · subst hp3; rw [(hf.1 rfl).2]
        exact dvd_mul_of_dvd_right ((by ring : 3 ^ (a3 - 1) * 7 ^ a7 * B = 3 ^ (a3 - 1) * (7 ^ a7 * B)) ▸ dvd_mul_left _ _) _
      · obtain ⟨B', _, _, hq⟩ := hf.2.2 hp3 hp7
        have h7q : 7 ^ a7 ∣ M / p := by
          rw [hq, show 3 ^ a3 * 7 ^ a7 * B' = 7 ^ a7 * (3 ^ a3 * B') by ring]; exact dvd_mul_right _ _
        exact hc7B.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right h7q _) hBj
    · rfl

/-- Exact coset + target count of `W_M^{(7, {3, 7})}` on `HD(p, r)` is always even. -/
lemma w737_coset_even {M a3 a7 B p r : ℕ}
    (hM : M = 3 ^ a3 * 7 ^ a7 * B) (ha7 : 1 ≤ a7) (hB : Nat.Coprime B 21)
    (hp : p.Prime) (hpm : p ∣ M) :
    2 ∣ (∑ j : Fin p, if inW737Mod a7 B (r + j.val * (M / p)) then 1 else 0) +
        (if inW737Mod a7 B (p * r) then 1 else 0) := by
  have hc3B : Nat.Coprime 3 B := (hB.coprime_dvd_right (by decide : 3 ∣ 21)).symm
  have hc7B : Nat.Coprime 7 B := (hB.coprime_dvd_right (by decide : 7 ∣ 21)).symm
  have hc7pB : Nat.Coprime (7 ^ a7) B := hc7B.pow_left a7
  have hBpos := (factor_pos hM hB).2
  have hf := div_prime_factor hM hB hp hpm
  by_cases hp3 : p = 3
  · subst hp3
    have h7Bq : 7 ^ a7 * B ∣ M / 3 := (hf.1 rfl).2 ▸
      (by ring : 3 ^ (a3 - 1) * 7 ^ a7 * B = 3 ^ (a3 - 1) * (7 ^ a7 * B)) ▸ dvd_mul_left _ _
    have hcos : ∀ j : Fin 3, inW737Mod a7 B (r + j.val * (M / 3)) ↔ inW737Mod a7 B r := fun j => by
      unfold inW737Mod
      rw [Nat.dvd_add_left (dvd_mul_of_dvd_right ((dvd_mul_left B _).trans h7Bq) _),
          Nat.dvd_add_left (dvd_mul_of_dvd_right h7Bq _)]
    have hc37B : Nat.Coprime 3 (7 ^ a7 * B) := ((by decide : Nat.Coprime 3 7).pow_right a7).mul_right hc3B
    have htgt : inW737Mod a7 B (3 * r) ↔ inW737Mod a7 B r :=
      ⟨fun ⟨h1, h2⟩ => ⟨hc3B.symm.dvd_of_dvd_mul_left h1, fun h => h2 (dvd_mul_of_dvd_right h _)⟩,
       fun ⟨h1, h2⟩ => ⟨dvd_mul_of_dvd_right h1 _, fun h => h2 (hc37B.symm.dvd_of_dvd_mul_left h)⟩⟩
    simp_rw [hcos, htgt]; by_cases hr : inW737Mod a7 B r <;> simp [hr]
  · by_cases hp7 : p = 7
    · subst hp7
      have hq := hf.2.1 rfl ha7
      have hBq : B ∣ M / 7 := hq ▸ dvd_mul_left B _
      by_cases hBr : B ∣ r
      · obtain ⟨s, hs⟩ := hBr
        have h7r : 7 ^ a7 * B ∣ 7 * r ↔ 7 ^ (a7 - 1) ∣ s := by
          rw [hs, show 7 * (B * s) = 7 * B * s by ring,
              show 7 ^ a7 * B = 7 * B * 7 ^ (a7 - 1) by
                conv_lhs => rw [show a7 = (a7 - 1) + 1 by omega, pow_succ]
                ring]
          exact Nat.mul_dvd_mul_iff_left (by omega)
        have h7j : ∀ j : Fin 7, 7 ^ a7 * B ∣ r + j.val * (M / 7) ↔
            7 ^ a7 ∣ s + j.val * (3 ^ a3 * 7 ^ (a7 - 1)) := fun j => by
          rw [hs, hq, show B * s + j.val * (3 ^ a3 * 7 ^ (a7 - 1) * B) =
                B * (s + j.val * (3 ^ a3 * 7 ^ (a7 - 1))) by ring,
              show 7 ^ a7 * B = B * 7 ^ a7 by ring]
          exact Nat.mul_dvd_mul_iff_left hBpos
        by_cases h7s : 7 ^ (a7 - 1) ∣ s
        · obtain ⟨t, ht⟩ := h7s
          have htgt : ¬ inW737Mod a7 B (7 * r) := fun h => h.2 (h7r.mpr ⟨t, ht⟩)
          have hcos : ∀ j : Fin 7, inW737Mod a7 B (r + j.val * (M / 7)) ↔ ¬ 7 ∣ t + j.val * 3 ^ a3 := fun j => by
            unfold inW737Mod
            have hBadd : B ∣ r + j.val * (M / 7) := dvd_add ⟨s, hs⟩ (dvd_mul_of_dvd_right hBq _)
            simp only [hBadd, true_and, h7j j, ht]
            have : 7 ^ a7 ∣ 7 ^ (a7 - 1) * t + j.val * (3 ^ a3 * 7 ^ (a7 - 1)) ↔ 7 ∣ t + j.val * 3 ^ a3 := by
              rw [show 7 ^ (a7 - 1) * t + j.val * (3 ^ a3 * 7 ^ (a7 - 1)) =
                      7 ^ (a7 - 1) * (t + j.val * 3 ^ a3) by ring,
                  show 7 ^ a7 = 7 ^ (a7 - 1) * 7 by
                    conv_lhs => rw [show a7 = (a7 - 1) + 1 by omega, pow_succ]]
              exact Nat.mul_dvd_mul_iff_left (by positivity)
            rw [this]
          simp only [htgt, ite_false, add_zero]; simp_rw [hcos]
          have hcard := card_linear_cong_eq_one (p := 7) (s := t) (c := 3 ^ a3)
            (by decide) ((by decide : Nat.Coprime 7 3).pow_right a3)
          have hsum : (∑ j : Fin 7, if ¬ 7 ∣ t + j.val * 3 ^ a3 then 1 else 0) +
              (Finset.univ.filter fun j : Fin 7 => 7 ∣ t + j.val * 3 ^ a3).card = 7 := by
            rw [Finset.card_filter, ← Finset.sum_add_distrib]
            have h1 : ∀ j : Fin 7, (if ¬ 7 ∣ t + j.val * 3 ^ a3 then 1 else 0) +
                (if 7 ∣ t + j.val * 3 ^ a3 then 1 else 0) = 1 := fun j => by split_ifs <;> omega
            simp_rw [h1]; simp
          rw [show (∑ j : Fin 7, if ¬ 7 ∣ t + j.val * 3 ^ a3 then 1 else 0) = 6 by omega]; decide
        · have htgt : inW737Mod a7 B (7 * r) := ⟨dvd_mul_of_dvd_right ⟨s, hs⟩ _, fun h => h7s (h7r.mp h)⟩
          have hcos : ∀ j : Fin 7, inW737Mod a7 B (r + j.val * (M / 7)) := fun j =>
            ⟨dvd_add ⟨s, hs⟩ (dvd_mul_of_dvd_right hBq _), fun h => h7s
              ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)).mp
                ((pow_dvd_pow 7 (Nat.sub_le a7 1)).trans ((h7j j).mp h)))⟩
          simp [htgt, hcos]
      · have htgt : ¬ inW737Mod a7 B (7 * r) := fun h => hBr (hc7B.symm.dvd_of_dvd_mul_left h.1)
        have hcos : ∀ j : Fin 7, ¬ inW737Mod a7 B (r + j.val * (M / 7)) := fun j h =>
          hBr ((Nat.dvd_add_left (dvd_mul_of_dvd_right hBq _)).mp h.1)
        simp [htgt, hcos]
    · obtain ⟨B', hB', hB'pos, hq⟩ := hf.2.2 hp3 hp7
      have hc_p3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr fun h =>
        hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
      have hc_p7 : Nat.Coprime p 7 := hp.coprime_iff_not_dvd.mpr fun h =>
        hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
      have h7q : 7 ^ a7 ∣ M / p := by
        rw [hq, show 3 ^ a3 * 7 ^ a7 * B' = 7 ^ a7 * (3 ^ a3 * B') by ring]; exact dvd_mul_right _ _
      by_cases hB'r : B' ∣ r
      · obtain ⟨s, hs⟩ := hB'r
        have hBadd : ∀ j : Fin p, B ∣ r + j.val * (M / p) ↔ p ∣ s + j.val * (3 ^ a3 * 7 ^ a7) := fun j => by
          rw [hB', hs, hq, show B' * s + j.val * (3 ^ a3 * 7 ^ a7 * B') =
                B' * (s + j.val * (3 ^ a3 * 7 ^ a7)) by ring, show p * B' = B' * p by ring]
          exact Nat.mul_dvd_mul_iff_left hB'pos
        have h7add : ∀ j : Fin p, 7 ^ a7 ∣ r + j.val * (M / p) ↔ 7 ^ a7 ∣ r := fun j =>
          Nat.dvd_add_left (dvd_mul_of_dvd_right h7q _)
        have hcos : ∀ j : Fin p, inW737Mod a7 B (r + j.val * (M / p)) ↔
            p ∣ s + j.val * (3 ^ a3 * 7 ^ a7) ∧ ¬ 7 ^ a7 ∣ r := fun j => by
          unfold inW737Mod; rw [hBadd j]
          exact ⟨fun ⟨hpj, hnd⟩ => ⟨hpj, fun h7r => hnd (hc7pB.mul_dvd_of_dvd_of_dvd ((h7add j).mpr h7r) ((hBadd j).mpr hpj))⟩,
                 fun ⟨hpj, hnd⟩ => ⟨hpj, fun h => hnd ((h7add j).mp ((dvd_mul_right (7 ^ a7) B).trans h))⟩⟩
        have hBpr : B ∣ p * r := by rw [hB', hs, show p * (B' * s) = p * B' * s by ring]; exact dvd_mul_right _ _
        have htgt : inW737Mod a7 B (p * r) ↔ ¬ 7 ^ a7 ∣ r := by
          unfold inW737Mod; simp only [hBpr, true_and]
          exact ⟨fun hnd h7r => hnd (hc7pB.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right h7r _) hBpr),
                 fun hnd h => hnd (hc_p7.symm.pow_left a7 |>.dvd_of_dvd_mul_left ((dvd_mul_right (7 ^ a7) B).trans h))⟩
        simp_rw [hcos, htgt]
        by_cases h7r : 7 ^ a7 ∣ r
        · simp [h7r]
        · simp only [h7r, not_false_eq_true, and_true, ite_true]
          rw [← Finset.card_filter,
              card_linear_cong_eq_one hp ((hc_p3.pow_right a3).mul_right (hc_p7.pow_right a7))]
      · have hB'q : B' ∣ M / p := hq ▸ dvd_mul_left B' _
        have htgt : ¬ inW737Mod a7 B (p * r) := fun h =>
          hB'r ((Nat.mul_dvd_mul_iff_left hp.pos).mp (hB' ▸ h.1))
        have hcos : ∀ j : Fin p, ¬ inW737Mod a7 B (r + j.val * (M / p)) := fun j h =>
          hB'r ((Nat.dvd_add_left (dvd_mul_of_dvd_right hB'q _)).mp ((hB' ▸ dvd_mul_left B' p).trans h.1))
        simp [htgt, hcos]

private lemma w737_vanishes_on_hd {M a3 a7 B p r : ℕ}
    (hM : M = 3 ^ a3 * 7 ^ a7 * B) (ha7 : 1 ≤ a7) (hB : Nat.Coprime B 21)
    (hp : p.Prime) (hpm : p ∣ M) (hr1 : 1 ≤ r) (hr2 : r < M / p) :
    pairF2 M (w737Vec M a7 B) (relVecF2 M (.hd p r hp hpm hr1 hr2)) = 0 := by
  have hMpos := (factor_pos hM hB).1
  set q := M / p; have hq : p * q = M := Nat.mul_div_cancel' hpm
  have hcos_b : ∀ j : Fin p, 1 ≤ (r + j.val * q) % M ∧ (r + j.val * q) % M < M := fun j =>
    ⟨by by_contra h0
        have hqr : q ∣ r := (Nat.dvd_add_left (dvd_mul_left q j.val)).mp
          ((dvd_mul_left q p).trans (hq ▸ Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos h0)))
        exact (not_le_of_gt hr2) (Nat.le_of_dvd (by omega) hqr), Nat.mod_lt _ hMpos⟩
  have hpr_lt : p * r < M := hq ▸ Nat.mul_lt_mul_of_pos_left hr2 hp.pos
  have htail_b : ∀ j : Fin p, 1 ≤ j.val → 1 ≤ j.val * q ∧ j.val * q < M := fun j hj1 =>
    ⟨Nat.mul_pos (by omega) (by omega), hq ▸ Nat.mul_lt_mul_of_pos_right j.isLt (by omega)⟩
  have hind : ∀ (a : ℕ), 1 ≤ a → a < M →
      (∑ i ∈ Finset.Ico 1 M, w737Vec M a7 B i * ((if i = a then (1 : ℤ) else 0 : ℤ) : ZMod 2)) =
        w737Vec M a7 B a := fun a ha1 ha2 => by
    rw [show (∑ i ∈ Finset.Ico 1 M, w737Vec M a7 B i * ((if i = a then (1 : ℤ) else 0 : ℤ) : ZMod 2)) =
        ∑ i ∈ Finset.Ico 1 M, w737Vec M a7 B i * (if i = a then 1 else 0) from
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp]
    exact sum_ico_ind M _ ha1 ha2
  have hval : pairF2 M (w737Vec M a7 B) (relVecF2 M (.hd p r hp hpm hr1 hr2)) =
      (((∑ j : Fin p, if inW737Mod a7 B (r + j.val * q) then 1 else 0) +
        (if inW737Mod a7 B (p * r) then 1 else 0) +
        (∑ j : Fin p, if 1 ≤ j.val ∧ inW737Mod a7 B (j.val * q) then 1 else 0) : ℕ) : ZMod 2) := by
    unfold pairF2 relVecF2 f2Red relVecZ
    simp_rw [Int.cast_sub, Int.cast_sum, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hs1 : (∑ j : Fin p, ∑ i ∈ Finset.Ico 1 M,
        w737Vec M a7 B i * ((if i = (r + j.val * q) % M then (1 : ℤ) else 0 : ℤ) : ZMod 2)) =
        ∑ j : Fin p, if inW737Mod a7 B (r + j.val * q) then (1 : ZMod 2) else 0 :=
      Finset.sum_congr rfl fun j _ => by
        rw [hind _ (hcos_b j).1 (hcos_b j).2]; simp [w737Vec, inW737_mod_iff hM hMpos]
    have hs2 : (∑ i ∈ Finset.Ico 1 M,
        w737Vec M a7 B i * ((if i = (p * r) % M then (1 : ℤ) else 0 : ℤ) : ZMod 2)) =
        if inW737Mod a7 B (p * r) then (1 : ZMod 2) else 0 := by
      rw [hind _ (by rw [Nat.mod_eq_of_lt hpr_lt]; exact Nat.mul_pos hp.pos (by omega))
               (Nat.mod_lt _ hMpos)]
      simp [w737Vec, inW737_mod_iff hM hMpos]
    have hs3 : (∑ i ∈ Finset.Ico 1 M, ∑ j : Fin p,
        w737Vec M a7 B i * ((if 1 ≤ j.val ∧ i = j.val * q then (1 : ℤ) else 0 : ℤ) : ZMod 2)) =
        ∑ j : Fin p, if 1 ≤ j.val ∧ inW737Mod a7 B (j.val * q) then (1 : ZMod 2) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        by_cases hj1 : 1 ≤ j.val
        · simp only [hj1, true_and]
          rw [hind _ (htail_b j hj1).1 (htail_b j hj1).2]
          simp [w737Vec, inW737_iff_inW737Mod hM (htail_b j hj1).2]
        · simp [hj1]
    rw [hs1, hs2, hs3]
    simp only [sub_eq_add_neg, CharTwo.neg_eq, Nat.cast_add, Nat.cast_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      · split_ifs <;> simp
    · exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  rw [hval]
  have hte : 2 ∣ ∑ j : Fin p, if 1 ≤ j.val ∧ inW737Mod a7 B (j.val * q) then 1 else 0 := by
    rw [w737_tail_count hM ha7 hB hp hpm]; split_ifs <;> decide
  exact (ZMod.natCast_eq_zero_iff _ 2).mpr (dvd_add (w737_coset_even hM ha7 hB hp hpm) hte)

/--
**Proved:**
For any `M = 3^{a₃} · 7^{a₇} · B` with `1 ≤ a₇` and `Nat.Coprime B 21`, the mod-`2` pairing of
`w737Vec M a7 B` with every Stickelberger reflection, Hasse–Davenport, and tail-less
Hasse–Davenport generator `g : RelGen M` equals `0 : ZMod 2`.

**Intuition:**
Every reflection pair contributes `0` or `2`, every Hasse–Davenport coset-plus-target has even
count, and the tail contributes `6` for `p = 7` and `0` otherwise.
-/
@[unconditional]
theorem w737_vanishes_on_relGen {M a3 a7 B : ℕ}
    (hM : M = 3 ^ a3 * 7 ^ a7 * B) (ha7 : 1 ≤ a7) (hB : Nat.Coprime B 21) (g : RelGen M) :
    pairF2 M (w737Vec M a7 B) (relVecF2 M g) = 0 := by
  cases g with
  | refl x hx1 hx2 =>
      have hsym : inW737 M a7 B (M - x) ↔ inW737 M a7 B x := by
        rw [inW737_iff_ordMod hM hB (by omega) (by omega),
            inW737_iff_ordMod hM hB hx1 (by omega), ordMod_sub_self (by omega)]
      unfold relVecF2 f2Red relVecZ
      rw [show (fun i => (((if i = x then (1 : ℤ) else 0) + (if i = M - x then 1 else 0) : ℤ) : ZMod 2)) =
          (fun i => if i = x then 1 else 0) + (fun i => if i = M - x then 1 else 0) from
        funext fun _ => by simp only [Pi.add_apply, Int.cast_add]; split_ifs <;> simp,
        pairF2_add]
      unfold pairF2
      rw [sum_ico_ind M _ hx1 (by omega), sum_ico_ind M _ (by omega) (by omega)]
      simp only [w737Vec, hsym]; split_ifs <;> decide
  | hd p r hp hpm hr1 hr2 => exact w737_vanishes_on_hd hM ha7 hB hp hpm hr1 hr2
  | hdNoTail p r hp hpm hr1 hr2 =>
      by_cases hp2 : p = 2
      · subst hp2
        have htail0 := w737_tail_count hM ha7 hB hp hpm
        rw [ite_eq_right (by decide : (2 : ℕ) ≠ 7)] at htail0
        have hq : 2 * (M / 2) = M := Nat.mul_div_cancel' hpm
        have heq : pairF2 M (w737Vec M a7 B) (relVecF2 M (.hdNoTail 2 r hp hpm hr1 hr2)) =
            pairF2 M (w737Vec M a7 B) (relVecF2 M (.hd 2 r hp hpm hr1 hr2)) := by
          unfold pairF2 relVecF2 f2Red relVecZ
          simp only [ite_true, sub_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hz : w737Vec M a7 B i *
              ((∑ j : Fin 2, if 1 ≤ j.val ∧ i = j.val * (M / 2) then (1 : ℤ) else 0 : ℤ) : ZMod 2) = 0 := by
            rw [Int.cast_sum, Finset.mul_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj : 1 ≤ j.val ∧ i = j.val * (M / 2)
            · rcases hj with ⟨hj1, rfl⟩
              have hlt : j.val * (M / 2) < M := by
                have := Nat.mul_lt_mul_of_pos_right j.isLt (by omega : 0 < M / 2)
                omega
              have hnot : ¬ inW737Mod a7 B (j.val * (M / 2)) := fun hin => by
                have hle := Finset.single_le_sum (f := fun j' : Fin 2 =>
                  if 1 ≤ j'.val ∧ inW737Mod a7 B (j'.val * (M / 2)) then 1 else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                simp only [hj1, hin, and_self, ite_true] at hle
                omega
              simp [w737Vec, inW737_iff_inW737Mod hM hlt, hnot]
            · simp [hj]
          simp only [Int.cast_sub, mul_sub, hz, sub_zero]
        rw [heq]; exact w737_vanishes_on_hd hM ha7 hB hp hpm hr1 hr2
      · have heq : relVecZ M (.hdNoTail p r hp hpm hr1 hr2) = relVecZ M (.hd p r hp hpm hr1 hr2) :=
          funext fun _ => by simp [relVecZ, hp2]
        unfold relVecF2; rw [heq]; exact w737_vanishes_on_hd hM ha7 hB hp hpm hr1 hr2

/-- Zero-sum pairs `{x, M - x}` always contribute `0 : ZMod 2` to `W_M^{(7, {3, 7})}`. -/
lemma w737_zero_sum_pair_even {M a3 a7 B x : ℕ}
    (hM : M = 3 ^ a3 * 7 ^ a7 * B) (hB : Nat.Coprime B 21) (hx1 : 1 ≤ x) (hx2 : x < M) :
    w737Vec M a7 B x + w737Vec M a7 B (M - x) = 0 := by
  have hsym : inW737 M a7 B (M - x) ↔ inW737 M a7 B x := by
    rw [inW737_iff_ordMod hM hB (by omega) (by omega), inW737_iff_ordMod hM hB hx1 hx2,
        ordMod_sub_self (by omega)]
  simp only [w737Vec, hsym]; split_ifs <;> decide

/--
**Proved:**
For every `k ≥ 1` and every unit `u ∈ (ZMod (70k))ˣ`, the characteristic vector of
`u · (k · a₇₀) mod 70k` lies neither in `relSpanF2 (70 * k)` (mod-`2` span of all `R`, `HD`, and
`HD_notail` generators) nor in `relSpanZ (70 * k)` (their `ℤ`-span).

**Intuition:**
The functional `W_{70k}^{(7, {3, 7})}` vanishes on the entire relation span while evaluating to
`1 mod 2` on every Galois translate of `k · a₇₀`, obstructing every lift simultaneously.
-/
@[unconditional]
theorem u_ka70_not_in_relSpanF2_and_relSpanZ {k : ℕ} (hk : 1 ≤ k) (u : (ZMod (70 * k))ˣ) :
    f2Red (charVecModZ (70 * k) (scaleMod (70 * k) (u : ZMod (70 * k)).val (ka70 k))) ∉
      relSpanF2 (70 * k) ∧
    charVecModZ (70 * k) (scaleMod (70 * k) (u : ZMod (70 * k)).val (ka70 k)) ∉
      relSpanZ (70 * k) := by
  obtain ⟨a3, a7, B, hM, ha7, hB⟩ := exists_factor_3_7 (M := 70 * k) (by omega) (by omega)
  have hvan : ∀ v ∈ relSpanF2 (70 * k), pairF2 (70 * k) (w737Vec (70 * k) a7 B) v = 0 := fun v hv =>
    Submodule.span_induction (by rintro _ ⟨g, rfl⟩; exact w737_vanishes_on_relGen hM ha7 hB g)
      (by unfold pairF2; simp) (fun _ _ _ _ hx hy => by rw [pairF2_add, hx, hy, add_zero])
      (fun _ _ _ hx => by rw [pairF2_smul, hx, mul_zero]) hv
  have hu : Nat.Coprime (u : ZMod (70 * k)).val (70 * k) := zmod_unit_coprime (by omega) u
  have hnz : ∀ j : Fin 6, 1 ≤ scaleMod (70 * k) (u : ZMod (70 * k)).val (ka70 k) j % (70 * k) ∧
      scaleMod (70 * k) (u : ZMod (70 * k)).val (ka70 k) j % (70 * k) < 70 * k := fun j => by
    unfold scaleMod ka70; rw [Nat.mod_mod]
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    by_contra h0
    have hd := hu.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos h0))
    rw [show 70 * k = k * 70 by ring] at hd
    have h70 : 70 ∣ a70 j := (Nat.mul_dvd_mul_iff_left (by omega : 0 < k)).mp hd
    fin_cases j <;> simp [a70] at h70
  have hpair : pairF2 (70 * k) (w737Vec (70 * k) a7 B)
      (f2Red (charVecModZ (70 * k) (scaleMod (70 * k) (u : ZMod (70 * k)).val (ka70 k)))) = 1 := by
    rw [pairF2_charVecMod _ _ _ hnz]
    simpa [scaleMod, Nat.mod_mod] using w737_pair_u_ka70 u hk hM ha7 hB
  have hnotF2 : f2Red (charVecModZ (70 * k)
      (scaleMod (70 * k) (u : ZMod (70 * k)).val (ka70 k))) ∉ relSpanF2 (70 * k) := fun hm =>
    (by decide : (1 : ZMod 2) ≠ 0) (hpair ▸ hvan _ hm)
  have hred : ∀ v ∈ relSpanZ (70 * k), f2Red v ∈ relSpanF2 (70 * k) := fun v hv =>
    Submodule.span_induction (by rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨g, rfl⟩)
      (by rw [show f2Red 0 = 0 from funext fun _ => by simp [f2Red]]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy => by
        rw [show f2Red (x + y) = f2Red x + f2Red y from funext fun _ => by simp [f2Red]]
        exact Submodule.add_mem _ hx hy)
      (fun c x _ hx => by
        rw [show f2Red (c • x) = (c : ZMod 2) • f2Red x from funext fun _ => by simp [f2Red]]
        exact Submodule.smul_mem _ _ hx) hv
  exact ⟨hnotF2, fun hZ => hnotF2 (hred _ hZ)⟩

/-! ## Part 4 — Exact Classic Failure Laws for `w_{M,5}`, `w_{M,7}`, and `w_{M,53}` -/

/-- Support indicator `w_{M,p}(x) = 1` iff `x ∈ {1, …, M - 1}` and `ord_M(x) = p`. -/
def inWp (M p x : ℕ) : Prop := 1 ≤ x ∧ x < M ∧ ordMod M x = p
instance (M p x : ℕ) : Decidable (inWp M p x) := by unfold inWp; infer_instance
def wpCount (M p : ℕ) {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, if inWp M p (a i % M) then 1 else 0

/-- Base `H4` breaking witnesses lifted for `2 ∣ k` (`M/20`), `3 ∣ k` (`M/30`), and `3 ∣ k` (`M/42`). -/
def brk20_5 : Fin 4 → ℕ := ![4, 1, 17, 18]
def brk30_5 : Fin 4 → ℕ := ![6, 5, 20, 29]
def brk42_7 : Fin 4 → ℕ := ![6, 1, 37, 40]

lemma base_breakers_valid :
    (isHodge 20 2 brk20_5 ∧ pairFree 20 brk20_5 ∧ wpCount 20 5 brk20_5 = 1) ∧
    (isHodge 30 2 brk30_5 ∧ pairFree 30 brk30_5 ∧ wpCount 30 5 brk30_5 = 1) ∧
    (isHodge 42 2 brk42_7 ∧ pairFree 42 brk42_7 ∧ wpCount 42 7 brk42_7 = 1) :=
  ⟨⟨(isHodgeBool_eq_true_iff 20 2 brk20_5).mp (by decide),
    (pairFreeBool_eq_true_iff 20 brk20_5).mp (by decide), by decide⟩,
   ⟨(isHodgeBool_eq_true_iff 30 2 brk30_5).mp (by decide),
    (pairFreeBool_eq_true_iff 30 brk30_5).mp (by decide), by decide⟩,
   ⟨(isHodgeBool_eq_true_iff 42 2 brk42_7).mp (by decide),
    (pairFreeBool_eq_true_iff 42 brk42_7).mp (by decide), by decide⟩⟩

/-- Generic `HD(p, M / p²)` (= `HD_notail(p, M / p²)`) breaker for `w_{M,p}` when `p² ∣ M`. -/
lemma wp_hd_breaker_count {M p : ℕ} (hMpos : 0 < M) (hp : p.Prime) (hsq : p * p ∣ M) :
    let q := M / p; let r := M / (p * p)
    1 ≤ r ∧ r < q ∧
    (∑ j : Fin p, if inWp M p ((r + j.val * q) % M) then 1 else 0) +
    (if inWp M p ((p * r) % M) then 1 else 0) +
    (∑ j : Fin p, if 1 ≤ j.val ∧ inWp M p (j.val * q) then 1 else 0) = p := by
  obtain ⟨t, ht⟩ := hsq
  have htpos : 0 < t := by by_contra h; rw [Nat.eq_zero_of_not_pos h, mul_zero] at ht; omega
  have hq : M / p = p * t := by
    rw [ht, show p * p * t = p * (p * t) by ring]; exact Nat.mul_div_right _ hp.pos
  have hr : M / (p * p) = t := by rw [ht]; exact Nat.mul_div_right _ (Nat.mul_pos hp.pos hp.pos)
  dsimp only; rw [hq, hr]
  refine ⟨htpos, by nlinarith [hp.two_le], ?_⟩
  have hcos0 : ∀ j : Fin p, ¬ inWp M p ((t + j.val * (p * t)) % M) := fun j ⟨_, _, ho⟩ => by
    have hcp : Nat.Coprime p (1 + j.val * p) :=
      hp.coprime_iff_not_dvd.mpr fun h => hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_left p j.val)).mp h)
    have hcop : Nat.Coprime (1 + j.val * p) (p * p) := (hcp.mul_left hcp).symm
    have hg : Nat.gcd (t + j.val * (p * t)) M = t := by
      rw [show t + j.val * (p * t) = t * (1 + j.val * p) by ring,
          ht, show p * p * t = t * (p * p) by ring, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    have hord : ordMod M ((t + j.val * (p * t)) % M) = p * p := by
      unfold ordMod; rw [Nat.mod_mod, gcd_mod_left, hg, ht, Nat.mul_div_cancel _ htpos]
    exact hp.ne_one (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [hord] using ho))
  have hpr : inWp M p ((p * t) % M) := by
    have hlt : p * t < M := by rw [ht]; nlinarith [hp.two_le]
    rw [Nat.mod_eq_of_lt hlt]
    refine ⟨Nat.mul_pos hp.pos htpos, hlt, ?_⟩
    unfold ordMod
    rw [Nat.mod_eq_of_lt hlt, ht, show p * p * t = (p * t) * p by ring,
        show Nat.gcd (p * t) ((p * t) * p) = p * t from Nat.gcd_eq_left (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos htpos)]
  have htail : ∀ j : Fin p, 1 ≤ j.val → inWp M p (j.val * (p * t)) := fun j hj1 => by
    have hlt : j.val * (p * t) < M := by
      rw [ht, show p * p * t = p * (p * t) by ring]
      exact Nat.mul_lt_mul_of_pos_right j.isLt (Nat.mul_pos hp.pos htpos)
    have hcop : Nat.Coprime j.val p :=
      (hp.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt j.isLt) (Nat.le_of_dvd (by omega) h)).symm
    refine ⟨Nat.mul_pos (by omega) (Nat.mul_pos hp.pos htpos), hlt, ?_⟩
    unfold ordMod
    rw [Nat.mod_eq_of_lt hlt, ht, show j.val * (p * t) = (p * t) * j.val by ring,
        show p * p * t = (p * t) * p by ring, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one,
        Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos htpos)]
  simp only [hcos0, ite_false, Finset.sum_const_zero, zero_add, hpr, ite_true]
  have hsum : (∑ j : Fin p, if 1 ≤ j.val ∧ inWp M p (j.val * (p * t)) then 1 else 0) = p - 1 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [show (∑ j : Fin p, if 1 ≤ j.val ∧ inWp M p (j.val * (p * t)) then 1 else 0) =
        (Finset.univ.filter fun j : Fin p => j.val ≠ 0).card by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun j _ => by
        by_cases hj : j.val = 0
        · simp [hj]
        · simp [hj, htail j (by omega), show 1 ≤ j.val by omega]]
    rw [show (Finset.univ.filter fun j : Fin p => j.val ≠ 0) = Finset.univ.erase (0 : Fin p) by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true, ne_eq, Fin.ext_iff, Fin.val_zero],
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hsum]; have := hp.two_le; omega

/-- Arithmetic equivalences underlying the three classic survival laws. -/
lemma classic_law_iff (k : ℕ) :
    (Nat.Coprime k 30 ↔ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧ ¬ (5 ∣ k)) ∧
    (Nat.Coprime k 21 ↔ ¬ (3 ∣ k) ∧ ¬ (7 ∣ k)) ∧
    (Nat.Coprime k 10 ∧ ¬ (9 ∣ k) ↔ ¬ (2 ∣ k) ∧ ¬ (5 ∣ k) ∧ ¬ (9 ∣ k)) := by
  have hc : ∀ p : ℕ, p.Prime → (Nat.Coprime k p ↔ ¬ p ∣ k) := fun p hp =>
    ⟨fun h => not_dvd_of_coprime_prime hp h.symm, fun hnd => (hp.coprime_iff_not_dvd.mpr hnd).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num, Nat.coprime_mul_iff_right,
        Nat.coprime_mul_iff_right, hc 2 (by decide), hc 3 (by decide), hc 5 (by decide)]
  · rw [show (21 : ℕ) = 3 * 7 by norm_num, Nat.coprime_mul_iff_right,
        hc 3 (by decide), hc 7 (by decide)]
  · rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.coprime_mul_iff_right,
        hc 2 (by decide), hc 5 (by decide), and_assoc]

/--
**Proved:**
For every `k ≥ 1`, whenever a prime condition in `Nat.Coprime k 30` (for `w_{M,5}`),
`Nat.Coprime k 21` (for `w_{M,7}`), or `Nat.Coprime k 10 ∧ ¬ 9 ∣ k` (for `w_{M,53}` with `3 ∣ k`)
fails at `M = 70k`, there exists an explicit pair-free `isHodge (70 * k) 2` 4-tuple or an
explicit Hasse–Davenport relation on which the corresponding functional evaluates to an odd count.

**Intuition:**
Shows that every single-order functional `w_{M,5}`, `w_{M,7}`, and `w_{M,53}` fails as soon as a
forbidden prime factor enters `k`, via either a lifted 4-tuple or a `p² ∣ M` Hasse–Davenport
relation.
-/
@[unconditional]
theorem classic_failure_witnesses {k : ℕ} (hk : 1 ≤ k) :
    ((2 ∣ k → ∃ s : Fin 4 → ℕ, isHodge (70 * k) 2 s ∧ pairFree (70 * k) s ∧ wpCount (70 * k) 5 s = 1) ∧
     (3 ∣ k → ∃ s : Fin 4 → ℕ, isHodge (70 * k) 2 s ∧ pairFree (70 * k) s ∧ wpCount (70 * k) 5 s = 1) ∧
     (5 ∣ k → ∃ r, 1 ≤ r ∧ r < 70 * k / 5 ∧
        (∑ j : Fin 5, if inWp (70 * k) 5 ((r + j.val * (70 * k / 5)) % (70 * k)) then 1 else 0) +
        (if inWp (70 * k) 5 ((5 * r) % (70 * k)) then 1 else 0) +
        (∑ j : Fin 5, if 1 ≤ j.val ∧ inWp (70 * k) 5 (j.val * (70 * k / 5)) then 1 else 0) = 5)) ∧
    ((3 ∣ k → ∃ s : Fin 4 → ℕ, isHodge (70 * k) 2 s ∧ pairFree (70 * k) s ∧ wpCount (70 * k) 7 s = 1) ∧
     (7 ∣ k → ∃ r, 1 ≤ r ∧ r < 70 * k / 7 ∧
        (∑ j : Fin 7, if inWp (70 * k) 7 ((r + j.val * (70 * k / 7)) % (70 * k)) then 1 else 0) +
        (if inWp (70 * k) 7 ((7 * r) % (70 * k)) then 1 else 0) +
        (∑ j : Fin 7, if 1 ≤ j.val ∧ inWp (70 * k) 7 (j.val * (70 * k / 7)) then 1 else 0) = 7)) ∧
    (3 ∣ k →
      (2 ∣ k → ∃ s : Fin 4 → ℕ, isHodge (70 * k) 2 s ∧ pairFree (70 * k) s ∧
         wpCount (70 * k) 5 s + wpCount (70 * k) 3 s = 1) ∧
      (5 ∣ k → ∃ r, 1 ≤ r ∧ r < 70 * k / 5 ∧
         ((∑ j : Fin 5, if inWp (70 * k) 5 ((r + j.val * (70 * k / 5)) % (70 * k)) then 1 else 0) +
          (if inWp (70 * k) 5 ((5 * r) % (70 * k)) then 1 else 0) +
          (∑ j : Fin 5, if 1 ≤ j.val ∧ inWp (70 * k) 5 (j.val * (70 * k / 5)) then 1 else 0)) % 2 = 1) ∧
      (9 ∣ k → ∃ r, 1 ≤ r ∧ r < 70 * k / 3 ∧
         ((∑ j : Fin 3, if inWp (70 * k) 3 ((r + j.val * (70 * k / 3)) % (70 * k)) then 1 else 0) +
          (if inWp (70 * k) 3 ((3 * r) % (70 * k)) then 1 else 0) +
          (∑ j : Fin 3, if 1 ≤ j.val ∧ inWp (70 * k) 3 (j.val * (70 * k / 3)) then 1 else 0)) % 2 = 1)) := by
  have hlift_wp : ∀ {m p c n : ℕ} {a : Fin n → ℕ}, 0 < c →
      wpCount (c * m) p (fun i => c * a i) = wpCount m p a := fun {m p c n a} hc =>
    Finset.sum_congr rfl fun i _ => by
      have hiff : inWp (c * m) p ((c * a i) % (c * m)) ↔ inWp m p (a i % m) := by
        unfold inWp
        rw [Nat.mul_mod_mul_left, show c * m = m * c by ring, ordMod_mul_lift hc]
        exact ⟨fun ⟨h1, h2, h3⟩ =>
          ⟨by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h1; omega,
           (Nat.mul_lt_mul_left hc).mp (by rw [mul_comm m c] at h2; exact h2), h3⟩,
          fun ⟨h1, h2, h3⟩ =>
            ⟨Nat.mul_pos hc h1, by rw [show m * c = c * m by ring]; exact Nat.mul_lt_mul_of_pos_left h2 hc, h3⟩⟩
      simp [hiff]
  obtain ⟨⟨h20h, h20pf, h20w⟩, ⟨h30h, h30pf, h30w⟩, ⟨h42h, h42pf, h42w⟩⟩ := base_breakers_valid
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, fun _ => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    refine ⟨fun i => (7 * t) * brk20_5 i, ?_, ?_, ?_⟩
    · rw [show 70 * (2 * t) = (7 * t) * 20 by ring]; exact isHodge_mul_lift (by omega) h20h
    · rw [show 70 * (2 * t) = (7 * t) * 20 by ring]; exact pairFree_mul_lift (by omega) h20pf
    · rw [show 70 * (2 * t) = (7 * t) * 20 by ring, hlift_wp (by omega), h20w]
  · rintro ⟨t, rfl⟩
    refine ⟨fun i => (7 * t) * brk30_5 i, ?_, ?_, ?_⟩
    · rw [show 70 * (3 * t) = (7 * t) * 30 by ring]; exact isHodge_mul_lift (by omega) h30h
    · rw [show 70 * (3 * t) = (7 * t) * 30 by ring]; exact pairFree_mul_lift (by omega) h30pf
    · rw [show 70 * (3 * t) = (7 * t) * 30 by ring, hlift_wp (by omega), h30w]
  · rintro ⟨t, rfl⟩
    exact ⟨_, wp_hd_breaker_count (p := 5) (by omega) (by decide) ⟨14 * t, by ring⟩⟩
  · rintro ⟨t, rfl⟩
    refine ⟨fun i => (5 * t) * brk42_7 i, ?_, ?_, ?_⟩
    · rw [show 70 * (3 * t) = (5 * t) * 42 by ring]; exact isHodge_mul_lift (by omega) h42h
    · rw [show 70 * (3 * t) = (5 * t) * 42 by ring]; exact pairFree_mul_lift (by omega) h42pf
    · rw [show 70 * (3 * t) = (5 * t) * 42 by ring, hlift_wp (by omega), h42w]
  · rintro ⟨t, rfl⟩
    exact ⟨_, wp_hd_breaker_count (p := 7) (by omega) (by decide) ⟨10 * t, by ring⟩⟩
  · rintro ⟨t, rfl⟩
    refine ⟨fun i => (7 * t) * brk20_5 i, ?_, ?_, ?_⟩
    · rw [show 70 * (2 * t) = (7 * t) * 20 by ring]; exact isHodge_mul_lift (by omega) h20h
    · rw [show 70 * (2 * t) = (7 * t) * 20 by ring]; exact pairFree_mul_lift (by omega) h20pf
    · rw [show 70 * (2 * t) = (7 * t) * 20 by ring, hlift_wp (by omega), hlift_wp (by omega),
          h20w, show wpCount 20 3 brk20_5 = 0 by decide]
  · rintro ⟨t, rfl⟩
    obtain ⟨h1, h2, hc⟩ := wp_hd_breaker_count (p := 5) (M := 70 * (5 * t)) (by omega) (by decide) ⟨14 * t, by ring⟩
    exact ⟨_, h1, h2, by rw [hc]⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨h1, h2, hc⟩ := wp_hd_breaker_count (p := 3) (M := 70 * (9 * t)) (by omega) (by decide) ⟨70 * t, by ring⟩
    exact ⟨_, h1, h2, by rw [hc]⟩

/-! ## Part 5 — Sharp Contrast Controls (`{3, 5}`, `{3, 11}`) and `17`-Modulus Ledger -/

/-- General `{3, q}` analog support `W_M^{(q, {3, q})}` for `M = 3^{a₃} · q^{a_q} · B`. -/
def inW3q (M q a3 aq x : ℕ) : Prop := 1 ≤ x ∧ x < M ∧ q ∣ ordMod M x ∧ ordMod M x ∣ 3 ^ a3 * q ^ aq
instance (M q a3 aq x : ℕ) : Decidable (inW3q M q a3 aq x) := by unfold inW3q; infer_instance
def w3qCount (M q a3 aq : ℕ) (a : Fin 4 → ℕ) : ℕ :=
  ∑ i : Fin 4, if inW3q M q a3 aq (a i % M) then 1 else 0

def brk15_535 : Fin 4 → ℕ := ![3, 4, 10, 13]
def S1_66 : Fin 4 → ℕ := ![2, 32, 33, 65]
def S2_66 : Fin 4 → ℕ := ![8, 50, 33, 41]
def S3_66 : Fin 4 → ℕ := ![44, 62, 1, 25]
def npf210 : Fin 4 → ℕ := ![1, 209, 30, 180]

/--
**Proved:**
Certifies the four sharp contrast controls: the `{3, 5}` analog has odd counts `3` on
`brk15_535` (`M = 15`) and `1` on `brk20_5` (`M = 20`); the `{3, 11}` analog has odd count `1` on
`S3_66` (`M = 66`) inside the exact `ℤ`-identity
`S₁ + S₂ + S₃ = 2 · a₃₃ + R(1) + R(25) + R(33)` on `{1, …, 65}`; and the non-pair-free control
`npf210 = (1, 209, 30, 180)` at `M = 210` is `isHodge 210 2` with even count `2` on
`W_{210}^{(7, {3, 7})}`.

**Intuition:**
Confirms that the prime `7` in `W_M^{(7, {3, 7})}` is genuinely special—replacing `7` by `5` or
`11` breaks the obstruction immediately on explicit pair-free `H4` tuples.
-/
@[unconditional]
theorem contrast_controls_and_m66_identity :
    (isHodge 15 2 brk15_535 ∧ pairFree 15 brk15_535 ∧ w3qCount 15 5 1 1 brk15_535 = 3) ∧
    (isHodge 20 2 brk20_5 ∧ pairFree 20 brk20_5 ∧ w3qCount 20 5 0 1 brk20_5 = 1) ∧
    (isHodge 66 2 S1_66 ∧ pairFree 66 S1_66 ∧
     isHodge 66 2 S2_66 ∧ pairFree 66 S2_66 ∧
     isHodge 66 2 S3_66 ∧ pairFree 66 S3_66 ∧
     w3qCount 66 11 1 1 S3_66 = 1 ∧
     ∀ i : ℕ, 1 ≤ i → i < 66 →
       charVecModZ 66 S1_66 i + charVecModZ 66 S2_66 i + charVecModZ 66 S3_66 i =
         charVecModZ 66 a33_2 i +
         relVecZ 66 (.refl 1 (by decide) (by decide)) i +
         relVecZ 66 (.refl 25 (by decide) (by decide)) i +
         relVecZ 66 (.refl 33 (by decide) (by decide)) i) ∧
    (isHodge 210 2 npf210 ∧ ¬ pairFree 210 npf210 ∧ w3qCount 210 7 1 1 npf210 = 2) := by
  have hcheck : ∀ i ∈ List.range 66, 1 ≤ i →
      charVecModZ 66 S1_66 i + charVecModZ 66 S2_66 i + charVecModZ 66 S3_66 i =
        charVecModZ 66 a33_2 i +
        relVecZ 66 (.refl 1 (by decide) (by decide)) i +
        relVecZ 66 (.refl 25 (by decide) (by decide)) i +
        relVecZ 66 (.refl 33 (by decide) (by decide)) i := by decide
  exact ⟨⟨(isHodgeBool_eq_true_iff 15 2 brk15_535).mp (by decide),
          (pairFreeBool_eq_true_iff 15 brk15_535).mp (by decide), by decide⟩,
         ⟨(isHodgeBool_eq_true_iff 20 2 brk20_5).mp (by decide),
          (pairFreeBool_eq_true_iff 20 brk20_5).mp (by decide), by decide⟩,
         ⟨(isHodgeBool_eq_true_iff 66 2 S1_66).mp (by decide),
          (pairFreeBool_eq_true_iff 66 S1_66).mp (by decide),
          (isHodgeBool_eq_true_iff 66 2 S2_66).mp (by decide),
          (pairFreeBool_eq_true_iff 66 S2_66).mp (by decide),
          (isHodgeBool_eq_true_iff 66 2 S3_66).mp (by decide),
          (pairFreeBool_eq_true_iff 66 S3_66).mp (by decide), by decide,
          fun i hi1 hi2 => hcheck i (List.mem_range.mpr hi2) hi1⟩,
         ⟨(isHodgeBool_eq_true_iff 210 2 npf210).mp (by decide),
          fun h => (h 0 1 (by decide)) (by decide), by decide⟩⟩

/-- The `17` moduli `k` (`M = 70..2450`) externally checked by exhaustive enumeration over
    all `isHodge M 2` 4-tuples. -/
def m70kTestedKs : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 20, 21, 30, 35]

/--
**Proved:**
Verifies the length (`17`), endpoints (`1` and `35`), positivity, and exact classic-law filter
subsets `[1, 7]`, `[1, 2, 4, 5, 8, 10, 20]`, and `[3, 21]` on `m70kTestedKs`.

**Intuition:**
Records the exact arithmetic index table matching the external `M = 70..2450` exhaustive 4-tuple
check against the proved coprimality survival laws.
-/
@[unconditional]
theorem m70k_ledger_exact_summary :
    m70kTestedKs.length = 17 ∧ m70kTestedKs.head? = some 1 ∧ m70kTestedKs.getLast? = some 35 ∧
    (∀ k ∈ m70kTestedKs, 1 ≤ k) ∧
    m70kTestedKs.filter (fun k => Nat.gcd k 30 == 1) = [1, 7] ∧
    m70kTestedKs.filter (fun k => Nat.gcd k 21 == 1) = [1, 2, 4, 5, 8, 10, 20] ∧
    m70kTestedKs.filter (fun k => k % 3 == 0 && Nat.gcd k 10 == 1 && k % 9 != 0) = [3, 21] := by
  decide

/-! ## Part 6 — Master Theorem -/

/--
**Proved:**
Unconditional master theorem combining:
1. Universal `∀ k ≥ 1` congruence-vs-order equivalence, Galois invariance, `R`/`HD`/`HD_notail`
   vanishing, and `span_{𝔽₂}` / `span_ℤ` exclusion of `u · (k · a₇₀)` via `W_{70k}^{(7, {3, 7})}`.
2. Exact classic failure laws and universal breaking witnesses for `w_{M,5}`, `w_{M,7}`, and
   `w_{M,53}` (`3 ∣ k`).
3. Sharp contrast controls (`{3, 5}` at `M = 15, 20`; `{3, 11}` at `M = 66` inside the exact
   `ℤ`-lift of `2 · a₃₃`; non-pair-free control at `M = 210` with even count `2`) and the exact
   `17`-modulus `m70kTestedKs` ledger (`M = 70..2450`, full `isHodge M 2` exhaustion checked
   externally).

**Intuition:**
Captures the exact dichotomy between the brittle single-order functionals and the universally
surviving composite support `W_M^{(7, {3, 7})}` across the `M = 70k` cover tower.
-/
@[unconditional]
theorem hodge_m70k_universal_f2_obstruction_dichotomy_master :
    (∀ M a3 a7 B x : ℕ, M = 3 ^ a3 * 7 ^ a7 * B → Nat.Coprime B 21 → 1 ≤ x → x < M →
      (inW737 M a7 B x ↔ 7 ∣ ordMod M x ∧ ordMod M x ∣ 3 ^ a3 * 7 ^ a7)) ∧
    (∀ M a3 a7 B : ℕ, ∀ u : (ZMod M)ˣ, ∀ x : ℕ,
      M = 3 ^ a3 * 7 ^ a7 * B → Nat.Coprime B 21 → 1 ≤ x → x < M →
      (inW737 M a7 B (((u : ZMod M).val * x) % M) ↔ inW737 M a7 B x)) ∧
    (∀ M a3 a7 B : ℕ, M = 3 ^ a3 * 7 ^ a7 * B → 1 ≤ a7 → Nat.Coprime B 21 →
      ∀ g : RelGen M, pairF2 M (w737Vec M a7 B) (relVecF2 M g) = 0) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ u : (ZMod (70 * k))ˣ,
      f2Red (charVecModZ (70 * k) (scaleMod (70 * k) (u : ZMod (70 * k)).val (ka70 k))) ∉
        relSpanF2 (70 * k) ∧
      charVecModZ (70 * k) (scaleMod (70 * k) (u : ZMod (70 * k)).val (ka70 k)) ∉
        relSpanZ (70 * k)) ∧
    (∀ k : ℕ,
      (Nat.Coprime k 30 ↔ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧ ¬ (5 ∣ k)) ∧
      (Nat.Coprime k 21 ↔ ¬ (3 ∣ k) ∧ ¬ (7 ∣ k)) ∧
      (Nat.Coprime k 10 ∧ ¬ (9 ∣ k) ↔ ¬ (2 ∣ k) ∧ ¬ (5 ∣ k) ∧ ¬ (9 ∣ k))) ∧
    (∀ k : ℕ, 1 ≤ k →
      ((2 ∣ k → ∃ s : Fin 4 → ℕ, isHodge (70 * k) 2 s ∧ pairFree (70 * k) s ∧ wpCount (70 * k) 5 s = 1) ∧
       (3 ∣ k → ∃ s : Fin 4 → ℕ, isHodge (70 * k) 2 s ∧ pairFree (70 * k) s ∧ wpCount (70 * k) 5 s = 1) ∧
       (5 ∣ k → ∃ r, 1 ≤ r ∧ r < 70 * k / 5 ∧
          (∑ j : Fin 5, if inWp (70 * k) 5 ((r + j.val * (70 * k / 5)) % (70 * k)) then 1 else 0) +
          (if inWp (70 * k) 5 ((5 * r) % (70 * k)) then 1 else 0) +
          (∑ j : Fin 5, if 1 ≤ j.val ∧ inWp (70 * k) 5 (j.val * (70 * k / 5)) then 1 else 0) = 5)) ∧
      ((3 ∣ k → ∃ s : Fin 4 → ℕ, isHodge (70 * k) 2 s ∧ pairFree (70 * k) s ∧ wpCount (70 * k) 7 s = 1) ∧
       (7 ∣ k → ∃ r, 1 ≤ r ∧ r < 70 * k / 7 ∧
          (∑ j : Fin 7, if inWp (70 * k) 7 ((r + j.val * (70 * k / 7)) % (70 * k)) then 1 else 0) +
          (if inWp (70 * k) 7 ((7 * r) % (70 * k)) then 1 else 0) +
          (∑ j : Fin 7, if 1 ≤ j.val ∧ inWp (70 * k) 7 (j.val * (70 * k / 7)) then 1 else 0) = 7)) ∧
      (3 ∣ k →
        (2 ∣ k → ∃ s : Fin 4 → ℕ, isHodge (70 * k) 2 s ∧ pairFree (70 * k) s ∧
           wpCount (70 * k) 5 s + wpCount (70 * k) 3 s = 1) ∧
        (5 ∣ k → ∃ r, 1 ≤ r ∧ r < 70 * k / 5 ∧
           ((∑ j : Fin 5, if inWp (70 * k) 5 ((r + j.val * (70 * k / 5)) % (70 * k)) then 1 else 0) +
            (if inWp (70 * k) 5 ((5 * r) % (70 * k)) then 1 else 0) +
            (∑ j : Fin 5, if 1 ≤ j.val ∧ inWp (70 * k) 5 (j.val * (70 * k / 5)) then 1 else 0)) % 2 = 1) ∧
        (9 ∣ k → ∃ r, 1 ≤ r ∧ r < 70 * k / 3 ∧
           ((∑ j : Fin 3, if inWp (70 * k) 3 ((r + j.val * (70 * k / 3)) % (70 * k)) then 1 else 0) +
            (if inWp (70 * k) 3 ((3 * r) % (70 * k)) then 1 else 0) +
            (∑ j : Fin 3, if 1 ≤ j.val ∧ inWp (70 * k) 3 (j.val * (70 * k / 3)) then 1 else 0)) % 2 = 1))) ∧
    (isHodge 15 2 brk15_535 ∧ pairFree 15 brk15_535 ∧ w3qCount 15 5 1 1 brk15_535 = 3) ∧
    (isHodge 20 2 brk20_5 ∧ pairFree 20 brk20_5 ∧ w3qCount 20 5 0 1 brk20_5 = 1) ∧
    (isHodge 66 2 S3_66 ∧ pairFree 66 S3_66 ∧ w3qCount 66 11 1 1 S3_66 = 1) ∧
    (isHodge 210 2 npf210 ∧ ¬ pairFree 210 npf210 ∧ w3qCount 210 7 1 1 npf210 = 2) ∧
    (m70kTestedKs.length = 17 ∧
     m70kTestedKs.filter (fun k => Nat.gcd k 30 == 1) = [1, 7] ∧
     m70kTestedKs.filter (fun k => Nat.gcd k 21 == 1) = [1, 2, 4, 5, 8, 10, 20] ∧
     m70kTestedKs.filter (fun k => k % 3 == 0 && Nat.gcd k 10 == 1 && k % 9 != 0) = [3, 21]) :=
  ⟨fun _ _ _ _ _ hM hB hx1 hx2 => inW737_iff_ordMod hM hB hx1 hx2,
   fun _ _ _ _ u _ hM hB hx1 hx2 => inW737_galois_unit u hM hB hx1 hx2,
   fun _ _ _ _ hM ha7 hB g => w737_vanishes_on_relGen hM ha7 hB g,
   fun _ hk u => u_ka70_not_in_relSpanF2_and_relSpanZ hk u,
   classic_law_iff,
   fun _ hk => classic_failure_witnesses hk,
   contrast_controls_and_m66_identity.1,
   contrast_controls_and_m66_identity.2.1,
   ⟨contrast_controls_and_m66_identity.2.2.1.2.2.2.2.1,
    contrast_controls_and_m66_identity.2.2.1.2.2.2.2.2.1,
    contrast_controls_and_m66_identity.2.2.1.2.2.2.2.2.2.1⟩,
   contrast_controls_and_m66_identity.2.2.2,
   ⟨m70k_ledger_exact_summary.1,
    m70k_ledger_exact_summary.2.2.2.2.1,
    m70k_ledger_exact_summary.2.2.2.2.2.1,
    m70k_ledger_exact_summary.2.2.2.2.2.2⟩⟩

end UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
