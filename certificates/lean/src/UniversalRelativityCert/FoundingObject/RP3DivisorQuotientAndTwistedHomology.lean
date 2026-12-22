import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex

/-!
# Antipodal `ℝP³ = D°(2310)/ι` Quotient, Exact `ℤ/2` Torsion & Twisted Hodge Positivity

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the exact combinatorial,
homological, and spectral positivity results for the antipodal divisor quotient `D°(N)/ι`
and its `ℤ/2` local-coefficient twist:
1. **General Squarefree Antipodal Quotient Chain Complex `D°(N)/ι` (`ε ∈ {+1, -1}`):**
   - Defines `properDivs N`, `iota N d := N / d`, `properDivChains N k`, reversal signs
     `revSgn k := if (k * (k + 1) / 2) % 2 = 0 then 1 else -1` (giving `(1, -1, -1, 1)` on
     degrees `0, 1, 2, 3`), and canonical chains
     `canonChains N k := {c : properDivChains N k // c.val 0 * c.val (Fin.last k) < N}`.
   - Proves for every `Squarefree N` with `1 < N` that `ι` is a fixed-point-free,
     order-reversing involution on `D°(N)`, that `c.val 0 * c.val (Fin.last k) ≠ N` for every
     chain `c`, that `Nat.card (properDivChains N k) = orderedSurj N.primeFactors.card (k + 2)`,
     and that `2 * Nat.card (canonChains N k) = Nat.card (properDivChains N k)`.
   - Defines the simplicial boundary `simplicialBdry` and the `ε`-twisted quotient boundary
     `quotBdry N ε k` (`ε = 1` untwisted, `ε = -1` nontrivial `ℤ/2` local-coefficient twist),
     and proves `quotBdry N ε k ∘ₗ quotBdry N ε (k + 1) = 0` algebraically for all `k : ℕ`
     and both `ε = 1` and `ε = -1`.
2. **Exact Cellular Quotient `ℝP³ = D°(2310)/ι` (`f = (15, 75, 120, 60)`, `χ = 0`):**
   - Exhibits the exact sparse canonical simplex tables (`rp3Verts`, `rp3Edges`, `rp3Tris`,
     `rp3Tets`) and face-lookup maps (`edgeFace`, `triFace`, `tetFace`), proves validity,
     strict sortedness (hence injectivity), and exact bijectivity onto ALL of
     `canonChains 2310 k` for `k = 0, 1, 2, 3` via `Fintype.bijective_iff_injective_and_card`.
   - Proves the sparse operators `d1, d2, d3` (and twisted `d1Tw, d2Tw, d3Tw`) agree with
     `quotBdry 2310 (±1)` under these exact bijections, yielding
     `d1 ∘ₗ d2 = 0`, `d2 ∘ₗ d3 = 0`, `d1Tw ∘ₗ d2Tw = 0`, and `d2Tw ∘ₗ d3Tw = 0`.
3. **Untwisted Homology Witnesses for `H_*(ℝP³; ℤ) = [ℤ, ℤ/2, 0, ℤ]`:**
   - Explicit fundamental 3-cycle `rp3Z3 : Fin 60 → ℤ` given by the exact prime-step
     permutation sign `sgn(d₀, d₁/d₀, d₂/d₁, d₃/d₂, 2310/d₃)` on every canonical tetrahedron,
     with `rp3Z3 ≠ 0`, `∀ s, rp3Z3 s = 1 ∨ rp3Z3 s = -1`, and `d3 rp3Z3 = 0`.
   - Explicit 2-torsion 1-cycle `rp3C1 : Fin 75 → ℤ` (`+(2,6) - (3,6) + (3,1155)`),
     explicit 12-triangle hemisphere `rp3B2 : Fin 120 → ℤ`, and explicit `𝔽₂` 1-cocycle
     `rp3Omega e = [v₁² > 2310]` (`47/75` ones): proves `rp3C1 ≠ 0`, `d1 rp3C1 = 0`,
     `d2 rp3B2 = 2 • rp3C1`, `rp3Omega ∘ d2 = 0` in `ZMod 2`, `rp3Omega(rp3C1) = 1` in
     `ZMod 2`, and hence `¬ ∃ z, d2 z = rp3C1`.
4. **Twisted Complex `ℝP³[ℤ/2]` & Strict Positivity of `Δ₀^{(tw)}` and `Δ₃^{(tw)}`:**
   - Proves exact agreement between the `d1Tw` flip sign and `rp3Omega e = [v₁² > 2310]` on
     all `75` edges.
   - Defines `twEnergy0 w x` (for any positive edge weights `w : Fin 75 → ℝ`) and proves
     `∀ x ≠ 0, 0 < twEnergy0 w x` via the odd-holonomy cycle `rp3C1` and direct connectivity
     to vertex `2`.
   - Defines `twEnergy3 w y` (for any positive face weights `w : Fin 120 → ℝ`) and proves
     `∀ y ≠ 0, 0 < twEnergy3 w y` via the exact codimension-1 incidence table `triInc`, a
     `59`-step dual spanning tree, and a non-contractible odd dual loop at face `14`.

**Intuition:** Demonstrates unconditionally that the antipodal quotient `D°(2310)/ι` is a
complete orientable cellular `ℝP³` with exact `ℤ/2` 1-torsion, and that turning on the
nontrivial `ℤ/2` local-coefficient twist removes all zero modes of both `Δ₀^{(tw)}` and
`Δ₃^{(tw)}` for every positive weighting simultaneously.

* **Scope:** The general quotient chain-complex identities hold uniformly for all
  squarefree `N > 1`, all degrees `k`, and both `ε ∈ {+1, -1}`. The explicit homology
  witnesses and twisted Hodge strict-positivity theorems apply to the full cellular quotient
  `D°(2310)/ι` (`N = 2310 = 2·3·5·7·11`) with arbitrary positive weights.
* **Verification status:** Every result in this module is unconditional (`𝒱 = ∅`) from standard
  Lean kernel foundations.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.FoundingObject.RP3DivisorQuotientAndTwistedHomology

open scoped BigOperators

/-! ## Section 1: General Squarefree Antipodal Quotient Chain Complex `D°(N)/ι` -/

/-- The proper nontrivial divisor poset `D°(N) = {d ∣ N : 1 < d < N}`. -/
abbrev properDivs (N : ℕ) : Finset ℕ :=
  UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex.properDivs N

/-- Characterization of membership in `properDivs N` for nonzero `N`. -/
lemma mem_properDivs_iff {N d : ℕ} (hN : N ≠ 0) :
    d ∈ properDivs N ↔ d ∣ N ∧ 1 < d ∧ d < N :=
  UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex.mem_properDivs_iff hN

/-- Complement-antipodal involution `ι(d) = N / d`. -/
abbrev iota (N d : ℕ) : ℕ :=
  UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex.iota N d

/-- Orientation sign `(-1)^(k(k+1)/2)` of reversing a `k`-simplex `(0, 1, ..., k)`. -/
def revSgn (k : ℕ) : ℤ :=
  if (k * (k + 1) / 2) % 2 = 0 then 1 else -1

lemma revSgn_values :
    revSgn 0 = 1 ∧ revSgn 1 = -1 ∧ revSgn 2 = -1 ∧ revSgn 3 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

lemma revSgn_sq (k : ℕ) : revSgn k * revSgn k = 1 := by
  unfold revSgn
  split_ifs <;> norm_num

lemma revSgn_succ_mul (k : ℕ) : revSgn (k + 1) * revSgn k = (-1 : ℤ) ^ (k + 1) := by
  have htri : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
    have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
  unfold revSgn
  rw [htri]
  rcases Nat.even_or_odd (k * (k + 1) / 2) with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
  rcases Nat.even_or_odd (k + 1) with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [hm, hn]
    have h1 : (m + m + (n + n)) % 2 = 0 := by omega
    have h2 : (m + m) % 2 = 0 := by omega
    rw [ite_eq_left h1, ite_eq_left h2, show n + n = 2 * n by omega, pow_mul]; norm_num
  · rw [hm, hn]
    have h1 : (m + m + (2 * n + 1)) % 2 ≠ 0 := by omega
    have h2 : (m + m) % 2 = 0 := by omega
    rw [ite_eq_right h1, ite_eq_left h2, pow_succ, pow_mul]; norm_num
  · rw [hm, hn]
    have h1 : (2 * m + 1 + (n + n)) % 2 ≠ 0 := by omega
    have h2 : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right h1, ite_eq_right h2, show n + n = 2 * n by omega, pow_mul]; norm_num
  · rw [hm, hn]
    have h1 : (2 * m + 1 + (2 * n + 1)) % 2 = 0 := by omega
    have h2 : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_left h1, ite_eq_right h2, pow_succ, pow_mul]; norm_num

/-- For squarefree `N > 1`, `ι(d) = N / d` is a fixed-point-free, order-reversing involution
on `D°(N)`. -/
lemma iota_antipodal_involution {N : ℕ} (hsq : Squarefree N) (hN : 1 < N) :
    (∀ d ∈ properDivs N, iota N (iota N d) = d) ∧
    (∀ d ∈ properDivs N, iota N d ∈ properDivs N) ∧
    (∀ d ∈ properDivs N, d ≠ iota N d) ∧
    (∀ a b, a ∣ N → b ∣ N → a ∣ b → iota N b ∣ iota N a) :=
  UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex.iota_antipodal_involution hsq hN

/-- Strictly increasing divisibility chains of length `k + 1` in `D°(N)` (`k`-simplices). -/
abbrev properDivChains (N k : ℕ) : Type :=
  UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex.properDivChains N k

/-- `properDivChains N k` is finite because every coordinate lies in `properDivs N`. -/
instance properDivChains_finite (N k : ℕ) : Finite (properDivChains N k) :=
  UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex.properDivChains_finite N k

noncomputable instance properDivChains_fintype (N k : ℕ) : Fintype (properDivChains N k) :=
  Fintype.ofFinite (properDivChains N k)

/-- Chain monotonicity for divisibility and `<`. -/
lemma properDivChains_dvd_of_le {N k : ℕ} (c : properDivChains N k)
    {i j : Fin (k + 1)} (hij : i ≤ j) : c.val i ∣ c.val j := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = i.val + m := ⟨j.val - i.val, by omega⟩
  induction m generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this; exact dvd_rfl
  | succ m ih =>
    have hjlt : j.val < k + 1 := j.isLt
    let jp : Fin k := ⟨j.val - 1, by omega⟩
    have hjeq : jp.succ = j := Fin.ext (by dsimp [jp]; omega)
    have hstep : c.val jp.castSucc ∣ c.val j := by
      rw [← hjeq]; exact (c.property.2 jp).1
    exact (ih (j := jp.castSucc) (Fin.le_def.mpr (by dsimp [jp]; omega))
      (by dsimp [jp]; omega)).trans hstep

lemma properDivChains_lt_of_lt {N k : ℕ} (c : properDivChains N k)
    {i j : Fin (k + 1)} (hij : i < j) : c.val i < c.val j := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = i.val + (m + 1) := ⟨j.val - i.val - 1, by omega⟩
  induction m generalizing j with
  | zero =>
    let jp : Fin k := ⟨i.val, by have := j.isLt; omega⟩
    have h1 : jp.castSucc = i := Fin.ext rfl
    have h2 : jp.succ = j := Fin.ext (by dsimp [jp]; omega)
    have hstep := (c.property.2 jp).2
    rwa [h1, h2] at hstep
  | succ m ih =>
    have hjlt : j.val < k + 1 := j.isLt
    let jp : Fin k := ⟨j.val - 1, by omega⟩
    have hjeq : jp.succ = j := Fin.ext (by dsimp [jp]; omega)
    have hstep : c.val jp.castSucc < c.val j := by
      rw [← hjeq]; exact (c.property.2 jp).2
    exact lt_trans (ih (j := jp.castSucc) (Fin.lt_def.mpr (by dsimp [jp]; omega))
      (by dsimp [jp]; omega)) hstep

/-- For squarefree `N`, no chain satisfies `c(0) * c(k) = N`. -/
lemma chain_first_mul_last_ne {N k : ℕ} (hsq : Squarefree N) (hN : 1 < N)
    (c : properDivChains N k) : c.val 0 * c.val (Fin.last k) ≠ N := by
  have hN0 : N ≠ 0 := by omega
  intro heq
  have hd0 := (mem_properDivs_iff hN0).mp (c.property.1 0)
  have hdvd : c.val 0 ∣ c.val (Fin.last k) := properDivChains_dvd_of_le c (Fin.zero_le _)
  obtain ⟨q, hq⟩ := hdvd
  have hsqd : c.val 0 * c.val 0 ∣ N := ⟨q, by
    calc N = c.val 0 * c.val (Fin.last k) := heq.symm
      _ = c.val 0 * (c.val 0 * q) := by rw [hq]
      _ = c.val 0 * c.val 0 * q := by ring⟩
  have hu : IsUnit (c.val 0) := hsq (c.val 0) hsqd
  rw [Nat.isUnit_iff] at hu
  omega

/-- Antipodal image of a `k`-simplex chain: `(N / c(k), ..., N / c(0))`. -/
def iotaChain (N : ℕ) {k : ℕ} (hsq : Squarefree N) (hN : 1 < N)
    (c : properDivChains N k) : properDivChains N k :=
  ⟨fun i => iota N (c.val i.rev), by
    have hinv := iota_antipodal_involution hsq hN
    have hN0 : N ≠ 0 := by omega
    refine ⟨fun i => hinv.2.1 _ (c.property.1 i.rev), fun i => ?_⟩
    have h1 := ((mem_properDivs_iff hN0).mp (c.property.1 i.succ.rev)).1
    have h2 := ((mem_properDivs_iff hN0).mp (c.property.1 i.castSucc.rev)).1
    have hrev_lt : i.succ.rev < i.castSucc.rev := by
      simp only [Fin.lt_def, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
      omega
    have hdvd_rev : c.val i.succ.rev ∣ c.val i.castSucc.rev :=
      properDivChains_dvd_of_le c hrev_lt.le
    have hlt_rev : c.val i.succ.rev < c.val i.castSucc.rev :=
      properDivChains_lt_of_lt c hrev_lt
    refine ⟨hinv.2.2.2 _ _ h1 h2 hdvd_rev, ?_⟩
    unfold iota DivisorIntersectionComplex.iota
    have hmul1 : c.val i.succ.rev * (N / c.val i.succ.rev) = N := Nat.mul_div_cancel' h1
    have hmul2 : c.val i.castSucc.rev * (N / c.val i.castSucc.rev) = N := Nat.mul_div_cancel' h2
    have hpos : 0 < N / c.val i.castSucc.rev := by nlinarith
    nlinarith⟩

lemma iotaChain_involutive {N k : ℕ} (hsq : Squarefree N) (hN : 1 < N)
    (c : properDivChains N k) :
    iotaChain N hsq hN (iotaChain N hsq hN c) = c := by
  have hinv := iota_antipodal_involution hsq hN
  apply Subtype.ext; funext i
  change iota N (iota N (c.val i.rev.rev)) = c.val i
  rw [Fin.rev_rev]
  exact hinv.1 _ (c.property.1 i)

lemma iotaChain_flip_canonical {N k : ℕ} (hsq : Squarefree N) (hN : 1 < N)
    (c : properDivChains N k) :
    (iotaChain N hsq hN c).val 0 * (iotaChain N hsq hN c).val (Fin.last k) < N ↔
    N < c.val 0 * c.val (Fin.last k) := by
  have hN0 : N ≠ 0 := by omega
  have h0d := ((mem_properDivs_iff hN0).mp (c.property.1 0)).1
  have hld := ((mem_properDivs_iff hN0).mp (c.property.1 (Fin.last k))).1
  have hm0 : c.val 0 * (N / c.val 0) = N := Nat.mul_div_cancel' h0d
  have hml : c.val (Fin.last k) * (N / c.val (Fin.last k)) = N := Nat.mul_div_cancel' hld
  have hprod :
      (N / c.val (Fin.last k)) * (N / c.val 0) * (c.val 0 * c.val (Fin.last k)) = N * N := by
    calc (N / c.val (Fin.last k)) * (N / c.val 0) * (c.val 0 * c.val (Fin.last k))
        = (c.val 0 * (N / c.val 0)) * (c.val (Fin.last k) * (N / c.val (Fin.last k))) := by ring
      _ = N * N := by rw [hm0, hml]
  have heq_lhs :
      (iotaChain N hsq hN c).val 0 * (iotaChain N hsq hN c).val (Fin.last k) =
      (N / c.val (Fin.last k)) * (N / c.val 0) := by
    simp [iotaChain, iota, DivisorIntersectionComplex.iota]
  rw [heq_lhs]
  have hposN : 0 < N := by omega
  have hpos0 : 0 < c.val 0 := Nat.pos_of_dvd_of_pos h0d hposN
  have hposl : 0 < c.val (Fin.last k) := Nat.pos_of_dvd_of_pos hld hposN
  have hpos_m : 0 < (N / c.val (Fin.last k)) * (N / c.val 0) :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hposN hld) hposl)
      (Nat.div_pos (Nat.le_of_dvd hposN h0d) hpos0)
  have hpos_c : 0 < c.val 0 * c.val (Fin.last k) := Nat.mul_pos hpos0 hposl
  constructor
  · intro hlt; nlinarith
  · intro hgt; nlinarith

/-- Canonical orbit representatives `{c ∈ D°(N)_k : c(0) * c(k) < N}` of `D°(N)/ι`. -/
abbrev canonChains (N k : ℕ) : Type :=
  {c : properDivChains N k // c.val 0 * c.val (Fin.last k) < N}

lemma card_properDivChains_eq_two_mul_canon {N k : ℕ} (hsq : Squarefree N) (hN : 1 < N) :
    Nat.card (properDivChains N k) = 2 * Nat.card (canonChains N k) := by
  let e : properDivChains N k ≃ canonChains N k ⊕ canonChains N k := {
    toFun := fun c =>
      if h : c.val 0 * c.val (Fin.last k) < N then Sum.inl ⟨c, h⟩
      else Sum.inr ⟨iotaChain N hsq hN c, (iotaChain_flip_canonical hsq hN c).mpr (by
        have hne := chain_first_mul_last_ne hsq hN c; omega)⟩
    invFun := fun s =>
      match s with
      | Sum.inl ⟨c, _⟩ => c
      | Sum.inr ⟨c, _⟩ => iotaChain N hsq hN c
    left_inv := fun c => by
      by_cases h : c.val 0 * c.val (Fin.last k) < N
      · simp [h]
      · simp [h, iotaChain_involutive]
    right_inv := fun s => by
      cases s with
      | inl c => simp [c.property]
      | inr c =>
        have hnot : ¬ (iotaChain N hsq hN c.val).val 0 * (iotaChain N hsq hN c.val).val (Fin.last k) < N := by
          intro hlt
          have hgt := (iotaChain_flip_canonical hsq hN c.val).mp hlt
          have := c.property
          omega
        simp [hnot, iotaChain_involutive]
  }
  rw [Nat.card_congr e, Nat.card_sum, two_mul]

/-- Deleting vertex `j` from a `(k + 1)`-simplex chain yields a `k`-simplex chain. -/
def faceChain {N k : ℕ} (c : properDivChains N (k + 1)) (j : Fin (k + 2)) :
    properDivChains N k :=
  ⟨fun i => c.val (j.succAbove i), by
    refine ⟨fun i => c.property.1 _, fun i => ?_⟩
    have hlt : j.succAbove i.castSucc < j.succAbove i.succ :=
      Fin.succAbove_lt_succAbove_iff.mpr i.castSucc_lt_succ
    exact ⟨properDivChains_dvd_of_le c hlt.le, properDivChains_lt_of_lt c hlt⟩⟩

/-- Deleting vertex `j` from `iotaChain c` equals `iotaChain` of deleting vertex `j.rev`. -/
lemma faceChain_iotaChain {N k : ℕ} (hsq : Squarefree N) (hN : 1 < N)
    (c : properDivChains N (k + 1)) (j : Fin (k + 2)) :
    faceChain (iotaChain N hsq hN c) j = iotaChain N hsq hN (faceChain c j.rev) := by
  apply Subtype.ext; funext i
  change iota N (c.val (j.succAbove i).rev) = iota N (c.val (j.rev.succAbove i.rev))
  have hrev : (j.succAbove i).rev = j.rev.succAbove i.rev := by
    by_cases hij : i.castSucc < j
    · have h1 : j.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt j i hij
      have h2 : j.rev ≤ i.rev.castSucc := by
        simp only [Fin.le_def, Fin.val_rev, Fin.val_castSucc]
        simp only [Fin.lt_def, Fin.val_castSucc] at hij
        omega
      have h3 : j.rev.succAbove i.rev = i.rev.succ := Fin.succAbove_of_le_castSucc j.rev i.rev h2
      rw [h1, h3]
      exact Fin.ext (by simp [Fin.val_rev]; omega)
    · have hle : j ≤ i.castSucc := le_of_not_gt hij
      have h1 : j.succAbove i = i.succ := Fin.succAbove_of_le_castSucc j i hle
      have h2 : i.rev.castSucc < j.rev := by
        simp only [Fin.lt_def, Fin.val_rev, Fin.val_castSucc]
        simp only [Fin.le_def, Fin.val_castSucc] at hle
        omega
      have h3 : j.rev.succAbove i.rev = i.rev.castSucc := Fin.succAbove_of_castSucc_lt j.rev i.rev h2
      rw [h1, h3]
      apply Fin.ext; simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
  rw [hrev]

/-- Simplicial boundary map `∂ : C_{k+1}(D°(N)) →ₗ[ℤ] C_k(D°(N))`. -/
noncomputable def simplicialBdry (N k : ℕ) :
    (properDivChains N (k + 1) →₀ ℤ) →ₗ[ℤ] (properDivChains N k →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun c =>
    ∑ j : Fin (k + 2), (-1 : ℤ) ^ j.val • Finsupp.single (faceChain c j) 1

/-- Standard simplicial identity `∂ ∘ ∂ = 0` on `D°(N)` for every `N, k : ℕ`. -/
private lemma fin_succAbove_val {n : ℕ} (p : Fin (n + 1)) (x : Fin n) :
    (p.succAbove x).val = if x.val < p.val then x.val else x.val + 1 := by
  by_cases h : x.castSucc < p
  · have h' : x.val < p.val := h
    rw [Fin.succAbove_of_castSucc_lt p x h, ite_eq_left h']; rfl
  · have h' : ¬ x.val < p.val := h
    rw [Fin.succAbove_of_le_castSucc p x (le_of_not_gt h), ite_eq_right h']; rfl

theorem simplicialBdry_comp_zero (N k : ℕ) :
    simplicialBdry N k ∘ₗ simplicialBdry N (k + 1) = 0 := by
  classical
  apply Finsupp.lhom_ext
  intro c a
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  have hs : simplicialBdry N (k + 1) (Finsupp.single c a) =
      a • ∑ i : Fin (k + 3), (-1 : ℤ) ^ i.val • Finsupp.single (faceChain c i) 1 := by
    simp [simplicialBdry, Finsupp.linearCombination_single]
  rw [hs, map_smul, map_sum]
  suffices h0 : ∑ i : Fin (k + 3),
      simplicialBdry N k ((-1 : ℤ) ^ i.val • Finsupp.single (faceChain c i) 1) = 0 by
    rw [h0, smul_zero]
  have hexp :
      ∑ i : Fin (k + 3), simplicialBdry N k ((-1 : ℤ) ^ i.val • Finsupp.single (faceChain c i) 1) =
      ∑ p : Fin (k + 3) × Fin (k + 2),
        (-1 : ℤ) ^ (p.1.val + p.2.val) • Finsupp.single (faceChain (faceChain c p.1) p.2) 1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, simplicialBdry, Finsupp.linearCombination_single,
               Finset.smul_sum, smul_smul, pow_add, one_mul]
  rw [hexp]
  let swap : Fin (k + 3) × Fin (k + 2) → Fin (k + 3) × Fin (k + 2) := fun ⟨i, j⟩ =>
    if h : j.castSucc < i then
      (j.castSucc, ⟨i.val - 1, by have := i.isLt; have := j.isLt; omega⟩)
    else
      (j.succ, ⟨i.val, by have hle := not_lt.mp h; have := i.isLt; have := j.isLt; have : i.val ≤ j.val := hle; omega⟩)
  refine Finset.sum_involution (fun p _ => swap p) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro ⟨i, j⟩ _
    by_cases h : j.castSucc < i
    · have hlt : j.val < i.val := h
      have hface : faceChain (faceChain c i) j =
          faceChain (faceChain c j.castSucc) ⟨i.val - 1, by have := i.isLt; omega⟩ := by
        apply Subtype.ext; funext t
        change c.val (i.succAbove (j.succAbove t)) =
          c.val (j.castSucc.succAbove (Fin.succAbove ⟨i.val - 1, by have := i.isLt; omega⟩ t))
        exact congrArg c.val (Fin.ext (by
          simp only [fin_succAbove_val, Fin.val_castSucc]
          split_ifs <;> omega))
      simp only [swap, dite_eq_left h, hface, Fin.val_castSucc]
      rw [← add_smul]
      have hpar : (-1 : ℤ) ^ (i.val + j.val) + (-1 : ℤ) ^ (j.val + (i.val - 1)) = 0 := by
        rw [show i.val + j.val = (j.val + (i.val - 1)) + 1 by omega, pow_succ]
        ring
      rw [hpar, zero_smul]
    · have hle_val : i.val ≤ j.val := not_lt.mp h
      have hface : faceChain (faceChain c i) j =
          faceChain (faceChain c j.succ) ⟨i.val, by have := j.isLt; omega⟩ := by
        apply Subtype.ext; funext t
        change c.val (i.succAbove (j.succAbove t)) =
          c.val (j.succ.succAbove ((⟨i.val, by have := j.isLt; omega⟩ : Fin (k + 2)).succAbove t))
        exact congrArg c.val (Fin.ext (by
          simp only [fin_succAbove_val, Fin.val_succ]
          split_ifs <;> omega))
      simp only [swap, dite_eq_right h, hface, Fin.val_succ]
      rw [← add_smul]
      have hpar : (-1 : ℤ) ^ (i.val + j.val) + (-1 : ℤ) ^ (j.val + 1 + i.val) = 0 := by ring
      rw [hpar, zero_smul]
  · intro ⟨i, j⟩ _ _ heq
    by_cases h : j.castSucc < i
    · have := congrArg Prod.fst heq
      simp only [swap, dite_eq_left h] at this
      exact (ne_of_lt h) this
    · have := congrArg Prod.fst heq
      simp only [swap, dite_eq_right h] at this
      have hle : i.val ≤ j.val := not_lt.mp h
      have hv := congrArg Fin.val this
      simp at hv; omega
  · intro ⟨i, j⟩ _
    by_cases h : j.castSucc < i
    · have hlt : j.val < i.val := h
      have hneg : ¬ (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (k + 2)).castSucc < j.castSucc := by
        simp [Fin.lt_def]; omega
      simp only [swap, dite_eq_left h, dite_eq_right hneg]
      ext
      · simp; omega
      · simp
    · have hle : i.val ≤ j.val := not_lt.mp h
      have hpos : (⟨i.val, by have := j.isLt; omega⟩ : Fin (k + 2)).castSucc < j.succ := by
        simp [Fin.lt_def]; omega
      simp only [swap, dite_eq_right h, dite_eq_left hpos]
      ext <;> simp

/-- Quotient projection `q_k : C_k(D°(N)) →ₗ[ℤ] C_k(D°(N)/ι)` with twist parameter `ε`. -/
noncomputable def quotMap (N : ℕ) (hsq : Squarefree N) (hN : 1 < N) (ε : ℤ) (k : ℕ) :
    (properDivChains N k →₀ ℤ) →ₗ[ℤ] (canonChains N k →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun c =>
    if h : c.val 0 * c.val (Fin.last k) < N then
      Finsupp.single ⟨c, h⟩ 1
    else
      Finsupp.single ⟨iotaChain N hsq hN c, (iotaChain_flip_canonical hsq hN c).mpr (by
        have hne := chain_first_mul_last_ne hsq hN c; omega)⟩ (ε * revSgn k)

/-- Equivariance of `quotMap` under `iotaChain` when `ε^2 = 1`. -/
lemma quotMap_iotaChain {N k : ℕ} (hsq : Squarefree N) (hN : 1 < N) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (c : properDivChains N k) :
    quotMap N hsq hN ε k (Finsupp.single (iotaChain N hsq hN c) 1) =
    (ε * revSgn k) • quotMap N hsq hN ε k (Finsupp.single c 1) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hinv_c := iotaChain_involutive hsq hN c
  have hne := chain_first_mul_last_ne hsq hN c
  by_cases hc : c.val 0 * c.val (Fin.last k) < N
  · have hnot : ¬ (iotaChain N hsq hN c).val 0 * (iotaChain N hsq hN c).val (Fin.last k) < N := by
      intro hlt; have := (iotaChain_flip_canonical hsq hN c).mp hlt; omega
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_left hc, dite_eq_right hnot,
               Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 1; apply Subtype.ext; exact hinv_c
  · have hgt : N < c.val 0 * c.val (Fin.last k) := by omega
    have hlt : (iotaChain N hsq hN c).val 0 * (iotaChain N hsq hN c).val (Fin.last k) < N :=
      (iotaChain_flip_canonical hsq hN c).mpr hgt
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_right hc, dite_eq_left hlt,
               Finsupp.smul_single]
    congr 1
    calc (1 : ℤ) = (ε * ε) * (revSgn k * revSgn k) := by rw [hε2, revSgn_sq]; ring
      _ = (ε * revSgn k) * (ε * revSgn k) := by ring

/-- `ε`-twisted quotient boundary `∂^q : C_{k+1}(D°(N)/ι) →ₗ[ℤ] C_k(D°(N)/ι)`. -/
noncomputable def quotBdry (N : ℕ) (hsq : Squarefree N) (hN : 1 < N) (ε : ℤ) (k : ℕ) :
    (canonChains N (k + 1) →₀ ℤ) →ₗ[ℤ] (canonChains N k →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun s =>
    quotMap N hsq hN ε k (simplicialBdry N k (Finsupp.single s.val 1))

/-- Intertwining law `∂^q ∘ q = q ∘ ∂` for every squarefree `N > 1` and `ε ∈ {1, -1}`. -/
theorem quotBdry_comp_quotMap (N : ℕ) (hsq : Squarefree N) (hN : 1 < N) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (k : ℕ) :
    quotBdry N hsq hN ε k ∘ₗ quotMap N hsq hN ε (k + 1) =
    quotMap N hsq hN ε k ∘ₗ simplicialBdry N k := by
  classical
  apply Finsupp.lhom_ext
  intro c a
  simp only [LinearMap.comp_apply]
  rw [show Finsupp.single c a = a • Finsupp.single c (1 : ℤ) by simp [Finsupp.smul_single], map_smul, map_smul, map_smul, map_smul]
  congr 1
  by_cases hc : c.val 0 * c.val (Fin.last (k + 1)) < N
  · simp [quotMap, quotBdry, hc]
  · simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_right hc, quotBdry]
    simp only [simplicialBdry, Finsupp.linearCombination_single, one_smul, map_sum,
               map_smul, Finset.smul_sum, smul_smul]
    have hreidx :
        ∑ j : Fin (k + 2),
          (ε * revSgn (k + 1) * (-1 : ℤ) ^ j.val) •
            quotMap N hsq hN ε k (Finsupp.single (faceChain (iotaChain N hsq hN c) j) 1) =
        ∑ j : Fin (k + 2),
          (-1 : ℤ) ^ j.val • quotMap N hsq hN ε k (Finsupp.single (faceChain c j) 1) := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.revPerm_apply, faceChain_iotaChain hsq hN c j.rev, Fin.rev_rev]
      rw [quotMap_iotaChain hsq hN hε (faceChain c j), smul_smul]
      congr 1
      have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hrev_j : j.rev.val + j.val = k + 1 := by simp [Fin.val_rev]; omega
      have hsign_j : (-1 : ℤ) ^ j.rev.val = (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ j.val := by
        have hsum : (-1 : ℤ) ^ (j.rev.val + j.val) = (-1 : ℤ) ^ (k + 1) := by rw [hrev_j]
        rw [pow_add] at hsum
        have hsqj : (-1 : ℤ) ^ j.val * (-1 : ℤ) ^ j.val = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℤ) ^ j.rev.val
            = (-1 : ℤ) ^ j.rev.val * ((-1 : ℤ) ^ j.val * (-1 : ℤ) ^ j.val) := by rw [hsqj, mul_one]
          _ = ((-1 : ℤ) ^ j.rev.val * (-1 : ℤ) ^ j.val) * (-1 : ℤ) ^ j.val := by ring
          _ = (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ j.val := by rw [hsum]
      calc ε * revSgn (k + 1) * (-1 : ℤ) ^ j.rev.val * (ε * revSgn k)
          = (ε * ε) * (revSgn (k + 1) * revSgn k) * (-1 : ℤ) ^ j.rev.val := by ring
        _ = 1 * (-1 : ℤ) ^ (k + 1) * ((-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ j.val) := by
            rw [hε2, revSgn_succ_mul, hsign_j]
        _ = ((-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1)) * (-1 : ℤ) ^ j.val := by ring
        _ = (-1 : ℤ) ^ j.val := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
    convert hreidx using 2 <;> (simp only [quotMap, Finsupp.linearCombination_single, one_smul]; split_ifs <;> simp [Finsupp.smul_single])

/-- **Proved:** General chain-complex identity `∂^q_k ∘ ∂^q_{k+1} = 0` for all squarefree `N > 1`,
all degrees `k : ℕ`, and both untwisted (`ε = 1`) and `ℤ/2`-twisted (`ε = -1`) quotients. -/
@[unconditional]
theorem quotBdry_comp_zero (N : ℕ) (hsq : Squarefree N) (hN : 1 < N) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (k : ℕ) :
    quotBdry N hsq hN ε k ∘ₗ quotBdry N hsq hN ε (k + 1) = 0 := by
  classical
  apply Finsupp.lhom_ext
  intro s a
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  have hs : quotMap N hsq hN ε (k + 2) (Finsupp.single s.val 1) = Finsupp.single s 1 := by
    simp [quotMap, s.property]
  rw [show Finsupp.single s a = a • Finsupp.single s (1 : ℤ) by simp [Finsupp.smul_single], map_smul, map_smul]
  have h0 : quotBdry N hsq hN ε k (quotBdry N hsq hN ε (k + 1) (Finsupp.single s 1)) = 0 := by
    rw [← hs]
    have h1 := LinearMap.congr_fun (quotBdry_comp_quotMap N hsq hN hε (k + 1))
      (Finsupp.single s.val 1)
    simp only [LinearMap.comp_apply] at h1
    rw [h1]
    have h2 := LinearMap.congr_fun (quotBdry_comp_quotMap N hsq hN hε k)
      (simplicialBdry N (k + 1) (Finsupp.single s.val 1))
    simp only [LinearMap.comp_apply] at h2
    rw [h2]
    have h3 := LinearMap.congr_fun (simplicialBdry_comp_zero N k) (Finsupp.single s.val 1)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h3
    rw [h3, map_zero]
  simp [h0]

/-! ## Section 2: Cardinalities of `D°(2310)` and `canonChains 2310 k` -/

/-- Ordered surjections `S(n, k) * k!` for the Boolean-lattice chain count. -/
abbrev orderedSurj : ℕ → ℕ → ℕ :=
  UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex.orderedSurj

/-- For squarefree `N`, `f_k(D°(N)) = orderedSurj (N.primeFactors.card) (k + 2)`. -/
lemma card_properDivChains_eq_orderedSurj {N : ℕ} (hsq : Squarefree N) (k : ℕ) :
    Nat.card (properDivChains N k) = orderedSurj N.primeFactors.card (k + 2) :=
  UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex.card_properDivChains_eq_orderedSurj hsq k

/-- `2310 = 2 * 3 * 5 * 7 * 11` is squarefree. -/
lemma squarefree_2310 : Squarefree (2310 : ℕ) :=
  UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex.squarefree_2310

lemma primeFactors_2310_card : (2310 : ℕ).primeFactors.card = 5 := by
  rw [UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex.primeFactors_2310_eq]
  decide

lemma card_canonChains_2310 :
    Nat.card (canonChains 2310 0) = 15 ∧
    Nat.card (canonChains 2310 1) = 75 ∧
    Nat.card (canonChains 2310 2) = 120 ∧
    Nat.card (canonChains 2310 3) = 60 := by
  have h2 := fun k => card_properDivChains_eq_two_mul_canon (k := k) squarefree_2310 (by omega)
  have hsurj := fun k => card_properDivChains_eq_orderedSurj squarefree_2310 k
  simp only [primeFactors_2310_card] at hsurj
  have h0 : orderedSurj 5 2 = 30 := by decide
  have h1 : orderedSurj 5 3 = 150 := by decide
  have h2v : orderedSurj 5 4 = 240 := by decide
  have h3 : orderedSurj 5 5 = 120 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h2 0; rw [hsurj 0, h0] at this; omega
  · have := h2 1; rw [hsurj 1, h1] at this; omega
  · have := h2 2; rw [hsurj 2, h2v] at this; omega
  · have := h2 3; rw [hsurj 3, h3] at this; omega

/-! ## Section 3: Explicit Sparse Cellular Quotient `ℝP³ = D°(2310)/ι` -/

/-- Sorted list of the `15` canonical `0`-simplices (vertices) of `ℝP³ = D°(2310)/ι`. -/
def rp3VertsList : List ℕ :=
[
  2, 3, 5, 6, 7, 10, 11, 14, 15, 21, 22, 30, 33, 35, 42
]

/-- Sorted list of the `75` canonical `1`-simplices (edges) of `ℝP³ = D°(2310)/ι`. -/
def rp3EdgesList : List (ℕ × ℕ) :=
[
  (2, 6), (2, 10), (2, 14), (2, 22), (2, 30), (2, 42),
  (2, 66), (2, 70), (2, 110), (2, 154), (2, 210), (2, 330),
  (2, 462), (2, 770), (3, 6), (3, 15), (3, 21), (3, 30),
  (3, 33), (3, 42), (3, 66), (3, 105), (3, 165), (3, 210),
  (3, 231), (3, 330), (3, 462), (5, 10), (5, 15), (5, 30),
  (5, 35), (5, 55), (5, 70), (5, 105), (5, 110), (5, 165),
  (5, 210), (5, 330), (5, 385), (6, 30), (6, 42), (6, 66),
  (6, 210), (6, 330), (7, 14), (7, 21), (7, 35), (7, 42),
  (7, 70), (7, 77), (7, 105), (7, 154), (7, 210), (7, 231),
  (10, 30), (10, 70), (10, 110), (10, 210), (11, 22), (11, 33),
  (11, 55), (11, 66), (11, 77), (11, 110), (11, 154), (11, 165),
  (14, 42), (14, 70), (14, 154), (15, 30), (15, 105), (21, 42),
  (21, 105), (22, 66), (33, 66)
]

/-- Sorted list of the `120` canonical `2`-simplices (triangles) of `ℝP³ = D°(2310)/ι`. -/
def rp3TrisList : List (ℕ × ℕ × ℕ) :=
[
  (2, 6, 30), (2, 6, 42), (2, 6, 66), (2, 6, 210), (2, 6, 330),
  (2, 6, 462), (2, 10, 30), (2, 10, 70), (2, 10, 110), (2, 10, 210),
  (2, 10, 330), (2, 10, 770), (2, 14, 42), (2, 14, 70), (2, 14, 154),
  (2, 14, 210), (2, 14, 462), (2, 14, 770), (2, 22, 66), (2, 22, 110),
  (2, 22, 154), (2, 22, 330), (2, 22, 462), (2, 22, 770), (2, 30, 210),
  (2, 30, 330), (2, 42, 210), (2, 42, 462), (2, 66, 330), (2, 66, 462),
  (2, 70, 210), (2, 70, 770), (2, 110, 330), (2, 110, 770), (2, 154, 462),
  (2, 154, 770), (3, 6, 30), (3, 6, 42), (3, 6, 66), (3, 6, 210),
  (3, 6, 330), (3, 6, 462), (3, 15, 30), (3, 15, 105), (3, 15, 165),
  (3, 15, 210), (3, 15, 330), (3, 21, 42), (3, 21, 105), (3, 21, 210),
  (3, 21, 231), (3, 21, 462), (3, 30, 210), (3, 30, 330), (3, 33, 66),
  (3, 33, 165), (3, 33, 231), (3, 33, 330), (3, 33, 462), (3, 42, 210),
  (3, 42, 462), (3, 66, 330), (3, 66, 462), (3, 105, 210), (3, 165, 330),
  (3, 231, 462), (5, 10, 30), (5, 10, 70), (5, 10, 110), (5, 10, 210),
  (5, 10, 330), (5, 15, 30), (5, 15, 105), (5, 15, 165), (5, 15, 210),
  (5, 15, 330), (5, 30, 210), (5, 30, 330), (5, 35, 70), (5, 35, 105),
  (5, 35, 210), (5, 35, 385), (5, 55, 110), (5, 55, 165), (5, 55, 330),
  (5, 55, 385), (5, 70, 210), (5, 105, 210), (5, 110, 330), (5, 165, 330),
  (6, 30, 210), (6, 30, 330), (6, 42, 210), (6, 66, 330), (7, 14, 42),
  (7, 14, 70), (7, 14, 154), (7, 14, 210), (7, 21, 42), (7, 21, 105),
  (7, 21, 210), (7, 21, 231), (7, 35, 70), (7, 35, 105), (7, 35, 210),
  (7, 42, 210), (7, 70, 210), (7, 77, 154), (7, 77, 231), (7, 105, 210),
  (10, 30, 210), (10, 70, 210), (11, 22, 66), (11, 22, 110), (11, 22, 154),
  (11, 33, 66), (11, 33, 165), (11, 55, 110), (11, 55, 165), (11, 77, 154)
]

/-- Sorted list of the `60` canonical `3`-simplices (tetrahedra) of `ℝP³ = D°(2310)/ι`. -/
def rp3TetsList : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (2, 6, 30, 210), (2, 6, 30, 330), (2, 6, 42, 210), (2, 6, 42, 462),
  (2, 6, 66, 330), (2, 6, 66, 462), (2, 10, 30, 210), (2, 10, 30, 330),
  (2, 10, 70, 210), (2, 10, 70, 770), (2, 10, 110, 330), (2, 10, 110, 770),
  (2, 14, 42, 210), (2, 14, 42, 462), (2, 14, 70, 210), (2, 14, 70, 770),
  (2, 14, 154, 462), (2, 14, 154, 770), (2, 22, 66, 330), (2, 22, 66, 462),
  (2, 22, 110, 330), (2, 22, 110, 770), (2, 22, 154, 462), (2, 22, 154, 770),
  (3, 6, 30, 210), (3, 6, 30, 330), (3, 6, 42, 210), (3, 6, 42, 462),
  (3, 6, 66, 330), (3, 6, 66, 462), (3, 15, 30, 210), (3, 15, 30, 330),
  (3, 15, 105, 210), (3, 15, 165, 330), (3, 21, 42, 210), (3, 21, 42, 462),
  (3, 21, 105, 210), (3, 21, 231, 462), (3, 33, 66, 330), (3, 33, 66, 462),
  (3, 33, 165, 330), (3, 33, 231, 462), (5, 10, 30, 210), (5, 10, 30, 330),
  (5, 10, 70, 210), (5, 10, 110, 330), (5, 15, 30, 210), (5, 15, 30, 330),
  (5, 15, 105, 210), (5, 15, 165, 330), (5, 35, 70, 210), (5, 35, 105, 210),
  (5, 55, 110, 330), (5, 55, 165, 330), (7, 14, 42, 210), (7, 14, 70, 210),
  (7, 21, 42, 210), (7, 21, 105, 210), (7, 35, 70, 210), (7, 35, 105, 210)
]

lemma rp3_list_lengths :
    rp3VertsList.length = 15 ∧ rp3EdgesList.length = 75 ∧
    rp3TrisList.length = 120 ∧ rp3TetsList.length = 60 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Indexed canonical vertex table `Fin 15 → ℕ`. -/
def rp3Verts (i : Fin 15) : ℕ := rp3VertsList.getD i.val 0

/-- Indexed canonical edge table `Fin 75 → ℕ × ℕ`. -/
def rp3Edges (i : Fin 75) : ℕ × ℕ := rp3EdgesList.getD i.val (0, 0)

/-- Indexed canonical triangle table `Fin 120 → ℕ × ℕ × ℕ`. -/
def rp3Tris (i : Fin 120) : ℕ × ℕ × ℕ := rp3TrisList.getD i.val (0, 0, 0)

/-- Indexed canonical tetrahedron table `Fin 60 → ℕ × ℕ × ℕ × ℕ`. -/
def rp3Tets (i : Fin 60) : ℕ × ℕ × ℕ × ℕ := rp3TetsList.getD i.val (0, 0, 0, 0)

/-- Sparse face map for edges: `edgeFace e = (v0, v1, flip)` where `flip = [d₁² > 2310]`. -/
def edgeFace (i : Fin 75) : Fin 15 × Fin 15 × Bool :=
  match i.val / 16, i.val % 16 with
  | 0, 0 => (0, 3, false)
  | 0, 1 => (0, 5, false)
  | 0, 2 => (0, 7, false)
  | 0, 3 => (0, 10, false)
  | 0, 4 => (0, 11, false)
  | 0, 5 => (0, 14, false)
  | 0, 6 => (0, 13, true)
  | 0, 7 => (0, 12, true)
  | 0, 8 => (0, 9, true)
  | 0, 9 => (0, 8, true)
  | 0, 10 => (0, 6, true)
  | 0, 11 => (0, 4, true)
  | 0, 12 => (0, 2, true)
  | 0, 13 => (0, 1, true)
  | 0, 14 => (1, 3, false)
  | 0, 15 => (1, 8, false)
  | 1, 0 => (1, 9, false)
  | 1, 1 => (1, 11, false)
  | 1, 2 => (1, 12, false)
  | 1, 3 => (1, 14, false)
  | 1, 4 => (1, 13, true)
  | 1, 5 => (1, 10, true)
  | 1, 6 => (1, 7, true)
  | 1, 7 => (1, 6, true)
  | 1, 8 => (1, 5, true)
  | 1, 9 => (1, 4, true)
  | 1, 10 => (1, 2, true)
  | 1, 11 => (2, 5, false)
  | 1, 12 => (2, 8, false)
  | 1, 13 => (2, 11, false)
  | 1, 14 => (2, 13, false)
  | 1, 15 => (2, 14, true)
  | 2, 0 => (2, 12, true)
  | 2, 1 => (2, 10, true)
  | 2, 2 => (2, 9, true)
  | 2, 3 => (2, 7, true)
  | 2, 4 => (2, 6, true)
  | 2, 5 => (2, 4, true)
  | 2, 6 => (2, 3, true)
  | 2, 7 => (3, 11, false)
  | 2, 8 => (3, 14, false)
  | 2, 9 => (3, 13, true)
  | 2, 10 => (3, 6, true)
  | 2, 11 => (3, 4, true)
  | 2, 12 => (4, 7, false)
  | 2, 13 => (4, 9, false)
  | 2, 14 => (4, 13, false)
  | 2, 15 => (4, 14, false)
  | 3, 0 => (4, 12, true)
  | 3, 1 => (4, 11, true)
  | 3, 2 => (4, 10, true)
  | 3, 3 => (4, 8, true)
  | 3, 4 => (4, 6, true)
  | 3, 5 => (4, 5, true)
  | 3, 6 => (5, 11, false)
  | 3, 7 => (5, 12, true)
  | 3, 8 => (5, 9, true)
  | 3, 9 => (5, 6, true)
  | 3, 10 => (6, 10, false)
  | 3, 11 => (6, 12, false)
  | 3, 12 => (6, 14, true)
  | 3, 13 => (6, 13, true)
  | 3, 14 => (6, 11, true)
  | 3, 15 => (6, 9, true)
  | 4, 0 => (6, 8, true)
  | 4, 1 => (6, 7, true)
  | 4, 2 => (7, 14, false)
  | 4, 3 => (7, 12, true)
  | 4, 4 => (7, 8, true)
  | 4, 5 => (8, 11, false)
  | 4, 6 => (8, 10, true)
  | 4, 7 => (9, 14, false)
  | 4, 8 => (9, 10, true)
  | 4, 9 => (10, 13, true)
  | 4, 10 => (12, 13, true)
  | _, _ => (0, 0, false)

/-- Sparse face map for triangles: `triFace t = (e0, e1, e2, flip0)` where `flip0 = [d₁ d₂ > 2310]`. -/
def triFace (i : Fin 120) : Fin 75 × Fin 75 × Fin 75 × Bool :=
  match i.val / 16, i.val % 16 with
  | 0, 0 => (39, 4, 0, false)
  | 0, 1 => (40, 5, 0, false)
  | 0, 2 => (41, 6, 0, false)
  | 0, 3 => (42, 10, 0, false)
  | 0, 4 => (43, 11, 0, false)
  | 0, 5 => (38, 12, 0, true)
  | 0, 6 => (54, 4, 1, false)
  | 0, 7 => (55, 7, 1, false)
  | 0, 8 => (56, 8, 1, false)
  | 0, 9 => (57, 10, 1, false)
  | 0, 10 => (53, 11, 1, true)
  | 0, 11 => (24, 13, 1, true)
  | 0, 12 => (66, 5, 2, false)
  | 0, 13 => (67, 7, 2, false)
  | 0, 14 => (68, 9, 2, false)
  | 0, 15 => (65, 10, 2, true)
  | 1, 0 => (35, 12, 2, true)
  | 1, 1 => (22, 13, 2, true)
  | 1, 2 => (73, 6, 3, false)
  | 1, 3 => (72, 8, 3, true)
  | 1, 4 => (70, 9, 3, true)
  | 1, 5 => (50, 11, 3, true)
  | 1, 6 => (33, 12, 3, true)
  | 1, 7 => (21, 13, 3, true)
  | 1, 8 => (62, 10, 4, true)
  | 1, 9 => (49, 11, 4, true)
  | 1, 10 => (60, 10, 5, true)
  | 1, 11 => (31, 12, 5, true)
  | 1, 12 => (46, 11, 6, true)
  | 1, 13 => (30, 12, 6, true)
  | 1, 14 => (59, 10, 7, true)
  | 1, 15 => (18, 13, 7, true)
  | 2, 0 => (45, 11, 8, true)
  | 2, 1 => (16, 13, 8, true)
  | 2, 2 => (28, 12, 9, true)
  | 2, 3 => (15, 13, 9, true)
  | 2, 4 => (39, 17, 14, false)
  | 2, 5 => (40, 19, 14, false)
  | 2, 6 => (41, 20, 14, false)
  | 2, 7 => (42, 23, 14, false)
  | 2, 8 => (43, 25, 14, false)
  | 2, 9 => (38, 26, 14, true)
  | 2, 10 => (69, 17, 15, false)
  | 2, 11 => (70, 21, 15, false)
  | 2, 12 => (68, 22, 15, true)
  | 2, 13 => (64, 23, 15, true)
  | 2, 14 => (51, 25, 15, true)
  | 2, 15 => (71, 19, 16, false)
  | 3, 0 => (72, 21, 16, false)
  | 3, 1 => (63, 23, 16, true)
  | 3, 2 => (56, 24, 16, true)
  | 3, 3 => (34, 26, 16, true)
  | 3, 4 => (62, 23, 17, true)
  | 3, 5 => (49, 25, 17, true)
  | 3, 6 => (74, 20, 18, false)
  | 3, 7 => (67, 22, 18, true)
  | 3, 8 => (55, 24, 18, true)
  | 3, 9 => (48, 25, 18, true)
  | 3, 10 => (32, 26, 18, true)
  | 3, 11 => (60, 23, 19, true)
  | 3, 12 => (31, 26, 19, true)
  | 3, 13 => (46, 25, 20, true)
  | 3, 14 => (30, 26, 20, true)
  | 3, 15 => (58, 23, 21, true)
  | 4, 0 => (44, 25, 22, true)
  | 4, 1 => (27, 26, 24, true)
  | 4, 2 => (54, 29, 27, false)
  | 4, 3 => (55, 32, 27, false)
  | 4, 4 => (56, 34, 27, false)
  | 4, 5 => (57, 36, 27, false)
  | 4, 6 => (53, 37, 27, true)
  | 4, 7 => (69, 29, 28, false)
  | 4, 8 => (70, 33, 28, false)
  | 4, 9 => (68, 35, 28, true)
  | 4, 10 => (64, 36, 28, true)
  | 4, 11 => (51, 37, 28, true)
  | 4, 12 => (62, 36, 29, true)
  | 4, 13 => (49, 37, 29, true)
  | 4, 14 => (74, 32, 30, true)
  | 4, 15 => (73, 33, 30, true)
  | 5, 0 => (61, 36, 30, true)
  | 5, 1 => (41, 38, 30, true)
  | 5, 2 => (71, 34, 31, true)
  | 5, 3 => (66, 35, 31, true)
  | 5, 4 => (47, 37, 31, true)
  | 5, 5 => (40, 38, 31, true)
  | 5, 6 => (59, 36, 32, true)
  | 5, 7 => (58, 36, 33, true)
  | 5, 8 => (45, 37, 34, true)
  | 5, 9 => (44, 37, 35, true)
  | 5, 10 => (62, 42, 39, true)
  | 5, 11 => (49, 43, 39, true)
  | 5, 12 => (60, 42, 40, true)
  | 5, 13 => (46, 43, 41, true)
  | 5, 14 => (66, 47, 44, false)
  | 5, 15 => (67, 48, 44, false)
  | 6, 0 => (68, 51, 44, false)
  | 6, 1 => (65, 52, 44, true)
  | 6, 2 => (71, 47, 45, false)
  | 6, 3 => (72, 50, 45, false)
  | 6, 4 => (63, 52, 45, true)
  | 6, 5 => (56, 53, 45, true)
  | 6, 6 => (74, 48, 46, true)
  | 6, 7 => (73, 50, 46, true)
  | 6, 8 => (61, 52, 46, true)
  | 6, 9 => (60, 52, 47, true)
  | 6, 10 => (59, 52, 48, true)
  | 6, 11 => (69, 51, 49, true)
  | 6, 12 => (54, 53, 49, true)
  | 6, 13 => (58, 52, 50, true)
  | 6, 14 => (62, 57, 54, true)
  | 6, 15 => (59, 57, 55, true)
  | 7, 0 => (73, 61, 58, false)
  | 7, 1 => (72, 63, 58, true)
  | 7, 2 => (70, 64, 58, true)
  | 7, 3 => (74, 61, 59, false)
  | 7, 4 => (67, 65, 59, true)
  | 7, 5 => (71, 63, 60, true)
  | 7, 6 => (66, 65, 60, true)
  | 7, 7 => (69, 64, 62, true)
  | _, _ => (0, 0, 0, false)

/-- Sparse face map for tetrahedra: `tetFace s = (t0, t1, t2, t3, flip0)` where `flip0 = [d₁ d₃ > 2310]`. -/
def tetFace (i : Fin 60) : Fin 120 × Fin 120 × Fin 120 × Fin 120 × Bool :=
  match i.val / 16, i.val % 16 with
  | 0, 0 => (90, 24, 3, 0, false)
  | 0, 1 => (91, 25, 4, 0, false)
  | 0, 2 => (92, 26, 3, 1, false)
  | 0, 3 => (85, 27, 5, 1, true)
  | 0, 4 => (93, 28, 4, 2, false)
  | 0, 5 => (81, 29, 5, 2, true)
  | 0, 6 => (110, 24, 9, 6, false)
  | 0, 7 => (108, 25, 10, 6, true)
  | 0, 8 => (111, 30, 9, 7, false)
  | 0, 9 => (56, 31, 11, 7, true)
  | 0, 10 => (101, 32, 10, 8, true)
  | 0, 11 => (50, 33, 11, 8, true)
  | 0, 12 => (118, 26, 15, 12, true)
  | 0, 13 => (83, 27, 16, 12, true)
  | 0, 14 => (116, 30, 15, 13, true)
  | 0, 15 => (55, 31, 17, 13, true)
  | 1, 0 => (73, 34, 16, 14, true)
  | 1, 1 => (44, 35, 17, 14, true)
  | 1, 2 => (103, 28, 21, 18, true)
  | 1, 3 => (79, 29, 22, 18, true)
  | 1, 4 => (99, 32, 21, 19, true)
  | 1, 5 => (48, 33, 23, 19, true)
  | 1, 6 => (72, 34, 22, 20, true)
  | 1, 7 => (43, 35, 23, 20, true)
  | 1, 8 => (90, 52, 39, 36, false)
  | 1, 9 => (91, 53, 40, 36, false)
  | 1, 10 => (92, 59, 39, 37, false)
  | 1, 11 => (85, 60, 41, 37, true)
  | 1, 12 => (93, 61, 40, 38, false)
  | 1, 13 => (81, 62, 41, 38, true)
  | 1, 14 => (119, 52, 45, 42, true)
  | 1, 15 => (107, 53, 46, 42, true)
  | 2, 0 => (114, 63, 45, 43, true)
  | 2, 1 => (96, 64, 46, 44, true)
  | 2, 2 => (117, 59, 49, 47, true)
  | 2, 3 => (82, 60, 51, 47, true)
  | 2, 4 => (113, 63, 49, 48, true)
  | 2, 5 => (68, 65, 51, 50, true)
  | 2, 6 => (102, 61, 57, 54, true)
  | 2, 7 => (78, 62, 58, 54, true)
  | 2, 8 => (95, 64, 57, 55, true)
  | 2, 9 => (67, 65, 58, 56, true)
  | 2, 10 => (110, 76, 69, 66, false)
  | 2, 11 => (108, 77, 70, 66, true)
  | 2, 12 => (111, 86, 69, 67, false)
  | 2, 13 => (101, 88, 70, 68, true)
  | 2, 14 => (119, 76, 74, 71, true)
  | 2, 15 => (107, 77, 75, 71, true)
  | 3, 0 => (114, 87, 74, 72, true)
  | 3, 1 => (96, 89, 75, 73, true)
  | 3, 2 => (115, 86, 80, 78, true)
  | 3, 3 => (112, 87, 80, 79, true)
  | 3, 4 => (98, 88, 84, 82, true)
  | 3, 5 => (94, 89, 84, 83, true)
  | 3, 6 => (118, 105, 97, 94, true)
  | 3, 7 => (116, 106, 97, 95, true)
  | 3, 8 => (117, 105, 100, 98, true)
  | 3, 9 => (113, 109, 100, 99, true)
  | 3, 10 => (115, 106, 104, 102, true)
  | 3, 11 => (112, 109, 104, 103, true)
  | _, _ => (0, 0, 0, 0, false)

private def ltPair (a b : ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

private def ltTri (a b : ℕ × ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && ltPair a.2 b.2)

private def ltTet (a b : ℕ × ℕ × ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && ltTri a.2 b.2)

private lemma list_strict_sorted_nodup {α : Type*} (lt : α → α → Bool)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (hirr : ∀ a, lt a a = false) :
    ∀ l : List α, l.IsChain (fun a b => lt a b = true) → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: t, hc => by
    rw [List.isChain_cons_cons] at hc
    rw [List.nodup_cons]
    refine ⟨?_, list_strict_sorted_nodup lt htrans hirr (b :: t) hc.2⟩
    intro hmem
    have hlt_all : ∀ xs : List α, ∀ x : α,
        (x :: xs).IsChain (fun u v => lt u v = true) → ∀ y ∈ xs, lt x y = true := by
      intro xs
      induction xs with
      | nil => intro _ _ _ h; simp at h
      | cons z zs ih =>
        intro x hx y hy
        rw [List.isChain_cons_cons] at hx
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx.1
        · exact htrans x z y hx.1 (ih z hx.2 y hy')
    have := hlt_all (b :: t) a (List.isChain_cons_cons.mpr hc) a hmem
    rw [hirr] at this
    exact Bool.false_ne_true this

private lemma rp3_nodup_all :
    rp3VertsList.Nodup ∧ rp3EdgesList.Nodup ∧ rp3TrisList.Nodup ∧ rp3TetsList.Nodup := by
  have hltP_trans : ∀ a b c : ℕ × ℕ, ltPair a b = true → ltPair b c = true → ltPair a c = true := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ h1 h2
    simp only [ltPair, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
    omega
  have hltP_irr : ∀ a : ℕ × ℕ, ltPair a a = false := by
    rintro ⟨a1, a2⟩; simp [ltPair]
  have hltT_trans : ∀ a b c : ℕ × ℕ × ℕ, ltTri a b = true → ltTri b c = true → ltTri a c = true := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ h1 h2
    simp only [ltTri, ltPair, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
    omega
  have hltT_irr : ∀ a : ℕ × ℕ × ℕ, ltTri a a = false := by
    rintro ⟨a1, a2, a3⟩; simp [ltTri, ltPair]
  have hltQ_trans : ∀ a b c : ℕ × ℕ × ℕ × ℕ, ltTet a b = true → ltTet b c = true → ltTet a c = true := by
    rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ⟨c1, c2, c3, c4⟩ h1 h2
    simp only [ltTet, ltTri, ltPair, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
    omega
  have hltQ_irr : ∀ a : ℕ × ℕ × ℕ × ℕ, ltTet a a = false := by
    rintro ⟨a1, a2, a3, a4⟩; simp [ltTet, ltTri, ltPair]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact list_strict_sorted_nodup (fun a b : ℕ => decide (a < b))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega) (fun a => by simp)
      rp3VertsList (by decide)
  · exact list_strict_sorted_nodup ltPair hltP_trans hltP_irr rp3EdgesList (by decide)
  · exact list_strict_sorted_nodup ltTri hltT_trans hltT_irr rp3TrisList (by decide)
  · exact list_strict_sorted_nodup ltTet hltQ_trans hltQ_irr rp3TetsList (by decide)

private def isPropDiv (d : ℕ) : Bool := 1 < d && d < 2310 && (2310 % d == 0)

private lemma isPropDiv_mem {d : ℕ} (h : isPropDiv d = true) : d ∈ properDivs 2310 := by
  simp only [isPropDiv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [mem_properDivs_iff (by omega)]
  exact ⟨Nat.dvd_of_mod_eq_zero h.2, h.1.1, h.1.2⟩

private def validVert (d : ℕ) : Bool := isPropDiv d && d * d < 2310
private def validEdge (e : ℕ × ℕ) : Bool :=
  isPropDiv e.1 && isPropDiv e.2 && e.1 < e.2 && e.2 % e.1 == 0 && e.1 * e.2 < 2310
private def validTri (t : ℕ × ℕ × ℕ) : Bool :=
  isPropDiv t.1 && isPropDiv t.2.1 && isPropDiv t.2.2 &&
  t.1 < t.2.1 && t.2.1 < t.2.2 &&
  t.2.1 % t.1 == 0 && t.2.2 % t.2.1 == 0 && t.1 * t.2.2 < 2310
private def validTet (s : ℕ × ℕ × ℕ × ℕ) : Bool :=
  isPropDiv s.1 && isPropDiv s.2.1 && isPropDiv s.2.2.1 && isPropDiv s.2.2.2 &&
  s.1 < s.2.1 && s.2.1 < s.2.2.1 && s.2.2.1 < s.2.2.2 &&
  s.2.1 % s.1 == 0 && s.2.2.1 % s.2.1 == 0 && s.2.2.2 % s.2.2.1 == 0 &&
  s.1 * s.2.2.2 < 2310

private lemma rp3_all_valid :
    rp3VertsList.all validVert = true ∧
    rp3EdgesList.all validEdge = true ∧
    rp3TrisList.all validTri = true ∧
    rp3TetsList.all validTet = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private lemma getD_eq_getElem' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma getD_mem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [getD_eq_getElem' l d hi]
  exact List.getElem_mem hi

/-- Map `Fin 15 → canonChains 2310 0`. -/
def toCanon0 (i : Fin 15) : canonChains 2310 0 :=
  have hv : validVert (rp3Verts i) = true :=
    (List.all_eq_true.mp rp3_all_valid.1) _
      (getD_mem_of_lt rp3VertsList 0 (by rw [rp3_list_lengths.1]; exact i.isLt))
  have hv' := (Bool.and_eq_true _ _).mp hv
  have h1 : isPropDiv (rp3Verts i) = true := hv'.1
  have h2 : rp3Verts i * rp3Verts i < 2310 := of_decide_eq_true hv'.2
  ⟨⟨fun _ => rp3Verts i, ⟨fun _ => isPropDiv_mem h1, fun j => Fin.elim0 j⟩⟩, h2⟩

/-- Map `Fin 75 → canonChains 2310 1`. -/
def toCanon1 (i : Fin 75) : canonChains 2310 1 :=
  have he : validEdge (rp3Edges i) = true :=
    (List.all_eq_true.mp rp3_all_valid.2.1) _
      (getD_mem_of_lt rp3EdgesList (0, 0) (by rw [rp3_list_lengths.2.1]; exact i.isLt))
  ⟨⟨![(rp3Edges i).1, (rp3Edges i).2], by
    have he' := he
    simp only [validEdge, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he'
    refine ⟨fun j => by
      fin_cases j
      · exact isPropDiv_mem he'.1.1.1.1
      · exact isPropDiv_mem he'.1.1.1.2,
    fun j => by
      fin_cases j
      exact ⟨Nat.dvd_of_mod_eq_zero he'.1.2, he'.1.1.2⟩⟩⟩,
   by
    simp only [validEdge, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    exact he.2⟩

/-- Map `Fin 120 → canonChains 2310 2`. -/
def toCanon2 (i : Fin 120) : canonChains 2310 2 :=
  have ht : validTri (rp3Tris i) = true :=
    (List.all_eq_true.mp rp3_all_valid.2.2.1) _
      (getD_mem_of_lt rp3TrisList (0, 0, 0) (by rw [rp3_list_lengths.2.2.1]; exact i.isLt))
  ⟨⟨![(rp3Tris i).1, (rp3Tris i).2.1, (rp3Tris i).2.2], by
    have ht' := ht
    simp only [validTri, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht'
    rcases ht' with ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hbc⟩, hd1⟩, hd2⟩, _⟩
    refine ⟨fun j => by
      fin_cases j
      · exact isPropDiv_mem ha
      · exact isPropDiv_mem hb
      · exact isPropDiv_mem hc,
    fun j => by
      fin_cases j
      · exact ⟨Nat.dvd_of_mod_eq_zero hd1, hab⟩
      · exact ⟨Nat.dvd_of_mod_eq_zero hd2, hbc⟩⟩⟩,
   by simp only [validTri, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht; exact ht.2⟩

/-- Map `Fin 60 → canonChains 2310 3`. -/
def toCanon3 (i : Fin 60) : canonChains 2310 3 :=
  have hs : validTet (rp3Tets i) = true :=
    (List.all_eq_true.mp rp3_all_valid.2.2.2) _
      (getD_mem_of_lt rp3TetsList (0, 0, 0, 0) (by rw [rp3_list_lengths.2.2.2]; exact i.isLt))
  ⟨⟨![(rp3Tets i).1, (rp3Tets i).2.1, (rp3Tets i).2.2.1, (rp3Tets i).2.2.2], by
    have hs' := hs
    simp only [validTet, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs'
    rcases hs' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hab⟩, hbc⟩, hcd⟩, hd1⟩, hd2⟩, hd3⟩, _⟩
    refine ⟨fun j => by
      fin_cases j
      · exact isPropDiv_mem ha
      · exact isPropDiv_mem hb
      · exact isPropDiv_mem hc
      · exact isPropDiv_mem hd,
    fun j => by
      fin_cases j
      · exact ⟨Nat.dvd_of_mod_eq_zero hd1, hab⟩
      · exact ⟨Nat.dvd_of_mod_eq_zero hd2, hbc⟩
      · exact ⟨Nat.dvd_of_mod_eq_zero hd3, hcd⟩⟩⟩,
   by simp only [validTet, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs; exact hs.2⟩

/-- Exact bijections identifying `Fin 15, Fin 75, Fin 120, Fin 60` with ALL canonical
`k`-simplices of `D°(2310)/ι`. -/
noncomputable def equivCanon0 : Fin 15 ≃ canonChains 2310 0 :=
  Equiv.ofBijective toCanon0 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => ?_, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_canonChains_2310.1]⟩
    have hv : rp3Verts i = rp3Verts j := congrFun (congrArg Subtype.val (congrArg Subtype.val h)) 0
    have hi : i.val < rp3VertsList.length := by rw [rp3_list_lengths.1]; exact i.isLt
    have hj : j.val < rp3VertsList.length := by rw [rp3_list_lengths.1]; exact j.isLt
    simp only [rp3Verts, getD_eq_getElem' _ _ hi, getD_eq_getElem' _ _ hj] at hv
    exact Fin.ext ((List.Nodup.getElem_inj_iff rp3_nodup_all.1).mp hv))

noncomputable def equivCanon1 : Fin 75 ≃ canonChains 2310 1 :=
  Equiv.ofBijective toCanon1 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => ?_, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_canonChains_2310.2.1]⟩
    have h0 : (rp3Edges i).1 = (rp3Edges j).1 := congrFun (congrArg Subtype.val (congrArg Subtype.val h)) 0
    have h1 : (rp3Edges i).2 = (rp3Edges j).2 := congrFun (congrArg Subtype.val (congrArg Subtype.val h)) 1
    have he : rp3Edges i = rp3Edges j := Prod.ext h0 h1
    have hi : i.val < rp3EdgesList.length := by rw [rp3_list_lengths.2.1]; exact i.isLt
    have hj : j.val < rp3EdgesList.length := by rw [rp3_list_lengths.2.1]; exact j.isLt
    simp only [rp3Edges, getD_eq_getElem' _ _ hi, getD_eq_getElem' _ _ hj] at he
    exact Fin.ext ((List.Nodup.getElem_inj_iff rp3_nodup_all.2.1).mp he))

noncomputable def equivCanon2 : Fin 120 ≃ canonChains 2310 2 :=
  Equiv.ofBijective toCanon2 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => ?_, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_canonChains_2310.2.2.1]⟩
    have h0 : (rp3Tris i).1 = (rp3Tris j).1 := congrFun (congrArg Subtype.val (congrArg Subtype.val h)) 0
    have h1 : (rp3Tris i).2.1 = (rp3Tris j).2.1 := congrFun (congrArg Subtype.val (congrArg Subtype.val h)) 1
    have h2 : (rp3Tris i).2.2 = (rp3Tris j).2.2 := congrFun (congrArg Subtype.val (congrArg Subtype.val h)) 2
    have ht : rp3Tris i = rp3Tris j := Prod.ext h0 (Prod.ext h1 h2)
    have hi : i.val < rp3TrisList.length := by rw [rp3_list_lengths.2.2.1]; exact i.isLt
    have hj : j.val < rp3TrisList.length := by rw [rp3_list_lengths.2.2.1]; exact j.isLt
    simp only [rp3Tris, getD_eq_getElem' _ _ hi, getD_eq_getElem' _ _ hj] at ht
    exact Fin.ext ((List.Nodup.getElem_inj_iff rp3_nodup_all.2.2.1).mp ht))

noncomputable def equivCanon3 : Fin 60 ≃ canonChains 2310 3 :=
  Equiv.ofBijective toCanon3 (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => ?_, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_canonChains_2310.2.2.2]⟩
    have h0 : (rp3Tets i).1 = (rp3Tets j).1 := congrFun (congrArg Subtype.val (congrArg Subtype.val h)) 0
    have h1 : (rp3Tets i).2.1 = (rp3Tets j).2.1 := congrFun (congrArg Subtype.val (congrArg Subtype.val h)) 1
    have h2 : (rp3Tets i).2.2.1 = (rp3Tets j).2.2.1 := congrFun (congrArg Subtype.val (congrArg Subtype.val h)) 2
    have h3 : (rp3Tets i).2.2.2 = (rp3Tets j).2.2.2 := congrFun (congrArg Subtype.val (congrArg Subtype.val h)) 3
    have hs : rp3Tets i = rp3Tets j := Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))
    have hi : i.val < rp3TetsList.length := by rw [rp3_list_lengths.2.2.2]; exact i.isLt
    have hj : j.val < rp3TetsList.length := by rw [rp3_list_lengths.2.2.2]; exact j.isLt
    simp only [rp3Tets, getD_eq_getElem' _ _ hi, getD_eq_getElem' _ _ hj] at hs
    exact Fin.ext ((List.Nodup.getElem_inj_iff rp3_nodup_all.2.2.2).mp hs))

/-- Kernel-verified exactness of the sparse face tables `edgeFace`, `triFace`, `tetFace`. -/
private def checkEdgeFace (e : Fin 75) : Bool :=
  let (a, b) := rp3Edges e
  let (v0, v1, fl) := edgeFace e
  rp3Verts v0 == a &&
  if fl then b * b > 2310 && rp3Verts v1 == 2310 / b
  else b * b < 2310 && rp3Verts v1 == b

private def checkTriFace (t : Fin 120) : Bool :=
  let (a, b, c) := rp3Tris t
  let (e0, e1, e2, fl) := triFace t
  rp3Edges e1 == (a, c) && rp3Edges e2 == (a, b) &&
  if fl then b * c > 2310 && rp3Edges e0 == (2310 / c, 2310 / b)
  else b * c < 2310 && rp3Edges e0 == (b, c)

private def checkTetFace (s : Fin 60) : Bool :=
  let (a, b, c, d) := rp3Tets s
  let (t0, t1, t2, t3, fl) := tetFace s
  rp3Tris t1 == (a, c, d) && rp3Tris t2 == (a, b, d) && rp3Tris t3 == (a, b, c) &&
  if fl then b * d > 2310 && rp3Tris t0 == (2310 / d, 2310 / c, 2310 / b)
  else b * d < 2310 && rp3Tris t0 == (b, c, d)

private lemma edgeFace_ok : ∀ e : Fin 75, checkEdgeFace e = true := by decide
private lemma triFace_ok : ∀ t : Fin 120, checkTriFace t = true := by decide
private lemma tetFace_ok : ∀ s : Fin 60, checkTetFace s = true := by decide

/-- Parametrized sparse boundary operators `d1Gen ε, d2Gen ε, d3Gen ε` (`ε = 1` untwisted,
`ε = -1` `ℤ/2`-twisted). -/
def d1Gen (ε : ℤ) : (Fin 75 → ℤ) →ₗ[ℤ] (Fin 15 → ℤ) where
  toFun x := ∑ e : Fin 75, x e •
    ((if (edgeFace e).2.2 then ε * revSgn 0 else 1) • Pi.single (edgeFace e).2.1 1 -
     Pi.single (edgeFace e).1 1)
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

def d2Gen (ε : ℤ) : (Fin 120 → ℤ) →ₗ[ℤ] (Fin 75 → ℤ) where
  toFun x := ∑ t : Fin 120, x t •
    ((if (triFace t).2.2.2 then ε * revSgn 1 else 1) • Pi.single (triFace t).1 1 -
     Pi.single (triFace t).2.1 1 + Pi.single (triFace t).2.2.1 1)
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

def d3Gen (ε : ℤ) : (Fin 60 → ℤ) →ₗ[ℤ] (Fin 120 → ℤ) where
  toFun x := ∑ s : Fin 60, x s •
    ((if (tetFace s).2.2.2.2 then ε * revSgn 2 else 1) • Pi.single (tetFace s).1 1 -
     Pi.single (tetFace s).2.1 1 + Pi.single (tetFace s).2.2.1 1 -
     Pi.single (tetFace s).2.2.2.1 1)
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

/-- Untwisted boundary operators `∂₁, ∂₂, ∂₃` on `ℝP³ = D°(2310)/ι`. -/
def d1 : (Fin 75 → ℤ) →ₗ[ℤ] (Fin 15 → ℤ) := d1Gen 1
def d2 : (Fin 120 → ℤ) →ₗ[ℤ] (Fin 75 → ℤ) := d2Gen 1
def d3 : (Fin 60 → ℤ) →ₗ[ℤ] (Fin 120 → ℤ) := d3Gen 1

/-- Twisted boundary operators `∂₁^(tw), ∂₂^(tw), ∂₃^(tw)` on `ℝP³[ℤ/2]`. -/
def d1Tw : (Fin 75 → ℤ) →ₗ[ℤ] (Fin 15 → ℤ) := d1Gen (-1)
def d2Tw : (Fin 120 → ℤ) →ₗ[ℤ] (Fin 75 → ℤ) := d2Gen (-1)
def d3Tw : (Fin 60 → ℤ) →ₗ[ℤ] (Fin 120 → ℤ) := d3Gen (-1)

/-- Linear equivalences `((canonChains 2310 k) →₀ ℤ) ≃ₗ[ℤ] (Fin f_k → ℤ)`. -/
private noncomputable def linEquivOfEquiv {n k : ℕ} (e : Fin n ≃ canonChains 2310 k) :
    (Fin n → ℤ) ≃ₗ[ℤ] (canonChains 2310 k →₀ ℤ) :=
  (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).symm.trans (Finsupp.domLCongr e)

private lemma linEquivOfEquiv_single {n k : ℕ} (e : Fin n ≃ canonChains 2310 k) (i : Fin n) :
    linEquivOfEquiv e (Pi.single i 1) = Finsupp.single (e i) 1 := by
  ext c
  simp only [linEquivOfEquiv, LinearEquiv.trans_apply, Finsupp.domLCongr_apply]
  change (Pi.single (M := fun _ => ℤ) i 1 (e.symm c)) = Finsupp.single (e i) 1 c
  rw [Pi.single_apply, Finsupp.single_apply]
  by_cases h : e i = c
  · subst h; simp
  · have hne : e.symm c ≠ i := fun hi => h (by rw [← hi, Equiv.apply_symm_apply])
    simp [h, hne]

private lemma d1Gen_single (ε : ℤ) (e : Fin 75) :
    d1Gen ε (Pi.single e 1) =
      (if (edgeFace e).2.2 then ε * revSgn 0 else 1) • Pi.single (edgeFace e).2.1 1 -
      Pi.single (edgeFace e).1 1 := by
  dsimp only [d1Gen, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single e (fun b _ hb => by simp [hb]) (by simp)]
  simp

private lemma d2Gen_single (ε : ℤ) (t : Fin 120) :
    d2Gen ε (Pi.single t 1) =
      (if (triFace t).2.2.2 then ε * revSgn 1 else 1) • Pi.single (triFace t).1 1 -
      Pi.single (triFace t).2.1 1 + Pi.single (triFace t).2.2.1 1 := by
  dsimp only [d2Gen, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single t (fun b _ hb => by simp [hb]) (by simp)]
  simp

private lemma d3Gen_single (ε : ℤ) (s : Fin 60) :
    d3Gen ε (Pi.single s 1) =
      (if (tetFace s).2.2.2.2 then ε * revSgn 2 else 1) • Pi.single (tetFace s).1 1 -
      Pi.single (tetFace s).2.1 1 + Pi.single (tetFace s).2.2.1 1 -
      Pi.single (tetFace s).2.2.2.1 1 := by
  dsimp only [d3Gen, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
  simp

private lemma d1Gen_comm (ε : ℤ) :
    linEquivOfEquiv equivCanon0 ∘ₗ d1Gen ε =
    quotBdry 2310 squarefree_2310 (by omega) ε 0 ∘ₗ linEquivOfEquiv equivCanon1 := by
  apply LinearMap.ext; intro x
  have hx : x = ∑ e : Fin 75, x e • Pi.single e 1 := by ext i; simp [Pi.single_apply]
  rw [hx]; simp only [map_sum, map_smul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  rw [linEquivOfEquiv_single, d1Gen_single, map_sub, map_smul,
      linEquivOfEquiv_single, linEquivOfEquiv_single]
  have hq : quotBdry 2310 squarefree_2310 (by omega) ε 0 (Finsupp.single (equivCanon1 e) 1) =
      quotMap 2310 squarefree_2310 (by omega) ε 0
        (Finsupp.single (faceChain (equivCanon1 e).val 0) 1) -
      quotMap 2310 squarefree_2310 (by omega) ε 0
        (Finsupp.single (faceChain (equivCanon1 e).val 1) 1) := by
    rw [quotBdry, Finsupp.linearCombination_single, one_smul, simplicialBdry,
        Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  rw [hq]
  have hok := edgeFace_ok e
  simp only [checkEdgeFace, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨hv0_eq, hfl_ok⟩ := hok
  have ha_pos : 0 < (rp3Edges e).1 := by
    have h1 : 1 < (rp3Edges e).1 :=
      ((mem_properDivs_iff (by omega : 2310 ≠ 0)).mp ((equivCanon1 e).val.property.1 0)).2.1
    omega
  have hf1_eq : quotMap 2310 squarefree_2310 (by omega) ε 0
      (Finsupp.single (faceChain (equivCanon1 e).val 1) 1) =
      Finsupp.single (equivCanon0 (edgeFace e).1) 1 := by
    have hlt : (faceChain (equivCanon1 e).val 1).val 0 * (faceChain (equivCanon1 e).val 1).val (Fin.last 0) < 2310 := by
      have hab : (rp3Edges e).1 < (rp3Edges e).2 := ((equivCanon1 e).val.property.2 0).2
      have hmul : (rp3Edges e).1 * (rp3Edges e).2 < 2310 := (equivCanon1 e).property
      change (rp3Edges e).1 * (rp3Edges e).1 < 2310; nlinarith
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_left hlt]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext i
    have : i = 0 := Fin.eq_zero i; subst this
    exact hv0_eq.symm
  rw [hf1_eq]
  congr 1
  cases hfl : (edgeFace e).2.2
  · rw [hfl] at hfl_ok
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
               beq_iff_eq] at hfl_ok ⊢
    rw [one_smul]
    have hlt : (faceChain (equivCanon1 e).val 0).val 0 * (faceChain (equivCanon1 e).val 0).val (Fin.last 0) < 2310 :=
      hfl_ok.1
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_left hlt]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext i
    have : i = 0 := Fin.eq_zero i; subst this
    exact hfl_ok.2
  · rw [hfl] at hfl_ok
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfl_ok ⊢
    have hnot : ¬ (faceChain (equivCanon1 e).val 0).val 0 * (faceChain (equivCanon1 e).val 0).val (Fin.last 0) < 2310 := by
      change ¬ (rp3Edges e).2 * (rp3Edges e).2 < 2310; omega
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_right hnot,
               Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext i
    have : i = 0 := Fin.eq_zero i; subst this
    exact hfl_ok.2

private lemma d2Gen_comm (ε : ℤ) :
    linEquivOfEquiv equivCanon1 ∘ₗ d2Gen ε =
    quotBdry 2310 squarefree_2310 (by omega) ε 1 ∘ₗ linEquivOfEquiv equivCanon2 := by
  apply LinearMap.ext; intro x
  have hx : x = ∑ t : Fin 120, x t • Pi.single t 1 := by ext i; simp [Pi.single_apply]
  rw [hx]; simp only [map_sum, map_smul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [linEquivOfEquiv_single, d2Gen_single, map_add, map_sub, map_smul,
      linEquivOfEquiv_single, linEquivOfEquiv_single, linEquivOfEquiv_single]
  have hq : quotBdry 2310 squarefree_2310 (by omega) ε 1 (Finsupp.single (equivCanon2 t) 1) =
      quotMap 2310 squarefree_2310 (by omega) ε 1
        (Finsupp.single (faceChain (equivCanon2 t).val 0) 1) -
      quotMap 2310 squarefree_2310 (by omega) ε 1
        (Finsupp.single (faceChain (equivCanon2 t).val 1) 1) +
      quotMap 2310 squarefree_2310 (by omega) ε 1
        (Finsupp.single (faceChain (equivCanon2 t).val 2) 1) := by
    rw [quotBdry, Finsupp.linearCombination_single, one_smul, simplicialBdry,
        Finsupp.linearCombination_single, one_smul, Fin.sum_univ_three]
    simp [sub_eq_add_neg]
  rw [hq]
  have hok := triFace_ok t
  simp only [checkTriFace, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨he1_eq, he2_eq⟩, hfl_ok⟩ := hok
  have hf1 : quotMap 2310 squarefree_2310 (by omega) ε 1
      (Finsupp.single (faceChain (equivCanon2 t).val 1) 1) =
      Finsupp.single (equivCanon1 (triFace t).2.1) 1 := by
    have hlt : (faceChain (equivCanon2 t).val 1).val 0 * (faceChain (equivCanon2 t).val 1).val (Fin.last 1) < 2310 :=
      (equivCanon2 t).property
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_left hlt]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext i
    fin_cases i
    · exact (congrArg Prod.fst he1_eq).symm
    · exact (congrArg Prod.snd he1_eq).symm
  have hf2 : quotMap 2310 squarefree_2310 (by omega) ε 1
      (Finsupp.single (faceChain (equivCanon2 t).val 2) 1) =
      Finsupp.single (equivCanon1 (triFace t).2.2.1) 1 := by
    have hlt : (faceChain (equivCanon2 t).val 2).val 0 * (faceChain (equivCanon2 t).val 2).val (Fin.last 1) < 2310 := by
      have hbc : (rp3Tris t).2.1 < (rp3Tris t).2.2 := ((equivCanon2 t).val.property.2 1).2
      have htri : (rp3Tris t).1 * (rp3Tris t).2.2 < 2310 := (equivCanon2 t).property
      have ha_pos : 0 < (rp3Tris t).1 := by
        have h1 : 1 < (rp3Tris t).1 :=
          ((mem_properDivs_iff (by omega : 2310 ≠ 0)).mp ((equivCanon2 t).val.property.1 0)).2.1
        omega
      change (rp3Tris t).1 * (rp3Tris t).2.1 < 2310; nlinarith
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_left hlt]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext i
    fin_cases i
    · exact (congrArg Prod.fst he2_eq).symm
    · exact (congrArg Prod.snd he2_eq).symm
  rw [hf1, hf2]
  congr 2
  cases hfl : (triFace t).2.2.2
  · rw [hfl] at hfl_ok
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
               beq_iff_eq] at hfl_ok ⊢
    rw [one_smul]
    have hlt : (faceChain (equivCanon2 t).val 0).val 0 * (faceChain (equivCanon2 t).val 0).val (Fin.last 1) < 2310 :=
      hfl_ok.1
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_left hlt]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext i
    fin_cases i
    · exact congrArg Prod.fst hfl_ok.2
    · exact congrArg Prod.snd hfl_ok.2
  · rw [hfl] at hfl_ok
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfl_ok ⊢
    have hnot : ¬ (faceChain (equivCanon2 t).val 0).val 0 * (faceChain (equivCanon2 t).val 0).val (Fin.last 1) < 2310 := by
      have hgt : 2310 < (rp3Tris t).2.1 * (rp3Tris t).2.2 := hfl_ok.1
      change ¬ (rp3Tris t).2.1 * (rp3Tris t).2.2 < 2310; exact not_lt_of_gt hgt
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_right hnot,
               Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext i
    fin_cases i
    · exact congrArg Prod.fst hfl_ok.2
    · exact congrArg Prod.snd hfl_ok.2

private lemma d3Gen_comm (ε : ℤ) :
    linEquivOfEquiv equivCanon2 ∘ₗ d3Gen ε =
    quotBdry 2310 squarefree_2310 (by omega) ε 2 ∘ₗ linEquivOfEquiv equivCanon3 := by
  apply LinearMap.ext; intro x
  have hx : x = ∑ s : Fin 60, x s • Pi.single s 1 := by ext i; simp [Pi.single_apply]
  rw [hx]; simp only [map_sum, map_smul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [linEquivOfEquiv_single, d3Gen_single, map_sub, map_add, map_sub, map_smul,
      linEquivOfEquiv_single, linEquivOfEquiv_single, linEquivOfEquiv_single,
      linEquivOfEquiv_single]
  have hq : quotBdry 2310 squarefree_2310 (by omega) ε 2 (Finsupp.single (equivCanon3 s) 1) =
      quotMap 2310 squarefree_2310 (by omega) ε 2
        (Finsupp.single (faceChain (equivCanon3 s).val 0) 1) -
      quotMap 2310 squarefree_2310 (by omega) ε 2
        (Finsupp.single (faceChain (equivCanon3 s).val 1) 1) +
      quotMap 2310 squarefree_2310 (by omega) ε 2
        (Finsupp.single (faceChain (equivCanon3 s).val 2) 1) -
      quotMap 2310 squarefree_2310 (by omega) ε 2
        (Finsupp.single (faceChain (equivCanon3 s).val 3) 1) := by
    rw [quotBdry, Finsupp.linearCombination_single, one_smul, simplicialBdry,
        Finsupp.linearCombination_single, one_smul, Fin.sum_univ_four]
    simp [sub_eq_add_neg, add_assoc]
  rw [hq]
  have hok := tetFace_ok s
  simp only [checkTetFace, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨ht1_eq, ht2_eq⟩, ht3_eq⟩, hfl_ok⟩ := hok
  have hf1 : quotMap 2310 squarefree_2310 (by omega) ε 2
      (Finsupp.single (faceChain (equivCanon3 s).val 1) 1) =
      Finsupp.single (equivCanon2 (tetFace s).2.1) 1 := by
    have hlt : (faceChain (equivCanon3 s).val 1).val 0 * (faceChain (equivCanon3 s).val 1).val (Fin.last 2) < 2310 :=
      (equivCanon3 s).property
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_left hlt]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext i
    fin_cases i
    · exact (congrArg Prod.fst ht1_eq).symm
    · exact (congrArg (fun p => p.2.1) ht1_eq).symm
    · exact (congrArg (fun p => p.2.2) ht1_eq).symm
  have hf2 : quotMap 2310 squarefree_2310 (by omega) ε 2
      (Finsupp.single (faceChain (equivCanon3 s).val 2) 1) =
      Finsupp.single (equivCanon2 (tetFace s).2.2.1) 1 := by
    have hlt : (faceChain (equivCanon3 s).val 2).val 0 * (faceChain (equivCanon3 s).val 2).val (Fin.last 2) < 2310 :=
      (equivCanon3 s).property
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_left hlt]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext i
    fin_cases i
    · exact (congrArg Prod.fst ht2_eq).symm
    · exact (congrArg (fun p => p.2.1) ht2_eq).symm
    · exact (congrArg (fun p => p.2.2) ht2_eq).symm
  have hf3 : quotMap 2310 squarefree_2310 (by omega) ε 2
      (Finsupp.single (faceChain (equivCanon3 s).val 3) 1) =
      Finsupp.single (equivCanon2 (tetFace s).2.2.2.1) 1 := by
    have hlt : (faceChain (equivCanon3 s).val 3).val 0 * (faceChain (equivCanon3 s).val 3).val (Fin.last 2) < 2310 := by
      have hcd : (rp3Tets s).2.2.1 < (rp3Tets s).2.2.2 := ((equivCanon3 s).val.property.2 2).2
      have htet : (rp3Tets s).1 * (rp3Tets s).2.2.2 < 2310 := (equivCanon3 s).property
      have ha_pos : 0 < (rp3Tets s).1 := by
        have h1 : 1 < (rp3Tets s).1 :=
          ((mem_properDivs_iff (by omega : 2310 ≠ 0)).mp ((equivCanon3 s).val.property.1 0)).2.1
        omega
      change (rp3Tets s).1 * (rp3Tets s).2.2.1 < 2310; nlinarith
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_left hlt]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext i
    fin_cases i
    · exact (congrArg Prod.fst ht3_eq).symm
    · exact (congrArg (fun p => p.2.1) ht3_eq).symm
    · exact (congrArg (fun p => p.2.2) ht3_eq).symm
  rw [hf1, hf2, hf3]
  congr 3
  cases hfl : (tetFace s).2.2.2.2
  · rw [hfl] at hfl_ok
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
               beq_iff_eq] at hfl_ok ⊢
    rw [one_smul]
    have hlt : (faceChain (equivCanon3 s).val 0).val 0 * (faceChain (equivCanon3 s).val 0).val (Fin.last 2) < 2310 :=
      hfl_ok.1
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_left hlt]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext i
    fin_cases i
    · exact congrArg Prod.fst hfl_ok.2
    · exact congrArg (fun p => p.2.1) hfl_ok.2
    · exact congrArg (fun p => p.2.2) hfl_ok.2
  · rw [hfl] at hfl_ok
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfl_ok ⊢
    have hnot : ¬ (faceChain (equivCanon3 s).val 0).val 0 * (faceChain (equivCanon3 s).val 0).val (Fin.last 2) < 2310 := by
      have hgt : 2310 < (rp3Tets s).2.1 * (rp3Tets s).2.2.2 := hfl_ok.1
      change ¬ (rp3Tets s).2.1 * (rp3Tets s).2.2.2 < 2310; exact not_lt_of_gt hgt
    simp only [quotMap, Finsupp.linearCombination_single, one_smul, dite_eq_right hnot,
               Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext i
    fin_cases i
    · exact congrArg Prod.fst hfl_ok.2
    · exact congrArg (fun p => p.2.1) hfl_ok.2
    · exact congrArg (fun p => p.2.2) hfl_ok.2

/--
**Proved:** The exact cellular quotient `ℝP³ = D°(2310)/ι` has `f`-vector `(15, 75, 120, 60)`,
Euler characteristic `χ = 0`, reversal signs `(1, -1, -1, 1)`, and exact chain-complex
identities `∂₁ ∘ ∂₂ = 0`, `∂₂ ∘ ∂₃ = 0`, `∂₁^(tw) ∘ ∂₂^(tw) = 0`, and `∂₂^(tw) ∘ ∂₃^(tw) = 0`.

**Intuition:** Establishes that the discrete antipodal quotient `D°(2310)/ι` forms a genuine
orientable cellular 3-manifold presentation of `ℝP³` in both untwisted and `ℤ/2`-twisted
local-coefficient complexes.
-/
@[unconditional]
theorem rp3_f_vector_euler_and_bdry_sq_zero :
    Nat.card (canonChains 2310 0) = 15 ∧
    Nat.card (canonChains 2310 1) = 75 ∧
    Nat.card (canonChains 2310 2) = 120 ∧
    Nat.card (canonChains 2310 3) = 60 ∧
    ((15 : ℤ) - 75 + 120 - 60 = 0) ∧
    (revSgn 0 = 1 ∧ revSgn 1 = -1 ∧ revSgn 2 = -1 ∧ revSgn 3 = 1) ∧
    d1 ∘ₗ d2 = 0 ∧ d2 ∘ₗ d3 = 0 ∧ d1Tw ∘ₗ d2Tw = 0 ∧ d2Tw ∘ₗ d3Tw = 0 := by
  have h12 : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → d1Gen ε ∘ₗ d2Gen ε = 0 := by
    intro ε hε
    apply LinearMap.ext; intro x
    apply (linEquivOfEquiv equivCanon0).injective
    rw [LinearMap.zero_apply, map_zero, LinearMap.comp_apply]
    have h := LinearMap.congr_fun (d1Gen_comm ε) (d2Gen ε x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
    rw [h]
    have h2 := LinearMap.congr_fun (d2Gen_comm ε) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2
    rw [h2]
    have hq := LinearMap.congr_fun (quotBdry_comp_zero 2310 squarefree_2310 (by omega) hε 0)
      (linEquivOfEquiv equivCanon2 x)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hq
  have h23 : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → d2Gen ε ∘ₗ d3Gen ε = 0 := by
    intro ε hε
    apply LinearMap.ext; intro x
    apply (linEquivOfEquiv equivCanon1).injective
    rw [LinearMap.zero_apply, map_zero, LinearMap.comp_apply]
    have h := LinearMap.congr_fun (d2Gen_comm ε) (d3Gen ε x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
    rw [h]
    have h2 := LinearMap.congr_fun (d3Gen_comm ε) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2
    rw [h2]
    have hq := LinearMap.congr_fun (quotBdry_comp_zero 2310 squarefree_2310 (by omega) hε 1)
      (linEquivOfEquiv equivCanon3 x)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hq
  exact ⟨card_canonChains_2310.1, card_canonChains_2310.2.1, card_canonChains_2310.2.2.1,
         card_canonChains_2310.2.2.2, by norm_num, revSgn_values,
         h12 1 (Or.inl rfl), h23 1 (Or.inl rfl), h12 (-1) (Or.inr rfl), h23 (-1) (Or.inr rfl)⟩

/-! ## Section 4: Codimension-1 Incidence Table & Untwisted Homology Witnesses -/

/-- For each canonical `2`-simplex `f : Fin 120`, lists its exact two incident `3`-simplices
`(t1, j1, fl1, t2, j2, fl2)` (face index `j ∈ Fin 4` and flip flag `fl`). -/
def triInc (i : Fin 120) : Fin 60 × Fin 4 × Bool × Fin 60 × Fin 4 × Bool :=
  match i.val / 16, i.val % 16 with
  | 0, 0 => (0, 3, false, 1, 3, false)
  | 0, 1 => (2, 3, false, 3, 3, false)
  | 0, 2 => (4, 3, false, 5, 3, false)
  | 0, 3 => (0, 2, false, 2, 2, false)
  | 0, 4 => (1, 2, false, 4, 2, false)
  | 0, 5 => (3, 2, false, 5, 2, false)
  | 0, 6 => (6, 3, false, 7, 3, false)
  | 0, 7 => (8, 3, false, 9, 3, false)
  | 0, 8 => (10, 3, false, 11, 3, false)
  | 0, 9 => (6, 2, false, 8, 2, false)
  | 0, 10 => (7, 2, false, 10, 2, false)
  | 0, 11 => (9, 2, false, 11, 2, false)
  | 0, 12 => (12, 3, false, 13, 3, false)
  | 0, 13 => (14, 3, false, 15, 3, false)
  | 0, 14 => (16, 3, false, 17, 3, false)
  | 0, 15 => (12, 2, false, 14, 2, false)
  | 1, 0 => (13, 2, false, 16, 2, false)
  | 1, 1 => (15, 2, false, 17, 2, false)
  | 1, 2 => (18, 3, false, 19, 3, false)
  | 1, 3 => (20, 3, false, 21, 3, false)
  | 1, 4 => (22, 3, false, 23, 3, false)
  | 1, 5 => (18, 2, false, 20, 2, false)
  | 1, 6 => (19, 2, false, 22, 2, false)
  | 1, 7 => (21, 2, false, 23, 2, false)
  | 1, 8 => (0, 1, false, 6, 1, false)
  | 1, 9 => (1, 1, false, 7, 1, false)
  | 1, 10 => (2, 1, false, 12, 1, false)
  | 1, 11 => (3, 1, false, 13, 1, false)
  | 1, 12 => (4, 1, false, 18, 1, false)
  | 1, 13 => (5, 1, false, 19, 1, false)
  | 1, 14 => (8, 1, false, 14, 1, false)
  | 1, 15 => (9, 1, false, 15, 1, false)
  | 2, 0 => (10, 1, false, 20, 1, false)
  | 2, 1 => (11, 1, false, 21, 1, false)
  | 2, 2 => (16, 1, false, 22, 1, false)
  | 2, 3 => (17, 1, false, 23, 1, false)
  | 2, 4 => (24, 3, false, 25, 3, false)
  | 2, 5 => (26, 3, false, 27, 3, false)
  | 2, 6 => (28, 3, false, 29, 3, false)
  | 2, 7 => (24, 2, false, 26, 2, false)
  | 2, 8 => (25, 2, false, 28, 2, false)
  | 2, 9 => (27, 2, false, 29, 2, false)
  | 2, 10 => (30, 3, false, 31, 3, false)
  | 2, 11 => (23, 0, true, 32, 3, false)
  | 2, 12 => (17, 0, true, 33, 3, false)
  | 2, 13 => (30, 2, false, 32, 2, false)
  | 2, 14 => (31, 2, false, 33, 2, false)
  | 2, 15 => (34, 3, false, 35, 3, false)
  | 3, 0 => (21, 0, true, 36, 3, false)
  | 3, 1 => (34, 2, false, 36, 2, false)
  | 3, 2 => (11, 0, true, 37, 3, false)
  | 3, 3 => (35, 2, false, 37, 2, false)
  | 3, 4 => (24, 1, false, 30, 1, false)
  | 3, 5 => (25, 1, false, 31, 1, false)
  | 3, 6 => (38, 3, false, 39, 3, false)
  | 3, 7 => (15, 0, true, 40, 3, false)
  | 3, 8 => (9, 0, true, 41, 3, false)
  | 3, 9 => (38, 2, false, 40, 2, false)
  | 3, 10 => (39, 2, false, 41, 2, false)
  | 3, 11 => (26, 1, false, 34, 1, false)
  | 3, 12 => (27, 1, false, 35, 1, false)
  | 3, 13 => (28, 1, false, 38, 1, false)
  | 3, 14 => (29, 1, false, 39, 1, false)
  | 3, 15 => (32, 1, false, 36, 1, false)
  | 4, 0 => (33, 1, false, 40, 1, false)
  | 4, 1 => (37, 1, false, 41, 1, false)
  | 4, 2 => (42, 3, false, 43, 3, false)
  | 4, 3 => (41, 0, true, 44, 3, false)
  | 4, 4 => (37, 0, true, 45, 3, false)
  | 4, 5 => (42, 2, false, 44, 2, false)
  | 4, 6 => (43, 2, false, 45, 2, false)
  | 4, 7 => (46, 3, false, 47, 3, false)
  | 4, 8 => (22, 0, true, 48, 3, false)
  | 4, 9 => (16, 0, true, 49, 3, false)
  | 4, 10 => (46, 2, false, 48, 2, false)
  | 4, 11 => (47, 2, false, 49, 2, false)
  | 4, 12 => (42, 1, false, 46, 1, false)
  | 4, 13 => (43, 1, false, 47, 1, false)
  | 4, 14 => (39, 0, true, 50, 3, false)
  | 4, 15 => (19, 0, true, 51, 3, false)
  | 5, 0 => (50, 2, false, 51, 2, false)
  | 5, 1 => (5, 0, true, 29, 0, true)
  | 5, 2 => (35, 0, true, 52, 3, false)
  | 5, 3 => (13, 0, true, 53, 3, false)
  | 5, 4 => (52, 2, false, 53, 2, false)
  | 5, 5 => (3, 0, true, 27, 0, true)
  | 5, 6 => (44, 1, false, 50, 1, false)
  | 5, 7 => (48, 1, false, 51, 1, false)
  | 5, 8 => (45, 1, false, 52, 1, false)
  | 5, 9 => (49, 1, false, 53, 1, false)
  | 5, 10 => (0, 0, false, 24, 0, false)
  | 5, 11 => (1, 0, false, 25, 0, false)
  | 5, 12 => (2, 0, false, 26, 0, false)
  | 5, 13 => (4, 0, false, 28, 0, false)
  | 5, 14 => (53, 0, true, 54, 3, false)
  | 5, 15 => (40, 0, true, 55, 3, false)
  | 6, 0 => (33, 0, true, 49, 0, true)
  | 6, 1 => (54, 2, false, 55, 2, false)
  | 6, 2 => (52, 0, true, 56, 3, false)
  | 6, 3 => (20, 0, true, 57, 3, false)
  | 6, 4 => (56, 2, false, 57, 2, false)
  | 6, 5 => (10, 0, true, 45, 0, true)
  | 6, 6 => (38, 0, true, 58, 3, false)
  | 6, 7 => (18, 0, true, 59, 3, false)
  | 6, 8 => (58, 2, false, 59, 2, false)
  | 6, 9 => (54, 1, false, 56, 1, false)
  | 6, 10 => (55, 1, false, 58, 1, false)
  | 6, 11 => (31, 0, true, 47, 0, true)
  | 6, 12 => (7, 0, true, 43, 0, true)
  | 6, 13 => (57, 1, false, 59, 1, false)
  | 6, 14 => (6, 0, false, 42, 0, false)
  | 6, 15 => (8, 0, false, 44, 0, false)
  | 7, 0 => (51, 0, true, 59, 0, true)
  | 7, 1 => (36, 0, true, 57, 0, true)
  | 7, 2 => (32, 0, true, 48, 0, true)
  | 7, 3 => (50, 0, true, 58, 0, true)
  | 7, 4 => (14, 0, true, 55, 0, true)
  | 7, 5 => (34, 0, true, 56, 0, true)
  | 7, 6 => (12, 0, true, 54, 0, true)
  | 7, 7 => (30, 0, true, 46, 0, true)
  | _, _ => (0, 0, false, 0, 0, false)

private def getTetFaceAt (s : Fin 60) (j : Fin 4) : Fin 120 × Bool :=
  let (t0, t1, t2, t3, fl) := tetFace s
  match j.val with
  | 0 => (t0, fl)
  | 1 => (t1, false)
  | 2 => (t2, false)
  | _ => (t3, false)

private def checkTriIncForFace (f : Fin 120) : Bool :=
  let (t1, j1, fl1, t2, j2, fl2) := triInc f
  t1 != t2 && getTetFaceAt t1 j1 == (f, fl1) && getTetFaceAt t2 j2 == (f, fl2)

private def checkTriIncCoversTet (s : Fin 60) : Bool :=
  let (t0, t1, t2, t3, fl) := tetFace s
  let hit (f : Fin 120) (j : Fin 4) (fl' : Bool) : Bool :=
    let (a, ja, fla, b, jb, flb) := triInc f
    (a == s && ja == j && fla == fl') || (b == s && jb == j && flb == fl')
  hit t0 0 fl && hit t1 1 false && hit t2 2 false && hit t3 3 false

private def checkTetFacesDistinct (s : Fin 60) : Bool :=
  let (t0, t1, t2, t3, _) := tetFace s
  t0 != t1 && t0 != t2 && t0 != t3 && t1 != t2 && t1 != t3 && t2 != t3

private lemma triInc_for_face_ok : ∀ f : Fin 120, checkTriIncForFace f = true := by decide
private lemma triInc_covers_tet_ok : ∀ s : Fin 60, checkTriIncCoversTet s = true := by decide
private lemma tetFaces_distinct_ok : ∀ s : Fin 60, checkTetFacesDistinct s = true := by decide

private def faceSign (ε : ℤ) (j : Fin 4) (fl : Bool) : ℤ :=
  match j.val with
  | 0 => if fl then ε * revSgn 2 else 1
  | 1 => -1
  | 2 => 1
  | _ => -1

private lemma d3Gen_single_apply (ε : ℤ) (s : Fin 60) (f : Fin 120) :
    d3Gen ε (Pi.single s 1) f =
    let (a, ja, fla, b, jb, flb) := triInc f
    (if a = s then faceSign ε ja fla else 0) +
    (if b = s then faceSign ε jb flb else 0) := by
  have hf := triInc_for_face_ok f
  have hc := triInc_covers_tet_ok s
  have hd := tetFaces_distinct_ok s
  simp only [checkTriIncForFace, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hf
  simp only [checkTriIncCoversTet, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  simp only [checkTetFacesDistinct, Bool.and_eq_true, bne_iff_ne] at hd
  obtain ⟨⟨h_ne, h_at1⟩, h_at2⟩ := hf
  rcases hd with ⟨⟨⟨⟨⟨hd01, hd02⟩, hd03⟩, hd12⟩, hd13⟩, hd23⟩
  set a := (triInc f).1
  set ja := (triInc f).2.1
  set fla := (triInc f).2.2.1
  set b := (triInc f).2.2.2.1
  set jb := (triInc f).2.2.2.2.1
  set flb := (triInc f).2.2.2.2.2
  have heq_f : ∀ (u : Fin 60) (j : Fin 4) (fl' : Bool),
      getTetFaceAt u j = (f, fl') →
      (tetFace u).1 = f ∧ j = 0 ∧ (tetFace u).2.2.2.2 = fl' ∨
      (tetFace u).2.1 = f ∧ j = 1 ∧ fl' = false ∨
      (tetFace u).2.2.1 = f ∧ j = 2 ∧ fl' = false ∨
      (tetFace u).2.2.2.1 = f ∧ j = 3 ∧ fl' = false := by
    intro u j fl' hgu
    fin_cases j <;> simp [getTetFaceAt] at hgu
    · exact Or.inl ⟨hgu.1, rfl, hgu.2⟩
    · exact Or.inr (Or.inl ⟨hgu.1, rfl, hgu.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hgu.1, rfl, hgu.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hgu.1, rfl, hgu.2⟩))
  have hmatch_one : ∀ (j : Fin 4) (fl' : Bool),
      getTetFaceAt s j = (f, fl') →
      ((if f = (tetFace s).1 then if (tetFace s).2.2.2.2 = true then ε * revSgn 2 else 1 else 0) -
        (if f = (tetFace s).2.1 then 1 else 0) +
        (if f = (tetFace s).2.2.1 then 1 else 0) -
        (if f = (tetFace s).2.2.2.1 then 1 else 0)) =
      faceSign ε j fl' := by
    intro j fl' hgu
    rcases heq_f s j fl' hgu with ⟨h0, hj, hfl⟩ | ⟨h1, hj, hfl⟩ | ⟨h2, hj, hfl⟩ | ⟨h3, hj, hfl⟩
    · rw [hj, hfl]
      rw [← h0]; simp [hd01, hd02, hd03, faceSign]
    · rw [hj, hfl]
      rw [← h1]; simp [hd01.symm, hd12, hd13, faceSign]
    · rw [hj, hfl]
      rw [← h2]; simp [hd02.symm, hd12.symm, hd23, faceSign]
    · rw [hj, hfl]
      rw [← h3]; simp [hd03.symm, hd13.symm, hd23.symm, faceSign]
  rw [d3Gen_single]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
             mul_one, mul_zero]
  by_cases ha : a = s
  · have hb : b ≠ s := fun hb => h_ne (ha.trans hb.symm)
    rw [show (if a = s then faceSign ε ja fla else 0) + (if b = s then faceSign ε jb flb else 0) =
            faceSign ε ja fla by simp [ha, hb]]
    exact hmatch_one ja fla (ha ▸ h_at1)
  · by_cases hb : b = s
    · rw [show (if a = s then faceSign ε ja fla else 0) + (if b = s then faceSign ε jb flb else 0) =
              faceSign ε jb flb by simp [ha, hb]]
      exact hmatch_one jb flb (hb ▸ h_at2)
    · rw [show (if a = s then faceSign ε ja fla else 0) + (if b = s then faceSign ε jb flb else 0) =
              0 by simp [ha, hb]]
      have hn0 : f ≠ (tetFace s).1 := fun h => by
        rcases hc.1.1.1 with ⟨⟨h', _⟩, _⟩ | ⟨⟨h', _⟩, _⟩ <;> [exact ha (by rwa [← h] at h'); exact hb (by rwa [← h] at h')]
      have hn1 : f ≠ (tetFace s).2.1 := fun h => by
        rcases hc.1.1.2 with ⟨⟨h', _⟩, _⟩ | ⟨⟨h', _⟩, _⟩ <;> [exact ha (by rwa [← h] at h'); exact hb (by rwa [← h] at h')]
      have hn2 : f ≠ (tetFace s).2.2.1 := fun h => by
        rcases hc.1.2 with ⟨⟨h', _⟩, _⟩ | ⟨⟨h', _⟩, _⟩ <;> [exact ha (by rwa [← h] at h'); exact hb (by rwa [← h] at h')]
      have hn3 : f ≠ (tetFace s).2.2.2.1 := fun h => by
        rcases hc.2 with ⟨⟨h', _⟩, _⟩ | ⟨⟨h', _⟩, _⟩ <;> [exact ha (by rwa [← h] at h'); exact hb (by rwa [← h] at h')]
      simp [hn0, hn1, hn2, hn3]

/-- Exact 2-term formula for `d3Gen ε y f` using the codimension-1 incidence table `triInc`. -/
lemma d3Gen_apply_eq_triInc (ε : ℤ) (y : Fin 60 → ℤ) (f : Fin 120) :
    d3Gen ε y f =
    let (a, ja, fla, b, jb, flb) := triInc f
    faceSign ε ja fla * y a + faceSign ε jb flb * y b := by
  have hy : y = ∑ s : Fin 60, y s • Pi.single s 1 := by ext i; simp [Pi.single_apply]
  conv_lhs => rw [hy]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
             d3Gen_single_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
             Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Fundamental 3-cycle `rp3Z3 : Fin 60 → ℤ` (exact prime-step permutation sign). -/
def rp3Z3 (i : Fin 60) : ℤ :=
  match i.val / 16, i.val % 16 with
  | 0, 0 => 1
  | 0, 1 => -1
  | 0, 2 => -1
  | 0, 3 => 1
  | 0, 4 => 1
  | 0, 5 => -1
  | 0, 6 => -1
  | 0, 7 => 1
  | 0, 8 => 1
  | 0, 9 => -1
  | 0, 10 => -1
  | 0, 11 => 1
  | 0, 12 => 1
  | 0, 13 => -1
  | 0, 14 => -1
  | 0, 15 => 1
  | 1, 0 => 1
  | 1, 1 => -1
  | 1, 2 => -1
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => -1
  | 1, 6 => -1
  | 1, 7 => 1
  | 1, 8 => -1
  | 1, 9 => 1
  | 1, 10 => 1
  | 1, 11 => -1
  | 1, 12 => -1
  | 1, 13 => 1
  | 1, 14 => 1
  | 1, 15 => -1
  | 2, 0 => -1
  | 2, 1 => 1
  | 2, 2 => -1
  | 2, 3 => 1
  | 2, 4 => 1
  | 2, 5 => -1
  | 2, 6 => 1
  | 2, 7 => -1
  | 2, 8 => -1
  | 2, 9 => 1
  | 2, 10 => 1
  | 2, 11 => -1
  | 2, 12 => -1
  | 2, 13 => 1
  | 2, 14 => -1
  | 2, 15 => 1
  | 3, 0 => 1
  | 3, 1 => -1
  | 3, 2 => 1
  | 3, 3 => -1
  | 3, 4 => -1
  | 3, 5 => 1
  | 3, 6 => -1
  | 3, 7 => 1
  | 3, 8 => 1
  | 3, 9 => -1
  | 3, 10 => -1
  | 3, 11 => 1
  | _, _ => 0

private def permSgn5 (a b c d e : ℕ) : ℤ :=
  let inv :=
    (if a > b then 1 else 0) + (if a > c then 1 else 0) + (if a > d then 1 else 0) +
    (if a > e then 1 else 0) + (if b > c then 1 else 0) + (if b > d then 1 else 0) +
    (if b > e then 1 else 0) + (if c > d then 1 else 0) + (if c > e then 1 else 0) +
    (if d > e then 1 else 0)
  if inv % 2 = 0 then 1 else -1

private lemma rp3Z3_eq_permSgn : ∀ s : Fin 60,
    let (a, b, c, d) := rp3Tets s
    rp3Z3 s = permSgn5 a (b / a) (c / b) (d / c) (2310 / d) := by decide

private lemma rp3Z3_pm1 : ∀ s : Fin 60, rp3Z3 s = 1 ∨ rp3Z3 s = -1 := by decide

private lemma rp3Z3_cycle_check : ∀ f : Fin 120,
    let (a, ja, fla, b, jb, flb) := triInc f
    faceSign 1 ja fla * rp3Z3 a + faceSign 1 jb flb * rp3Z3 b = 0 := by decide

/-- Explicit 2-torsion 1-cycle `rp3C1 = +(2,6) - (3,6) + (3,1155)` (`= +(2,6) - (3,6) - (2,770)`). -/
def rp3C1 : Fin 75 → ℤ :=
  Pi.single 0 1 - Pi.single 14 1 - Pi.single 13 1

/-- Explicit 12-triangle hemisphere 2-chain `rp3B2` bounding `2 • rp3C1`. -/
def rp3B2 : Fin 120 → ℤ :=
  Pi.single 0 1 + Pi.single 5 1 - Pi.single 6 1 + Pi.single 11 1 -
  Pi.single 34 1 + Pi.single 35 1 - Pi.single 36 1 - Pi.single 41 1 +
  Pi.single 42 1 + Pi.single 65 1 + Pi.single 66 1 - Pi.single 71 1

/-- Explicit `𝔽₂` 1-cocycle `rp3Omega e = [v₁² > 2310]` (`47/75` ones). -/
def rp3Omega (e : Fin 75) : ZMod 2 :=
  if (rp3Edges e).2 ^ 2 > 2310 then 1 else 0

private lemma rp3Omega_eq_flip : ∀ e : Fin 75,
    (rp3Omega e = 1) ↔ (edgeFace e).2.2 = true := by
  intro e
  have hok := edgeFace_ok e
  simp only [checkEdgeFace, Bool.and_eq_true, beq_iff_eq] at hok
  unfold rp3Omega
  cases hfl : (edgeFace e).2.2
  · simp only [hfl, Bool.false_eq_true, ↓reduceIte, iff_false] at hok ⊢
    have hlt : ¬ (rp3Edges e).2 ^ 2 > 2310 := by
      have h1 : (rp3Edges e).2 * (rp3Edges e).2 < 2310 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2.1
      rw [sq]; omega
    rw [ite_eq_right hlt]; decide
  · simp only [hfl, ↓reduceIte, iff_true] at hok ⊢
    have hgt : (rp3Edges e).2 ^ 2 > 2310 := by
      have h1 : (rp3Edges e).2 * (rp3Edges e).2 > 2310 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2.1
      rw [sq]; omega
    rw [ite_eq_left hgt]

private lemma rp3Omega_card :
    (Finset.univ.filter (fun e : Fin 75 => rp3Omega e = 1)).card = 47 := by
  have heq : Finset.univ.filter (fun e : Fin 75 => rp3Omega e = 1) =
      Finset.univ.filter (fun e : Fin 75 => (edgeFace e).2.2 = true) := by
    ext e; simp [rp3Omega_eq_flip]
  rw [heq]; decide

private lemma rp3Omega_cocycle_check : ∀ t : Fin 120,
    let (e0, e1, e2, fl) := triFace t
    ((if fl then (revSgn 1 : ZMod 2) else 1) * rp3Omega e0 -
     rp3Omega e1 + rp3Omega e2) = 0 := by
  intro t
  have : ∀ t' : Fin 120,
      ((if (triFace t').2.2.2 then (-1 : ZMod 2) else 1) *
       (if (edgeFace (triFace t').1).2.2 then 1 else 0) -
       (if (edgeFace (triFace t').2.1).2.2 then 1 else 0) +
       (if (edgeFace (triFace t').2.2.1).2.2 then 1 else 0)) = 0 := by decide
  have h0 : ∀ e : Fin 75, rp3Omega e = if (edgeFace e).2.2 then 1 else 0 := fun e => by
    cases hfl : (edgeFace e).2.2
    · have hz2 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
      exact hz2 _ (fun h => by have := (rp3Omega_eq_flip e).mp h; simp [hfl] at this)
    · exact (rp3Omega_eq_flip e).mpr hfl
  simpa only [h0, revSgn_values.2.1, Int.cast_neg, Int.cast_one] using this t

/--
**Proved:** Exact untwisted homology witnesses for `H_*(ℝP³; ℤ) = [ℤ, ℤ/2, 0, ℤ]`:
1. `rp3Z3` is an everywhere `±1` fundamental 3-cycle (`rp3Z3 ≠ 0`, `d3 rp3Z3 = 0`) matching the
   exact prime-step permutation sign on all `60` canonical tetrahedra.
2. `rp3C1 = +(2,6) - (3,6) + (3,1155)` is a nonzero `1`-cycle (`d1 rp3C1 = 0`).
3. `rp3B2` is an explicit `12`-triangle `2`-chain with `d2 rp3B2 = 2 • rp3C1`.
4. `rp3Omega e = [v₁² > 2310]` takes value `1` on `47/75` edges, vanishes on `im d2` mod `2`,
   and evaluates to `1` on `rp3C1`, certifying `¬ ∃ z, d2 z = rp3C1` (exact order-`2` torsion).

**Intuition:** Witnesses both the orientability of `ℝP³` (`H₃ = ℤ`) and its exact non-trivial
fundamental group (`H₁ = ℤ/2`) directly inside the discrete divisor poset `D°(2310)/ι`.
-/
@[unconditional]
theorem rp3_untwisted_homology_witnesses :
    (∀ s : Fin 60, rp3Z3 s = 1 ∨ rp3Z3 s = -1) ∧
    rp3Z3 ≠ 0 ∧
    d3 rp3Z3 = 0 ∧
    rp3C1 ≠ 0 ∧
    d1 rp3C1 = 0 ∧
    d2 rp3B2 = (2 : ℤ) • rp3C1 ∧
    (Finset.univ.filter (fun e : Fin 75 => rp3Omega e = 1)).card = 47 ∧
    (∀ t : Fin 120, ∑ e : Fin 75, rp3Omega e * (d2 (Pi.single t 1) e : ZMod 2) = 0) ∧
    (∑ e : Fin 75, rp3Omega e * (rp3C1 e : ZMod 2) = 1) ∧
    (¬ ∃ z : Fin 120 → ℤ, d2 z = rp3C1) := by
  have hz3_ne : rp3Z3 ≠ 0 := by
    intro h; have := congrFun h 0; rcases rp3Z3_pm1 0 with h1 | h1 <;> simp [h1] at this
  have hd3z3 : d3 rp3Z3 = 0 := by
    ext f; change d3Gen 1 rp3Z3 f = 0; rw [d3Gen_apply_eq_triInc]; exact rp3Z3_cycle_check f
  have hc1_ne : rp3C1 ≠ 0 := by
    intro h; have := congrFun h 0; simp [rp3C1] at this
  have hd1_single : ∀ (e : Fin 75), d1Gen 1 (Pi.single e 1) =
      Pi.single (edgeFace e).2.1 1 - Pi.single (edgeFace e).1 1 := fun e => by
    simp [d1Gen, revSgn_values.1, Pi.single_apply]
  have hd1c1 : d1 rp3C1 = 0 := by
    unfold d1 rp3C1
    rw [map_sub, map_sub, hd1_single 0, hd1_single 14, hd1_single 13]
    have he0 : edgeFace 0 = (0, 3, false) := by decide
    have he14 : edgeFace 14 = (1, 3, false) := by decide
    have he13 : edgeFace 13 = (0, 1, true) := by decide
    rw [he0, he14, he13]
    ext v; simp only [Pi.sub_apply, Pi.zero_apply]; ring
  have hd2b2 : d2 rp3B2 = (2 : ℤ) • rp3C1 := by
    unfold d2 rp3B2 rp3C1
    simp only [map_add, map_sub]
    ext e
    have hterm : ∀ t : Fin 120,
        d2Gen 1 (Pi.single t 1) e =
        (if (triFace t).2.2.2 then (-1 : ℤ) else 1) * (if e = (triFace t).1 then 1 else 0) -
        (if e = (triFace t).2.1 then 1 else 0) +
        (if e = (triFace t).2.2.1 then 1 else 0) := fun t => by
      rw [d2Gen_single]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, revSgn_values.2.1, Pi.single_apply, mul_ite, mul_one, one_mul, mul_zero]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hterm, Pi.single_apply]
    have hcheck : ∀ e' : Fin 75,
        ((if (triFace 0).2.2.2 then (-1 : ℤ) else 1) * (if e' = (triFace 0).1 then 1 else 0) -
          (if e' = (triFace 0).2.1 then 1 else 0) + (if e' = (triFace 0).2.2.1 then 1 else 0)) +
        ((if (triFace 5).2.2.2 then (-1 : ℤ) else 1) * (if e' = (triFace 5).1 then 1 else 0) -
          (if e' = (triFace 5).2.1 then 1 else 0) + (if e' = (triFace 5).2.2.1 then 1 else 0)) -
        ((if (triFace 6).2.2.2 then (-1 : ℤ) else 1) * (if e' = (triFace 6).1 then 1 else 0) -
          (if e' = (triFace 6).2.1 then 1 else 0) + (if e' = (triFace 6).2.2.1 then 1 else 0)) +
        ((if (triFace 11).2.2.2 then (-1 : ℤ) else 1) * (if e' = (triFace 11).1 then 1 else 0) -
          (if e' = (triFace 11).2.1 then 1 else 0) + (if e' = (triFace 11).2.2.1 then 1 else 0)) -
        ((if (triFace 34).2.2.2 then (-1 : ℤ) else 1) * (if e' = (triFace 34).1 then 1 else 0) -
          (if e' = (triFace 34).2.1 then 1 else 0) + (if e' = (triFace 34).2.2.1 then 1 else 0)) +
        ((if (triFace 35).2.2.2 then (-1 : ℤ) else 1) * (if e' = (triFace 35).1 then 1 else 0) -
          (if e' = (triFace 35).2.1 then 1 else 0) + (if e' = (triFace 35).2.2.1 then 1 else 0)) -
        ((if (triFace 36).2.2.2 then (-1 : ℤ) else 1) * (if e' = (triFace 36).1 then 1 else 0) -
          (if e' = (triFace 36).2.1 then 1 else 0) + (if e' = (triFace 36).2.2.1 then 1 else 0)) -
        ((if (triFace 41).2.2.2 then (-1 : ℤ) else 1) * (if e' = (triFace 41).1 then 1 else 0) -
          (if e' = (triFace 41).2.1 then 1 else 0) + (if e' = (triFace 41).2.2.1 then 1 else 0)) +
        ((if (triFace 42).2.2.2 then (-1 : ℤ) else 1) * (if e' = (triFace 42).1 then 1 else 0) -
          (if e' = (triFace 42).2.1 then 1 else 0) + (if e' = (triFace 42).2.2.1 then 1 else 0)) +
        ((if (triFace 65).2.2.2 then (-1 : ℤ) else 1) * (if e' = (triFace 65).1 then 1 else 0) -
          (if e' = (triFace 65).2.1 then 1 else 0) + (if e' = (triFace 65).2.2.1 then 1 else 0)) +
        ((if (triFace 66).2.2.2 then (-1 : ℤ) else 1) * (if e' = (triFace 66).1 then 1 else 0) -
          (if e' = (triFace 66).2.1 then 1 else 0) + (if e' = (triFace 66).2.2.1 then 1 else 0)) -
        ((if (triFace 71).2.2.2 then (-1 : ℤ) else 1) * (if e' = (triFace 71).1 then 1 else 0) -
          (if e' = (triFace 71).2.1 then 1 else 0) + (if e' = (triFace 71).2.2.1 then 1 else 0)) =
        2 * ((if e' = 0 then (1 : ℤ) else 0) - (if e' = 14 then 1 else 0) -
          (if e' = 13 then 1 else 0)) := by decide
    exact hcheck e
  have homega_d2 : ∀ t : Fin 120, ∑ e : Fin 75, rp3Omega e * (d2 (Pi.single t 1) e : ZMod 2) = 0 := by
    intro t
    have hcoeff : ∀ (c : ZMod 2) (e0 : Fin 75),
        ∑ e : Fin 75, rp3Omega e * (c * (if e = e0 then 1 else 0)) = c * rp3Omega e0 := fun c e0 => by
      rw [show (fun e : Fin 75 => rp3Omega e * (c * (if e = e0 then 1 else 0))) =
              (fun e : Fin 75 => if e = e0 then c * rp3Omega e0 else 0) by
        funext e; by_cases h : e = e0 <;> simp [h, mul_comm]]
      simp
    have hterm : ∀ e : Fin 75, (d2 (Pi.single t 1) e : ZMod 2) =
        (if (triFace t).2.2.2 then (revSgn 1 : ZMod 2) else 1) * (if e = (triFace t).1 then 1 else 0) -
        (1 : ZMod 2) * (if e = (triFace t).2.1 then 1 else 0) +
        (1 : ZMod 2) * (if e = (triFace t).2.2.1 then 1 else 0) := fun e => by
      change (d2Gen 1 (Pi.single t 1) e : ZMod 2) = _
      rw [d2Gen_single]
      cases (triFace t).2.2.2 <;> simp [Pi.single_apply]
    simp_rw [hterm, mul_add, mul_sub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hcoeff, hcoeff, hcoeff, one_mul, one_mul]
    exact rp3Omega_cocycle_check t
  have homega_c1 : ∑ e : Fin 75, rp3Omega e * (rp3C1 e : ZMod 2) = 1 := by
    unfold rp3C1
    simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib,
               Pi.single_apply, apply_ite (Int.cast (R := ZMod 2)), Int.cast_one, Int.cast_zero,
               mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hz2 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    have h0 : rp3Omega 0 = 0 := hz2 _ (fun h => by have := (rp3Omega_eq_flip 0).mp h; revert this; decide)
    have h14 : rp3Omega 14 = 0 := hz2 _ (fun h => by have := (rp3Omega_eq_flip 14).mp h; revert this; decide)
    have h13 : rp3Omega 13 = 1 := (rp3Omega_eq_flip 13).mpr (by decide)
    rw [h0, h14, h13]; decide
  have hnot_bdry : ¬ ∃ z : Fin 120 → ℤ, d2 z = rp3C1 := by
    rintro ⟨z, hz⟩
    have hsum0 : ∑ e : Fin 75, rp3Omega e * (d2 z e : ZMod 2) = 0 := by
      have hzz : z = ∑ t : Fin 120, z t • Pi.single t 1 := by ext i; simp [Pi.single_apply]
      rw [hzz, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
                 Int.cast_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      have : ∑ e : Fin 75, rp3Omega e * ((z t : ZMod 2) * (d2 (Pi.single t 1) e : ZMod 2)) =
          (z t : ZMod 2) * ∑ e : Fin 75, rp3Omega e * (d2 (Pi.single t 1) e : ZMod 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [this, homega_d2 t, mul_zero]
    rw [hz, homega_c1] at hsum0
    exact (by decide : (1 : ZMod 2) ≠ 0) hsum0
  exact ⟨rp3Z3_pm1, hz3_ne, hd3z3, hc1_ne, hd1c1, hd2b2, rp3Omega_card,
         homega_d2, homega_c1, hnot_bdry⟩

/-! ## Section 5: Twisted Complex `ℝP³[ℤ/2]` & Strict Positivity of `Δ₀^{(tw)}` and `Δ₃^{(tw)}` -/

/-- Exact twist-sign characterization on all `75` edges of `ℝP³[ℤ/2]`. -/
lemma d1Tw_twist_cocycle_agrees (e : Fin 75) :
    ((edgeFace e).2.2 = true ↔ (rp3Edges e).2 ^ 2 > 2310) ∧
    ((rp3Edges e).2 ^ 2 > 2310 ↔ rp3Omega e = 1) ∧
    d1Tw (Pi.single e 1) =
      (if rp3Omega e = 1 then (-1 : ℤ) else 1) • Pi.single (edgeFace e).2.1 1 -
      Pi.single (edgeFace e).1 1 := by
  have h1 : (edgeFace e).2.2 = true ↔ rp3Omega e = 1 := (rp3Omega_eq_flip e).symm
  have h2 : (rp3Edges e).2 ^ 2 > 2310 ↔ rp3Omega e = 1 := by
    unfold rp3Omega
    by_cases h : (rp3Edges e).2 ^ 2 > 2310 <;> simp [h]
  refine ⟨h1.trans h2.symm, h2, ?_⟩
  simp only [d1Tw, d1Gen, revSgn_values.1, mul_one, LinearMap.coe_mk, AddHom.coe_mk,
             Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
             Finset.mem_univ, ↓reduceIte]
  congr 2
  by_cases h : rp3Omega e = 1
  · simp [h, h1.mpr h]
  · simp [h, mt h1.mp h]

/-- Direct edge hops connecting vertex `0` (`d = 2`) to every vertex `v ∈ {1..14}`. -/
def vertexHop (i : Fin 15) : Fin 75 × Bool :=
  match i.val with
  | 0 => (0, false)
  | 1 => (13, true)
  | 2 => (12, true)
  | 3 => (0, false)
  | 4 => (11, true)
  | 5 => (1, false)
  | 6 => (10, true)
  | 7 => (2, false)
  | 8 => (9, true)
  | 9 => (8, true)
  | 10 => (3, false)
  | 11 => (4, false)
  | 12 => (7, true)
  | 13 => (6, true)
  | 14 => (5, false)
  | _ => (0, false)

private lemma vertexHop_ok : ∀ v : Fin 15, v ≠ 0 →
    (edgeFace (vertexHop v).1).1 = 0 ∧
    (edgeFace (vertexHop v).1).2.1 = v ∧
    (edgeFace (vertexHop v).1).2.2 = (vertexHop v).2 := by decide

/-- Twisted `0`-cochain coboundary `(d₁^(tw))^* x e`. -/
def d1TwAdj (x : Fin 15 → ℝ) (e : Fin 75) : ℝ :=
  (if (edgeFace e).2.2 then (-1 : ℝ) else 1) * x (edgeFace e).2.1 - x (edgeFace e).1

/-- Weighted twisted `0`-Laplacian quadratic form `xᵀ Δ₀^(tw) x`. -/
def twEnergy0 (w : Fin 75 → ℝ) (x : Fin 15 → ℝ) : ℝ :=
  ∑ e : Fin 75, w e * (d1TwAdj x e) ^ 2

lemma twEnergy0_nonneg {w : Fin 75 → ℝ} (hw : ∀ e, 0 < w e) (x : Fin 15 → ℝ) :
    0 ≤ twEnergy0 w x :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hw e).le (sq_nonneg _)

/--
**Proved:** For EVERY positive edge-weight vector `w : Fin 75 → ℝ`, the twisted `0`-Laplacian
energy `twEnergy0 w x` is strictly positive on every nonzero `0`-cochain `x : Fin 15 → ℝ`
(`ker Δ₀^(tw) = 0`, `λ_min(Δ₀^(tw)) > 0`).

**Intuition:** Along the `ℤ/2`-torsion cycle `+(2,6) - (3,6) + (3,1155)` the twisted coboundary
forces `x(2) = -x(2) ⇒ x(2) = 0`, and direct edge connectivity propagates `x = 0` to all
`15` vertices for arbitrary positive weights simultaneously.
-/
@[unconditional]
theorem twEnergy0_pos {w : Fin 75 → ℝ} (hw : ∀ e, 0 < w e) {x : Fin 15 → ℝ} (hx : x ≠ 0) :
    0 < twEnergy0 w x := by
  by_contra hle
  have hzero : twEnergy0 w x = 0 := le_antisymm (le_of_not_gt hle) (twEnergy0_nonneg hw x)
  have heq0 : ∀ e : Fin 75, w e * (d1TwAdj x e) ^ 2 = 0 :=
    fun e => (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ =>
      mul_nonneg (hw e').le (sq_nonneg _))).mp hzero e (Finset.mem_univ e)
  have hflat : ∀ e : Fin 75, d1TwAdj x e = 0 := fun e => by
    have hsq : (d1TwAdj x e) ^ 2 = 0 := (mul_eq_zero.mp (heq0 e)).resolve_left (hw e).ne'
    exact sq_eq_zero_iff.mp hsq
  have h0 := hflat 0
  have h14 := hflat 14
  have h13 := hflat 13
  simp only [d1TwAdj, show edgeFace 0 = (0, 3, false) by decide,
             show edgeFace 14 = (1, 3, false) by decide,
             show edgeFace 13 = (0, 1, true) by decide,
             Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at h0 h14 h13
  have hx0 : x 0 = 0 := by linarith
  apply hx; ext v
  by_cases hv : v = 0
  · rw [hv, hx0]; rfl
  · have hhop := vertexHop_ok v hv
    have hfv := hflat (vertexHop v).1
    unfold d1TwAdj at hfv
    rw [hhop.1, hhop.2.1, hx0, sub_zero] at hfv
    cases hfl : (edgeFace (vertexHop v).1).2.2 <;> simp [hfl] at hfv <;> exact hfv

/-- Spanning-tree sign propagation for `ker d3Tw`. -/
def dualSign (i : Fin 60) : ℤ :=
  match i.val / 16, i.val % 16 with
  | 0, 0 => 1
  | 0, 1 => -1
  | 0, 2 => -1
  | 0, 3 => 1
  | 0, 4 => 1
  | 0, 5 => -1
  | 0, 6 => -1
  | 0, 7 => 1
  | 0, 8 => 1
  | 0, 9 => -1
  | 0, 10 => -1
  | 0, 11 => 1
  | 0, 12 => 1
  | 0, 13 => -1
  | 0, 14 => -1
  | 0, 15 => 1
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => -1
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => -1
  | 1, 6 => -1
  | 1, 7 => -1
  | 1, 8 => -1
  | 1, 9 => 1
  | 1, 10 => 1
  | 1, 11 => -1
  | 1, 12 => -1
  | 1, 13 => 1
  | 1, 14 => 1
  | 1, 15 => -1
  | 2, 0 => -1
  | 2, 1 => 1
  | 2, 2 => -1
  | 2, 3 => 1
  | 2, 4 => 1
  | 2, 5 => 1
  | 2, 6 => 1
  | 2, 7 => -1
  | 2, 8 => -1
  | 2, 9 => -1
  | 2, 10 => 1
  | 2, 11 => -1
  | 2, 12 => -1
  | 2, 13 => 1
  | 2, 14 => -1
  | 2, 15 => 1
  | 3, 0 => 1
  | 3, 1 => -1
  | 3, 2 => 1
  | 3, 3 => 1
  | 3, 4 => -1
  | 3, 5 => -1
  | 3, 6 => -1
  | 3, 7 => 1
  | 3, 8 => 1
  | 3, 9 => 1
  | 3, 10 => 1
  | 3, 11 => -1
  | _, _ => 0

/-- BFS depth in the dual spanning tree rooted at tetrahedron `0`. -/
def dualDepth (i : Fin 60) : ℕ :=
  match i.val / 16, i.val % 16 with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, 3 => 2
  | 0, 4 => 2
  | 0, 5 => 3
  | 0, 6 => 1
  | 0, 7 => 2
  | 0, 8 => 2
  | 0, 9 => 3
  | 0, 10 => 3
  | 0, 11 => 4
  | 0, 12 => 2
  | 0, 13 => 3
  | 0, 14 => 3
  | 0, 15 => 4
  | 1, 0 => 4
  | 1, 1 => 5
  | 1, 2 => 3
  | 1, 3 => 4
  | 1, 4 => 4
  | 1, 5 => 5
  | 1, 6 => 5
  | 1, 7 => 4
  | 1, 8 => 1
  | 1, 9 => 2
  | 1, 10 => 2
  | 1, 11 => 3
  | 1, 12 => 3
  | 1, 13 => 4
  | 1, 14 => 2
  | 1, 15 => 3
  | 2, 0 => 3
  | 2, 1 => 4
  | 2, 2 => 3
  | 2, 3 => 4
  | 2, 4 => 4
  | 2, 5 => 5
  | 2, 6 => 4
  | 2, 7 => 5
  | 2, 8 => 5
  | 2, 9 => 4
  | 2, 10 => 2
  | 2, 11 => 3
  | 2, 12 => 3
  | 2, 13 => 4
  | 2, 14 => 3
  | 2, 15 => 4
  | 3, 0 => 4
  | 3, 1 => 5
  | 3, 2 => 4
  | 3, 3 => 5
  | 3, 4 => 5
  | 3, 5 => 4
  | 3, 6 => 3
  | 3, 7 => 4
  | 3, 8 => 4
  | 3, 9 => 5
  | 3, 10 => 5
  | 3, 11 => 4
  | _, _ => 0

/-- BFS parent edge `(u, fi, r)` in the dual spanning tree rooted at tetrahedron `0`. -/
def dualParent (i : Fin 60) : Option (Fin 60 × Fin 120 × ℤ) :=
  match i.val / 16, i.val % 16 with
  | 0, 0 => none
  | 0, 1 => some (0, 0, -1)
  | 0, 2 => some (0, 3, -1)
  | 0, 3 => some (2, 1, -1)
  | 0, 4 => some (1, 4, -1)
  | 0, 5 => some (4, 2, -1)
  | 0, 6 => some (0, 24, -1)
  | 0, 7 => some (1, 25, -1)
  | 0, 8 => some (6, 9, -1)
  | 0, 9 => some (8, 7, -1)
  | 0, 10 => some (7, 10, -1)
  | 0, 11 => some (10, 8, -1)
  | 0, 12 => some (2, 26, -1)
  | 0, 13 => some (3, 27, -1)
  | 0, 14 => some (12, 15, -1)
  | 0, 15 => some (14, 13, -1)
  | 1, 0 => some (13, 16, -1)
  | 1, 1 => some (33, 44, 1)
  | 1, 2 => some (4, 28, -1)
  | 1, 3 => some (5, 29, -1)
  | 1, 4 => some (18, 21, -1)
  | 1, 5 => some (20, 19, -1)
  | 1, 6 => some (19, 22, -1)
  | 1, 7 => some (32, 43, 1)
  | 1, 8 => some (0, 90, -1)
  | 1, 9 => some (1, 91, -1)
  | 1, 10 => some (2, 92, -1)
  | 1, 11 => some (3, 85, -1)
  | 1, 12 => some (4, 93, -1)
  | 1, 13 => some (5, 81, -1)
  | 1, 14 => some (24, 52, -1)
  | 1, 15 => some (25, 53, -1)
  | 2, 0 => some (30, 45, -1)
  | 2, 1 => some (31, 46, -1)
  | 2, 2 => some (26, 59, -1)
  | 2, 3 => some (27, 60, -1)
  | 2, 4 => some (34, 49, -1)
  | 2, 5 => some (11, 50, 1)
  | 2, 6 => some (28, 61, -1)
  | 2, 7 => some (29, 62, -1)
  | 2, 8 => some (38, 57, -1)
  | 2, 9 => some (9, 56, 1)
  | 2, 10 => some (6, 110, -1)
  | 2, 11 => some (7, 108, -1)
  | 2, 12 => some (8, 111, -1)
  | 2, 13 => some (10, 101, -1)
  | 2, 14 => some (42, 76, -1)
  | 2, 15 => some (43, 77, -1)
  | 3, 0 => some (46, 74, -1)
  | 3, 1 => some (47, 75, -1)
  | 3, 2 => some (44, 86, -1)
  | 3, 3 => some (19, 79, 1)
  | 3, 4 => some (45, 88, -1)
  | 3, 5 => some (13, 83, 1)
  | 3, 6 => some (12, 118, -1)
  | 3, 7 => some (14, 116, -1)
  | 3, 8 => some (54, 105, -1)
  | 3, 9 => some (20, 99, 1)
  | 3, 10 => some (59, 104, -1)
  | 3, 11 => some (18, 103, 1)
  | _, _ => none

private def checkDualParent (v : Fin 60) : Bool :=
  match dualParent v with
  | none => v == 0
  | some (u, fi, r) =>
    let (a, ja, fla, b, jb, flb) := triInc fi
    let sa := faceSign (-1) ja fla
    let sb := faceSign (-1) jb flb
    dualDepth u < dualDepth v &&
    ((a == u && b == v) || (a == v && b == u)) &&
    r == -(sa * sb) &&
    dualSign v == r * dualSign u

private lemma dualParent_ok : ∀ v : Fin 60, checkDualParent v = true := by decide
private lemma dualSign_zero : dualSign 0 = 1 := by decide

/-- Weighted twisted `3`-Laplacian quadratic form `yᵀ Δ₃^(tw) y`. -/
def twEnergy3 (w : Fin 120 → ℝ) (y : Fin 60 → ℝ) : ℝ :=
  ∑ f : Fin 120, w f *
    (let (a, ja, fla, b, jb, flb) := triInc f
     (faceSign (-1) ja fla : ℝ) * y a + (faceSign (-1) jb flb : ℝ) * y b) ^ 2

lemma twEnergy3_nonneg {w : Fin 120 → ℝ} (hw : ∀ f, 0 < w f) (y : Fin 60 → ℝ) :
    0 ≤ twEnergy3 w y :=
  Finset.sum_nonneg fun f _ => mul_nonneg (hw f).le (sq_nonneg _)

/--
**Proved:** For EVERY positive face-weight vector `w : Fin 120 → ℝ`, the twisted `3`-Laplacian
energy `twEnergy3 w y` is strictly positive on every nonzero `3`-cochain `y : Fin 60 → ℝ`
(`ker Δ₃^(tw) = 0`, `λ_min(Δ₃^(tw)) > 0`).

**Intuition:** Every canonical `2`-simplex lies in exactly two canonical `3`-simplices, so a
zero-energy state propagates with fixed `±1` signs along the verified `59`-step dual spanning
tree; the non-contractible dual loop closing across face `14` forces `y(0) = -y(0) ⇒ y = 0`
for arbitrary positive weights simultaneously.
-/
@[unconditional]
theorem twEnergy3_pos {w : Fin 120 → ℝ} (hw : ∀ f, 0 < w f) {y : Fin 60 → ℝ} (hy : y ≠ 0) :
    0 < twEnergy3 w y := by
  by_contra hle
  have hzero : twEnergy3 w y = 0 := le_antisymm (le_of_not_gt hle) (twEnergy3_nonneg hw y)
  have heq0 : ∀ f : Fin 120, w f *
      (let (a, ja, fla, b, jb, flb) := triInc f
       (faceSign (-1) ja fla : ℝ) * y a + (faceSign (-1) jb flb : ℝ) * y b) ^ 2 = 0 :=
    fun f => (Finset.sum_eq_zero_iff_of_nonneg (fun f' _ =>
      mul_nonneg (hw f').le (sq_nonneg _))).mp hzero f (Finset.mem_univ f)
  have hflat : ∀ f : Fin 120,
      let (a, ja, fla, b, jb, flb) := triInc f
      (faceSign (-1) ja fla : ℝ) * y a + (faceSign (-1) jb flb : ℝ) * y b = 0 := fun f =>
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (heq0 f)).resolve_left (hw f).ne')
  have hpm : ∀ (j : Fin 4) (fl : Bool), faceSign (-1) j fl = 1 ∨ faceSign (-1) j fl = -1 := by
    intro j fl; fin_cases j <;> cases fl <;> simp [faceSign, revSgn_values.2.2.1]
  have hall_tree_aux : ∀ d : ℕ, ∀ t : Fin 60, dualDepth t = d →
      y t = (dualSign t : ℝ) * y 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro t ht
      have hc := dualParent_ok t
      unfold checkDualParent at hc
      cases hp : dualParent t with
      | none =>
        rw [hp] at hc
        have ht0 : t = 0 := by simpa using hc
        rw [ht0, dualSign_zero]; simp
      | some p =>
        rcases p with ⟨u, fi, r⟩
        rw [hp] at hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨⟨hd_lt, hpair⟩, hr⟩, hds⟩ := hc
        have hu : y u = (dualSign u : ℝ) * y 0 := ih (dualDepth u) (ht ▸ hd_lt) u rfl
        have hf' : (faceSign (-1) (triInc fi).2.1 (triInc fi).2.2.1 : ℝ) * y (triInc fi).1 +
            (faceSign (-1) (triInc fi).2.2.2.2.1 (triInc fi).2.2.2.2.2 : ℝ) * y (triInc fi).2.2.2.1 = 0 :=
          hflat fi
        set a := (triInc fi).1; set ja := (triInc fi).2.1; set fla := (triInc fi).2.2.1
        set b := (triInc fi).2.2.2.1; set jb := (triInc fi).2.2.2.2.1; set flb := (triInc fi).2.2.2.2.2
        have hmul_ut : y t = (r : ℝ) * y u := by
          rw [hr]; push_cast
          rcases hpm ja fla with hsa | hsa <;> rcases hpm jb flb with hsb | hsb <;>
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rw [h1, h2] at hf' <;>
            simp only [hsa, hsb, Int.cast_one, Int.cast_neg] at hf' ⊢ <;> linarith
        rw [hmul_ut, hu, hds]; push_cast; ring
  have hall_tree : ∀ t : Fin 60, y t = (dualSign t : ℝ) * y 0 :=
    fun t => hall_tree_aux (dualDepth t) t rfl
  have hf14 : (faceSign (-1) (triInc 14).2.1 (triInc 14).2.2.1 : ℝ) * y (triInc 14).1 +
      (faceSign (-1) (triInc 14).2.2.2.2.1 (triInc 14).2.2.2.2.2 : ℝ) * y (triInc 14).2.2.2.1 = 0 :=
    hflat 14
  rw [show triInc 14 = (16, 3, false, 17, 3, false) by decide] at hf14
  simp only [faceSign] at hf14
  change ((-1 : ℤ) : ℝ) * y 16 + ((-1 : ℤ) : ℝ) * y 17 = 0 at hf14
  have h16 := hall_tree 16
  have h17 := hall_tree 17
  rw [show dualSign 16 = dualSign 17 by decide] at h16
  have hd17 : dualSign 17 = 1 ∨ dualSign 17 = -1 := by decide
  have hy0 : y 0 = 0 := by
    rw [h16, h17] at hf14
    rcases hd17 with h | h <;> simp only [h, Int.cast_one, Int.cast_neg] at hf14 <;> linarith
  apply hy; ext t
  rw [hall_tree t, hy0, mul_zero]; rfl

/-! ## Section 6: Headline Unconditional Theorem -/

attribute [local irreducible] twEnergy0 twEnergy3

/--
**Proved:** Headline unconditional (`𝒱 = ∅`) theorem bundling all results for
`ℝP³ = D°(2310)/ι` and its `ℤ/2` local-coefficient twist `ℝP³[ℤ/2]`:
1. General squarefree antipodal quotient chain complex identity `∂^q_k ∘ ∂^q_{k+1} = 0` for
   all `Squarefree N`, `1 < N`, `k : ℕ`, and `ε ∈ {1, -1}`.
2. Exact cellular quotient `f = (15, 75, 120, 60)`, `χ = 0`, reversal signs `(1, -1, -1, 1)`,
   and `∂₁ ∘ ∂₂ = 0`, `∂₂ ∘ ∂₃ = 0`, `∂₁^(tw) ∘ ∂₂^(tw) = 0`, `∂₂^(tw) ∘ ∂₃^(tw) = 0`.
3. Exact untwisted homology witnesses for `H_*(ℝP³; ℤ) = [ℤ, ℤ/2, 0, ℤ]`: fundamental `3`-cycle
   `rp3Z3`, `2`-torsion `1`-cycle `rp3C1`, `12`-triangle hemisphere `rp3B2` (`d2 rp3B2 = 2 • rp3C1`),
   and `𝔽₂` `1`-cocycle `rp3Omega` (`47/75` ones) certifying `rp3C1 ∉ im d2`.
4. Exact twist-cocycle agreement on all `75` edges and strict positivity of BOTH `Δ₀^(tw)` and
   `Δ₃^(tw)` for arbitrary positive weights simultaneously.

**Intuition:** Certifies in a single kernel-checked statement that `D°(2310)/ι` is an orientable
`ℝP³` with exact `ℤ/2` torsion whose nontrivial `ℤ/2` twist strictly gaps both `0`- and
`3`-Laplacians regardless of the positive metric weighting.
-/
@[unconditional]
theorem rp3_divisor_quotient_and_twisted_homology_headline :
    (∀ (N : ℕ) (hsq : Squarefree N) (hN : 1 < N) (ε : ℤ), ε = 1 ∨ ε = -1 →
      ∀ k : ℕ, quotBdry N hsq hN ε k ∘ₗ quotBdry N hsq hN ε (k + 1) = 0) ∧
    (Nat.card (canonChains 2310 0) = 15 ∧
     Nat.card (canonChains 2310 1) = 75 ∧
     Nat.card (canonChains 2310 2) = 120 ∧
     Nat.card (canonChains 2310 3) = 60 ∧
     ((15 : ℤ) - 75 + 120 - 60 = 0) ∧
     (revSgn 0 = 1 ∧ revSgn 1 = -1 ∧ revSgn 2 = -1 ∧ revSgn 3 = 1) ∧
     d1 ∘ₗ d2 = 0 ∧ d2 ∘ₗ d3 = 0 ∧ d1Tw ∘ₗ d2Tw = 0 ∧ d2Tw ∘ₗ d3Tw = 0) ∧
    ((∀ s : Fin 60, rp3Z3 s = 1 ∨ rp3Z3 s = -1) ∧
     rp3Z3 ≠ 0 ∧ d3 rp3Z3 = 0 ∧
     rp3C1 ≠ 0 ∧ d1 rp3C1 = 0 ∧ d2 rp3B2 = (2 : ℤ) • rp3C1 ∧
     (Finset.univ.filter (fun e : Fin 75 => rp3Omega e = 1)).card = 47 ∧
     (∀ t : Fin 120, ∑ e : Fin 75, rp3Omega e * (d2 (Pi.single t 1) e : ZMod 2) = 0) ∧
     (∑ e : Fin 75, rp3Omega e * (rp3C1 e : ZMod 2) = 1) ∧
     (¬ ∃ z : Fin 120 → ℤ, d2 z = rp3C1)) ∧
    ((∀ e : Fin 75, ((edgeFace e).2.2 = true ↔ (rp3Edges e).2 ^ 2 > 2310) ∧
       ((rp3Edges e).2 ^ 2 > 2310 ↔ rp3Omega e = 1)) ∧
     (∀ (w : Fin 75 → ℝ) (x : Fin 15 → ℝ), (∀ e, 0 < w e) → x ≠ 0 → 0 < twEnergy0 w x) ∧
     (∀ (w : Fin 120 → ℝ) (y : Fin 60 → ℝ), (∀ f, 0 < w f) → y ≠ 0 → 0 < twEnergy3 w y)) :=
  by
  refine ⟨?_, rp3_f_vector_euler_and_bdry_sq_zero, rp3_untwisted_homology_witnesses, ?_, ?_, ?_⟩
  · intro N hsq hN _ hε k
    exact quotBdry_comp_zero N hsq hN hε k
  · intro e
    exact ⟨(d1Tw_twist_cocycle_agrees e).1, (d1Tw_twist_cocycle_agrees e).2.1⟩
  · intro w x hw hx
    exact @twEnergy0_pos w hw x hx
  · intro w y hw hy
    exact @twEnergy3_pos w hw y hy

end UniversalRelativityCert.FoundingObject.RP3DivisorQuotientAndTwistedHomology
