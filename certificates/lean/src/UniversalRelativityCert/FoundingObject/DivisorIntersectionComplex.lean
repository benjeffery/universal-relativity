import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# Divisor Intersection Complex: Poset Spheres, `rad`-Retraction & Antipodal `ℝP²` Quotient

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the combinatorial and homological
structure of proper divisor posets `D°(N)` and their complement-antipodal quotients:
1. **Proper Divisor Poset `D°(N)` `f`-Vectors, Philip Hall `χ̃ = μ(N)` & Non-Squarefree
   `rad`-Retraction:**
   - Defines `properDivs N`, `stirling2`, `orderedSurj`, `mobiusZ`, and the exact type
     `properDivChains N k` of strictly increasing divisibility chains of length `k + 1` in `D°(N)`.
   - Proves `orderedSurj r m = m.factorial * stirling2 r m`, the general Philip Hall identity
     `∑ k ∈ range (r - 1), (-1)^k * orderedSurj r (k + 2) - 1 = (-1)^r` for all `r ≥ 1`,
     the exact surjection count `card (Fin r → Fin m, surjective) = orderedSurj r m`, the
     exact Boolean-lattice chain bijection giving `Nat.card (properDivChains N k) =
     orderedSurj N.primeFactors.card (k + 2)` (and `Fintype.card` corollary) for every
     `Squarefree N`, and exact `f`-vectors / `χ̃ = μ(N)` for `N ∈ {6, 12, 30, 60, 210, 2310}`
     (with `12` and `60` verified via the exact divisor-chain DP recurrence linked to
     `properDivChains`).
   - Defines `rad n := ∏ p ∈ n.primeFactors, p` and proves for every `N ≥ 1` with
     `¬ Squarefree N` that `rad N < N`, `∀ d ∣ N, rad d ∣ rad N ∧ rad d ∣ d`, `rad` is
     order-preserving under divisibility, and every `d ∈ D°(N)` satisfies
     `1 < rad d ≤ rad N < N` (the Quillen/Björner cone-retraction witness), with concrete
     witnesses at `N = 12` (`rad 12 = 6`) and `N = 60` (`rad 60 = 30`).
2. **Complement-Antipodal Involution `ι(d) = N / d`, Hemisphere-Swap & `ℝP² = D°(210)/ι`
   Exact `ℤ/2` Torsion:**
   - Proves for every `Squarefree N` with `1 < N` that `ι(d) = N / d` is a fixed-point-free,
     order-reversing involution on `D°(N)`.
   - Proves the squarefree hemisphere-swap law `ι(p * N, d) = p * ι(N, d)` (for prime
     `p ∤ N`, `d ∣ N`), instantiated at `N = 30, p = 7` (`D°(210)`), and the explicit
     refinement non-commutation witness `ι(60, 2) = 30 ≠ 15 = ι(30, 2)`.
   - Constructs the exact `7` vertex, `18` edge, `12` triangle orbit representatives of
     `D°(210)/ι`, proves validity, antipodal ordering `s < ι(s)`, injectivity, and exact
     quotient boundary matrices `∂₁ : Matrix (Fin 7) (Fin 18) ℤ`,
     `∂₂ : Matrix (Fin 18) (Fin 12) ℤ` matching the native face-sign and reversal-sign rule.
   - Proves `∂₁ * ∂₂ = 0`, `f = (7, 18, 12)`, `χ = 1`, and an exact `ℤ/2`-torsion class
     witness `c : Fin 18 → ℤ` with `c ≠ 0`, `∂₁ c = 0`, `∂₂ y = 2 • c`, and
     `¬ ∃ z, ∂₂ z = c` (certified by an explicit `𝔽₂`-dual cocycle `φ : Fin 18 → ZMod 2`).
   - Deletes the antipodal pole pair `{7, 30}` to obtain the closed Möbius subcomplex with
     `f = (6, 12, 6)` and `χ = 0`.

**Intuition:** Shows why squarefree proper divisor posets form integral homology spheres whose
complement-antipodal quotients yield real projective spaces with exact `ℤ/2` torsion, and why
non-squarefree moduli collapse onto their radical.

* **Scope:** Finite divisor moduli `N ∈ {6, 12, 30, 60, 210, 2310}` and the explicit
  cellular quotient `D°(210)/ι`. General Philip Hall `χ̃ = (-1)^r`, Boolean-lattice chain
  bijection, `rad`-contraction, antipodal involution, and hemisphere-swap hold uniformly for all
  parameters in their stated classes.
* **Verification status:** Every result in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex

open scoped BigOperators Matrix

/-! ## Section 1: Proper Divisor Poset `D°(N)` `f`-Vectors, `χ̃ = μ(N)` & `rad`-Retraction -/

/-- The proper nontrivial divisor poset `D°(N) = {d ∣ N : 1 < d < N}`. -/
def properDivs (N : ℕ) : Finset ℕ :=
  (N.divisors.erase 1).erase N

/-- Characterization of membership in `properDivs N` for positive `N`. -/
lemma mem_properDivs_iff {N d : ℕ} (hN : N ≠ 0) :
    d ∈ properDivs N ↔ d ∣ N ∧ 1 < d ∧ d < N := by
  simp only [properDivs, Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨hdN, hd1, hdvd, _⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hN)
    have hdle : d ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
    exact ⟨hdvd, by omega, by omega⟩
  · rintro ⟨hdvd, h1, hlt⟩
    exact ⟨by omega, by omega, hdvd, hN⟩

/-- Exact Möbius function `μ(n) = (-1)^ω(n)` on squarefree `n` and `0` otherwise. -/
def mobiusZ (n : ℕ) : ℤ :=
  if Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0

/-- Stirling numbers of the second kind `S(n, k)`. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stirling2 n k + (k + 1) * stirling2 n (k + 1)

/-- Number of ordered surjections from an `n`-element set onto a `k`-element set. -/
def orderedSurj : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * (orderedSurj n k + orderedSurj n (k + 1))

/--
**Proved:** For all natural numbers `r, m : ℕ`, `orderedSurj r m = m.factorial * stirling2 r m`.

**Intuition:** Every ordered surjection from an `r`-set to an `m`-set is uniquely a partition
into `m` nonempty blocks together with an ordering of the blocks.
-/
@[unconditional]
theorem orderedSurj_eq_factorial_mul_stirling2 :
    ∀ r m : ℕ, orderedSurj r m = m.factorial * stirling2 r m
  | 0, 0 => by simp [orderedSurj, stirling2]
  | 0, _ + 1 => by simp [orderedSurj, stirling2]
  | _ + 1, 0 => by simp [orderedSurj, stirling2]
  | r + 1, m + 1 => by
    simp only [orderedSurj, stirling2, Nat.factorial_succ]
    rw [orderedSurj_eq_factorial_mul_stirling2 r m,
        orderedSurj_eq_factorial_mul_stirling2 r (m + 1),
        Nat.factorial_succ]
    ring

lemma orderedSurj_zero_of_pos {r : ℕ} (hr : 0 < r) : orderedSurj r 0 = 0 := by
  cases r with
  | zero => omega
  | succ _ => rfl

lemma orderedSurj_one_of_pos : ∀ {r : ℕ}, 0 < r → orderedSurj r 1 = 1
  | 0, h => by omega
  | 1, _ => by simp [orderedSurj]
  | r + 2, _ => by
    have h0 : orderedSurj (r + 1) 0 = 0 := orderedSurj_zero_of_pos (Nat.succ_pos r)
    have h1 : orderedSurj (r + 1) 1 = 1 := orderedSurj_one_of_pos (Nat.succ_pos r)
    change 1 * (orderedSurj (r + 1) 0 + orderedSurj (r + 1) 1) = 1
    rw [h0, h1]

/--
**Proved:** Alternating sum of ordered surjections:
`∑_{m=0}^r (-1)^m * orderedSurj r m = (-1)^r` for all `r : ℕ`.

**Intuition:** Adjacent terms in the Stirling recurrence telescope, leaving only the Möbius
sign `(-1)^r` of the Boolean lattice of rank `r`.
-/
@[unconditional]
theorem altSum_orderedSurj :
    ∀ r : ℕ, ∑ m ∈ Finset.range (r + 1), (-1 : ℤ) ^ m * (orderedSurj r m : ℤ) = (-1 : ℤ) ^ r
  | 0 => by simp [orderedSurj]
  | r + 1 => by
    rw [Finset.sum_range_succ']
    simp only [orderedSurj, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
               pow_zero, one_mul, Nat.cast_zero, add_zero]
    have hsplit :
        ∑ k ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ (k + 1) * (((k : ℤ) + 1) * ((orderedSurj r k : ℤ) + (orderedSurj r (k + 1) : ℤ)))
        = ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (k + 1) * ((k : ℤ) + 1) * (orderedSurj r k : ℤ)
          + ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (k + 1) * ((k : ℤ) + 1) * (orderedSurj r (k + 1) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsplit]
    have hvanish : orderedSurj r (r + 1) = 0 := by
      clear hsplit
      have hgt : ∀ a b : ℕ, a < b → orderedSurj a b = 0 := by
        intro a
        induction a with
        | zero =>
          intro b hb
          cases b with
          | zero => omega
          | succ _ => rfl
        | succ a ih =>
          intro b hb
          cases b with
          | zero => omega
          | succ b =>
            simp only [orderedSurj]
            rw [ih b (by omega), ih (b + 1) (by omega)]
            simp
      exact hgt r (r + 1) (Nat.lt_succ_self r)
    have hshift :
        ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (k + 1) * ((k : ℤ) + 1) * (orderedSurj r (k + 1) : ℤ)
        = ∑ m ∈ Finset.range (r + 1), (-1 : ℤ) ^ m * (m : ℤ) * (orderedSurj r m : ℤ) := by
      rw [Finset.sum_range_succ, hvanish]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    rw [hshift, ← Finset.sum_add_distrib]
    have hcancel :
        ∑ k ∈ Finset.range (r + 1),
          ((-1 : ℤ) ^ (k + 1) * ((k : ℤ) + 1) * (orderedSurj r k : ℤ)
            + (-1 : ℤ) ^ k * (k : ℤ) * (orderedSurj r k : ℤ))
        = - ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * (orderedSurj r k : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hcancel, altSum_orderedSurj r]
    ring

/--
**Proved:** General Philip Hall reduced Euler characteristic identity for the proper Boolean
lattice of rank `r ≥ 1`:
`∑_{k=0}^{r-2} (-1)^k * orderedSurj r (k + 2) - 1 = (-1)^r`.

**Intuition:** For any squarefree integer `N` with `r` distinct prime factors, the reduced Euler
characteristic of the order complex `D°(N)` equals `μ(N) = (-1)^r`.
-/
@[unconditional]
theorem philip_hall_bool_lattice {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.range (r - 1), (-1 : ℤ) ^ k * (orderedSurj r (k + 2) : ℤ) - 1 = (-1 : ℤ) ^ r := by
  have h := altSum_orderedSurj r
  have hr_eq : r + 1 = (r - 1) + 2 := by omega
  rw [hr_eq, Finset.sum_range_succ', Finset.sum_range_succ'] at h
  have h0 : orderedSurj r 0 = 0 := orderedSurj_zero_of_pos (by omega)
  have h1 : orderedSurj r 1 = 1 := orderedSurj_one_of_pos (by omega)
  simp only [pow_zero, h0, Nat.cast_zero, mul_zero, add_zero,
             zero_add, pow_one, h1, Nat.cast_one] at h
  have hcongr :
      ∑ k ∈ Finset.range (r - 1), (-1 : ℤ) ^ (k + 1 + 1) * (orderedSurj r (k + 1 + 1) : ℤ)
      = ∑ k ∈ Finset.range (r - 1), (-1 : ℤ) ^ k * (orderedSurj r (k + 2) : ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (-1 : ℤ) ^ (k + 1 + 1) = (-1 : ℤ) ^ k := by ring
    rw [this]
  rw [hcongr] at h
  linarith

/--
**Proved:** The cardinality of surjective functions `Fin n → Fin m` equals `orderedSurj n m`
for all `n, m : ℕ`.

**Intuition:** Splitting on whether the last element's image is hit by earlier elements directly
realizes the recurrence for `orderedSurj`.
-/
@[unconditional]
theorem card_surj_fin_eq_orderedSurj :
    ∀ n m : ℕ, Fintype.card {g : Fin n → Fin m // Function.Surjective g} = orderedSurj n m
  | 0, 0 => by
    simp only [orderedSurj]
    have : Unique {g : Fin 0 → Fin 0 // Function.Surjective g} :=
      { default := ⟨fun x => x.elim0, fun y => y.elim0⟩
        uniq := fun ⟨_, _⟩ => Subtype.ext (funext fun x => x.elim0) }
    exact Fintype.card_unique
  | 0, m + 1 => by
    simp only [orderedSurj, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨g, hg⟩ => let ⟨x, _⟩ := hg 0; Fin.elim0 x⟩
  | n + 1, 0 => by
    simp only [orderedSurj, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨g, _⟩ => Fin.elim0 (g 0)⟩
  | n + 1, m + 1 => by
    simp only [orderedSurj]
    have e1 : {g : Fin (n + 1) → Fin (m + 1) // Function.Surjective g} ≃
        Σ y : Fin (m + 1), {h : Fin n → Fin (m + 1) // Function.Surjective (Fin.snoc h y)} := {
      toFun := fun ⟨g, hg⟩ =>
        ⟨g (Fin.last n), ⟨fun i => g i.castSucc, by
          have hsnoc : Fin.snoc (fun i : Fin n => g i.castSucc) (g (Fin.last n)) = g := by
            ext i; refine Fin.lastCases ?_ ?_ i <;> simp
          rwa [hsnoc]⟩⟩
      invFun := fun ⟨y, ⟨h, hh⟩⟩ => ⟨Fin.snoc h y, hh⟩
      left_inv := fun ⟨g, _⟩ => by
        apply Subtype.ext
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      right_inv := fun ⟨y, ⟨h, _⟩⟩ => by
        ext <;> simp
    }
    rw [Fintype.card_congr e1, Fintype.card_sigma]
    have hfib : ∀ y : Fin (m + 1),
        Fintype.card {h : Fin n → Fin (m + 1) // Function.Surjective (Fin.snoc h y)} =
        orderedSurj n m + orderedSurj n (m + 1) := by
      intro y
      let eSplit :
          {h : Fin n → Fin (m + 1) // Function.Surjective (Fin.snoc h y)} ≃
          {h : Fin n → Fin (m + 1) // Function.Surjective h} ⊕
          {h : Fin n → Fin m // Function.Surjective h} := {
        toFun := fun ⟨h, hh⟩ =>
          if hy : ∃ i : Fin n, h i = y then
            Sum.inl ⟨h, fun z => by
              by_cases hzy : z = y
              · exact hzy ▸ hy
              · obtain ⟨j, hj⟩ := hh z
                rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
                · simp only [Fin.snoc_castSucc] at hj; exact ⟨i, hj⟩
                · simp only [Fin.snoc_last] at hj; exact absurd hj.symm hzy⟩
          else
            Sum.inr ⟨fun i =>
              Classical.choose (show ∃ k : Fin m, y.succAbove k = h i from
                Fin.exists_succAbove_eq (fun heq => hy ⟨i, heq⟩)),
            by
              intro k
              have hne : y.succAbove k ≠ y := Fin.succAbove_ne y k
              obtain ⟨j, hj⟩ := hh (y.succAbove k)
              rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
              · simp only [Fin.snoc_castSucc] at hj
                refine ⟨i, ?_⟩
                apply Fin.succAbove_right_injective
                have hspec := Classical.choose_spec (show ∃ k' : Fin m, y.succAbove k' = h i from
                  Fin.exists_succAbove_eq (fun heq => hy ⟨i, heq⟩))
                exact hspec.trans hj
              · simp only [Fin.snoc_last] at hj; exact absurd hj.symm hne⟩
        invFun := fun s =>
          match s with
          | Sum.inl ⟨h, hh⟩ => ⟨h, fun z => by
              obtain ⟨i, hi⟩ := hh z
              exact ⟨i.castSucc, by simp [hi]⟩⟩
          | Sum.inr ⟨h, hh⟩ => ⟨fun i => y.succAbove (h i), fun z => by
              by_cases hzy : z = y
              · exact ⟨Fin.last n, by simp [hzy]⟩
              · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hzy
                obtain ⟨i, hi⟩ := hh k
                exact ⟨i.castSucc, by simp [hi, hk]⟩⟩
        left_inv := fun ⟨h, _⟩ => by
          by_cases hy : ∃ i : Fin n, h i = y
          · simp [hy]
          · simp only [hy, ↓reduceDIte]
            apply Subtype.ext
            funext i
            exact Classical.choose_spec (show ∃ k : Fin m, y.succAbove k = h i from
              Fin.exists_succAbove_eq (fun heq => hy ⟨i, heq⟩))
        right_inv := fun s => by
          cases s with
          | inl h =>
            obtain ⟨h, hh⟩ := h
            have hy : ∃ i : Fin n, h i = y := hh y
            simp [hy]
          | inr h =>
            obtain ⟨h, _⟩ := h
            have hy : ¬ ∃ i : Fin n, y.succAbove (h i) = y := fun ⟨i, hi⟩ =>
              Fin.succAbove_ne y (h i) hi
            simp only [hy, ↓reduceDIte, Sum.inr.injEq]
            apply Subtype.ext
            funext i
            apply Fin.succAbove_right_injective
            exact Classical.choose_spec (show ∃ k : Fin m, y.succAbove k = y.succAbove (h i) from
              ⟨h i, rfl⟩)
      }
      rw [Fintype.card_congr eSplit, Fintype.card_sum,
          card_surj_fin_eq_orderedSurj n (m + 1), card_surj_fin_eq_orderedSurj n m, add_comm]
    simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Strictly increasing chains of `k + 1` nonempty proper subsets of `Fin r`. -/
abbrev boolChains (r k : ℕ) : Type :=
  {S : Fin (k + 1) → Finset (Fin r) //
    (S 0).Nonempty ∧
    (∀ i : Fin k, S i.castSucc ⊂ S i.succ) ∧
    S (Fin.last k) ⊂ Finset.univ}

lemma boolChains_mono {r k : ℕ} (S : boolChains r k) {i j : Fin (k + 1)} (h : i ≤ j) :
    S.val i ⊆ S.val j := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = i.val + m := ⟨j.val - i.val, by omega⟩
  induction m generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this; exact Finset.Subset.rfl
  | succ m ih =>
    have hjlt : j.val < k + 1 := j.isLt
    let jprev : Fin k := ⟨j.val - 1, by omega⟩
    have hj_eq : jprev.succ = j := Fin.ext (by dsimp [jprev]; omega)
    have hstep : S.val jprev.castSucc ⊆ S.val j := by
      rw [← hj_eq]; exact (S.property.2.1 jprev).subset
    exact (ih (j := jprev.castSucc) (Fin.le_def.mpr (by dsimp [jprev]; omega))
      (by dsimp [jprev]; omega)).trans hstep

/-- Exact bijection between `boolChains r k` and surjective maps `Fin r → Fin (k + 2)`. -/
def boolChainsEquivSurj (r k : ℕ) :
    boolChains r k ≃ {g : Fin r → Fin (k + 2) // Function.Surjective g} where
  toFun S :=
    ⟨fun x =>
      ⟨(Finset.univ.filter (fun i : Fin (k + 1) => x ∉ S.val i)).card, by
        have hle : (Finset.univ.filter (fun i : Fin (k + 1) => x ∉ S.val i)).card ≤
            (Finset.univ : Finset (Fin (k + 1))).card := Finset.card_filter_le _ _
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega⟩,
    by
      intro m
      refine Fin.cases ?_ ?_ m
      · obtain ⟨x, hx⟩ := S.property.1
        refine ⟨x, Fin.ext ?_⟩
        simp only [Fin.val_zero]
        have hemp : Finset.univ.filter (fun i : Fin (k + 1) => x ∉ S.val i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _
          push Not
          exact boolChains_mono S (Fin.zero_le i) hx
        simp [hemp]
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · obtain ⟨x, _, hx⟩ := Finset.exists_of_ssubset S.property.2.2
          refine ⟨x, Fin.ext ?_⟩
          simp only [Fin.val_succ, Fin.val_last]
          have hall : Finset.univ.filter (fun i : Fin (k + 1) => x ∉ S.val i) = Finset.univ := by
            rw [Finset.filter_eq_self]
            intro i _ hxi
            exact hx (boolChains_mono S (Fin.le_last i) hxi)
          simp [hall]
        · intro i
          obtain ⟨x, hx_in, hx_out⟩ := Finset.exists_of_ssubset (S.property.2.1 i)
          refine ⟨x, Fin.ext ?_⟩
          simp only [Fin.val_succ, Fin.val_castSucc]
          have hset : Finset.univ.filter (fun t : Fin (k + 1) => x ∉ S.val t) =
              Finset.univ.filter (fun t : Fin (k + 1) => t.val ≤ i.val) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hnt
              by_contra hgt
              have hle : i.succ ≤ t := Fin.le_def.mpr (by simp; omega)
              exact hnt (boolChains_mono S hle hx_in)
            · intro hle ht
              exact hx_out (boolChains_mono S (Fin.le_def.mpr hle) ht)
          rw [hset]
          have hcard : (Finset.univ.filter (fun t : Fin (k + 1) => t.val ≤ i.val)).card =
              (Finset.range (i.val + 1)).card := by
            refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
              simp; omega
            · intro a _ b _ hab; exact Fin.ext hab
            · intro a ha; simp only [Finset.mem_range] at ha
              exact ⟨⟨a, by omega⟩, by simp; omega, rfl⟩
          rw [hcard, Finset.card_range]⟩
  invFun g :=
    ⟨fun i => Finset.univ.filter (fun x : Fin r => (g.val x).val ≤ i.val), by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨x, hx⟩ := g.property 0
        exact ⟨x, by simp [hx]⟩
      · intro i
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          simp at hx ⊢; omega
        intro heq
        obtain ⟨x, hx⟩ := g.property i.succ.castSucc
        have hmem : x ∈ Finset.univ.filter (fun x : Fin r => (g.val x).val ≤ i.succ.val) := by
          simp [hx]
        dsimp only at heq
        rw [← heq] at hmem
        simp [hx] at hmem
      · dsimp only
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, ?_⟩
        intro heq
        obtain ⟨x, hx⟩ := g.property (Fin.last (k + 1))
        have hmem : x ∈ Finset.univ.filter (fun x : Fin r => (g.val x).val ≤ (Fin.last k).val) := by
          rw [heq]; exact Finset.mem_univ x
        simp [hx] at hmem⟩
  left_inv S := by
    apply Subtype.ext
    funext i
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hle
      by_contra hnot
      have hsub : Finset.univ.filter (fun t : Fin (k + 1) => t.val ≤ i.val) ⊆
          Finset.univ.filter (fun t : Fin (k + 1) => x ∉ S.val t) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        intro hxt
        exact hnot (boolChains_mono S (Fin.le_def.mpr ht) hxt)
      have hcl := Finset.card_le_card hsub
      have hcard : (Finset.univ.filter (fun t : Fin (k + 1) => t.val ≤ i.val)).card = i.val + 1 := by
        have hb : (Finset.univ.filter (fun t : Fin (k + 1) => t.val ≤ i.val)).card =
            (Finset.range (i.val + 1)).card := by
          refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            simp; omega
          · intro a _ b _ hab; exact Fin.ext hab
          · intro a ha; simp only [Finset.mem_range] at ha
            exact ⟨⟨a, by have := i.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
        rw [hb, Finset.card_range]
      omega
    · intro hxi
      have hsub : Finset.univ.filter (fun t : Fin (k + 1) => x ∉ S.val t) ⊆
          Finset.univ.filter (fun t : Fin (k + 1) => t.val < i.val) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        by_contra hge
        have hle : i ≤ t := Fin.le_def.mpr (by omega)
        exact ht (boolChains_mono S hle hxi)
      have hcl := Finset.card_le_card hsub
      have hcard : (Finset.univ.filter (fun t : Fin (k + 1) => t.val < i.val)).card = i.val := by
        have hb : (Finset.univ.filter (fun t : Fin (k + 1) => t.val < i.val)).card =
            (Finset.range i.val).card := by
          refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            simp; omega
          · intro a _ b _ hab; exact Fin.ext hab
          · intro a ha; simp only [Finset.mem_range] at ha
            exact ⟨⟨a, by have := i.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
        rw [hb, Finset.card_range]
      omega
  right_inv g := by
    apply Subtype.ext
    funext x
    apply Fin.ext
    simp only
    have hfilt : Finset.univ.filter
        (fun i : Fin (k + 1) => x ∉ Finset.univ.filter (fun y : Fin r => (g.val y).val ≤ i.val)) =
        Finset.univ.filter (fun i : Fin (k + 1) => i.val < (g.val x).val) := by
      ext i; simp
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun i : Fin (k + 1) => i.val < (g.val x).val)).card =
        (Finset.range (g.val x).val).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
      · intro a _ b _ hab; exact Fin.ext hab
      · intro a ha; simp only [Finset.mem_range] at ha
        exact ⟨⟨a, by have := (g.val x).isLt; omega⟩, by simp [ha], rfl⟩
    rw [hcard, Finset.card_range]

/-- Strictly increasing divisibility chains of length `k + 1` in `D°(N)` (`k`-simplices). -/
abbrev properDivChains (N k : ℕ) : Type :=
  {c : Fin (k + 1) → ℕ //
    (∀ i, c i ∈ properDivs N) ∧
    (∀ i : Fin k, c i.castSucc ∣ c i.succ ∧ c i.castSucc < c i.succ)}

/-- Product of prime factors of `d` equals `d` when `d` is squarefree. -/
lemma prod_primeFactors_eq_self_of_squarefree {d : ℕ} (hsq : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d := by
  have hd0 : d ≠ 0 := hsq.ne_zero
  have hprod : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hd0
  calc ∏ p ∈ d.primeFactors, p
      = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpos : 0 < d.factorization p := hprime.factorization_pos_of_dvd hd0 hdvd
        have hle : d.factorization p ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ d.factorization p := by omega
          have hpd2 : p * p ∣ d := by
            have : p ^ 2 ∣ p ^ d.factorization p := Nat.pow_dvd_pow p h2
            rw [sq] at this
            exact this.trans (Nat.ordProj_dvd d p)
          exact hprime.not_isUnit (hsq p hpd2)
        have heq1 : d.factorization p = 1 := by omega
        rw [heq1, pow_one]
    _ = d := hprod

/-- Prime factors of a product of distinct primes equal that finite set. -/
lemma primeFactors_prod_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have haP : a.Prime := hS a (Finset.mem_insert_self a S)
    have hSP : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul haP.ne_zero
      (Finset.prod_ne_zero_iff.mpr fun p hp => (hSP p hp).ne_zero),
      haP.primeFactors, ih hSP]
    simp

/--
**Proved:** For every squarefree `N : ℕ` (in particular nonzero) and every `k : ℕ`,
`Nat.card (properDivChains N k) = orderedSurj N.primeFactors.card (k + 2)`.

**Intuition:** Mapping each proper divisor to its set of prime factors identifies `D°(N)` with
the proper Boolean lattice on `ω(N)` elements, whose `k`-chains correspond bijectively to
ordered surjections onto `Fin (k + 2)`.
-/
@[unconditional]
theorem card_properDivChains_eq_orderedSurj {N : ℕ} (hsq : Squarefree N) (k : ℕ) :
    Nat.card (properDivChains N k) = orderedSurj N.primeFactors.card (k + 2) := by
  have hN0 : N ≠ 0 := hsq.ne_zero
  let eP : Fin N.primeFactors.card ≃ N.primeFactors := (Fintype.equivFinOfCardEq (Fintype.card_coe N.primeFactors)).symm
  let toSet : ℕ → Finset (Fin N.primeFactors.card) := fun d =>
    Finset.univ.filter (fun j => (eP j).val ∈ d.primeFactors)
  let fromSet : Finset (Fin N.primeFactors.card) → ℕ := fun S =>
    ∏ j ∈ S, (eP j).val
  have hto_from : ∀ S : Finset (Fin N.primeFactors.card), toSet (fromSet S) = S := by
    intro S
    have hpf : (fromSet S).primeFactors = S.image (fun j => (eP j).val) := by
      have hinj : Set.InjOn (fun j : Fin N.primeFactors.card => (eP j).val) S := by
        intro a _ b _ hab
        exact eP.injective (Subtype.ext hab)
      have heq : fromSet S = ∏ p ∈ S.image (fun j => (eP j).val), p :=
        (Finset.prod_image (f := fun p : ℕ => p) hinj).symm
      rw [heq, primeFactors_prod_of_primes]
      intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      exact Nat.prime_of_mem_primeFactors (eP j).property
    ext j
    simp only [toSet, hpf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨j', hj', heq⟩
      exact (eP.injective (Subtype.ext heq)) ▸ hj'
    · intro hj; exact ⟨j, hj, rfl⟩
  have hfrom_to : ∀ d, d ∣ N → fromSet (toSet d) = d := by
    intro d hd
    have hd_sq : Squarefree d := hsq.squarefree_of_dvd hd
    have hinj : Set.InjOn (fun j : Fin N.primeFactors.card => (eP j).val) (toSet d) := by
      intro a _ b _ hab
      exact eP.injective (Subtype.ext hab)
    have himg : (toSet d).image (fun j => (eP j).val) = d.primeFactors := by
      ext p
      simp only [toSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hp
        have hpN : p ∈ N.primeFactors := Nat.primeFactors_mono hd hN0 hp
        refine ⟨eP.symm ⟨p, hpN⟩, ?_, by simp⟩
        simp [hp]
    calc fromSet (toSet d)
        = ∏ p ∈ (toSet d).image (fun j => (eP j).val), p :=
          (Finset.prod_image (f := fun p : ℕ => p) hinj).symm
      _ = ∏ p ∈ d.primeFactors, p := by rw [himg]
      _ = d := prod_primeFactors_eq_self_of_squarefree hd_sq
  have hsub_iff : ∀ a b, a ∣ N → b ∣ N → (a ∣ b ↔ toSet a ⊆ toSet b) := by
    intro a b ha hb
    have hb0 : b ≠ 0 := ne_zero_of_dvd_ne_zero hN0 hb
    constructor
    · intro hab j hj
      simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact Nat.primeFactors_mono hab hb0 hj
    · intro hsub
      rw [← hfrom_to a ha, ← hfrom_to b hb]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hssub_iff : ∀ a b, a ∣ N → b ∣ N → (a ∣ b ∧ a < b ↔ toSet a ⊂ toSet b) := by
    intro a b ha hb
    rw [Finset.ssubset_iff_subset_ne, ← hsub_iff a b ha hb]
    constructor
    · rintro ⟨hab, hlt⟩
      refine ⟨hab, fun heq => ?_⟩
      have := congrArg fromSet heq
      rw [hfrom_to a ha, hfrom_to b hb] at this
      omega
    · rintro ⟨hab, hne⟩
      refine ⟨hab, ?_⟩
      have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hb (Nat.pos_of_ne_zero hN0)
      have hle : a ≤ b := Nat.le_of_dvd hbpos hab
      have hane : a ≠ b := fun heq => hne (congrArg toSet heq)
      omega
  have hfrom_dvd : ∀ S : Finset (Fin N.primeFactors.card), fromSet S ∣ N := by
    intro S
    rw [← prod_primeFactors_eq_self_of_squarefree hsq]
    have hsub : S.image (fun j => (eP j).val) ⊆ N.primeFactors := by
      intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      exact (eP j).property
    have hinj : Set.InjOn (fun j : Fin N.primeFactors.card => (eP j).val) S := by
      intro a _ b _ hab; exact eP.injective (Subtype.ext hab)
    calc fromSet S = ∏ p ∈ S.image (fun j => (eP j).val), p :=
          (Finset.prod_image (f := fun p : ℕ => p) hinj).symm
      _ ∣ ∏ p ∈ N.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  let eChain : properDivChains N k ≃ boolChains N.primeFactors.card k := {
    toFun := fun c =>
      ⟨fun i => toSet (c.val i), by
        refine ⟨?_, ?_, ?_⟩
        · obtain ⟨hdvd, h1, _⟩ := (mem_properDivs_iff hN0).mp (c.property.1 0)
          obtain ⟨p, hpP, hpd⟩ := Nat.exists_prime_and_dvd (by omega : c.val 0 ≠ 1)
          have hpN : p ∈ N.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpP, hpd.trans hdvd, hN0⟩
          have hpc : p ∈ (c.val 0).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpP, hpd, by omega⟩
          exact ⟨eP.symm ⟨p, hpN⟩, by
            simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
            exact hpc⟩
        · intro i
          have h1 := ((mem_properDivs_iff hN0).mp (c.property.1 i.castSucc)).1
          have h2 := ((mem_properDivs_iff hN0).mp (c.property.1 i.succ)).1
          exact (hssub_iff _ _ h1 h2).mp (c.property.2 i)
        · obtain ⟨hdvd, _, hlt⟩ := (mem_properDivs_iff hN0).mp (c.property.1 (Fin.last k))
          have htoN : toSet N = Finset.univ := by
            ext j; simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact (eP j).property
          dsimp only
          rw [← htoN]
          exact (hssub_iff _ _ hdvd dvd_rfl).mp ⟨hdvd, hlt⟩⟩
    invFun := fun S =>
      ⟨fun i => fromSet (S.val i), by
        refine ⟨?_, ?_⟩
        · intro i
          rw [mem_properDivs_iff hN0]
          refine ⟨hfrom_dvd (S.val i), ?_, ?_⟩
          · obtain ⟨j, hj0⟩ := S.property.1
            have hj : j ∈ S.val i := boolChains_mono S (Fin.zero_le i) hj0
            have hp : (eP j).val.Prime := Nat.prime_of_mem_primeFactors (eP j).property
            have hpd : (eP j).val ∣ fromSet (S.val i) := Finset.dvd_prod_of_mem _ hj
            have hpos : 0 < fromSet (S.val i) :=
              Finset.prod_pos fun t _ => (Nat.prime_of_mem_primeFactors (eP t).property).pos
            exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos hpd)
          · have hsub : S.val i ⊂ Finset.univ :=
              (boolChains_mono S (Fin.le_last i)).trans_ssubset S.property.2.2
            have htoN : toSet N = Finset.univ := by
              ext j; simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact (eP j).property
            have hsub' : toSet (fromSet (S.val i)) ⊂ toSet N := by
              rw [hto_from, htoN]; exact hsub
            exact ((hssub_iff _ _ (hfrom_dvd (S.val i)) dvd_rfl).mpr hsub').2
        · intro i
          have hsub := S.property.2.1 i
          rw [← hto_from (S.val i.castSucc), ← hto_from (S.val i.succ)] at hsub
          exact (hssub_iff _ _ (hfrom_dvd _) (hfrom_dvd _)).mpr hsub⟩
    left_inv := fun c => by
      apply Subtype.ext; funext i
      exact hfrom_to _ ((mem_properDivs_iff hN0).mp (c.property.1 i)).1
    right_inv := fun S => by
      apply Subtype.ext; funext i
      exact hto_from (S.val i)
  }
  rw [Nat.card_congr eChain, Nat.card_congr (boolChainsEquivSurj _ _),
      Nat.card_eq_fintype_card, card_surj_fin_eq_orderedSurj]

/--
**Proved:** For every squarefree `N : ℕ` and every `k : ℕ`, given any `Fintype` instance on
`properDivChains N k`, `Fintype.card (properDivChains N k) = orderedSurj N.primeFactors.card (k + 2)`.

**Intuition:** Re-expresses the Boolean-lattice chain bijection directly via `Fintype.card`.
-/
@[unconditional]
theorem fintype_card_properDivChains_eq_orderedSurj {N : ℕ} (hsq : Squarefree N) (k : ℕ)
    [Fintype (properDivChains N k)] :
    Fintype.card (properDivChains N k) = orderedSurj N.primeFactors.card (k + 2) := by
  rw [← Nat.card_eq_fintype_card]
  exact card_properDivChains_eq_orderedSurj hsq k

/-- Exact chain count `f_k(D°(N))` computed by divisor-chain dynamic programming. -/
def chainsEndingAt (N : ℕ) (divs : List ℕ) : ℕ → ℕ → ℕ
  | 0, d => if d ∈ divs then 1 else 0
  | k + 1, d =>
    if d ∈ divs then
      (divs.filter (fun a => a ∣ d ∧ a < d)).foldl (fun acc a => acc + chainsEndingAt N divs k a) 0
    else 0

/-- Total count of `k`-simplices in `D°(N)` over a duplicate-free list `divs` of proper divisors. -/
def divChainCount (N : ℕ) (divs : List ℕ) (k : ℕ) : ℕ :=
  divs.foldl (fun acc d => acc + chainsEndingAt N divs k d) 0

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc a => acc + f a) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

/-- `properDivChains N k` is finite because every coordinate lies in `properDivs N`. -/
instance properDivChains_finite (N k : ℕ) : Finite (properDivChains N k) :=
  Finite.of_injective
    (fun (c : properDivChains N k) (i : Fin (k + 1)) =>
      (⟨c.val i, c.property.1 i⟩ : {d // d ∈ properDivs N}))
    (fun _ _ hab => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hab i)))

/-- `chainsEndingAt` equals the exact `Nat.card` of chains in `properDivChains N k` ending at `d`. -/
lemma chainsEndingAt_eq_card (N : ℕ) (divs : List ℕ) (hnodup : divs.Nodup)
    (hmem : ∀ x, x ∈ divs ↔ x ∈ properDivs N) :
    ∀ k d : ℕ, chainsEndingAt N divs k d =
      Nat.card {c : properDivChains N k // c.val (Fin.last k) = d}
  | 0, d => by
    unfold chainsEndingAt
    by_cases hd : d ∈ divs
    · rw [ite_eq_left hd]
      have hdp : d ∈ properDivs N := (hmem d).mp hd
      have huniq : Nonempty (Unique {c : properDivChains N 0 // c.val (Fin.last 0) = d}) :=
        ⟨{ default := ⟨⟨fun _ => d, ⟨fun _ => hdp, fun i => Fin.elim0 i⟩⟩, rfl⟩
           uniq := fun ⟨⟨f, hf⟩, hlast⟩ => by
             apply Subtype.ext; apply Subtype.ext; funext i
             have : i = Fin.last 0 := Fin.eq_zero i
             rw [this]; exact hlast }⟩
      obtain ⟨_⟩ := huniq
      rw [Nat.card_unique]
    · rw [ite_eq_right hd]
      have hdp : d ∉ properDivs N := mt (hmem d).mpr hd
      symm
      rw [Nat.card_eq_zero]
      left
      exact ⟨fun ⟨c, hlast⟩ => hdp (hlast ▸ c.property.1 (Fin.last 0))⟩
  | k + 1, d => by
    unfold chainsEndingAt
    by_cases hd : d ∈ divs
    · rw [ite_eq_left hd, foldl_add_eq_sum, zero_add]
      have hdp : d ∈ properDivs N := (hmem d).mp hd
      have hlist_sum : ((divs.filter (fun a => a ∣ d ∧ a < d)).map
          (fun a => chainsEndingAt N divs k a)).sum =
          ∑ a ∈ divs.toFinset.filter (fun a => a ∣ d ∧ a < d), chainsEndingAt N divs k a := by
        rw [← List.sum_toFinset _ (hnodup.filter _)]
        simp [List.toFinset_filter]
      rw [hlist_sum]
      let S := divs.toFinset.filter (fun a => a ∣ d ∧ a < d)
      let eSplit :
          {c : properDivChains N (k + 1) // c.val (Fin.last (k + 1)) = d} ≃
          Σ a : S, {c : properDivChains N k // c.val (Fin.last k) = a.val} := {
        toFun := fun ⟨c, hlast⟩ =>
          let a := c.val (Fin.last k).castSucc
          have ha_mem : a ∈ S := by
            simp only [S, Finset.mem_filter, List.mem_toFinset, hmem]
            refine ⟨c.property.1 _, ?_⟩
            have hstep := c.property.2 (Fin.last k)
            simpa [a, hlast] using hstep
          ⟨⟨a, ha_mem⟩, ⟨⟨fun i => c.val i.castSucc,
            ⟨fun i => c.property.1 _,
             fun i => c.property.2 i.castSucc⟩⟩, rfl⟩⟩
        invFun := fun ⟨⟨a, ha⟩, ⟨c, hlast⟩⟩ =>
          have ha_info : a ∈ properDivs N ∧ a ∣ d ∧ a < d := by
            simp only [S, Finset.mem_filter, List.mem_toFinset, hmem] at ha
            exact ha
          ⟨⟨Fin.snoc (α := fun _ => ℕ) c.val d,
            ⟨fun i => Fin.lastCases (by simp [hdp]) (fun j => by simp [c.property.1 j]) i,
             fun i => by
               refine Fin.lastCases ?_ ?_ i
               · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hlast]
                 exact ha_info.2
               · intro j
                 rw [Fin.snoc_castSucc]
                 have : j.castSucc.succ = j.succ.castSucc := rfl
                 rw [this, Fin.snoc_castSucc]
                 exact c.property.2 j⟩⟩,
           by simp⟩
        left_inv := fun ⟨c, hlast⟩ => by
          apply Subtype.ext; apply Subtype.ext; funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [hlast]
          · intro j; simp
        right_inv := fun ⟨⟨a, ha⟩, ⟨c, hlast⟩⟩ => by
          dsimp only
          have hstep : ∀ (x : S), x.val = a → ∀ (y : {c' : properDivChains N k // c'.val (Fin.last k) = x.val}),
              y.val.val = c.val → (⟨x, y⟩ : Σ x : S, {c' : properDivChains N k // c'.val (Fin.last k) = x.val}) = ⟨⟨a, ha⟩, ⟨c, hlast⟩⟩ := by
            rintro ⟨x, hx⟩ rfl ⟨⟨y, hy⟩, hyl⟩ hyval
            dsimp only at hyval
            subst hyval
            rfl
          refine hstep _ ?_ _ ?_
          · exact (Fin.snoc_castSucc (α := fun _ => ℕ) d c.val (Fin.last k)).trans hlast
          · funext i; exact Fin.snoc_castSucc (α := fun _ => ℕ) d c.val i
      }
      have hcard : Nat.card {c : properDivChains N (k + 1) // c.val (Fin.last (k + 1)) = d} =
          ∑ a ∈ S, Nat.card {c : properDivChains N k // c.val (Fin.last k) = a} := by
        rw [Nat.card_congr eSplit, Nat.card_sigma]
        exact Finset.sum_coe_sort S (fun a => Nat.card {c : properDivChains N k // c.val (Fin.last k) = a})
      rw [hcard]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact chainsEndingAt_eq_card N divs hnodup hmem k a
    · rw [ite_eq_right hd]
      have hdp : d ∉ properDivs N := mt (hmem d).mpr hd
      symm
      rw [Nat.card_eq_zero]
      left
      exact ⟨fun ⟨c, hlast⟩ => hdp (hlast ▸ c.property.1 (Fin.last (k + 1)))⟩

/-- Exact link between `divChainCount` and `Nat.card (properDivChains N k)`. -/
lemma divChainCount_eq_card (N : ℕ) (divs : List ℕ) (hnodup : divs.Nodup)
    (hmem : ∀ x, x ∈ divs ↔ x ∈ properDivs N) (k : ℕ) :
    divChainCount N divs k = Nat.card (properDivChains N k) := by
  unfold divChainCount
  rw [foldl_add_eq_sum, zero_add]
  have hsum : (divs.map (fun d => chainsEndingAt N divs k d)).sum =
      ∑ d ∈ divs.toFinset, chainsEndingAt N divs k d := by
    rw [← List.sum_toFinset _ hnodup]
  rw [hsum]
  let e : properDivChains N k ≃ Σ d : divs.toFinset, {c : properDivChains N k // c.val (Fin.last k) = d.val} := {
    toFun := fun c => ⟨⟨c.val (Fin.last k), List.mem_toFinset.mpr ((hmem _).mpr (c.property.1 _))⟩, ⟨c, rfl⟩⟩
    invFun := fun p => p.2.val
    left_inv := fun _ => rfl
    right_inv := fun ⟨⟨_, _⟩, ⟨_, hlast⟩⟩ => by
      dsimp only
      refine Sigma.ext (Subtype.ext hlast) (by cases hlast; rfl)
  }
  rw [Nat.card_congr e, Nat.card_sigma]
  rw [Finset.sum_coe_sort divs.toFinset (fun d => Nat.card {c : properDivChains N k // c.val (Fin.last k) = d})]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact chainsEndingAt_eq_card N divs hnodup hmem k d

/-- Exact squarefree certificates for `6, 30, 210, 2310`. -/
lemma squarefree_6 : Squarefree (6 : ℕ) := by
  have : (6 : ℕ) = 2 * 3 := by norm_num
  rw [this, Nat.squarefree_mul (by decide : Nat.Coprime 2 3)]
  exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

lemma squarefree_30 : Squarefree (30 : ℕ) := by
  have : (30 : ℕ) = 6 * 5 := by norm_num
  rw [this, Nat.squarefree_mul (by decide : Nat.Coprime 6 5)]
  exact ⟨squarefree_6, (by decide : Nat.Prime 5).squarefree⟩

lemma squarefree_210 : Squarefree (210 : ℕ) := by
  have : (210 : ℕ) = 30 * 7 := by norm_num
  rw [this, Nat.squarefree_mul (by decide : Nat.Coprime 30 7)]
  exact ⟨squarefree_30, (by decide : Nat.Prime 7).squarefree⟩

lemma squarefree_2310 : Squarefree (2310 : ℕ) := by
  have : (2310 : ℕ) = 210 * 11 := by norm_num
  rw [this, Nat.squarefree_mul (by decide : Nat.Coprime 210 11)]
  exact ⟨squarefree_210, (by decide : Nat.Prime 11).squarefree⟩

lemma primeFactors_6_eq : (6 : ℕ).primeFactors = {2, 3} := by
  have : (6 : ℕ) = ∏ p ∈ ({2, 3} : Finset ℕ), p := by decide
  rw [this]; exact primeFactors_prod_of_primes (by decide)

lemma primeFactors_30_eq : (30 : ℕ).primeFactors = {2, 3, 5} := by
  have : (30 : ℕ) = ∏ p ∈ ({2, 3, 5} : Finset ℕ), p := by decide
  rw [this]; exact primeFactors_prod_of_primes (by decide)

lemma primeFactors_210_eq : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
  have : (210 : ℕ) = ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), p := by decide
  rw [this]; exact primeFactors_prod_of_primes (by decide)

lemma primeFactors_2310_eq : (2310 : ℕ).primeFactors = {2, 3, 5, 7, 11} := by
  have : (2310 : ℕ) = ∏ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), p := by decide
  rw [this]; exact primeFactors_prod_of_primes (by decide)

/--
**Proved:** Exact `f`-vectors and reduced Euler characteristics `χ̃ = μ(N)` for the squarefree
sphere family `N ∈ {6, 30, 210, 2310}` (`S⁰, S¹, S², S³`).

**Intuition:** Squarefree products of `r` distinct primes yield proper divisor poset order
complexes with the exact `f`-vectors and Euler characteristics of `(r-2)`-spheres.
-/
@[unconditional]
theorem squarefree_divisor_poset_fvectors_and_euler :
    (Nat.card (properDivChains 6 0) = 2 ∧
      (2 : ℤ) - 1 = 1 ∧ mobiusZ 6 = 1) ∧
    (Nat.card (properDivChains 30 0) = 6 ∧
      Nat.card (properDivChains 30 1) = 6 ∧
      (6 : ℤ) - 6 - 1 = -1 ∧ mobiusZ 30 = -1) ∧
    (Nat.card (properDivChains 210 0) = 14 ∧
      Nat.card (properDivChains 210 1) = 36 ∧
      Nat.card (properDivChains 210 2) = 24 ∧
      (14 : ℤ) - 36 + 24 - 1 = 1 ∧ mobiusZ 210 = 1) ∧
    (Nat.card (properDivChains 2310 0) = 30 ∧
      Nat.card (properDivChains 2310 1) = 150 ∧
      Nat.card (properDivChains 2310 2) = 240 ∧
      Nat.card (properDivChains 2310 3) = 120 ∧
      (30 : ℤ) - 150 + 240 - 120 - 1 = -1 ∧ mobiusZ 2310 = -1) := by
  have c6 : (6 : ℕ).primeFactors.card = 2 := by rw [primeFactors_6_eq]; decide
  have c30 : (30 : ℕ).primeFactors.card = 3 := by rw [primeFactors_30_eq]; decide
  have c210 : (210 : ℕ).primeFactors.card = 4 := by rw [primeFactors_210_eq]; decide
  have c2310 : (2310 : ℕ).primeFactors.card = 5 := by rw [primeFactors_2310_eq]; decide
  refine ⟨⟨?_, by decide, ?_⟩, ⟨?_, ?_, by decide, ?_⟩, ⟨?_, ?_, ?_, by decide, ?_⟩,
          ⟨?_, ?_, ?_, ?_, by decide, ?_⟩⟩
  · rw [card_properDivChains_eq_orderedSurj squarefree_6, c6]; decide
  · simp [mobiusZ, squarefree_6, c6]
  · rw [card_properDivChains_eq_orderedSurj squarefree_30, c30]; decide
  · rw [card_properDivChains_eq_orderedSurj squarefree_30, c30]; decide
  · simp [mobiusZ, squarefree_30, c30]
  · rw [card_properDivChains_eq_orderedSurj squarefree_210, c210]; decide
  · rw [card_properDivChains_eq_orderedSurj squarefree_210, c210]; decide
  · rw [card_properDivChains_eq_orderedSurj squarefree_210, c210]; decide
  · simp [mobiusZ, squarefree_210, c210]
  · rw [card_properDivChains_eq_orderedSurj squarefree_2310, c2310]; decide
  · rw [card_properDivChains_eq_orderedSurj squarefree_2310, c2310]; decide
  · rw [card_properDivChains_eq_orderedSurj squarefree_2310, c2310]; decide
  · rw [card_properDivChains_eq_orderedSurj squarefree_2310, c2310]; decide
  · simp [mobiusZ, squarefree_2310, c2310]

/--
**Proved:** Exact `f`-vectors and reduced Euler characteristics `χ̃ = 0 = μ(N)` for the
non-squarefree moduli `N = 12` (`f = (4, 3)`) and `N = 60` (`f = (10, 21, 12)`).

**Intuition:** Squared prime factors make the divisor poset contractible, causing the reduced
Euler characteristic to vanish in exact agreement with `μ(12) = μ(60) = 0`.
-/
@[unconditional]
theorem nonsquarefree_divisor_poset_fvectors_and_euler :
    (¬ Squarefree (12 : ℕ) ∧
      Nat.card (properDivChains 12 0) = 4 ∧
      Nat.card (properDivChains 12 1) = 3 ∧
      (4 : ℤ) - 3 - 1 = 0 ∧ mobiusZ 12 = 0) ∧
    (¬ Squarefree (60 : ℕ) ∧
      Nat.card (properDivChains 60 0) = 10 ∧
      Nat.card (properDivChains 60 1) = 21 ∧
      Nat.card (properDivChains 60 2) = 12 ∧
      (10 : ℤ) - 21 + 12 - 1 = 0 ∧ mobiusZ 60 = 0) := by
  have hns12 : ¬ Squarefree (12 : ℕ) := fun h => by
    have : (2 : ℕ) * 2 ∣ 12 := by decide
    exact Nat.prime_two.not_isUnit (h 2 this)
  have hns60 : ¬ Squarefree (60 : ℕ) := fun h => by
    have : (2 : ℕ) * 2 ∣ 60 := by decide
    exact Nat.prime_two.not_isUnit (h 2 this)
  have hdivs12 : ∀ x, x ∈ ([2, 3, 4, 6] : List ℕ) ↔ x ∈ properDivs 12 := by
    intro x; rw [mem_properDivs_iff (by decide : (12 : ℕ) ≠ 0)]
    constructor
    · intro hx; fin_cases hx <;> decide
    · rintro ⟨hdvd, h1, hlt⟩
      interval_cases x <;> simp_all
  have hdivs60 : ∀ x, x ∈ ([2, 3, 4, 5, 6, 10, 12, 15, 20, 30] : List ℕ) ↔ x ∈ properDivs 60 := by
    intro x; rw [mem_properDivs_iff (by decide : (60 : ℕ) ≠ 0)]
    constructor
    · intro hx; fin_cases hx <;> decide
    · rintro ⟨hdvd, h1, hlt⟩
      have hle : x ≤ 30 := by
        have hq : 2 ≤ 60 / x := by
          have := Nat.div_pos (by omega : x ≤ 60) (by omega : 0 < x)
          have hmul : x * (60 / x) = 60 := Nat.mul_div_cancel' hdvd
          by_contra hc; push Not at hc
          interval_cases (60 / x); omega
        have hmul : x * (60 / x) = 60 := Nat.mul_div_cancel' hdvd
        nlinarith
      interval_cases x <;> simp_all
  refine ⟨⟨hns12, ?_, ?_, by decide, by simp [mobiusZ, hns12]⟩,
          ⟨hns60, ?_, ?_, ?_, by decide, by simp [mobiusZ, hns60]⟩⟩
  · rw [← divChainCount_eq_card 12 [2, 3, 4, 6] (by decide) hdivs12 0]; decide
  · rw [← divChainCount_eq_card 12 [2, 3, 4, 6] (by decide) hdivs12 1]; decide
  · rw [← divChainCount_eq_card 60 [2, 3, 4, 5, 6, 10, 12, 15, 20, 30] (by decide) hdivs60 0]; decide
  · rw [← divChainCount_eq_card 60 [2, 3, 4, 5, 6, 10, 12, 15, 20, 30] (by decide) hdivs60 1]; decide
  · rw [← divChainCount_eq_card 60 [2, 3, 4, 5, 6, 10, 12, 15, 20, 30] (by decide) hdivs60 2]; decide

/-- Radical of a natural number: product of its distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

lemma rad_dvd_self (n : ℕ) : rad n ∣ n := by
  by_cases hn : n = 0
  · simp [rad, hn]
  · calc rad n = ∏ p ∈ n.primeFactors, p := rfl
      _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        have hpos : 0 < n.factorization p :=
          (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
        exact dvd_pow_self p (by omega)
      _ = n := by
        simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

lemma rad_squarefree (n : ℕ) : Squarefree (rad n) := by
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact squarefree_one
    | @insert a S ha ih =>
      intro hS
      have haP : a.Prime := hS a (Finset.mem_insert_self a S)
      have hSP : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      rw [Finset.prod_insert ha, Nat.squarefree_mul]
      · exact ⟨haP.squarefree, ih hSP⟩
      · refine haP.coprime_iff_not_dvd.mpr fun hdvd => ?_
        have hnotdvd : ∀ T : Finset ℕ, a ∉ T → (∀ q ∈ T, q.Prime) → ¬ a ∣ ∏ q ∈ T, q := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _ _ hd; exact haP.not_isUnit (isUnit_of_dvd_one (by simpa using hd))
          | @insert q T hq ihT =>
            intro ha_in hTP hd
            have hqP : q.Prime := hTP q (Finset.mem_insert_self q T)
            have haq : a ≠ q := fun heq => ha_in (heq ▸ Finset.mem_insert_self q T)
            rw [Finset.prod_insert hq] at hd
            rcases haP.dvd_mul.mp hd with h | h
            · exact haq ((Nat.prime_dvd_prime_iff_eq haP hqP).mp h)
            · exact ihT (fun hm => ha_in (Finset.mem_insert_of_mem hm))
                (fun r hr => hTP r (Finset.mem_insert_of_mem hr)) h
        exact hnotdvd S ha hSP hdvd
  exact hprod n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)

lemma rad_mono_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) : rad a ∣ rad b :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hab hb)

lemma rad_lt_of_not_squarefree {N : ℕ} (hN : 1 ≤ N) (hnsq : ¬ Squarefree N) : rad N < N := by
  have hle : rad N ≤ N := Nat.le_of_dvd (by omega) (rad_dvd_self N)
  have hne : rad N ≠ N := fun heq => hnsq (heq ▸ rad_squarefree N)
  omega

lemma one_lt_rad {d : ℕ} (hd : 1 < d) : 1 < rad d := by
  obtain ⟨p, hpP, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hpP, hpd, by omega⟩
  have hpos : 0 < rad d := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  exact lt_of_lt_of_le hpP.one_lt (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem _ hp_mem))

/--
**Proved:** Non-squarefree `rad`-retraction witness: for every `N ≥ 1` with `¬ Squarefree N`,
`rad N < N`, `d ↦ rad d` is divisibility-monotone, `rad d ∣ rad N ∧ rad d ∣ d` for every
`d ∣ N`, and every `d ∈ D°(N)` satisfies `1 < rad d ≤ rad N < N` (so `rad` contracts `D°(N)`
to the cone point `rad N ∈ D°(N)`).

**Intuition:** Every non-squarefree divisor poset retracts by `d ↦ rad d` onto the divisor cone
under `rad N`, forcing vanishing reduced homology.
-/
@[unconditional]
theorem non_squarefree_rad_retraction {N : ℕ} (hN : 1 ≤ N) (hnsq : ¬ Squarefree N) :
    rad N < N ∧
    (∀ a b, b ≠ 0 → a ∣ b → rad a ∣ rad b) ∧
    (∀ d, d ∣ N → rad d ∣ rad N ∧ rad d ∣ d) ∧
    (∀ d, d ∣ N → 1 < d → d < N → 1 < rad d ∧ rad d ≤ rad N ∧ rad d < N) := by
  have hN0 : N ≠ 0 := by omega
  have hlt : rad N < N := rad_lt_of_not_squarefree hN hnsq
  refine ⟨hlt, fun _ _ hb hab => rad_mono_dvd hb hab,
    fun d hd => ⟨rad_mono_dvd hN0 hd, rad_dvd_self d⟩,
    fun d hd h1 _ => ?_⟩
  have hpos : 0 < rad N := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have hle : rad d ≤ rad N := Nat.le_of_dvd hpos (rad_mono_dvd hN0 hd)
  exact ⟨one_lt_rad h1, hle, lt_of_le_of_lt hle hlt⟩

/--
**Proved:** Concrete non-squarefree radical collapse witnesses `rad 12 = 6` and `rad 60 = 30`.

**Intuition:** Exhibits the explicit cone points `6 ∈ D°(12)` and `30 ∈ D°(60)` onto which
those non-squarefree divisor posets retract.
-/
@[unconditional]
theorem rad_concrete_witnesses : rad 12 = 6 ∧ rad 60 = 30 := by
  have h12 : (12 : ℕ).primeFactors = {2, 3} := by
    have : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
    rw [this, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_pow _ (by norm_num), Nat.prime_two.primeFactors,
        Nat.prime_three.primeFactors]
    decide
  have h60 : (60 : ℕ).primeFactors = {2, 3, 5} := by
    have : (60 : ℕ) = 12 * 5 := by norm_num
    rw [this, Nat.primeFactors_mul (by norm_num) (by norm_num), h12,
        (by decide : Nat.Prime 5).primeFactors]
    decide
  simp [rad, h12, h60]

/-! ## Section 2: Complement-Antipodal Involution `ι(d) = N / d` & `ℝP² = D°(210)/ι` -/

/-- Complement-antipodal map `ι_N(d) = N / d`. -/
def iota (N d : ℕ) : ℕ := N / d

/--
**Proved:** For every squarefree `N > 1`, `ι_N(d) = N / d` is a fixed-point-free,
order-reversing involution on `D°(N)`.

**Intuition:** Taking complementary prime-factor subsets acts as the antipodal map on the
divisor-poset homology sphere `S^{r-2}`.
-/
@[unconditional]
theorem iota_antipodal_involution {N : ℕ} (hsq : Squarefree N) (_hN : 1 < N) :
    (∀ d ∈ properDivs N, iota N (iota N d) = d) ∧
    (∀ d ∈ properDivs N, iota N d ∈ properDivs N) ∧
    (∀ d ∈ properDivs N, d ≠ iota N d) ∧
    (∀ a b, a ∣ N → b ∣ N → a ∣ b → iota N b ∣ iota N a) := by
  have hN0 : N ≠ 0 := hsq.ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨hdvd, h1, _⟩ := (mem_properDivs_iff hN0).mp hd
    unfold iota
    have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
    have hq0 : 0 < N / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd) (by omega)
    calc N / (N / d) = (d * (N / d)) / (N / d) := by rw [hmul]
      _ = d := Nat.mul_div_cancel d hq0
  · intro d hd
    obtain ⟨hdvd, h1, hlt⟩ := (mem_properDivs_iff hN0).mp hd
    rw [mem_properDivs_iff hN0]
    unfold iota
    have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
    refine ⟨⟨d, by linarith⟩, ?_, ?_⟩
    · by_contra hc; push Not at hc
      have : d * (N / d) ≤ d := by nlinarith
      omega
    · by_contra hc; push Not at hc
      have : 2 * N ≤ d * (N / d) := by nlinarith
      omega
  · intro d hd heq
    obtain ⟨hdvd, h1, _⟩ := (mem_properDivs_iff hN0).mp hd
    unfold iota at heq
    have hdd : d * d ∣ N := by
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
      rw [← heq] at hmul
      exact ⟨1, by linarith⟩
    have hu : IsUnit d := hsq d hdd
    have : d = 1 := Nat.isUnit_iff.mp hu
    omega
  · intro a b ha hb hab
    obtain ⟨k, hk⟩ := hab
    have hmul_b : b * (N / b) = N := Nat.mul_div_cancel' hb
    have hmul_a : a * (N / a) = N := Nat.mul_div_cancel' ha
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero hN0)
    have hrel : a * (N / a) = a * (k * (N / b)) := by
      calc a * (N / a) = N := hmul_a
        _ = b * (N / b) := hmul_b.symm
        _ = a * (k * (N / b)) := by rw [hk]; ring
    have heq : N / a = k * (N / b) := Nat.eq_of_mul_eq_mul_left ha0 hrel
    exact ⟨k, by unfold iota; linarith⟩

/--
**Proved:** For any prime `p ∤ N` and divisor `d ∣ N`, `iota (p * N) d = p * iota N d`
(instantiated at `N = 30, p = 7`), whereas refinement fails to commute with `iota` in the
witness `iota 60 2 = 30 ≠ 15 = iota 30 2`.

**Intuition:** Adjoining a new prime suspends `D°(N)` by swapping hemispheres under `ι`, while
multiplying by an existing prime shifts the antipodal partner without matching the old one.
-/
@[unconditional]
theorem hemisphere_swap_and_noncommute :
    (∀ p N d : ℕ, p.Prime → ¬ p ∣ N → d ∣ N → iota (p * N) d = p * iota N d) ∧
    (∀ d : ℕ, d ∣ 30 → iota 210 d = 7 * iota 30 d) ∧
    (iota 60 2 = 30 ∧ iota 30 2 = 15 ∧ iota 60 2 ≠ iota 30 2) := by
  have hlaw : ∀ p N d : ℕ, p.Prime → ¬ p ∣ N → d ∣ N → iota (p * N) d = p * iota N d := by
    intro _ _ _ _ _ hd
    unfold iota
    exact Nat.mul_div_assoc _ hd
  refine ⟨hlaw, ?_, by decide⟩
  intro d hd
  have := hlaw 7 30 d (by decide) (by decide) hd
  simpa using this

/-- The `7` vertex orbit representatives of `D°(210)/ι` (with `s < ι(s)`). -/
def rp2Verts : Fin 7 → List ℕ :=
  ![[2], [3], [5], [6], [7], [10], [14]]

/-- The `18` edge orbit representatives of `D°(210)/ι` (with `s < ι(s)`). -/
def rp2Edges : Fin 18 → List ℕ :=
  ![[2, 6], [2, 10], [2, 14], [2, 30], [2, 42], [2, 70],
    [3, 6], [3, 15], [3, 21], [3, 30], [3, 42],
    [5, 10], [5, 15], [5, 30], [5, 35],
    [6, 30], [7, 14], [7, 21]]

/-- The `12` triangle orbit representatives of `D°(210)/ι` (with `s < ι(s)`). -/
def rp2Tris : Fin 12 → List ℕ :=
  ![[2, 6, 30], [2, 6, 42], [2, 10, 30], [2, 10, 70],
    [2, 14, 42], [2, 14, 70], [3, 6, 30], [3, 6, 42],
    [3, 15, 30], [3, 21, 42], [5, 10, 30], [5, 15, 30]]

/-- Reversal orientation sign `(-1)^{k(k+1)/2}` of the order-reversing involution `ι`. -/
def revSign (k : ℕ) : ℤ :=
  if (k * (k + 1) / 2) % 2 = 0 then 1 else -1

/-- Antipodal image of a sorted chain `s` in `D°(210)`: reverse and apply `d ↦ 210 / d`. -/
def iotaList210 (s : List ℕ) : List ℕ :=
  (s.reverse.map (fun d => 210 / d))

/-- Incidence coefficient of quotient simplex `face` inside simplex `s` with face sign `fsgn`. -/
def quotientContrib (k : ℕ) (target : List ℕ) (s : List ℕ) : ℤ :=
  (List.range (k + 1)).foldl (fun acc j =>
    let face := s.eraseIdx j
    let fsgn : ℤ := if j % 2 = 0 then 1 else -1
    if face = target then acc + fsgn
    else if iotaList210 face = target then acc + fsgn * revSign (k - 1)
    else acc) 0

/-- Exact integer boundary matrix `∂₁ : C₁(ℝP²) → C₀(ℝP²)` for `D°(210)/ι`. -/
def rp2Bdry1 : Matrix (Fin 7) (Fin 18) ℤ :=
  !![-1, -1, -1, -1, -1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  1, -1, -1, -1, -1, -1,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  1, -1, -1, -1, -1,  0,  0,  0;
      1,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  1, -1,  0,  0;
      0,  0,  0,  1,  0,  0,  0,  0,  0,  1,  0,  0,  0,  1,  0,  1, -1, -1;
      0,  1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  1,  0,  0,  0,  0,  0,  1;
      0,  0,  1,  0,  0,  0,  0,  1,  0,  0,  0,  0,  1,  0,  0,  0,  1,  0]

/-- Exact integer boundary matrix `∂₂ : C₂(ℝP²) → C₁(ℝP²)` for `D°(210)/ι`. -/
def rp2Bdry2 : Matrix (Fin 18) (Fin 12) ℤ :=
  !![ 1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  1,  1,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  1,  1,  0,  0,  0,  0,  0,  0;
     -1,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0, -1,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0, -1,  0, -1,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  1,  1,  0,  0,  0,  0;
      0,  0,  0,  0,  0, -1,  0,  0,  1,  0,  0,  0;
      0,  0,  0, -1,  0,  0,  0,  0,  0,  1,  0,  0;
      0,  0,  0,  0,  0,  0, -1,  0, -1,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  0, -1,  0, -1,  0,  0;
      0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  1,  0;
      0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  1;
      0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1, -1;
      0, -1,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0;
      1,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0, -1;
      0,  0, -1,  0,  0,  0,  0,  0,  0,  0, -1,  0]

/-- Explicit `ℤ/2`-torsion 1-cycle on `D°(210)/ι = ℝP²`. -/
def rp2TorsionCycle : Fin 18 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, 0, -1, 0, 0, -1, 0]

/-- Explicit fundamental 2-chain witness satisfying `∂₂ y = 2 • c`. -/
def rp2FundClass : Fin 12 → ℤ :=
  ![1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, 1]

/-- Explicit `𝔽₂`-dual 1-cocycle certifying `c ∉ im(∂₂)`. -/
def rp2F2Cocycle : Fin 18 → ZMod 2 :=
  ![0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0]

/--
**Proved:** The lists `rp2Verts`, `rp2Edges`, and `rp2Tris` are injective and consist of valid
strictly increasing divisibility chains in `D°(210)` satisfying the canonical orbit ordering
`s < ι(s)`.

**Intuition:** Certifies that the explicit representatives select exactly one simplex from each
antipodal orbit of the `S²` order complex `D°(210)`.
-/
@[unconditional]
theorem rp2_orbits_valid :
    Function.Injective rp2Verts ∧
    Function.Injective rp2Edges ∧
    Function.Injective rp2Tris ∧
    (∀ i : Fin 7, rp2Verts i < iotaList210 (rp2Verts i) ∧
      ∀ d ∈ rp2Verts i, 210 % d = 0 ∧ 1 < d ∧ d < 210) ∧
    (∀ i : Fin 18, rp2Edges i < iotaList210 (rp2Edges i) ∧
      (rp2Edges i).IsChain (fun a b => a ∣ b ∧ a < b) ∧
      ∀ d ∈ rp2Edges i, 210 % d = 0 ∧ 1 < d ∧ d < 210) ∧
    (∀ i : Fin 12, rp2Tris i < iotaList210 (rp2Tris i) ∧
      (rp2Tris i).IsChain (fun a b => a ∣ b ∧ a < b) ∧
      ∀ d ∈ rp2Tris i, 210 % d = 0 ∧ 1 < d ∧ d < 210) := by
  decide

/--
**Proved:** Every entry of `rp2Bdry1` and `rp2Bdry2` equals the incidence coefficient computed
by `quotientContrib` from face signs and the reversal orientation sign of `ι`.

**Intuition:** Confirms the hardcoded integer boundary matrices are the genuine cellular
boundary operators of the antipodal quotient `D°(210)/ι`.
-/
@[unconditional]
theorem rp2_bdry_matches_quotient :
    (∀ i : Fin 7, ∀ j : Fin 18, rp2Bdry1 i j = quotientContrib 1 (rp2Verts i) (rp2Edges j)) ∧
    (∀ i : Fin 18, ∀ j : Fin 12, rp2Bdry2 i j = quotientContrib 2 (rp2Edges i) (rp2Tris j)) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases i <;> fin_cases j <;> decide

/--
**Proved:** Exact chain-complex identity `rp2Bdry1 * rp2Bdry2 = 0`.

**Intuition:** Verifies `∂₁ ∘ ∂₂ = 0` on the quotient cellular chain complex of `ℝP² = D°(210)/ι`.
-/
@[unconditional]
theorem rp2_bdry_comp_zero : rp2Bdry1 * rp2Bdry2 = 0 := by
  decide

/--
**Proved:** Exact `ℝP² = D°(210)/ι` cellular `f`-vector `(7, 18, 12)`, Euler characteristic
`χ = 1`, and exact `ℤ/2`-torsion witness in `H₁(ℝP²; ℤ)`: `c ≠ 0`, `∂₁ c = 0`, `∂₂ y = 2 • c`,
and `¬ ∃ z, ∂₂ z = c` (certified by the explicit `𝔽₂`-cocycle `rp2F2Cocycle`).

**Intuition:** Taking the antipodal quotient of the `S²` order complex `D°(210)` produces a
7-vertex triangulation of `ℝP²` carrying a genuine order-2 integral 1-homology class.
-/
@[unconditional]
theorem rp2_exact_z2_torsion :
    (7 : ℤ) - 18 + 12 = 1 ∧
    rp2TorsionCycle ≠ 0 ∧
    rp2Bdry1.mulVec rp2TorsionCycle = 0 ∧
    rp2Bdry2.mulVec rp2FundClass = (2 : ℤ) • rp2TorsionCycle ∧
    (∀ j : Fin 12, ∑ i : Fin 18, (rp2Bdry2 i j : ZMod 2) * rp2F2Cocycle i = 0) ∧
    (∑ i : Fin 18, (rp2TorsionCycle i : ZMod 2) * rp2F2Cocycle i = 1) ∧
    (¬ ∃ z : Fin 12 → ℤ, rp2Bdry2.mulVec z = rp2TorsionCycle) := by
  have hcyc : rp2Bdry1.mulVec rp2TorsionCycle = 0 := by decide
  have h2b : rp2Bdry2.mulVec rp2FundClass = (2 : ℤ) • rp2TorsionCycle := by decide
  have hcne : rp2TorsionCycle ≠ 0 := by
    intro h
    have := congrFun h 7
    simp [rp2TorsionCycle] at this
  have hcoc : ∀ j : Fin 12, ∑ i : Fin 18, (rp2Bdry2 i j : ZMod 2) * rp2F2Cocycle i = 0 := by
    decide
  have hpair : ∑ i : Fin 18, (rp2TorsionCycle i : ZMod 2) * rp2F2Cocycle i = 1 := by
    decide
  have hnot : ¬ ∃ z : Fin 12 → ℤ, rp2Bdry2.mulVec z = rp2TorsionCycle := by
    rintro ⟨z, hz⟩
    have hmod : ∑ i : Fin 18, ((rp2Bdry2.mulVec z) i : ZMod 2) * rp2F2Cocycle i = 1 := by
      simpa [hz] using hpair
    have hzero : ∑ i : Fin 18, ((rp2Bdry2.mulVec z) i : ZMod 2) * rp2F2Cocycle i = 0 := by
      calc ∑ i : Fin 18, ((rp2Bdry2.mulVec z) i : ZMod 2) * rp2F2Cocycle i
          = ∑ i : Fin 18, (∑ j : Fin 12, (rp2Bdry2 i j : ZMod 2) * (z j : ZMod 2)) * rp2F2Cocycle i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
        _ = ∑ i : Fin 18, ∑ j : Fin 12, (z j : ZMod 2) * ((rp2Bdry2 i j : ZMod 2) * rp2F2Cocycle i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin 12, (z j : ZMod 2) * ∑ i : Fin 18, (rp2Bdry2 i j : ZMod 2) * rp2F2Cocycle i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
        _ = 0 := by simp [hcoc]
    have h01 : (0 : ZMod 2) = 1 := hzero.symm.trans hmod
    exact zero_ne_one h01
  exact ⟨by decide, hcne, hcyc, h2b, hcoc, hpair, hnot⟩

/--
**Proved:** Deleting the antipodal pole pair `{7, 30}` from `ℝP² = D°(210)/ι` leaves a closed
subcomplex with `6` vertices, `12` edges, `6` triangles, Euler characteristic `χ = 0`, and
zero boundary incidence into the deleted cells.

**Intuition:** Puncturing `ℝP²` at one antipodal point yields a triangulated closed Möbius band.
-/
@[unconditional]
theorem mobius_strip_from_rp2_pole_deletion :
    (Finset.univ.filter (fun i : Fin 7 => i ≠ 4)).card = 6 ∧
    (Finset.univ.filter (fun e : Fin 18 => 7 ∉ rp2Edges e ∧ 30 ∉ rp2Edges e)).card = 12 ∧
    (Finset.univ.filter (fun t : Fin 12 => 7 ∉ rp2Tris t ∧ 30 ∉ rp2Tris t)).card = 6 ∧
    (6 : ℤ) - 12 + 6 = 0 ∧
    (∀ e : Fin 18, 7 ∉ rp2Edges e → 30 ∉ rp2Edges e → rp2Bdry1 4 e = 0) ∧
    (∀ e : Fin 18, ∀ t : Fin 12,
      (7 ∈ rp2Edges e ∨ 30 ∈ rp2Edges e) →
      7 ∉ rp2Tris t → 30 ∉ rp2Tris t → rp2Bdry2 e t = 0) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro e; fin_cases e <;> decide
  · intro e t; fin_cases e <;> fin_cases t <;> decide

/-! ## Headline Theorem -/

/--
**Proved:** Headline unconditional (`𝒱 = ∅`) theorem bundling Sections 1 and 2:
1. Exact `orderedSurj r m = m! * stirling2 r m`, the general Philip Hall identity
   `∑ (-1)^k orderedSurj r (k + 2) - 1 = (-1)^r`, the Boolean-lattice chain bijection
   `Nat.card (properDivChains N k) = orderedSurj N.primeFactors.card (k + 2)` (and `Fintype.card`
   form), exact `f`-vectors and `χ̃ = μ(N)` for `N ∈ {6, 12, 30, 60, 210, 2310}`, and the
   non-squarefree `rad`-retraction witness (plus `rad 12 = 6`, `rad 60 = 30`).
2. Complement-antipodal fixed-point-free order-reversing involution `ι_N(d) = N / d`,
   hemisphere-swap `ι_{pN}(d) = p * ι_N(d)`, refinement non-commutation `ι_{60}(2) ≠ ι_{30}(2)`,
   the exact `ℝP² = D°(210)/ι` cellular quotient `(7, 18, 12)` (`χ = 1`, `∂₁ ∂₂ = 0`, exact
   `ℤ/2`-torsion class `c` with `c ≠ 0`, `∂₁ c = 0`, `∂₂ y = 2 • c`, `c ∉ im(∂₂)`), and the
   closed Möbius strip subcomplex `(6, 12, 6)` (`χ = 0`).

**Intuition:** Captures in a single kernel-checked certificate the homology-sphere topology of
squarefree divisor intersection complexes, the radical collapse of non-squarefree moduli, and
the exact `ℤ/2` torsion of the antipodal quotient `ℝP² = D°(210)/ι`.
-/
@[unconditional]
theorem divisor_intersection_complex_headline :
    -- 1. Divisor poset f-vectors, Boolean-lattice bijection, Philip Hall & rad-retraction
    ((∀ r m : ℕ, orderedSurj r m = m.factorial * stirling2 r m) ∧
    (∀ r : ℕ, 1 ≤ r →
      ∑ k ∈ Finset.range (r - 1), (-1 : ℤ) ^ k * (orderedSurj r (k + 2) : ℤ) - 1 = (-1 : ℤ) ^ r) ∧
    (∀ (N : ℕ), Squarefree N → ∀ k : ℕ,
      Nat.card (properDivChains N k) = orderedSurj N.primeFactors.card (k + 2)) ∧
    (Nat.card (properDivChains 6 0) = 2 ∧ (2 : ℤ) - 1 = 1 ∧ mobiusZ 6 = 1) ∧
    (Nat.card (properDivChains 30 0) = 6 ∧ Nat.card (properDivChains 30 1) = 6 ∧
      (6 : ℤ) - 6 - 1 = -1 ∧ mobiusZ 30 = -1) ∧
    (Nat.card (properDivChains 210 0) = 14 ∧ Nat.card (properDivChains 210 1) = 36 ∧
      Nat.card (properDivChains 210 2) = 24 ∧ (14 : ℤ) - 36 + 24 - 1 = 1 ∧ mobiusZ 210 = 1) ∧
    (Nat.card (properDivChains 2310 0) = 30 ∧ Nat.card (properDivChains 2310 1) = 150 ∧
      Nat.card (properDivChains 2310 2) = 240 ∧ Nat.card (properDivChains 2310 3) = 120 ∧
      (30 : ℤ) - 150 + 240 - 120 - 1 = -1 ∧ mobiusZ 2310 = -1) ∧
    (¬ Squarefree (12 : ℕ) ∧ Nat.card (properDivChains 12 0) = 4 ∧
      Nat.card (properDivChains 12 1) = 3 ∧ (4 : ℤ) - 3 - 1 = 0 ∧ mobiusZ 12 = 0) ∧
    (¬ Squarefree (60 : ℕ) ∧ Nat.card (properDivChains 60 0) = 10 ∧
      Nat.card (properDivChains 60 1) = 21 ∧ Nat.card (properDivChains 60 2) = 12 ∧
      (10 : ℤ) - 21 + 12 - 1 = 0 ∧ mobiusZ 60 = 0) ∧
    (∀ N : ℕ, 1 ≤ N → ¬ Squarefree N →
      rad N < N ∧
      (∀ d, d ∣ N → rad d ∣ rad N ∧ rad d ∣ d) ∧
      (∀ d, d ∣ N → 1 < d → d < N → 1 < rad d ∧ rad d ≤ rad N ∧ rad d < N)) ∧
    rad 12 = 6 ∧ rad 60 = 30) ∧
    -- 2. Antipodal involution, hemisphere-swap, ℝP² = D°(210)/ι ℤ/2 torsion & Möbius strip
    ((∀ N : ℕ, Squarefree N → 1 < N →
      (∀ d ∈ properDivs N, iota N (iota N d) = d) ∧
      (∀ d ∈ properDivs N, iota N d ∈ properDivs N) ∧
      (∀ d ∈ properDivs N, d ≠ iota N d) ∧
      (∀ a b, a ∣ N → b ∣ N → a ∣ b → iota N b ∣ iota N a)) ∧
    (∀ p N d : ℕ, p.Prime → ¬ p ∣ N → d ∣ N → iota (p * N) d = p * iota N d) ∧
    (iota 60 2 = 30 ∧ iota 30 2 = 15 ∧ iota 60 2 ≠ iota 30 2) ∧
    rp2Bdry1 * rp2Bdry2 = 0 ∧
    (7 : ℤ) - 18 + 12 = 1 ∧
    rp2TorsionCycle ≠ 0 ∧
    rp2Bdry1.mulVec rp2TorsionCycle = 0 ∧
    rp2Bdry2.mulVec rp2FundClass = (2 : ℤ) • rp2TorsionCycle ∧
    (¬ ∃ z : Fin 12 → ℤ, rp2Bdry2.mulVec z = rp2TorsionCycle) ∧
    (Finset.univ.filter (fun i : Fin 7 => i ≠ 4)).card = 6 ∧
    (Finset.univ.filter (fun e : Fin 18 => 7 ∉ rp2Edges e ∧ 30 ∉ rp2Edges e)).card = 12 ∧
    (Finset.univ.filter (fun t : Fin 12 => 7 ∉ rp2Tris t ∧ 30 ∉ rp2Tris t)).card = 6 ∧
    (6 : ℤ) - 12 + 6 = 0) := by
  exact ⟨⟨orderedSurj_eq_factorial_mul_stirling2,
          fun _ hr => philip_hall_bool_lattice hr,
          fun _ hsq k => card_properDivChains_eq_orderedSurj hsq k,
          squarefree_divisor_poset_fvectors_and_euler.1,
          squarefree_divisor_poset_fvectors_and_euler.2.1,
          squarefree_divisor_poset_fvectors_and_euler.2.2.1,
          squarefree_divisor_poset_fvectors_and_euler.2.2.2,
          nonsquarefree_divisor_poset_fvectors_and_euler.1,
          nonsquarefree_divisor_poset_fvectors_and_euler.2,
          fun _ hN hnsq =>
            let h := non_squarefree_rad_retraction hN hnsq
            ⟨h.1, h.2.2.1, h.2.2.2⟩,
          rad_concrete_witnesses.1,
          rad_concrete_witnesses.2⟩,
         ⟨fun _ hsq hN => iota_antipodal_involution hsq hN,
          hemisphere_swap_and_noncommute.1,
          hemisphere_swap_and_noncommute.2.2,
          rp2_bdry_comp_zero,
          rp2_exact_z2_torsion.1,
          rp2_exact_z2_torsion.2.1,
          rp2_exact_z2_torsion.2.2.1,
          rp2_exact_z2_torsion.2.2.2.1,
          rp2_exact_z2_torsion.2.2.2.2.2.2,
          mobius_strip_from_rp2_pole_deletion.1,
          mobius_strip_from_rp2_pole_deletion.2.1,
          mobius_strip_from_rp2_pole_deletion.2.2.1,
          mobius_strip_from_rp2_pole_deletion.2.2.2.1⟩⟩

end UniversalRelativityCert.FoundingObject.DivisorIntersectionComplex
