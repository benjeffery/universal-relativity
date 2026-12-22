import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# Projective Complexification, `ℝP¹ → S²`, Boy/`ℝP²`, Klein Bottle, and Good-Cover Threshold

**Proved:** Unconditional (`𝒱 = ∅`) formalization of the discrete cyclic good-cover nerve
threshold (`3`-before-`2`), `PGL₂` sharp 3-transitivity and anharmonic `S₃`, canonical Step-0
complexification from real elliptic involutions `J² = -I` with exact `SL₂(ℝ)` / `GL₂(ℝ)` (`det = ±1`)
equivariance contrasted against hyperbolic involutions, and antipodal `ℝP²`/Boy, glide-reflection
Klein bottle descent, and the seven `χ ≥ 0` compact worldsheets, consolidated in
`projective_complexification_headline`:
1. **Discrete Cyclic Good-Cover Nerve Threshold (`3`-Before-`2`):** On `C_n` (`3 ≤ n`) over
   `Fin n`, proves `C_3` has zero proper edge-covering 2-arc covers; for `n ≥ 4`, every proper
   edge-covering 2-arc cover has a disconnected overlap split into two non-adjacent nonempty
   contiguous arcs (nerve `Δ¹`, `χ = 2 - 1 = 1`); and for every `n ≥ 3`, exhibits an explicit
   minimal 3-arc good cover with connected singleton pairwise overlaps and empty triple overlap
   (nerve `∂Δ²`: `V = 3, E = 3, F = 0, χ = 0`).
2. **`PGL₂` Sharp 3-Transitivity & Anharmonic `S₃`:** Over any field `K`, models `ℙ¹(K)` as
   `Option K` and proves dilations `z ↦ lam * z` (`lam ≠ 0`) give a non-trivial 2-point
   stabilizer fixing `0` and `∞`, explicit cross-ratio Möbius maps send distinct `(p₁, p₂, p₃)`
   to `(0, 1, ∞)`, and any Möbius map fixing `0, 1, ∞` is the identity. With `anhSigma z = 1 - z`
   and `anhTau z = 1 / (1 - z)`, proves `σ² = id`, `τ³ = id`, `τ ∘ σ = (z ↦ 1/z)`,
   `σ ∘ τ = (z ↦ z/(z - 1))`, `σ τ σ = τ²`, generic 6-element orbit injectivity (witnessed at
   `z = 3 : ℚ`), and harmonic collapse at `z = 2 : ℚ`.
3. **Canonical Step-0 Complexification from Elliptic Involutions `J² = -I`:** Over `ℝ` (`0 < c`),
   `ellInv a c = !![a, -(a² + 1)/c; c, -a]` satisfies `trace = 0`, `det = 1`, `J² = -1`, no real
   fixed points, unique `ℍ⁺` fixed point `zPlus a c = (a + i)/c`, and conjugate fixed point for
   `-ellInv a c`. Proves exact `SL₂(ℝ)` (`det = 1`) equivariance preserving `(1, 0) > 0`, exact
   `GL₂(ℝ)` (`det = -1`) sheet reversal `(1, 0) < 0` with `zOf (-J') = mobiusC g (star (zPlus a c))`,
   and the hyperbolic contrast (`trace = 0`, `det = -1`, `J² = +1`, fixing `{p, q}`).
4. **Antipodal `ℝP²`/Boy, Glide-Reflection Klein Bottle `K`, & 7 `χ ≥ 0` Worldsheets:** Proves
   `antipodal z = -1 / star z` is a fixed-point-free involution on `ℂ \ {0}` matching `(X, Y, Z) ↦
   (-X, -Y, -Z)` under inverse stereographic projection; `glide z = star z + 1/2` satisfies
   `glide (glide z) = z + 1`, has no fixed point mod `ℤ`, descends to `ℂ / (ℤ + τ ℤ)` iff
   `∃ k : ℤ, 2 * τ.re = k` (failing at `τ = 1/3 + i`), has no fixed point mod `ℤ + τ ℤ` when
   `τ.re ∈ ℤ` (with rhombic fixed-point witness at `τ = 1/2 + i`); and classifies the seven
   compact connected surfaces with `χ ≥ 0` plus circle-gluing and double-cover identities.

**Intuition:** Records the combinatorial, projective, and topological structures linking minimal
cyclic covers (`∂Δ²`), canonical complex sheets (`ℍ⁺`), and the seven `χ ≥ 0` worldsheets.

* **Scope:** Purely combinatorial cycle-graph covers, algebraic Möbius geometry over `K`,
  `2×2` real/complex matrices, lattice descent on `ℂ`, and Euler-characteristic arithmetic.
* **Verification status:** All theorems are unconditional (`𝒱 = ∅`) from standard Lean
  kernel foundations.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.FoundingObject.ProjectiveComplexification

open scoped Matrix

/-! ## Section 1: Discrete Cyclic Good-Cover Nerve Threshold (`3`-Before-`2`) -/

/-- Cyclic offset from `start` to `x` inside `Fin n`, taking values in `0, …, n - 1`. -/
def cyclicOffset {n : ℕ} (start x : Fin n) : ℕ := (x.val + n - start.val) % n

/-- Shift a vertex of `Fin n` forward by `k` steps modulo `n`. -/
def cyclicShift {n : ℕ} (start : Fin n) (k : ℕ) (hn : 0 < n) : Fin n :=
  ⟨(start.val + k) % n, Nat.mod_lt _ hn⟩

/-- Next vertex along the oriented cycle `C_n`. -/
def cycNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Undirected edge relation on the cycle graph `C_n`. -/
def cycAdj {n : ℕ} (i j : Fin n) : Prop := cycNext i = j ∨ cycNext j = i

/-- Contiguous cyclic arc starting at `start` of length `len`. -/
def cyclicArc {n : ℕ} (start : Fin n) (len : ℕ) (x : Fin n) : Prop :=
  cyclicOffset start x < len

/-- A proper nonempty contiguous arc in `C_n` (`1 ≤ len < n`). -/
structure ProperArc (n : ℕ) where
  start : Fin n
  len : ℕ
  hpos : 1 ≤ len
  hlt : len < n

/-- Membership of a vertex in a `ProperArc`. -/
def ProperArc.mem {n : ℕ} (A : ProperArc n) (x : Fin n) : Prop :=
  cyclicArc A.start A.len x

/-- Two proper arcs cover every edge of `C_n` when every edge lies wholly in `A` or `B`. -/
def coversEdges2 {n : ℕ} (A B : ProperArc n) : Prop :=
  ∀ i : Fin n, (A.mem i ∧ A.mem (cycNext i)) ∨ (B.mem i ∧ B.mem (cycNext i))

/-- Vertex-connectivity of a subset `S` inside the induced subgraph of `C_n`. -/
def inducedConnected {n : ℕ} (S : Fin n → Prop) : Prop :=
  (∃ x, S x) ∧
    ∀ u v, S u → S v → Relation.ReflTransGen (fun x y => S x ∧ S y ∧ cycAdj x y) u v

lemma cyclicOffset_lt {n : ℕ} (s x : Fin n) : cyclicOffset s x < n :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)

lemma cyclicOffset_shift {n : ℕ} (s : Fin n) (k : ℕ) (hk : k < n) :
    cyclicOffset s (cyclicShift s k (Nat.zero_lt_of_lt s.isLt)) = k := by
  unfold cyclicOffset cyclicShift; dsimp only
  have hs := s.isLt
  by_cases h : s.val + k < n
  · rw [Nat.mod_eq_of_lt h, show s.val + k + n - s.val = k + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hm : (s.val + k) % n = s.val + k - n := by
      calc (s.val + k) % n = ((s.val + k - n) + n) % n := by congr 1; omega
        _ = (s.val + k - n) % n := Nat.add_mod_right _ _
        _ = s.val + k - n := Nat.mod_eq_of_lt (by omega)
    rw [hm, show s.val + k - n + n - s.val = k by omega, Nat.mod_eq_of_lt hk]

lemma shift_cyclicOffset {n : ℕ} (s x : Fin n) :
    cyclicShift s (cyclicOffset s x) (Nat.zero_lt_of_lt s.isLt) = x := by
  apply Fin.ext; unfold cyclicShift cyclicOffset; dsimp only
  have hs := s.isLt; have hx := x.isLt
  by_cases h : s.val ≤ x.val
  · have hmod : (x.val + n - s.val) % n = x.val - s.val := by
      calc (x.val + n - s.val) % n = ((x.val - s.val) + n) % n := by congr 1; omega
        _ = (x.val - s.val) % n := Nat.add_mod_right _ _
        _ = x.val - s.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod, show s.val + (x.val - s.val) = x.val by omega, Nat.mod_eq_of_lt hx]
  · have hmod : (x.val + n - s.val) % n = x.val + n - s.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod, show s.val + (x.val + n - s.val) = x.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx]

lemma cyclicOffset_cycNext {n : ℕ} (s x : Fin n) :
    cyclicOffset s (cycNext x) = (cyclicOffset s x + 1) % n := by
  have hn : 0 < n := Nat.zero_lt_of_lt s.isLt
  have h1 : cycNext x = cyclicShift s ((cyclicOffset s x + 1) % n) hn := by
    apply Fin.ext; unfold cycNext cyclicShift; dsimp only
    have hx := congrArg Fin.val (shift_cyclicOffset s x)
    unfold cyclicShift at hx; dsimp only at hx
    calc (x.val + 1) % n
        = ((s.val + cyclicOffset s x) % n + 1) % n := by rw [hx]
      _ = ((s.val + cyclicOffset s x) % n % n + 1 % n) % n := Nat.add_mod _ _ _
      _ = ((s.val + cyclicOffset s x) % n + 1 % n) % n := by rw [Nat.mod_mod]
      _ = (s.val + cyclicOffset s x + 1) % n := (Nat.add_mod _ _ _).symm
      _ = (s.val + (cyclicOffset s x + 1)) % n := by rw [Nat.add_assoc]
      _ = (s.val % n + (cyclicOffset s x + 1) % n) % n := Nat.add_mod _ _ _
      _ = (s.val + (cyclicOffset s x + 1) % n) % n := by rw [Nat.mod_eq_of_lt s.isLt]
  rw [h1, cyclicOffset_shift s _ (Nat.mod_lt _ hn)]

lemma cyclicOffset_sub_mod {n : ℕ} (s t x : Fin n) :
    cyclicOffset t x = (cyclicOffset s x + n - cyclicOffset s t) % n := by
  have hn : 0 < n := Nat.zero_lt_of_lt s.isLt
  have htx : cyclicShift t ((cyclicOffset s x + n - cyclicOffset s t) % n) hn = x := by
    apply Fin.ext; unfold cyclicShift; dsimp only
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl n), ← Nat.add_mod]
    have ht := congrArg Fin.val (shift_cyclicOffset s t)
    have hx := congrArg Fin.val (shift_cyclicOffset s x)
    unfold cyclicShift at ht hx; dsimp only at ht hx
    have ht_lt := cyclicOffset_lt s t; have hx_lt := cyclicOffset_lt s x
    have hmod : (t.val + (cyclicOffset s x + n - cyclicOffset s t)) % n =
        (s.val + cyclicOffset s x) % n := by
      calc (t.val + (cyclicOffset s x + n - cyclicOffset s t)) % n
          = (t.val % n + (cyclicOffset s x + n - cyclicOffset s t) % n) % n := Nat.add_mod _ _ _
        _ = ((s.val + cyclicOffset s t) % n +
              (cyclicOffset s x + n - cyclicOffset s t) % n) % n := by
            rw [ht, Nat.mod_eq_of_lt t.isLt]
        _ = (s.val + cyclicOffset s t + (cyclicOffset s x + n - cyclicOffset s t)) % n := by
            rw [← Nat.add_mod]
        _ = (s.val + cyclicOffset s x + n) % n := by congr 1; omega
        _ = (s.val + cyclicOffset s x) % n := Nat.add_mod_right _ _
    rw [hmod, hx]
  have h := congrArg (cyclicOffset t) htx
  rw [cyclicOffset_shift t _ (Nat.mod_lt _ hn)] at h; exact h.symm

lemma reflTransGen_preserves_blocked {n : ℕ} {S : Fin n → Prop} {m1 m2 : ℕ}
    (s : Fin n) (hm1 : ¬ S (cyclicShift s m1 (Nat.zero_lt_of_lt s.isLt)))
    (hm2 : ¬ S (cyclicShift s m2 (Nat.zero_lt_of_lt s.isLt)))
    (hlt2 : m2 < n) {u v : Fin n}
    (hpath : Relation.ReflTransGen (fun x y => S x ∧ S y ∧ cycAdj x y) u v) :
    (m1 < cyclicOffset s u ∧ cyclicOffset s u < m2) ↔
    (m1 < cyclicOffset s v ∧ cyclicOffset s v < m2) := by
  induction hpath with
  | refl => rfl
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨hb, hc, hadj⟩
    have hb1 : cyclicOffset s b ≠ m1 := fun e => hm1 (by rwa [← e, shift_cyclicOffset])
    have hb2 : cyclicOffset s b ≠ m2 := fun e => hm2 (by rwa [← e, shift_cyclicOffset])
    have hc1 : cyclicOffset s c ≠ m1 := fun e => hm1 (by rwa [← e, shift_cyclicOffset])
    have hc2 : cyclicOffset s c ≠ m2 := fun e => hm2 (by rwa [← e, shift_cyclicOffset])
    have hbo := cyclicOffset_lt s b; have hco := cyclicOffset_lt s c
    rw [ih]
    rcases hadj with hbc | hcb
    · have ho : cyclicOffset s c = (cyclicOffset s b + 1) % n := by
        rw [← hbc, cyclicOffset_cycNext]
      by_cases hw : cyclicOffset s b + 1 < n
      · rw [Nat.mod_eq_of_lt hw] at ho; omega
      · rw [show cyclicOffset s b + 1 = n by omega, Nat.mod_self] at ho; omega
    · have ho : cyclicOffset s b = (cyclicOffset s c + 1) % n := by
        rw [← hcb, cyclicOffset_cycNext]
      by_cases hw : cyclicOffset s c + 1 < n
      · rw [Nat.mod_eq_of_lt hw] at ho; omega
      · rw [show cyclicOffset s c + 1 = n by omega, Nat.mod_self] at ho; omega

lemma proper_2cover_forces_B {n : ℕ} (A B : ProperArc n) (hcov : coversEdges2 A B) :
    ∀ k : ℕ, A.len - 1 ≤ k → k ≤ n →
      B.mem (cyclicShift A.start (k % n) (Nat.zero_lt_of_lt A.start.isLt)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt A.start.isLt
  have ha1 := A.hpos; have ha2 := A.hlt
  intro k hlo hhi
  by_cases hkn : k < n
  · rw [Nat.mod_eq_of_lt hkn]
    rcases hcov (cyclicShift A.start k hn) with ⟨hm, hm'⟩ | ⟨hB, _⟩
    · have ho := cyclicOffset_shift A.start k hkn
      unfold ProperArc.mem cyclicArc at hm hm'
      rw [ho] at hm; rw [cyclicOffset_cycNext, ho] at hm'
      by_cases hkl : k = A.len - 1
      · rw [hkl, show A.len - 1 + 1 = A.len by omega, Nat.mod_eq_of_lt ha2] at hm'; omega
      · omega
    · exact hB
  · rw [show k = n by omega, Nat.mod_self]
    rcases hcov (cyclicShift A.start (n - 1) hn) with ⟨hm, _⟩ | ⟨_, hB'⟩
    · unfold ProperArc.mem cyclicArc at hm
      rw [cyclicOffset_shift A.start (n - 1) (by omega)] at hm; omega
    · have hnxt : cycNext (cyclicShift A.start (n - 1) hn) = cyclicShift A.start 0 hn := by
        apply Fin.ext; unfold cycNext cyclicShift; dsimp only
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl n), ← Nat.add_mod,
            show A.start.val + (n - 1) + 1 = A.start.val + n by omega,
            Nat.add_mod_right, Nat.add_zero]
      rwa [hnxt] at hB'

lemma proper_2cover_len_ge_three {n : ℕ} (A B : ProperArc n) (hcov : coversEdges2 A B) :
    3 ≤ A.len := by
  have hn : 0 < n := Nat.zero_lt_of_lt A.start.isLt
  have ha1 := A.hpos; have ha2 := A.hlt
  by_contra hlt
  have hB_all : ∀ x : Fin n, B.mem x := fun x => by
    have hx := cyclicOffset_lt A.start x
    have hk : A.len - 1 ≤ (if cyclicOffset A.start x = 0 then n else cyclicOffset A.start x) ∧
        (if cyclicOffset A.start x = 0 then n else cyclicOffset A.start x) ≤ n := by
      split_ifs <;> omega
    have hmem := proper_2cover_forces_B A B hcov _ hk.1 hk.2
    have hmod : (if cyclicOffset A.start x = 0 then n else cyclicOffset A.start x) % n =
        cyclicOffset A.start x := by
      split_ifs with h0
      · rw [h0, Nat.mod_self]
      · exact Nat.mod_eq_of_lt hx
    rwa [hmod, shift_cyclicOffset] at hmem
  have hmiss : ¬ B.mem (cyclicShift B.start B.len hn) := by
    unfold ProperArc.mem cyclicArc; rw [cyclicOffset_shift B.start B.len B.hlt]; omega
  exact hmiss (hB_all _)

/-- **Proved:** On `C_3`, there are zero proper edge-covering 2-arc covers.
**Intuition:** A 3-cycle admits no good cover with fewer than three arcs. -/
@[unconditional]
theorem cycle3_no_proper_2cover (A B : ProperArc 3) : ¬ coversEdges2 A B := fun hcov => by
  have := proper_2cover_len_ge_three A B hcov; have := A.hlt; omega

/-- **Proved:** For any `n ≥ 4`, every proper edge-covering 2-arc cover `(A, B)` has a
disconnected overlap splitting into two non-adjacent nonempty contiguous arcs (nerve `Δ¹`, `χ = 1`).
**Intuition:** Two arcs around a circle overlap in two disjoint pieces, failing the good-cover test. -/
@[unconditional]
theorem cycle_ge4_proper_2cover_disconnected {n : ℕ} (hn : 4 ≤ n)
    (A B : ProperArc n) (hcov : coversEdges2 A B) :
    let u0 := cyclicShift A.start 0 (by omega)
    let u1 := cyclicShift A.start (A.len - 1) (by omega)
    let inter : Fin n → Prop := fun x => A.mem x ∧ B.mem x
    (inter u0 ∧ inter u1 ∧ u0 ≠ u1 ∧ ¬ cycAdj u0 u1) ∧
    (∃ m1 m2 : ℕ, 0 < m1 ∧ m1 < A.len - 1 ∧ A.len - 1 < m2 ∧ m2 < n ∧
      ¬ inter (cyclicShift A.start m1 (by omega)) ∧
      ¬ inter (cyclicShift A.start m2 (by omega))) ∧
    ¬ inducedConnected inter ∧
    (∃ s1 l1 s2 l2 : ℕ,
      1 ≤ l1 ∧ 1 ≤ l2 ∧ s1 = 0 ∧ l1 < s2 ∧ s2 + l2 = A.len ∧ A.len < n ∧
      ∀ x : Fin n, inter x ↔
        cyclicOffset A.start x < l1 ∨ (s2 ≤ cyclicOffset A.start x ∧ cyclicOffset A.start x < A.len)) := by
  have hn0 : 0 < n := by omega
  have hA3 := proper_2cover_len_ge_three A B hcov; have hAlt := A.hlt
  have hu0_A : A.mem (cyclicShift A.start 0 hn0) := by
    unfold ProperArc.mem cyclicArc; rw [cyclicOffset_shift A.start 0 hn0]; omega
  have hu0_B : B.mem (cyclicShift A.start 0 hn0) := by
    simpa [Nat.mod_self] using proper_2cover_forces_B A B hcov n (by omega) (le_refl n)
  have hu1_A : A.mem (cyclicShift A.start (A.len - 1) hn0) := by
    unfold ProperArc.mem cyclicArc; rw [cyclicOffset_shift A.start (A.len - 1) (by omega)]; omega
  have hu1_B : B.mem (cyclicShift A.start (A.len - 1) hn0) := by
    have h := proper_2cover_forces_B A B hcov (A.len - 1) (le_refl _) (by omega)
    rwa [Nat.mod_eq_of_lt (by omega)] at h
  have hu_ne : cyclicShift A.start 0 hn0 ≠ cyclicShift A.start (A.len - 1) hn0 := fun e => by
    have h := congrArg (cyclicOffset A.start) e
    rw [cyclicOffset_shift A.start 0 hn0, cyclicOffset_shift A.start (A.len - 1) (by omega)] at h
    omega
  have hu_nadj : ¬ cycAdj (cyclicShift A.start 0 hn0) (cyclicShift A.start (A.len - 1) hn0) := by
    rintro (h1 | h2)
    · have h := congrArg (cyclicOffset A.start) h1
      rw [cyclicOffset_cycNext, cyclicOffset_shift A.start 0 hn0,
          cyclicOffset_shift A.start (A.len - 1) (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
    · have h := congrArg (cyclicOffset A.start) h2
      rw [cyclicOffset_cycNext, cyclicOffset_shift A.start 0 hn0,
          cyclicOffset_shift A.start (A.len - 1) (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  set b : ℕ := cyclicOffset A.start B.start
  have hb_lt := cyclicOffset_lt A.start B.start
  have hB_mem_iff : ∀ x : Fin n, B.mem x ↔ (cyclicOffset A.start x + n - b) % n < B.len := fun x => by
    unfold ProperArc.mem cyclicArc; rw [cyclicOffset_sub_mod A.start B.start x]
  have hb_lo : 1 ≤ b := by
    by_contra h0; have hb0 : b = 0 := by omega
    have hmiss : ¬ B.mem (cyclicShift A.start B.len hn0) := by
      rw [hB_mem_iff, cyclicOffset_shift A.start B.len B.hlt, hb0,
          show B.len + n - 0 = B.len + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt B.hlt]
      omega
    have hu1' := hu1_B
    rw [hB_mem_iff, cyclicOffset_shift A.start (A.len - 1) (by omega), hb0,
        show A.len - 1 + n - 0 = A.len - 1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hu1'
    have h := proper_2cover_forces_B A B hcov B.len (by omega) (by have := B.hlt; omega)
    rw [Nat.mod_eq_of_lt B.hlt] at h; exact hmiss h
  have hb_hi : b ≤ A.len - 1 := by
    by_contra hgt
    have hmiss : ¬ B.mem (cyclicShift A.start (b - 1) hn0) := by
      rw [hB_mem_iff, cyclicOffset_shift A.start (b - 1) (by omega),
          show b - 1 + n - b = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have := B.hlt; omega
    have hm := proper_2cover_forces_B A B hcov (b - 1) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at hm; exact hmiss hm
  have hB_wrap : n < b + B.len := by
    by_contra hle
    have h0' := hu0_B
    rw [hB_mem_iff, cyclicOffset_shift A.start 0 hn0,
        show 0 + n - b = n - b by omega, Nat.mod_eq_of_lt (by omega)] at h0'
    omega
  set e : ℕ := b + B.len - n
  have he_lo : 1 ≤ e := by omega
  have he_hi : e < b := by have := B.hlt; omega
  have hmiss_e : ¬ B.mem (cyclicShift A.start e hn0) := by
    rw [hB_mem_iff, cyclicOffset_shift A.start e (by omega),
        show e + n - b = B.len by omega, Nat.mod_eq_of_lt B.hlt]; omega
  have hmiss_a : ¬ A.mem (cyclicShift A.start A.len hn0) := by
    unfold ProperArc.mem cyclicArc; rw [cyclicOffset_shift A.start A.len hAlt]; omega
  have hnot_conn : ¬ inducedConnected (fun x => A.mem x ∧ B.mem x) := fun hconn => by
    have hsep := reflTransGen_preserves_blocked A.start
      (S := fun x => A.mem x ∧ B.mem x)
      (fun h => hmiss_e h.2) (fun h => hmiss_a h.1) hAlt
      (hconn.2 (cyclicShift A.start 0 hn0) (cyclicShift A.start (A.len - 1) hn0)
        ⟨hu0_A, hu0_B⟩ ⟨hu1_A, hu1_B⟩)
    rw [cyclicOffset_shift A.start 0 hn0, cyclicOffset_shift A.start (A.len - 1) (by omega)] at hsep
    omega
  have hsplit : ∀ x : Fin n, (A.mem x ∧ B.mem x) ↔
      cyclicOffset A.start x < e ∨ (b ≤ cyclicOffset A.start x ∧ cyclicOffset A.start x < A.len) := by
    intro x; have hx := cyclicOffset_lt A.start x
    rw [hB_mem_iff]; unfold ProperArc.mem cyclicArc; constructor
    · rintro ⟨hA, hB⟩
      by_cases hxb : cyclicOffset A.start x < b
      · rw [show cyclicOffset A.start x + n - b = cyclicOffset A.start x + (n - b) by omega,
            Nat.mod_eq_of_lt (by omega)] at hB; left; omega
      · right; exact ⟨by omega, hA⟩
    · rintro (h1 | ⟨h2, h3⟩)
      · refine ⟨by omega, ?_⟩
        rw [show cyclicOffset A.start x + n - b = cyclicOffset A.start x + (n - b) by omega,
            Nat.mod_eq_of_lt (by omega)]; omega
      · refine ⟨h3, ?_⟩
        rw [show cyclicOffset A.start x + n - b = (cyclicOffset A.start x - b) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have := B.hlt; omega
  exact ⟨⟨⟨hu0_A, hu0_B⟩, ⟨hu1_A, hu1_B⟩, hu_ne, hu_nadj⟩,
    ⟨e, A.len, by omega, by omega, by omega, hAlt, fun h => hmiss_e h.2, fun h => hmiss_a h.1⟩,
    hnot_conn, ⟨0, e, b, A.len - b, by omega, by omega, rfl, by omega, by omega, hAlt, hsplit⟩⟩

/-- Minimal 3-arc good cover of `C_n` (`3 ≤ n`): `{0,1}`, `{1,2}`, and `{2,…,n-1,0}`. -/
def goodCover3 (n : ℕ) (hn : 3 ≤ n) : Fin 3 → ProperArc n
  | 0 => ⟨⟨0, by omega⟩, 2, by omega, by omega⟩
  | 1 => ⟨⟨1, by omega⟩, 2, by omega, by omega⟩
  | 2 => ⟨⟨2, by omega⟩, n - 1, by omega, by omega⟩

/-- **Proved:** For every `n ≥ 3`, `goodCover3 n` covers every edge of `C_n`, has connected
singleton pairwise overlaps `{1}`, `{2}`, `{0}`, empty triple overlap, and nerve `∂Δ²` (`χ = 0`).
**Intuition:** Three overlapping arcs give the minimal good cover recovering the circle's homology. -/
@[unconditional]
theorem cycle_ge3_good_3cover {n : ℕ} (hn : 3 ≤ n) :
    let U := goodCover3 n hn
    (∀ i : Fin n, ∃ k : Fin 3, (U k).mem i ∧ (U k).mem (cycNext i)) ∧
    (∀ i : Fin n, ((U 0).mem i ∧ (U 1).mem i) ↔ i = ⟨1, by omega⟩) ∧
    (∀ i : Fin n, ((U 1).mem i ∧ (U 2).mem i) ↔ i = ⟨2, by omega⟩) ∧
    (∀ i : Fin n, ((U 2).mem i ∧ (U 0).mem i) ↔ i = ⟨0, by omega⟩) ∧
    (∀ i : Fin n, ¬ ((U 0).mem i ∧ (U 1).mem i ∧ (U 2).mem i)) ∧
    inducedConnected (fun i => (U 0).mem i ∧ (U 1).mem i) ∧
    inducedConnected (fun i => (U 1).mem i ∧ (U 2).mem i) ∧
    inducedConnected (fun i => (U 2).mem i ∧ (U 0).mem i) ∧
    ((3 : ℤ) - 3 + 0 = 0) := by
  have hm0 : ∀ i : Fin n, (goodCover3 n hn 0).mem i ↔ i.val = 0 ∨ i.val = 1 := fun i => by
    unfold goodCover3 ProperArc.mem cyclicArc cyclicOffset; dsimp only
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]; omega
  have hm1 : ∀ i : Fin n, (goodCover3 n hn 1).mem i ↔ i.val = 1 ∨ i.val = 2 := fun i => by
    unfold goodCover3 ProperArc.mem cyclicArc cyclicOffset; dsimp only
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
  have hm2 : ∀ i : Fin n, (goodCover3 n hn 2).mem i ↔ i.val ≠ 1 := fun i => by
    unfold goodCover3 ProperArc.mem cyclicArc cyclicOffset; dsimp only
    have hi := i.isLt
    by_cases h2 : i.val < 2
    · rw [show i.val + n - 2 = i.val + (n - 2) by omega, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show i.val + n - 2 = (i.val - 2) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
  have hcov : ∀ i : Fin n, ∃ k : Fin 3,
      (goodCover3 n hn k).mem i ∧ (goodCover3 n hn k).mem (cycNext i) := fun i => by
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · exact ⟨0, (hm0 i).mpr (Or.inl h0), (hm0 _).mpr (Or.inr (by
        unfold cycNext; dsimp only; rw [h0, Nat.mod_eq_of_lt (by omega)]))⟩
    · by_cases h1 : i.val = 1
      · exact ⟨1, (hm1 i).mpr (Or.inl h1), (hm1 _).mpr (Or.inr (by
          unfold cycNext; dsimp only; rw [h1, Nat.mod_eq_of_lt (by omega)]))⟩
      · refine ⟨2, (hm2 i).mpr h1, (hm2 _).mpr ?_⟩
        unfold cycNext; dsimp only
        by_cases hlast : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlast]; omega
        · rw [show i.val + 1 = n by omega, Nat.mod_self]; omega
  have hp01 : ∀ i : Fin n, ((goodCover3 n hn 0).mem i ∧ (goodCover3 n hn 1).mem i) ↔
      i = ⟨1, by omega⟩ := fun i => by
    rw [hm0, hm1]; exact ⟨fun ⟨a, b⟩ => Fin.ext (by dsimp only; omega),
      fun e => e ▸ ⟨Or.inr rfl, Or.inl rfl⟩⟩
  have hp12 : ∀ i : Fin n, ((goodCover3 n hn 1).mem i ∧ (goodCover3 n hn 2).mem i) ↔
      i = ⟨2, by omega⟩ := fun i => by
    rw [hm1, hm2]; exact ⟨fun ⟨a, b⟩ => Fin.ext (by dsimp only; omega),
      fun e => e ▸ ⟨Or.inr rfl, by dsimp only; omega⟩⟩
  have hp20 : ∀ i : Fin n, ((goodCover3 n hn 2).mem i ∧ (goodCover3 n hn 0).mem i) ↔
      i = ⟨0, by omega⟩ := fun i => by
    rw [hm2, hm0]; exact ⟨fun ⟨a, b⟩ => Fin.ext (by dsimp only; omega),
      fun e => e ▸ ⟨by dsimp only; omega, Or.inl rfl⟩⟩
  have htriple : ∀ i : Fin n,
      ¬ ((goodCover3 n hn 0).mem i ∧ (goodCover3 n hn 1).mem i ∧ (goodCover3 n hn 2).mem i) :=
    fun i ⟨h0, h1, h2⟩ => (hm2 _).mp ((hp01 i).mp ⟨h0, h1⟩ ▸ h2) rfl
  have hcs : ∀ (S : Fin n → Prop) (x : Fin n), (∀ i, S i ↔ i = x) → inducedConnected S :=
    fun S x hx => ⟨⟨x, (hx x).mpr rfl⟩, fun u v hu hv => by
      rw [(hx u).mp hu, (hx v).mp hv]⟩
  exact ⟨hcov, hp01, hp12, hp20, htriple,
    hcs _ _ hp01, hcs _ _ hp12, hcs _ _ hp20, by decide⟩

/-! ## Section 2: `PGL₂` Sharp 3-Transitivity & Anharmonic `S₃` -/

/-- Fractional linear (Möbius) action of `[[a, b], [c, d]]` on `ℙ¹(K) = Option K`. -/
noncomputable def mobiusP1 {K : Type*} [Field K] (a b c d : K) : Option K → Option K :=
  letI := Classical.decEq K
  fun
  | none => if c = 0 then none else some (a / c)
  | some z => if c * z + d = 0 then none else some ((a * z + b) / (c * z + d))

/-- Explicit cross-ratio map sending `(p₁, p₂, p₃) ↦ (0, 1, ∞)`. -/
def crossMap {K : Type*} [Field K] (p1 p2 p3 z : K) : K :=
  (z - p1) * (p2 - p3) / ((z - p3) * (p2 - p1))

/-- First anharmonic `S₃` generator `σ(z) = 1 - z`. -/
def anhSigma {K : Type*} [Field K] (z : K) : K := 1 - z

/-- Second anharmonic `S₃` generator `τ(z) = 1 / (1 - z)`. -/
def anhTau {K : Type*} [Field K] (z : K) : K := 1 / (1 - z)

/-- The six anharmonic cross-ratio values of `z`. -/
def anhOrbit {K : Type*} [Field K] (z : K) : Fin 6 → K :=
  ![z, 1 / z, 1 - z, 1 / (1 - z), (z - 1) / z, z / (z - 1)]

/-- **Proved:** Non-trivial 2-point stabilizer: dilations `z ↦ lam * z` (`lam ≠ 0`) fix `0` and `∞`.
**Intuition:** Fixing two points on `ℙ¹(K)` leaves a one-parameter multiplicative group. -/
@[unconditional]
theorem pgl2_two_point_stabilizer {K : Type*} [Field K] (lam : K) (hlam : lam ≠ 0) :
    lam * 1 - 0 * 0 ≠ 0 ∧ mobiusP1 lam 0 0 1 (some 0) = some 0 ∧
    mobiusP1 lam 0 0 1 none = none ∧
    (∀ z : K, mobiusP1 lam 0 0 1 (some z) = some (lam * z)) ∧
    (lam ≠ 1 → mobiusP1 lam 0 0 1 (some 1) ≠ some 1) :=
  ⟨by simpa using hlam, by simp [mobiusP1], by simp [mobiusP1],
   fun z => by simp [mobiusP1], fun hne => by simp [mobiusP1, hne]⟩

/-- **Proved:** Explicit `PGL₂(K)` cross-ratio map sends distinct `(p₁, p₂, p₃)` to `(0, 1, ∞)`.
**Intuition:** Establishes 3-transitivity of the Möbius group on the projective line. -/
@[unconditional]
theorem pgl2_crossMap_sends_triple {K : Type*} [Field K] {p1 p2 p3 : K}
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    let a := p2 - p3; let b := -p1 * (p2 - p3); let c := p2 - p1; let d := -p3 * (p2 - p1)
    a * d - b * c ≠ 0 ∧ mobiusP1 a b c d (some p1) = some 0 ∧
    mobiusP1 a b c d (some p2) = some 1 ∧ mobiusP1 a b c d (some p3) = none ∧
    (∀ z : K, z ≠ p3 → mobiusP1 a b c d (some z) = some (crossMap p1 p2 p3 z)) := by
  have hp21 := sub_ne_zero.mpr h12.symm
  have hp23 := sub_ne_zero.mpr h23
  have hp13 := sub_ne_zero.mpr h13
  refine ⟨by rw [show (p2 - p3) * (-p3 * (p2 - p1)) - (-p1 * (p2 - p3)) * (p2 - p1) =
      (p2 - p3) * (p2 - p1) * (p1 - p3) by ring]; exact mul_ne_zero (mul_ne_zero hp23 hp21) hp13,
    ?_, ?_, ?_, ?_⟩
  · have hd : (p2 - p1) * p1 + -p3 * (p2 - p1) = (p2 - p1) * (p1 - p3) := by ring
    simp only [mobiusP1, hd, mul_ne_zero hp21 hp13, ↓reduceIte, Option.some.injEq]
    rw [show (p2 - p3) * p1 + -p1 * (p2 - p3) = 0 by ring, zero_div]
  · have hd : (p2 - p1) * p2 + -p3 * (p2 - p1) = (p2 - p1) * (p2 - p3) := by ring
    simp only [mobiusP1, hd, mul_ne_zero hp21 hp23, ↓reduceIte, Option.some.injEq]
    rw [show (p2 - p3) * p2 + -p1 * (p2 - p3) = (p2 - p1) * (p2 - p3) by ring,
        div_self (mul_ne_zero hp21 hp23)]
  · simp only [mobiusP1, show (p2 - p1) * p3 + -p3 * (p2 - p1) = 0 by ring, ↓reduceIte]
  · intro z hz
    simp only [mobiusP1, crossMap, show (p2 - p1) * z + -p3 * (p2 - p1) = (z - p3) * (p2 - p1) by ring,
      show (p2 - p3) * z + -p1 * (p2 - p3) = (z - p1) * (p2 - p3) by ring,
      mul_ne_zero (sub_ne_zero.mpr hz) hp21, ↓reduceIte]

/-- **Proved:** Trivial 3-point stabilizer: any Möbius map fixing `0`, `1`, `∞` is the identity.
**Intuition:** Combined with 3-transitivity, this proves sharpness of the `PGL₂(K)` action. -/
@[unconditional]
theorem pgl2_three_point_stabilizer_trivial {K : Type*} [Field K] {a b c d : K}
    (hdet : a * d - b * c ≠ 0) (h0 : mobiusP1 a b c d (some 0) = some 0)
    (h1 : mobiusP1 a b c d (some 1) = some 1) (hinf : mobiusP1 a b c d none = none) :
    b = 0 ∧ c = 0 ∧ a = d ∧ a ≠ 0 ∧ ∀ x : Option K, mobiusP1 a b c d x = x := by
  have hc : c = 0 := by by_contra hne; simp [mobiusP1, hne] at hinf
  have had : a * d ≠ 0 := by simpa [hc] using hdet
  have ha := left_ne_zero_of_mul had; have hd := right_ne_zero_of_mul had
  have hb : b = 0 := by
    simp only [mobiusP1, hc, mul_zero, zero_add, hd, ↓reduceIte, Option.some.injEq] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right hd
  have haeq : a = d := by
    simp only [mobiusP1, hc, hb, mul_one, zero_add, add_zero, hd, ↓reduceIte,
      Option.some.injEq] at h1
    exact (div_eq_one_iff_eq hd).mp h1
  refine ⟨hb, hc, haeq, ha, fun x => ?_⟩
  cases x with
  | none => simp [mobiusP1, hc]
  | some z => simp [mobiusP1, hb, hc, haeq, hd, mul_div_cancel_left₀ z hd]

/-- **Proved:** Exact anharmonic `S₃` generator identities (`σ² = id`, `τ³ = id`, `σ τ σ = τ²`).
**Intuition:** Permuting three reference points acts on cross-ratios by the anharmonic group `S₃`. -/
@[unconditional]
theorem anharmonic_s3_relations {K : Type*} [Field K] (z : K) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    anhSigma (anhSigma z) = z ∧ anhTau (anhTau (anhTau z)) = z ∧
    anhTau (anhSigma z) = 1 / z ∧ anhSigma (anhTau z) = z / (z - 1) ∧
    anhSigma (anhTau (anhSigma z)) = anhTau (anhTau z) := by
  have h1z := sub_ne_zero.mpr hz1.symm; have hz1' := sub_ne_zero.mpr hz1
  have htt : anhTau (anhTau z) = (z - 1) / z := by
    unfold anhTau
    rw [show 1 - 1 / (1 - z) = -z / (1 - z) by field_simp [h1z]; ring]
    field_simp [h1z, hz0]; ring
  exact ⟨by unfold anhSigma; ring,
    by rw [htt]; unfold anhTau
       rw [show 1 - (z - 1) / z = 1 / z by field_simp [hz0]; ring]; field_simp [hz0],
    by unfold anhTau anhSigma; ring,
    by unfold anhSigma anhTau; field_simp [h1z, hz1']; ring,
    by rw [htt]; unfold anhSigma anhTau; field_simp [hz0]; ring⟩

/-- **Proved:** Generic 6-element anharmonic orbit injectivity away from `{0, 1, -1, 1/2, 2}` and `ω`.
**Intuition:** Outside harmonic and equianharmonic values, all six cross-ratio values are distinct. -/
@[unconditional]
theorem anhOrbit_injective_generic {K : Type*} [Field K] {z : K}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm1 : z ≠ -1)
    (hz2 : z ≠ 2) (h2z1 : 2 * z ≠ 1) (hcyc : z ^ 2 - z + 1 ≠ 0) :
    Function.Injective (anhOrbit z) := by
  have h1z := sub_ne_zero.mpr hz1.symm; have hz1' := sub_ne_zero.mpr hz1
  have hp1 : z ^ 2 - 1 ≠ 0 := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
    exact mul_ne_zero hz1' (fun h => hzm1 (by linear_combination h))
  have hp2 := sub_ne_zero.mpr h2z1; have hp3 := sub_ne_zero.mpr hz2
  have hp4 : z ^ 2 - 2 * z ≠ 0 := by
    rw [show z ^ 2 - 2 * z = z * (z - 2) by ring]; exact mul_ne_zero hz0 hp3
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [anhOrbit] at hij ⊢ <;>
    (exfalso; field_simp [hz0, h1z, hz1'] at hij; first
      | exact hp1 (by linear_combination hij) | exact hp1 (by linear_combination -hij)
      | exact hp2 (by linear_combination hij) | exact hp2 (by linear_combination -hij)
      | exact hp3 (by linear_combination hij) | exact hp3 (by linear_combination -hij)
      | exact hp4 (by linear_combination hij) | exact hp4 (by linear_combination -hij)
      | exact hcyc (by linear_combination hij) | exact hcyc (by linear_combination -hij))

/-- **Proved:** Concrete witness `z = 3 : ℚ` yields six distinct anharmonic values; harmonic `2 : ℚ` collapses to three.
**Intuition:** Separates generic from harmonic cross-ratio orbits over `ℚ`. -/
@[unconditional]
theorem anhOrbit_witness_three_and_harmonic_two :
    Function.Injective (anhOrbit (3 : ℚ)) ∧
    anhOrbit (2 : ℚ) 0 = anhOrbit (2 : ℚ) 5 ∧
    anhOrbit (2 : ℚ) 1 = anhOrbit (2 : ℚ) 4 ∧
    anhOrbit (2 : ℚ) 2 = anhOrbit (2 : ℚ) 3 := by
  refine ⟨anhOrbit_injective_generic (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), ?_, ?_, ?_⟩ <;> simp [anhOrbit] <;> norm_num

/-! ## Section 3: Canonical Step-0 Complexification from Elliptic Involutions `J² = -I` -/

/-- Real elliptic involution `J(a, c) = !![a, -(a² + 1)/c; c, -a]` with `c > 0`. -/
noncomputable def ellInv (a c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, -(a ^ 2 + 1) / c; c, -a]

/-- Upper half-plane fixed point `(a + i) / c` attached to `ellInv a c`. -/
noncomputable def zPlus (a c : ℝ) : ℂ := ((a : ℂ) + Complex.I) / (c : ℂ)

/-- Map sending a traceless real elliptic matrix with `(1, 0) > 0` to its `ℍ⁺` fixed point. -/
noncomputable def zOf (J : Matrix (Fin 2) (Fin 2) ℝ) : ℂ := ((J 0 0 : ℂ) + Complex.I) / (J 1 0 : ℂ)

/-- Möbius action of a real `2×2` matrix on `ℂ`. -/
noncomputable def mobiusC (g : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

/-- Real hyperbolic involution fixing the unordered pair `{p, q}` of distinct real points. -/
noncomputable def hypInv (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(p + q) / (p - q), -2 * p * q / (p - q); 2 / (p - q), -(p + q) / (p - q)]

/-- **Proved:** Fundamental algebraic properties of `ellInv a c` for `c > 0` (`trace = 0`, `det = 1`, `J² = -1`, unique `ℍ⁺` fixed point).
**Intuition:** A real elliptic involution canonically induces a complex structure on `ℝ²` via its `ℍ⁺` fixed point. -/
@[unconditional]
theorem ellInv_basic (a c : ℝ) (hc : 0 < c) :
    (ellInv a c).trace = 0 ∧ (ellInv a c).det = 1 ∧ ellInv a c * ellInv a c = -1 ∧
    (∀ x : ℝ, 0 < c * x ^ 2 - 2 * a * x + (a ^ 2 + 1) / c) ∧
    0 < (zPlus a c).im ∧ mobiusC (ellInv a c) (zPlus a c) = zPlus a c := by
  have hcne := ne_of_gt hc; have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcne
  refine ⟨by simp [ellInv, Matrix.trace_fin_two],
    by simp [ellInv, Matrix.det_fin_two]; field_simp; ring,
    by ext i j; fin_cases i <;> fin_cases j <;>
         simp [ellInv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring,
    fun x => by
      rw [show c * x ^ 2 - 2 * a * x + (a ^ 2 + 1) / c = ((c * x - a) ^ 2 + 1) / c by
        field_simp; ring]; positivity,
    by unfold zPlus; rw [div_eq_mul_inv, show ((c : ℂ))⁻¹ = ((c⁻¹ : ℝ) : ℂ) by
         rw [Complex.ofReal_inv]]; simp [Complex.mul_im]; positivity,
    by unfold mobiusC ellInv zPlus
       simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
         Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_add,
         Complex.ofReal_pow, Complex.ofReal_one]
       rw [show (c : ℂ) * (((a : ℂ) + Complex.I) / (c : ℂ)) + -(a : ℂ) = Complex.I by
         rw [mul_div_cancel₀ _ hcC]; ring]
       have := Complex.I_ne_zero; field_simp; linear_combination -Complex.I_sq⟩

/-- **Proved:** Uniqueness of the `ℍ⁺` fixed point of `ellInv a c`.
**Intuition:** The two conjugate fixed points lie in opposite half-planes, fixing `zPlus a c` uniquely in `ℍ⁺`. -/
@[unconditional]
theorem ellInv_unique_upper_fixed_point {a c : ℝ} (hc : 0 < c) {z : ℂ}
    (him : 0 < z.im) (hfix : mobiusC (ellInv a c) z = z) : z = zPlus a c := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have hden_ne : (c : ℂ) * z + (-a : ℂ) ≠ 0 := fun h0 => by
    have h0im := congrArg Complex.im h0; simp at h0im
    rcases h0im with hcz | hz0 <;> linarith
  have hquad : ((c : ℂ) * z - (a : ℂ)) ^ 2 = -1 := by
    unfold mobiusC ellInv at hfix
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_one] at hfix
    have hmul := (div_eq_iff hden_ne).mp hfix
    field_simp at hmul; linear_combination -hmul
  rcases mul_eq_zero.mp (show ((c : ℂ) * z - (a : ℂ) - Complex.I) *
      ((c : ℂ) * z - (a : ℂ) + Complex.I) = 0 by linear_combination hquad - Complex.I_sq)
      with hp | hm
  · exact eq_div_of_mul_eq hcC (by linear_combination hp)
  · exfalso
    have hEqIm := congrArg Complex.im (show (c : ℂ) * z = (a : ℂ) - Complex.I by
      linear_combination hm)
    simp at hEqIm; linarith [mul_pos hc him]

/-- **Proved:** Orientation reversal `-ellInv a c` fixes the conjugate `star (zPlus a c)` in `ℍ⁻`.
**Intuition:** Negating the complex structure swaps the upper and lower half-plane sheets. -/
@[unconditional]
theorem neg_ellInv_fixes_conjugate (a c : ℝ) (hc : 0 < c) :
    (-ellInv a c) 1 0 < 0 ∧ (star (zPlus a c)).im < 0 ∧
    mobiusC (-ellInv a c) (star (zPlus a c)) = star (zPlus a c) := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  refine ⟨by simp [ellInv]; exact hc,
    by simp only [Complex.star_def, Complex.conj_im]; linarith [(ellInv_basic a c hc).2.2.2.2.1],
    ?_⟩
  unfold mobiusC ellInv zPlus
  simp only [Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_neg, neg_div, Complex.star_def, map_div₀,
    map_add, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one]
  rw [show -(c : ℂ) * (((a : ℂ) + -Complex.I) / (c : ℂ)) + (a : ℂ) = Complex.I by
    rw [neg_mul, mul_div_cancel₀ _ hcC]; ring]
  have := Complex.I_ne_zero; field_simp; linear_combination Complex.I_sq

lemma ellInv_of_traceless_det_one (J : Matrix (Fin 2) (Fin 2) ℝ)
    (htr : J.trace = 0) (hdet : J.det = 1) (h10 : 0 < J 1 0) :
    J = ellInv (J 0 0) (J 1 0) := by
  have h11 : J 1 1 = -J 0 0 := by simp [Matrix.trace_fin_two] at htr; linarith
  have h01 : J 0 1 = -(J 0 0 ^ 2 + 1) / J 1 0 := by
    simp [Matrix.det_fin_two, h11] at hdet; have := ne_of_gt h10; field_simp; linarith
  ext i j; fin_cases i <;> fin_cases j <;> simp [ellInv, h11, h01]

lemma mobiusC_im_formula (g : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    let den : ℂ := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)
    (g.det ≠ 0 → den ≠ 0) ∧
    (g.det ≠ 0 → (mobiusC g z).im = g.det * z.im / Complex.normSq den) := by
  intro den
  have hne : g.det ≠ 0 → den ≠ 0 := fun hdet h0 => by
    have hi := congrArg Complex.im h0; have hr := congrArg Complex.re h0
    simp [den] at hi hr
    have h10 : g 1 0 = 0 := hi.resolve_right hz
    have h11 : g 1 1 = 0 := by simpa [h10] using hr
    simp [Matrix.det_fin_two, h10, h11] at hdet
  refine ⟨hne, fun hdet => ?_⟩
  unfold mobiusC; rw [Complex.div_im, ← sub_div]
  have hnum : ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)).im * den.re -
      ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)).re * den.im = g.det * z.im := by
    simp [den, Matrix.det_fin_two, Complex.mul_im, Complex.mul_re]; ring
  rw [hnum]

lemma mobiusC_mul (g h : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ)
    (hdh : (h 1 0 : ℂ) * z + (h 1 1 : ℂ) ≠ 0) :
    mobiusC g (mobiusC h z) = mobiusC (g * h) z := by
  unfold mobiusC
  have hn : (g 0 0 : ℂ) * (((h 0 0 : ℂ) * z + (h 0 1 : ℂ)) / ((h 1 0 : ℂ) * z + (h 1 1 : ℂ))) +
      (g 0 1 : ℂ) = (((g * h) 0 0 : ℂ) * z + ((g * h) 0 1 : ℂ)) /
      ((h 1 0 : ℂ) * z + (h 1 1 : ℂ)) := by
    apply (eq_div_iff hdh).mpr
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hdh]; ring
  have hd : (g 1 0 : ℂ) * (((h 0 0 : ℂ) * z + (h 0 1 : ℂ)) / ((h 1 0 : ℂ) * z + (h 1 1 : ℂ))) +
      (g 1 1 : ℂ) = (((g * h) 1 0 : ℂ) * z + ((g * h) 1 1 : ℂ)) /
      ((h 1 0 : ℂ) * z + (h 1 1 : ℂ)) := by
    apply (eq_div_iff hdh).mpr
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hdh]; ring
  rw [hn, hd, div_div_div_cancel_right₀ hdh]

private lemma ring_inv_pm_one {s : ℝ} (hs : s = 1 ∨ s = -1) : Ring.inverse s = s := by
  rcases hs with rfl | rfl
  · exact Ring.inverse_one ℝ
  · rw [show (-1 : ℝ) = ↑(-1 : ℝˣ) by norm_num, Ring.inverse_unit]; norm_num

private lemma ellInv_conj_zOf {a c s : ℝ} (hc : 0 < c) (hs : s = 1 ∨ s = -1)
    (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.det = s) {z0 : ℂ}
    (hz_im : 0 < s * z0.im) (hz_fix : mobiusC (s • ellInv a c) z0 = z0) :
    (s • (g * ellInv a c * g⁻¹)) 1 0 =
      c * (g 1 1 + (a / c) * g 1 0) ^ 2 + (g 1 0) ^ 2 / c ∧
    0 < (s • (g * ellInv a c * g⁻¹)) 1 0 ∧
    zOf (s • (g * ellInv a c * g⁻¹)) = mobiusC g z0 := by
  have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hssq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hinv_s : Ring.inverse s = s := ring_inv_pm_one hs
  have hinv_eq : g⁻¹ = s • !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
    rw [Matrix.inv_def, hg, hinv_s, Matrix.adjugate_fin_two]
  have hdet_eq : g 0 0 * g 1 1 - g 0 1 * g 1 0 = s := by simpa [Matrix.det_fin_two] using hg
  have h10_eq : (s • (g * ellInv a c * g⁻¹)) 1 0 =
      c * (g 1 1 + (a / c) * g 1 0) ^ 2 + (g 1 0) ^ 2 / c := by
    rw [hinv_eq, Matrix.mul_smul, smul_smul, hssq, one_smul]
    simp [ellInv, Matrix.mul_apply, Fin.sum_univ_two]; have := ne_of_gt hc; field_simp; ring
  have h10_pos : 0 < (s • (g * ellInv a c * g⁻¹)) 1 0 := by
    rw [h10_eq]
    by_cases hr : g 1 0 = 0
    · have h11 : g 1 1 ≠ 0 := fun h => by
        rw [hr, h] at hdet_eq; norm_num at hdet_eq; exact hsne hdet_eq.symm
      rw [hr]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div]; positivity
    · linarith [show 0 ≤ c * (g 1 1 + (a / c) * g 1 0) ^ 2 by positivity,
                div_pos (sq_pos_of_ne_zero hr) hc]
  have htr : (s • (g * ellInv a c * g⁻¹)).trace = 0 := by
    rw [Matrix.trace_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul g (by simp [hg, hsne]), one_mul, (ellInv_basic a c hc).1, smul_zero]
  have hdet : (s • (g * ellInv a c * g⁻¹)).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, show s ^ 2 = s * s by ring, hssq, one_mul]
    simp [Matrix.det_mul, Matrix.det_nonsing_inv, hg, hsne, (ellInv_basic a c hc).2.1]
  have hell := ellInv_of_traceless_det_one _ htr hdet h10_pos
  have hz_ne : z0.im ≠ 0 := fun h0 => by rw [h0, mul_zero] at hz_im; linarith
  have hg_den := (mobiusC_im_formula g z0 hz_ne).1 (by rw [hg]; exact hsne)
  have hmob_im : 0 < (mobiusC g z0).im := by
    rw [(mobiusC_im_formula g z0 hz_ne).2 (by rw [hg]; exact hsne), hg]
    exact div_pos hz_im (Complex.normSq_pos.mpr hg_den)
  have hginv_den := (mobiusC_im_formula g⁻¹ (mobiusC g z0) (ne_of_gt hmob_im)).1
    (by rw [Matrix.det_nonsing_inv, hg, hinv_s]; exact hsne)
  have hsE_det : (s • ellInv a c).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, show s ^ 2 = s * s by ring, hssq, one_mul]
    exact (ellInv_basic a c hc).2.1
  have hsE_den := (mobiusC_im_formula (s • ellInv a c) z0 hz_ne).1 (by rw [hsE_det]; norm_num)
  have hfix : mobiusC (s • (g * ellInv a c * g⁻¹)) (mobiusC g z0) = mobiusC g z0 := by
    rw [show s • (g * ellInv a c * g⁻¹) = (g * (s • ellInv a c)) * g⁻¹ by
          simp,
        ← mobiusC_mul _ _ _ hginv_den,
        mobiusC_mul g⁻¹ g z0 hg_den, Matrix.nonsing_inv_mul g (by simp [hg, hsne]),
        show mobiusC 1 z0 = z0 by simp [mobiusC],
        ← mobiusC_mul g (s • ellInv a c) z0 hsE_den, hz_fix]
  exact ⟨h10_eq, h10_pos, (ellInv_unique_upper_fixed_point h10_pos hmob_im (hell ▸ hfix)).symm⟩

/-- **Proved:** Exact `SL₂(ℝ)` equivariance: conjugating `ellInv a c` by `g` (`det g = 1`)
keeps `(1, 0) > 0` and sends `zOf` to `mobiusC g (zPlus a c)`.
**Intuition:** Orientation-preserving projective motions act equivariantly on the `ℍ⁺` sheet. -/
@[unconditional]
theorem ellInv_sl2_equivariance {a c : ℝ} (hc : 0 < c)
    (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.det = 1) :
    let J' := g * ellInv a c * g⁻¹
    J' 1 0 = c * (g 1 1 + (a / c) * g 1 0) ^ 2 + (g 1 0) ^ 2 / c ∧
    0 < J' 1 0 ∧ zOf J' = mobiusC g (zPlus a c) := by
  have hb := ellInv_basic a c hc
  simpa using ellInv_conj_zOf hc (Or.inl rfl) g hg (by simpa using hb.2.2.2.2.1)
    (by simpa using hb.2.2.2.2.2)

/-- **Proved:** Orientation-reversing `GL₂(ℝ)` (`det g = -1`) strictly flips `(1, 0) < 0`, and
negating restores `(1, 0) > 0` mapping `zOf` to `mobiusC g (star (zPlus a c))`.
**Intuition:** Orientation-reversing motions exchange the two complex-conjugate sheets. -/
@[unconditional]
theorem ellInv_gl2_orientation_reversal {a c : ℝ} (hc : 0 < c)
    (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.det = -1) :
    let J' := g * ellInv a c * g⁻¹
    J' 1 0 < 0 ∧ 0 < (-J') 1 0 ∧ zOf (-J') = mobiusC g (star (zPlus a c)) := by
  have hn := neg_ellInv_fixes_conjugate a c hc
  have h := ellInv_conj_zOf hc (Or.inr rfl) g hg (by linarith [hn.2.1]) (by simpa using hn.2.2)
  exact ⟨by have := h.2.1; simp only [neg_one_smul, Matrix.neg_apply] at this; linarith,
    by simpa using h.2.1, by simpa using h.2.2⟩

/-- **Proved:** Hyperbolic involution contrast: for distinct `p, q : ℝ`, `hypInv p q` has
`trace = 0`, `det = -1`, square `+1`, swaps sign under `p ↔ q`, and fixes `{p, q}`.
**Intuition:** Contrasts real-splitting involutions (`J² = +I`) against elliptic ones (`J² = -I`). -/
@[unconditional]
theorem hypInv_contrast {p q : ℝ} (hpq : p ≠ q) :
    (hypInv p q).trace = 0 ∧ (hypInv p q).det = -1 ∧ hypInv p q * hypInv p q = 1 ∧
    hypInv q p = -hypInv p q ∧
    mobiusP1 (hypInv p q 0 0) (hypInv p q 0 1) (hypInv p q 1 0) (hypInv p q 1 1) (some p) = some p ∧
    mobiusP1 (hypInv p q 0 0) (hypInv p q 0 1) (hypInv p q 1 0) (hypInv p q 1 1) (some q) = some q := by
  have hd := sub_ne_zero.mpr hpq; have hd' := sub_ne_zero.mpr hpq.symm
  refine ⟨by simp [hypInv, Matrix.trace_fin_two]; ring,
    by simp [hypInv, Matrix.det_fin_two]; field_simp; ring,
    by ext i j; fin_cases i <;> fin_cases j <;>
         simp [hypInv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [hypInv] <;> field_simp <;> ring,
    ?_, ?_⟩
  · simp only [hypInv, mobiusP1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [show 2 / (p - q) * p + -(p + q) / (p - q) = 1 by field_simp; ring,
        show (p + q) / (p - q) * p + -2 * p * q / (p - q) = p by field_simp; ring]; simp
  · simp only [hypInv, mobiusP1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [show 2 / (p - q) * q + -(p + q) / (p - q) = -1 by field_simp; ring,
        show (p + q) / (p - q) * q + -2 * p * q / (p - q) = -q by field_simp; ring]; simp

/-! ## Section 4: Antipodal `ℝP²`/Boy, Glide-Reflection Klein Bottle `K`, & 7 `χ ≥ 0` Worldsheets -/

/-- Antipodal map on `ℂ \ {0}` induced from `v ↦ -v` on `S²` via stereographic projection. -/
noncomputable def antipodal (z : ℂ) : ℂ := -1 / star z

/-- Inverse stereographic projection `ℂ → S² ⊂ ℝ³`. -/
noncomputable def stereoInv (z : ℂ) : ℝ × ℝ × ℝ :=
  let d := Complex.normSq z + 1
  (2 * z.re / d, 2 * z.im / d, (Complex.normSq z - 1) / d)

/-- Glide reflection `z ↦ conj(z) + 1/2` generating the Klein bottle quotient. -/
noncomputable def glide (z : ℂ) : ℂ := star z + (1 / 2 : ℂ)

/-- **Proved:** `antipodal` is a fixed-point-free involution on `ℂ \ {0}` matching
`(X, Y, Z) ↦ (-X, -Y, -Z)` on the unit sphere `S²`.
**Intuition:** Realizes the `ℝP²` quotient of `S²` directly in stereographic complex coordinates. -/
@[unconditional]
theorem antipodal_sphere_properties (z : ℂ) (hz : z ≠ 0) :
    antipodal (antipodal z) = z ∧ antipodal z ≠ z ∧
    (let p := stereoInv z; p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1) ∧
    (let p := stereoInv z; stereoInv (antipodal z) = (-p.1, -p.2.1, -p.2.2)) := by
  have hns_pos := Complex.normSq_pos.mpr hz; have hns_ne := ne_of_gt hns_pos
  have hsz := star_ne_zero.mpr hz; have hd_ne : Complex.normSq z + 1 ≠ 0 := by linarith
  have hanti_eq : antipodal z = -z / (Complex.normSq z : ℂ) := by
    unfold antipodal
    have hnsC : (Complex.normSq z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hns_ne
    have hmul : z * star z = (Complex.normSq z : ℂ) := by simp [Complex.mul_conj]
    field_simp; linear_combination hmul
  have hanti_ns : Complex.normSq (antipodal z) = 1 / Complex.normSq z := by
    rw [hanti_eq, map_div₀, Complex.normSq_neg, Complex.normSq_ofReal]; field_simp
  refine ⟨by unfold antipodal; simp,
    fun heq => by
      have hmul : z * star z = -1 := by
        have := (div_eq_iff hsz).mp (show -1 / star z = z from heq); linear_combination -this
      have hnsR : Complex.normSq z = -1 := by
        exact_mod_cast (by simpa [Complex.star_def, Complex.mul_conj] using hmul :
          (Complex.normSq z : ℂ) = -1)
      linarith,
    by unfold stereoInv; dsimp only; rw [Complex.normSq_apply] at hd_ne ⊢; field_simp; ring,
    by have hre : (antipodal z).re = -z.re / Complex.normSq z := by
         rw [hanti_eq, div_eq_mul_inv, ← Complex.ofReal_inv]; simp [Complex.mul_re]; ring
       have him : (antipodal z).im = -z.im / Complex.normSq z := by
         rw [hanti_eq, div_eq_mul_inv, ← Complex.ofReal_inv]; simp [Complex.mul_im]; ring
       unfold stereoInv; dsimp only; rw [hanti_ns, hre, him]
       ext <;> dsimp only <;> field_simp <;> ring⟩

/-- **Proved:** Glide-reflection properties on `ℂ / (ℤ + τ ℤ)`: square equals `+1` translation,
no fixed point mod `ℤ`, exact descent iff `∃ k : ℤ, 2 * τ.re = k` (failing at `1/3 + i`),
no fixed point mod `ℤ + τ ℤ` when `τ.re ∈ ℤ`, and rhombic witness at `1/2 + i`.
**Intuition:** Characterizes exactly which elliptic tori admit the Klein-bottle glide quotient. -/
@[unconditional]
theorem glide_klein_properties :
    (∀ z : ℂ, glide (glide z) = z + 1) ∧
    (∀ (z : ℂ) (m : ℤ), glide z ≠ z + (m : ℂ)) ∧
    (∀ (z τ : ℂ), τ.im ≠ 0 →
      ((∃ m n : ℤ, glide (z + τ) - glide z = (m : ℂ) + (n : ℂ) * τ) ↔
        ∃ k : ℤ, 2 * τ.re = (k : ℝ))) ∧
    (¬ ∃ k : ℤ, 2 * ((1 / 3 : ℂ) + Complex.I).re = (k : ℝ)) ∧
    (∀ (τ : ℂ) (k : ℤ), τ.re = (k : ℝ) →
      ∀ (z : ℂ) (m n : ℤ), glide z ≠ z + (m : ℂ) + (n : ℂ) * τ) ∧
    (glide (Complex.I / 2) = Complex.I / 2 + 1 - (1 / 2 + Complex.I)) := by
  refine ⟨fun z => by unfold glide; simp; ring,
    fun z m heq => by
      have hre := congrArg Complex.re heq; unfold glide at hre; simp at hre
      have : 2 * m = 1 := by exact_mod_cast (show (2 * m : ℝ) = 1 by linarith)
      omega,
    fun z τ hτ => by
      rw [show glide (z + τ) - glide z = star τ by unfold glide; simp]
      exact ⟨fun ⟨m, n, hmn⟩ => by
          have hi := congrArg Complex.im hmn; have hr := congrArg Complex.re hmn
          simp [Complex.mul_im, Complex.mul_re] at hi hr
          have hn : (n : ℝ) = -1 := mul_right_cancel₀ hτ (by linarith)
          exact ⟨m, by rw [hn] at hr; linarith⟩,
        fun ⟨k, hk⟩ => ⟨k, -1, by
          apply Complex.ext <;> simp; linarith⟩⟩,
    fun ⟨k, hk⟩ => by
      simp at hk
      have : 3 * k = 2 := by exact_mod_cast (show (3 * k : ℝ) = 2 by linarith)
      omega,
    fun τ k hk z m n heq => by
      have hre := congrArg Complex.re heq; unfold glide at hre; simp [Complex.mul_re, hk] at hre
      have : 2 * (m + n * k) = 1 := by exact_mod_cast (show (2 * (m + n * k) : ℝ) = 1 by linarith)
      omega,
    by unfold glide; simp; ring⟩

/-- The seven compact connected worldsheets (with or without boundary) having `χ ≥ 0`. -/
inductive Worldsheet where
  | sphere | rp2 | disk | torus | klein | mobius | annulus
  deriving DecidableEq, Repr

/-- Euler characteristic of each of the seven `χ ≥ 0` worldsheets. -/
def Worldsheet.chi : Worldsheet → ℤ
  | .sphere => 2 | .rp2 => 1 | .disk => 1
  | .torus => 0 | .klein => 0 | .mobius => 0 | .annulus => 0

/-- **Proved:** Exact Euler-characteristic census, circle-gluing and double-cover identities,
and classification of `(g, b)` / `(k, b)` triples with `χ ≥ 0` into precisely seven surfaces.
**Intuition:** Catalogues the seven compact connected worldsheets of non-negative Euler characteristic. -/
@[unconditional]
theorem worldsheets_seven_census_and_gluing :
    (∀ S : Worldsheet, 0 ≤ S.chi) ∧
    (Worldsheet.sphere.chi = 2 ∧ Worldsheet.rp2.chi = 1 ∧ Worldsheet.disk.chi = 1 ∧
      Worldsheet.torus.chi = 0 ∧ Worldsheet.klein.chi = 0 ∧ Worldsheet.mobius.chi = 0 ∧
      Worldsheet.annulus.chi = 0) ∧
    (Worldsheet.mobius.chi + Worldsheet.disk.chi = Worldsheet.rp2.chi ∧
      Worldsheet.mobius.chi + Worldsheet.mobius.chi = Worldsheet.klein.chi ∧
      Worldsheet.disk.chi + Worldsheet.disk.chi = Worldsheet.sphere.chi ∧
      Worldsheet.annulus.chi + Worldsheet.annulus.chi = Worldsheet.torus.chi ∧
      2 * Worldsheet.rp2.chi = Worldsheet.sphere.chi ∧
      2 * Worldsheet.klein.chi = Worldsheet.torus.chi ∧
      2 * Worldsheet.mobius.chi = Worldsheet.annulus.chi) ∧
    (∀ g b : ℕ, 0 ≤ (2 : ℤ) - 2 * g - b ↔
      (g = 0 ∧ b = 0) ∨ (g = 0 ∧ b = 1) ∨ (g = 1 ∧ b = 0) ∨ (g = 0 ∧ b = 2)) ∧
    (∀ k b : ℕ, 1 ≤ k → (0 ≤ (2 : ℤ) - k - b ↔
      (k = 1 ∧ b = 0) ∨ (k = 2 ∧ b = 0) ∨ (k = 1 ∧ b = 1))) ∧
    ((2 : ℤ) - 2 * 2 < 0 ∧ (2 : ℤ) - 3 < 0) :=
  ⟨fun S => by cases S <;> decide, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
   fun g b => by omega, fun k b hk => by omega, ⟨by decide, by decide⟩⟩

/-! ## Section 5: Consolidated Headline Theorem -/

/-- **Proved:** Unconditional (`𝒱 = ∅`) consolidation of the discrete cyclic good-cover nerve
threshold (`3`-before-`2`), `PGL₂` sharp 3-transitivity and anharmonic `S₃`, canonical Step-0
complexification from elliptic involutions `J² = -I` with exact `SL₂(ℝ)` / `GL₂(ℝ)` equivariance
and hyperbolic contrast, antipodal `ℝP²`/Boy, glide-reflection Klein bottle descent, and the
seven `χ ≥ 0` compact worldsheets.
**Intuition:** Packages the combinatorial, projective, and topological identities linking minimal
cyclic covers, canonical complex sheets, and the seven non-negative Euler worldsheets. -/
@[unconditional]
theorem projective_complexification_headline :
    -- 1. Discrete cyclic good-cover nerve threshold (3-before-2)
    ((∀ A B : ProperArc 3, ¬ coversEdges2 A B) ∧
      (∀ (n : ℕ), 4 ≤ n → ∀ (A B : ProperArc n), coversEdges2 A B →
        ¬ inducedConnected (fun x => A.mem x ∧ B.mem x)) ∧
      (∀ (n : ℕ) (hn : 3 ≤ n),
        let U := goodCover3 n hn
        (∀ i : Fin n, ∃ k : Fin 3, (U k).mem i ∧ (U k).mem (cycNext i)) ∧
        (∀ i : Fin n, ¬ ((U 0).mem i ∧ (U 1).mem i ∧ (U 2).mem i)) ∧
        inducedConnected (fun i => (U 0).mem i ∧ (U 1).mem i) ∧
        inducedConnected (fun i => (U 1).mem i ∧ (U 2).mem i) ∧
        inducedConnected (fun i => (U 2).mem i ∧ (U 0).mem i))) ∧
    -- 2. PGL₂ sharp 3-transitivity & anharmonic S₃
    ((∀ (K : Type) [Field K] (lam : K), lam ≠ 0 →
        mobiusP1 lam 0 0 1 (some 0) = some 0 ∧ mobiusP1 lam 0 0 1 none = none) ∧
      (∀ (K : Type) [Field K] (p1 p2 p3 : K), p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
        mobiusP1 (p2 - p3) (-p1 * (p2 - p3)) (p2 - p1) (-p3 * (p2 - p1)) (some p1) = some 0 ∧
        mobiusP1 (p2 - p3) (-p1 * (p2 - p3)) (p2 - p1) (-p3 * (p2 - p1)) (some p2) = some 1 ∧
        mobiusP1 (p2 - p3) (-p1 * (p2 - p3)) (p2 - p1) (-p3 * (p2 - p1)) (some p3) = none) ∧
      (∀ (K : Type) [Field K] (a b c d : K), a * d - b * c ≠ 0 →
        mobiusP1 a b c d (some 0) = some 0 →
        mobiusP1 a b c d (some 1) = some 1 →
        mobiusP1 a b c d none = none →
        ∀ x : Option K, mobiusP1 a b c d x = x) ∧
      (∀ (K : Type) [Field K] (z : K), z ≠ 0 → z ≠ 1 →
        anhSigma (anhSigma z) = z ∧ anhTau (anhTau (anhTau z)) = z ∧
        anhTau (anhSigma z) = 1 / z ∧ anhSigma (anhTau z) = z / (z - 1)) ∧
      Function.Injective (anhOrbit (3 : ℚ))) ∧
    -- 3. Canonical Step-0 complexification from elliptic involutions J² = -I
    ((∀ a c : ℝ, 0 < c →
        (ellInv a c).trace = 0 ∧ (ellInv a c).det = 1 ∧ ellInv a c * ellInv a c = -1 ∧
        0 < (zPlus a c).im ∧ mobiusC (ellInv a c) (zPlus a c) = zPlus a c) ∧
      (∀ (a c : ℝ), 0 < c → ∀ g : Matrix (Fin 2) (Fin 2) ℝ, g.det = 1 →
        0 < (g * ellInv a c * g⁻¹) 1 0 ∧
        zOf (g * ellInv a c * g⁻¹) = mobiusC g (zPlus a c)) ∧
      (∀ (a c : ℝ), 0 < c → ∀ g : Matrix (Fin 2) (Fin 2) ℝ, g.det = -1 →
        (g * ellInv a c * g⁻¹) 1 0 < 0 ∧
        zOf (-(g * ellInv a c * g⁻¹)) = mobiusC g (star (zPlus a c))) ∧
      (∀ p q : ℝ, p ≠ q →
        (hypInv p q).trace = 0 ∧ (hypInv p q).det = -1 ∧ hypInv p q * hypInv p q = 1)) ∧
    -- 4. Antipodal ℝP²/Boy, glide-reflection Klein bottle, & 7 χ ≥ 0 worldsheets
    ((∀ z : ℂ, z ≠ 0 → antipodal (antipodal z) = z ∧ antipodal z ≠ z) ∧
      (∀ z : ℂ, glide (glide z) = z + 1) ∧
      (∀ (z : ℂ) (m : ℤ), glide z ≠ z + (m : ℂ)) ∧
      (∀ (z τ : ℂ), τ.im ≠ 0 →
        ((∃ m n : ℤ, glide (z + τ) - glide z = (m : ℂ) + (n : ℂ) * τ) ↔
          ∃ k : ℤ, 2 * τ.re = (k : ℝ))) ∧
      (¬ ∃ k : ℤ, 2 * ((1 / 3 : ℂ) + Complex.I).re = (k : ℝ)) ∧
      (Worldsheet.mobius.chi + Worldsheet.disk.chi = Worldsheet.rp2.chi ∧
        Worldsheet.mobius.chi + Worldsheet.mobius.chi = Worldsheet.klein.chi ∧
        2 * Worldsheet.rp2.chi = Worldsheet.sphere.chi ∧
        2 * Worldsheet.klein.chi = Worldsheet.torus.chi)) := by
  refine ⟨⟨cycle3_no_proper_2cover, fun n hn A B hcov =>
      (cycle_ge4_proper_2cover_disconnected hn A B hcov).2.2.1, fun n hn => by
        have h3 := cycle_ge3_good_3cover hn
        exact ⟨h3.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.1⟩⟩,
    ⟨fun K _ lam hlam => ⟨(pgl2_two_point_stabilizer lam hlam).2.1,
        (pgl2_two_point_stabilizer lam hlam).2.2.1⟩,
      fun K _ p1 p2 p3 h12 h13 h23 =>
        let h := pgl2_crossMap_sends_triple h12 h13 h23; ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩,
      fun K _ a b c d hdet h0 h1 hinf =>
        (pgl2_three_point_stabilizer_trivial hdet h0 h1 hinf).2.2.2.2,
      fun K _ z hz0 hz1 =>
        let h := anharmonic_s3_relations z hz0 hz1; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
      anhOrbit_witness_three_and_harmonic_two.1⟩,
    ⟨fun a c hc =>
        let h := ellInv_basic a c hc; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
      fun a c hc g hg => let h := ellInv_sl2_equivariance hc g hg; ⟨h.2.1, h.2.2⟩,
      fun a c hc g hg => let h := ellInv_gl2_orientation_reversal hc g hg; ⟨h.1, h.2.2⟩,
      fun p q hpq => let h := hypInv_contrast hpq; ⟨h.1, h.2.1, h.2.2.1⟩⟩,
    ⟨fun z hz => ⟨(antipodal_sphere_properties z hz).1, (antipodal_sphere_properties z hz).2.1⟩,
      glide_klein_properties.1, glide_klein_properties.2.1, glide_klein_properties.2.2.1,
      glide_klein_properties.2.2.2.1,
      ⟨worldsheets_seven_census_and_gluing.2.2.1.1, worldsheets_seven_census_and_gluing.2.2.1.2.1,
       worldsheets_seven_census_and_gluing.2.2.1.2.2.2.2.1,
       worldsheets_seven_census_and_gluing.2.2.1.2.2.2.2.2.1⟩⟩⟩

end UniversalRelativityCert.FoundingObject.ProjectiveComplexification
