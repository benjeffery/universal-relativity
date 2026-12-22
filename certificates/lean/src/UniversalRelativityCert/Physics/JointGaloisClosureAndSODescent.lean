import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

set_option autoImplicit false

/-!
# Joint Galois Closure Phase Ladder (`|Γᵣ| = 16 · 3ʳ`) and `so(p, 4)` Real-Form Descent

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization of the finite algebraic and
group-theoretic structure of the joint Galois closure phase ladder and its `so(p, 4)`
Killing-inertia descent:
1. **Four Orthogonal `Ω`-Negated `E₈` Torus Directions (`vDiag, v0, v1, v5`):**
   Using explicit `2×`-scaled `E₈` vectors (`rA`, `rC`, `col3`, and the normalized inner product
   `ipE8 u v = (1/4) * ∑ i, u i * v i`), defines `vDiag := rA - rC`, `v0 := x0 - y0`,
   `v1 := x1 - y1`, `v5 := x5 - y5`, and proves
   `ipE8 (torus4 a) (torus4 b) = if a = b then 4 else 0` across all `16` pairs,
   `W_col k vDiag = -vDiag`, `W_col j v_k = v_k` (`j ≠ k`), `W_col k v_k = -v_k`, and
   `Omega v_a = -v_a` for all four vectors, plus the dropped-`W₅` negative control.
2. **Exact Semidirect Product `Γᵣ = (Fin r → ZMod 3) ⋊ (Q₈ × C₂)` (`|Γᵣ| = 16 · 3ʳ`):**
   Constructs `Q8` (order `8`) and `U16 := Q8 × Bool` (order `16`, representing `Q₈ × C₂` with
   `Bool = true` encoding `Ω`), together with the multiplicative sign character
   `signAt : U16 → ℕ → ZMod 3` matching the Weyl action of `{W₀, W₁, W₅, Ω}` on
   `(vDiag, v5, v1, v0)`. Proves `GammaR r` is a genuine `Group` of cardinality `16 * 3 ^ r`
   (`16, 48, 144, 432, 1296` for `r = 0..4`), defines the involutive automorphism
   `tauR ⟨t, u⟩ := ⟨-t, u⟩` and central-twist involution `R_elt := ⟨0, omegaU⟩`, and proves
   `R_elt * R_elt = 1`, `R_elt * g * R_elt⁻¹ = tauR g` for all `g : GammaR r`, normal abelian
   exponent-`3` subgroup `Nr r` (`|Nr r| = 3 ^ r`, pointwise inverted by `tauR`), complement
   `Ur r` (`|Ur r| = 16`, pointwise fixed by `tauR`), `Nr r ⊓ Ur r = ⊥`, and full factorization
   `g = n * u`.
3. **Frame-Transport Dichotomy:**
   Proves for every `t₀ ∈ Nr r` that covariant transport `R' := t₀ * R_elt * t₀⁻¹` preserves
   `R' * R' = 1` and `R' * (t₀ * g * t₀⁻¹) * R'⁻¹ = t₀ * tauR g * t₀⁻¹`, whereas holding `R_elt`
   fixed yields `R_elt * (t₀ * g * t₀⁻¹) * R_elt⁻¹ = t₀⁻¹ * tauR g * t₀`, injecting the defect
   `t₀ ^ (-2 : ℤ) = t₀` and `R' * R_elt⁻¹ = t₀⁻¹`.
4. **Exact `so(p, 4)` Killing-Inertia and Dimension Descent Ledger:**
   Defines `soDim p q`, `soPos p q`, `soNeg p q`, proves `soPos p q + soNeg p q = soDim p q`
   for all `p, q : ℕ`, and certifies `r = 0`: `so(8, 4)` (`66`, `32, 34`, `|Γ₀| = 16`),
   `r = 1`: `so(7, 4)` (`55`, `28, 27`, `|Γ₁| = 48`), `r = 2`: `so(6, 4)` (`45`, `24, 21`,
   `|Γ₂| = 144`), `r = 3`: `so(5, 4)` (`36`, `20, 16`, `|Γ₃| = 432`, split `B₄`: `4+24+8 = 36`),
   `r = 4`: `so(4, 4)` (`28`, `16, 12`, `|Γ₄| = 1296`, split `D₄`: `4+24 = 28`), and
   `G₃ ∩ τ(G₃)`: `so(7, 6)` (`78`, `42, 36`, split `B₆`: `6+60+12 = 78`), explicitly distinct
   from `so(8, 5)` (`(40, 38)`).

**Intuition:** Simultaneous negation of all four orthogonal torus directions makes `Ω` realize
the Galois reversal `τ` on the full phase ladder `(ZMod 3)ʳ ⋊ (Q₈ × C₂)`. Transporting `Ω`
covariantly freezes the closure at order `48`, while holding `Ω` fixed injects the `3`-torsion
frame shift and steps down the `so(p, 4)` ladder from `so(8, 4)` to split `so(4, 4)`.

* **Scope:** Kernel proofs cover `2×`-scaled `E₈` vector geometry (`Fin 8 → ℚ`), the
  finite semidirect family `Γᵣ = (Fin r → ZMod 3) ⋊ (Q₈ × C₂)`, the abstract frame-transport
  dichotomy, and the `so(p, q)` Killing-inertia arithmetic.
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations. Selecting torus phases, covariant versus fixed frame
  transport, and physical readings of `so(p, 4)` require derivation from the founding datum.
-/

namespace UniversalRelativityCert.Physics.JointGaloisClosureAndSODescent

open scoped BigOperators

/-!
## Section 1: Four Orthogonal `Ω`-Negated `E₈` Torus Directions
-/

-- Normalized inner product on 2×-scaled E₈ vectors in Fin 8 → ℚ.
def ipE8 (u v : Fin 8 → ℚ) : ℚ := (1 / 4 : ℚ) * ∑ i : Fin 8, u i * v i

-- Diagonal reference roots rA and rC (2×-scaled E₈ coordinates).
def rA : Fin 8 → ℚ := ![-1, 1, -1, -1, -1, -1, -1, 1]
def rC : Fin 8 → ℚ := ![0, 0, 0, -2, 0, 0, 2, 0]

-- Three orthogonal exchange pairs summing to vDiag = rA - rC.
def col3 : Fin 3 → (Fin 8 → ℚ) × (Fin 8 → ℚ)
  | 0 => (![-2, 0, 0, 0, 0, 0, -2, 0], ![1, 1, -1, 1, -1, -1, -1, 1])
  | 1 => (![-1, -1, -1, 1, -1, -1, -1, 1], ![0, 2, 0, 0, 0, 0, -2, 0])
  | 2 => (![-1, 1, 1, 1, -1, -1, -1, 1], ![0, 0, -2, 0, 0, 0, -2, 0])

-- Four mutually orthogonal torus directions.
def vDiag : Fin 8 → ℚ := rA - rC
def v0 : Fin 8 → ℚ := (col3 0).1 - (col3 0).2
def v1 : Fin 8 → ℚ := (col3 1).1 - (col3 1).2
def v5 : Fin 8 → ℚ := (col3 2).1 - (col3 2).2

-- Torus frame indexed as (vDiag, v0, v1, v5).
def torus4 : Fin 4 → (Fin 8 → ℚ)
  | 0 => vDiag | 1 => v0 | 2 => v1 | 3 => v5

-- Torus frame ordered along the phase ladder as (vDiag, v5, v1, v0).
def ladder4 : Fin 4 → (Fin 8 → ℚ)
  | 0 => vDiag | 1 => v5 | 2 => v1 | 3 => v0

-- Weyl reflection across root r, pair reflection, column involutions, and their product Omega.
def reflVec (r v : Fin 8 → ℚ) : Fin 8 → ℚ := v - ipE8 r v • r
def pairRefl (p : (Fin 8 → ℚ) × (Fin 8 → ℚ)) (v : Fin 8 → ℚ) : Fin 8 → ℚ :=
  reflVec p.2 (reflVec p.1 v)
def W_col (k : Fin 3) (v : Fin 8 → ℚ) : Fin 8 → ℚ := pairRefl (col3 k) v
def Omega (v : Fin 8 → ℚ) : Fin 8 → ℚ := W_col 2 (W_col 1 (W_col 0 v))

private lemma ipE8_symm (u v : Fin 8 → ℚ) : ipE8 u v = ipE8 v u := by
  simp only [ipE8, Fin.sum_univ_eight]; ring

private lemma ipE8_add_right (u v w : Fin 8 → ℚ) : ipE8 u (v + w) = ipE8 u v + ipE8 u w := by
  simp only [ipE8, Pi.add_apply, Fin.sum_univ_eight]; ring

private lemma ipE8_sub_right (u v w : Fin 8 → ℚ) : ipE8 u (v - w) = ipE8 u v - ipE8 u w := by
  simp only [ipE8, Pi.sub_apply, Fin.sum_univ_eight]; ring

private lemma ipE8_smul_right (c : ℚ) (u v : Fin 8 → ℚ) : ipE8 u (c • v) = c * ipE8 u v := by
  simp only [ipE8, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_eight]; ring

private lemma pairRefl_eq (p : (Fin 8 → ℚ) × (Fin 8 → ℚ)) (hxy : ipE8 p.1 p.2 = 0)
    (v : Fin 8 → ℚ) : pairRefl p v = v - ipE8 p.1 v • p.1 - ipE8 p.2 v • p.2 := by
  unfold pairRefl reflVec
  rw [ipE8_sub_right, ipE8_smul_right, ipE8_symm p.2 p.1, hxy]
  funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma pairRefl_neg_sum (p : (Fin 8 → ℚ) × (Fin 8 → ℚ))
    (hx : ipE8 p.1 p.1 = 2) (hy : ipE8 p.2 p.2 = 2) (hxy : ipE8 p.1 p.2 = 0) :
    pairRefl p (p.1 + p.2) = -(p.1 + p.2) := by
  rw [pairRefl_eq p hxy, ipE8_add_right, ipE8_add_right, hx, hy, hxy, ipE8_symm p.2 p.1, hxy]
  funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma pairRefl_neg_diff (p : (Fin 8 → ℚ) × (Fin 8 → ℚ))
    (hx : ipE8 p.1 p.1 = 2) (hy : ipE8 p.2 p.2 = 2) (hxy : ipE8 p.1 p.2 = 0) :
    pairRefl p (p.1 - p.2) = -(p.1 - p.2) := by
  rw [pairRefl_eq p hxy, ipE8_sub_right, ipE8_sub_right, hx, hy, hxy, ipE8_symm p.2 p.1, hxy]
  funext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma pairRefl_fix_diff (p q : (Fin 8 → ℚ) × (Fin 8 → ℚ))
    (hxy : ipE8 p.1 p.2 = 0)
    (h11 : ipE8 p.1 q.1 = 1) (h12 : ipE8 p.1 q.2 = 1)
    (h21 : ipE8 p.2 q.1 = 1) (h22 : ipE8 p.2 q.2 = 1) :
    pairRefl p (q.1 - q.2) = q.1 - q.2 := by
  rw [pairRefl_eq p hxy, ipE8_sub_right, ipE8_sub_right, h11, h12, h21, h22]
  funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma col3_data (k : Fin 3) :
    ipE8 (col3 k).1 (col3 k).1 = 2 ∧ ipE8 (col3 k).2 (col3 k).2 = 2 ∧
    ipE8 (col3 k).1 (col3 k).2 = 0 ∧ (col3 k).1 + (col3 k).2 = vDiag := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases k <;> simp [ipE8, Fin.sum_univ_eight, col3] <;> norm_num
  · fin_cases k <;> simp [ipE8, Fin.sum_univ_eight, col3] <;> norm_num
  · fin_cases k <;> simp [ipE8, Fin.sum_univ_eight, col3]
  · funext i; fin_cases k <;> fin_cases i <;> simp [col3, vDiag, rA, rC] <;> norm_num

private lemma col3_cross (i j : Fin 3) (hij : i ≠ j) :
    ipE8 (col3 i).1 (col3 j).1 = 1 ∧ ipE8 (col3 i).1 (col3 j).2 = 1 ∧
    ipE8 (col3 i).2 (col3 j).1 = 1 ∧ ipE8 (col3 i).2 (col3 j).2 = 1 := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals simp [ipE8, Fin.sum_univ_eight, col3]; norm_num

private lemma W_col_neg (k : Fin 3) (v : Fin 8 → ℚ) : W_col k (-v) = -(W_col k v) := by
  unfold W_col
  rw [pairRefl_eq (col3 k) (col3_data k).2.2.1, pairRefl_eq (col3 k) (col3_data k).2.2.1]
  have hn : ∀ r, ipE8 r (-v) = -ipE8 r v := fun r => by
    simp only [ipE8, Pi.neg_apply, Fin.sum_univ_eight]; ring
  rw [hn, hn]
  funext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/--
**Proved:** The four `E₈` torus directions `(vDiag, v0, v1, v5)` satisfy
`ipE8 (torus4 a) (torus4 b) = if a = b then 4 else 0` across all `16` pairs,
`W_col k vDiag = -vDiag`, `W_col k (torus4 ⟨j + 1, _⟩) = if j = k then -v else v`,
and `Omega (torus4 a) = -torus4 a` for all `a : Fin 4`.

**Intuition:** The diagonal difference `rA - rC` and the three exchange-pair differences span a
mutually orthogonal `4`-frame on which each exchange flips itself and `vDiag` while fixing the
other two directions, so their triple product `Ω` acts as `-id` on the entire `4`-frame.
-/
@[unconditional]
theorem four_torus_directions_orthogonal_and_omega_neg :
    (∀ a b : Fin 4, ipE8 (torus4 a) (torus4 b) = if a = b then 4 else 0) ∧
    (∀ k : Fin 3, W_col k vDiag = -vDiag) ∧
    (∀ k j : Fin 3,
      W_col k (torus4 ⟨j.val + 1, by omega⟩) =
        if j = k then -(torus4 ⟨j.val + 1, by omega⟩) else torus4 ⟨j.val + 1, by omega⟩) ∧
    (∀ a : Fin 4, Omega (torus4 a) = -(torus4 a)) := by
  have horth : ∀ a b : Fin 4, ipE8 (torus4 a) (torus4 b) = if a = b then 4 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [torus4, vDiag, v0, v1, v5, rA, rC, col3, ipE8, Fin.sum_univ_eight] <;>
      norm_num
  have hW_diag : ∀ k : Fin 3, W_col k vDiag = -vDiag := fun k => by
    obtain ⟨hx, hy, hxy, hsum⟩ := col3_data k
    unfold W_col; rw [← hsum]; exact pairRefl_neg_sum (col3 k) hx hy hxy
  have hW_ex : ∀ k j : Fin 3,
      W_col k (torus4 ⟨j.val + 1, by omega⟩) =
        if j = k then -(torus4 ⟨j.val + 1, by omega⟩) else torus4 ⟨j.val + 1, by omega⟩ := by
    intro k j
    have hv : torus4 ⟨j.val + 1, by omega⟩ = (col3 j).1 - (col3 j).2 := by
      fin_cases j <;> rfl
    rw [hv]
    by_cases hjk : j = k
    · subst hjk; simp only [ite_true]
      obtain ⟨hx, hy, hxy, _⟩ := col3_data j
      exact pairRefl_neg_diff (col3 j) hx hy hxy
    · simp only [hjk, ite_false]
      obtain ⟨h11, h12, h21, h22⟩ := col3_cross k j (Ne.symm hjk)
      exact pairRefl_fix_diff (col3 k) (col3 j) (col3_data k).2.2.1 h11 h12 h21 h22
  have hOmega : ∀ a : Fin 4, Omega (torus4 a) = -(torus4 a) := by
    intro a; unfold Omega
    fin_cases a
    · change W_col 2 (W_col 1 (W_col 0 vDiag)) = -vDiag
      rw [hW_diag 0, W_col_neg 1, hW_diag 1, neg_neg, hW_diag 2]
    · show W_col 2 (W_col 1 (W_col 0 (torus4 ⟨1, by omega⟩))) = -(torus4 ⟨1, by omega⟩)
      rw [show W_col 0 (torus4 ⟨1, by omega⟩) = -(torus4 ⟨1, by omega⟩) by simpa using hW_ex 0 0,
        W_col_neg 1,
        show W_col 1 (torus4 ⟨1, by omega⟩) = torus4 ⟨1, by omega⟩ by simpa using hW_ex 1 0,
        W_col_neg 2,
        show W_col 2 (torus4 ⟨1, by omega⟩) = torus4 ⟨1, by omega⟩ by simpa using hW_ex 2 0]
    · show W_col 2 (W_col 1 (W_col 0 (torus4 ⟨2, by omega⟩))) = -(torus4 ⟨2, by omega⟩)
      rw [show W_col 0 (torus4 ⟨2, by omega⟩) = torus4 ⟨2, by omega⟩ by simpa using hW_ex 0 1,
        show W_col 1 (torus4 ⟨2, by omega⟩) = -(torus4 ⟨2, by omega⟩) by simpa using hW_ex 1 1,
        W_col_neg 2,
        show W_col 2 (torus4 ⟨2, by omega⟩) = torus4 ⟨2, by omega⟩ by simpa using hW_ex 2 1]
    · show W_col 2 (W_col 1 (W_col 0 (torus4 ⟨3, by omega⟩))) = -(torus4 ⟨3, by omega⟩)
      rw [show W_col 0 (torus4 ⟨3, by omega⟩) = torus4 ⟨3, by omega⟩ by simpa using hW_ex 0 2,
        show W_col 1 (torus4 ⟨3, by omega⟩) = torus4 ⟨3, by omega⟩ by simpa using hW_ex 1 2,
        show W_col 2 (torus4 ⟨3, by omega⟩) = -(torus4 ⟨3, by omega⟩) by simpa using hW_ex 2 2]
  exact ⟨horth, hW_diag, hW_ex, hOmega⟩

/--
**Proved:** Negative control: dropping `W_col 2` (`W₅`) gives `W_col 1 (W_col 0 v)` which fixes
both `vDiag` and `v5` instead of negating them.

**Intuition:** All three colour-preserving exchange involutions are required for simultaneous
negation of the four orthogonal torus directions.
-/
@[unconditional]
theorem dropped_W5_fails_negation :
    W_col 1 (W_col 0 vDiag) = vDiag ∧
    W_col 1 (W_col 0 v5) = v5 ∧
    W_col 1 (W_col 0 vDiag) ≠ -vDiag ∧
    W_col 1 (W_col 0 v5) ≠ -v5 := by
  have h := four_torus_directions_orthogonal_and_omega_neg
  have hd : W_col 1 (W_col 0 vDiag) = vDiag := by
    rw [h.2.1 0, W_col_neg 1, h.2.1 1, neg_neg]
  have h5 : W_col 1 (W_col 0 v5) = v5 := by
    change W_col 1 (W_col 0 (torus4 ⟨3, by omega⟩)) = torus4 ⟨3, by omega⟩
    rw [show W_col 0 (torus4 ⟨3, by omega⟩) = torus4 ⟨3, by omega⟩ by simpa using h.2.2.1 0 2,
      show W_col 1 (torus4 ⟨3, by omega⟩) = torus4 ⟨3, by omega⟩ by simpa using h.2.2.1 1 2]
  refine ⟨hd, h5, ?_, ?_⟩
  · rw [hd]; intro heq
    have hc := congr_fun heq 0; simp [vDiag, rA, rC] at hc
    norm_num at hc
  · rw [h5]; intro heq
    have hc := congr_fun heq 0; simp [v5, col3] at hc
    norm_num at hc

/-!
## Section 2: Exact Semidirect Product `Γᵣ = (Fin r → ZMod 3) ⋊ (Q₈ × C₂)`
-/

-- Quaternion group Q₈ = {±1, ±i, ±j, ±k} encoded as (neg : Bool, unit : Fin 4).
@[ext]
structure Q8 where
  neg : Bool
  unit : Fin 4
  deriving DecidableEq, Repr

instance : Fintype Q8 where
  elems := Finset.univ.map ⟨fun p : Bool × Fin 4 => ⟨p.1, p.2⟩,
    fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
  complete x := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨(x.neg, x.unit), rfl⟩

private def q8MulUnit (a b : Fin 4) : Bool × Fin 4 :=
  match a.val, b.val with
  | 0, _ => (false, b)
  | _, 0 => (false, a)
  | 1, 1 => (true, 0) | 2, 2 => (true, 0) | 3, 3 => (true, 0)
  | 1, 2 => (false, 3) | 2, 1 => (true, 3)
  | 2, 3 => (false, 1) | 3, 2 => (true, 1)
  | 3, 1 => (false, 2) | 1, 3 => (true, 2)
  | _, _ => (false, 0)

instance : Group Q8 where
  one := ⟨false, 0⟩
  mul a b :=
    let p := q8MulUnit a.unit b.unit
    ⟨xor (xor a.neg b.neg) p.1, p.2⟩
  inv a := if a.unit = 0 then a else ⟨!a.neg, a.unit⟩
  mul_assoc a b c := by
    obtain ⟨an, au⟩ := a; obtain ⟨bn, bu⟩ := b; obtain ⟨cn, cu⟩ := c
    cases an <;> cases bn <;> cases cn <;> fin_cases au <;> fin_cases bu <;> fin_cases cu <;> rfl
  one_mul a := by obtain ⟨an, au⟩ := a; cases an <;> fin_cases au <;> rfl
  mul_one a := by obtain ⟨an, au⟩ := a; cases an <;> fin_cases au <;> rfl
  inv_mul_cancel a := by obtain ⟨an, au⟩ := a; cases an <;> fin_cases au <;> rfl

-- Order-16 complement group U₁₆ := Q₈ × C₂ (omegaBit = true encodes central Ω).
@[ext]
structure U16 where
  q : Q8
  omegaBit : Bool
  deriving DecidableEq, Repr

instance : Fintype U16 where
  elems := Finset.univ.map ⟨fun p : Q8 × Bool => ⟨p.1, p.2⟩,
    fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
  complete x := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨(x.q, x.omegaBit), rfl⟩

instance : Group U16 where
  one := ⟨1, false⟩
  mul a b := ⟨a.q * b.q, xor a.omegaBit b.omegaBit⟩
  inv a := ⟨a.q⁻¹, a.omegaBit⟩
  mul_assoc a b c := U16.ext (mul_assoc a.q b.q c.q)
    (by obtain ⟨_, ab⟩ := a; obtain ⟨_, bb⟩ := b; obtain ⟨_, cb⟩ := c
        cases ab <;> cases bb <;> cases cb <;> rfl)
  one_mul a := U16.ext (one_mul a.q) (by obtain ⟨_, ab⟩ := a; cases ab <;> rfl)
  mul_one a := U16.ext (mul_one a.q) (by obtain ⟨_, ab⟩ := a; cases ab <;> rfl)
  inv_mul_cancel a := U16.ext (inv_mul_cancel a.q) (by obtain ⟨_, ab⟩ := a; cases ab <;> rfl)

-- Multiplicative sign characters of Q₈, C₂, and U₁₆ valued in ZMod 3.
def qSign (q : Q8) (k : ℕ) : ZMod 3 :=
  match k with
  | 1 => if q.unit = 2 ∨ q.unit = 3 then -1 else 1
  | 2 => if q.unit = 1 ∨ q.unit = 3 then -1 else 1
  | 3 => if q.unit = 1 ∨ q.unit = 2 then -1 else 1
  | _ => 1
def bSign (b : Bool) : ZMod 3 := if b then -1 else 1
def signAt (u : U16) (k : ℕ) : ZMod 3 := qSign u.q k * bSign u.omegaBit

-- Distinguished elements of U₁₆ matching W₀, W₁, W₅, and Ω.
def w0U : U16 := ⟨⟨false, 3⟩, true⟩
def w1U : U16 := ⟨⟨false, 2⟩, true⟩
def w5U : U16 := ⟨⟨false, 1⟩, true⟩
def omegaU : U16 := ⟨1, true⟩

private lemma qSign_mul (a b : Q8) (k : ℕ) : qSign (a * b) k = qSign a k * qSign b k := by
  have hf : ∀ (x y : Fin 4) (m : Fin 4),
      qSign ⟨false, (q8MulUnit x y).2⟩ m.val = qSign ⟨false, x⟩ m.val * qSign ⟨false, y⟩ m.val := by
    decide
  by_cases hk : k < 4
  · exact hf a.unit b.unit ⟨k, hk⟩
  · match k with
    | 0 | 1 | 2 | 3 => omega
    | n + 4 => simp [qSign]

private lemma bSign_xor (x y : Bool) : bSign (xor x y) = bSign x * bSign y := by
  cases x <;> cases y <;> decide

private lemma signAt_mul (u v : U16) (k : ℕ) : signAt (u * v) k = signAt u k * signAt v k := by
  change qSign (u.q * v.q) k * bSign (xor u.omegaBit v.omegaBit) =
    (qSign u.q k * bSign u.omegaBit) * (qSign v.q k * bSign v.omegaBit)
  rw [qSign_mul, bSign_xor]; ring

private lemma signAt_one (k : ℕ) : signAt 1 k = 1 := by
  have hq : qSign 1 k = 1 := by
    match k with
    | 0 | 1 | 2 | 3 => decide
    | n + 4 => rfl
  change qSign 1 k * bSign false = 1
  rw [hq]; decide

private lemma signAt_omegaU (k : ℕ) : signAt omegaU k = -1 := by
  have hq : qSign 1 k = 1 := by
    match k with
    | 0 | 1 | 2 | 3 => decide
    | n + 4 => rfl
  change qSign 1 k * bSign true = -1
  rw [hq]; decide

private lemma omegaU_mul_self : omegaU * omegaU = 1 := by decide

private lemma omegaU_comm (u : U16) : omegaU * u = u * omegaU := by
  obtain ⟨uq, ub⟩ := u
  exact U16.ext (by change 1 * uq = uq * 1; simp) (by cases ub <;> rfl)

/--
**Proved:** `signAt` is multiplicative in `U16` across all `k : Fin 4`, satisfies
`w0U * w1U * w5U = omegaU` and `w0U² = w1U² = w5U² = (-1, false)`, and matches the action of
`W_col 0, W_col 1, W_col 2, Omega` on all four `E₈` vectors `(vDiag, v5, v1, v0)` verbatim.

**Intuition:** Connects the abstract sign representation of `U₁₆ = Q₈ × C₂` directly to the
concrete `2×`-scaled `E₈` double reflections of Section 1.
-/
@[unconditional]
theorem signAt_matches_E8_W_and_Omega :
    (∀ u v : U16, ∀ k : Fin 4, signAt (u * v) k.val = signAt u k.val * signAt v k.val) ∧
    (w0U * w1U * w5U = omegaU) ∧
    (w0U * w0U = ⟨⟨true, 0⟩, false⟩ ∧ w1U * w1U = ⟨⟨true, 0⟩, false⟩ ∧
      w5U * w5U = ⟨⟨true, 0⟩, false⟩) ∧
    (∀ k : Fin 4, W_col 0 (ladder4 k) = (if signAt w0U k.val = 1 then (1 : ℚ) else -1) • ladder4 k) ∧
    (∀ k : Fin 4, W_col 1 (ladder4 k) = (if signAt w1U k.val = 1 then (1 : ℚ) else -1) • ladder4 k) ∧
    (∀ k : Fin 4, W_col 2 (ladder4 k) = (if signAt w5U k.val = 1 then (1 : ℚ) else -1) • ladder4 k) ∧
    (∀ k : Fin 4, Omega (ladder4 k) = (if signAt omegaU k.val = 1 then (1 : ℚ) else -1) • ladder4 k) := by
  have h := four_torus_directions_orthogonal_and_omega_neg
  have hne : (-1 : ZMod 3) ≠ 1 := by decide
  have h0 : ∀ k : Fin 4,
      W_col 0 (ladder4 k) = (if signAt w0U k.val = 1 then (1 : ℚ) else -1) • ladder4 k := fun k => by
    fin_cases k
    · rw [show signAt w0U 0 = -1 by decide]; simp [ladder4, hne, h.2.1 0]
    · rw [show signAt w0U 1 = 1 by decide]; simpa [ladder4, torus4, v5] using h.2.2.1 0 2
    · rw [show signAt w0U 2 = 1 by decide]; simpa [ladder4, torus4, v1] using h.2.2.1 0 1
    · rw [show signAt w0U 3 = -1 by decide]; simpa [ladder4, torus4, v0, hne] using h.2.2.1 0 0
  have h1 : ∀ k : Fin 4,
      W_col 1 (ladder4 k) = (if signAt w1U k.val = 1 then (1 : ℚ) else -1) • ladder4 k := fun k => by
    fin_cases k
    · rw [show signAt w1U 0 = -1 by decide]; simp [ladder4, hne, h.2.1 1]
    · rw [show signAt w1U 1 = 1 by decide]; simpa [ladder4, torus4, v5] using h.2.2.1 1 2
    · rw [show signAt w1U 2 = -1 by decide]; simpa [ladder4, torus4, v1, hne] using h.2.2.1 1 1
    · rw [show signAt w1U 3 = 1 by decide]; simpa [ladder4, torus4, v0] using h.2.2.1 1 0
  have h2 : ∀ k : Fin 4,
      W_col 2 (ladder4 k) = (if signAt w5U k.val = 1 then (1 : ℚ) else -1) • ladder4 k := fun k => by
    fin_cases k
    · rw [show signAt w5U 0 = -1 by decide]; simp [ladder4, hne, h.2.1 2]
    · rw [show signAt w5U 1 = -1 by decide]; simpa [ladder4, torus4, v5, hne] using h.2.2.1 2 2
    · rw [show signAt w5U 2 = 1 by decide]; simpa [ladder4, torus4, v1] using h.2.2.1 2 1
    · rw [show signAt w5U 3 = 1 by decide]; simpa [ladder4, torus4, v0] using h.2.2.1 2 0
  have hOm : ∀ k : Fin 4,
      Omega (ladder4 k) = (if signAt omegaU k.val = 1 then (1 : ℚ) else -1) • ladder4 k := fun k => by
    fin_cases k
    · rw [show signAt omegaU 0 = -1 by decide]; simpa [ladder4, torus4, hne] using h.2.2.2 0
    · rw [show signAt omegaU 1 = -1 by decide]; simpa [ladder4, torus4, v5, hne] using h.2.2.2 3
    · rw [show signAt omegaU 2 = -1 by decide]; simpa [ladder4, torus4, v1, hne] using h.2.2.2 2
    · rw [show signAt omegaU 3 = -1 by decide]; simpa [ladder4, torus4, v0, hne] using h.2.2.2 1
  exact ⟨fun u v k => signAt_mul u v k.val, by decide, by decide, h0, h1, h2, hOm⟩

-- Componentwise semidirect action of U₁₆ on Fin r → ZMod 3.
def actR {r : ℕ} (u : U16) (t : Fin r → ZMod 3) : Fin r → ZMod 3 :=
  fun i => signAt u i.val * t i

private lemma actR_one {r : ℕ} (t : Fin r → ZMod 3) : actR 1 t = t := by
  funext i; simp [actR, signAt_one]
private lemma actR_mul {r : ℕ} (u v : U16) (t : Fin r → ZMod 3) :
    actR (u * v) t = actR u (actR v t) := by
  funext i; simp only [actR, signAt_mul]; ring
private lemma actR_add {r : ℕ} (u : U16) (t₁ t₂ : Fin r → ZMod 3) :
    actR u (t₁ + t₂) = actR u t₁ + actR u t₂ := by
  funext i; simp only [actR, Pi.add_apply]; ring
private lemma actR_neg {r : ℕ} (u : U16) (t : Fin r → ZMod 3) :
    actR u (-t) = -(actR u t) := by
  funext i; simp only [actR, Pi.neg_apply]; ring
private lemma actR_zero {r : ℕ} (u : U16) : actR u (0 : Fin r → ZMod 3) = 0 := by
  funext i; simp [actR]
private lemma actR_omegaU {r : ℕ} (t : Fin r → ZMod 3) : actR omegaU t = -t := by
  funext i; simp [actR, signAt_omegaU]

-- Exact semidirect product group Γᵣ = (Fin r → ZMod 3) ⋊ (Q₈ × C₂) of order 16 · 3ʳ.
@[ext]
structure GammaR (r : ℕ) where
  t : Fin r → ZMod 3
  u : U16
  deriving DecidableEq

instance (r : ℕ) : Fintype (GammaR r) where
  elems := Finset.univ.map ⟨fun p : (Fin r → ZMod 3) × U16 => ⟨p.1, p.2⟩,
    fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
  complete x := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨(x.t, x.u), rfl⟩

instance (r : ℕ) : Group (GammaR r) where
  one := ⟨0, 1⟩
  mul g h := ⟨g.t + actR g.u h.t, g.u * h.u⟩
  inv g := ⟨actR g.u⁻¹ (-g.t), g.u⁻¹⟩
  mul_assoc a b c := GammaR.ext
    (by change (a.t + actR a.u b.t) + actR (a.u * b.u) c.t = a.t + actR a.u (b.t + actR b.u c.t)
        rw [actR_mul, actR_add, add_assoc])
    (mul_assoc a.u b.u c.u)
  one_mul a := GammaR.ext
    (by change (0 : Fin r → ZMod 3) + actR 1 a.t = a.t; rw [zero_add, actR_one])
    (one_mul a.u)
  mul_one a := GammaR.ext
    (by change a.t + actR a.u 0 = a.t; rw [actR_zero, add_zero])
    (mul_one a.u)
  inv_mul_cancel a := GammaR.ext
    (by change actR a.u⁻¹ (-a.t) + actR a.u⁻¹ a.t = 0
        rw [← actR_add, neg_add_cancel, actR_zero])
    (inv_mul_cancel a.u)

-- Reversal involution, central-twist element, normal 3-torsion subgroup, and complement subgroup.
def tauR {r : ℕ} (g : GammaR r) : GammaR r := ⟨-g.t, g.u⟩
def R_elt {r : ℕ} : GammaR r := ⟨0, omegaU⟩
def Nr (r : ℕ) : Subgroup (GammaR r) where
  carrier := {g | g.u = 1}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change a.u * b.u = 1; rw [ha, hb, one_mul]
  inv_mem' {a} ha := by change a.u⁻¹ = 1; rw [ha, inv_one]
def Ur (r : ℕ) : Subgroup (GammaR r) where
  carrier := {g | g.t = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change a.t + actR a.u b.t = 0; rw [ha, hb, actR_zero, add_zero]
  inv_mem' {a} ha := by change actR a.u⁻¹ (-a.t) = 0; rw [ha, neg_zero, actR_zero]

instance (r : ℕ) : Fintype (Nr r) :=
  Fintype.ofEquiv (Fin r → ZMod 3)
    { toFun := fun t => ⟨⟨t, 1⟩, rfl⟩
      invFun := fun g => g.1.t
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨t, u⟩, hu⟩ => Subtype.ext (GammaR.ext rfl (by exact hu.symm)) }

instance (r : ℕ) : Fintype (Ur r) :=
  Fintype.ofEquiv U16
    { toFun := fun u => ⟨⟨0, u⟩, rfl⟩
      invFun := fun g => g.1.u
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨t, u⟩, ht⟩ => Subtype.ext (GammaR.ext (by exact ht.symm) rfl) }

/--
**Proved:** Exact cardinality `Fintype.card (GammaR r) = 16 * 3 ^ r` for every `r : ℕ`,
specializing to `16, 48, 144, 432, 1296` for `r = 0, 1, 2, 3, 4`.

**Intuition:** Counts the semidirect product `(ZMod 3)ʳ ⋊ (Q₈ × C₂)` along the `3, 9, 27, 81`
Galois-closure ladder.
-/
@[unconditional]
theorem card_GammaR (r : ℕ) :
    Fintype.card (GammaR r) = 16 * 3 ^ r ∧
    Fintype.card (GammaR 0) = 16 ∧
    Fintype.card (GammaR 1) = 48 ∧
    Fintype.card (GammaR 2) = 144 ∧
    Fintype.card (GammaR 3) = 432 ∧
    Fintype.card (GammaR 4) = 1296 := by
  have hgen : ∀ n : ℕ, Fintype.card (GammaR n) = 16 * 3 ^ n := fun n => by
    have e : GammaR n ≃ (Fin n → ZMod 3) × U16 :=
      { toFun := fun g => (g.t, g.u)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hU : Fintype.card U16 = 16 := by decide
    rw [hU, mul_comm]
  exact ⟨hgen r,
    by rw [hgen 0]; norm_num, by rw [hgen 1]; norm_num,
    by rw [hgen 2]; norm_num, by rw [hgen 3]; norm_num, by rw [hgen 4]; norm_num⟩

/--
**Proved:** `tauR` is an involutive group automorphism of `GammaR r`, `R_elt` is an involution in
`GammaR r`, and `R_elt * g * R_elt⁻¹ = tauR g` holds for every `g : GammaR r`.

**Intuition:** Because `Ω` is central in `Q₈ × C₂` and negates every torus direction simultaneously,
conjugating by `R_elt` realizes the Galois reversal `τ` identically on all of `Γᵣ`.
-/
@[unconditional]
theorem tauR_aut_and_R_elt_conj (r : ℕ) :
    (∀ g h : GammaR r, tauR (g * h) = tauR g * tauR h) ∧
    (∀ g : GammaR r, tauR (tauR g) = g) ∧
    ((R_elt : GammaR r) * R_elt = 1) ∧
    (∀ g : GammaR r, (R_elt : GammaR r) * g * R_elt⁻¹ = tauR g) := by
  have hRsq : (R_elt : GammaR r) * R_elt = 1 := GammaR.ext
    (by change (0 : Fin r → ZMod 3) + actR omegaU 0 = 0; rw [actR_zero, add_zero])
    omegaU_mul_self
  have hRinv : (R_elt : GammaR r)⁻¹ = R_elt := by
    have : (R_elt : GammaR r)⁻¹ * (R_elt * R_elt) = R_elt⁻¹ := by rw [hRsq, mul_one]
    simpa [mul_assoc] using this.symm
  refine ⟨fun g h => GammaR.ext
      (by change -(g.t + actR g.u h.t) = -g.t + actR g.u (-h.t); rw [neg_add, actR_neg]) rfl,
    fun g => GammaR.ext (neg_neg g.t) rfl, hRsq, ?_⟩
  intro g; rw [hRinv]
  exact GammaR.ext
    (by change ((0 : Fin r → ZMod 3) + actR omegaU g.t) + actR (omegaU * g.u) 0 = -g.t
        rw [zero_add, actR_omegaU, actR_zero, add_zero])
    (by change omegaU * g.u * omegaU = g.u
        rw [omegaU_comm g.u, mul_assoc, omegaU_mul_self, mul_one])

/--
**Proved:** Exact semidirect structure of `GammaR r`: `Nr r` is normal, abelian, exponent `3`,
cardinality `3 ^ r`, and pointwise inverted by `tauR`; `Ur r` has cardinality `16` and is pointwise
fixed by `tauR`; `Nr r ⊓ Ur r = ⊥`; and every `g : GammaR r` factors as `n * u` (`n ∈ Nr r`,
`u ∈ Ur r`).

**Intuition:** Splits each joint Galois closure uniquely into its `3`-torsion phase lattice
`Nᵣ ≅ (ZMod 3)ʳ` and its `τ`-fixed order-`16` exchange frame `Uᵣ ≅ Q₈ × C₂`.
-/
@[unconditional]
theorem semidirect_Nr_Ur_structure (r : ℕ) :
    (∀ h g : GammaR r, g ∈ Nr r → h * g * h⁻¹ ∈ Nr r) ∧
    (∀ a b : GammaR r, a ∈ Nr r → b ∈ Nr r → a * b = b * a) ∧
    (∀ g : GammaR r, g ∈ Nr r → g ^ 3 = 1) ∧
    (∀ g : GammaR r, g ∈ Nr r → tauR g = g⁻¹) ∧
    Fintype.card (Nr r) = 3 ^ r ∧
    (∀ g : GammaR r, g ∈ Ur r → tauR g = g) ∧
    Fintype.card (Ur r) = 16 ∧
    (Nr r ⊓ Ur r = ⊥) ∧
    (∀ g : GammaR r, ∃ n u : GammaR r, n ∈ Nr r ∧ u ∈ Ur r ∧ g = n * u) := by
  have hnorm : ∀ h g : GammaR r, g ∈ Nr r → h * g * h⁻¹ ∈ Nr r := fun h g hg => by
    change h.u * g.u * h.u⁻¹ = 1; rw [show g.u = 1 from hg, mul_one, mul_inv_cancel]
  have hab : ∀ a b : GammaR r, a ∈ Nr r → b ∈ Nr r → a * b = b * a := fun a b ha hb =>
    GammaR.ext
      (by change a.t + actR a.u b.t = b.t + actR b.u a.t
          rw [show a.u = 1 from ha, show b.u = 1 from hb, actR_one, actR_one, add_comm])
      (by change a.u * b.u = b.u * a.u; rw [show a.u = 1 from ha, show b.u = 1 from hb])
  have hexp : ∀ g : GammaR r, g ∈ Nr r → g ^ 3 = 1 := fun g hg => by
    have hgu : g.u = 1 := hg
    rw [pow_succ, pow_succ, pow_one]
    exact GammaR.ext
      (by change (g.t + actR g.u g.t) + actR (g.u * g.u) g.t = 0
          rw [hgu, one_mul, actR_one]
          funext i
          have h3 : (3 : ZMod 3) = 0 := by decide
          calc g.t i + g.t i + g.t i = (3 : ZMod 3) * g.t i := by ring
            _ = 0 := by rw [h3, zero_mul])
      (by change g.u * g.u * g.u = 1; rw [hgu, one_mul, one_mul])
  have htauN : ∀ g : GammaR r, g ∈ Nr r → tauR g = g⁻¹ := fun g hg =>
    GammaR.ext
      (by change -g.t = actR g.u⁻¹ (-g.t); rw [show g.u = 1 from hg, inv_one, actR_one])
      (by change g.u = g.u⁻¹; rw [show g.u = 1 from hg, inv_one])
  have hcardN : Fintype.card (Nr r) = 3 ^ r := by
    have e : Nr r ≃ (Fin r → ZMod 3) :=
      { toFun := fun g => g.1.t
        invFun := fun t => ⟨⟨t, 1⟩, rfl⟩
        left_inv := fun ⟨⟨t, u⟩, hu⟩ => Subtype.ext (GammaR.ext rfl hu.symm)
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have htauU : ∀ g : GammaR r, g ∈ Ur r → tauR g = g := fun g hg =>
    GammaR.ext (by change -g.t = g.t; rw [show g.t = 0 from hg, neg_zero]) rfl
  have hcardU : Fintype.card (Ur r) = 16 := by
    have e : Ur r ≃ U16 :=
      { toFun := fun g => g.1.u
        invFun := fun u => ⟨⟨0, u⟩, rfl⟩
        left_inv := fun ⟨⟨t, u⟩, ht⟩ => Subtype.ext (GammaR.ext ht.symm rfl)
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]; decide
  have hinter : Nr r ⊓ Ur r = ⊥ := by
    ext g; simp only [Subgroup.mem_inf, Subgroup.mem_bot]
    exact ⟨fun ⟨hu, ht⟩ => GammaR.ext ht hu, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
  have hfac : ∀ g : GammaR r, ∃ n u : GammaR r, n ∈ Nr r ∧ u ∈ Ur r ∧ g = n * u := fun g =>
    ⟨⟨g.t, 1⟩, ⟨0, g.u⟩, rfl, rfl, GammaR.ext
      (by change g.t = g.t + actR 1 0; rw [actR_zero, add_zero])
      (by change g.u = 1 * g.u; rw [one_mul])⟩
  exact ⟨hnorm, hab, hexp, htauN, hcardN, htauU, hcardU, hinter, hfac⟩

/-!
## Section 3: Frame-Transport Dichotomy
-/

/--
**Proved:** For any `t₀ ∈ Nr r`, writing `φ g := t₀ * g * t₀⁻¹` and `R' := t₀ * R_elt * t₀⁻¹`:
covariant transport preserves `R' * R' = 1` and `R' * φ g * R'⁻¹ = φ (tauR g)` for every
`g : GammaR r`, whereas holding `R_elt` fixed yields `R_elt * φ g * R_elt⁻¹ = t₀⁻¹ * tauR g * t₀`,
injecting the defect `t₀ ^ (-2 : ℤ) = t₀` and `R' * R_elt⁻¹ = t₀⁻¹`.

**Intuition:** Transporting the reversal operator covariantly keeps the Galois closure frozen at
order `48`, whereas holding `R_elt` fixed injects the `3`-torsion frame shift `t₀` and grows the
joint closure across `|Nᵣ| = 3, 9, 27, 81`.
-/
@[unconditional]
theorem frame_transport_dichotomy {r : ℕ} (t₀ : GammaR r) (ht₀ : t₀ ∈ Nr r) :
    let R' : GammaR r := t₀ * R_elt * t₀⁻¹
    (R' * R' = 1) ∧
    (∀ g : GammaR r, R' * (t₀ * g * t₀⁻¹) * R'⁻¹ = t₀ * tauR g * t₀⁻¹) ∧
    (∀ g : GammaR r, R_elt * (t₀ * g * t₀⁻¹) * R_elt⁻¹ = t₀⁻¹ * tauR g * t₀) ∧
    (t₀ ^ (-2 : ℤ) = t₀) ∧
    (∀ g : GammaR r,
      R_elt * (t₀ * g * t₀⁻¹) * R_elt⁻¹ =
        t₀ * (R' * (t₀ * g * t₀⁻¹) * R'⁻¹) * t₀⁻¹) ∧
    (R' * (R_elt : GammaR r)⁻¹ = t₀⁻¹) := by
  have ht := tauR_aut_and_R_elt_conj r
  have hs := semidirect_Nr_Ur_structure r
  have hRsq : (R_elt : GammaR r) * R_elt = 1 := ht.2.2.1
  have hconj : ∀ g : GammaR r, (R_elt : GammaR r) * g * R_elt⁻¹ = tauR g := ht.2.2.2
  have htau_t0 : tauR t₀ = t₀⁻¹ := hs.2.2.2.1 t₀ ht₀
  have htau_t0inv : tauR t₀⁻¹ = t₀ := by
    have hmul := ht.1 t₀ t₀⁻¹
    rw [mul_inv_cancel, htau_t0] at hmul
    have h1 : tauR (1 : GammaR r) = 1 := GammaR.ext (by change -(0 : Fin r → ZMod 3) = 0; simp) rfl
    rw [h1] at hmul
    have hinv := eq_inv_of_mul_eq_one_right hmul.symm
    rw [inv_inv] at hinv
    exact hinv
  have hpow3 : t₀ ^ 3 = 1 := hs.2.2.1 t₀ ht₀
  have hmul3 : t₀ * t₀ * t₀ = 1 := by simpa [pow_succ, pow_one, mul_assoc] using hpow3
  have hsq_eq : t₀ * t₀ = t₀⁻¹ := eq_inv_of_mul_eq_one_left hmul3
  have hsq_inv : t₀⁻¹ * t₀⁻¹ = t₀ := by
    calc t₀⁻¹ * t₀⁻¹ = (t₀ * t₀) * (t₀ * t₀) := by rw [hsq_eq]
      _ = (t₀ * t₀ * t₀) * t₀ := by group
      _ = t₀ := by rw [hmul3, one_mul]
  have hzpow : t₀ ^ (-2 : ℤ) = t₀ := by
    have h1 : t₀ ^ (3 : ℤ) = 1 := by simpa using hpow3
    calc t₀ ^ (-2 : ℤ) = t₀ ^ (-2 : ℤ) * t₀ ^ (3 : ℤ) := by rw [h1, mul_one]
      _ = t₀ ^ ((-2 : ℤ) + 3) := (zpow_add t₀ (-2) 3).symm
      _ = t₀ := by norm_num
  have hR'sq : (t₀ * R_elt * t₀⁻¹) * (t₀ * R_elt * t₀⁻¹) = 1 := by
    calc (t₀ * R_elt * t₀⁻¹) * (t₀ * R_elt * t₀⁻¹)
        = t₀ * (R_elt * R_elt) * t₀⁻¹ := by group
      _ = 1 := by rw [hRsq]; group
  have hcov : ∀ g : GammaR r,
      (t₀ * R_elt * t₀⁻¹) * (t₀ * g * t₀⁻¹) * (t₀ * R_elt * t₀⁻¹)⁻¹ =
        t₀ * tauR g * t₀⁻¹ := fun g => by
    calc (t₀ * R_elt * t₀⁻¹) * (t₀ * g * t₀⁻¹) * (t₀ * R_elt * t₀⁻¹)⁻¹
        = t₀ * (R_elt * g * R_elt⁻¹) * t₀⁻¹ := by group
      _ = t₀ * tauR g * t₀⁻¹ := by rw [hconj g]
  have hfix : ∀ g : GammaR r,
      (R_elt : GammaR r) * (t₀ * g * t₀⁻¹) * R_elt⁻¹ = t₀⁻¹ * tauR g * t₀ := fun g => by
    calc (R_elt : GammaR r) * (t₀ * g * t₀⁻¹) * R_elt⁻¹
        = (R_elt * t₀ * R_elt⁻¹) * (R_elt * g * R_elt⁻¹) * (R_elt * t₀⁻¹ * R_elt⁻¹) := by group
      _ = tauR t₀ * tauR g * tauR t₀⁻¹ := by rw [hconj t₀, hconj g, hconj t₀⁻¹]
      _ = t₀⁻¹ * tauR g * t₀ := by rw [htau_t0, htau_t0inv]
  have hrel : ∀ g : GammaR r,
      (R_elt : GammaR r) * (t₀ * g * t₀⁻¹) * R_elt⁻¹ =
        t₀ * ((t₀ * R_elt * t₀⁻¹) * (t₀ * g * t₀⁻¹) * (t₀ * R_elt * t₀⁻¹)⁻¹) * t₀⁻¹ := fun g => by
    rw [hfix g, hcov g]
    calc t₀⁻¹ * tauR g * t₀
        = (t₀ * t₀) * tauR g * (t₀⁻¹ * t₀⁻¹) := by rw [hsq_eq, hsq_inv]
      _ = t₀ * (t₀ * tauR g * t₀⁻¹) * t₀⁻¹ := by group
  have hdiff : (t₀ * R_elt * t₀⁻¹) * (R_elt : GammaR r)⁻¹ = t₀⁻¹ := by
    calc (t₀ * R_elt * t₀⁻¹) * (R_elt : GammaR r)⁻¹
        = t₀ * (R_elt * t₀⁻¹ * R_elt⁻¹) := by group
      _ = t₀ * tauR t₀⁻¹ := by rw [hconj t₀⁻¹]
      _ = t₀ * t₀ := by rw [htau_t0inv]
      _ = t₀⁻¹ := hsq_eq
  exact ⟨hR'sq, hcov, hfix, hzpow, hrel, hdiff⟩

/-!
## Section 4: Exact `so(p, 4)` Killing-Inertia and Dimension Descent Ledger
-/

-- Dimension and Killing-inertia counts for the real Lie algebra so(p, q).
def soDim (p q : ℕ) : ℕ := (p + q) * (p + q - 1) / 2
def soPos (p q : ℕ) : ℕ := p * q
def soNeg (p q : ℕ) : ℕ := p * (p - 1) / 2 + q * (q - 1) / 2

/--
**Proved:** Exact Killing-inertia partition `soPos p q + soNeg p q = soDim p q` for all `p, q : ℕ`,
together with the exact `so(p, 4)` descent ledger: `so(8, 4)` (`66`, `32, 34`, `|Γ₀| = 16`),
`so(7, 4)` (`55`, `28, 27`, `|Γ₁| = 48`), `so(6, 4)` (`45`, `24, 21`, `|Γ₂| = 144`),
`so(5, 4)` (`36`, `20, 16`, `|Γ₃| = 432`, split `B₄`: `4 + 24 + 8 = 36`),
`so(4, 4)` (`28`, `16, 12`, `|Γ₄| = 1296`, split `D₄`: `4 + 24 = 28`), and
`G₃ ∩ τ(G₃)` = `so(7, 6)` (`78`, `42, 36`, split `B₆`: `6 + 60 + 12 = 78`), explicitly distinct
from `so(8, 5)` (`(40, 38)`).

**Intuition:** Each step along the `|Nᵣ| = 1, 3, 9, 27, 81` ladder lowers the positive-signature
rank index `p` by `1` while keeping `q = 4` fixed, descending cleanly from `so(8, 4)` to split
`so(4, 4)`.
-/
@[unconditional]
theorem so_p_4_descent_ledger :
    (∀ p q : ℕ, soPos p q + soNeg p q = soDim p q) ∧
    (soDim 8 4 = 66 ∧ soPos 8 4 = 32 ∧ soNeg 8 4 = 34 ∧ Fintype.card (GammaR 0) = 16) ∧
    (soDim 7 4 = 55 ∧ soPos 7 4 = 28 ∧ soNeg 7 4 = 27 ∧ Fintype.card (GammaR 1) = 48) ∧
    (soDim 6 4 = 45 ∧ soPos 6 4 = 24 ∧ soNeg 6 4 = 21 ∧ Fintype.card (GammaR 2) = 144) ∧
    (soDim 5 4 = 36 ∧ soPos 5 4 = 20 ∧ soNeg 5 4 = 16 ∧ Fintype.card (GammaR 3) = 432 ∧
      4 + 24 + 8 = soDim 5 4) ∧
    (soDim 4 4 = 28 ∧ soPos 4 4 = 16 ∧ soNeg 4 4 = 12 ∧ Fintype.card (GammaR 4) = 1296 ∧
      4 + 24 = soDim 4 4) ∧
    (soDim 7 6 = 78 ∧ soPos 7 6 = 42 ∧ soNeg 7 6 = 36 ∧ 6 + 60 + 12 = soDim 7 6) ∧
    (soDim 8 5 = 78 ∧ soPos 8 5 = 40 ∧ soNeg 8 5 = 38 ∧
      (soPos 7 6, soNeg 7 6) ≠ (soPos 8 5, soNeg 8 5)) := by
  have hpart : ∀ p q : ℕ, soPos p q + soNeg p q = soDim p q := fun p q => by
    unfold soPos soNeg soDim
    have hp : 2 ∣ p * (p - 1) := (Nat.even_mul_pred_self p).two_dvd
    have hq : 2 ∣ q * (q - 1) := (Nat.even_mul_pred_self q).two_dvd
    have hsum : 2 * (p * q) + p * (p - 1) + q * (q - 1) = (p + q) * (p + q - 1) := by
      cases p with
      | zero => simp
      | succ p' =>
        cases q with
        | zero => simp
        | succ q' =>
          have hs : p' + 1 + (q' + 1) - 1 = p' + q' + 1 := by omega
          rw [hs, Nat.add_sub_cancel, Nat.add_sub_cancel]
          ring
    omega
  have hc := card_GammaR 0
  refine ⟨hpart,
    ⟨by norm_num [soDim], by norm_num [soPos], by norm_num [soNeg], hc.2.1⟩,
    ⟨by norm_num [soDim], by norm_num [soPos], by norm_num [soNeg], hc.2.2.1⟩,
    ⟨by norm_num [soDim], by norm_num [soPos], by norm_num [soNeg], hc.2.2.2.1⟩,
    ⟨by norm_num [soDim], by norm_num [soPos], by norm_num [soNeg], hc.2.2.2.2.1,
      by norm_num [soDim]⟩,
    ⟨by norm_num [soDim], by norm_num [soPos], by norm_num [soNeg], hc.2.2.2.2.2,
      by norm_num [soDim]⟩,
    ⟨by norm_num [soDim], by norm_num [soPos], by norm_num [soNeg], by norm_num [soDim]⟩,
    ⟨by norm_num [soDim], by norm_num [soPos], by norm_num [soNeg], by norm_num [soPos, soNeg]⟩⟩

/-!
## Section 5: Headline Theorem
-/

/--
**Proved:** Unconditional (`𝒱 = ∅`) headline certificate bundling the four orthogonal `Ω`-negated
`E₈` torus directions, the dropped-`W₅` negative control, exact matching between `signAt` and the
`E₈` exchange operators, the semidirect phase ladder `Γᵣ = (Fin r → ZMod 3) ⋊ (Q₈ × C₂)` of order
`16 · 3ʳ` (`16, 48, 144, 432, 1296`) with `R_elt` realizing `τᵣ`, the covariant-versus-fixed
frame-transport dichotomy, and the exact `so(p, 4)` + `so(7, 6)` Killing-inertia descent ledger.

**Intuition:** Summarizes the complete discrete-algebraic spine linking `E₈` exchange symmetry,
the `3, 9, 27, 81` Galois-closure ladder, and the `so(p, 4)` signature descent.
-/
@[unconditional]
theorem joint_galois_closure_and_so_descent_headline :
    ((∀ a b : Fin 4, ipE8 (torus4 a) (torus4 b) = if a = b then 4 else 0) ∧
      (∀ a : Fin 4, Omega (torus4 a) = -(torus4 a)) ∧
      W_col 1 (W_col 0 vDiag) ≠ -vDiag) ∧
    (w0U * w1U * w5U = omegaU ∧
      ∀ r : ℕ, Fintype.card (GammaR r) = 16 * 3 ^ r ∧
        ((R_elt : GammaR r) * R_elt = 1) ∧
        (∀ g : GammaR r, (R_elt : GammaR r) * g * R_elt⁻¹ = tauR g) ∧
        Fintype.card (Nr r) = 3 ^ r ∧
        Fintype.card (Ur r) = 16 ∧
        Nr r ⊓ Ur r = ⊥) ∧
    (∀ (r : ℕ) (t₀ : GammaR r), t₀ ∈ Nr r →
      (t₀ * R_elt * t₀⁻¹) * (R_elt : GammaR r)⁻¹ = t₀⁻¹ ∧ t₀ ^ (-2 : ℤ) = t₀) ∧
    ((soDim 8 4 = 66 ∧ soPos 8 4 = 32 ∧ soNeg 8 4 = 34) ∧
      (soDim 7 4 = 55 ∧ soPos 7 4 = 28 ∧ soNeg 7 4 = 27) ∧
      (soDim 6 4 = 45 ∧ soPos 6 4 = 24 ∧ soNeg 6 4 = 21) ∧
      (soDim 5 4 = 36 ∧ soPos 5 4 = 20 ∧ soNeg 5 4 = 16) ∧
      (soDim 4 4 = 28 ∧ soPos 4 4 = 16 ∧ soNeg 4 4 = 12) ∧
      (soDim 7 6 = 78 ∧ soPos 7 6 = 42 ∧ soNeg 7 6 = 36) ∧
      (soPos 7 6, soNeg 7 6) ≠ (soPos 8 5, soNeg 8 5)) := by
  obtain ⟨horth, _, _, hOm⟩ := four_torus_directions_orthogonal_and_omega_neg
  obtain ⟨_, _, hneg, _⟩ := dropped_W5_fails_negation
  obtain ⟨_, hwprod, _⟩ := signAt_matches_E8_W_and_Omega
  obtain ⟨_, h84, h74, h64, h54, h44, h76, h85⟩ := so_p_4_descent_ledger
  refine ⟨⟨horth, hOm, hneg⟩, ⟨hwprod, fun r => ?_⟩, fun r t₀ ht₀ => ?_,
    ⟨⟨h84.1, h84.2.1, h84.2.2.1⟩, ⟨h74.1, h74.2.1, h74.2.2.1⟩,
     ⟨h64.1, h64.2.1, h64.2.2.1⟩, ⟨h54.1, h54.2.1, h54.2.2.1⟩,
     ⟨h44.1, h44.2.1, h44.2.2.1⟩, ⟨h76.1, h76.2.1, h76.2.2.1⟩, h85.2.2.2⟩⟩
  · have hc := card_GammaR r
    have ht := tauR_aut_and_R_elt_conj r
    have hs := semidirect_Nr_Ur_structure r
    exact ⟨hc.1, ht.2.2.1, ht.2.2.2, hs.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1⟩
  · have hf := frame_transport_dichotomy t₀ ht₀
    exact ⟨hf.2.2.2.2.2, hf.2.2.2.1⟩

end UniversalRelativityCert.Physics.JointGaloisClosureAndSODescent
