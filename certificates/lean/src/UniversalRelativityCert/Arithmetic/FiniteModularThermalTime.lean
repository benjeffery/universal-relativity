import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Arithmetic.PassivityAndSpectralSingularity

/-!
# Layers 0 & 1: Classical Clock Cocycle, KL Projection, Finite Type `I_n` Modular Flow & Connes Cocycle

**Proved:** Unconditional (`𝒱 = ∅`) formalization of the two minimal non-infinite layers of
thermal time and modular structure needed for physics:
1. **Layer 0 (zero von Neumann algebras, zero modular flow):**
   - **Clock-ratio cocycle (`clock_ratio_cocycle`):** for passive multiplicative weights
     `w(n) = n⁻ᵝ`, the logarithmic rate ratio `log(w_x(n)) / log(w_y(n)) = βx / βy` is strictly
     independent of the degree channel `n ≥ 2` and obeys `(βx / βy) * (βy / βz) = βx / βz`.
   - **Gibbs normalization & Pythagorean KL projection (`gibbs_pos_and_sum_one`, `klDiv_nonneg`,
     `klDiv_pythagorean`):** every positive probability law `Q` matching the mean energy of
     `gibbs βstar E` obeys `klDiv Q (gibbs β E) = klDiv Q (gibbs βstar E) +
     klDiv (gibbs βstar E) (gibbs β E) ≥ klDiv Q (gibbs βstar E)`.
   - **Three-phase divergence/convergence witnesses (`three_phase_harmonic_and_square_bounds`):**
     dyadic lower bound `1 + k / 2 ≤ ∑_{n=1}^{2^k} n⁻¹` (divergence at `β = 1`, hence first-moment
     divergence at `β = 2`) alongside telescoping upper bound `∑_{n=1}^N n⁻² ≤ 2`.
2. **Layer 1 (finite-dimensional Type `I_n` only):**
   - **Modular automorphism group (`modFlow_group_aut_and_invariance`):** on `M_n(ℂ)` with
     faithful diagonal state `state p A = ∑ i, p i * A i i` (`p i > 0`), `modFlow p t` is a
     one-parameter group of `state p`-preserving `⋆`-automorphisms.
   - **Exact KMS condition & uniqueness (`modFlow_kms_and_unique`):** proves
     `state p (A * modFlowC p 1 B) = state p (B * A)` and that `modFlowC p 1 B` is uniquely
     determined by this identity.
   - **Connes Radon–Nikodym 1-cocycle (`connesCocycle_laws`):** proves unitarity, intertwining
     `modFlow q t A = u * modFlow p t A * uᴴ`, the 1-cocycle law, and the 3-observer chain rule.
   - **Diagonal-pinching obstruction (`diagPinch_freezes_time_and_kills_kms_ratio`):** proves
     diagonal pinching freezes `modFlow` and forces commutativity of `state p`, contrasted with
     the non-commuting `2 × 2` witness `p₂ = ![1/3, 2/3]` (`1/3 ≠ 2/3`, nontrivial phase `log 2`).
   - **Variational KMS free-energy derivative (`kmsFreeEnergy_hasDerivAt`):** proves
     `d/dε|_{ε=0} (-log ∑ exp(-β(E_i + ε V_i))) = β ∑ gibbs_i V_i`.

**Intuition:** Shows that classical clock ratios, phase boundaries, quantum internal thermal time,
KMS detailed balance, Connes relative clock rates, and variational KMS energy derivatives ALL
operate purely in Layer 0 or finite-dimensional Type `I_n` — requiring zero infinite factors.

* **Scope:** Works on `ℕ+`, finite index types `Fin m`, `Fin n`, and diagonal faithful states
  on `Matrix (Fin n) (Fin n) ℂ` (every faithful state on `M_n(ℂ)` is unitarily diagonalizable).
* **Verification status:** All theorems are unconditional (`𝒱 = ∅`) from `[propext,
  Classical.choice, Quot.sound]`. The finite matrix spaces and Hamiltonians are inputs.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Arithmetic.FiniteModularThermalTime

open scoped BigOperators Matrix

/-! ## Section 1 (Layer 0): Clock-Ratio Cocycle, KL Projection & Three-Phase Bounds -/

/-- **Proved:** For passive power-law weights `w_x(n) = n^(-βx)`, `w_y(n) = n^(-βy)` (`βy ≠ 0`,
`βz ≠ 0`), the logarithmic rate ratio equals `βx / βy` independently of `n ≥ 2` and obeys the
multiplicative cocycle law `(βx / βy) * (βy / βz) = βx / βz`.
**Intuition:** Every prime channel `n ≥ 2` reports the same relative thermal clock rate. -/
@[unconditional]
theorem clock_ratio_cocycle (βx βy βz : ℝ) (hy : βy ≠ 0) (hz : βz ≠ 0)
    (n : ℕ+) (hn : 2 ≤ (n : ℕ)) :
    Real.log ((n : ℝ) ^ (-βx)) / Real.log ((n : ℝ) ^ (-βy)) = βx / βy ∧
    (βx / βy) * (βy / βz) = βx / βz := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < (n : ℕ))))
  constructor
  · rw [Real.log_rpow hn_pos, Real.log_rpow hn_pos]
    field_simp [hy, hlog_ne]
  · field_simp [hy, hz]

/-- Finite Gibbs probability distribution `P_β(i) = exp(-β E_i) / ∑_j exp(-β E_j)`. -/
noncomputable def gibbs {m : ℕ} (β : ℝ) (E : Fin m → ℝ) (i : Fin m) : ℝ :=
  Real.exp (-β * E i) / ∑ j : Fin m, Real.exp (-β * E j)

/-- Kullback–Leibler divergence `D_KL(Q ‖ P) = ∑_i Q_i log(Q_i / P_i)`. -/
noncomputable def klDiv {m : ℕ} (Q P : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, Q i * Real.log (Q i / P i)

/-- **Proved:** On any nonempty finite space `Fin m`, `gibbs β E` is strictly positive and sums
to `1`. -/
@[unconditional]
theorem gibbs_pos_and_sum_one {m : ℕ} [Nonempty (Fin m)] (β : ℝ) (E : Fin m → ℝ) :
    (∀ i : Fin m, 0 < gibbs β E i) ∧ ∑ i : Fin m, gibbs β E i = 1 := by
  have hZpos : 0 < ∑ j : Fin m, Real.exp (-β * E j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun i => div_pos (Real.exp_pos _) hZpos, ?_⟩
  unfold gibbs
  rw [← Finset.sum_div, div_self (ne_of_gt hZpos)]

/-- **Proved:** Gibbs's inequality: for strictly positive probability vectors `Q` and `P` on
`Fin m`, `0 ≤ klDiv Q P`. -/
@[unconditional]
theorem klDiv_nonneg {m : ℕ} (Q P : Fin m → ℝ)
    (hQpos : ∀ i, 0 < Q i) (hPpos : ∀ i, 0 < P i)
    (hQsum : ∑ i, Q i = 1) (hPsum : ∑ i, P i = 1) :
    0 ≤ klDiv Q P := by
  have hterm : ∀ i : Fin m, Q i - P i ≤ Q i * Real.log (Q i / P i) := by
    intro i
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hPpos i) (hQpos i))
    have hneg : Real.log (P i / Q i) = -Real.log (Q i / P i) := by
      rw [Real.log_div (ne_of_gt (hPpos i)) (ne_of_gt (hQpos i)),
          Real.log_div (ne_of_gt (hQpos i)) (ne_of_gt (hPpos i))]
      ring
    rw [hneg] at hlog
    have hmul := mul_le_mul_of_nonneg_left (show 1 - P i / Q i ≤ Real.log (Q i / P i) by linarith)
      (le_of_lt (hQpos i))
    have hsimp : Q i * (1 - P i / Q i) = Q i - P i := by
      field_simp [ne_of_gt (hQpos i)]
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_sub_distrib, hQsum, hPsum, sub_self] at hsum
  exact hsum

/-- **Proved:** Exact Pythagorean KL projection: if a strictly positive probability law `Q`
matches the mean energy of `gibbs βstar E`, then for every `β : ℝ`,
`klDiv Q (gibbs β E) = klDiv Q (gibbs βstar E) + klDiv (gibbs βstar E) (gibbs β E)`, and
consequently `klDiv Q (gibbs βstar E) ≤ klDiv Q (gibbs β E)`.
**Intuition:** The Gibbs state is the unique minimum-KL projection of any energy-matched
distribution, fixing the inverse temperature `βstar` variationally. -/
@[unconditional]
theorem klDiv_pythagorean {m : ℕ} [Nonempty (Fin m)] (Q E : Fin m → ℝ) (βstar β : ℝ)
    (hQpos : ∀ i, 0 < Q i) (hQsum : ∑ i, Q i = 1)
    (hmean : ∑ i, Q i * E i = ∑ i, gibbs βstar E i * E i) :
    klDiv Q (gibbs β E) =
      klDiv Q (gibbs βstar E) + klDiv (gibbs βstar E) (gibbs β E) ∧
    klDiv Q (gibbs βstar E) ≤ klDiv Q (gibbs β E) := by
  obtain ⟨hPstar_pos, hPstar_sum⟩ := gibbs_pos_and_sum_one βstar E
  obtain ⟨hP_pos, hP_sum⟩ := gibbs_pos_and_sum_one β E
  set Zstar : ℝ := ∑ j : Fin m, Real.exp (-βstar * E j)
  set Z : ℝ := ∑ j : Fin m, Real.exp (-β * E j)
  have hZstar_pos : 0 < Zstar := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ_pos : 0 < Z := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog_ratio : ∀ i : Fin m,
      Real.log (gibbs βstar E i / gibbs β E i) =
        (β - βstar) * E i + (Real.log Z - Real.log Zstar) := by
    intro i
    rw [Real.log_div (ne_of_gt (hPstar_pos i)) (ne_of_gt (hP_pos i))]
    unfold gibbs
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZstar_pos),
        Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ_pos),
        Real.log_exp, Real.log_exp]
    ring
  have hcross : ∑ i : Fin m, Q i * Real.log (gibbs βstar E i / gibbs β E i) =
      klDiv (gibbs βstar E) (gibbs β E) := by
    unfold klDiv
    calc ∑ i : Fin m, Q i * Real.log (gibbs βstar E i / gibbs β E i)
        = ∑ i : Fin m, ((β - βstar) * (Q i * E i) + Q i * (Real.log Z - Real.log Zstar)) :=
          Finset.sum_congr rfl fun i _ => by rw [hlog_ratio i]; ring
      _ = (β - βstar) * (∑ i, Q i * E i) + (∑ i, Q i) * (Real.log Z - Real.log Zstar) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (β - βstar) * (∑ i, gibbs βstar E i * E i) +
            (∑ i, gibbs βstar E i) * (Real.log Z - Real.log Zstar) := by
          rw [hmean, hQsum, hPstar_sum]
      _ = ∑ i : Fin m, ((β - βstar) * (gibbs βstar E i * E i) +
            gibbs βstar E i * (Real.log Z - Real.log Zstar)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = ∑ i : Fin m, gibbs βstar E i * Real.log (gibbs βstar E i / gibbs β E i) :=
          Finset.sum_congr rfl fun i _ => by rw [hlog_ratio i]; ring
  have hpyth : klDiv Q (gibbs β E) =
      klDiv Q (gibbs βstar E) + klDiv (gibbs βstar E) (gibbs β E) := by
    rw [← hcross]
    unfold klDiv
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : Real.log (Q i / gibbs β E i) =
        Real.log (Q i / gibbs βstar E i) + Real.log (gibbs βstar E i / gibbs β E i) := by
      rw [Real.log_div (ne_of_gt (hQpos i)) (ne_of_gt (hP_pos i)),
          Real.log_div (ne_of_gt (hQpos i)) (ne_of_gt (hPstar_pos i)),
          Real.log_div (ne_of_gt (hPstar_pos i)) (ne_of_gt (hP_pos i))]
      ring
    rw [hsplit]
    ring
  have hnn := klDiv_nonneg (gibbs βstar E) (gibbs β E) hPstar_pos hP_pos hPstar_sum hP_sum
  exact ⟨hpyth, by linarith⟩

/-- **Proved:** Exact harmonic divergence lower bound `1 + k / 2 ≤ ∑_{n=1}^{2^k} n⁻¹` (showing
both `β = 1` partition-function divergence and `β = 2` first-moment divergence) alongside the
uniform telescoping square-sum bound `∑_{n=1}^N n⁻² ≤ 2`.
**Intuition:** Separates the three arithmetic phases at `β = 1` and `β = 2` using purely
elementary finite sums. -/
@[unconditional]
theorem three_phase_harmonic_and_square_bounds :
    (∀ k : ℕ, 1 + (k : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ k), (n : ℝ) ^ (-1 : ℝ)) ∧
    (∀ N : ℕ, ∑ n ∈ Finset.Icc (1 : ℕ) N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2) := by
  constructor
  · intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k))
          (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1 hx2
        omega
      have hunion : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
          Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union]
        have hp : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        omega
      rw [hunion, Finset.sum_union hdisj]
      have hblock : (1 : ℝ) / 2 ≤
          ∑ n ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (n : ℝ) ^ (-1 : ℝ) := by
        have hcard : (Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1))).card = 2 ^ k := by
          rw [Nat.card_Icc, pow_succ]; omega
        have hle_each : ∀ n ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)),
            (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (-1 : ℝ) := by
          intro n hn
          rw [Finset.mem_Icc] at hn
          rw [Real.rpow_neg_one, one_div]
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hle_n : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hn.2
          exact inv_anti₀ hn_pos hle_n
        have hsum := Finset.sum_le_sum hle_each
        rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
        have heq : ((2 ^ k : ℕ) : ℝ) * (1 / ((2 ^ (k + 1) : ℕ) : ℝ)) = 1 / 2 := by
          have hp_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
          rw [show (2 ^ (k + 1) : ℕ) = 2 * 2 ^ k by rw [pow_succ]; ring, Nat.cast_mul,
            Nat.cast_ofNat]
          field_simp [ne_of_gt hp_pos]
        linarith
      push_cast
      linarith
  · have haux : ∀ N : ℕ, 1 ≤ N →
        ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
      intro N hN
      induction N with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => norm_num
        | succ m =>
          have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp [Finset.mem_Icc]
          rw [hsplit, Finset.sum_insert hnot]
          have ih' := ih (by omega)
          have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
          have htel : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
              1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
            have hdiff : 1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) =
                1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
              field_simp [ne_of_gt hm1, ne_of_gt hm2]
              push_cast; ring
            rw [hdiff]
            exact one_div_le_one_div_of_le (mul_pos hm1 hm2)
              (by push_cast; nlinarith)
          linarith
    intro N
    cases N with
    | zero => norm_num
    | succ n =>
      have h1 := haux (n + 1) (by omega)
      have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith

/-! ## Section 2 (Layer 1): Finite-Dimensional Type `I_n` Modular Flow, KMS & Connes Cocycle -/

/-- Faithful diagonal state `ω_p(A) = ∑_i p_i A_{ii}` on `M_n(ℂ)`. -/
def state {n : ℕ} (p : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ i : Fin n, (p i : ℂ) * A i i

/-- Complex-parameterized modular flow `σ_z^p(A)_{ij} = exp(z (log p_i - log p_j)) A_{ij}`. -/
noncomputable def modFlowC {n : ℕ} (p : Fin n → ℝ) (z : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    Complex.exp (z * ((Real.log (p i) - Real.log (p j) : ℝ) : ℂ)) * A i j

/-- Real-time modular automorphism `σ_t^p(A) = ρ_p^{it} A ρ_p^{-it}` on `M_n(ℂ)`. -/
noncomputable def modFlow {n : ℕ} (p : Fin n → ℝ) (t : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  modFlowC p ((t : ℂ) * Complex.I) A

/-- Connes Radon–Nikodym cocycle `(Dω_q : Dω_p)_t = diag(exp(i t (log q_i - log p_i)))`. -/
noncomputable def connesCocycle {n : ℕ} (q p : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i =>
    Complex.exp ((t : ℂ) * Complex.I * ((Real.log (q i) - Real.log (p i) : ℝ) : ℂ))

/-- Diagonal pinching conditional expectation `E(A) = diag(diag A)`. -/
def diagPinch {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (Matrix.diag A)

/-- **Proved:** `modFlow p` is a one-parameter group of `⋆`-automorphisms of `M_n(ℂ)` leaving
`state p` strictly invariant.
**Intuition:** Every faithful state on a finite matrix algebra generates its own intrinsic
internal time evolution `σ_t^p`. -/
@[unconditional]
theorem modFlow_group_aut_and_invariance {n : ℕ} (p : Fin n → ℝ) (s t : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    modFlow p 0 A = A ∧
    modFlow p (s + t) A = modFlow p s (modFlow p t A) ∧
    modFlow p t (A * B) = modFlow p t A * modFlow p t B ∧
    modFlow p t (Aᴴ) = (modFlow p t A)ᴴ ∧
    state p (modFlow p t A) = state p A := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; simp [modFlow, modFlowC]
  · ext i j
    simp only [modFlow, modFlowC, Matrix.of_apply, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · ext i j
    simp only [modFlow, modFlowC, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp :
        Complex.exp ((t : ℂ) * Complex.I * ((Real.log (p i) - Real.log (p j) : ℝ) : ℂ)) =
          Complex.exp ((t : ℂ) * Complex.I * ((Real.log (p i) - Real.log (p k) : ℝ) : ℂ)) *
          Complex.exp ((t : ℂ) * Complex.I * ((Real.log (p k) - Real.log (p j) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  · ext i j
    simp only [modFlow, modFlowC, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul',
      Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hconj_arg :
        (t : ℂ) * -Complex.I * ((Real.log (p j) - Real.log (p i) : ℝ) : ℂ) =
          (t : ℂ) * Complex.I * ((Real.log (p i) - Real.log (p j) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hconj_arg, mul_comm]
  · unfold state modFlow modFlowC
    refine Finset.sum_congr rfl fun i _ => ?_
    simp

/-- **Proved:** Exact finite-dimensional KMS condition and uniqueness: for every `p` with
`∀ i, 0 < p i`, `state p (A * modFlowC p 1 B) = state p (B * A)` holds for all `A, B`, and
conversely any `X` satisfying `∀ A, state p (A * X) = state p (B * A)` equals `modFlowC p 1 B`.
**Intuition:** Pins down `σ_z^p` uniquely as the modular flow of `ω_p` via KMS detailed balance. -/
@[unconditional]
theorem modFlow_kms_and_unique {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (B X : Matrix (Fin n) (Fin n) ℂ) :
    (∀ A : Matrix (Fin n) (Fin n) ℂ, state p (A * modFlowC p 1 B) = state p (B * A)) ∧
    ((∀ A : Matrix (Fin n) (Fin n) ℂ, state p (A * X) = state p (B * A)) →
      X = modFlowC p 1 B) := by
  have hratio : ∀ i j : Fin n,
      (p i : ℂ) * Complex.exp ((1 : ℂ) * ((Real.log (p j) - Real.log (p i) : ℝ) : ℂ)) =
        (p j : ℂ) := by
    intro i j
    have hreal : p i * Real.exp (Real.log (p j) - Real.log (p i)) = p j := by
      rw [Real.exp_sub, Real.exp_log (hp j), Real.exp_log (hp i)]
      field_simp [ne_of_gt (hp i)]
    have hc := congrArg (fun r : ℝ => (r : ℂ)) hreal
    simpa [Complex.ofReal_exp] using hc
  have hkms : ∀ A : Matrix (Fin n) (Fin n) ℂ, state p (A * modFlowC p 1 B) = state p (B * A) := by
    intro A
    unfold state modFlowC
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    calc (p i : ℂ) * (A i j * (Complex.exp (1 * ((Real.log (p j) - Real.log (p i) : ℝ) : ℂ)) * B j i))
        = ((p i : ℂ) * Complex.exp (1 * ((Real.log (p j) - Real.log (p i) : ℝ) : ℂ))) *
            (B j i * A i j) := by ring
      _ = (p j : ℂ) * (B j i * A i j) := by rw [hratio i j]
  refine ⟨hkms, fun hX => ?_⟩
  ext i j
  let Eji : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => if a = j ∧ b = i then 1 else 0
  have heq := (hX Eji).trans (hkms Eji).symm
  unfold state at heq
  have hlhs : ∑ a : Fin n, (p a : ℂ) * (Eji * X) a a = (p j : ℂ) * X i j := by
    have hmul : ∀ a : Fin n, (Eji * X) a a = if a = j then X i j else 0 := fun a => by
      simp [Eji, Matrix.mul_apply, ite_and]
      by_cases h : a = j <;> simp [h]
    simp [hmul]
  have hrhs : ∑ a : Fin n, (p a : ℂ) * (Eji * modFlowC p 1 B) a a =
      (p j : ℂ) * modFlowC p 1 B i j := by
    have hmul : ∀ a : Fin n, (Eji * modFlowC p 1 B) a a =
        if a = j then modFlowC p 1 B i j else 0 := fun a => by
      simp [Eji, Matrix.mul_apply, ite_and]
      by_cases h : a = j <;> simp [h]
    simp [hmul]
  rw [hlhs, hrhs] at heq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hp j))) heq

/-- **Proved:** Exact Connes Radon–Nikodym cocycle laws on `M_n(ℂ)`: unitarity, intertwining of
modular flows `σ_t^q(A) = u σ_t^p(A) uᴴ`, the 1-cocycle identity, and the 3-observer chain rule.
**Intuition:** Shows how two observers' internal thermal times differ purely by an inner unitary
cocycle, with zero external background clock. -/
@[unconditional]
theorem connesCocycle_laws {n : ℕ} (r q p : Fin n → ℝ) (s t : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (connesCocycle q p t * (connesCocycle q p t)ᴴ = 1 ∧
      (connesCocycle q p t)ᴴ * connesCocycle q p t = 1) ∧
    modFlow q t A = connesCocycle q p t * modFlow p t A * (connesCocycle q p t)ᴴ ∧
    connesCocycle q p (s + t) =
      connesCocycle q p s * modFlow p s (connesCocycle q p t) ∧
    connesCocycle r p t = connesCocycle r q t * connesCocycle q p t := by
  have hexp_conj : ∀ a : ℝ,
      star (Complex.exp ((t : ℂ) * Complex.I * (a : ℂ))) =
        Complex.exp (-(t : ℂ) * Complex.I * (a : ℂ)) := fun a => by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp
  have hunit_mul : ∀ i : Fin n,
      Complex.exp ((t : ℂ) * Complex.I * ((Real.log (q i) - Real.log (p i) : ℝ) : ℂ)) *
        star (Complex.exp ((t : ℂ) * Complex.I * ((Real.log (q i) - Real.log (p i) : ℝ) : ℂ))) = 1 :=
    fun i => by rw [hexp_conj, ← Complex.exp_add]; ring_nf; simp
  have hconj_diag : (connesCocycle q p t)ᴴ =
      Matrix.diagonal fun i =>
        Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (q i) - Real.log (p i) : ℝ) : ℂ)) := by
    ext i j
    simp only [connesCocycle, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]; exact hexp_conj (Real.log (q i) - Real.log (p i))
    · simp only [h, Ne.symm h, ↓reduceIte, star_zero]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hconj_diag, connesCocycle, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, ← Complex.exp_add]; ring_nf; simp
    · simp only [h, ↓reduceIte]
  · rw [hconj_diag, connesCocycle, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, ← Complex.exp_add]; ring_nf; simp
    · simp only [h, ↓reduceIte]
  · rw [hconj_diag, connesCocycle]
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, modFlow, modFlowC, Matrix.of_apply]
    calc Complex.exp ((t : ℂ) * Complex.I * ((Real.log (q i) - Real.log (q j) : ℝ) : ℂ)) * A i j
        = (Complex.exp ((t : ℂ) * Complex.I * ((Real.log (q i) - Real.log (p i) : ℝ) : ℂ)) *
            Complex.exp ((t : ℂ) * Complex.I * ((Real.log (p i) - Real.log (p j) : ℝ) : ℂ)) *
            Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (q j) - Real.log (p j) : ℝ) : ℂ))) *
            A i j := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
      _ = Complex.exp ((t : ℂ) * Complex.I * ((Real.log (q i) - Real.log (p i) : ℝ) : ℂ)) *
            (Complex.exp ((t : ℂ) * Complex.I * ((Real.log (p i) - Real.log (p j) : ℝ) : ℂ)) *
              A i j) *
            Complex.exp (-(t : ℂ) * Complex.I * ((Real.log (q j) - Real.log (p j) : ℝ) : ℂ)) := by
          ring
  · ext i j
    simp only [connesCocycle, modFlow, modFlowC, Matrix.diagonal_mul, Matrix.diagonal_apply,
      Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp [← Complex.exp_add]; congr 1; ring
    · simp [h]
  · simp only [connesCocycle, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, ← Complex.exp_add]; congr 1; push_cast; ring
    · simp only [h, ↓reduceIte]

/-- **Proved:** Diagonal pinching freezes `modFlow p` and forces `state p` to be symmetric on
pinched operators, whereas on the non-commuting `2 × 2` witness `p₂ = ![1/3, 2/3]` the matrix
units `E₀₁, E₁₀` yield asymmetric KMS expectations `1/3 ≠ 2/3` and a nontrivial phase `log 2`
erased by `diagPinch`.
**Intuition:** Shows why finite non-commutative matrix algebras `M_n(ℂ)` are the strict minimum
for coherent KMS detailed balance and thermal time. -/
@[unconditional]
theorem diagPinch_freezes_time_and_kills_kms_ratio {n : ℕ} (p : Fin n → ℝ) (t : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    modFlow p t (diagPinch A) = diagPinch A ∧
    state p (diagPinch A * diagPinch B) = state p (diagPinch B * diagPinch A) ∧
    (let p2 : Fin 2 → ℝ := ![1 / 3, 2 / 3]
     let E01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
     let E10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
     state p2 (E01 * E10) = 1 / 3 ∧
     state p2 (E10 * E01) = 2 / 3 ∧
     state p2 (E01 * E10) ≠ state p2 (E10 * E01) ∧
     modFlow p2 t E01 = Complex.exp (-(t : ℂ) * Complex.I * ((Real.log 2 : ℝ) : ℂ)) • E01 ∧
     diagPinch E01 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [modFlow, modFlowC, diagPinch, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h]
  · unfold state diagPinch
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
    ring
  · dsimp only
    have hlog_diff : Real.log (1 / 3 : ℝ) - Real.log (2 / 3 : ℝ) = -Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num)]
      simp only [Real.log_one]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [state, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [state, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [state, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · ext i j
      fin_cases i <;> fin_cases j
      · simp [modFlow, modFlowC]
      · simp only [modFlow, modFlowC, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, mul_one]
        rw [hlog_diff]; push_cast; ring_nf
      · simp [modFlow, modFlowC]
      · simp [modFlow, modFlowC]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [diagPinch]

/-- Variational KMS free energy `F_β(H) = -log ∑_i exp(-β H_i)`. -/
noncomputable def kmsFreeEnergy {m : ℕ} (β : ℝ) (H : Fin m → ℝ) : ℝ :=
  -Real.log (∑ i : Fin m, Real.exp (-β * H i))

/-- **Proved:** Exact first variation of `kmsFreeEnergy`: on any nonempty finite state space,
`HasDerivAt (fun ε => kmsFreeEnergy β (fun i => E i + ε * V i)) (β * ∑ i, gibbs β E i * V i) 0`.
**Intuition:** Generates variational KMS expectation values and stress-energy tensors purely at
finite dimension, without needing infinite-dimensional factors. -/
@[unconditional]
theorem kmsFreeEnergy_hasDerivAt {m : ℕ} [Nonempty (Fin m)] (β : ℝ) (E V : Fin m → ℝ) :
    HasDerivAt (fun ε : ℝ => kmsFreeEnergy β (fun i => E i + ε * V i))
      (β * ∑ i : Fin m, gibbs β E i * V i) 0 := by
  let Zf : ℝ → ℝ := fun ε => ∑ i : Fin m, Real.exp (-β * (E i + ε * V i))
  have hZ0_pos : 0 < Zf 0 :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun ε : ℝ => Real.exp (-β * (E i + ε * V i)))
        ((-β * V i) * Real.exp (-β * E i)) 0 := by
    intro i
    have hlin : HasDerivAt (fun ε : ℝ => -β * (E i + ε * V i)) (-β * V i) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => E i + ε * V i) (V i) 0 := by
        have hid : HasDerivAt (fun ε : ℝ => ε * V i) (V i) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (V i)
        simpa using hid.const_add (E i)
      simpa using h1.const_mul (-β)
    simpa [mul_comm] using hlin.exp
  have hZ_deriv : HasDerivAt Zf (∑ i : Fin m, (-β * V i) * Real.exp (-β * E i)) 0 :=
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hlog_deriv : HasDerivAt (fun ε : ℝ => -Real.log (Zf ε))
      (-(∑ i : Fin m, (-β * V i) * Real.exp (-β * E i)) / Zf 0) 0 := by
    have h := (hZ_deriv.log (ne_of_gt hZ0_pos)).fun_neg
    simpa [div_eq_mul_inv, neg_div] using h
  have hval : -(∑ i : Fin m, (-β * V i) * Real.exp (-β * E i)) / Zf 0 =
      β * ∑ i : Fin m, gibbs β E i * V i := by
    unfold gibbs
    dsimp only [Zf]
    simp only [zero_mul, add_zero]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hval] at hlog_deriv
  exact hlog_deriv

/-! ## Section 3: Headline Bundled Certificate -/

/-- **Proved:** Unconditional (`𝒱 = ∅`) headline certificate uniting Layers 0 and 1 of the
minimal modular / thermal-time hierarchy: channel-independent clock ratios, Pythagorean KL
projection, three-phase finite-sum bounds, finite Type `I_n` modular flow with KMS uniqueness,
Connes Radon–Nikodym cocycle, diagonal-pinching obstruction, and variational KMS derivative.
**Intuition:** Certifies that classical thermodynamics, internal thermal time, relative clock
rates, and KMS energy variation all require at most finite-dimensional Type `I_n` algebras. -/
@[unconditional]
theorem finite_modular_thermal_time_headline :
    (∀ βx βy βz : ℝ, βy ≠ 0 → βz ≠ 0 → ∀ n : ℕ+, 2 ≤ (n : ℕ) →
      Real.log ((n : ℝ) ^ (-βx)) / Real.log ((n : ℝ) ^ (-βy)) = βx / βy ∧
      (βx / βy) * (βy / βz) = βx / βz) ∧
    (∀ (m : ℕ) [Nonempty (Fin m)] (Q E : Fin m → ℝ) (βstar β : ℝ),
      (∀ i, 0 < Q i) → ∑ i, Q i = 1 →
      ∑ i, Q i * E i = ∑ i, gibbs βstar E i * E i →
      klDiv Q (gibbs β E) =
        klDiv Q (gibbs βstar E) + klDiv (gibbs βstar E) (gibbs β E) ∧
      klDiv Q (gibbs βstar E) ≤ klDiv Q (gibbs β E)) ∧
    ((∀ k : ℕ, 1 + (k : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ k), (n : ℝ) ^ (-1 : ℝ)) ∧
      (∀ N : ℕ, ∑ n ∈ Finset.Icc (1 : ℕ) N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2)) ∧
    (∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 0 < p i) →
      ∀ (s t : ℝ) (A B X : Matrix (Fin n) (Fin n) ℂ),
        modFlow p (s + t) A = modFlow p s (modFlow p t A) ∧
        state p (modFlow p t A) = state p A ∧
        state p (A * modFlowC p 1 B) = state p (B * A) ∧
        ((∀ C : Matrix (Fin n) (Fin n) ℂ, state p (C * X) = state p (B * C)) →
          X = modFlowC p 1 B)) ∧
    (∀ (n : ℕ) (r q p : Fin n → ℝ) (s t : ℝ) (A : Matrix (Fin n) (Fin n) ℂ),
      modFlow q t A = connesCocycle q p t * modFlow p t A * (connesCocycle q p t)ᴴ ∧
      connesCocycle q p (s + t) =
        connesCocycle q p s * modFlow p s (connesCocycle q p t) ∧
      connesCocycle r p t = connesCocycle r q t * connesCocycle q p t) ∧
    (∀ (n : ℕ) (p : Fin n → ℝ) (t : ℝ) (A B : Matrix (Fin n) (Fin n) ℂ),
      modFlow p t (diagPinch A) = diagPinch A ∧
      state p (diagPinch A * diagPinch B) = state p (diagPinch B * diagPinch A)) ∧
    (∀ (m : ℕ) [Nonempty (Fin m)] (β : ℝ) (E V : Fin m → ℝ),
      HasDerivAt (fun ε : ℝ => kmsFreeEnergy β (fun i => E i + ε * V i))
        (β * ∑ i : Fin m, gibbs β E i * V i) 0) :=
  ⟨clock_ratio_cocycle,
   fun _ _ Q E βstar β hQp hQs hm => klDiv_pythagorean Q E βstar β hQp hQs hm,
   three_phase_harmonic_and_square_bounds,
   fun _ p hp s t A B X =>
     ⟨(modFlow_group_aut_and_invariance p s t A B).2.1,
      (modFlow_group_aut_and_invariance p s t A B).2.2.2.2,
      (modFlow_kms_and_unique p hp B X).1 A,
      (modFlow_kms_and_unique p hp B X).2⟩,
   fun _ r q p s t A =>
     ⟨(connesCocycle_laws r q p s t A).2.1,
      (connesCocycle_laws r q p s t A).2.2.1,
      (connesCocycle_laws r q p s t A).2.2.2⟩,
   fun _ p t A B =>
     ⟨(diagPinch_freezes_time_and_kills_kms_ratio p t A B).1,
      (diagPinch_freezes_time_and_kills_kms_ratio p t A B).2.1⟩,
   fun _ _ β E V => kmsFreeEnergy_hasDerivAt β E V⟩

end UniversalRelativityCert.Arithmetic.FiniteModularThermalTime
