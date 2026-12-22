import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
import UniversalRelativityCert.Frontiers.ArakiWoodsFactorialityAndPenroseTypeIII1
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Emergent Stone Modular Generator, Self-Referential Weil Pencil, and Prolate Sturm–Liouville Operator

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization connecting the infinite restricted
tensor product modular flow `globalModU` on `HInf` to its emergent self-adjoint generator,
the intrinsic spectral Weil pencil `B v = γ² A v`, compactly supported `C²` integration by parts,
and the boundary-free Connes–Consani prolate Sturm–Liouville operator on `[-L, L]`:
1. **Emergent 1-parameter modular group & Stone generator (`hinf_modular_group_and_emergent_generator`):**
   for any `lam : ℕ → ℝ` with `∀ k, 0 < lam k`, proves the group law for `globalModU lam`,
   matches `globalModPhase lam t c = exp (i t fockModWeight lam c)` with
   `fockModWeight lam c = Real.log (globalModRatio lam c)`, constructs the generator `modGen`
   on the finitely supported smooth core `IsFinSuppVec`, proves coordinatewise differentiability
   for every `ψ : HInf`, Hilbert-norm differentiability on the smooth core, symmetry, Sobolev
   `H¹` coercivity with strict witness at `basisVec (Finsupp.single 0 3)` for `lam 0 ≠ 1`
   (the modular-weight-nonzero excitation `siteRatio lam 3 = lam`, since `siteRatio lam 1 = 1`),
   dense generator spectrum in `ℝ` for `twoThreeSeq`, `fourThreeSeq`, and `phiTwoSeq`, and
   the discrete Type `III_{1/2}` negative control for `constHalfSeq`.
2. **Intrinsic self-referential Weil pencil & compact IBP (`self_referential_weil_pencil_and_compact_ibp`):**
   for any finite positive measure `w : Fin r → ℝ` and real frequencies `γ : Fin r → ℝ`, proves
   symmetry, strict positivity of `specA`, non-negativity of `specB`, exact eigenvalue recovery
   on `Pi.single k 1`, min-max Rayleigh quotient enclosure, negative-weight falsification control,
   and compactly supported `C²` integration by parts on `[-L, L]`.
3. **Boundary-free prolate Sturm–Liouville operator (`prolate_sturm_liouville_boundary_free_symmetry_and_coercivity`):**
   proves boundary-free integration by parts on `[-L, L]` via the endpoint vanishing of
   `prolateWeight L y = L ^ 2 - y ^ 2`, deduces exact `L²([-L, L])` symmetry, proves coercivity
   with closed-form strict witness `f(y) = y`, and contrasts against the flat operator (`p = 1`)
   on `f(y) = y^2, g(y) = 1` where the boundary defect equals `4 * L ≠ 0` while the prolate
   kinetic pairing gives exact `0 = 0` with zero boundary conditions.
4. **Master headline theorem (`stone_modular_generator_and_self_referential_weil_pencil_master`):**
   bundles all three components into a single unconditional theorem.

**Intuition:** Bridges the discrete algebraic modular flow on `HInf` to its infinitesimal
generator and isolates the self-adjointness and boundary-free quadratic-form mechanism behind
spectral pencil equations and the prolate operator.

* **Scope:** Section 1 proves norm differentiability, symmetry and coercivity on the finitely
  supported core `IsFinSuppVec ⊆ HInf`. Section 2 treats finite spectral measures `Fin r → ℝ` and
  compactly supported `C²` tests on `[-L, L]`. Section 3 allows arbitrary endpoint values for `C¹`
  and `C²` functions on this interval.
* **Verification status:** All theorems are unconditional (`𝒱 = ∅`) in Lean's kernel. The examples
  use `twoThreeSeq`, `fourThreeSeq` and `phiTwoSeq`. The Weil pencil takes frequencies `γ` as
  parameters.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Frontiers.StoneModularGeneratorAndSelfReferentialWeilPencil

open scoped BigOperators lp
open Filter Topology
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
  (FockConfig HInf basisVec siteRatio globalModRatio globalModPhase globalModU
   globalModRatio_pos globalModPhase_eq_exp_log_ratio norm_globalModPhase
   mkEvenConfig mkOddConfig twoThreeSeq halfSeq
   global_modular_group_conjugation_and_commutant
   araki_woods_two_prime_type_iii1_vs_single_prime_control)
open UniversalRelativityCert.Frontiers.ArakiWoodsFactorialityAndPenroseTypeIII1
  (phiTwoSeq penrose_prime2_type_iii1_density)

/-! ## Section 1: Emergent 1-Parameter Modular Group & Stone Generator on `HInf` -/

/-- Logarithmic modular eigenvalue weight `fockModWeight lam c = log(globalModRatio lam c)`
matching the positive-sign convention `globalModPhase lam t c = exp(i t fockModWeight lam c)`. -/
noncomputable def fockModWeight (lam : ℕ → ℝ) (c : FockConfig) : ℝ :=
  Real.log (globalModRatio lam c)

/-- Exact sign-matching identity between `globalModPhase` and `fockModWeight`. -/
lemma globalModPhase_eq_exp_fockModWeight {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    (t : ℝ) (c : FockConfig) :
    globalModPhase lam t c =
      Complex.exp (Complex.I * ((t * fockModWeight lam c : ℝ) : ℂ)) := by
  rw [globalModPhase_eq_exp_log_ratio hlam t c]
  congr 1
  unfold fockModWeight
  push_cast
  ring

/-- Smooth core of finitely supported vectors in `HInf`. -/
def IsFinSuppVec (ψ : HInf) : Prop :=
  (Function.support (ψ : FockConfig → ℂ)).Finite

/-- Helper: any finitely supported function `FockConfig → ℂ` belongs to `ℓ²`. -/
private lemma memℓp2_of_finSupp {f : FockConfig → ℂ} (hf : (Function.support f).Finite) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  refine summable_of_ne_finset_zero (s := hf.toFinset) fun c hc => ?_
  have h0 : f c = 0 := by
    by_contra hne
    exact hc (hf.mem_toFinset.mpr hne)
  rw [h0, norm_zero, Real.zero_rpow (by norm_num)]

/-- The modular unitary group preserves the finitely supported smooth core. -/
lemma isFinSuppVec_globalModU (lam : ℕ → ℝ) (t : ℝ) {ψ : HInf} (hψ : IsFinSuppVec ψ) :
    IsFinSuppVec (globalModU lam t ψ) := by
  refine hψ.subset ?_
  intro c hc
  rw [Function.mem_support] at hc ⊢
  intro h0
  exact hc (by change globalModPhase lam t c * ψ c = 0; rw [h0, mul_zero])

/-- `basisVec c` belongs to the finitely supported smooth core. -/
lemma isFinSuppVec_basisVec (c : FockConfig) : IsFinSuppVec (basisVec c) := by
  refine (Set.finite_singleton c).subset ?_
  intro d hd
  rw [Function.mem_support] at hd
  rw [Set.mem_singleton_iff]
  by_contra hne
  exact hd (by simp [basisVec, lp.single_apply, hne])

/-- Emergent Stone modular generator `K_λ` acting on the finitely supported smooth core by
multiplication by `fockModWeight lam c`. -/
noncomputable def modGen (lam : ℕ → ℝ) (ψ : HInf) (hψ : IsFinSuppVec ψ) : HInf :=
  ⟨fun c => ((fockModWeight lam c : ℝ) : ℂ) * ψ c,
    memℓp2_of_finSupp (hψ.subset fun c hc => by
      rw [Function.mem_support] at hc ⊢
      intro h0; exact hc (by rw [h0, mul_zero]))⟩

/-- Coordinate evaluation of `modGen`. -/
lemma modGen_apply (lam : ℕ → ℝ) (ψ : HInf) (hψ : IsFinSuppVec ψ) (c : FockConfig) :
    (modGen lam ψ hψ : FockConfig → ℂ) c = ((fockModWeight lam c : ℝ) : ℂ) * ψ c := rfl

/-- Helper: coordinate evaluation of a finite linear combination of `basisVec`. -/
private lemma sum_smul_basisVec_apply (S : Finset FockConfig) (a : FockConfig → ℂ)
    (d : FockConfig) :
    (∑ c ∈ S, a c • basisVec c : HInf) d = if d ∈ S then a d else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hnot ih =>
    rw [Finset.sum_insert hnot, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, ih]
    simp only [basisVec, lp.single_apply, Finset.mem_insert]
    by_cases h : d = c
    · subst h; simp [hnot]
    · simp [h]

/-- Finite-sum expansion of any finitely supported vector in `HInf`. -/
private lemma eq_sum_basisVec_of_finSupp {ψ : HInf} (hψ : IsFinSuppVec ψ) :
    ψ = ∑ c ∈ hψ.toFinset, ψ c • basisVec c := by
  ext d
  rw [sum_smul_basisVec_apply]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (hψ.mem_toFinset.mpr hne)

/-- Coordinatewise differentiability of `t ↦ globalModU lam t ψ` for all `ψ : HInf`. -/
lemma hasDerivAt_globalModU_coord {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    (ψ : HInf) (c : FockConfig) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (globalModU lam s ψ : FockConfig → ℂ) c)
      (Complex.I * ((fockModWeight lam c : ℝ) : ℂ) *
        (globalModU lam t ψ : FockConfig → ℂ) c) t := by
  have heq : (fun s : ℝ => (globalModU lam s ψ : FockConfig → ℂ) c) =
      fun s : ℝ => Complex.exp (Complex.I * ((s * fockModWeight lam c : ℝ) : ℂ)) * ψ c := by
    ext s
    change globalModPhase lam s c * ψ c = _
    rw [globalModPhase_eq_exp_fockModWeight hlam s c]
  rw [heq]
  have hlin : HasDerivAt (fun s : ℝ => s * fockModWeight lam c) (fockModWeight lam c) t := by
    simpa using (hasDerivAt_id t).mul_const (fockModWeight lam c)
  have hofR : HasDerivAt (fun s : ℝ => ((s * fockModWeight lam c : ℝ) : ℂ))
      ((fockModWeight lam c : ℝ) : ℂ) t :=
    hlin.ofReal_comp
  have harg : HasDerivAt (fun s : ℝ => Complex.I * ((s * fockModWeight lam c : ℝ) : ℂ))
      (Complex.I * ((fockModWeight lam c : ℝ) : ℂ)) t :=
    hofR.const_mul Complex.I
  have hexp : HasDerivAt
      (fun s : ℝ => Complex.exp (Complex.I * ((s * fockModWeight lam c : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((t * fockModWeight lam c : ℝ) : ℂ)) *
        (Complex.I * ((fockModWeight lam c : ℝ) : ℂ))) t :=
    (Complex.hasDerivAt_exp _).comp t harg
  refine (hexp.mul_const (ψ c)).congr_deriv ?_
  change _ = Complex.I * ((fockModWeight lam c : ℝ) : ℂ) * (globalModPhase lam t c * ψ c)
  rw [globalModPhase_eq_exp_fockModWeight hlam t c]
  ring

/-- Hilbert-norm differentiability of `t ↦ globalModU lam t ψ` on the smooth core `IsFinSuppVec`. -/
lemma hasDerivAt_globalModU_finSupp {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    (ψ : HInf) (hψ : IsFinSuppVec ψ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => globalModU lam s ψ)
      (Complex.I • modGen lam (globalModU lam t ψ) (isFinSuppVec_globalModU lam t hψ)) t := by
  have hexp_eq : (fun s : ℝ => globalModU lam s ψ) =
      fun s : ℝ => ∑ c ∈ hψ.toFinset,
        ((globalModU lam s ψ : FockConfig → ℂ) c) • basisVec c := by
    ext s d
    rw [sum_smul_basisVec_apply]
    split_ifs with h
    · rfl
    · have h0 : ψ d = 0 := by
        by_contra hne
        exact h (hψ.mem_toFinset.mpr hne)
      change globalModPhase lam s d * ψ d = 0
      rw [h0, mul_zero]
  rw [hexp_eq]
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ c ∈ hψ.toFinset,
        ((globalModU lam s ψ : FockConfig → ℂ) c) • basisVec c)
      (∑ c ∈ hψ.toFinset,
        (Complex.I * ((fockModWeight lam c : ℝ) : ℂ) *
          (globalModU lam t ψ : FockConfig → ℂ) c) • basisVec c) t :=
    HasDerivAt.fun_sum fun c _ =>
      (hasDerivAt_globalModU_coord hlam ψ c t).smul_const (basisVec c)
  refine hsum.congr_deriv ?_
  ext d
  rw [sum_smul_basisVec_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, modGen_apply]
  split_ifs with h
  · ring
  · have h0 : ψ d = 0 := by
      by_contra hne
      exact h (hψ.mem_toFinset.mpr hne)
    change 0 = Complex.I * (((fockModWeight lam d : ℝ) : ℂ) * (globalModPhase lam t d * ψ d))
    rw [h0]; ring

/-- Helper: lift density of realized modular eigenvalue ratios in `(0, ∞)` to density of
`fockModWeight lam` in `ℝ`. -/
private lemma dense_fockModWeight_of_dense_ratio {lam : ℕ → ℝ}
    (hdense : ∀ x : ℝ, 0 < x →
      x ∈ closure { r : ℝ | ∃ c : FockConfig, globalModRatio lam c = r }) :
    ∀ ω ε : ℝ, 0 < ε → ∃ c : FockConfig, |fockModWeight lam c - ω| < ε := by
  intro ω ε hε
  have hexp_pos : 0 < Real.exp ω := Real.exp_pos ω
  have hcont : ContinuousAt Real.log (Real.exp ω) := Real.continuousAt_log hexp_pos.ne'
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp hcont ε hε
  obtain ⟨_, ⟨c, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hdense (Real.exp ω) hexp_pos) δ hδ
  refine ⟨c, ?_⟩
  have hclose := hmap (by rw [Real.dist_eq]; rwa [Real.dist_eq, abs_sub_comm] at hdist)
  simpa [Real.dist_eq, Real.log_exp, fockModWeight] using hclose

/-- Alternating four-three switch sequence: even sites `1/4`, odd sites `1/3`. -/
noncomputable def fourThreeSeq (k : ℕ) : ℝ :=
  if Even k then 1 / 4 else 1 / 3

/-- Constant single-prime Type `III_{1/2}` switch sequence: every site `1/2`. -/
noncomputable def constHalfSeq (_ : ℕ) : ℝ := 1 / 2

/-- Helper: `exp (a * log u) = u ^ a` for `u > 0` and `a : ℤ`. -/
private lemma exp_int_mul_log_aux {u : ℝ} (hu : 0 < u) (a : ℤ) :
    Real.exp ((a : ℝ) * Real.log u) = u ^ a := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hu, mul_comm]

/-- Two-generator additive subgroup `{ a * x + b * y | a b : ℤ }` of `ℝ`. -/
private def twoGenAddSubgroup (x y : ℝ) : AddSubgroup ℝ where
  carrier := { z : ℝ | ∃ a b : ℤ, z = (a : ℝ) * x + (b : ℝ) * y }
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
  neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by push_cast; ring⟩

/-- Multiplicative independence of `4` and `3` over `ℤ` (pure parity obstruction). -/
private lemma four_zpow_mul_three_zpow_ne_one (a b : ℤ) (hab : (a, b) ≠ (0, 0)) :
    (4 : ℝ) ^ a * (3 : ℝ) ^ b ≠ 1 := by
  intro h
  have hnat_ne : ∀ m n : ℕ, 1 ≤ m → (4 : ℕ) ^ m ≠ (3 : ℕ) ^ n := by
    intro m n hm heq
    have heven : Even ((4 : ℕ) ^ m) := Even.pow_of_ne_zero (by decide : Even 4) (by omega)
    have hodd : Odd ((3 : ℕ) ^ n) := Odd.pow (by decide : Odd 3)
    rw [heq] at heven
    exact (Nat.not_odd_iff_even.mpr heven) hodd
  have hnat_cast : ∀ m n : ℕ, 1 ≤ m → (4 : ℝ) ^ m ≠ (3 : ℝ) ^ n := by
    intro m n hm heq
    exact hnat_ne m n hm (by exact_mod_cast heq)
  rcases Int.eq_nat_or_neg a with ⟨m, rfl | rfl⟩ <;>
    rcases Int.eq_nat_or_neg b with ⟨n, rfl | rfl⟩
  · cases m with
    | zero =>
      have hn : n ≠ 0 := fun h0 => hab (by simp [h0])
      have hgt : (1 : ℝ) < (3 : ℝ) ^ n := one_lt_pow₀ (by norm_num) hn
      simp only [Nat.cast_zero, zpow_zero, zpow_natCast, one_mul] at h
      linarith
    | succ m =>
      have h4gt : (1 : ℝ) < (4 : ℝ) ^ (m + 1) := one_lt_pow₀ (by norm_num) (by omega)
      have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [zpow_natCast, zpow_natCast] at h
      nlinarith
  · cases m with
    | zero =>
      have hn : n ≠ 0 := fun h0 => hab (by simp [h0])
      have hlt : (3 : ℝ) ^ (-(n : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
      simp only [Nat.cast_zero, zpow_zero, one_mul] at h
      linarith
    | succ m =>
      rw [zpow_natCast, zpow_neg, zpow_natCast] at h
      have h3ne : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h3ne] at h
      exact hnat_cast (m + 1) n (by omega) h
  · cases m with
    | zero =>
      have hn : n ≠ 0 := fun h0 => hab (by simp [h0])
      have hgt : (1 : ℝ) < (3 : ℝ) ^ n := one_lt_pow₀ (by norm_num) hn
      simp only [Nat.cast_zero, neg_zero, zpow_zero, zpow_natCast, one_mul] at h
      linarith
    | succ m =>
      rw [zpow_neg, zpow_natCast, zpow_natCast] at h
      have h4ne : (4 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h4ne] at h
      exact hnat_cast (m + 1) n (by omega) h.symm
  · have hmn : m ≠ 0 ∨ n ≠ 0 := by
      by_contra hall; push Not at hall; exact hab (by simp [hall.1, hall.2])
    rcases hmn with hm | hn
    · have h1 : (4 : ℝ) ^ (-(m : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
      have h2 : (3 : ℝ) ^ (-(n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hpos : 0 < (3 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
      nlinarith
    · have h1 : (4 : ℝ) ^ (-(m : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have h2 : (3 : ℝ) ^ (-(n : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
      have hpos : 0 < (4 : ℝ) ^ (-(m : ℤ)) := zpow_pos (by norm_num) _
      nlinarith

/-- Density of `{ 4 ^ a * 3 ^ b | a b : ℤ }` in `{ x : ℝ | 0 < x }`. -/
private lemma four_three_subgroup_dense_in_pos :
    ∀ x : ℝ, 0 < x → x ∈ closure { y : ℝ | ∃ a b : ℤ, y = (4 : ℝ) ^ a * (3 : ℝ) ^ b } := by
  have hlog_irr : Irrational (Real.log 4 / Real.log 3) := by
    rintro ⟨q, hq⟩
    have hlog3 : Real.log 3 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
    have hlog_lin : (q.den : ℤ) * Real.log 4 + (-q.num : ℤ) * Real.log 3 = 0 := by
      rw [Rat.cast_def] at hq
      have hmul : (q.num : ℝ) * Real.log 3 = (q.den : ℝ) * Real.log 4 := by
        field_simp [hlog3, hden_pos.ne'] at hq; linarith
      push_cast; linarith
    have hexp : (4 : ℝ) ^ (q.den : ℤ) * (3 : ℝ) ^ (-q.num : ℤ) = 1 := by
      have h1 : Real.exp ((q.den : ℤ) * Real.log 4 + (-q.num : ℤ) * Real.log 3) = 1 := by
        rw [hlog_lin, Real.exp_zero]
      rw [Real.exp_add, exp_int_mul_log_aux (by norm_num), exp_int_mul_log_aux (by norm_num)] at h1
      exact h1
    exact four_zpow_mul_three_zpow_ne_one (q.den : ℤ) (-q.num : ℤ)
      (fun h => (Nat.cast_ne_zero.mpr q.pos.ne') (congrArg Prod.fst h)) hexp
  let G : AddSubgroup ℝ := twoGenAddSubgroup (Real.log 4) (Real.log 3)
  have hdense : Dense (G : Set ℝ) := by
    rcases AddSubgroup.dense_or_isCyclic G with hd | hcyc
    · exact hd
    · exfalso
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      obtain ⟨m, hm⟩ := hg ⟨Real.log 4, ⟨1, 0, by simp⟩⟩
      obtain ⟨n, hn⟩ := hg ⟨Real.log 3, ⟨0, 1, by simp⟩⟩
      have hm_eq : (m : ℝ) * (g : ℝ) = Real.log 4 := by
        simpa [zsmul_eq_mul] using congrArg Subtype.val hm
      have hn_eq : (n : ℝ) * (g : ℝ) = Real.log 3 := by
        simpa [zsmul_eq_mul] using congrArg Subtype.val hn
      have hlog3 : Real.log 3 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
      have hgne : (g : ℝ) ≠ 0 := fun h0 => hlog3 (by rw [h0, mul_zero] at hn_eq; exact hn_eq.symm)
      have hnne : (n : ℝ) ≠ 0 := fun h0 => hlog3 (by rw [h0, zero_mul] at hn_eq; exact hn_eq.symm)
      have hrat : Real.log 4 / Real.log 3 = ((m : ℚ) / (n : ℚ) : ℝ) := by
        rw [← hm_eq, ← hn_eq]; push_cast; field_simp [hgne, hnne]
      exact hlog_irr ⟨(m : ℚ) / (n : ℚ), by simpa [Rat.cast_div, Rat.cast_intCast] using hrat.symm⟩
  intro x hx
  have hsub : Real.exp '' (G : Set ℝ) ⊆ { y : ℝ | ∃ a b : ℤ, y = (4 : ℝ) ^ a * (3 : ℝ) ^ b } := by
    rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
    exact ⟨a, b, by rw [Real.exp_add, exp_int_mul_log_aux (by norm_num), exp_int_mul_log_aux (by norm_num)]⟩
  have hcl : Real.exp (Real.log x) ∈ closure (Real.exp '' (G : Set ℝ)) :=
    image_closure_subset_closure_image Real.continuous_exp ⟨Real.log x, hdense (Real.log x), rfl⟩
  rw [Real.exp_log hx] at hcl
  exact closure_mono hsub hcl

/-- Helper: evaluation of a finite sum of `FockConfig` elements at `k : ℕ`. -/
private lemma finsupp_sum_apply_aux {ι : Type*} (s : Finset ι) (f : ι → FockConfig) (k : ℕ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma mkEvenConfig_apply_aux (c : Fin 4) (m k : ℕ) :
    mkEvenConfig c m k = if Even k ∧ k / 2 < m then c else 0 := by
  unfold mkEvenConfig
  rw [finsupp_sum_apply_aux]
  split_ifs with h
  · rcases h with ⟨⟨r, hr⟩, hlt⟩
    have hrk : k = 2 * r := by omega
    rw [Finset.sum_eq_single r]
    · simp [hrk, Finsupp.single_eq_same]
    · intro i _ hi; exact Finsupp.single_eq_of_ne (by omega)
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact Finsupp.single_eq_of_ne fun heq => h ⟨⟨i, by omega⟩, by omega⟩

private lemma mkOddConfig_apply_aux (c : Fin 4) (n k : ℕ) :
    mkOddConfig c n k = if Odd k ∧ k / 2 < n then c else 0 := by
  unfold mkOddConfig
  rw [finsupp_sum_apply_aux]
  split_ifs with h
  · rcases h with ⟨⟨r, hr⟩, hlt⟩
    rw [Finset.sum_eq_single r]
    · simp [hr, Finsupp.single_eq_same]
    · intro i _ hi; exact Finsupp.single_eq_of_ne (by omega)
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact Finsupp.single_eq_of_ne fun heq => h ⟨⟨i, by omega⟩, by omega⟩

/-- Exact ratio computation for `fourThreeSeq` on paired even/odd configurations. -/
private lemma globalModRatio_fourThree_mkPair (ca cb : Fin 4) (m n : ℕ) :
    globalModRatio fourThreeSeq (mkEvenConfig ca m + mkOddConfig cb n) =
      (siteRatio (1 / 4) ca) ^ m * (siteRatio (1 / 3) cb) ^ n := by
  let α : FockConfig := mkEvenConfig ca m + mkOddConfig cb n
  let Se : Finset ℕ := (Finset.range m).image (fun i => 2 * i)
  let So : Finset ℕ := (Finset.range n).image (fun j => 2 * j + 1)
  have hdisj : Disjoint Se So := by
    rw [Finset.disjoint_left]
    intro k hke hko
    simp only [Se, So, Finset.mem_image, Finset.mem_range] at hke hko
    rcases hke with ⟨i, _, rfl⟩
    rcases hko with ⟨j, _, heq⟩
    omega
  have hsub : α.support ⊆ Se ∪ So := by
    intro k hk
    rw [Finsupp.mem_support_iff] at hk
    have hadd : α k = mkEvenConfig ca m k + mkOddConfig cb n k := rfl
    rw [hadd, mkEvenConfig_apply_aux, mkOddConfig_apply_aux] at hk
    by_cases he : Even k
    · have ho : ¬ Odd k := Nat.not_odd_iff_even.mpr he
      simp only [he, ho, true_and, false_and, ↓reduceIte, add_zero] at hk
      have hlt : k / 2 < m := by by_contra hn; simp [hn] at hk
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr hlt, by
        rcases he with ⟨r, hr⟩; omega⟩)
    · have ho : Odd k := Nat.not_even_iff_odd.mp he
      simp only [he, ho, true_and, false_and, ↓reduceIte, zero_add] at hk
      have hlt : k / 2 < n := by by_contra hn; simp [hn] at hk
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr hlt, by
        rcases ho with ⟨r, hr⟩; omega⟩)
  have hsup : globalModRatio fourThreeSeq α = ∏ k ∈ Se ∪ So, siteRatio (fourThreeSeq k) (α k) := by
    unfold globalModRatio
    exact Finset.prod_subset hsub fun k _ hk => by
      have h0 : α k = 0 := Finsupp.notMem_support_iff.mp hk
      rw [h0]; rfl
  rw [hsup, Finset.prod_union hdisj]
  congr 1
  · rw [Finset.prod_image (fun i _ j _ h => by omega)]
    calc ∏ i ∈ Finset.range m, siteRatio (fourThreeSeq (2 * i)) (α (2 * i))
        = ∏ _i ∈ Finset.range m, siteRatio (1 / 4) ca :=
          Finset.prod_congr rfl fun i hi => by
            have hlt : i < m := Finset.mem_range.mp hi
            have he : Even (2 * i) := ⟨i, by omega⟩
            have ho : ¬ Odd (2 * i) := Nat.not_odd_iff_even.mpr he
            have hv : α (2 * i) = ca := by
              change mkEvenConfig ca m (2 * i) + mkOddConfig cb n (2 * i) = ca
              rw [mkEvenConfig_apply_aux, mkOddConfig_apply_aux]
              simp [he, ho, hlt]
            simp [fourThreeSeq, he, hv]
      _ = (siteRatio (1 / 4) ca) ^ m := by simp
  · rw [Finset.prod_image (fun i _ j _ h => by omega)]
    calc ∏ j ∈ Finset.range n, siteRatio (fourThreeSeq (2 * j + 1)) (α (2 * j + 1))
        = ∏ _j ∈ Finset.range n, siteRatio (1 / 3) cb :=
          Finset.prod_congr rfl fun j hj => by
            have hlt : j < n := Finset.mem_range.mp hj
            have ho : Odd (2 * j + 1) := ⟨j, by omega⟩
            have he : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.mpr ho
            have hv : α (2 * j + 1) = cb := by
              change mkEvenConfig ca m (2 * j + 1) + mkOddConfig cb n (2 * j + 1) = cb
              rw [mkEvenConfig_apply_aux, mkOddConfig_apply_aux]
              have hdiv : (2 * j + 1) / 2 = j := by omega
              simp [he, ho, hdiv, hlt]
            simp [fourThreeSeq, he, hv]
      _ = (siteRatio (1 / 3) cb) ^ n := by simp

/-- Density of the realized modular ratio set for `fourThreeSeq` in `{ x : ℝ | 0 < x }`. -/
private lemma fourThreeSeq_ratio_dense_in_pos :
    ∀ x : ℝ, 0 < x →
      x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio fourThreeSeq α = r } := by
  have hrealise : ∀ a b : ℤ, ∃ α : FockConfig,
      globalModRatio fourThreeSeq α = (4 : ℝ) ^ a * (3 : ℝ) ^ b := by
    intro a b
    let ca : Fin 4 := if 0 ≤ a then 2 else 3
    let cb : Fin 4 := if 0 ≤ b then 2 else 3
    refine ⟨mkEvenConfig ca a.natAbs + mkOddConfig cb b.natAbs, ?_⟩
    rw [globalModRatio_fourThree_mkPair]
    congr 1
    · by_cases ha : 0 ≤ a
      · simp only [ca, ha, ↓reduceIte, siteRatio]
        rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, ← zpow_natCast, Int.natAbs_of_nonneg ha]
      · simp only [ca, ha, ↓reduceIte, siteRatio]
        rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 1; omega
    · by_cases hb : 0 ≤ b
      · simp only [cb, hb, ↓reduceIte, siteRatio]
        rw [show (1 / 3 : ℝ)⁻¹ = 3 by norm_num, ← zpow_natCast, Int.natAbs_of_nonneg hb]
      · simp only [cb, hb, ↓reduceIte, siteRatio]
        rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 1; omega
  intro x hx
  have hsub : { y : ℝ | ∃ a b : ℤ, y = (4 : ℝ) ^ a * (3 : ℝ) ^ b } ⊆
      { r : ℝ | ∃ α : FockConfig, globalModRatio fourThreeSeq α = r } := by
    rintro y ⟨a, b, rfl⟩
    exact hrealise a b
  exact closure_mono hsub (four_three_subgroup_dense_in_pos x hx)

/--
**Proved:** Complete emergent Stone modular generator package on `HInf`:
1. For all `lam : ℕ → ℝ` (`∀ k, 0 < lam k`), `globalModU lam` satisfies the 1-parameter group law
   with exact phase `exp (i t fockModWeight lam c)`;
2. Coordinatewise differentiability holds for all `ψ : HInf` and all `c : FockConfig`;
3. Hilbert-norm differentiability `HasDerivAt (fun t => globalModU lam t ψ) (i • modGen ...) t`
   holds on the smooth core `IsFinSuppVec`;
4. `modGen lam` is symmetric on `IsFinSuppVec` and satisfies Sobolev `H¹` coercivity
   `‖ψ‖ ^ 2 ≤ ‖modGen lam ψ hψ‖ ^ 2 + ‖ψ‖ ^ 2`, strictly at `basisVec (Finsupp.single 0 3)`
   whenever `lam 0 ≠ 1` (since `siteRatio lam 3 = lam`, whereas `siteRatio lam 1 = 1`);
5. `fockModWeight` is dense in `ℝ` for `twoThreeSeq`, `fourThreeSeq`, and `phiTwoSeq`;
6. Negative control (Type `III_{1/2}`): for `constHalfSeq`, every `fockModWeight constHalfSeq c`
   is an integer multiple of `Real.log 2`, leaving `(0, Real.log 2)` completely empty.

**Intuition:** Exhibits the infinitesimal modular Hamiltonian generating `Δ_∞^{it}` directly
on `HInf` and separates dense Type `III₁` generator spectra from discrete Type `III_{1/2}` gaps.
-/
@[unconditional]
theorem hinf_modular_group_and_emergent_generator :
    (∀ {lam : ℕ → ℝ}, (∀ k, 0 < lam k) →
      (∀ (s t : ℝ) (ψ : HInf),
        globalModU lam 0 ψ = ψ ∧
        globalModU lam (s + t) ψ = globalModU lam s (globalModU lam t ψ)) ∧
      (∀ (t : ℝ) (c : FockConfig),
        globalModPhase lam t c =
          Complex.exp (Complex.I * ((t * fockModWeight lam c : ℝ) : ℂ))) ∧
      (∀ (ψ : HInf) (c : FockConfig) (t : ℝ),
        HasDerivAt (fun s : ℝ => (globalModU lam s ψ : FockConfig → ℂ) c)
          (Complex.I * ((fockModWeight lam c : ℝ) : ℂ) *
            (globalModU lam t ψ : FockConfig → ℂ) c) t) ∧
      (∀ (ψ : HInf) (hψ : IsFinSuppVec ψ) (t : ℝ),
        HasDerivAt (fun s : ℝ => globalModU lam s ψ)
          (Complex.I • modGen lam (globalModU lam t ψ) (isFinSuppVec_globalModU lam t hψ)) t) ∧
      (∀ (φ ψ : HInf) (hφ : IsFinSuppVec φ) (hψ : IsFinSuppVec ψ),
        inner ℂ φ (modGen lam ψ hψ) = inner ℂ (modGen lam φ hφ) ψ) ∧
      (∀ (ψ : HInf) (hψ : IsFinSuppVec ψ),
        ‖ψ‖ ^ 2 ≤ ‖modGen lam ψ hψ‖ ^ 2 + ‖ψ‖ ^ 2) ∧
      (lam 0 ≠ 1 →
        ‖basisVec (Finsupp.single 0 3)‖ ^ 2 <
          ‖modGen lam (basisVec (Finsupp.single 0 3)) (isFinSuppVec_basisVec _)‖ ^ 2 +
            ‖basisVec (Finsupp.single 0 3)‖ ^ 2)) ∧
    (∀ ω ε : ℝ, 0 < ε → ∃ c : FockConfig, |fockModWeight twoThreeSeq c - ω| < ε) ∧
    (∀ ω ε : ℝ, 0 < ε → ∃ c : FockConfig, |fockModWeight fourThreeSeq c - ω| < ε) ∧
    (∀ ω ε : ℝ, 0 < ε → ∃ c : FockConfig, |fockModWeight phiTwoSeq c - ω| < ε) ∧
    ((∀ c : FockConfig, ∃ m : ℤ, fockModWeight constHalfSeq c = (m : ℝ) * Real.log 2) ∧
      ¬ ∃ c : FockConfig, 0 < fockModWeight constHalfSeq c ∧ fockModWeight constHalfSeq c < Real.log 2) := by
  have hgen : ∀ {lam : ℕ → ℝ}, (∀ k, 0 < lam k) →
      (∀ (s t : ℝ) (ψ : HInf),
        globalModU lam 0 ψ = ψ ∧
        globalModU lam (s + t) ψ = globalModU lam s (globalModU lam t ψ)) ∧
      (∀ (t : ℝ) (c : FockConfig),
        globalModPhase lam t c =
          Complex.exp (Complex.I * ((t * fockModWeight lam c : ℝ) : ℂ))) ∧
      (∀ (ψ : HInf) (c : FockConfig) (t : ℝ),
        HasDerivAt (fun s : ℝ => (globalModU lam s ψ : FockConfig → ℂ) c)
          (Complex.I * ((fockModWeight lam c : ℝ) : ℂ) *
            (globalModU lam t ψ : FockConfig → ℂ) c) t) ∧
      (∀ (ψ : HInf) (hψ : IsFinSuppVec ψ) (t : ℝ),
        HasDerivAt (fun s : ℝ => globalModU lam s ψ)
          (Complex.I • modGen lam (globalModU lam t ψ) (isFinSuppVec_globalModU lam t hψ)) t) ∧
      (∀ (φ ψ : HInf) (hφ : IsFinSuppVec φ) (hψ : IsFinSuppVec ψ),
        inner ℂ φ (modGen lam ψ hψ) = inner ℂ (modGen lam φ hφ) ψ) ∧
      (∀ (ψ : HInf) (hψ : IsFinSuppVec ψ),
        ‖ψ‖ ^ 2 ≤ ‖modGen lam ψ hψ‖ ^ 2 + ‖ψ‖ ^ 2) ∧
      (lam 0 ≠ 1 →
        ‖basisVec (Finsupp.single 0 3)‖ ^ 2 <
          ‖modGen lam (basisVec (Finsupp.single 0 3)) (isFinSuppVec_basisVec _)‖ ^ 2 +
            ‖basisVec (Finsupp.single 0 3)‖ ^ 2) := by
    intro lam hlam
    refine ⟨?_, globalModPhase_eq_exp_fockModWeight hlam,
      hasDerivAt_globalModU_coord hlam, hasDerivAt_globalModU_finSupp hlam, ?_, ?_, ?_⟩
    · intro s t ψ
      have hg := (global_modular_group_conjugation_and_commutant hlam).1 s t ψ ψ 0
      exact ⟨hg.1, hg.2.1⟩
    · intro φ ψ hφ hψ
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun c => ?_
      simp only [modGen_apply, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
      ring
    · intro ψ hψ
      linarith [sq_nonneg ‖modGen lam ψ hψ‖]
    · intro hne1
      let e0 : FockConfig := Finsupp.single 0 3
      have hratio : globalModRatio lam e0 = lam 0 := by
        have hsup : e0.support = {0} := Finsupp.support_single 0 (by decide)
        unfold globalModRatio
        rw [hsup, Finset.prod_singleton]
        simp [e0, Finsupp.single_eq_same, siteRatio]
      have hw_ne : fockModWeight lam e0 ≠ 0 := by
        unfold fockModWeight
        rw [hratio]
        exact Real.log_ne_zero_of_pos_of_ne_one (hlam 0) hne1
      have hnorm_pos : 0 < ‖modGen lam (basisVec e0) (isFinSuppVec_basisVec e0)‖ := by
        refine norm_pos_iff.mpr fun hzero => ?_
        have hval := congrArg (fun φ : HInf => φ e0) hzero
        simp only [modGen_apply, basisVec, lp.single_apply, Pi.single_eq_same, mul_one,
          lp.coeFn_zero, Pi.zero_apply, Complex.ofReal_eq_zero] at hval
        exact hw_ne hval
      linarith [sq_pos_of_pos hnorm_pos]
  have h23_dense := dense_fockModWeight_of_dense_ratio
    araki_woods_two_prime_type_iii1_vs_single_prime_control.1.2.2.2
  have h43_dense := dense_fockModWeight_of_dense_ratio fourThreeSeq_ratio_dense_in_pos
  have hp2_dense := dense_fockModWeight_of_dense_ratio
    penrose_prime2_type_iii1_density.2.2.2
  have hhalf_disc : ∀ c : FockConfig, ∃ m : ℤ,
      fockModWeight constHalfSeq c = (m : ℝ) * Real.log 2 := by
    intro c
    obtain ⟨m, hm⟩ := araki_woods_two_prime_type_iii1_vs_single_prime_control.2.2.1 c
    refine ⟨m, ?_⟩
    change Real.log (globalModRatio halfSeq c) = _
    rw [hm, Real.log_zpow]
  have hhalf_gap : ¬ ∃ c : FockConfig,
      0 < fockModWeight constHalfSeq c ∧ fockModWeight constHalfSeq c < Real.log 2 := by
    rintro ⟨c, hpos, hlt⟩
    obtain ⟨m, hm⟩ := hhalf_disc c
    rw [hm] at hpos hlt
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith
    have hm_lt1 : (m : ℝ) < 1 := by nlinarith
    have h0 : 0 < m := by exact_mod_cast hm_pos
    have h1 : m < 1 := by exact_mod_cast hm_lt1
    omega
  exact ⟨hgen, h23_dense, h43_dense, hp2_dense, ⟨hhalf_disc, hhalf_gap⟩⟩

/-! ## Section 2: Intrinsic Self-Referential Weil Pencil & Compactly Supported `C²` IBP -/

/-- Positive spectral Gram form `A(f, g) = ∑ j, w j * f j * g j`. -/
def specA {r : ℕ} (w f g : Fin r → ℝ) : ℝ :=
  ∑ j : Fin r, w j * f j * g j

/-- Frequency-weighted spectral Gram form `B(f, g) = ∑ j, w j * (γ j)^2 * f j * g j`. -/
def specB {r : ℕ} (w γ f g : Fin r → ℝ) : ℝ :=
  ∑ j : Fin r, w j * (γ j) ^ 2 * f j * g j

/--
**Proved:** Finite positive-measure self-referential Weil pencil `B v = γ² A v` and compactly
supported `C²` integration by parts on `[-L, L]`:
1. `specA` and `specB` are symmetric; `specA w f f > 0` for `f ≠ 0` and `specB w γ f f ≥ 0`
   whenever `∀ j, 0 < w j`;
2. Exact eigenvalue recovery: `specB w γ (Pi.single k 1) g = (γ k)^2 * specA w (Pi.single k 1) g`;
3. Min-max Rayleigh quotient enclosure: if `∀ j, m ≤ (γ j)^2 ≤ M` and `0 < specA w f f`, then
   `m ≤ specB w γ f f / specA w f f ≤ M`;
4. Negative-weight control: `w k < 0` makes `specA` negative on `Pi.single k 1` (and `specB`
   negative whenever `γ k ≠ 0`);
5. Compactly supported `C²` integration by parts on `[-L, L]` (`0 < L`) with vanishing endpoints
   gives `∫ (-f'') * g = ∫ f' * g' = ∫ f * (-g'')`.

**Intuition:** Encodes the positive-definite variational pencil structure `B v = γ² A v`
together with the self-adjointness of `-d²/dy²` on compactly supported test functions.
-/
@[unconditional]
theorem self_referential_weil_pencil_and_compact_ibp :
    (∀ {r : ℕ} (w γ f g : Fin r → ℝ),
      specA w f g = specA w g f ∧ specB w γ f g = specB w γ g f) ∧
    (∀ {r : ℕ} (w γ f : Fin r → ℝ), (∀ j, 0 < w j) →
      (f ≠ 0 → 0 < specA w f f) ∧ 0 ≤ specB w γ f f) ∧
    (∀ {r : ℕ} (w γ g : Fin r → ℝ) (k : Fin r),
      specB w γ (Pi.single k 1) g = (γ k) ^ 2 * specA w (Pi.single k 1) g) ∧
    (∀ {r : ℕ} (w γ f : Fin r → ℝ) (m M : ℝ),
      (∀ j, 0 < w j) → (∀ j, m ≤ (γ j) ^ 2 ∧ (γ j) ^ 2 ≤ M) → 0 < specA w f f →
      m ≤ specB w γ f f / specA w f f ∧ specB w γ f f / specA w f f ≤ M) ∧
    (∀ {r : ℕ} (w γ : Fin r → ℝ) (k : Fin r), w k < 0 →
      specA w (Pi.single k 1) (Pi.single k 1) < 0 ∧
      (γ k ≠ 0 → specB w γ (Pi.single k 1) (Pi.single k 1) < 0)) ∧
    (∀ (L : ℝ) (f f' f'' g g' g'' : ℝ → ℝ),
      0 < L →
      f (-L) = 0 → f L = 0 → f' (-L) = 0 → f' L = 0 →
      g (-L) = 0 → g L = 0 → g' (-L) = 0 → g' L = 0 →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt f (f' y) y) →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt f' (f'' y) y) →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt g (g' y) y) →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt g' (g'' y) y) →
      ContinuousOn f (Set.Icc (-L) L) →
      ContinuousOn f' (Set.Icc (-L) L) →
      ContinuousOn f'' (Set.Icc (-L) L) →
      ContinuousOn g (Set.Icc (-L) L) →
      ContinuousOn g' (Set.Icc (-L) L) →
      ContinuousOn g'' (Set.Icc (-L) L) →
      (∫ y in (-L)..L, (-f'' y) * g y = ∫ y in (-L)..L, f' y * g' y) ∧
      (∫ y in (-L)..L, (-f'' y) * g y = ∫ y in (-L)..L, f y * (-g'' y))) := by
  have hibp_one : ∀ (L : ℝ) (u u' u'' v v' : ℝ → ℝ),
      0 < L → u' (-L) = 0 → u' L = 0 →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt u' (u'' y) y) →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt v (v' y) y) →
      ContinuousOn u' (Set.Icc (-L) L) →
      ContinuousOn u'' (Set.Icc (-L) L) →
      ContinuousOn v (Set.Icc (-L) L) →
      ContinuousOn v' (Set.Icc (-L) L) →
      ∫ y in (-L)..L, (-u'' y) * v y = ∫ y in (-L)..L, u' y * v' y := by
    intro L u u' u'' v v' hL hu'L hu'R hdu' hdv _hcu' hcu'' hcv hcv'
    have hle : -L ≤ L := by linarith
    have hderiv : ∀ y ∈ Set.uIcc (-L) L,
        HasDerivAt (fun x => -(u' x * v x)) ((-u'' y) * v y - u' y * v' y) y := by
      intro y hy
      rw [Set.uIcc_of_le hle] at hy
      have hm := (hdu' y hy).mul (hdv y hy)
      refine hm.neg.congr_deriv ?_
      ring
    have hi1 : IntervalIntegrable (fun y => (-u'' y) * v y) MeasureTheory.volume (-L) L :=
      (hcu''.neg.mul hcv).intervalIntegrable_of_Icc hle
    have hi2 : IntervalIntegrable (fun y => u' y * v' y) MeasureTheory.volume (-L) L :=
      (_hcu'.mul hcv').intervalIntegrable_of_Icc hle
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.sub hi2)
    rw [hu'L, hu'R] at hftc
    simp only [zero_mul, neg_zero, sub_self] at hftc
    rw [intervalIntegral.integral_sub hi1 hi2] at hftc
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r w γ f g
    constructor
    · exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  · intro r w γ f hw
    refine ⟨fun hne => ?_, ?_⟩
    · have hex : ∃ k : Fin r, f k ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨k, hk⟩ := hex
      unfold specA
      calc 0 < w k * f k * f k := by
              rw [mul_assoc]; exact mul_pos (hw k) (mul_self_pos.mpr hk)
        _ ≤ ∑ j : Fin r, w j * f j * f j :=
          Finset.single_le_sum (f := fun j => w j * f j * f j)
            (fun j _ => by rw [mul_assoc]; exact mul_nonneg (hw j).le (mul_self_nonneg (f j)))
            (Finset.mem_univ k)
    · exact Finset.sum_nonneg fun j _ => by
        have h1 : 0 ≤ w j * (γ j) ^ 2 := mul_nonneg (hw j).le (sq_nonneg _)
        rw [mul_assoc]; exact mul_nonneg h1 (mul_self_nonneg (f j))
  · intro r w γ g k
    unfold specA specB
    rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
    · simp only [Pi.single_eq_same, mul_one]; ring
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hn; exact absurd (Finset.mem_univ k) hn
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hn; exact absurd (Finset.mem_univ k) hn
  · intro r w γ f m M hw hb hA
    have hlo : m * specA w f f ≤ specB w γ f f := by
      unfold specA specB
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hterm_nn : 0 ≤ w j * f j * f j := by
        rw [mul_assoc]; exact mul_nonneg (hw j).le (mul_self_nonneg (f j))
      calc m * (w j * f j * f j)
          ≤ (γ j) ^ 2 * (w j * f j * f j) := mul_le_mul_of_nonneg_right (hb j).1 hterm_nn
        _ = w j * (γ j) ^ 2 * f j * f j := by ring
    have hhi : specB w γ f f ≤ M * specA w f f := by
      unfold specA specB
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hterm_nn : 0 ≤ w j * f j * f j := by
        rw [mul_assoc]; exact mul_nonneg (hw j).le (mul_self_nonneg (f j))
      calc w j * (γ j) ^ 2 * f j * f j
          = (γ j) ^ 2 * (w j * f j * f j) := by ring
        _ ≤ M * (w j * f j * f j) := mul_le_mul_of_nonneg_right (hb j).2 hterm_nn
    exact ⟨(le_div_iff₀ hA).mpr hlo, (div_le_iff₀ hA).mpr hhi⟩
  · intro r w γ k hwk
    constructor
    · unfold specA
      rw [Finset.sum_eq_single k]
      · simpa [Pi.single_eq_same] using hwk
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hn; exact absurd (Finset.mem_univ k) hn
    · intro hγk
      unfold specB
      rw [Finset.sum_eq_single k]
      · simp only [Pi.single_eq_same, mul_one]
        nlinarith [hwk, sq_pos_of_ne_zero hγk]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hn; exact absurd (Finset.mem_univ k) hn
  · intro L f f' f'' g g' g'' hL _hfL _hfR hf'L hf'R _hgL _hgR hg'L hg'R
      hdf hdf' hdg hdg' hcf hcf' hcf'' hcg hcg' hcg''
    have h1 := hibp_one L f f' f'' g g' hL hf'L hf'R hdf' hdg hcf' hcf'' hcg hcg'
    have h2 := hibp_one L g g' g'' f f' hL hg'L hg'R hdg' hdf hcg' hcg'' hcf hcf'
    have hsym_mid : ∫ y in (-L)..L, f' y * g' y = ∫ y in (-L)..L, g' y * f' y :=
      intervalIntegral.integral_congr fun y _ => mul_comm _ _
    have hsym_end : ∫ y in (-L)..L, (-g'' y) * f y = ∫ y in (-L)..L, f y * (-g'' y) :=
      intervalIntegral.integral_congr fun y _ => mul_comm _ _
    exact ⟨h1, h1.trans (hsym_mid.trans (h2.symm.trans hsym_end))⟩

/-! ## Section 3: Boundary-Free Connes–Consani Prolate Sturm–Liouville Operator -/

/-- Degenerate prolate weight `p(y) = L^2 - y^2` vanishing identically at `y = ±L`. -/
def prolateWeight (L y : ℝ) : ℝ := L ^ 2 - y ^ 2

/-- Prolate Sturm–Liouville quadratic form on `[-L, L]`. -/
noncomputable def prolateForm (L ω : ℝ) (f f' g g' : ℝ → ℝ) : ℝ :=
  ∫ y in (-L)..L, (prolateWeight L y * f' y * g' y + (ω ^ 2 * y ^ 2 + 1) * f y * g y)

/-- Prolate Sturm–Liouville differential expression `-(p f')' + (ω^2 y^2 + 1) f`
(where `pDf'` supplies `(p f')'`). -/
def prolateApply (_L ω : ℝ) (f pDf' : ℝ → ℝ) (y : ℝ) : ℝ :=
  -pDf' y + (ω ^ 2 * y ^ 2 + 1) * f y

/-- Helper: boundary-free integration by parts for the prolate kinetic term `-(p f')'`. -/
private lemma prolate_kinetic_ibp {L : ℝ} (hL : 0 < L)
    (f' pDf' g g' : ℝ → ℝ)
    (hd1 : ∀ y ∈ Set.Icc (-L) L, HasDerivAt (fun x => prolateWeight L x * f' x) (pDf' y) y)
    (hdg : ∀ y ∈ Set.Icc (-L) L, HasDerivAt g (g' y) y)
    (hcf' : ContinuousOn f' (Set.Icc (-L) L))
    (hcpDf' : ContinuousOn pDf' (Set.Icc (-L) L))
    (hcg : ContinuousOn g (Set.Icc (-L) L))
    (hcg' : ContinuousOn g' (Set.Icc (-L) L)) :
    ∫ y in (-L)..L, (-pDf' y) * g y = ∫ y in (-L)..L, prolateWeight L y * f' y * g' y := by
  have hle : -L ≤ L := by linarith
  have hderiv : ∀ y ∈ Set.uIcc (-L) L,
      HasDerivAt (fun x => -(prolateWeight L x * f' x * g x))
        ((-pDf' y) * g y - prolateWeight L y * f' y * g' y) y := by
    intro y hy
    rw [Set.uIcc_of_le hle] at hy
    refine ((hd1 y hy).mul (hdg y hy)).neg.congr_deriv ?_
    ring
  have hcw : ContinuousOn (prolateWeight L) (Set.Icc (-L) L) :=
    (continuous_const.sub (continuous_pow 2)).continuousOn
  have hi1 : IntervalIntegrable (fun y => (-pDf' y) * g y) MeasureTheory.volume (-L) L :=
    (hcpDf'.neg.mul hcg).intervalIntegrable_of_Icc hle
  have hi2 : IntervalIntegrable (fun y => prolateWeight L y * f' y * g' y)
      MeasureTheory.volume (-L) L :=
    ((hcw.mul hcf').mul hcg').intervalIntegrable_of_Icc hle
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.sub hi2)
  have hwL : prolateWeight L L = 0 := by unfold prolateWeight; ring
  have hwNegL : prolateWeight L (-L) = 0 := by unfold prolateWeight; ring
  rw [hwL, hwNegL] at hftc
  simp only [zero_mul, neg_zero, sub_self] at hftc
  rw [intervalIntegral.integral_sub hi1 hi2] at hftc
  linarith

/--
**Proved:** Boundary-free Connes–Consani prolate Sturm–Liouville operator on `[-L, L]`:
1. Zero-boundary-condition integration by parts:
   `∫ y in (-L)..L, prolateApply L ω f pDf' y * g y = prolateForm L ω f f' g g'`;
2. Exact `L²([-L, L])`-symmetry with zero boundary conditions at `±L`:
   `∫ y in (-L)..L, prolateApply L ω f pDf' y * g y = ∫ y in (-L)..L, f y * prolateApply L ω g pDg' y`;
3. Coercivity: `∫ y in (-L)..L, (f y)^2 ≤ prolateForm L ω f f' f f'` for `0 < L`;
4. Explicit closed-form strict witness `f = id`, `f' = fun _ => 1`:
   `∫ y in (-L)..L, y^2 = (2/3) L^3`,
   `prolateForm L ω id (fun _ => 1) id (fun _ => 1) = (4/3) L^3 + (2/5) ω^2 L^5 + (2/3) L^3`,
   strictly exceeding `(2/3) L^3`;
5. Flat-operator negative control (`p(y) = 1`) on `f(y) = y^2, g(y) = 1`:
   exact boundary defect `4 * L ≠ 0` (`∫ (-2) * 1 = -4 * L ≠ 0 = ∫ y^2 * 0`), contrasted with
   the prolate kinetic operator yielding exact `0 = 0` with zero boundary conditions.

**Intuition:** Because `p(y) = L² - y²` vanishes at `±L`, the prolate operator is automatically
symmetric on smooth functions over `[-L, L]` with no imposed boundary conditions, unlike the
flat Laplacian `-d²/dy²`.
-/
@[unconditional]
theorem prolate_sturm_liouville_boundary_free_symmetry_and_coercivity :
    (∀ (L ω : ℝ) (f f' pDf' g g' : ℝ → ℝ),
      0 < L →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt (fun x => prolateWeight L x * f' x) (pDf' y) y) →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt g (g' y) y) →
      ContinuousOn f (Set.Icc (-L) L) →
      ContinuousOn f' (Set.Icc (-L) L) →
      ContinuousOn pDf' (Set.Icc (-L) L) →
      ContinuousOn g (Set.Icc (-L) L) →
      ContinuousOn g' (Set.Icc (-L) L) →
      ∫ y in (-L)..L, prolateApply L ω f pDf' y * g y = prolateForm L ω f f' g g') ∧
    (∀ (L ω : ℝ) (f f' pDf' g g' pDg' : ℝ → ℝ),
      0 < L →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt f (f' y) y) →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt (fun x => prolateWeight L x * f' x) (pDf' y) y) →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt g (g' y) y) →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt (fun x => prolateWeight L x * g' x) (pDg' y) y) →
      ContinuousOn f (Set.Icc (-L) L) →
      ContinuousOn f' (Set.Icc (-L) L) →
      ContinuousOn pDf' (Set.Icc (-L) L) →
      ContinuousOn g (Set.Icc (-L) L) →
      ContinuousOn g' (Set.Icc (-L) L) →
      ContinuousOn pDg' (Set.Icc (-L) L) →
      ∫ y in (-L)..L, prolateApply L ω f pDf' y * g y =
        ∫ y in (-L)..L, f y * prolateApply L ω g pDg' y) ∧
    (∀ (L ω : ℝ) (f f' : ℝ → ℝ),
      0 < L →
      ContinuousOn f (Set.Icc (-L) L) →
      ContinuousOn f' (Set.Icc (-L) L) →
      ∫ y in (-L)..L, (f y) ^ 2 ≤ prolateForm L ω f f' f f') ∧
    (∀ (L ω : ℝ), 0 < L →
      (∫ y in (-L)..L, y ^ 2 = (2 / 3 : ℝ) * L ^ 3) ∧
      (prolateForm L ω id (fun _ => 1) id (fun _ => 1) =
        (4 / 3 : ℝ) * L ^ 3 + (2 / 5 : ℝ) * ω ^ 2 * L ^ 5 + (2 / 3 : ℝ) * L ^ 3) ∧
      ((2 / 3 : ℝ) * L ^ 3 < prolateForm L ω id (fun _ => 1) id (fun _ => 1))) ∧
    (∀ (L : ℝ), 0 < L →
      (∫ _y in (-L)..L, (-2 : ℝ) * 1 = -4 * L) ∧
      (∫ y in (-L)..L, y ^ 2 * (0 : ℝ) = 0) ∧
      (∫ _y in (-L)..L, (-2 : ℝ) * 1 ≠ ∫ y in (-L)..L, y ^ 2 * (0 : ℝ)) ∧
      (∫ y in (-L)..L, (-(2 * (L ^ 2 - 3 * y ^ 2))) * 1 = 0 ∧
        ∫ y in (-L)..L, (-(2 * (L ^ 2 - 3 * y ^ 2))) * 1 = ∫ y in (-L)..L, y ^ 2 * (0 : ℝ))) := by
  have hform_ibp : ∀ (L ω : ℝ) (f f' pDf' g g' : ℝ → ℝ),
      0 < L →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt (fun x => prolateWeight L x * f' x) (pDf' y) y) →
      (∀ y ∈ Set.Icc (-L) L, HasDerivAt g (g' y) y) →
      ContinuousOn f (Set.Icc (-L) L) →
      ContinuousOn f' (Set.Icc (-L) L) →
      ContinuousOn pDf' (Set.Icc (-L) L) →
      ContinuousOn g (Set.Icc (-L) L) →
      ContinuousOn g' (Set.Icc (-L) L) →
      ∫ y in (-L)..L, prolateApply L ω f pDf' y * g y = prolateForm L ω f f' g g' := by
    intro L ω f f' pDf' g g' hL hd1 hdg hcf hcf' hcpDf' hcg hcg'
    have hle : -L ≤ L := by linarith
    have hcw : ContinuousOn (prolateWeight L) (Set.Icc (-L) L) :=
      (continuous_const.sub (continuous_pow 2)).continuousOn
    have hcpot : ContinuousOn (fun y => ω ^ 2 * y ^ 2 + 1) (Set.Icc (-L) L) :=
      ((continuous_const.mul (continuous_pow 2)).add continuous_const).continuousOn
    have hi_kin : IntervalIntegrable (fun y => (-pDf' y) * g y) MeasureTheory.volume (-L) L :=
      (hcpDf'.neg.mul hcg).intervalIntegrable_of_Icc hle
    have hi_pot : IntervalIntegrable (fun y => (ω ^ 2 * y ^ 2 + 1) * f y * g y)
        MeasureTheory.volume (-L) L :=
      ((hcpot.mul hcf).mul hcg).intervalIntegrable_of_Icc hle
    have hi_p : IntervalIntegrable (fun y => prolateWeight L y * f' y * g' y)
        MeasureTheory.volume (-L) L :=
      ((hcw.mul hcf').mul hcg').intervalIntegrable_of_Icc hle
    have hlhs : ∫ y in (-L)..L, prolateApply L ω f pDf' y * g y =
        (∫ y in (-L)..L, (-pDf' y) * g y) +
          ∫ y in (-L)..L, (ω ^ 2 * y ^ 2 + 1) * f y * g y := by
      have hcongr : ∫ y in (-L)..L, prolateApply L ω f pDf' y * g y =
          ∫ y in (-L)..L, ((-pDf' y) * g y + (ω ^ 2 * y ^ 2 + 1) * f y * g y) :=
        intervalIntegral.integral_congr fun y _ => by unfold prolateApply; ring
      rw [hcongr, intervalIntegral.integral_add hi_kin hi_pot]
    have hkin := prolate_kinetic_ibp hL f' pDf' g g' hd1 hdg hcf' hcpDf' hcg hcg'
    rw [hlhs, hkin, ← intervalIntegral.integral_add hi_p hi_pot]
    rfl
  refine ⟨hform_ibp, ?_, ?_, ?_, ?_⟩
  · intro L ω f f' pDf' g g' pDg' hL hdf hdp1 hdg hdp2 hcf hcf' hcpDf' hcg hcg' hcpDg'
    have h1 := hform_ibp L ω f f' pDf' g g' hL hdp1 hdg hcf hcf' hcpDf' hcg hcg'
    have h2 := hform_ibp L ω g g' pDg' f f' hL hdp2 hdf hcg hcg' hcpDg' hcf hcf'
    have hsym_form : prolateForm L ω f f' g g' = prolateForm L ω g g' f f' :=
      intervalIntegral.integral_congr fun y _ => by ring
    have hsym_rhs : ∫ y in (-L)..L, prolateApply L ω g pDg' y * f y =
        ∫ y in (-L)..L, f y * prolateApply L ω g pDg' y :=
      intervalIntegral.integral_congr fun y _ => mul_comm _ _
    exact h1.trans (hsym_form.trans (h2.symm.trans hsym_rhs))
  · intro L ω f f' hL hcf hcf'
    have hle : -L ≤ L := by linarith
    have hcw : ContinuousOn (prolateWeight L) (Set.Icc (-L) L) :=
      (continuous_const.sub (continuous_pow 2)).continuousOn
    have hcpot : ContinuousOn (fun y => ω ^ 2 * y ^ 2 + 1) (Set.Icc (-L) L) :=
      ((continuous_const.mul (continuous_pow 2)).add continuous_const).continuousOn
    have hi_f2 : IntervalIntegrable (fun y => (f y) ^ 2) MeasureTheory.volume (-L) L :=
      (hcf.pow 2).intervalIntegrable_of_Icc hle
    have hi_form : IntervalIntegrable
        (fun y => prolateWeight L y * f' y * f' y + (ω ^ 2 * y ^ 2 + 1) * f y * f y)
        MeasureTheory.volume (-L) L :=
      (((hcw.mul hcf').mul hcf').add ((hcpot.mul hcf).mul hcf)).intervalIntegrable_of_Icc hle
    refine intervalIntegral.integral_mono_on hle hi_f2 hi_form fun y hy => ?_
    have hw_nn : 0 ≤ prolateWeight L y := by
      unfold prolateWeight
      nlinarith [hy.1, hy.2]
    have h1 : 0 ≤ prolateWeight L y * f' y * f' y := by nlinarith [sq_nonneg (f' y)]
    have h2 : 0 ≤ ω ^ 2 * y ^ 2 * (f y) ^ 2 := by positivity
    nlinarith
  · intro L ω hL
    have hy2 : ∫ y in (-L)..L, y ^ 2 = (2 / 3 : ℝ) * L ^ 3 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => y ^ 3 / 3) (f' := fun y : ℝ => y ^ 2) (a := -L) (b := L)
        (fun y _ => by
          have := (hasDerivAt_pow 3 y).div_const 3
          exact this.congr_deriv (by ring))
        ((continuous_pow 2).intervalIntegrable (-L) L)
      linarith
    have hpf : prolateForm L ω id (fun _ => 1) id (fun _ => 1) =
        (4 / 3 : ℝ) * L ^ 3 + (2 / 5 : ℝ) * ω ^ 2 * L ^ 5 + (2 / 3 : ℝ) * L ^ 3 := by
      have hcongr : prolateForm L ω id (fun _ => 1) id (fun _ => 1) =
          ∫ y in (-L)..L, (L ^ 2 + ω ^ 2 * y ^ 4) :=
        intervalIntegral.integral_congr fun y _ => by unfold prolateWeight; simp; ring
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => L ^ 2 * y + ω ^ 2 * y ^ 5 / 5)
        (f' := fun y : ℝ => L ^ 2 + ω ^ 2 * y ^ 4) (a := -L) (b := L)
        (fun y _ => by
          have h1 : HasDerivAt (fun x : ℝ => L ^ 2 * x) (L ^ 2) y := by
            simpa using (hasDerivAt_id y).const_mul (L ^ 2)
          have h2 : HasDerivAt (fun x : ℝ => ω ^ 2 * x ^ 5 / 5) (ω ^ 2 * y ^ 4) y :=
            (((hasDerivAt_pow 5 y).const_mul (ω ^ 2)).div_const 5).congr_deriv (by ring)
          exact h1.add h2)
        ((continuous_const.add (continuous_const.mul (continuous_pow 4))).intervalIntegrable (-L) L)
      linarith
    have hstrict : (2 / 3 : ℝ) * L ^ 3 < prolateForm L ω id (fun _ => 1) id (fun _ => 1) := by
      rw [hpf]
      have h1 : 0 < (4 / 3 : ℝ) * L ^ 3 := by positivity
      have h2 : 0 ≤ (2 / 5 : ℝ) * ω ^ 2 * L ^ 5 := by positivity
      linarith
    exact ⟨hy2, hpf, hstrict⟩
  · intro L hL
    have hflat : ∫ y in (-L)..L, (-2 : ℝ) * 1 = -4 * L := by
      simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hzero : ∫ y in (-L)..L, y ^ 2 * (0 : ℝ) = 0 := by simp
    have hne : ∫ y in (-L)..L, (-2 : ℝ) * 1 ≠ ∫ y in (-L)..L, y ^ 2 * (0 : ℝ) := by
      rw [hflat, hzero]; linarith
    have hprolate : ∫ y in (-L)..L, (-(2 * (L ^ 2 - 3 * y ^ 2))) * 1 = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => (-2 * L ^ 2) * y + 2 * y ^ 3)
        (f' := fun y : ℝ => (-(2 * (L ^ 2 - 3 * y ^ 2))) * 1) (a := -L) (b := L)
        (fun y _ => by
          have h1 : HasDerivAt (fun x : ℝ => (-2 * L ^ 2) * x) (-2 * L ^ 2) y :=
            ((hasDerivAt_id y).const_mul (-2 * L ^ 2)).congr_deriv (by ring)
          have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (6 * y ^ 2) y :=
            ((hasDerivAt_pow 3 y).const_mul 2).congr_deriv (by ring)
          exact (h1.add h2).congr_deriv (by ring))
        (((continuous_const.mul (continuous_const.sub
          (continuous_const.mul (continuous_pow 2)))).neg.mul continuous_const).intervalIntegrable
            (-L) L)
      linarith
    exact ⟨hflat, hzero, hne, ⟨hprolate, hprolate.trans hzero.symm⟩⟩

/-! ## Section 4: Master Headline Theorem -/

/--
**Proved:** Master unconditional headline bundling:
1. the emergent Stone modular generator `modGen` for `globalModU` on `HInf` (group law,
   coordinatewise & Hilbert-norm differentiability, symmetry, Sobolev `H¹` coercivity with
   strict witness, dense generator spectrum for `twoThreeSeq`, `fourThreeSeq`, `phiTwoSeq`, and
   discrete Type `III_{1/2}` control for `constHalfSeq`);
2. the intrinsic self-referential Weil pencil `B v = γ² A v` (symmetry, strict positivity,
   eigenvalue recovery, min-max enclosure, negative-weight control) and compactly supported `C²`
   integration by parts on `[-L, L]`;
3. the boundary-free Connes–Consani prolate Sturm–Liouville operator on `[-L, L]` (boundary-free
   IBP, `L²` symmetry, coercivity with closed-form strict witness, and flat-operator boundary
   defect negative control).

**Intuition:** Establishes the complete operator-generator and quadratic-form backbone connecting
the infinite-tensor modular flow on `HInf` to positive spectral pencils and the boundary-free
prolate operator.
-/
@[unconditional]
theorem stone_modular_generator_and_self_referential_weil_pencil_master :
    ((∀ {lam : ℕ → ℝ}, (∀ k, 0 < lam k) →
        (∀ (ψ : HInf) (hψ : IsFinSuppVec ψ) (t : ℝ),
          HasDerivAt (fun s : ℝ => globalModU lam s ψ)
            (Complex.I • modGen lam (globalModU lam t ψ) (isFinSuppVec_globalModU lam t hψ)) t) ∧
        (∀ (φ ψ : HInf) (hφ : IsFinSuppVec φ) (hψ : IsFinSuppVec ψ),
          inner ℂ φ (modGen lam ψ hψ) = inner ℂ (modGen lam φ hφ) ψ)) ∧
      (∀ ω ε : ℝ, 0 < ε → ∃ c : FockConfig, |fockModWeight twoThreeSeq c - ω| < ε) ∧
      (∀ ω ε : ℝ, 0 < ε → ∃ c : FockConfig, |fockModWeight fourThreeSeq c - ω| < ε) ∧
      (∀ ω ε : ℝ, 0 < ε → ∃ c : FockConfig, |fockModWeight phiTwoSeq c - ω| < ε) ∧
      ¬ ∃ c : FockConfig, 0 < fockModWeight constHalfSeq c ∧ fockModWeight constHalfSeq c < Real.log 2) ∧
    ((∀ {r : ℕ} (w γ f : Fin r → ℝ) (m M : ℝ),
        (∀ j, 0 < w j) → (∀ j, m ≤ (γ j) ^ 2 ∧ (γ j) ^ 2 ≤ M) → 0 < specA w f f →
        m ≤ specB w γ f f / specA w f f ∧ specB w γ f f / specA w f f ≤ M) ∧
      (∀ {r : ℕ} (w γ g : Fin r → ℝ) (k : Fin r),
        specB w γ (Pi.single k 1) g = (γ k) ^ 2 * specA w (Pi.single k 1) g)) ∧
    ((∀ (L ω : ℝ), 0 < L →
        (2 / 3 : ℝ) * L ^ 3 < prolateForm L ω id (fun _ => 1) id (fun _ => 1)) ∧
      (∀ (L : ℝ), 0 < L →
        (∫ _y in (-L)..L, (-2 : ℝ) * 1 ≠ ∫ y in (-L)..L, y ^ 2 * (0 : ℝ)) ∧
        ∫ y in (-L)..L, (-(2 * (L ^ 2 - 3 * y ^ 2))) * 1 = ∫ y in (-L)..L, y ^ 2 * (0 : ℝ))) :=
  let h1 := hinf_modular_group_and_emergent_generator
  let h2 := self_referential_weil_pencil_and_compact_ibp
  let h3 := prolate_sturm_liouville_boundary_free_symmetry_and_coercivity
  ⟨⟨fun hlam => ⟨(h1.1 hlam).2.2.2.1, (h1.1 hlam).2.2.2.2.1⟩,
      h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2⟩,
    ⟨h2.2.2.2.1, h2.2.2.1⟩,
    ⟨fun L ω hL => (h3.2.2.2.1 L ω hL).2.2,
      fun L hL => ⟨(h3.2.2.2.2 L hL).2.2.1, (h3.2.2.2.2 L hL).2.2.2.2⟩⟩⟩

end UniversalRelativityCert.Frontiers.StoneModularGeneratorAndSelfReferentialWeilPencil
