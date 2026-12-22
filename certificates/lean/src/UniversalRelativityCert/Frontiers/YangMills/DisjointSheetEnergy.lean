import UniversalRelativityCert.Frontiers.HarmonicPeriodsAndSheetEnergy

/-!
# Disjoint images under outward refinement

**Proved:** On any set admitting d disjoint injective branches the weighted
edge energy controls the square sum with constant (√W - 1)² when the
sum W of the branch weights exceeds one. The counting case has W = d.
The bound can fail with distinct siblings when different parents merge.
**Intuition:** Separation across whole histories survives loss of an internal sign.

**Scope:** Counting measure on a sheet set with directed children, including
the rooted tree of finite words. No group action on a sphere is assumed.
**Verification status:** Keeping outward histories distinct, their counting
measure and bond energy require justification on the physical state space.
-/

namespace UniversalRelativityCert.Frontiers.YangMills.DisjointSheetEnergy

noncomputable section

variable {X E : Type*} [NormedAddCommGroup E] {d : ℕ}

def bond (c : X × Fin d → X) (U : X × Fin d → E → E) (f : X → E)
    (p : X × Fin d) : ℝ := ‖U p (f p.1) - f (c p)‖^2

private theorem local_bound (a b : E) (r : ℝ) (hr : 0 ≤ r) :
    (r-1)*‖a‖^2 - r*(r-1)*‖b‖^2 ≤ r*‖a-b‖^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le a b) 2
  rw [sq_abs] at h
  nlinarith [mul_le_mul_of_nonneg_left h hr, sq_nonneg (‖a‖-r*‖b‖)]

/-- **Proved:** For total weight above one the edge series converges and controls
the full square sum with a positive constant independent of the fibre and links.
**Intuition:** Children together spend at most one copy of the mass while
parents occur with total weight W. -/
@[unconditional]
theorem weighted_bound (w : Fin d → ℝ) (hd : 1 < ∑ i, w i) (c : X × Fin d → X) (hc : Function.Injective c)
    (U : X × Fin d → E → E) (hu : ∀ p x, ‖U p x‖^2 = w p.2 * ‖x‖^2)
    (f : X → E) (hf : Summable fun x ↦ ‖f x‖^2) :
    Summable (bond c U f) ∧ 0 < (Real.sqrt (∑ i, w i) - 1)^2 ∧
    (Real.sqrt (∑ i, w i) - 1)^2 * (∑' x, ‖f x‖^2) ≤ ∑' p, bond c U f p := by
  let A := fun p : X × Fin d ↦ ‖U p (f p.1)‖^2
  let B := fun p : X × Fin d ↦ ‖f (c p)‖^2
  have hs : Summable A := by
    apply (summable_prod_of_nonneg (f := A) (fun _ ↦ sq_nonneg _)).mpr
    refine ⟨fun _ ↦ (hasSum_fintype _).summable,?_⟩
    simpa [A,tsum_fintype,hu,← Finset.sum_mul] using hf.mul_left (∑ i, w i)
  have hm : ∑' p, A p = (∑ i, w i) * (∑' x, ‖f x‖^2) := by
    rw [hs.tsum_prod]
    simpa [A,tsum_fintype,hu,← Finset.sum_mul] using hf.tsum_mul_left (∑ i, w i)
  have ht : Summable B := hf.comp_injective hc
  have hb : ∑' p, B p ≤ ∑' x, ‖f x‖^2 :=
    Summable.tsum_le_tsum_of_inj c hc (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) ht hf
  have he : Summable (bond c U f) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ?_ ((hs.add ht).mul_left 2)
    intro p
    change ‖U p (f p.1) - f (c p)‖^2 ≤ 2*(‖U p (f p.1)‖^2 + ‖f (c p)‖^2)
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (U p (f p.1)) (f (c p))) 2
    nlinarith [sq_nonneg (‖U p (f p.1)‖ - ‖f (c p)‖)]
  let r := Real.sqrt (∑ i, w i)
  have hr : 1 < r := by
    simpa [r] using Real.sqrt_lt_sqrt (by norm_num) hd
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r-1 := by linarith
  refine ⟨he, pow_pos hr1 _, ?_⟩
  have ht' := hs.mul_left (r-1)
  have hb' := ht.mul_left (r*(r-1))
  have h := Summable.tsum_le_tsum (f := fun p ↦ (r-1)*A p - r*(r-1)*B p)
    (g := fun p ↦ r*bond c U f p) (fun p ↦
      local_bound (U p (f p.1)) (f (c p)) r hr0.le) (ht'.sub hb') (he.mul_left r)
  rw [ht'.tsum_sub hb', hs.tsum_mul_left,ht.tsum_mul_left,he.tsum_mul_left,hm] at h
  have hr2 : (∑ i, w i) = r^2 := (Real.sq_sqrt (by linarith : 0 ≤ ∑ i, w i)).symm
  rw [hr2] at h
  apply le_of_mul_le_mul_left _ hr0
  change r*((r-1)^2 * (∑' x, ‖f x‖^2)) ≤ _
  linarith [mul_le_mul_of_nonneg_left hb (mul_pos hr0 hr1).le]

/-- **Proved:** Three unweighted outward branches give a positive bound even
when the internal representation has invariant vectors.
**Intuition:** The separation takes place in the address, independently of the fibre. -/
@[unconditional]
theorem ternary (c : X × Fin 3 → X) (hc : Function.Injective c)
    (U : X × Fin 3 → E → E) (hu : ∀ p x, ‖U p x‖ = ‖x‖)
    (f : X → E) (hf : Summable fun x ↦ ‖f x‖^2) :
    Summable (bond c U f) ∧ 0 < (Real.sqrt 3 - 1)^2 ∧
    (Real.sqrt 3 - 1)^2 * (∑' x, ‖f x‖^2) ≤ ∑' p, bond c U f p := by
  simpa using weighted_bound (fun _ : Fin 3 ↦ (1:ℝ)) (by norm_num) c hc U
    (by intro p x; simp [hu]) f hf

def child (p : List (Fin d) × Fin d) := p.2 :: p.1

/-- **Proved:** Prepending a branch to a finite history is jointly injective.
Finite nonempty sets cannot admit such a system of two or more branches.
**Intuition:** The inverse operation remembers the last edge and its parent. -/
@[unconditional]
theorem histories (hd : 2 ≤ d) :
    Function.Injective (child (d := d)) ∧
    ∀ (Y : Type) [Fintype Y] [Nonempty Y] (c : Y × Fin d → Y), ¬ Function.Injective c := by
  constructor
  · rintro ⟨p,i⟩ ⟨q,j⟩ h
    simpa [child,and_comm] using h
  · intro Y _ _ c hc
    have h := Fintype.card_le_of_injective c hc
    rw [Fintype.card_prod,Fintype.card_fin] at h
    exact (Nat.not_lt_of_ge h) <| by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) (Fintype.card_pos (α := Y))

/-- **Proved:** Distinct children per parent and bijectivity along each
branch can coexist with a unit field of zero energy on a ternary cycle.
**Intuition:** A finite permutation of sheets alone cannot force the gap. -/
@[unconditional]
theorem merging :
    let c := fun p : Fin 3 × Fin 3 ↦ p.1+p.2
    (∀ i, Function.Bijective (fun j ↦ c (i,j))) ∧
    (∀ j, Function.Bijective (fun i ↦ c (i,j))) ∧
    (∑' x : Fin 3, ‖(fun _ : Fin 3 ↦ (1:ℝ)) x‖^2) = 3 ∧
    (∑' p, bond c (fun _ ↦ id) (fun _ ↦ (1:ℝ)) p) = 0 := by
  refine ⟨fun i ↦ (Equiv.addLeft i).bijective,fun j ↦ (Equiv.addRight j).bijective,?_,?_⟩
  · simp [tsum_fintype]
  · simp [bond]

end

end UniversalRelativityCert.Frontiers.YangMills.DisjointSheetEnergy
