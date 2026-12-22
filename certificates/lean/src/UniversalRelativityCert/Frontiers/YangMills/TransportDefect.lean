import UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy

/-!
# A gap criterion for arbitrary column signs on the infinite honeycomb

**Proved:** A uniform lower energy bound holds exactly when sign changes
have bounded spacing. The explicit inverse bound grows at most quadratically
in the maximum distance to a change.
**Intuition:** A six-bond defect controls the field near a charged face.
Transport controls the intervening sites.

**Scope:** Real square-summable fields, unit spacing, horizontal links
trivial and vertical signs constant along columns. No periodicity is used.
**Verification status:** The background connection and energy are given.
No gauge measure or continuum time scaling is derived.
-/

namespace UniversalRelativityCert.Frontiers.YangMills.TransportDefect

open UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy
open scoped ENNReal

noncomputable section

def covered (b : ℤ → Bool) (L : ℕ) :=
  ∀ i : ℤ, ∃ m : ℕ, m < L ∧ b (i+m) ≠ b (i+m+1)

def form (b : ℤ → Bool) := energy (horizontal 1) (vertical 1 b)

def gapped (b : ℤ → Bool) :=
  ∃ c : ℝ, 0 < c ∧ ∀ u v, c*(‖u‖^2 + ‖v‖^2) ≤ form b u v

def defect (b : ℤ → Bool) (v : FieldSpace) :=
  horizontal 1 (vertical 1 b v) - vertical 1 b (horizontal 1 v)

private def move (m : ℕ) (z : Site) : Site := z + ((m:ℤ),0)
private def field (v : FieldSpace) (z : Site) := v (z + (1,1))
private def cost (b : ℤ → Bool) (v : FieldSpace) (z : Site) :=
  ‖defect b v z‖^2 + ‖(v-horizontal 1 v) (z+(1,1))‖^2

/-- **Proved:** The commutator density is exactly four times the translated
squared field on sign changes and vanishes on the other faces.
**Intuition:** The loop reads the relative sign, independent of the absolute sign. -/
@[unconditional]
theorem face (b : ℤ → Bool) (v : FieldSpace) (z : Site) :
    ‖defect b v z‖^2 =
      if b z.1 = b (z.1+1) then 0 else 4 * ‖v (z+(1,1))‖^2 := by
  simp only [defect,lp.coeFn_sub,Pi.sub_apply,horizontal,vertical,shift,
    Prod.fst_add,add_assoc,Prod.mk_add_mk,zero_add,add_zero,Bool.false_eq_true,ite_false]
  cases h : b z.1 <;> cases g : b (z.1+1) <;>
    simp [Real.norm_eq_abs,sq_abs] <;> ring

private theorem along (b : ℤ → Bool) (v : FieldSpace) (z : Site) (m : ℕ)
    (h : b (z.1+m) ≠ b (z.1+m+1)) :
    ‖field v z‖^2 ≤ ((m:ℝ)+1) * ∑ i ∈ Finset.range (m+1), cost b v (move i z) := by
  induction m generalizing z with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at h
    simp only [Finset.sum_range_one,Nat.cast_zero,zero_add,one_mul,
      show move 0 z = z by simp [move,show ((0,0):Site) = 0 by rfl,add_zero]]
    unfold cost field
    rw [face,ite_eq_right h]
    nlinarith [sq_nonneg ‖(v-horizontal 1 v) (z+(1,1))‖]
  | succ m ih =>
    let w := move 1 z
    have hw : b (w.1+m) ≠ b (w.1+m+1) := by
      rw [show w.1+m = z.1+↑(m+1:ℕ) by simp [w,move]; ring]
      exact h
    have hi := ih w hw
    have hstep (i : ℕ) : move (i+1) z = move i w := by
      simp [w,move,add_assoc,Prod.mk_add_mk,add_comm (i:ℤ) 1]
    rw [Finset.sum_range_succ',show move 0 z = z by
      simp [move,show ((0,0):Site) = 0 by rfl,add_zero]]
    simp only [hstep,Nat.cast_succ]
    have hd : (field v z - field v w)^2 ≤ cost b v z := by
      have e : (v-horizontal 1 v) (z+(1,1)) = field v z - field v w := by
        rw [lp.coeFn_sub,Pi.sub_apply]
        simp [field,w,move,horizontal,shift,add_right_comm z ((1,1):Site)]
      unfold cost
      rw [e,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    simp only [Real.norm_eq_abs,sq_abs] at hi ⊢
    have ht : 0 < (m:ℝ)+1 := by positivity
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (m:ℝ)+1+1),
      mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ ((m:ℝ)+1)*((m:ℝ)+1+1)),
      sq_nonneg (((m:ℝ)+1)*(field v z-field v w)-field v w)]

private theorem squares (v : FieldSpace) (d : Site) :
    HasSum (fun z ↦ ‖v (z+d)‖^2) (‖v‖^2) := by
  apply ((Equiv.addRight d).hasSum_iff (f := fun z ↦ ‖v z‖^2)).mpr
  have hs : Summable (fun z ↦ ‖v z‖^2) := by
    simpa using (lp.memℓp v).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)
  have he : ‖v‖^2 = ∑' z, ‖v z‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) v
  rw [he]
  exact hs.hasSum

private theorem bulk {b : ℤ → Bool} {L : ℕ} (h : covered b L) (v : FieldSpace) :
    ‖v‖^2 ≤ (L:ℝ)^2 * (‖defect b v‖^2 + ‖v-horizontal 1 v‖^2) := by
  have hc (i : ℕ) : HasSum (fun z ↦ cost b v (move i z))
      (‖defect b v‖^2 + ‖v-horizontal 1 v‖^2) := by
    simpa only [cost,move,add_assoc] using
      (squares (defect b v) (i,0)).add (squares (v-horizontal 1 v) (((i,0):Site)+(1,1)))
  have ha := (hasSum_sum (s := Finset.range L) (fun i _ ↦ hc i)).mul_left (L:ℝ)
  have he (z : Site) : ‖field v z‖^2 ≤ (L:ℝ) * ∑ i ∈ Finset.range L, cost b v (move i z) := by
    obtain ⟨m,hm,hb⟩ := h z.1
    apply (along b v z m hb).trans
    have hn (i : ℕ) : 0 ≤ cost b v (move i z) := by unfold cost; positivity
    exact mul_le_mul (by exact_mod_cast hm : (m:ℝ)+1 ≤ L)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun i _ _ ↦ hn i))
      (Finset.sum_nonneg fun i _ ↦ hn i) (by positivity)
  have hi := hasSum_le he (squares v (1,1)) ha
  simpa [pow_two,mul_assoc,mul_add] using hi

/-- **Proved:** If every run has a sign change within L steps, the sum of
the sublattice squared norms is at most (2+42L²) times the bond energy.
**Intuition:** The estimate depends on the largest hole, with no period assumption. -/
@[unconditional]
theorem uniform {b : ℤ → Bool} {L : ℕ} (h : covered b L) (u v : FieldSpace) :
    ‖u‖^2 + ‖v‖^2 ≤ (2+42*(L:ℝ)^2) * form b u v := by
  have hs : Isometry (horizontal 1) := shift_iso _ _
  have ht : Isometry (vertical 1 b) := shift_iso _ _
  have he := loop_bound hs ht u v
  rw [dist_eq_norm] at he
  have hd : ‖defect b v‖^2 + ‖v-horizontal 1 v‖^2 ≤ 14 * form b u v := by
    rw [← dist_eq_norm v]
    unfold form defect
    have hc := dist_triangle v u (horizontal 1 v)
    rw [dist_comm v u] at hc
    unfold energy at *
    nlinarith [pow_le_pow_left₀ dist_nonneg hc 2,sq_nonneg (dist u v-dist u (horizontal 1 v)),
      sq_nonneg (dist u (vertical 1 b v))]
  have hv := (bulk h v).trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  have hu := norm_le_norm_sub_add u v
  rw [← dist_eq_norm] at hu
  have h1 : dist u v ^ 2 ≤ form b u v := by
    unfold form energy
    linarith [sq_nonneg (dist u (horizontal 1 v)),sq_nonneg (dist u (vertical 1 b v))]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu 2,sq_nonneg (dist u v-‖v‖)]

private def gauge := shift (0,0) (fun z ↦ decide (Even z.2))

private theorem gauge_law (b : ℤ → Bool) (v : FieldSpace) :
    form b (gauge v) (gauge v) = form (fun i ↦ !(b i)) v v ∧ ‖gauge v‖ = ‖v‖ := by
  have hi : Isometry gauge := shift_iso _ _
  have hh : horizontal 1 (gauge v) = gauge (horizontal 1 v) := by
    apply lp.ext
    funext z
    simp [horizontal,gauge,shift,show ((0,0):Site) = 0 by rfl]
  have ht : vertical 1 b (gauge v) = gauge (vertical 1 (fun i ↦ !(b i)) v) := by
    apply lp.ext
    funext z
    have he : Odd z.2 ↔ ¬ Even z.2 := by simp only [Int.odd_iff,Int.even_iff]; omega
    by_cases h : Even z.2 <;> cases hb : b z.1 <;>
      simp [vertical,gauge,shift,show ((0,0):Site) = 0 by rfl,he,h,hb]
  constructor
  · unfold form energy
    rw [hh,ht,hi.dist_eq,hi.dist_eq,hi.dist_eq]
  · simpa [show gauge 0 = 0 from shift_zero _ _] using hi.dist_eq v 0

private theorem strip {b : ℤ → Bool} (h : ¬ ∃ L, covered b L) (n : ℕ) :
    ∃ i : ℤ, ∀ j : ℤ, i ≤ j → j < i+n → b j = b i := by
  unfold covered at h
  push Not at h
  obtain ⟨i,hi⟩ := h n
  have he (m : ℕ) (hm : m ≤ n) : b (i+m) = b i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,← add_assoc,← hi m hm,ih (by omega)]
  refine ⟨i,fun j hj hj' ↦ ?_⟩
  simpa [Int.toNat_of_nonneg (sub_nonneg.mpr hj)] using he (j-i).toNat (by omega)

/-- **Proved:** On the whole infinite lattice a positive form bound exists
exactly when every sufficiently long horizontal interval sees both signs.
**Intuition:** A region of constant negative links is as flat as a region
of positive links. A row-dependent change of sign identifies their tests. -/
@[unconditional]
theorem criterion (b : ℤ → Bool) : gapped b ↔ ∃ L, covered b L := by
  constructor
  · rintro ⟨c,hc,hgap⟩
    by_contra h
    have fail (a : ℤ → Bool) (hg : ∀ v, c*(‖v‖^2 + ‖v‖^2) ≤ form a v v) :
        ∃ n : ℕ, ∀ i : ℤ, ∃ j : ℤ, i ≤ j ∧ j < i+n ∧ a j ≠ false := by
      by_contra! hf
      obtain ⟨u,hu⟩ := no_gap a hf hc
      exact (not_lt.mpr (hg u)) hu
    obtain ⟨n,hn⟩ := fail b (fun v ↦ hgap v v)
    obtain ⟨m,hm⟩ := fail (fun i ↦ !(b i)) (fun v ↦ by
      have hh := hgap (gauge v) (gauge v)
      rwa [(gauge_law b v).1,(gauge_law b v).2] at hh)
    obtain ⟨i,hi⟩ := strip h (n+m)
    obtain ⟨j,hj,hj',hj''⟩ := hn i
    obtain ⟨k,hk,hk',hk''⟩ := hm i
    rw [hi j hj (by omega)] at hj''
    rw [hi k hk (by omega)] at hk''
    cases hbi : b i <;> simp_all only [Bool.not_true,ne_eq,not_true_eq_false]
  · rintro ⟨L,hL⟩
    have hc : 0 < 2+42*(L:ℝ)^2 := by positivity
    refine ⟨_,one_div_pos.mpr hc,fun u v ↦ ?_⟩
    rw [one_div,inv_mul_le_iff₀ hc]
    exact uniform hL u v

end
end UniversalRelativityCert.Frontiers.YangMills.TransportDefect
