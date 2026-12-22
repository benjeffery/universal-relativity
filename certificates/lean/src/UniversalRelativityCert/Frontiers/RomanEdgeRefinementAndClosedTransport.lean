import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import UniversalRelativityCert.Frontiers.RomanSurfaceTropeCirclesPinchesAndWeilRankSchur

/-!
# Two-sheet edge refinement, Roman triple points and closed transport

**Proved:** For two oblique unit poles with positive overlap, equal subdivision of the
two-outcome transition admits exactly two intermediate poles. A triple trace separates them.
The theorem on dimension bounds simultaneous realisations of all interval comparisons.
The two possible loop signs have continuous Hilbert lifts and distinct reflection tests.
Using the same Roman pairs as successive sites erases the seam contrast.

**Intuition:** A closed two-state record can hide a choice of sheet at each subdivision.

* **Scope:** Ordered lifts in a Euclidean frame, with positive endpoint overlap for the split.
  The formulas use no smoothness of the founder. Continuity below concerns a real parameter.
* **Verification status:** Intermediate measurement and summation over its outcomes are
  extra operations. The pole transition is derived from the Pauli projections. No identification
  with surface surgery, a preferred crosscap, or interacting field dynamics is assumed.
-/

namespace UniversalRelativityCert.Frontiers.RomanEdgeRefinementAndClosedTransport

open Matrix
open UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1
open UniversalRelativityCert.Frontiers.RomanSurfaceTropeCirclesPinchesAndWeilRankSchur
open UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface
  (romanMap nematicQ nematicQ_and_roman_surface_properties)

noncomputable section

abbrev Axis := Fin 3 → ℝ

/-- Conditional probabilities of the two pole readings, in a chosen order. -/
def kernel (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + c) / 2, (1 - c) / 2; (1 - c) / 2, (1 + c) / 2]

def pole (u : Axis) : Fin 2 → Axis := ![u, -u]

/-- **Proved:** Each entry is a trace of two actual pole projections.
**Intuition:** Reversing a lift exchanges the two labels. -/
@[unconditional]
theorem kernel_from_projections (u v : Axis) (i j : Fin 2) :
    (kernel (dot3 u v) i j : ℂ) =
      trace (poleProj (pole u i) * poleProj (pole v j)) := by
  rw [trace_poleProj_mul]
  fin_cases i <;> fin_cases j <;>
    simp [kernel, pole, dot3_neg_left, dot3_neg_right] <;> ring

/-- **Proved:** Summing the intermediate reading multiplies signed correlations. -/
@[unconditional]
theorem sew (a b : ℝ) : kernel a * kernel b = kernel (a * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kernel, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Proved:** A closed trace detects a seam reversal except at zero correlation. -/
@[unconditional]
theorem closed_seam (a b : ℝ) :
    trace (kernel a * kernel b) = 1 + a * b ∧
    trace (kernel a * kernel b * kernel (-1)) = 1 - a * b ∧
    kernel (-a) * kernel (-b) = kernel a * kernel b := by
  simp only [sew, neg_mul_neg]
  refine ⟨?_, ?_, True.intro⟩ <;> simp [kernel, trace_fin_two] ; ring

/-- Candidate midpoint with signed normal component e, where s is the half-step overlap. -/
def mid (u v : Axis) (s e : ℝ) : Axis :=
  fun i => (s * (u i + v i) + e * cross3 u v i) / (1 + s^2)

def Split (u v : Axis) (s : ℝ) (m : Axis) : Prop :=
  IsUnitAxis m ∧ dot3 u m = s ∧ dot3 v m = s

/-- **Proved:** Both endpoint reversal and changing both pole representatives exchange
the branches, with a common minus sign in the latter case.
**Intuition:** Keeping the pair of solutions avoids imposing a sheet label. -/
@[unconditional]
theorem sheet_transport (u v : Axis) (s e : ℝ) :
    mid v u s e = mid u v s (-e) ∧ mid (-u) (-v) s e = -mid u v s (-e) := by
  constructor <;> funext i <;> fin_cases i <;> simp [mid, cross3] <;> ring

private lemma mid_dot (u v x : Axis) (s e : ℝ) :
    dot3 x (mid u v s e) =
      (s * (dot3 x u + dot3 x v) + e * dot3 x (cross3 u v)) / (1 + s^2) := by
  simp only [dot3, mid, Fin.sum_univ_three]
  ring

private lemma cross_orth (u v : Axis) :
    dot3 u (cross3 u v) = 0 ∧ dot3 v (cross3 u v) = 0 := by
  constructor <;> simp [dot3, cross3, Fin.sum_univ_three] <;> ring

private lemma mid_spec {u v : Axis} {s e : ℝ}
    (hu : IsUnitAxis u) (hv : IsUnitAxis v) (hc : dot3 u v = s^2) (he : e^2 = 1) :
    Split u v s (mid u v s e) ∧ dot3 (cross3 u v) (mid u v s e) = e * (1 - s^2) := by
  have hd : 1 + s^2 ≠ 0 := by positivity
  obtain ⟨h₁, h₂⟩ := cross_orth u v
  unfold IsUnitAxis at hu hv
  have ha : dot3 u (mid u v s e) = s := by
    rw [mid_dot, hu, hc, h₁]; field_simp; ring
  have hb : dot3 v (mid u v s e) = s := by
    rw [mid_dot, dot3_comm v u, hv, hc, h₂]; field_simp; ring
  have ht : dot3 (cross3 u v) (mid u v s e) = e * (1 - s^2) := by
    rw [mid_dot, dot3_cross3_self, dot3_comm _ u, dot3_comm _ v, h₁, h₂, hu, hv, hc]
    field_simp
    ring
  refine ⟨⟨?_, ha, hb⟩, ht⟩
  unfold IsUnitAxis
  rw [mid_dot, dot3_comm _ u, dot3_comm _ v, dot3_comm _ (cross3 u v), ha, hb, ht]
  field_simp
  linear_combination (1 - s^2) * he

private lemma volume_sq (u v m : Axis) :
    dot3 (cross3 u v) m ^ 2 =
      dot3 u u * dot3 v v * dot3 m m - dot3 u u * dot3 v m ^ 2 -
      dot3 v v * dot3 u m ^ 2 - dot3 m m * dot3 u v ^ 2 +
      2 * dot3 u v * dot3 u m * dot3 v m := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![u, v, m]
  have hd : A.det = dot3 (cross3 u v) m := by
    simp [A, det_fin_three, dot3, cross3, Fin.sum_univ_three]; ring
  have h : (A * Aᵀ).det = dot3 (cross3 u v) m ^ 2 := by
    rw [det_mul, det_transpose, hd, sq]
  rw [← h, det_fin_three]
  have entry (i j : Fin 3) : (A * Aᵀ) i j = dot3 (A i) (A j) := rfl
  simp only [entry, show A 0 = u from rfl, show A 1 = v from rfl, show A 2 = m from rfl,
    dot3_comm v u, dot3_comm m u, dot3_comm m v]
  ring

private lemma split_eq {u v m : Axis} {s e : ℝ}
    (hu : IsUnitAxis u) (hv : IsUnitAxis v) (hc : dot3 u v = s^2)
    (hm : Split u v s m) (he : e^2 = 1) (ht : dot3 (cross3 u v) m = e * (1 - s^2)) :
    m = mid u v s e := by
  have hd : 1 + s^2 ≠ 0 := by positivity
  have h : dot3 m (mid u v s e) = 1 := by
    rw [mid_dot, dot3_comm m u, dot3_comm m v, dot3_comm m (cross3 u v),
      hm.2.1, hm.2.2, ht]
    field_simp
    linear_combination (1 - s^2) * he
  have sub (x y : Axis) :
      dot3 (x - y) (x - y) = dot3 x x + dot3 y y - 2 * dot3 x y := by
    simp [dot3, Fin.sum_univ_three]; ring
  apply sub_eq_zero.mp
  apply (dot3_self_eq_zero_iff _).mp
  rw [sub, h, show dot3 m m = 1 from hm.1,
    show dot3 (mid u v s e) (mid u v s e) = 1 from (mid_spec hu hv hc he).1.1]
  norm_num

/-- **Proved:** Equal half-step overlap has exactly two solutions for oblique positive lifts.
The signed volume separates the two solutions even though the measured kernels agree.
**Intuition:** The two sheets lie on opposite sides of the plane of the endpoints. -/
@[unconditional]
theorem split_two_sheets {u v : Axis} {s : ℝ} (hu : IsUnitAxis u) (hv : IsUnitAxis v)
    (hc : dot3 u v = s^2) (hs : s^2 < 1) :
    (∀ m, Split u v s m ↔ m = mid u v s 1 ∨ m = mid u v s (-1)) ∧
    mid u v s 1 ≠ mid u v s (-1) ∧
    (∀ m, Split u v s m →
      kernel (dot3 u m) * kernel (dot3 m v) = kernel (dot3 u v)) := by
  have hp := mid_spec hu hv hc (e := 1) (by norm_num)
  have hn := mid_spec hu hv hc (e := -1) (by norm_num)
  refine ⟨fun m => ⟨fun hm => ?_, ?_⟩, ?_, fun m hm => ?_⟩
  · have h : dot3 (cross3 u v) m ^ 2 = (1 - s^2)^2 := by
      rw [volume_sq, show dot3 u u = 1 from hu, show dot3 v v = 1 from hv,
        show dot3 m m = 1 from hm.1, hm.2.1, hm.2.2, hc]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact Or.inl (split_eq hu hv hc hm (by norm_num) (by rw [h, one_mul]))
    · exact Or.inr (split_eq hu hv hc hm (by norm_num) (by rw [h, neg_one_mul]))
  · rintro (rfl | rfl)
    · exact hp.1
    · exact hn.1
  · intro h
    have ht := hp.2
    rw [h, hn.2] at ht
    linarith
  · rw [dot3_comm m v, hm.2.1, hm.2.2, sew, hc, sq]

private lemma triple (u v m : Axis) :
    trace (poleProj u * poleProj v * poleProj m) =
      (1 + (dot3 u v : ℂ) + dot3 v m + dot3 u m +
        Complex.I * dot3 (cross3 u v) m) / 4 := by
  have h : trace (pauliRefl u * pauliRefl v * pauliRefl m) =
      2 * Complex.I * dot3 (cross3 u v) m := by
    rw [pauliRefl_mul_pauliRefl, add_mul, smul_mul_assoc, smul_mul_assoc,
      one_mul, trace_add, trace_smul, trace_smul, trace_pauliRefl, trace_pauliRefl_mul]
    simp only [smul_eq_mul]
    ring
  unfold poleProj
  rw [smul_mul_smul_comm, smul_mul_smul_comm, trace_smul]
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, trace_add, trace_one,
    trace_pauliRefl, trace_pauliRefl_mul, h, smul_eq_mul, Fintype.card_fin]
  push_cast
  ring

/-- **Proved:** The oriented three-projection traces differ by a nonzero imaginary term
for a strict split. The expression uses the two actual matrix products.
**Intuition:** Forgetting the phase conceals the sheet even when the closed probabilities agree. -/
@[unconditional]
theorem sheet_trace_difference {u v : Axis} {s : ℝ}
    (hu : IsUnitAxis u) (hv : IsUnitAxis v) (hc : dot3 u v = s^2) :
    trace (poleProj u * poleProj v * poleProj (mid u v s 1)) -
      trace (poleProj u * poleProj v * poleProj (mid u v s (-1))) =
        Complex.I * (1 - (s : ℂ)^2) / 2 := by
  have hp := mid_spec hu hv hc (e := 1) (by norm_num)
  have hn := mid_spec hu hv hc (e := -1) (by norm_num)
  rw [triple, triple, hp.1.2.1, hp.1.2.2, hn.1.2.1, hn.1.2.2, hp.2, hn.2]
  push_cast
  ring

/-- **Proved:** The two branch poles are orthogonal precisely at the tetrahedral overlap. -/
@[unconditional]
theorem orthogonal_iff_tetrahedral {u v : Axis} {s : ℝ}
    (hu : IsUnitAxis u) (hv : IsUnitAxis v) (hc : dot3 u v = s^2) :
    dot3 (mid u v s 1) (mid u v s (-1)) = 0 ↔ dot3 u v = 1/3 := by
  have hp := mid_spec hu hv hc (e := 1) (by norm_num)
  have hd : 1 + s^2 ≠ 0 := by positivity
  rw [mid_dot, dot3_comm _ u, dot3_comm _ v, dot3_comm _ (cross3 u v),
    hp.1.2.1, hp.1.2.2, hp.2, hc, div_eq_zero_iff]
  simp only [hd, or_false]
  constructor <;> intro h <;> linarith

/-- **Proved:** Between trope 0 and the reversed lift of trope 1 the two solutions are
precisely the y and z poles. The third preimage of the Roman origin fails the test.
**Intuition:** A fixed pair of ends selects two of the three sheets of the triple point. -/
@[unconditional]
theorem roman_triple_selector :
    let u := tropeNormal 0
    let v := -tropeNormal 1
    let s := 1 / Real.sqrt 3
    let x : Axis := ![1,0,0]
    let y : Axis := ![0,1,0]
    let z : Axis := ![0,0,1]
    dot3 u v = s^2 ∧ s^2 = 1/3 ∧
    (∀ m, Split u v s m ↔ m = y ∨ m = z) ∧ ¬ Split u v s x ∧
    romanMap x = 0 ∧ romanMap y = 0 ∧ romanMap z = 0 ∧ nematicQ y ≠ nematicQ z := by
  intro u v s x y z
  have hs : s^2 = 1/3 := by
    rw [show s = 1 / Real.sqrt 3 from rfl, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hc : dot3 u v = s^2 := by
    simp [u, v, s, dot3, tropeNormal, tropeSign, Fin.sum_univ_three]; ring_nf
    simp
  have h := roman_surface_four_trope_circles_and_six_pinches.2.1
  have hv : IsUnitAxis v := by
    unfold IsUnitAxis v
    rw [dot3_neg_left, dot3_neg_right, neg_neg]
    exact h 1
  have ht := (split_two_sheets (h 0) hv hc (by rw [hs]; norm_num)).1
  have hy : Split u v s y := by
    simp [Split, IsUnitAxis, dot3, Fin.sum_univ_three, y, u, v, s, tropeNormal, tropeSign]; ring
  have hz : Split u v s z := by
    simp [Split, IsUnitAxis, dot3, Fin.sum_univ_three, z, u, v, s, tropeNormal, tropeSign]; ring
  have hyz : y ≠ z := fun e => by simpa [y, z] using congrFun e 1
  have iffyz (m : Axis) : Split u v s m ↔ m = y ∨ m = z := by
    constructor
    · intro hm
      have hm' := (ht _).mp hm
      have hy' := (ht _).mp hy
      have hz' := (ht _).mp hz
      rcases hm' with h | h <;> rcases hy' with a | a <;>
        rcases hz' with b | b <;> first
        | exact Or.inl (h.trans a.symm)
        | exact Or.inr (h.trans b.symm)
        | exact (hyz (a.trans b.symm)).elim
    · rintro (rfl | rfl)
      · exact hy
      · exact hz
  have hx : ¬ Split u v s x := by
    rw [iffyz]
    rintro (e | e) <;> simpa [x, y, z] using congrFun e 0
  have ht₀ := nematicQ_and_roman_surface_properties.2.2.2.2.2.1
  exact ⟨hc, hs, iffyz, hx, ht₀.1, ht₀.2.1, ht₀.2.2.1, ht₀.2.2.2.2.2⟩

/-- Signed transition with unit rate in the additive length coordinate. -/
def flow (t : ℝ) := kernel (Real.exp (-t))

/-- **Proved:** The flow is continuous and agrees exactly on every finite subdivision.
A fixed strict microscopic step, repeated without rescaling, instead loses all contrast.
**Intuition:** It is the total log overlap that has to stay finite. -/
@[unconditional]
theorem continuous_sewing :
    Continuous flow ∧ flow 0 = 1 ∧
    (∀ t r : ℝ, flow t * flow r = flow (t + r)) ∧
    (∀ (t : ℝ) (n : ℕ), 0 < n → flow (t / n) ^ n = flow t) ∧
    (∀ c : ℝ, 0 < c → c < 1 →
      Filter.Tendsto (fun n : ℕ => kernel c ^ n) Filter.atTop (nhds (kernel 0))) := by
  have hcont : Continuous kernel := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [kernel] <;> fun_prop
  have hi : kernel 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [kernel, Matrix.one_apply]
  have hp (c : ℝ) (n : ℕ) : kernel c ^ n = kernel (c ^ n) := by
    induction n with
    | zero => simp [hi]
    | succ n ih => rw [pow_succ, ih, sew, pow_succ]
  refine ⟨hcont.comp (show Continuous (fun t : ℝ => Real.exp (-t)) by fun_prop),
    by simp [flow, hi], ?_, ?_, ?_⟩
  · intro t r
    simp only [flow, sew, neg_add, Real.exp_add]
  · intro t n hn
    unfold flow
    rw [hp, ← Real.exp_nat_mul]
    have h : (n : ℝ) ≠ 0 := by positivity
    congr 2
    field_simp
  · intro c hc hlt
    simp only [hp]
    exact (hcont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hlt)

/-- **Proved:** For a chain of n unit vectors, require every earlier endpoint's direct
overlap to multiply by the new step correlation. If all steps are strict then n ≤ d.
**Intuition:** Every comparison with the full past needs a fresh orthogonal direction. -/
@[unconditional]
theorem all_intervals_dimension {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (unit : ∀ i, (A * Aᵀ) i i = 1)
    (step : ∀ i : Fin n, 0 < i.val →
      ∃ (p : Fin n) (q : ℝ), p < i ∧ q^2 < 1 ∧
        ∀ j, j < i → (A * Aᵀ) i j = q * (A * Aᵀ) p j) :
    n ≤ d := by
  have row (i : Fin n) : ∃ b : Fin d → ℝ,
      (∀ j, j < i → b ⬝ᵥ A j = 0) ∧ b ⬝ᵥ A i ≠ 0 := by
    by_cases hi : 0 < i.val
    · obtain ⟨p, q, hpi, hq, h⟩ := step i hi
      have hqp := h p hpi
      rw [unit, mul_one] at hqp
      have he : A p ⬝ᵥ A i = q := by rw [dotProduct_comm]; exact hqp
      refine ⟨A i - q • A p, fun j hj => ?_, ?_⟩
      · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        exact sub_eq_zero.mpr (h j hj)
      · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, he, show A i ⬝ᵥ A i = 1 from unit i]
        nlinarith
    · exact ⟨A i, fun j hj => by omega, by rw [show A i ⬝ᵥ A i = 1 from unit i]; norm_num⟩
  choose b hb using row
  let B := Matrix.of b
  have tri : (B * Aᵀ).IsUpperTriangular := fun i j hij => (hb i).1 j hij
  have hnz := tri.det_ne_zero_iff.mpr (fun i => (hb i).2)
  have h := (Matrix.rank_mul_le_left B Aᵀ).trans B.rank_le_card_width
  rw [Matrix.rank_of_det_ne_zero hnz, Fintype.card_fin, Fintype.card_fin] at h
  exact h

open MeasureTheory

/-- An explicit real Hilbert-space realisation on the log-length line. -/
def liftAxis (t : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Ioc (a := 0) (b := Real.exp (2*t)))
    (by rw [Real.volume_Ioc]; finiteness) (Real.exp (-t))

/-- **Proved:** The inner product of any two lifted poles is the sewn correlation.
**Intuition:** Nested intervals supply the extra directions needed at arbitrary depth. -/
@[unconditional]
theorem lift_inner (t r : ℝ) :
    inner ℝ (liftAxis t) (liftAxis r) = Real.exp (-|t - r|) := by
  unfold liftAxis
  rw [L2.inner_indicatorConstLp_indicatorConstLp _ _
    (by rw [Real.volume_Ioc]; finiteness) (by rw [Real.volume_Ioc]; finiteness), Real.inner_apply, smul_eq_mul,
    Set.Ioc_inter_Ioc, max_self]
  rcases le_total t r with h | h
  · rw [min_eq_left (Real.exp_le_exp.mpr (by linarith : 2*t ≤ 2*r)),
      Real.volume_real_Ioc_of_le (Real.exp_pos _).le, sub_zero, ← Real.exp_add,
      ← Real.exp_add, abs_of_nonpos (by linarith : t-r ≤ 0)]
    congr 1; ring
  · rw [min_eq_right (Real.exp_le_exp.mpr (by linarith : 2*r ≤ 2*t)),
      Real.volume_real_Ioc_of_le (Real.exp_pos _).le, sub_zero, ← Real.exp_add,
      ← Real.exp_add, abs_of_nonneg (by linarith : 0 ≤ t-r)]
    congr 1; ring

/-- **Proved:** The lift is continuous and has exact squared chord length
twice one minus the correlation. Its squared increments are of first order at small scales.
**Intuition:** Coherence of every interval has a regularity cost. -/
@[unconditional]
theorem continuum_lift :
    Continuous liftAxis ∧ (∀ t : ℝ, ‖liftAxis t‖^2 = 1) ∧
    (∀ t r : ℝ, ‖liftAxis t - liftAxis r‖^2 = 2 * (1 - Real.exp (-|t-r|))) ∧
    (∀ t r : ℝ, |t-r| ≤ 1 →
      |t-r| ≤ ‖liftAxis t - liftAxis r‖^2 ∧ ‖liftAxis t - liftAxis r‖^2 ≤ 2 * |t-r|) := by
  have hu (t : ℝ) : ‖liftAxis t‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, lift_inner]; simp
  have hd (t r : ℝ) : ‖liftAxis t - liftAxis r‖^2 = 2 * (1 - Real.exp (-|t-r|)) := by
    rw [norm_sub_sq_real, hu, hu, lift_inner]; ring
  refine ⟨?_, hu, hd, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro r
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h : Continuous (fun t : ℝ => Real.sqrt (2 * (1 - Real.exp (-|t-r|)))) := by
      fun_prop
    have eq (t : ℝ) : Real.sqrt (2 * (1 - Real.exp (-|t-r|))) =
        ‖liftAxis t - liftAxis r‖ := by rw [← hd, Real.sqrt_sq (norm_nonneg _)]
    simpa [eq] using h.tendsto r
  · intro t r h
    rw [hd]
    constructor
    · have h₁ := Real.add_one_le_exp |t-r|
      have h₂ : 0 ≤ |t-r| := abs_nonneg _
      have h₃ : Real.exp (-|t-r|) ≤ 1 - |t-r| / 2 := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        nlinarith [mul_nonneg h₂ (sub_nonneg.mpr h),
          mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 1 - |t-r|/2 by linarith)]
      linarith
    · linarith [Real.add_one_le_exp (-|t-r|)]

/-- Pole sign observable. -/
def spin : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]

/-- **Proved:** On a closed record, inserting two signs yields both complementary arcs.
The normalised correlation differs strictly from its open-interval value for strict positive
overlaps. Reversing the second arc label replaces b by -b.
**Intuition:** Closing a system changes which correlations an observer actually measures. -/
@[unconditional]
theorem closed_correlation (a b : ℝ) :
    trace (spin * kernel a * spin * kernel b) = a + b ∧
    (0 < a → a < 1 → 0 < b →
      a < trace (spin * kernel a * spin * kernel b) / trace (kernel a * kernel b)) := by
  have h : trace (spin * kernel a * spin * kernel b) = a + b := by
    simp [trace_fin_two, spin, kernel]; ring
  refine ⟨h, fun ha ha' hb => ?_⟩
  rw [h, (closed_seam a b).1, lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos hb (show 0 < 1 - a^2 by nlinarith)]

/-- A return to the initial pole (e = 1) or its opposite (e = -1). -/
def closedAxis (T e t : ℝ) :=
  liftAxis t + (Real.exp (-t) / (1 - e * Real.exp (-T))) •
    (e • liftAxis T - liftAxis 0)

private lemma seam_pos {T e : ℝ} (hT : 0 < T) (he : e^2 = 1) :
    0 < 1 - e * Real.exp (-T) ∧ 0 < 1 + e * Real.exp (-T) := by
  have ha := Real.exp_pos (-T)
  have hb : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show e^2 = (1 : ℝ)^2 by simpa using he) with h|h <;>
    rw [h] <;> constructor <;> linarith

/-- **Proved:** The corrected path is continuous and closes with the prescribed pole sign.
**Intuition:** Its unoriented endpoints agree in both sectors. -/
@[unconditional]
theorem seam_endpoints {T e : ℝ} (hT : 0 < T) (he : e^2 = 1) :
    Continuous (closedAxis T e) ∧ closedAxis T e 0 = e • closedAxis T e T := by
  have hd := (seam_pos hT he).1.ne'
  constructor
  · exact continuum_lift.1.add
      ((show Continuous (fun t : ℝ => Real.exp (-t) / (1 - e * Real.exp (-T))) by
        fun_prop).smul continuous_const)
  · unfold closedAxis
    rw [neg_zero, Real.exp_zero, smul_add, smul_smul,
      show 1 / (1 - e * Real.exp (-T)) =
        1 + e * (Real.exp (-T) / (1 - e * Real.exp (-T))) by field_simp; ring,
      add_smul, one_smul]
    abel

private lemma lift_le {s t : ℝ} (h : s ≤ t) :
    inner ℝ (liftAxis s) (liftAxis t) = Real.exp (s-t) := by
  rw [lift_inner, abs_of_nonpos (sub_nonpos.mpr h), neg_neg]

private lemma close_algebra {e p a b x y u v : ℝ} (he : e^2 = 1)
    (hd : 1 - e*p ≠ 0) (hb : x*v = b) (ha : y*u = p*a) :
    a + x/(1-e*p) * (e*v - u) + u/(1-e*p) *
        ((e*y - x) + x/(1-e*p) * ((e*(e*1 - p) - (e*p - 1)))) =
      (a + e*b)/(1-e*p) := by
  rw [show e*(e*1 - p) - (e*p - 1) = 2*(1-e*p) by nlinarith]
  rw [show x/(1-e*p) * (2*(1-e*p)) = 2*x by field_simp]
  field_simp
  linear_combination e * hb + e * ha

/-- **Proved:** The corrected path has exactly the two signed arc contributions to the
closed correlation, up to a constant squared norm.
**Intuition:** One extra term along the endpoint mismatch closes every intermediate cut. -/
@[unconditional]
theorem closed_inner {T e t r : ℝ} (hT : 0 < T) (he : e^2 = 1)
    (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ T) :
    inner ℝ (closedAxis T e t) (closedAxis T e r) =
    (Real.exp (t-r) + e * Real.exp (r-t-T)) / (1 - e * Real.exp (-T)) := by
  have h0r := ht.trans htr
  have htT := htr.trans hr
  have h0 := hT.le
  have hself (x : ℝ) : inner ℝ (liftAxis x) (liftAxis x) = 1 := by
    rw [lift_inner]; simp
  unfold closedAxis
  rw [inner_add_right, real_inner_smul_right, inner_add_left, real_inner_smul_left,
    inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    inner_sub_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
    inner_sub_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    ← real_inner_comm (liftAxis T) (liftAxis r), ← real_inner_comm (liftAxis t) (liftAxis 0),
    ← real_inner_comm (liftAxis T) (liftAxis 0), hself, hself, lift_le htr, lift_le hr,
    lift_le h0r, lift_le htT, lift_le ht, lift_le h0, zero_sub, zero_sub, zero_sub]
  apply close_algebra he (seam_pos hT he).1.ne'
  · rw [← Real.exp_add]; congr 1; ring
  · rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- **Proved:** For either seam sign the normalised Hilbert inner product is the exact
two-sign expectation from the closed two-outcome matrix product, for every arc.
**Intuition:** This compares the continuum path with a trace computed independently. -/
@[unconditional]
theorem closed_trace_realisation {T e t r : ℝ} (hT : 0 < T) (he : e^2 = 1)
    (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ T) :
    let A := flow (r-t)
    let B := flow (T-(r-t)) * kernel e
    0 < trace (A * B) ∧
    inner ℝ (closedAxis T e t) (closedAxis T e r) /
        inner ℝ (closedAxis T e t) (closedAxis T e t) =
      trace (spin * A * spin * B) / trace (A * B) := by
  dsimp only [flow]
  have hst : -(r-t) = t-r := by ring
  have hsc : -(T-(r-t)) = r-t-T := by ring
  rw [sew, (closed_seam _ _).1, (closed_correlation _ _).1, hst, hsc,
    mul_comm (Real.exp (r-t-T)) e,
    show Real.exp (t-r) * (e * Real.exp (r-t-T)) = e * Real.exp (-T) by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring,
    closed_inner hT he ht htr hr, closed_inner hT he ht le_rfl (htr.trans hr),
    sub_self, Real.exp_zero, zero_sub]
  have ⟨hd, hp⟩ := seam_pos hT he
  exact ⟨hp, by field_simp⟩

/-- Unnormalised reflected two-sign numerator at times x and y measured from a cut.
The geometric range is 0 ≤ x,y ≤ T/2. -/
def reflected (T e x y : ℝ) :=
  trace (spin * flow (x+y) * spin * (flow (T-(x+y)) * kernel e))

private lemma reflected_entry (T e x y : ℝ) :
    reflected T e x y =
      Real.exp (-x) * Real.exp (-y) + e * Real.exp (-T) * Real.exp x * Real.exp y := by
  unfold reflected flow
  rw [sew, (closed_correlation _ _).1, ← Real.exp_add, mul_comm _ e,
    mul_assoc e, mul_assoc e, ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- **Proved:** Arbitrary finite reflection tests reduce to two squares with the seam sign
between them. The untwisted sector passes the two-point test for all real test coefficients.
**Intuition:** Summing over a closed path and reflection positivity are separate requirements. -/
@[unconditional]
theorem reflection_form {n : ℕ} (T e : ℝ) (t f : Fin n → ℝ) :
    let Q := ∑ i, ∑ j, f i * f j * reflected T e (t i) (t j)
    Q = (∑ i, f i * Real.exp (-t i))^2 +
        e * Real.exp (-T) * (∑ i, f i * Real.exp (t i))^2 ∧
    (0 ≤ e → 0 ≤ Q) := by
  intro Q
  have h : Q = (∑ i, f i * Real.exp (-t i))^2 +
      e * Real.exp (-T) * (∑ i, f i * Real.exp (t i))^2 := by
    unfold Q
    simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [reflected_entry]
    ring
  exact ⟨h, fun he => by rw [h]; positivity⟩

/-- **Proved:** For every positive circumference the negative seam has zero antipodal
correlation and a strictly negative diagonal reflection test at three eighths of a turn.
**Intuition:** The naive reflected spin is inadmissible in this sector even though its
ordinary correlation has a Hilbert realisation. -/
@[unconditional]
theorem twisted_reflection_obstruction {T : ℝ} (hT : 0 < T) :
    reflected T (-1) (T/4) (T/4) = 0 ∧
    reflected T (-1) (3*T/8) (3*T/8) < 0 := by
  unfold reflected flow
  rw [sew, sew, (closed_correlation _ _).1, (closed_correlation _ _).1,
    show T-(T/4+T/4) = T/4+T/4 by ring]
  constructor
  · ring
  · have h : Real.exp (-(3*T/8+3*T/8)) < Real.exp (-(T-(3*T/8+3*T/8))) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith

open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor (vacuumOverlapProd)

/-- **Proved:** If the very same ordered axis pairs supply the measured steps and the
product-state site ratios, their net absolute correlation is at most the squared vacuum
overlap. This includes arbitrary nonuniform lengths and pole reversals.
**Intuition:** Refining one edge at fixed contrast cannot erase its product vacuum. -/
@[unconditional]
theorem overlap_bound (u v : ℕ → Axis) (N : ℕ) :
    (∏ k ∈ Finset.range N, |dot3 (u k) (v k)|) ≤
      vacuumOverlapProd (fun k => rp2Ratio (u k) (v k)) N ^ 2 := by
  unfold vacuumOverlapProd
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => ?_)
  let a := |dot3 (u k) (v k)|
  have ha : 0 ≤ a := abs_nonneg _
  have h : 1 / (1 + (1 - a) / (1 + a)) = (1 + a) / 2 := by
    have hd : 1+a ≠ 0 := by positivity
    rw [show 1 + (1-a)/(1+a) = 2/(1+a) by field_simp; ring]
    rw [one_div, inv_div]
  change a ≤ (1 / (1 + (1 - a) / (1 + a)))^2
  rw [h]
  nlinarith [sq_nonneg (1-a)]

/-- **Proved:** Under the same identification, vanishing vacuum overlap forces the
difference between the two closed seam traces to vanish, even for changing partitions.
**Intuition:** An infinite reservoir of independent switches needs a separate comparison
with the sites of a single subdivided edge. -/
@[unconditional]
theorem vanishing_seam_contrast (u v : ℕ → ℕ → Axis) (N : ℕ → ℕ)
    (h : Filter.Tendsto
      (fun n => vacuumOverlapProd (fun k => rp2Ratio (u n k) (v n k)) (N n))
        Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n =>
      let c := ∏ k ∈ Finset.range (N n), dot3 (u n k) (v n k)
      trace (kernel c * kernel 1) - trace (kernel c * kernel (-1)))
      Filter.atTop (nhds 0) := by
  have h₀ : Filter.Tendsto
      (fun n => ∏ k ∈ Finset.range (N n), dot3 (u n k) (v n k))
      Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h₂ := h.pow 2
    rw [show (0:ℝ)^2 = 0 by norm_num] at h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun n => norm_nonneg _) (fun n => ?_)
    simp only [sub_zero, Real.norm_eq_abs, Finset.abs_prod]
    exact overlap_bound (u n) (v n) (N n)
  simp only [(closed_seam _ _).1, mul_one, mul_neg_one]
  simpa using h₀.add h₀

/-- **Proved:** Every sequence of pairs giving the certified Roman alternation loses seam
contrast if it is placed in series on one path.
**Intuition:** A spatial array of sites and subdivisions of one return have different limits. -/
@[unconditional]
theorem roman_sequence_in_series (u v : ℕ → Axis)
    (h : ∀ k, rp2Ratio (u k) (v k) = romanSingSeq k) :
    Filter.Tendsto (fun n =>
      let c := ∏ k ∈ Finset.range n, dot3 (u k) (v k)
      trace (kernel c * kernel 1) - trace (kernel c * kernel (-1)))
      Filter.atTop (nhds 0) := by
  apply vanishing_seam_contrast (fun _ => u) (fun _ => v) (fun n => n)
  simp only [h]
  exact roman_surface_intrinsic_type_iii1_and_d3_roots.2.2.2.1

end

end UniversalRelativityCert.Frontiers.RomanEdgeRefinementAndClosedTransport
