import UniversalRelativityCert.Frontiers.GenusTwoHarmonicDescent

/-!
# Character sums on the two elliptic quotients

**Proved:** Over every finite field of characteristic different from two and
three the quintic sum splits when minus three has a square root and vanishes
otherwise. Nonsquare minus one also forces vanishing.
**Intuition:** The splitting field of an exchange changes the visible local trace.

**Scope:** The chosen hyperelliptic equation at good finite fields, including
extensions.
**Verification status:** The branched cover and point-counting observation
are supplied. No continuous clock is assumed.
-/

namespace UniversalRelativityCert.Frontiers.GenusTwoTraceAndTransport

open UniversalRelativityCert.Frontiers.GenusTwoHarmonicDescent
open Finset

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def traceSum (f : K → K) : ℤ := ∑ x, quadraticChar K (f x)

private theorem sheet {a w : K} (ha : a^2 = -3) (hw : w ≠ 0) :
    quadraticChar K (cubic a (base w)) =
      quadraticChar K (quintic w) * quadraticChar K ((w+a)^2) := by
  have h : cubic a (base w) * (w^2)^2 = quintic w * (w+a)^2 := by
    unfold base cubic quintic
    field_simp
    ring_nf
    simp only [ha]
    ring
  have e := congrArg (quadraticChar K) h
  rwa [map_mul, quadraticChar_sq_one' (pow_ne_zero 2 hw), mul_one, map_mul] at e

def fibre (x : K) := univ.filter fun w ↦ w^2 - 3 = x*w

private theorem onFibre {w x : K} (hw : w ≠ 0) :
    w ∈ fibre x ↔ base w = x := by
  simp only [fibre, mem_filter, mem_univ, true_and, base]
  rw [show w - 3/w = (w^2-3)/w by field_simp,div_eq_iff hw]

private theorem empty_case {a x : K} (ha : a^2 = -3) (h2 : (2 : K) ≠ 0)
    (h : fibre x = ∅) :
    quadraticChar K (cubic a x) + quadraticChar K (cubic (-a) x) = 0 := by
  have hn : ¬ IsSquare ((x+2*a)*(x+2*(-a))) := by
    rintro ⟨d,hd⟩
    have hm : (x+d)/2 ∈ fibre x := by
      simp only [fibre, mem_filter, mem_univ, true_and]
      field_simp
      linear_combination -hd - 4*ha
    simp [h] at hm
  have e := quadraticChar_neg_one_iff_not_isSquare.mpr hn
  rw [map_mul] at e
  unfold cubic
  rw [map_mul, map_mul, ← add_mul]
  have hz : quadraticChar K (x+2*a) + quadraticChar K (x+2*(-a)) = 0 := by
    by_cases h0 : x+2*a = 0
    · simp [h0] at e
    rcases quadraticChar_dichotomy h0 with hs|hs <;> rw [hs] at e ⊢ <;> linarith
  rw [hz,zero_mul]

private theorem fibre_trace {a : K} (ha : a^2 = -3) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (x : K) :
    ∑ w ∈ fibre x, quadraticChar K (quintic w) =
      quadraticChar K (cubic a x) + quadraticChar K (cubic (-a) x) := by
  rcases (fibre x).eq_empty_or_nonempty with he|⟨w,hw⟩
  · rw [he, sum_empty, empty_case ha h2 he]
  have nz (t : K) (ht : t ∈ fibre x) : t ≠ 0 := by
    rintro rfl
    simp [fibre,h3] at ht
  have hw0 := nz w hw
  have hneg : (-a)^2 = -3 := by rw [neg_sq,ha]
  have hwx := (onFibre hw0).mp hw
  have heq := (mem_filter.mp hw).2
  let v := x-w
  have hvw : v*w = a^2 := by unfold v; rw [ha]; linear_combination -heq
  have hf : fibre x = {w,v} := by
    ext t
    simp only [fibre,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    rw [← sub_eq_zero, ← sub_eq_zero (a := t) (b := w),
      ← sub_eq_zero (a := t) (b := v), ← mul_eq_zero]
    rw [show t^2-3-x*t = (t-w)*(t-v) by unfold v; linear_combination heq]
  have hv : v ∈ fibre x := by simp [hf]
  have hv0 := nz v hv
  have hvx := (onFibre hv0).mp hv
  rw [hf, ← hwx, sheet ha hw0, sheet hneg hw0]
  by_cases hd : w = v
  · rw [← hd] at hvw
    have hs : w = a ∨ w = -a := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq,hvw])
    have hwa : a ≠ 0 := by rintro rfl; simp [h3] at ha
    rw [← hd,insert_eq_of_mem (mem_singleton_self w),sum_singleton]
    rcases hs with rfl|rfl
    · rw [quadraticChar_sq_one' (show w+w ≠ 0 by rw [← two_mul]; exact mul_ne_zero h2 hw0)]
      simp
    · rw [quadraticChar_sq_one' (show -a + -a ≠ 0 by
          rw [← two_mul]; exact mul_ne_zero h2 (neg_ne_zero.mpr hwa))]
      simp
  have sep (b : K) (hb : b^2 = a^2) : w+b ≠ 0 ∧ v+b ≠ 0 := by
    constructor
    · intro h
      apply hd
      apply mul_right_cancel₀ hw0
      rw [hvw,show w = -b by linear_combination h,← sq, neg_sq,hb]
    · intro h
      apply hd
      apply mul_left_cancel₀ hv0
      rw [hvw,show v = -b by linear_combination h,← sq, neg_sq,hb]
  obtain ⟨hp,hq⟩ := sep a rfl
  have hm := (sep (-a) (neg_sq a)).1
  have ht : quadraticChar K (quintic w) = quadraticChar K (quintic v) := by
    have h := congrArg (fun z ↦ quadraticChar K (cubic a z)) (hwx.trans hvx.symm)
    rwa [sheet ha hw0,sheet ha hv0,quadraticChar_sq_one' hp,
      quadraticChar_sq_one' hq,mul_one,mul_one] at h
  rw [sum_pair hd, quadraticChar_sq_one' hp, quadraticChar_sq_one' hm, mul_one, ht]

/-- **Proved:** The two cubic character sums give the full quintic sum over
every finite field containing the splitting scalar, including all fibres with
a double root or with no rational preimage.
**Intuition:** The elliptic traces add only after retaining the branch weights. -/
@[unconditional]
theorem split_trace {a : K} (ha : a^2 = -3) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) :
    traceSum (quintic (K := K)) = traceSum (cubic a) + traceSum (cubic (-a)) := by
  unfold traceSum
  rw [← sum_add_distrib, ← Finset.sum_fiberwise univ base
    (fun w : K ↦ quadraticChar K (quintic w))]
  apply sum_congr rfl
  intro x _
  rw [← fibre_trace ha h2 h3 x]
  unfold fibre
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases hw : w = 0
  · simp [hw,quintic]
  have he := onFibre (x := x) hw
  simp only [fibre,mem_filter,mem_univ,true_and] at he
  simp only [he]

/-- **Proved:** Either nonsquare kills the trace. The second cancellation
uses the reciprocal permutation extended by zero.
**Intuition:** Frobenius can exchange two contributions rather than preserve each. -/
@[unconditional]
theorem vanishing (h3 : (3 : K) ≠ 0)
    (h : ¬ IsSquare (-1 : K) ∨ ¬ IsSquare (-3 : K)) :
    traceSum (quintic (K := K)) = 0 := by
  rcases h with h|h
  · exact quadraticChar_sum_comp_eq_zero_of_odd h
      (f := quintic) (by intro w; unfold quintic; ring)
  let e : K ≃ K := Function.Involutive.toPerm (fun w : K ↦ -3/w) (by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    field_simp)
  have hs (w : K) :
      quadraticChar K (quintic (e w)) = -quadraticChar K (quintic w) := by
    change quadraticChar K (quintic (-3/w)) = _
    by_cases hw : w = 0
    · simp [hw,quintic]
    have he : quintic (-3/w) * (w^3)^2 = (-3)*3^2*quintic w := by
      unfold quintic
      field_simp
      ring
    have hc := congrArg (quadraticChar K) he
    rwa [map_mul,quadraticChar_sq_one' (pow_ne_zero 3 hw),mul_one,
      map_mul,map_mul,quadraticChar_sq_one' h3,
      quadraticChar_neg_one_iff_not_isSquare.mpr h,mul_one,neg_one_mul] at hc
  have hv := e.sum_comp (fun w ↦ quadraticChar K (quintic w))
  simp only [hs,sum_neg_distrib] at hv
  unfold traceSum
  linarith

end

end UniversalRelativityCert.Frontiers.GenusTwoTraceAndTransport
