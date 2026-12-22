import UniversalRelativityCert.Frontiers.PenroseWallClearance

/-!
# Physical motion at a fixed fivefold cut

**Proved:** Bounded tracking by accepted lifts forces the golden speed ratio
on an antisymmetric line. The floor construction gives actual cube witnesses.
**Intuition:** The accumulated internal drift is distinguishable from a bounded
rounding error even when no exact wall hit is seen.

**Scope:** The marked five-coordinate cube model of the four windows.
**Verification status:** The star projection, straight motion and a fixed cut
are comparison inputs. Sampling at integer ticks requires no smooth evolution.
-/

namespace UniversalRelativityCert.Frontiers.PenroseFixedCutWalk

open UniversalRelativityCert.Frontiers.PenroseWallClearance
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor (phi)
open UniversalRelativityCert.Frontiers.ArakiWoodsFactorialityAndPenroseTypeIII1
  (phi_sq irrational_phi)

noncomputable section

abbrev V := Fin 5 → ℝ

def mass (z : V) := z 0 + z 1 + z 2 + z 3 + z 4
def realPart (z : V) := 2*z 0 - phi*(z 1+z 4) + (phi-1)*(z 2+z 3)
def skew (z : V) := z 4 - z 1 + phi*(z 2-z 3)
def coords (n : Lift) : V := fun i ↦ n i
def physical (z : V) := mass z = 0 ∧ realPart z = 0 ∧ skew z = 0

/-- **Proved:** The two star coordinates are the previous normal and twice
the previous tangent on integral lifts.
**Intuition:** Use the identical cut for edge detection and motion. -/
@[unconditional]
theorem same_projection (n : Lift) :
    mass (coords n) = (total n : ℝ) ∧ realPart (coords n) = normal 0 n ∧
    skew (coords n) = 2 * tangent 0 n := by
  norm_num [coords, mass, realPart, skew, normal, row, PenroseWallClearance.star, tangent, total, Fin.reduceMul]
  repeat' first | constructor | ring1

def centre (h : Lift) : ℝ := total h / (5:ℝ)
def relative (h n : Lift) : V := fun i ↦ (n i : ℝ) - h i + centre h
def cube (z : V) := ∀ i, z i ∈ Set.Ioo (0:ℝ) 1

/-- The same open-cube witness supplies both star coordinates and the slice. -/
def accepted (h n : Lift) :=
  ∃ u : V, cube u ∧ mass u = (total n : ℝ) ∧
    realPart u = realPart (relative h n) ∧ skew u = skew (relative h n)

private theorem relative_mass (h n : Lift) : mass (relative h n) = (total n : ℝ) := by
  simp only [mass, relative, centre, total, Int.cast_add]
  ring

/-- **Proved:** A cube witness forces the lift to lie on one of the four slices.
**Intuition:** The missing fifth class is excluded by the open cube. -/
@[unconditional]
theorem four_slices {h n : Lift} (hn : accepted h n) : 1 ≤ total n ∧ total n ≤ 4 := by
  obtain ⟨u,hu,hm,_⟩ := hn
  unfold mass at hm
  have hb : 0 < (total n : ℝ) ∧ (total n : ℝ) < 5 := by
    constructor <;> linarith [(hu 0).1, (hu 0).2, (hu 1).1, (hu 1).2, (hu 2).1,
      (hu 2).2, (hu 3).1, (hu 3).2, (hu 4).1, (hu 4).2]
  have : (0 : ℤ) < total n ∧ total n < 5 := by exact_mod_cast hb
  omega

private theorem witness {h n : Lift} {d : V} (hd : physical d)
    (hu : cube (relative h n - d)) : accepted h n := by
  obtain ⟨hm,hr,hs⟩ := hd
  refine ⟨_, hu, ?_, ?_, ?_⟩
  · rw [← relative_mass h n]
    simp only [mass, Pi.sub_apply] at hm ⊢
    linarith
  · simp only [realPart, Pi.sub_apply] at hr ⊢
    linarith
  · simp only [skew, Pi.sub_apply] at hs ⊢
    linarith

def ray (a t : ℝ) : V := ![0,t,a*t,-(a*t),-t]

/-- **Proved:** The skew displacement accumulates linearly in the mismatch
of the two speeds. At the golden ratio the line lies in the physical plane.
**Intuition:** The two signed pairs of coordinates compensate. -/
@[unconditional]
theorem drift (a t : ℝ) :
    skew (ray a t) = 2*(phi*a-1)*t ∧ physical (ray (phi-1) t) := by
  norm_num [ray, physical, skew, realPart, mass]
  repeat' first | constructor | ring1 | linear_combination 2*t * phi_sq

/-- A lift tracks the proposed displacement up to bounded coordinate error.
This allows arbitrary rounding rules, including correlated choices. -/
def tracks (h n : Lift) (d : V) (C : ℝ) :=
  ∀ i, |relative h n i - d i| ≤ C

private theorem skew_bound {z : V} {C : ℝ} (hz : ∀ i, |z i| ≤ C) :
    |skew z| ≤ 2*(1+phi)*C := by
  have hp : 0 < phi := by unfold phi; positivity
  have h (i j : Fin 5) : |z i - z j| ≤ 2*C :=
    (abs_sub _ _).trans (by linarith [hz i, hz j])
  unfold skew
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos hp]
  nlinarith [h 4 1, mul_le_mul_of_nonneg_left (h 2 3) hp.le]

/-- **Proved:** Every accepted lift tracking the ray obeys an explicit
finite-time drift bound, independent of the rounding algorithm.
**Intuition:** A wrong speed can agree over a short patch and must eventually escape. -/
@[unconditional]
theorem escape_bound {h n : Lift} {a t C : ℝ} (hn : accepted h n)
    (ht : tracks h n (ray a t) C) :
    |phi*a-1| * |t| ≤ (1+phi)*(1+C) := by
  obtain ⟨u,hu,_,_,hs⟩ := hn
  have hb := skew_bound (z := u) (C := 1) (fun i ↦ by
    rw [abs_of_pos (hu i).1]; exact (hu i).2.le)
  have hc := skew_bound (z := relative h n - ray a t) (C := C) ht
  have he : skew (ray a t) = skew u - skew (relative h n - ray a t) := by
    rw [hs]
    simp only [skew, Pi.sub_apply]
    ring
  have hd := (abs_sub (skew u) (skew (relative h n - ray a t))).trans (add_le_add hb hc)
  rw [← he, (drift a t).1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hd
  linarith

/-- Unbounded forward tracking keeps one shift and one error budget. -/
def persists (h : Lift) (a : ℝ) :=
  ∃ C : ℝ, ∀ k : ℕ, ∃ n : Lift, accepted h n ∧ tracks h n (ray a k) C

private theorem forced {h : Lift} {a : ℝ} (hp : persists h a) : a = phi-1 := by
  obtain ⟨C,hC⟩ := hp
  have he : phi*a - 1 = 0 := by
    by_contra h
    obtain ⟨k,hk⟩ := exists_nat_gt ((1+phi)*(1+C) / |phi*a-1|)
    obtain ⟨n,hn,ht⟩ := hC k
    have hb := escape_bound hn ht
    rw [abs_of_nonneg ((Nat.cast_nonneg k) : (0:ℝ) ≤ k)] at hb
    linarith [(div_lt_iff₀ (abs_pos.mpr h)).mp hk]
  have hφ : 0 < phi := by unfold phi; positivity
  apply mul_left_cancel₀ hφ.ne'
  nlinarith [phi_sq]

def phase (h : Lift) (t : ℝ) (i : Fin 5) := centre h - ray (phi-1) t i
def tile (h : Lift) (t : ℝ) : Lift := fun i ↦ h i - ⌊phase h t i⌋
def event (h : Lift) (t : ℝ) (i : Fin 5) := ∃ m : ℤ, phase h t i = m

private theorem residual (h : Lift) (t : ℝ) (i : Fin 5) :
    relative h (tile h t) i - ray (phi-1) t i = Int.fract (phase h t i) := by
  simp only [relative, tile, Int.cast_sub, Int.fract, phase]
  ring

/-- **Proved:** Between coordinate crossings the floor rule supplies a common
cube witness with error below one, at the original cut.
**Intuition:** A step changes the candidate lift while the shift remains fixed. -/
@[unconditional]
theorem open_tile (h : Lift) (t : ℝ) (ht : ∀ i, ¬ event h t i) :
    accepted h (tile h t) ∧ tracks h (tile h t) (ray (phi-1) t) 1 := by
  constructor
  · apply witness (drift 0 t).2
    intro i
    rw [Pi.sub_apply, residual]
    have hn : Int.fract (phase h t i) ≠ 0 := by
      rw [Ne, Int.fract_eq_zero_iff]
      rintro ⟨m,hm⟩
      exact ht i ⟨m,hm.symm⟩
    exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) hn.symm, Int.fract_lt_one _⟩
  · intro i
    rw [residual, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le

private theorem centre_ne {h : Lift} (hh : regular h) (m : ℤ) :
    centre h ≠ m ∧ 2 * centre h ≠ m := by
  have hd := (shift_iff h).mp hh
  unfold centre
  constructor
  · intro e
    have he : total h = 5*m := by
      exact_mod_cast (show (total h : ℝ) = 5*m by linarith)
    omega
  · intro e
    have he : 2*total h = 5*m := by
      exact_mod_cast (show 2*(total h : ℝ) = 5*m by linarith)
    omega

private theorem slow_ne {h : Lift} (hh : regular h) (q : ℚ) (m : ℤ) :
    centre h - (phi-1)*q ≠ m := by
  intro e
  by_cases hq : q = 0
  · apply (centre_ne hh m).1
    simpa [hq] using e
  apply irrational_phi
  refine ⟨1 + ((total h : ℚ)/5-m)/q, ?_⟩
  push_cast
  unfold centre at e
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  field_simp
  linarith

private theorem slow_free {h : Lift} (hh : regular h) (q : ℚ) :
    ¬ event h q 2 ∧ ¬ event h q 3 := by
  constructor
  · rintro ⟨m,e⟩
    exact slow_ne hh q m e
  · rintro ⟨m,e⟩
    apply slow_ne hh (-q) m
    change centre h - -((phi-1)*(q:ℝ)) = _ at e
    rw [Rat.cast_neg, mul_neg]
    exact e

/-- **Proved:** Every integral tick lies in an open cell for each regular
integral shift, with no condition on the five coordinates beyond their sum.
**Intuition:** Sampling at ticks misses all intermediate grid events. -/
@[unconditional]
theorem tick_free {h : Lift} (hh : regular h) (k : ℤ) (i : Fin 5) :
    ¬ event h k i := by
  have hs := slow_free hh (k : ℚ)
  push_cast at hs
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue] <;> rintro ⟨m,e⟩
  · apply (centre_ne hh m).1
    simpa [phase,ray] using e
  · apply (centre_ne hh (m+k)).1
    simp [phase,ray] at e
    push_cast
    linarith
  · exact hs.1 ⟨m,e⟩
  · exact hs.2 ⟨m,e⟩
  · apply (centre_ne hh (m-k)).1
    simp [phase,ray] at e
    push_cast
    linarith

/-- **Proved:** A fixed regular integral cut admits uniformly bounded tracking
at all natural ticks exactly for the reciprocal golden speed.
**Intuition:** The golden ratio is forced by staying in one bounded window
system, even with unrestricted choices of lifts at different ticks. -/
@[unconditional]
theorem persists_iff {h : Lift} (hh : regular h) (a : ℝ) :
    persists h a ↔ a = phi-1 := by
  refine ⟨forced, ?_⟩
  rintro rfl
  refine ⟨1, fun k ↦ ⟨tile h k, open_tile h _ ?_⟩⟩
  simpa using tick_free hh (k : ℤ)

private theorem fast_rat {h : Lift} {t : ℝ} (ht : event h t 1 ∨ event h t 4) :
    ∃ q : ℚ, t = q := by
  rcases ht with ⟨m,he⟩ | ⟨m,he⟩
  · refine ⟨(total h : ℚ)/5-m, ?_⟩
    simp [phase,ray,centre] at he
    push_cast
    linarith
  · refine ⟨(m : ℚ)-(total h : ℚ)/5, ?_⟩
    simp [phase,ray,centre] at he
    push_cast
    linarith

/-- **Proved:** No two coordinate faces are reached simultaneously. The
zeroth coordinate is stationary away from the grid.
**Intuition:** The integral shift fixes the common phase of the four clocks. -/
@[unconditional]
theorem single_event {h : Lift} (hh : regular h) (t : ℝ) :
    ¬ event h t 0 ∧ ∀ i j, event h t i → event h t j → i = j := by
  have h0 : ¬ event h t 0 := by
    rintro ⟨m,e⟩
    apply (centre_ne hh m).1
    simpa [phase,ray] using e
  have h14 : ¬(event h t 1 ∧ event h t 4) := by
    rintro ⟨⟨m,hm⟩, ⟨n,hn⟩⟩
    apply (centre_ne hh (m+n)).2
    simp [phase,ray] at hm hn
    push_cast
    linarith
  have h23 : ¬(event h t 2 ∧ event h t 3) := by
    rintro ⟨⟨m,hm⟩, ⟨n,hn⟩⟩
    apply (centre_ne hh (m+n)).2
    simp [phase,ray] at hm hn
    push_cast
    linarith
  have hs : event h t 1 ∨ event h t 4 → ¬ event h t 2 ∧ ¬ event h t 3 := by
    intro hf
    obtain ⟨q,rfl⟩ := fast_rat hf
    exact slow_free hh q
  refine ⟨h0, fun i j hi hj ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue] at * <;> tauto

def unit (i : Fin 5) : Lift := fun j ↦ if j = i then 1 else 0

private theorem identify {h n : Lift} {t : ℝ} (hu : cube (relative h n - ray (phi-1) t)) :
    tile h t = n ∧ accepted h n := by
  refine ⟨?_, witness (drift 0 t).2 hu⟩
  funext i
  have hi := hu i
  simp only [Set.mem_Ioo, relative, Pi.sub_apply] at hi
  have hf : ⌊phase h t i⌋ = h i - n i := by
    rw [Int.floor_eq_iff, Int.cast_sub, phase]
    constructor <;> linarith
  rw [tile, hf, sub_sub_cancel]

open Filter Topology

private theorem near_face {h : Lift} (hh : regular h) {t : ℝ} {i : Fin 5}
    (he : event h t i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s-t| < δ →
      ∀ j, (relative h (tile h t) - ray (phi-1) s) j ∈
        Set.Ioo (if j = i then (-1:ℝ) else 0) 1 := by
  have hv : ∀ᶠ s in 𝓝 t, ∀ j, (relative h (tile h t) - ray (phi-1) s) j ∈
      Set.Ioo (if j = i then (-1:ℝ) else 0) 1 := by
    rw [Filter.eventually_all]
    intro j
    have hc : Continuous (fun s ↦ (relative h (tile h t) - ray (phi-1) s) j) := by
      fin_cases j <;> simp [ray] <;> fun_prop
    apply hc.continuousAt.eventually
    apply isOpen_Ioo.eventually_mem
    change (relative h (tile h t) - ray (phi-1) t) j ∈ _
    rw [Pi.sub_apply, residual]
    refine ⟨?_, Int.fract_lt_one _⟩
    split
    · exact lt_of_lt_of_le (by norm_num) (Int.fract_nonneg _)
    next hj =>
      apply lt_of_le_of_ne (Int.fract_nonneg _)
      intro hz
      obtain ⟨m,hm⟩ := Int.fract_eq_zero_iff.mp hz.symm
      exact hj ((single_event hh t).2 _ _ ⟨m,hm.symm⟩ he)
  simpa only [Real.dist_eq] using Metric.eventually_nhds_iff.mp hv

private theorem cross_value {h : Lift} {t : ℝ} {i : Fin 5}
    (he : event h t i) (s : ℝ) :
    (relative h (tile h t) - ray (phi-1) s) i = ray (phi-1) 1 i * (t-s) := by
  obtain ⟨m,hm⟩ := he
  have hz := residual h t i
  rw [hm, Int.fract_intCast] at hz
  rw [Pi.sub_apply, sub_eq_zero.mp hz]
  fin_cases i <;> simp [ray] <;> ring

/-- **Proved:** Each crossing has two accepted neighbours differing by one
signed unit step. Every sufficiently close sample on each side gives the same
respective neighbour, and the unshifted event retains both incidences.
**Intuition:** Passing a grid face moves the vertex without moving the cut. -/
@[unconditional]
theorem edge_crossing {h : Lift} (hh : regular h) {t : ℝ} {i : Fin 5}
    (he : event h t i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      let n := tile h t
      accepted h n ∧ accepted h (n + unit i) ∧
      ((tile h (t-ε) = n ∧ tile h (t+ε) = n + unit i) ∨
       (tile h (t+ε) = n ∧ tile h (t-ε) = n + unit i)) := by
  obtain ⟨δ,hδ,hb⟩ := near_face hh he
  have hi : i ≠ 0 := fun h0 ↦ (single_event hh t).1 (h0 ▸ he)
  have hp : 1 < phi := by
    unfold phi
    nlinarith [Real.sqrt_nonneg 5, show (Real.sqrt 5)^2 = 5 from Real.sq_sqrt (by norm_num)]
  have hn : ray (phi-1) 1 i ≠ 0 := by
    fin_cases i <;> simp [ray] at hi ⊢ <;> linarith
  refine ⟨δ,hδ,fun ε hε hsmall ↦ ?_⟩
  let n := tile h t
  have edge (s : ℝ) (hs : |s-t| < δ) :
      (0 < ray (phi-1) 1 i * (t-s) → tile h s = n ∧ accepted h n) ∧
      (ray (phi-1) 1 i * (t-s) < 0 → tile h s = n + unit i ∧ accepted h (n + unit i)) := by
    have hf := hb s hs
    constructor
    · intro hpos
      apply identify
      intro j
      by_cases hj : j = i
      · subst j
        exact ⟨by unfold n; rw [cross_value he]; exact hpos, (hf i).2⟩
      simpa [hj] using hf j
    · intro hneg
      apply identify
      intro j
      by_cases hj : j = i
      · subst j
        have hlow := (hf i).1
        rw [ite_eq_left rfl] at hlow
        rw [← cross_value he] at hneg
        simp only [Set.mem_Ioo, relative, Pi.add_apply, Pi.sub_apply, unit, ite_eq_left,
          Int.cast_add, Int.cast_one, n] at hlow hneg ⊢
        constructor <;> linarith
      simpa [hj, n, relative, unit] using hf j
  have hl := edge (t-ε) (by rw [show t-ε-t = -ε by ring, abs_neg, abs_of_pos hε]; exact hsmall)
  have hr := edge (t+ε) (by rw [add_sub_cancel_left, abs_of_pos hε]; exact hsmall)
  rw [sub_sub_cancel] at hl
  rw [show t-(t+ε) = -ε by ring, mul_neg] at hr
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hz := mul_neg_of_neg_of_pos hneg hε
    exact ⟨(hr.1 (neg_pos.mpr hz)).2, (hl.2 hz).2,
      Or.inr ⟨(hr.1 (neg_pos.mpr hz)).1,(hl.2 hz).1⟩⟩
  · have hz := mul_pos hpos hε
    exact ⟨(hl.1 hz).2, (hr.2 (neg_neg_of_pos hz)).2,
      Or.inl ⟨(hl.1 hz).1,(hr.2 (neg_neg_of_pos hz)).1⟩⟩

/-- Measured displacement from the initial lift, invariant under adding a
different constant vector to either representative. -/
def displacement (h : Lift) (k : ℕ) (i : Fin 5) : ℤ :=
  (tile h k i - tile h k 0) - (tile h 0 i - tile h 0 0)

/-- **Proved:** The first displacement grows by exactly one per tick. The
second differs from the reciprocal golden multiple of the tick by less than one.
**Intuition:** The track escapes every finite patch with bounded transverse error. -/
@[unconditional]
theorem tick_displacement (h : Lift) (k : ℕ) :
    displacement h k 1 = k ∧
    |(displacement h k 2 : ℝ) - (phi-1)*k| < 1 := by
  have h0 : tile h k 0 = tile h 0 0 := by simp [tile, phase, ray]
  constructor
  · rw [displacement,h0]
    simp [tile, phase, ray, Int.floor_sub_natCast]
    omega
  have hb : (displacement h k 2 : ℝ) - (phi-1)*k =
      Int.fract (phase h k 2) - Int.fract (phase h 0 2) := by
    rw [displacement,h0, ← residual, ← residual]
    simp only [relative, Int.cast_sub]
    norm_num [ray]
    ring
  rw [hb, abs_lt]
  constructor <;> linarith [Int.fract_nonneg (phase h k 2), Int.fract_lt_one (phase h k 2),
    Int.fract_nonneg (phase h 0 2), Int.fract_lt_one (phase h 0 2)]

/-- **Proved:** No positive integral period can repeat the same displacement
at every starting tick, even in the second coordinate relative to the zeroth.
**Intuition:** A periodic tick schedule would have a rational mean speed. -/
@[unconditional]
theorem no_period (h : Lift) (q : ℕ) (hq : 0 < q) (b : ℤ) :
    ¬ ∀ k : ℕ, displacement h (k+q) 2 = displacement h k 2 + b := by
  intro hp
  have many (m : ℕ) : displacement h (m*q) 2 = (m : ℤ)*b := by
    induction m with
    | zero => simp [displacement]
    | succ m ih => rw [Nat.succ_mul, hp, ih, Nat.cast_succ]; ring
  have he : (b : ℝ) - (phi-1)*q = 0 := by
    by_contra hn
    obtain ⟨m,hm⟩ := exists_nat_gt (1 / |(b : ℝ) - (phi-1)*q|)
    have hb := (tick_displacement h (m*q)).2
    rw [many, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      show (m:ℝ)*b - (phi-1)*(m*(q:ℝ)) = m*((b:ℝ) - (phi-1)*q) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hb
    exact (not_lt.mpr hb.le) ((div_lt_iff₀ (abs_pos.mpr hn)).mp hm)
  apply irrational_phi
  refine ⟨(b:ℚ)/q + 1, ?_⟩
  push_cast
  have hq' : (0:ℝ) < q := by positivity
  field_simp
  linarith

/-- **Proved:** Every open unit tick interval contains a face event on the
first coordinate, regardless of the chosen regular lift.
**Intuition:** The tick observations omit real intermediate steps. -/
@[unconditional]
theorem between_ticks {h : Lift} (hh : regular h) (k : ℕ) :
    ∃ t ∈ Set.Ioo (k : ℝ) (k+1), event h t 1 := by
  have hl := Int.fract_nonneg (centre h)
  have hn : 0 < Int.fract (centre h) := by
    refine lt_of_le_of_ne hl ?_
    intro hz
    obtain ⟨m,hm⟩ := Int.fract_eq_zero_iff.mp hz.symm
    exact (centre_ne hh m).1 hm.symm
  refine ⟨k + Int.fract (centre h), ⟨by linarith,by linarith [Int.fract_lt_one (centre h)]⟩,
    ⌊centre h⌋ - k, ?_⟩
  change centre h - ((k:ℝ) + Int.fract (centre h)) = _
  rw [Int.fract, Int.cast_sub, Int.cast_natCast]
  ring

private theorem golden_range : 1 < phi ∧ phi < 2 := by
  unfold phi
  constructor <;> nlinarith [Real.sqrt_nonneg 5,
    show (Real.sqrt 5)^2 = 5 from Real.sq_sqrt (by norm_num)]

/-- **Proved:** Each of the four active coordinates crosses at most once
inside a unit tick interval. There is no accumulation of edges in finite time.
**Intuition:** The event order gives a finite refinement of every tick. -/
@[unconditional]
theorem separated {h : Lift} (hh : regular h) {s t : ℝ} {i : Fin 5}
    (hs : event h s i) (ht : event h t i) (hd : |s-t| < 1) : s = t := by
  have hi : i ≠ 0 := fun h0 ↦ (single_event hh s).1 (h0 ▸ hs)
  obtain ⟨m,hm⟩ := hs
  obtain ⟨n,hn⟩ := ht
  have hp : 0 < phi-1 := by linarith [golden_range.1]
  have hu : phi-1 < 1 := by linarith [golden_range.2]
  have hv : |(phi-1)*(s-t)| < 1 := by
    rw [abs_mul, abs_of_pos hp]
    exact (mul_lt_mul_of_pos_left hd hp).trans (by linarith)
  have he : |(m:ℝ)-n| < 1 := by
    rw [← hm, ← hn]
    rw [abs_lt] at hd hv ⊢
    fin_cases i <;> simp [phase,ray] at hi ⊢ <;> constructor <;> linarith
  have hz : |m-n| < (1:ℤ) := by exact_mod_cast he
  rw [abs_lt] at hz
  have hmn : m = n := by omega
  subst n
  have hst := hm.trans hn.symm
  fin_cases i <;> simp [phase,ray,hp.ne'] at hi hst <;> exact hst

/-- **Proved:** Away from the grid events the chosen candidate is locally
constant. Each witness uses the same shift.
**Intuition:** All changes of tile are accounted for by the face test. -/
@[unconditional]
theorem between_events {h : Lift} {t : ℝ} (ht : ∀ i, ¬ event h t i) :
    ∀ᶠ s in 𝓝 t, tile h s = tile h t := by
  have hu : ∀ᶠ s in 𝓝 t, cube (relative h (tile h t) - ray (phi-1) s) := by
    unfold cube
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun s ↦ (relative h (tile h t) - ray (phi-1) s) i) := by
      fin_cases i <;> simp [ray] <;> fun_prop
    apply hc.continuousAt.eventually
    apply isOpen_Ioo.eventually_mem
    change (relative h (tile h t) - ray (phi-1) t) i ∈ _
    rw [Pi.sub_apply, residual]
    refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) ?_, Int.fract_lt_one _⟩
    intro hz
    obtain ⟨m,hm⟩ := Int.fract_eq_zero_iff.mp hz.symm
    exact ht i ⟨m,hm.symm⟩
  exact hu.mono fun _ hs ↦ (identify hs).1

/-- Physical imaginary projection in units of sin(2π/5). -/
def forward (n : Lift) : ℝ :=
  (n 1 : ℝ) - n 4 + (phi-1)*((n 2 : ℝ) - n 3)

/-- **Proved:** At integer ticks the physical forward projection travels
at least two units per tick on average from the starting vertex.
**Intuition:** Unbounded motion survives the projection to the physical plane. -/
@[unconditional]
theorem physical_escape (h : Lift) (k : ℕ) :
    2*(k:ℝ) ≤ forward (tile h k) - forward (tile h 0) := by
  have hp : 0 < phi-1 := by linarith [golden_range.1]
  have ha : 0 ≤ (phi-1)*k := mul_nonneg hp.le (Nat.cast_nonneg k)
  have hb : ⌊centre h - (phi-1)*k⌋ ≤ ⌊centre h + (phi-1)*k⌋ :=
    Int.floor_mono (by linarith)
  have hc : (⌊centre h - (phi-1)*k⌋ : ℝ) ≤ (⌊centre h + (phi-1)*k⌋ : ℝ) := by exact_mod_cast hb
  simp [forward, tile, phase, ray, Int.floor_sub_natCast, Int.floor_add_natCast]
  linarith [mul_le_mul_of_nonneg_left hc hp.le]

/-- **Proved:** Every physical velocity reversed by the index reflection is
on this line. The first speed is free, including its sign.
**Intuition:** A marked mirror specifies a family of oriented trajectories. -/
@[unconditional]
theorem mirror_line (d : V) :
    (physical d ∧ ∀ i, d (-i) = -d i) ↔ d = ray (phi-1) (d 1) := by
  constructor
  · rintro ⟨⟨_,_,hs⟩,hr⟩
    have h0 : d 0 = 0 := by have e : d 0 = -d 0 := hr 0; linarith
    have h4 : d 4 = -d 1 := hr 1
    have h3 : d 3 = -d 2 := hr 2
    have hp : 0 < phi := by unfold phi; positivity
    have h2 : d 2 = (phi-1) * d 1 := by
      rw [skew,h4,h3] at hs
      apply mul_left_cancel₀ hp.ne'
      linear_combination hs / 2 - d 1 * phi_sq
    funext i
    fin_cases i <;> simp [ray,h0,h4,h3,h2]
  · intro hd
    refine ⟨hd.symm ▸ (drift 0 (d 1)).2, ?_⟩
    intro i
    conv_lhs => rw [hd]
    conv_rhs => rw [hd]
    fin_cases i <;> norm_num [ray, show (-1 : Fin 5) = 4 by decide, show (-2 : Fin 5) = 3 by decide,
      show (-3 : Fin 5) = 2 by decide, show (-4 : Fin 5) = 1 by decide]

/-- Paired integer parts at opposite velocities and a common phase. -/
def floors (p t : ℝ) := ⌊p-t⌋ + ⌊p+t⌋

theorem tile_total (h : Lift) (t : ℝ) :
    let c := total h % 5
    let p := (c:ℝ)/5
    total (tile h t) = c - floors p t - floors p ((phi-1)*t) := by
  intro c p
  let q := total h / 5
  have he : total h = c + 5*q := by unfold c q; omega
  have hc : centre h = p + q := by
    unfold centre
    rw [he]
    push_cast
    unfold p
    ring
  have hp : 0 ≤ p ∧ p < 1 := by
    have hb : 0 ≤ (c:ℝ) ∧ (c:ℝ) < 5 := by
      exact_mod_cast (show 0 ≤ c ∧ c < 5 by unfold c; omega)
    unfold p
    constructor <;> linarith
  have hs (z : ℝ) : ⌊centre h - z⌋ = ⌊p-z⌋ + q := by
    rw [hc, show p + (q:ℝ) - z = p-z+q by ring, Int.floor_add_intCast]
  have h0 : ⌊p⌋ = 0 := Int.floor_eq_zero_iff.mpr hp
  simp only [total] at he
  simp only [total, tile, phase, hs]
  simp [ray, floors, h0]
  linarith

private theorem floors_bounds (p t : ℝ) :
    2*p-2 < (floors p t : ℝ) ∧ (floors p t : ℝ) ≤ 2*p := by
  unfold floors
  push_cast
  constructor
  · linarith [Int.lt_floor_add_one (p-t), Int.lt_floor_add_one (p+t)]
  · linarith [Int.floor_le (p-t), Int.floor_le (p+t)]

private theorem floors_three (p : ℝ) (hp : 1/5 ≤ p ∧ p ≤ 4/5)
    (hl : p ≤ 2/5 ∨ 3/5 ≤ p) :
    let b : ℤ := if p ≤ 2/5 then -1 else 1
    (∀ t, floors p t = 0 ∨ floors p t = b) ∧
    floors p (3/2) = b ∧ floors p ((phi-1)*(3/2)) = 0 ∧
    floors p (5/2) = b ∧ floors p ((phi-1)*(5/2)) = b := by
  intro b
  have hg : 8/5 < phi ∧ phi < 41/25 := by
    unfold phi
    constructor <;> nlinarith [Real.sqrt_nonneg 5,
      show (Real.sqrt 5)^2 = 5 from Real.sq_sqrt (by norm_num)]
  have test (s : ℝ) (l r : ℤ)
      (h : (l:ℝ) ≤ p-s ∧ p-s < l+1 ∧ (r:ℝ) ≤ p+s ∧ p+s < r+1) :
      floors p s = l+r := by
    rw [floors, Int.floor_eq_iff.mpr ⟨h.1,h.2.1⟩, Int.floor_eq_iff.mpr h.2.2]
  have middle : floors p ((phi-1)*(3/2)) = 0 := by
    apply test _ (-1) 1
    norm_num
    repeat' first | linarith | constructor!
  rcases hl with he | he
  · have hb : b = -1 := ite_eq_left he
    rw [hb]
    refine ⟨?_, test _ (-2) 1 ?_, middle, test _ (-3) 2 ?_, test _ (-2) 1 ?_⟩
    · intro t
      have hs := floors_bounds p t
      have hl : (-2:ℤ) < floors p t ∧ floors p t < 1 := by
        exact_mod_cast (show (-2:ℝ) < floors p t ∧ (floors p t : ℝ) < 1 by constructor <;> linarith)
      omega
    all_goals norm_num; repeat' first | linarith | constructor!
  · have hb : b = 1 := ite_eq_right (by linarith)
    rw [hb]
    refine ⟨?_, test _ (-1) 2 ?_, middle, test _ (-2) 3 ?_, test _ (-1) 2 ?_⟩
    · intro t
      have hs := floors_bounds p t
      have hl : (-1:ℤ) < floors p t ∧ floors p t < 2 := by
        exact_mod_cast (show (-1:ℝ) < floors p t ∧ (floors p t : ℝ) < 2 by constructor <;> linarith)
      omega
    all_goals norm_num; repeat' first | linarith | constructor!


private theorem half_free {h : Lift} (hh : regular h) (m : ℤ) :
    ∀ i, ¬ event h ((m:ℝ)/2) i := by
  have hs := slow_free hh ((m:ℚ)/2)
  push_cast at hs
  intro i
  fin_cases i <;> rintro ⟨l,e⟩
  · apply (centre_ne hh l).1
    simpa [phase,ray] using e
  · apply (centre_ne hh (2*l+m)).2
    simp [phase,ray] at e
    push_cast
    linarith
  · exact hs.1 ⟨l,e⟩
  · exact hs.2 ⟨l,e⟩
  · apply (centre_ne hh (2*l-m)).2
    simp [phase,ray] at e
    push_cast
    linarith

/-- **Proved:** At a fixed regular integral cut the open cells along the
centred mirror path visit exactly three of the four window classes. The
witness times are 0, 3/2 and 5/2. Integer samples see exactly two classes.
**Intuition:** Three observed windows can coexist with four available windows.
No independent phase, amplitude or polarisation assignment is implied. -/
@[unconditional]
theorem three_classes {h : Lift} (hh : regular h) :
    let c := total h % 5
    let s : ℤ := if c ≤ 2 then 1 else -1
    (∀ j : ℤ, (∃ t : ℝ, (∀ i, ¬ event h t i) ∧ total (tile h t) = j) ↔
      j = c ∨ j = c+s ∨ j = c+2*s) ∧
    (∀ j : ℤ, (∃ k : ℤ, total (tile h k) = j) ↔ j = c ∨ j = c+s) := by
  intro c s
  have hd := (shift_iff _).mp hh
  have hz : 1 ≤ c ∧ c ≤ 4 := by unfold c; omega
  let p := (c : ℝ)/5
  have hp : 1/5 ≤ p ∧ p ≤ 4/5 := by
    have hc : 1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 4 := by exact_mod_cast hz
    unfold p
    constructor <;> linarith
  have hlo : p ≤ 2/5 ↔ c ≤ 2 := by
    unfold p
    rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<5)]
    norm_cast
  have hhi : p ≤ 2/5 ∨ 3/5 ≤ p := by
    by_cases hl : c ≤ 2
    · exact Or.inl (hlo.mpr hl)
    have : (3:ℝ) ≤ c := by exact_mod_cast (show 3 ≤ c by omega)
    right
    unfold p
    linarith
  have hb : (if p ≤ 2/5 then (-1:ℤ) else 1) = -s := by
    unfold s
    simp only [hlo]
    split <;> norm_num
  have hf := floors_three p hp hhi
  dsimp only at hf
  rw [hb] at hf
  obtain ⟨ha,h3,h3',h5,h5'⟩ := hf
  have ht (t : ℝ) : total (tile h t) = c - floors p t - floors p ((phi-1)*t) :=
    tile_total h t
  have h0 : ⌊p⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  constructor
  · intro j
    constructor
    · rintro ⟨t,_,rfl⟩
      rw [ht]
      rcases ha t with he | he <;> rcases ha ((phi-1)*t) with hf | hf <;> omega
    rintro (rfl | rfl | rfl)
    · refine ⟨0,by simpa using tick_free hh 0,?_⟩
      simp [ht, floors, h0]
    · refine ⟨3/2,by simpa using half_free hh 3,?_⟩
      rw [ht,h3,h3']
      ring
    · refine ⟨5/2,by simpa using half_free hh 5,?_⟩
      rw [ht,h5,h5']
      ring
  have hz' (k : ℤ) : floors p k = 0 := by
    rw [floors, Int.floor_sub_intCast, Int.floor_add_intCast, h0]
    ring
  intro j
  constructor
  · rintro ⟨k,rfl⟩
    rw [ht,hz']
    rcases ha ((phi-1)*k) with he | he <;> omega
  rintro (rfl | rfl)
  · exact ⟨0, by simp [ht, floors, h0]⟩
  · refine ⟨4, ?_⟩
    have hg : 8/5 < phi ∧ phi < 33/20 := by
      unfold phi
      constructor <;> nlinarith [Real.sqrt_nonneg 5,
        show (Real.sqrt 5)^2 = 5 from Real.sq_sqrt (by norm_num)]
    rw [ht, hz']
    norm_num
    have he : floors p ((phi-1)*4) = -s := by
      unfold floors
      rcases hhi with he | he
      · have hm : ⌊p-(phi-1)*4⌋ = -3 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
        have hn : ⌊p+(phi-1)*4⌋ = 2 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
        rw [hm,hn,← hb,ite_eq_left he]
        norm_num
      · have hm : ⌊p-(phi-1)*4⌋ = -2 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
        have hn : ⌊p+(phi-1)*4⌋ = 3 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
        rw [hm,hn,← hb,ite_eq_right (by linarith)]
        norm_num
    rw [he]
    ring

end
end UniversalRelativityCert.Frontiers.PenroseFixedCutWalk
