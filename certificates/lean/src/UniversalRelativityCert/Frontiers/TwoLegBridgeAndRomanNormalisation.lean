import UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
import UniversalRelativityCert.FoundingObject.RealLeafDualityAndPrime2Link
import UniversalRelativityCert.Frontiers.RomanSurfaceTropeCirclesPinchesAndWeilRankSchur

/-!
# Two excursions, reciprocal bridges and the six incidences over the Roman origin

**Proved:** Two linked half turns retain one full winding. A pair of reciprocal bridges closes
two such excursions exactly when their parameters agree. The Roman double lines have six
marked ends over the origin, distinct from their six branch points.

**Intuition:** Keeping the incoming line resolves the ambiguity at a triple point.

* **Scope:** The nonpolar suspension, marked complex charts and real Roman coordinate planes.
  No smoothness of the founder is used.
* **Verification status:** The ordered itinerary and the reciprocal family are tested
  hypotheses. No identification of solenoid fibres with Roman lines is assumed.
-/

namespace UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation

open UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid
open UniversalRelativityCert.FoundingObject.RealLeafDualityAndPrime2Link
open UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface (romanMap)
open UniversalRelativityCert.Frontiers.RomanSurfaceTropeCirclesPinchesAndWeilRankSchur
  (pinchAxis pinchR)

noncomputable section

abbrev State := ℝ × SolenoidHistory

def leg := suspDeck tauSol
def visit (q : State) := leg (leg q)
def bridge (b : SolenoidHistory) (q : State) : State := (q.1, b * q.2⁻¹)

/-- **Proved:** A double leg restores radius and translates history by one real-leaf unit.
**Intuition:** A full turn on the base circle can change the sheet. -/
@[unconditional]
theorem double_leg (q : State) : visit q = (q.1, realLeaf 1 * q.2) := by
  simp only [visit, leg, suspDeck, tauSol_eq_realLeaf_half, neg_neg, ← mul_assoc, ← realLeaf_add]
  norm_num

/-- **Proved:** The winding is invisible at level one, visible at level two and never trivial
on the full history. -/
@[unconditional]
theorem winding :
    (realLeaf 1).val 1 = 1 ∧ (realLeaf 1).val 2 = -1 ∧ ∀ q, visit q ≠ q := by
  refine ⟨(realLeaf_mem_profiniteFibre_iff 1).mpr ⟨1, by norm_num⟩, ?_, ?_⟩
  · change Complex.exp (↑(2 * Real.pi * 1 / (2:ℝ)) * Complex.I) = -1
    rw [show (2 * Real.pi * 1 / (2:ℝ)) = Real.pi by ring, Complex.exp_pi_mul_I]
  · intro q h
    rw [double_leg] at h
    have hh : realLeaf 1 * q.2 = q.2 := congrArg Prod.snd h
    have hz : realLeaf 1 = realLeaf 0 := by
      rw [realLeaf_zero]
      exact mul_right_cancel (hh.trans (one_mul _).symm)
    exact one_ne_zero (realLeaf_injective hz)

/-- **Proved:** The reciprocal chart descends at every level and refines with the parameter.
**Intuition:** A change of scale acts on both the observer and its reversal. -/
@[unconditional]
theorem bridge_transport (b : SolenoidHistory) (q : State) (d n : ℕ+) :
    (bridge b q).2.val d = b.val d / q.2.val d ∧
    suspAct n (bridge b q) = bridge (alphaSol n b) (suspAct n q) ∧
    bridge b (bridge b q) = q := by
  refine ⟨by rw [div_eq_mul_inv]; rfl, ?_, ?_⟩
  · refine Prod.ext rfl ?_
    ext i
    change (b.val i * (q.2.val i)⁻¹) ^ (n : ℕ) =
      b.val i ^ (n : ℕ) * (q.2.val i ^ (n : ℕ))⁻¹
    rw [mul_pow, inv_pow]
  · simp [bridge]

/-- **Proved:** The two three-step halves leave precisely the relative bridge translation.
**Intuition:** Equal bridges suffice. Closure does not distinguish their common parameter. -/
@[unconditional]
theorem cycle (b c : SolenoidHistory) (q : State) :
    bridge c (visit (bridge b (visit q))) = (q.1, c * b⁻¹ * q.2) ∧
    (bridge c (visit (bridge b (visit q))) = q ↔ c = b) := by
  have h : bridge c (visit (bridge b (visit q))) = (q.1, c * b⁻¹ * q.2) := by
    simp only [bridge, double_leg, mul_inv_rev, inv_inv]
    congr 1
    rw [show realLeaf 1 * q.2 * b⁻¹ * (realLeaf 1)⁻¹ =
      (realLeaf 1 * (realLeaf 1)⁻¹) * (b⁻¹ * q.2) by ac_rfl, mul_inv_cancel, one_mul, mul_assoc]
  refine ⟨h, ?_⟩
  rw [h]
  constructor
  · intro e
    have h' : c * b⁻¹ * q.2 = q.2 := congrArg Prod.snd e
    exact mul_inv_eq_one.mp (mul_right_cancel (h'.trans (one_mul _).symm))
  · rintro rfl; simp

/-- **Proved:** The three opposite-in-time products of the six successive phase records
are all b, even when some records project to the same point.
**Intuition:** Reversal need not act freely on the projected occurrences. -/
@[unconditional]
theorem itinerary_pairs (b : SolenoidHistory) (q : State) :
    let p := bridge b (visit q)
    q.2 * (visit p).2 = b ∧ (leg q).2 * (leg p).2 = b ∧ (visit q).2 * p.2 = b := by
  dsimp only [visit, leg, bridge, suspDeck]
  let a := tauSol
  let x := q.2
  let y := b * (a * (a * x))⁻¹
  have h : a * (a * x) * y = b := by
    unfold y
    rw [mul_left_comm, mul_inv_cancel, mul_one]
  exact ⟨(show x * (a * (a * y)) = a * (a * x) * y by ac_rfl).trans h,
    (show a * x * (a * y) = a * (a * x) * y by ac_rfl).trans h, h⟩

/-- **Proved:** The bridge has one fixed history. Its two distinct local square roots at
any level project to the same coarser value when projected from a doubled level.
**Intuition:** Local branching and coherent fixed histories have different counts. -/
@[unconditional]
theorem fixed_history (b x : SolenoidHistory) (d : ℕ+) :
    (b * x⁻¹ = x ↔ x = betaSol 2 b) ∧
    (∀ z : ℂ, z ^ 2 = b.val d ↔
      z = (betaSol 2 b).val d ∨ z = -(betaSol 2 b).val d) ∧
    (betaSol 2 b).val d ≠ -(betaSol 2 b).val d ∧
    (∀ z : ℂ, z ^ 2 = b.val (d * 2) → z ^ 2 = (betaSol 2 b).val d) := by
  have h : (betaSol 2 b).val d ^ 2 = b.val d := b.compat d 2
  refine ⟨?_, fun z => ?_, ?_, fun _ hz => hz⟩
  · rw [← div_eq_mul_inv, div_eq_iff_eq_mul, ← sq]
    have he : x ^ 2 = alphaSol 2 x := by
      ext i
      rw [sq, SolenoidHistory.mul_val]
      change x.val i * x.val i = x.val i ^ 2
      ring
    rw [he]
    exact ⟨fun e => by rw [e, betaSol_alphaSol],
      fun e => by rw [e, alphaSol_betaSol]⟩
  · rw [← h, sq_eq_sq_iff_eq_or_eq_neg]
  · intro e
    exact (betaSol 2 b).val_ne_zero d (by linear_combination e / 2)

/-- **Proved:** In the chart with first pair 0 and infinity, a second pair (1,u)
forces the Möbius reversal on a third pair (v,w). The last equation says the three
chords of [1:t:t²] meet at [X:0:Z].
**Intuition:** The two free chart coordinates suffice only under this common reversal. -/
@[unconditional]
theorem common_chord (u v w : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ((∃ a : ℂ, a ≠ 0 ∧ a/1 = u ∧ a/v = w) ↔ w = u/v) ∧
    ((∃ X Z : ℂ, (X ≠ 0 ∨ Z ≠ 0) ∧ u*X + Z = 0 ∧ v*w*X + Z = 0) ↔ w = u/v) := by
  refine ⟨by simp [hu, eq_comm], ?_⟩
  constructor
  · rintro ⟨X,Z,h,hu',hw⟩
    have hX : X ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_add] at hu'
      exact h.elim (fun hx => hx h0) (fun hz => hz hu')
    apply (eq_div_iff hv).mpr
    apply mul_right_cancel₀ hX
    rw [mul_comm w v]
    exact add_right_cancel (hw.trans hu'.symm)
  · rintro rfl
    exact ⟨1,-u,Or.inl one_ne_zero,by ring,by field_simp; ring⟩

abbrev Axis := Fin 3 → ℝ

/-- General homogeneous quadratic in the Roman source coordinates. -/
def quad (a b c d e f : ℝ) (x : Axis) : ℝ :=
  a*x 0^2 + b*x 1^2 + c*x 2^2 + d*x 1*x 2 + e*x 2*x 0 + f*x 0*x 1

/-- **Proved:** The six actual source pinch axes lie on no nonzero homogeneous conic.
**Intuition:** The single-conic identification already fails in the source plane. -/
@[unconditional]
theorem no_pinch_conic (a b c d e f : ℝ)
    (h : ∀ k, quad a b c d e f (pinchAxis k) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have hp : pinchR^2 ≠ 0 := by unfold pinchR; positivity
  have hz (x : ℝ) (he : x * pinchR^2 = 0) : x = 0 :=
    (mul_eq_zero.mp he).resolve_right hp
  have h0 : b + c - d = 0 := by
    apply hz; have hk := h 0; simp [quad, pinchAxis] at hk; linear_combination hk
  have h1 : b + c + d = 0 := by
    apply hz; have hk := h 1; simp [quad, pinchAxis] at hk; linear_combination hk
  have h2 : a + c - e = 0 := by
    apply hz; have hk := h 2; simp [quad, pinchAxis] at hk; linear_combination hk
  have h3 : a + c + e = 0 := by
    apply hz; have hk := h 3; simp [quad, pinchAxis] at hk; linear_combination hk
  have h4 : a + b - f = 0 := by
    apply hz; have hk := h 4; simp [quad, pinchAxis] at hk; linear_combination hk
  have h5 : a + b + f = 0 := by
    apply hz; have hk := h 5; simp [quad, pinchAxis] at hk; linear_combination hk
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Each line has two homogeneous coordinates. Their ratio records an ordered branch. -/
def line (i : Fin 3) (a b : ℝ) : Axis :=
  ![![0,a,b], ![b,0,a], ![a,b,0]] i

/-- The single varying coordinate on a normalised Roman double line. -/
def readLine (a b : ℝ) : ℝ := a*b / (a^2+b^2)

/-- **Proved:** The line formula is the normalised Roman map, including both marked ends.
It is invariant under a common nonzero rescaling. -/
@[unconditional]
theorem roman_line (i : Fin 3) (a b k : ℝ) (hk : k ≠ 0) :
    romanMap (line i a b) i / (a^2 + b^2) = readLine a b ∧
    (∀ j, j ≠ i → romanMap (line i a b) j = 0) ∧
    readLine (k*a) (k*b) = readLine a b := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;> simp [romanMap, line, readLine]
  · intro j hj
    fin_cases i <;> fin_cases j <;> simp_all [romanMap, line]
  · unfold readLine
    rw [show k*a*(k*b) = k^2*(a*b) by ring,
      show (k*a)^2+(k*b)^2 = k^2*(a^2+b^2) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 hk)]

/-- **Proved:** Equality on the same line is exactly coincidence of source points or
coordinate exchange, including [1:0] and [0:1]. The two branches agree only at [1:±1].
**Intuition:** Inversion fixes the pinches and interchanges the ends. -/
@[unconditional]
theorem line_fibres (a b c d : ℝ) (hab : a^2+b^2 ≠ 0) (hcd : c^2+d^2 ≠ 0) :
    (readLine a b = readLine c d ↔ a*d = b*c ∨ a*c = b*d) ∧
    (a*a = b*b ↔ a = b ∨ a = -b) := by
  unfold readLine
  rw [div_eq_div_iff hab hcd, ← sq, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
  refine ⟨?_, Iff.rfl⟩
  rw [← sub_eq_zero, show a*b*(c^2+d^2) - c*d*(a^2+b^2) =
      (a*d-b*c)*(b*d-a*c) by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact or_congr Iff.rfl eq_comm

/-- Cayley phase on each source line. Only nonzero real pairs are chart coordinates. -/
def chart (a b : ℝ) : ℂ :=
  ((a+b : ℝ) + Complex.I * (a-b : ℝ)) / ((a+b : ℝ) - Complex.I * (a-b : ℝ))

private lemma den_ne {a b : ℝ} (h : a^2+b^2 ≠ 0) :
    ((a+b : ℝ) : ℂ) - Complex.I * (a-b : ℝ) ≠ 0 := by
  intro e
  have hr := congrArg Complex.re e
  have hi := congrArg Complex.im e
  simp at hr hi
  have ha : a = 0 := by linarith
  have hb : b = 0 := by linarith
  simp [ha, hb] at h

/-- **Proved:** Coordinate exchange acts as inversion and the unit phase reads back the
normalised line coordinate. The pinches give ±1 and the two ends give ±i.
**Intuition:** Doubling the phase merges each of these pairs in a different place. -/
@[unconditional]
theorem chart_law {a b : ℝ} (h : a^2+b^2 ≠ 0) :
    chart b a = (chart a b)⁻¹ ∧
    chart a b + chart b a = 4 * (readLine a b : ℂ) ∧
    chart 1 1 = 1 ∧ chart 1 (-1) = -1 ∧
    chart 1 0 = Complex.I ∧ chart 0 1 = -Complex.I := by
  have hd := den_ne h
  have he := den_ne (a := b) (b := a) (by rwa [add_comm])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [chart, chart, inv_div, add_comm b, show b-a = -(a-b) by ring]
    rw [Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  · have hz : ((a^2 + b^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
    unfold chart readLine
    rw [Complex.ofReal_div]
    field_simp
    push_cast
    linear_combination
      ((2 : ℂ) * (a-b)^2 * (a^2+b^2) + 4*a*b*(a-b)^2) * Complex.I_sq
  · norm_num [chart]
  · norm_num [chart]
  · unfold chart
    rw [div_eq_iff (den_ne (by norm_num : (1:ℝ)^2+0^2 ≠ 0))]
    push_cast
    linear_combination Complex.I_sq
  · unfold chart
    rw [div_eq_iff (den_ne (by norm_num : (0:ℝ)^2+1^2 ≠ 0))]
    push_cast
    linear_combination Complex.I_sq

/-- The same six fixed points, compared as actual representatives with the paper's axes. -/
@[unconditional]
theorem branch_axes :
    (∀ k : Fin 6, ∃ i : Fin 3, ∃ a b : ℝ, a^2+b^2 ≠ 0 ∧
      pinchAxis k = line i a b ∧ (a = b ∨ a = -b)) := by
  have hp : pinchR ≠ 0 := by unfold pinchR; positivity
  intro k
  fin_cases k
  · exact ⟨0,pinchR,-pinchR,by positivity,rfl,Or.inr (neg_neg _).symm⟩
  · exact ⟨0,pinchR,pinchR,by positivity,rfl,Or.inl rfl⟩
  · exact ⟨1,pinchR,-pinchR,by positivity,rfl,Or.inr (neg_neg _).symm⟩
  · exact ⟨1,pinchR,pinchR,by positivity,rfl,Or.inl rfl⟩
  · exact ⟨2,pinchR,-pinchR,by positivity,rfl,Or.inr (neg_neg _).symm⟩
  · exact ⟨2,pinchR,pinchR,by positivity,rfl,Or.inl rfl⟩

/-- An occurrence over the origin records which coordinate line meets which endpoint. -/
abbrev Flag := Fin 3 × Bool

def point (f : Flag) := if f.2 then line f.1 0 1 else line f.1 1 0
def flip (f : Flag) : Flag := (f.1, !f.2)
def changeLine (f : Flag) : Flag :=
  if f.2 then (f.1 + 1, false) else (f.1 - 1, true)

/-- **Proved:** On the six marked ends both moves are free involutions. The change of
line preserves the source point. The other move swaps the two ends on the current line.
Their composite has exact order three at every flag.
**Intuition:** Alternating the two different moves walks a hexagon. -/
@[unconditional]
theorem flag_geometry (f : Flag) :
    romanMap (point f) = 0 ∧
    (∀ g, point f = point g ↔ g = f ∨ g = changeLine f) ∧
    point (flip f) ≠ point f ∧
    (changeLine (changeLine f) = f ∧ flip (flip f) = f ∧ changeLine f ≠ f ∧
     (changeLine ∘ flip)^[3] f = f ∧ (changeLine ∘ flip) f ≠ f) := by
  have h : ∀ g : Flag, romanMap (point g) = 0 := by
    rintro ⟨i,b⟩
    fin_cases i <;> cases b <;> funext j <;> fin_cases j <;> norm_num [romanMap, point, line]
  let idx (g : Flag) := if g.2 then g.1 + 2 else g.1 + 1
  have he : ∀ g : Flag, ∀ j : Fin 3, point g j = if j = idx g then 1 else 0 := by
    rintro ⟨i,b⟩ j
    fin_cases i <;> cases b <;> fin_cases j <;> norm_num [point, line, idx]
  have hi : ∀ g k, point g = point k ↔ idx g = idx k := by
    intro g k
    constructor
    · intro e
      by_contra hn
      have ht := congrFun e (idx g)
      simp [he, hn] at ht
    · intro e; funext j; rw [he, he, e]
  refine ⟨h f, fun g => (hi f g).trans ?_, fun e => ?_, ?_⟩
  · revert f g; decide
  · have hne : ∀ g : Flag, idx (flip g) ≠ idx g := by decide
    exact hne f ((hi _ _).mp e)
  · revert f; decide

/-- **Proved:** The inversion cannot descend to a single function of the source triple
preimage, since the same coordinate axis must go to two different axes. -/
@[unconditional]
theorem no_endpoint_descent :
    ¬ ∃ F : Axis → Axis, ∀ f, F (point f) = point (flip f) := by
  rintro ⟨F,h⟩
  have e : point (0,false) = point (2,true) := rfl
  have h' := congrArg F e
  rw [h,h] at h'
  simpa [point, flip, line] using congrFun h' 2

/-! ## A marked comparison with the third cover -/

/-- History at a whole number of quarter turns. -/
def quarter (m : ℤ) := realLeaf ((m : ℝ) / 4)

private lemma leaf_level (t : ℝ) (d : ℕ+) :
    (realLeaf t).val d = (realLeaf (t / (d : ℝ))).val 1 := by
  rw [← betaSol_realLeaf, betaSol_val, one_mul]

private lemma leaf_same (t s : ℝ) (d : ℕ+) :
    (realLeaf t).val d = (realLeaf s).val d ↔
      ∃ k : ℤ, (k : ℝ) = (t-s) / (d : ℝ) := by
  rw [← realLeaf_mem_profiniteFibre_iff, ← leaf_level, sub_eq_add_neg, realLeaf_add,
    realLeaf_neg, SolenoidHistory.mul_val, SolenoidHistory.inv_val, ← div_eq_mul_inv,
    div_eq_one_iff_eq ((realLeaf s).val_ne_zero d)]

/-- **Proved:** Quarter turns agree at level d exactly modulo 4d.
**Intuition:** This also tests when a proposed finite identification fails one level deeper. -/
@[unconditional]
theorem quarter_level (m n : ℤ) (d : ℕ+) :
    (quarter m).val d = (quarter n).val d ↔ (4 * (d : ℕ) : ℤ) ∣ m - n := by
  unfold quarter
  rw [leaf_same]
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast d.ne_zero
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    field_simp at hk
    have eq : (m : ℝ) - n = 4 * (d : ℝ) * k := by linarith
    exact_mod_cast eq
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have eq : (m : ℝ) - n = 4 * (d : ℝ) * k := by exact_mod_cast hk
    field_simp
    linarith

/-- Label the three coordinate lines cyclically. Reversing an end negates its code. -/
def code (f : Flag) : ℤ :=
  if f.2 then 3 - 4 * (f.1.val : ℤ) else 4 * (f.1.val : ℤ) - 3

def phase (f : Flag) := (quarter (code f)).val 3

/-- **Proved:** The six flags have distinct level-three phases. Cubing recovers exactly
the two endpoint chart values. Each is a sixth root of minus one.
**Intuition:** The cubic fibre restores the line that is invisible at level one. -/
@[unconditional]
theorem six_phases :
    Function.Injective phase ∧
    (∀ f, phase f ^ 3 = if f.2 then chart 0 1 else chart 1 0) ∧
    (∀ f, phase f ^ 6 = -1) := by
  have h0 : chart 1 0 = Complex.I ∧ chart 0 1 = -Complex.I :=
    (chart_law (by norm_num : (1 : ℝ)^2 + 0^2 ≠ 0)).2.2.2.2
  have h1 : (quarter 1).val 1 = Complex.I := by
    change Complex.exp (↑(2 * Real.pi * (((1:ℤ):ℝ)/4) / ((1:ℕ+) : ℝ)) *
      Complex.I) = Complex.I
    rw [show 2 * Real.pi * (((1:ℤ):ℝ)/4) / ((1:ℕ+) : ℝ) = Real.pi / 2 by
      norm_num; ring]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hn : (quarter (-1)).val 1 = -Complex.I := by
    have he : quarter (-1) = (quarter 1)⁻¹ := by
      unfold quarter
      rw [← realLeaf_neg]
      norm_num
    rw [he, SolenoidHistory.inv_val, h1]
    exact Complex.inv_I
  have hc (f : Flag) : phase f ^ 3 = if f.2 then chart 0 1 else chart 1 0 := by
    have he := (quarter (code f)).compat 1 3
    rw [one_mul, PNat.val_ofNat] at he
    unfold phase
    rw [he, h0.1, h0.2, ← hn, ← h1]
    have hd : ∀ g : Flag,
        (4 * ((1 : ℕ+) : ℕ) : ℤ) ∣ code g - (if g.2 then -1 else 1) := by decide
    simpa only [apply_ite (fun n => (quarter n).val 1)] using
      (quarter_level _ _ 1).mpr (hd f)
  refine ⟨?_, hc, ?_⟩
  · intro f g hfg
    have hi : ∀ j k : Flag,
        (4 * ((3 : ℕ+) : ℕ) : ℤ) ∣ code j - code k → j = k := by decide
    exact hi f g ((quarter_level _ _ 3).mp hfg)
  · intro f
    rw [show 6 = 3 * 2 by decide, pow_mul, hc, h0.1, h0.2]
    split <;> simp [Complex.I_sq]

/-- **Proved:** Line reversal is the unit reciprocal bridge. Changing line at a common
endpoint is the bridge shifted by a full turn. Their composite equals one double leg
on phases at level three. -/
@[unconditional]
theorem phase_transport (f : Flag) :
    phase (flip f) = (phase f)⁻¹ ∧
    phase (changeLine f) = (realLeaf 1).val 3 * (phase f)⁻¹ ∧
    phase (changeLine (flip f)) = (visit (0, quarter (code f))).2.val 3 := by
  have hneg (g : Flag) : phase (flip g) = (phase g)⁻¹ := by
    have he : ∀ j : Flag, code (flip j) = -code j := by decide
    unfold phase quarter
    rw [he, Int.cast_neg, neg_div, realLeaf_neg, SolenoidHistory.inv_val]
  have hn (g : Flag) : phase (changeLine g) = (realLeaf 1).val 3 * (phase g)⁻¹ := by
    have he : ∀ j : Flag,
        (4 * ((3 : ℕ+) : ℕ) : ℤ) ∣ code (changeLine j) - (4 - code j) := by decide
    unfold phase
    rw [(quarter_level _ _ 3).mpr (he g)]
    unfold quarter
    rw [Int.cast_sub, show (((4:ℤ):ℝ) - code g) / 4 = 1 + -(code g / 4 : ℝ) by
      push_cast; ring, realLeaf_add, realLeaf_neg, SolenoidHistory.mul_val,
      SolenoidHistory.inv_val]
  refine ⟨hneg f, hn f, ?_⟩
  rw [hn, hneg, inv_inv, double_leg, SolenoidHistory.mul_val]
  rfl

/-- **Proved:** Starting at a quarter turn, two double legs with unit bridges trace the
six integer codes in the order 1,3,5,-5,-3,-1. Each Roman flag occurs exactly once.
**Intuition:** Time order and the alternating incidence walk are separate tests. -/
@[unconditional]
theorem ordered_orbit :
    let q : State := (0, quarter 1)
    let p := bridge 1 (visit q)
    let flags : Fin 6 → Flag :=
      ![(1,false), (0,true), (2,false), (2,true), (0,false), (1,true)]
    Function.Bijective flags ∧
    ![q.2, (leg q).2, (visit q).2, p.2, (leg p).2, (visit p).2] =
      fun i => quarter (code (flags i)) := by
  intro q p flags
  have hl (r : ℝ) (m : ℤ) :
      leg (r, quarter m) = (-r, quarter (m+2)) := by
    unfold leg suspDeck quarter
    rw [tauSol_eq_realLeaf_half, ← realLeaf_add]
    push_cast
    congr 2
    ring
  have hb (r : ℝ) (m : ℤ) :
      bridge 1 (r, quarter m) = (r, quarter (-m)) := by
    simp [bridge, quarter, realLeaf_neg, neg_div]
  have ho : ∀ i : Fin 6, code (flags i) = ![1,3,5,-5,-3,-1] i := by decide
  have hinj : ∀ i j, flags i = flags j → i = j := by decide
  have hsurj : ∀ g, ∃ i, flags i = g := by decide
  refine ⟨⟨fun _ _ => hinj _ _, hsurj⟩, ?_⟩
  funext i
  rw [ho]
  simp only [p, q, visit, hl, hb]
  fin_cases i <;> norm_num

open UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
  (crossRatio hdet)

/-- Normalise the first, second and last occurrences to 0, 1 and infinity. -/
def marked (m : ℤ) : ℂ :=
  let z := fun k => ((quarter k).val 3, (1 : ℂ))
  crossRatio (z 1) (z 3) (z (-1)) (z m)

private lemma phase_step (m : ℤ) :
    (quarter (m+2)).val 3 = (quarter m).val 3 * tauSol.val 3 := by
  unfold quarter
  rw [tauSol_eq_realLeaf_half, ← SolenoidHistory.mul_val, ← realLeaf_add]
  push_cast
  congr 2
  ring

lemma phase_poly : tauSol.val 3 ^ 2 - tauSol.val 3 + 1 = 0 := by
  let z := tauSol.val 3
  have h3 : z^3 = -1 := by
    have he := tauSol.compat 1 3
    rw [one_mul, PNat.val_ofNat, tauSol_val_one] at he
    exact he
  have he : z ≠ -1 := by
    intro h
    have h' : (quarter 2).val 3 = (quarter 6).val 3 := by
      have h2 : quarter 2 = tauSol := by rw [tauSol_eq_realLeaf_half]; unfold quarter; norm_num
      have h6 : (quarter 6).val 3 = -1 := by
        rw [quarter, leaf_level, PNat.val_ofNat]
        norm_num
        rw [← tauSol_eq_realLeaf_half, tauSol_val_one]
      rw [h2,h6]; exact h
    have := (quarter_level _ _ _).mp h'
    norm_num at this
  apply mul_left_cancel₀ (show z+1 ≠ 0 from fun h => he (eq_neg_of_add_eq_zero_left h))
  change (z+1) * (z^2-z+1) = (z+1)*0
  linear_combination h3

/-- **Proved:** The paper's homogeneous cross-ratio on the actual ordered orbit gives
3/2, 2, 3. The common-reversal equation pairs 3/2 with 2 and 1 with 3.
**Intuition:** An ordered regular hexagon fixes the two chart parameters. -/
@[unconditional]
theorem orbit_cross_ratios :
    marked 5 = 3/2 ∧ marked (-5) = 2 ∧ marked (-3) = 3 := by
  let q := (quarter 1).val 3
  let z := tauSol.val 3
  have hq : q ≠ 0 := (quarter 1).val_ne_zero 3
  have hp : z^2 - z + 1 = 0 := phase_poly
  have hn : z-1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hp
    norm_num at hp
  have h3 : (quarter 3).val 3 = q*z := phase_step 1
  have h5 : (quarter 5).val 3 = q*(z-1) := by
    rw [show (5:ℤ) = 3+2 by decide, phase_step 3, h3]
    change q*z*z = q*(z-1)
    linear_combination q * hp
  have h7 : (quarter (-5)).val 3 = -q := by
    rw [(quarter_level _ 7 3).mpr (by decide), show (7:ℤ) = 5+2 by decide, phase_step 5, h5]
    change q*(z-1)*z = -q
    linear_combination q * hp
  have h9 : (quarter (-3)).val 3 = -q*z := by rw [show (-3:ℤ) = -5+2 by decide, phase_step (-5), h7]
  have h11 : (quarter (-1)).val 3 = q*(1-z) := by
    rw [show (-1:ℤ) = -3+2 by decide, phase_step (-3), h9]
    change -q*z*z = q*(1-z)
    linear_combination -q * hp
  have hA : q*z-q ≠ 0 := by rw [← mul_sub_one]; exact mul_ne_zero hq hn
  have hB : q*(z-1)-q*(1-z) ≠ 0 := by
    rw [show q*(z-1)-q*(1-z) = 2*q*(z-1) by ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hq) hn
  have hC : -q-q*(1-z) ≠ 0 := by
    rw [show -q-q*(1-z) = q*(z-2) by ring]
    apply mul_ne_zero hq
    intro h
    rw [sub_eq_zero.mp h] at hp
    norm_num at hp
  have hD : -q*z-q*(1-z) ≠ 0 := by
    rw [show -q*z-q*(1-z) = -q by ring]; exact neg_ne_zero.mpr hq
  simp only [marked, crossRatio, hdet, mul_one, one_mul, h3, h5, h7, h9, h11,
    show (quarter 1).val 3 = q from rfl]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_iff (mul_ne_zero hB hA)]
    linear_combination -q^2 * hp
  · rw [div_eq_iff (mul_ne_zero hC hA)]
    linear_combination -2*q^2 * hp
  · rw [div_eq_iff (mul_ne_zero hD hA)]
    linear_combination -2*q^2 * hp

/-- **Proved:** Three double legs return a phase at level d exactly when d divides three.
In particular the order-three action fails to lift unchanged to the doubled cover.
**Intuition:** The fixed six-state comparison omits the additional winding. -/
@[unconditional]
theorem return_levels (q : State) (d : ℕ+) :
    (visit (visit (visit q))).2.val d = q.2.val d ↔ (d : ℕ) ∣ 3 := by
  simp only [double_leg, ← mul_assoc, ← realLeaf_add, SolenoidHistory.mul_val]
  rw [mul_left_eq_self₀, or_iff_left (q.2.val_ne_zero _)]
  have h0 : (realLeaf 0).val d = 1 := by rw [realLeaf_zero]; rfl
  rw [← h0, leaf_same]
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast d.ne_zero
  constructor
  · rintro ⟨k,hk⟩
    rw [eq_div_iff hd] at hk
    have he : (3:ℤ) = (d : ℕ) * k := by
      have h : (3:ℝ) = (d : ℝ) * k := by linarith
      exact_mod_cast h
    exact_mod_cast (show ((d : ℕ) : ℤ) ∣ 3 from ⟨k,he⟩)
  · rintro ⟨k,hk⟩
    have h : (3:ℝ) = (d : ℝ) * k := by exact_mod_cast hk
    refine ⟨k, (eq_div_iff hd).mpr ?_⟩
    push_cast
    linarith

/-- **Proved:** Among all levels and all injective encodings, the two Roman moves act
by inversion and a one-turn-shifted inversion exactly at level three.
**Intuition:** This selects the cover for these prescribed moves, without imposing a hexagon. -/
@[unconditional]
theorem exact_flag_level (d : ℕ+) :
    (∃ P : Flag → ℂ, Function.Injective P ∧
      (∀ f, P (flip f) = (P f)⁻¹) ∧
      (∀ f, P (changeLine f) = (realLeaf 1).val d * (P f)⁻¹)) ↔ (d : ℕ) = 3 := by
  constructor
  · rintro ⟨P, hi, hb, hc⟩
    let R := changeLine ∘ flip
    have step (f : Flag) : P (R f) = (realLeaf 1).val d * P f := by
      rw [show R f = changeLine (flip f) from rfl, hc, hb, inv_inv]
    let j : Flag := (0, false)
    have hn : R j ≠ j := by decide
    have hz : P j ≠ 0 := by
      intro e
      apply hn
      apply hi
      rw [step, e, mul_zero]
    have hs : (realLeaf 1).val d ≠ 1 := by
      intro e
      apply hn
      apply hi
      rw [step, e, one_mul]
    have h3 : R (R (R j)) = j := by decide
    have hmul : (realLeaf 1).val d * ((realLeaf 1).val d * ((realLeaf 1).val d * P j)) = P j :=
      by rw [← step, ← step, ← step, h3]
    have hdiv : (d : ℕ) ∣ 3 := by
      apply (return_levels (0,1) d).mp
      simp only [double_leg, SolenoidHistory.mul_val, SolenoidHistory.one_val]
      apply mul_right_cancel₀ hz
      simpa only [mul_assoc, one_mul] using hmul
    have hone : (d : ℕ) ≠ 1 := by
      intro e
      have hd : d = 1 := Subtype.ext e
      exact hs (hd.symm ▸ winding.1)
    exact (Nat.dvd_prime (by decide : Nat.Prime 3) |>.mp hdiv).resolve_left hone
  · intro h
    have he : d = 3 := Subtype.ext h
    rw [he]
    exact ⟨phase, six_phases.1, fun f => (phase_transport f).1,
      fun f => (phase_transport f).2.1⟩

/-- **Proved:** For an arbitrary starting history and bridge, the first bridge continues
the same half-step on level three exactly when the starting phase squares to b times the
half-turn phase. The identical test applies at the second bridge.
**Intuition:** Closing two excursions allows more starts than uniform six-step spacing. -/
@[unconditional]
theorem uniform_steps (q : State) (b : SolenoidHistory) :
    let p := bridge b (visit q)
    let t := tauSol.val 3
    ((p.2.val 3 = t * (visit q).2.val 3) ↔ q.2.val 3 ^ 2 = b.val 3 * t) ∧
    ((q.2.val 3 = t * (visit p).2.val 3) ↔ q.2.val 3 ^ 2 = b.val 3 * t) := by
  intro p t
  let x := q.2.val 3
  let y := b.val 3
  have ht : t ≠ 0 := tauSol.val_ne_zero 3
  have hx : x ≠ 0 := q.2.val_ne_zero 3
  have ht6 : t^6 = 1 := by
    have h := tauSol.compat 1 3
    rw [one_mul, PNat.val_ofNat, tauSol_val_one] at h
    rw [show 6 = 3*2 by decide, pow_mul, show t^3 = -1 from h]
    norm_num
  have v (r : State) : (visit r).2.val 3 = t^2 * r.2.val 3 := by
    simp only [visit, leg, suspDeck, SolenoidHistory.mul_val, t, sq, mul_assoc]
  have hp : p.2.val 3 = y / (t^2*x) := by
    rw [show p = bridge b (visit q) from rfl, (bridge_transport b (visit q) 3 1).1, v]
  rw [v, v, hp]
  change (y / (t^2*x) = t * (t^2*x) ↔ x^2 = y*t) ∧
    (x = t * (t^2 * (y / (t^2*x))) ↔ x^2 = y*t)
  constructor
  · rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 ht) hx)]
    constructor
    · intro h
      rw [h]
      linear_combination -x^2 * ht6
    · intro h
      linear_combination -t^5 * h - y * ht6
  · rw [show t * (t^2 * (y / (t^2*x))) = y*t/x by field_simp]
    rw [eq_div_iff hx, sq]

/-- **Proved:** The two reciprocal moves act on quarter-turn codes by negation and
negation followed by adding four. They are compatible with projection to every divisor.
**Intuition:** Keeping integer codes lifts the moves before imposing finite periodicity. -/
@[unconditional]
theorem lifted_moves (m : ℤ) (d n : ℕ+) :
    let q : State := (0, quarter m)
    (bridge 1 q).2 = quarter (-m) ∧
    (bridge (realLeaf 1) q).2 = quarter (4-m) ∧
    (leg q).2 = quarter (m+2) ∧
    (quarter m).val (d*n) ^ (n : ℕ) = (quarter m).val d := by
  intro q
  refine ⟨?_, ?_, ?_, (quarter m).compat d n⟩
  · simp [q, bridge, quarter, neg_div, realLeaf_neg]
  · change realLeaf 1 * (realLeaf ((m:ℝ)/4))⁻¹ = _
    rw [← realLeaf_neg, ← realLeaf_add, quarter]
    push_cast
    congr 1
    ring
  · change tauSol * realLeaf ((m:ℝ)/4) = _
    rw [tauSol_eq_realLeaf_half, ← realLeaf_add, quarter]
    push_cast
    congr 1
    ring

private lemma visit_steps (q : State) (k : ℕ) :
    (visit^[k] q).2 = realLeaf k * q.2 := by
  induction k with
  | zero => simp [realLeaf_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', double_leg]
    simp only [ih, ← mul_assoc, ← realLeaf_add, Nat.cast_succ, add_comm (1:ℝ)]

/-- **Proved:** At every level 3n, three double legs move the fibre by an element
of exact order n. This holds for every starting history, including non-leaf histories.
**Intuition:** A single turn of the incidence hexagon translates the hidden sheets. -/
@[unconditional]
theorem fibre_period (n : ℕ+) (q : State) (k : ℕ) :
    (visit^[3*k] q).2.val (3*n) = q.2.val (3*n) ↔ (n : ℕ) ∣ k := by
  rw [visit_steps, SolenoidHistory.mul_val, mul_left_eq_self₀,
    or_iff_left (q.2.val_ne_zero _)]
  have he : realLeaf ((3*k : ℕ) : ℝ) = quarter (12*k) := by
    unfold quarter
    push_cast
    congr 1
    ring
  have h0 : (quarter 0).val (3*n) = 1 := by simp [quarter, realLeaf_zero]
  rw [he, ← h0, quarter_level, sub_zero, PNat.mul_coe, PNat.val_ofNat]
  push_cast
  rw [show (4:ℤ) * (3 * (n:ℕ)) = 12 * (n:ℕ) by ring,
    mul_dvd_mul_iff_left (by norm_num : (12:ℤ) ≠ 0), Int.natCast_dvd_natCast]

end

end UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation
