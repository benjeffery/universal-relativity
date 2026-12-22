import UniversalRelativityCert.Frontiers.RomanHexagonMidpointGrid

/-!
# Paired normal offsets under the fivefold return

**Proved:** For reflection-symmetric centred rows paired by doubling the cyclic index,
the absolute product of offsets survives the five-site update exactly at the golden
pair. It also optimises a uniform bound off the common kernel on the same-class
lattice. Integral shifts of nonzero class stay regular under the update, but
every continuous change in a normal coordinate meets a finite class-one edge.
**Intuition:** One projection can approach a window wall as the other expands.

**Scope:** The marked five-coordinate quotient, with a chosen normal. No smoothness.
**Verification status:** Pairing the two rows and testing their product are inputs.
The result neither selects the mark nor determines the internal shift. The path
tests additionally assume a continuous real normal displacement.
-/

namespace UniversalRelativityCert.Frontiers.PenroseWallClearance

open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor (phi)
open UniversalRelativityCert.Frontiers.ArakiWoodsFactorialityAndPenroseTypeIII1
  (phi_sq irrational_phi)
open UniversalRelativityCert.Frontiers.RomanHexagonMidpointGrid (sideSq golden_side_test)

noncomputable section

abbrev Lift := Fin 5 → ℤ

def total (n : Lift) := n 0 + n 1 + n 2 + n 3 + n 4
def x (n : Lift) := n 1 + n 4 - 2 * n 0
def y (n : Lift) := n 2 + n 3 - 2 * n 0
def step (n : Lift) : Lift := fun i ↦ n (i-1) + n i + n (i+1)

/-- Centred normal row with entries 2, a, -1-a, -1-a, a. -/
def row (a : ℝ) (n : Lift) :=
  2 * n 0 + a * (n 1 + (n 4 : ℝ)) - (1 + a) * (n 2 + (n 3 : ℝ))

def star (n : Lift) : Lift := fun i ↦ n (2*i)

def pair (a : ℝ) (n : Lift) := row a n * row a (star n)

/-- **Proved:** The two integer coordinates descend through diagonal translations.
They retain the class modulo five and evolve by a determinant minus one matrix.
**Intuition:** Compute in a frame relative to the chosen wall normal. -/
@[unconditional]
theorem reduce_step (n : Lift) (c : ℤ) :
    x (fun i ↦ n i + c) = x n ∧ y (fun i ↦ n i + c) = y n ∧
    x n + y n = total n - 5 * n 0 ∧
    x (step n) = y n - x n ∧ y (step n) = 2 * y n - x n ∧
    total (step n) = 3 * total n := by
  simp only [x, y, total, step]
  norm_num [Fin.reduceAdd, Fin.reduceSub]
  rw [show (-1 : Fin 5) = 4 by decide]
  repeat' first | constructor | ring1

private theorem rows (a : ℝ) (n : Lift) :
    row a n = a * x n - (1+a) * y n ∧
    row a (star n) = a * y n - (1+a) * x n := by
  norm_num [row, star, x, y, Fin.reduceMul]
  constructor <;> ring

private theorem product_formula (a : ℝ) (n : Lift) :
    pair a n = (x n : ℝ) * y n - (a^2+a) * ((x n : ℝ) - y n)^2 := by
  rw [pair, (rows a n).1, (rows a n).2]
  ring

/-- **Proved:** At the golden coefficient the first row expands by phi and the
doubled-index row contracts by its negative reciprocal at every step.
**Intuition:** The two offsets have opposite scaling exponents. -/
@[unconditional]
theorem two_scales (n : Lift) :
    row (phi-1) (step n) = phi * row (phi-1) n ∧
    row (phi-1) (star (step n)) = (1-phi) * row (phi-1) (star n) := by
  obtain ⟨_, _, _, hx, hy, _⟩ := reduce_step n 0
  rw [(rows _ (step n)).1, (rows _ (step n)).2, hx, hy, (rows _ n).1, (rows _ n).2]
  push_cast
  constructor <;> ring_nf <;> rw [phi_sq] <;> ring

/-- Adjacent root differences, both of class zero. -/
def root : Lift := ![0,1,-1,0,0]
def other : Lift := ![1,-1,0,0,0]

private theorem probes (a : ℝ) :
    pair a root = -(1 + 4*(a^2+a)) ∧ pair a other = 6-(a^2+a) ∧
    pair a (step root) = 6-(a^2+a) := by
  simp only [product_formula, show x root = 1 by decide, show y root = -1 by decide,
    show x other = -3 by decide, show y other = -2 by decide,
    show x (step root) = -2 by decide, show y (step root) = -3 by decide]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

private theorem unique_coeff {a : ℝ} (ha : -1 ≤ 2*a) (h : a^2+a = 1) : a = phi-1 := by
  have hp : 1 < phi := by
    have h5 : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
    unfold phi
    nlinarith [Real.sqrt_nonneg 5]
  have hz : (a-(phi-1))*(a+phi) = 0 := by nlinarith [phi_sq]
  rcases mul_eq_zero.mp hz with h' | h' <;> linarith

/-- **Proved:** In the ordered family the absolute product survives the cyclic
update on all class-zero lifts exactly at the golden pair. A single root suffices.
**Intuition:** The two projections can trade size while the joint offset persists. -/
@[unconditional]
theorem conserved_iff (a : ℝ) (ha : -1 ≤ 2*a) :
    (∀ n : Lift, 5 ∣ total n → |pair a (step n)| = |pair a n|) ↔ a = phi-1 := by
  constructor
  · intro h
    have ht := h root (by decide)
    rw [(probes a).2.2, (probes a).1] at ht
    apply unique_coeff ha
    rcases abs_eq_abs.mp ht with e | e <;> nlinarith [sq_nonneg (2*a+1)]
  · rintro rfl n _
    rw [pair, (two_scales n).1, (two_scales n).2, pair,
      show ∀ u v : ℝ, phi*u*((1-phi)*v) = -(u*v) from fun u v ↦ by
        linear_combination -u*v * phi_sq, abs_neg]

/-- **Proved:** Every irrational coefficient has the same exact wall kernel.
**Intuition:** Missing a supporting line alone cannot select the golden pair. -/
@[unconditional]
theorem wall_kernel {a : ℝ} (ha : Irrational a) (n : Lift) :
    row a n = 0 ↔ x n = 0 ∧ y n = 0 := by
  rw [(rows a n).1]
  constructor
  · intro e
    by_cases h : x n - y n = 0
    · have hh : (x n : ℝ) = y n := by exact_mod_cast sub_eq_zero.mp h
      rw [hh] at e
      have hy : (y n : ℝ) = 0 := by linarith
      exact ⟨by exact_mod_cast hh.trans hy, by exact_mod_cast hy⟩
    · exfalso
      apply ha
      refine ⟨(y n : ℚ) / (x n - (y n : ℚ)), ?_⟩
      push_cast
      apply (div_eq_iff (by exact_mod_cast h : (x n : ℝ) - y n ≠ 0)).mpr
      linarith
  rintro ⟨hx, hy⟩
  simp [hx, hy]

/-- **Proved:** A second irrational row passes the same zero test but fails the
absolute product test on the first root.
**Intuition:** Exact incidence is weaker than transport of distances. -/
@[unconditional]
theorem avoidance_control :
    (∀ n : Lift, row phi n = 0 ↔ row (phi-1) n = 0) ∧
    |pair phi (step root)| ≠ |pair phi root| := by
  constructor
  · intro n
    rw [wall_kernel irrational_phi, wall_kernel (by
      rintro ⟨q,hq⟩
      apply irrational_phi
      refine ⟨q+1, ?_⟩
      push_cast
      linarith : Irrational (phi-1))]
  rw [(probes phi).2.2, (probes phi).1]
  intro h
  have hp : 0 < phi := by unfold phi; positivity
  rcases abs_eq_abs.mp h with h | h <;> nlinarith [phi_sq]

def normInt (n : Lift) := 5*x n*y n - (x n + y n)^2

/-- **Proved:** The signed product is integral with residue minus the squared
five-class. The joint zero fibre permits both antisymmetric differences to vary.
**Intuition:** A wall test forgets tangential motion. -/
@[unconditional]
theorem norm_identity (n : Lift) :
    pair (phi-1) n = (normInt n : ℝ) ∧
    normInt n % 5 = (-(total n)^2) % 5 ∧
    (normInt n = 0 ↔ x n = 0 ∧ y n = 0) := by
  have hp : pair (phi-1) n = (normInt n : ℝ) := by
    rw [product_formula, show (phi-1)^2 + (phi-1) = 1 by nlinarith [phi_sq], normInt]
    push_cast
    ring
  refine ⟨hp, ?_, ?_⟩
  · rw [normInt, (reduce_step n 0).2.2.1]
    have he : 5*x n*y n - (total n - 5*n 0)^2 =
        -(total n)^2 + (x n*y n + 2*total n*n 0 - 5*(n 0)^2)*5 := by ring
    rw [he, Int.add_mul_emod_self_right]
  · have hi : Irrational (phi-1) := by
      rintro ⟨q,hq⟩
      apply irrational_phi
      refine ⟨q+1, ?_⟩
      push_cast
      linarith
    rw [← Int.cast_eq_zero (α := ℝ), ← hp, pair, mul_eq_zero, wall_kernel hi, wall_kernel hi]
    have hx : x (star n) = y n := by norm_num [x,y,star,Fin.reduceMul]
    have hy : y (star n) = x n := by norm_num [x,y,star,Fin.reduceMul]; ring
    rw [hx, hy]
    tauto

/-- Squared norm of the row, used once for the product of two unit normals. -/
def scaleSq (a : ℝ) := 4 + 2*a^2 + 2*(1+a)^2

def clearance (a : ℝ) (n : Lift) := |pair a n| / scaleSq a

/-- **Proved:** Among ordered row pairs, the sharp uniform clearance on class
zero away from the common tangential kernel is one half, attained only at the
golden coefficient. A root attains equality.
**Intuition:** Two adjacent root comparisons bound the full infinite lattice. -/
@[unconditional]
theorem sharp_iff (a : ℝ) (ha : -1 ≤ 2*a) :
    (∀ n : Lift, 5 ∣ total n → ¬ (x n = 0 ∧ y n = 0) → 1/2 ≤ clearance a n) ↔
      a = phi-1 := by
  have hs : 0 < scaleSq a := by unfold scaleSq; positivity
  constructor
  · intro h
    have h₁ := (le_div_iff₀ hs).mp (h root (by decide) (by decide))
    have h₂ := (le_div_iff₀ hs).mp (h other (by decide) (by decide))
    rw [(probes a).1, abs_neg, abs_of_nonneg (by nlinarith [sq_nonneg (2*a+1)] :
      0 ≤ 1 + 4*(a^2+a))] at h₁
    rw [(probes a).2.1, le_abs] at h₂
    unfold scaleSq at h₁ h₂
    apply unique_coeff ha
    rcases h₂ with h₂ | h₂ <;> linarith
  · rintro rfl n hn hk
    have hh : scaleSq (phi-1) = 10 := by unfold scaleSq; nlinarith [phi_sq]
    have hz := mt (norm_identity n).2.2.mp hk
    obtain ⟨c,hc⟩ := hn
    have h5 : 5 ∣ normInt n := by
      apply Int.dvd_sub
      · exact ⟨x n * y n, by ring⟩
      · rw [(reduce_step n 0).2.2.1, hc]
        exact ⟨5 * (c - n 0)^2, by ring⟩
    have hb : (5 : ℤ) ≤ |normInt n| := by rw [le_abs]; omega
    have hr : (5 : ℝ) ≤ |(normInt n : ℝ)| := by exact_mod_cast hb
    rw [clearance, hh, (norm_identity n).1]
    linarith

/-- **Proved:** The golden bound is attained and the row is the normal of a
fifth-return rhombus. Its two paired coefficients are twice the two cosines.
**Intuition:** The metric in the midpoint calculation can be read off the two rows. -/
@[unconditional]
theorem fifth_normal :
    clearance (phi-1) root = 1/2 ∧
    phi-1 = 2*Real.cos (2*Real.pi/5) ∧ -phi = 2*Real.cos (4*Real.pi/5) ∧
    sideSq ((phi-1)/2) = phi^2 := by
  have hp : (phi-1)^2 + (phi-1) = 1 := by nlinarith [phi_sq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [clearance, (probes _).1, hp, show scaleSq (phi-1) = 10 by
      unfold scaleSq; nlinarith [phi_sq]]
    norm_num
  · rw [show 2*Real.pi/5 = 2*(Real.pi/5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    unfold phi
    nlinarith [show (Real.sqrt 5)^2 = 5 from Real.sq_sqrt (by norm_num)]
  · rw [show 4*Real.pi/5 = Real.pi-Real.pi/5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]
    unfold phi
    ring
  · rw [(golden_side_test _).1, phi_sq]
    ring

/-- A vertex v of the chosen class window and its translate by the star image
of h. Compare with every candidate in the class of v. The index i changes the
normal, so the same shift travels to all five directions. -/
def regular (h : Lift) := ∀ (v n : Lift), 5 ∣ total n - total v → ∀ i : Fin 5,
    row (phi-1) (star (fun j ↦ (n-v-h) (j+i))) ≠ 0

private theorem cyclic_total (n : Lift) (i : Fin 5) :
    total (fun j ↦ n (j+i)) = total n := by
  fin_cases i <;> norm_num [total, Fin.reduceAdd] <;> ring

private theorem diff_total (n v h : Lift) :
    total (n-v-h) = total n - total v - total h := by
  simp only [total, Pi.sub_apply]
  ring

/-- **Proved:** For a shift represented by an integral lift, all five normal
tests miss the translated walls exactly when the shift has nonzero class.
If its class vanishes, every chosen vertex admits a coincident candidate.
**Intuition:** Choosing a direction and choosing a cut are distinct operations. -/
@[unconditional]
theorem shift_iff (h : Lift) : regular h ↔ ¬ 5 ∣ total h := by
  constructor
  · intro hr hd
    have hh := hr 0 h (by simpa [total] using hd) 0
    exact hh (by simp [row,star])
  · intro hh v n hn i hw
    let d : Lift := fun j ↦ (n-v-h) (j+i)
    have he : pair (phi-1) d = 0 := mul_eq_zero_of_right _ hw
    rw [(norm_identity d).1, Int.cast_eq_zero, (norm_identity d).2.2] at he
    have hd := (reduce_step d 0).2.2.1
    rw [he.1, he.2, show total d = total (n-v-h) from cyclic_total _ i,
      diff_total] at hd
    omega

/-- **Proved:** Every translated vertex is a hit at class zero, in all directions.
**Intuition:** The obstruction occurs at the vertex itself, even for finite edges. -/
@[unconditional]
theorem vertex_hit (h v : Lift) (hh : 5 ∣ total h) :
    5 ∣ total (v+h) - total v ∧
    ∀ i : Fin 5, row (phi-1) (star (fun j ↦ (v+h-v-h) (j+i))) = 0 := by
  rw [show total (v+h) - total v = total h by simp only [total, Pi.add_apply]; ring]
  exact ⟨hh, by simp [row, star]⟩

/-- **Proved:** Transport by the three-term update preserves regularity. Integer
dilation preserves a regular cut precisely for multipliers prime to five.
**Intuition:** Inflation and multiplication act differently on wall incidence. -/
@[unconditional]
theorem cut_transport (h : Lift) (k : ℤ) :
    (regular (step h) ↔ regular h) ∧
    (regular (k • h) ↔ regular h ∧ ¬ 5 ∣ k) := by
  have hs : total (k • h) = k * total h := by
    simp only [total, Pi.smul_apply, smul_eq_mul]
    ring
  have hp : Prime (5 : ℤ) := by norm_num
  simp only [shift_iff, (reduce_step h 0).2.2.2.2.2, hs, hp.dvd_mul]
  have ht : ¬ (5 : ℤ) ∣ 3 := by decide
  tauto

/-- Signed offset of a fixed vertex candidate relative to its moving translate,
up to an overall choice of sign. The path interpolates in the internal plane. -/
def segment (h : Lift) (i : Fin 5) (t : ℝ) :=
  (1-t) * row (phi-1) (star (fun j ↦ h (j+i))) +
    t * row (phi-1) (star (fun j ↦ step h (j+i)))

private theorem segment_factor (h : Lift) (i : Fin 5) (t : ℝ) :
    segment h i t = (1-phi*t) * row (phi-1) (star (fun j ↦ h (j+i))) := by
  have he : (fun j ↦ step h (j+i)) = step (fun j ↦ h (j+i)) := by
    funext j
    simp only [step, show j+i-1 = j-1+i by abel, show j+i+1 = j+1+i by abel]
  rw [segment, he, (two_scales _).2]
  ring

private theorem normal_ne (h : Lift) (hh : regular h) (i : Fin 5) :
    row (phi-1) (star (fun j ↦ h (j+i))) ≠ 0 := by
  have hz := hh h h (by simp) i
  simp only [sub_self, zero_sub, star, row, Pi.neg_apply, Int.cast_neg] at hz
  simp only [row, star]
  intro he
  apply hz
  linarith

/-- **Proved:** Regular endpoints under one inflation have a unique common
zero of the interpolated shift in every normal, strictly inside the step at
the reciprocal golden fraction.
**Intuition:** Discrete wall avoidance can hide a simultaneous vertex crossing. -/
@[unconditional]
theorem interior_hit (h : Lift) (hh : regular h) :
    regular (step h) ∧ phi-1 ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ i t, segment h i t = 0 ↔ t = phi-1 := by
  refine ⟨(cut_transport h 1).1.mpr hh, ?_, ?_⟩
  · have h5 : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
    unfold phi
    constructor <;> nlinarith [Real.sqrt_nonneg 5]
  intro i t
  rw [segment_factor, mul_eq_zero, or_iff_left (normal_ne h hh i)]
  have hp : 0 < phi := by unfold phi; positivity
  constructor
  · intro he
    apply mul_left_cancel₀ hp.ne'
    nlinarith [phi_sq]
  rintro rfl
  nlinarith [phi_sq]

/-- **Proved:** Every continuous real offset joining the two endpoint values
crosses the supporting line. Its crossing time may depend on the normal.
**Intuition:** A detour can change which finite edges are met. -/
@[unconditional]
theorem continuous_hit (h : Lift) (hh : regular h) (i : Fin 5) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Set.Icc 0 1)) (h₀ : f 0 = segment h i 0)
    (h₁ : f 1 = segment h i 1) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, f t = 0 := by
  rw [segment_factor, mul_zero, sub_zero, one_mul] at h₀
  rw [segment_factor, mul_one, ← h₀] at h₁
  have hn : f 0 ≠ 0 := h₀ ▸ normal_ne h hh i
  have hp := (interior_hit h hh).2.1.1
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have he : 0 < f 1 := by rw [h₁]; exact mul_pos_of_neg_of_neg (by linarith) hneg
    exact intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1) hc ⟨hneg,he⟩
  · have he : f 1 < 0 := by rw [h₁]; exact mul_neg_of_neg_of_pos (by linarith) hpos
    exact intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1) hc ⟨he,hpos⟩

/-- Coordinates in the star plane. Twice the real part gives the first
coordinate. Orient the second along the edge from the first to the fourth
nontrivial fifth root in the doubled-index order, in units of that edge. -/
def normal (i : Fin 5) (n : Lift) := row (phi-1) (star (fun j ↦ n (j+i)))
def tangent (i : Fin 5) (n : Lift) : ℝ :=
  ((n (4+i) : ℝ) - n (1+i) + phi * (n (2+i) - (n (3+i) : ℝ))) / 2

/-- The affine line through the two class-one vertices in integer steps. -/
def edgeLift (i : Fin 5) (m : ℤ) : Lift :=
  fun j ↦ ![0,1-m,0,0,m] (j-i)

private theorem along_edge (i : Fin 5) (m : ℤ) :
    total (edgeLift i m) = 1 ∧ normal i (edgeLift i m) = -phi ∧
    tangent i (edgeLift i m) = (m : ℝ) - 1/2 := by
  have he : (fun j ↦ edgeLift i m (j+i)) = ![0,1-m,0,0,m] := by
    funext j
    simp only [edgeLift, add_sub_cancel_right]
  refine ⟨?_, ?_, ?_⟩
  · rw [← cyclic_total _ i, he]
    simp [total]
  · rw [normal, he]
    norm_num [row, star, Fin.reduceMul]
  · simp only [tangent, edgeLift, add_sub_cancel_right]
    norm_num
    ring

/-- **Proved:** Any continuous normal motion between the two regular shifts
forces an actual class-one candidate onto a translated finite pentagon edge.
The tangential shift is arbitrary. The candidate may vary with the normal.
**Intuition:** Integer edge steps preserve class and cover the whole line by segments. -/
@[unconditional]
theorem finite_edge_hit (h : Lift) (hh : regular h) (i : Fin 5) (f g : ℝ → ℝ)
    (hc : ContinuousOn f (Set.Icc 0 1)) (h₀ : f 0 = segment h i 0)
    (h₁ : f 1 = segment h i 1) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ n : Lift, total n = 1 ∧
      normal i n - f t = -phi ∧ tangent i n - g t ∈ Set.Icc (-1/2 : ℝ) (1/2) := by
  obtain ⟨t,ht,hf⟩ := continuous_hit h hh i f hc h₀ h₁
  obtain ⟨hn,he,hg⟩ := along_edge i ⌈g t⌉
  refine ⟨t, ht, _, hn, by rw [he,hf,sub_zero], ?_⟩
  rw [hg]
  constructor <;> linarith [Int.le_ceil (g t), Int.ceil_lt_add_one (g t)]

private theorem normal_step (n : Lift) (i : Fin 5) :
    normal i (step n) = (1-phi)*normal i n := by
  simpa [segment, normal] using segment_factor n i 1

private theorem small_step (i : Fin 5) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : Lift, total n = 0 ∧ 0 < normal i n ∧ normal i n < ε := by
  let seed : Lift := fun j ↦ ![0,-1,1,0,0] (j-i)
  have he : (fun j ↦ seed (j+i)) = ![0,-1,1,0,0] := by
    funext j
    simp [seed]
  have hs : total seed = 0 := by rw [← cyclic_total _ i, he]; simp [total]
  have hn : normal i seed = 2*phi-1 := by
    rw [normal, he]
    norm_num [row, star, Fin.reduceMul]
    ring
  have hp : 1 < phi ∧ phi < 2 := by
    have h5 : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
    unfold phi
    constructor <;> nlinarith [Real.sqrt_nonneg 5]
  have ht : 0 < 2*phi-1 := by linarith
  have hc : 0 < (1-phi)^2 ∧ (1-phi)^2 < 1 := by constructor <;> nlinarith [phi_sq]
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hε ht) hc.2
  have tower (j : ℕ) : ∃ n : Lift, total n = 0 ∧ normal i n = ((1-phi)^2)^j * (2*phi-1) := by
    induction j with
    | zero => exact ⟨seed, hs, by simpa using hn⟩
    | succ j ih =>
      obtain ⟨n, hz, hv⟩ := ih
      refine ⟨step (step n), ?_, ?_⟩
      · rw [(reduce_step _ 0).2.2.2.2.2, (reduce_step _ 0).2.2.2.2.2, hz, mul_zero, mul_zero]
      · rw [normal_step, normal_step, hv, pow_succ]
        ring
  obtain ⟨n,hz,hv⟩ := tower k
  exact ⟨n,hz,hv.symm ▸ mul_pos (pow_pos hc.1 k) ht, hv.symm ▸ (lt_div_iff₀ ht).mp hk⟩

/-- **Proved:** Class-zero lifts give a normal offset in every open interval.
**Intuition:** Two returns shrink a root offset without reversing its sign. -/
@[unconditional]
theorem dense_offsets (i : Fin 5) {a b : ℝ} (hab : a < b) :
    ∃ n : Lift, total n = 0 ∧ normal i n ∈ Set.Ioo a b := by
  obtain ⟨n,hz,hs,hb⟩ := small_step i (sub_pos.mpr hab)
  let r := normal i n
  let m : ℤ := ⌊a/r⌋ + 1
  have hm : normal i (m • n) = m * r := by
    simp only [r, normal, row, star, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    ring
  refine ⟨m • n, ?_, ?_⟩
  · rw [show total (m • n) = m * total n by simp only [total, Pi.smul_apply, smul_eq_mul]; ring,
      hz, mul_zero]
  rw [hm]
  have hl := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (a/r))
  have hu := (le_div_iff₀ hs).mp (Int.floor_le (a/r))
  simp only [m, Int.cast_add, Int.cast_one, Set.mem_Ioo]
  change r < b-a at hb
  exact ⟨hl, by change (⌊a/r⌋ : ℝ) * r ≤ a at hu; linarith⟩

/-- **Proved:** Any continuous displacement with different endpoint values in a
given internal normal meets a class-one finite edge. No arithmetic condition on
the endpoint shifts or regularity of the tangential motion is required.
**Intuition:** Discrete routes and a continuously moving acceptance window differ
even for arbitrarily small changes of the cut. -/
@[unconditional]
theorem moving_cut_hit (i : Fin 5) (f g : ℝ → ℝ)
    (hc : ContinuousOn f (Set.Icc 0 1)) (hne : f 0 ≠ f 1) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ n : Lift, total n = 1 ∧
      normal i n - f t = -phi ∧ tangent i n - g t ∈ Set.Icc (-1/2 : ℝ) (1/2) := by
  have hit : ∃ n : Lift, total n = 0 ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1, f t = normal i n := by
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨n,hz,hv⟩ := dense_offsets i h
      exact ⟨n,hz, intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1) hc hv⟩
    · obtain ⟨n,hz,hv⟩ := dense_offsets i h
      exact ⟨n,hz, intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1) hc hv⟩
  obtain ⟨n,hz,t,ht,hf⟩ := hit
  let m := ⌈g t - tangent i n⌉
  obtain ⟨he,hn,hg⟩ := along_edge i m
  refine ⟨t,ht,n + edgeLift i m, ?_, ?_, ?_⟩
  · rw [show ∀ a b, total (a+b) = total a + total b from fun a b ↦ by
      simp only [total, Pi.add_apply]; ring, hz, he, zero_add]
  · rw [show ∀ a b, normal i (a+b) = normal i a + normal i b from fun a b ↦ by
      simp only [normal, star, row, Pi.add_apply, Int.cast_add]; ring, hf, hn]
    ring
  · rw [show ∀ a b, tangent i (a+b) = tangent i a + tangent i b from fun a b ↦ by
      simp only [tangent, Pi.add_apply, Int.cast_add]; ring, hg]
    unfold m
    constructor <;> linarith [Int.le_ceil (g t - tangent i n), Int.ceil_lt_add_one (g t - tangent i n)]

end
end UniversalRelativityCert.Frontiers.PenroseWallClearance
