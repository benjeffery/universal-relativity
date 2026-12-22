import UniversalRelativityCert.Frontiers.RomanConductorAndReflection

/-!
# Six-edge transport on an infinite honeycomb

**Proved:** Anticommuting translations force a positive lower bound for the
three bond energies on square-summable fields. Flat boxes obstruct such a
bound when their sizes are unbounded.
**Intuition:** The six sides of a face compare two transport orders.

**Scope:** Two sublattices over the integer plane, with a fixed sign connection.
**Verification status:** The honeycomb, link signs and quadratic energy are
inputs.
-/

namespace UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy

open scoped ENNReal

noncomputable section

section Loop

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared differences along the three bond families from the first sublattice. -/
def energy (S T : E → E) (u v : E) :=
  dist u v ^ 2 + dist u (S v) ^ 2 + dist u (T v) ^ 2

/-- **Proved:** The squared defect between the two transport orders is at most
twelve times the bond energy. No commutation is assumed.
**Intuition:** Follow a path of six bonds from STv to TSv in a common frame. -/
@[unconditional]
theorem loop_bound {S T : E → E} (hs : Isometry S) (ht : Isometry T) (u v : E) :
    dist (S (T v)) (T (S v)) ^ 2 ≤ 12 * energy S T u v := by
  have h : dist (S (T v)) (T (S v)) ≤ 2*(dist u v + dist u (S v) + dist u (T v)) := by
    have h1 := dist_triangle (S (T v)) (S u) (T (S v))
    have h2 := dist_triangle (S u) (S v) (T (S v))
    have h3 := dist_triangle (S v) u (T (S v))
    have h4 := dist_triangle u (T v) (T (S v))
    have h5 := dist_triangle (T v) (T u) (T (S v))
    rw [hs.dist_eq, dist_comm (T v) u] at h1
    rw [hs.dist_eq] at h2
    rw [dist_comm (S v) u] at h3
    rw [ht.dist_eq v u, ht.dist_eq u (S v), dist_comm v u] at h5
    linarith
  unfold energy
  nlinarith [pow_le_pow_left₀ dist_nonneg h 2,
    sq_nonneg (dist u v - dist u (S v)), sq_nonneg (dist u v - dist u (T v)),
    sq_nonneg (dist u (S v) - dist u (T v))]

private theorem half_bound [NormedSpace ℝ E] {S T : E → E} (hs : Isometry S) (ht : Isometry T)
    (hs0 : S 0 = 0) (ht0 : T 0 = 0) (hanti : ∀ x, S (T x) = -T (S x)) (u v : E) :
    ‖v‖^2 ≤ 3 * energy S T u v := by
  have hn : ‖T (S v)‖ = ‖v‖ := by
    simpa [hs0,ht0] using (ht.dist_eq (S v) (S 0)).trans (hs.dist_eq v 0)
  have he := loop_bound hs ht u v
  rw [hanti, dist_eq_norm, show -T (S v) - T (S v) = -( (2:ℝ) • T (S v)) by rw [two_smul]; abel,
    norm_neg, norm_smul, hn] at he
  norm_num at he
  linarith

end Loop

abbrev Site := ℤ × ℤ
abbrev FieldSpace := lp (fun _ : Site ↦ ℝ) 2

private theorem nsq (x : FieldSpace) : ‖x‖^2 = ∑' z : Site, ‖x z‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) x

/-- Translate with a sign attached to each source site. -/
def shift (d : Site) (b : Site → Bool) (x : FieldSpace) : FieldSpace :=
  ⟨fun z ↦ if b z then -x (z+d) else x (z+d), by
    have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
    apply (memℓp_gen_iff hp).mpr
    have he : Summable ((fun z ↦ ‖x z‖ ^ (2:ℝ≥0∞).toReal) ∘ Equiv.addRight d) :=
      (Equiv.addRight d).summable_iff.mpr ((lp.memℓp x).summable hp)
    apply he.congr
    intro z
    change ‖x (z+d)‖ ^ _ = _
    split <;> simp⟩

theorem shift_iso (d : Site) (b : Site → Bool) : Isometry (shift d b) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have he : ‖shift d b x - shift d b y‖^2 = ‖x-y‖^2 := by
    rw [nsq, nsq, ← (Equiv.addRight d).tsum_eq (fun z ↦ ‖(x-y) z‖^2)]
    apply tsum_congr
    intro z
    simp only [lp.coeFn_sub, Pi.sub_apply]
    change ‖(if b z then -x (z+d) else x (z+d)) -
      (if b z then -y (z+d) else y (z+d))‖^2 = ‖x (z+d) - y (z+d)‖^2
    split <;> simp; ring
  nlinarith [norm_nonneg (shift d b x - shift d b y),norm_nonneg (x-y)]

theorem shift_zero (d : Site) (b : Site → Bool) : shift d b 0 = 0 := by
  apply lp.ext
  funext z
  simp [shift]

def horizontal (m : ℤ) := shift (m,0) (fun _ ↦ false)
def vertical (m : ℤ) (b : ℤ → Bool) := shift (0,m) (fun z ↦ b z.1)
def stripe (i : ℤ) := decide (Even i)

/-- **Proved:** Signed unit translations give an upper bound for the three
bond energies, with exact energy on the first sublattice alone.
**Intuition:** This controls convergence when summing over character sectors. -/
@[unconditional]
theorem bond_bounds (u v : FieldSpace) :
    energy (horizontal 1) (vertical 1 stripe) u v ≤ 6 * (‖u‖^2 + ‖v‖^2) ∧
    energy (horizontal 1) (vertical 1 stripe) u 0 = 3 * ‖u‖^2 := by
  have bd (x : FieldSpace) (hx : ‖x‖ = ‖v‖) :
      dist u x ^ 2 ≤ 2 * (‖u‖^2 + ‖v‖^2) := by
    have h := dist_triangle u 0 x
    rw [dist_zero_right, dist_zero_left, hx] at h
    nlinarith [pow_le_pow_left₀ dist_nonneg h 2, sq_nonneg (‖u‖ - ‖v‖)]
  have hn (d : Site) (b : Site → Bool) : ‖shift d b v‖ = ‖v‖ := by
    simpa [shift_zero] using (shift_iso d b).dist_eq v 0
  constructor
  · unfold energy horizontal vertical
    linarith [bd v rfl, bd _ (hn (1,0) (fun _ ↦ false)), bd _ (hn (0,1) (fun z ↦ stripe z.1))]
  · simp [energy, horizontal, vertical, shift_zero]
    ring

/-- **Proved:** Alternating vertical signs anticommute with either horizontal
unit translation on the entire Hilbert space.
**Intuition:** Every elementary hexagon has sign minus one. -/
@[unconditional]
theorem anticommutation {m : ℤ} (hm : m = 1 ∨ m = -1) (x : FieldSpace) :
    horizontal m (vertical m stripe x) = -vertical m stripe (horizontal m x) := by
  apply lp.ext
  funext z
  have he : Even (z.1+m) ↔ ¬Even z.1 := by simp only [Int.even_iff]; omega
  simp only [horizontal, vertical, stripe, shift, lp.coeFn_neg, Pi.neg_apply, Prod.fst_add,
    he, show z+(m,0)+(0,m) = z+(0,m)+(m,0) by abel]
  by_cases h : Even z.1 <;> simp [h]

private theorem reverse_energy (b : ℤ → Bool) (u v : FieldSpace) :
    energy (horizontal (-1)) (vertical (-1) b) v u =
      energy (horizontal 1) (vertical 1 b) u v := by
  have hs : Isometry (horizontal 1) := shift_iso _ _
  have ht : Isometry (vertical 1 b) := shift_iso _ _
  have h1 : horizontal 1 (horizontal (-1) u) = u := by
    apply lp.ext
    funext z
    simp [horizontal,shift,add_assoc,Prod.mk_add_mk, show z + ((0,0) : Site) = z from add_zero z]
  have h2 : vertical 1 b (vertical (-1) b u) = u := by
    apply lp.ext
    funext z
    by_cases h : b z.1 <;> simp [vertical,shift,add_assoc,Prod.mk_add_mk, show z + ((0,0) : Site) = z from add_zero z,h]
  rw [energy, energy, ← hs.dist_eq v (horizontal (-1) u),
    ← ht.dist_eq v (vertical (-1) b u), h1, h2, dist_comm v u, dist_comm _ u, dist_comm _ u]

/-- **Proved:** The infinite signed honeycomb energy dominates one sixth of
the squared norm on the two sublattices, with no support or cutoff condition.
**Intuition:** Both orientations of the six-edge inequality control the bulk. -/
@[unconditional]
theorem infinite_gap (u v : FieldSpace) :
    ‖u‖^2 + ‖v‖^2 ≤ 6 * energy (horizontal 1) (vertical 1 stripe) u v := by
  have bound (m : ℤ) (hm : m = 1 ∨ m = -1) (x y : FieldSpace) :
      ‖y‖^2 ≤ 3 * energy (horizontal m) (vertical m stripe) x y :=
    half_bound (shift_iso _ _) (shift_iso _ _) (shift_zero _ _) (shift_zero _ _)
      (anticommutation hm) x y
  have hu := bound (-1) (Or.inr rfl) v u
  rw [reverse_energy] at hu
  linarith [bound 1 (Or.inl rfl) u v]

/-- Unit field on a finite set of cells, extended by zero to the infinite plane. -/
def patch (A : Finset Site) : FieldSpace :=
  ⟨fun z ↦ if z ∈ A then 1 else 0, by
    apply memℓp_gen
    apply summable_of_ne_finset_zero (s := A)
    intro z hz
    simp [hz]⟩

private theorem support_count (x : FieldSpace) (A : Finset Site)
    (hx : ∀ z, ‖x z‖^2 = if z ∈ A then (1:ℝ) else 0) :
    ‖x‖^2 = A.card := by
  rw [nsq, tsum_eq_sum (s := A) (fun z hz ↦ by rw [hx,ite_eq_right hz])]
  simp only [hx]
  simp

def box (p : ℤ) (n : ℕ) : Finset Site :=
  Finset.Ico p (p+n) ×ˢ Finset.Ico 0 (n:ℤ)

private theorem box_mass (p : ℤ) (n : ℕ) : ‖patch (box p n)‖^2 = (n:ℝ)^2 := by
  rw [support_count _ (box p n) (by intro z; simp [patch])]
  simp [box,Int.card_Ico,sq]

private theorem boundary_cost (p : ℤ) {n : ℕ} (hn : 0 < n) (b : ℤ → Bool)
    (hb : ∀ i, p ≤ i → i < p+n → b i = false) :
    let u := patch (box p n)
    energy (horizontal 1) (vertical 1 b) u u = 4*n := by
  intro u
  let A := ({p-1,p+n-1} : Finset ℤ) ×ˢ Finset.Ico 0 (n:ℤ)
  let B := Finset.Ico p (p+n) ×ˢ ({-1,(n:ℤ)-1} : Finset ℤ)
  have ha : ‖u - horizontal 1 u‖^2 = A.card := by
    apply support_count
    rintro ⟨i,j⟩
    simp only [lp.coeFn_sub, Pi.sub_apply, u, horizontal, shift, patch, box, A,
      Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
      Prod.fst_add, Prod.snd_add, add_zero, Bool.false_eq_true, ite_false]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  have hb' : ‖u - vertical 1 b u‖^2 = B.card := by
    apply support_count
    rintro ⟨i,j⟩
    simp only [lp.coeFn_sub, Pi.sub_apply, u, vertical, shift, patch, box, B,
      Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
      Prod.fst_add, Prod.snd_add, add_zero]
    by_cases hi : p ≤ i ∧ i < p+n
    · rw [hb i hi.1 hi.2]
      simp only [Bool.false_eq_true, ite_false, hi, true_and]
      split_ifs <;> first | (norm_num; done) | (exfalso; omega)
    · simp [hi]
  have he : p-1 ≠ p+n-1 := by omega
  have hf : (-1:ℤ) ≠ (n:ℤ)-1 := by omega
  rw [energy, dist_self, dist_eq_norm, dist_eq_norm, ha, hb']
  simp [A,B,Finset.card_pair he,Finset.card_pair hf,Int.card_Ico]
  ring

/-- **Proved:** An n by n flat patch admits a field with exact Rayleigh
quotient 2/n. The exterior signs are unrestricted.
**Intuition:** Interior bonds vanish, leaving four boundary rows. -/
@[unconditional]
theorem flat_box (p : ℤ) {n : ℕ} (hn : 0 < n) (b : ℤ → Bool)
    (hb : ∀ i, p ≤ i → i < p+n → b i = false) :
    let u := patch (box p n)
    energy (horizontal 1) (vertical 1 b) u u / (‖u‖^2 + ‖u‖^2) = 2/(n:ℝ) := by
  dsimp only
  rw [boundary_cost p hn b hb, box_mass]
  have h : (0:ℝ) < n := by positivity
  field_simp
  ring

/-- **Proved:** Arbitrarily wide flat strips rule out every strictly positive
lower form bound on the infinite honeycomb, including the all-flat case.
**Intuition:** Local holonomy away from the strip cannot protect a global gap. -/
@[unconditional]
theorem no_gap (b : ℤ → Bool)
    (hflat : ∀ n : ℕ, ∃ p : ℤ, ∀ i, p ≤ i → i < p+n → b i = false)
    {c : ℝ} (hc : 0 < c) :
    ∃ u : FieldSpace, energy (horizontal 1) (vertical 1 b) u u < c * (‖u‖^2 + ‖u‖^2) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/c)
  have hp : (0:ℝ) < n := lt_trans (by positivity) hn
  have hn' : 0 < n := by exact_mod_cast hp
  obtain ⟨p,hb⟩ := hflat n
  refine ⟨patch (box p n), ?_⟩
  apply (div_lt_iff₀ (by rw [box_mass]; positivity :
    0 < ‖patch (box p n)‖^2 + ‖patch (box p n)‖^2)).mp
  rw [flat_box p hn' b hb, div_lt_iff₀ hp, mul_comm]
  exact (div_lt_iff₀ hc).mp hn

/-- One lazy signed nearest-neighbour update on the receiving sublattice.
Half of the value stays in place and each incident bond carries one sixth. -/
def update (S T : FieldSpace → FieldSpace) (u v : FieldSpace) :=
  (1/6 : ℝ) • ((u+v) + (u+S v) + (u+T v))

private theorem three_norm {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    ‖x+y+z‖^2 ≤ 3*(‖x‖^2 + ‖y‖^2 + ‖z‖^2) := by
  have he : ‖x+y+z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le x y) _)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) he 2,
    sq_nonneg (‖x‖-‖y‖), sq_nonneg (‖y‖-‖z‖), sq_nonneg (‖x‖-‖z‖)]

private theorem loss (m : ℤ) (b : ℤ → Bool) (u v : FieldSpace) :
    12*‖update (horizontal m) (vertical m b) u v‖^2 +
      energy (horizontal m) (vertical m b) u v ≤ 6*(‖u‖^2 + ‖v‖^2) := by
  have hs : Isometry (horizontal m) := shift_iso _ _
  have ht : Isometry (vertical m b) := shift_iso _ _
  have e1 := parallelogram_law_with_norm ℝ u (horizontal m v)
  have e2 := parallelogram_law_with_norm ℝ u (vertical m b v)
  rw [hs.norm_map_of_map_zero (shift_zero _ _) v] at e1
  rw [ht.norm_map_of_map_zero (shift_zero _ _) v] at e2
  rw [update,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]
  simp only [energy, dist_eq_norm]
  linarith [three_norm (u+v) (u+horizontal m v) (u+vertical m b v),
    parallelogram_law_with_norm ℝ u v]

/-- **Proved:** One paired update dissipates at least one sixth of
the three-bond energy in squared norm. -/
@[unconditional]
theorem transfer_loss (u v : FieldSpace) :
    ‖update (horizontal 1) (vertical 1 stripe) u v‖^2 +
    ‖update (horizontal (-1)) (vertical (-1) stripe) v u‖^2 +
    energy (horizontal 1) (vertical 1 stripe) u v / 6 ≤ ‖u‖^2 + ‖v‖^2 := by
  have h := loss (-1) stripe v u
  rw [reverse_energy] at h
  linarith [loss 1 stripe u v]

/-- **Proved:** One simultaneous lazy update contracts the squared norm by
at most 35/36 on the infinite signed honeycomb.
**Intuition:** The six-edge estimate supplies a uniform transfer bound without
putting the target contraction into the update rule. -/
@[unconditional]
theorem transfer_bound (u v : FieldSpace) :
    ‖update (horizontal 1) (vertical 1 stripe) u v‖^2 +
    ‖update (horizontal (-1)) (vertical (-1) stripe) v u‖^2 ≤
      35/36 * (‖u‖^2 + ‖v‖^2) := by
  linarith [transfer_loss u v, infinite_gap u v]

end
end UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy
