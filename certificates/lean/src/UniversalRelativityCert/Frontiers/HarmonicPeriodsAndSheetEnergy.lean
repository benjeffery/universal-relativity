import UniversalRelativityCert.Frontiers.GenusTwoHarmonicDescent
import UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy

/-!
# Equianharmonic quotients, period comparison and sheet energy

**Proved:** The cubics have Legendre parameter a primitive sixth root.
Two half-period preimages give a nonzero sum under explicit duplication and
reality hypotheses. The CM graph test has full rank. The sheet actions have
a uniform energy bound which disappears on a simultaneous tensor square.
**Intuition:** Keeping the relative sheet can change a spectral test.

**Scope:** Algebra of the elliptic models, real period identities and the
two pullback coefficients with the maximum norm.
**Verification status:** The cover, period comparison and quadratic bond
energy are inputs. No gauge-field reconstruction or smooth founder is assumed.
-/

namespace UniversalRelativityCert.Frontiers.HarmonicPeriodsAndSheetEnergy

open UniversalRelativityCert.Frontiers.GenusTwoHarmonicDescent
open UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy (energy loop_bound)
open Matrix Complex

noncomputable section

/-- **Proved:** The Legendre chart has unit root differences and the two
square classes of λ and 1-λ both have representative -1.
**Intuition:** This is the algebraic input to the descent over the Eisenstein field. -/
@[unconditional]
theorem legendre {K : Type*} [Field K] [CharZero K] {a : K} (ha : a^2 = -3) (x : K) :
    let l := (1-a)/2
    cubic a (4*x-2) = 64*x*(x-1)*(x-l) ∧
    l*(1-l) = 1 ∧ l = -((1-l)^2) ∧ 1-l = -(l^2) := by
  dsimp [cubic]
  refine ⟨by ring, ?_, ?_, ?_⟩
  · linear_combination -ha/4
  · linear_combination ha/4
  · linear_combination ha/4

/-- **Proved:** At three nonzero factors whose pairwise differences are units,
the valuation alternatives and square product force three even valuations.
**Intuition:** No finite prime can remain to odd order in the local square classes. -/
@[unconditional]
theorem local_parity (i j k m : ℤ) (hs : i+j+k = 2*m)
    (h : (i = j ∧ j = k) ∨ (i = 0 ∧ j = 0) ∨ (j = 0 ∧ k = 0) ∨ (k = 0 ∧ i = 0)) :
    2 ∣ i ∧ 2 ∣ j ∧ 2 ∣ k := by omega

/-- **Proved:** Substituting the integral change X = u+1+l, Y = v+1 gives
constant coefficient twice a unit in the cubic on the right.
**Intuition:** This is the local coefficient test at the prime above two. -/
@[unconditional]
theorem integral_chart {K : Type*} [Field K] {l : K} (hl : l*(1-l) = 1) (u v : K) :
    let x := u+1+l
    x*(x-1)*(x-l)-(v+1)^2 =
      u^3 + 2*(l+1)*u^2 + 4*l*u + 2*(l-1) - v^2 - 2*v := by
  dsimp
  linear_combination (-u-1)*hl

/-- **Proved:** Given the equianharmonic duplication equations with distinct
real abscissae and real and imaginary completed zeta values, either relative
sign has the same nonzero squared norm after division by four.
**Intuition:** The two residue classes cannot cancel at the centre. -/
@[unconditional]
theorem quarter_periods (e t s r b sign : ℝ)
    (ht : (t-e)^2 = 3*e^2) (hs : (s-e)^2 = 3*e^2) (hd : t ≠ s)
    (hr : 4*r^2 = 2*t+e) (hb : -4*b^2 = 2*s+e) (hsg : sign^2 = 1) :
    let n := (r/4)^2 + (sign*b/4)^2
    0 < n ∧ (16*n)^2 = 3*e^2 := by
  have hsum : t+s = 2*e := by
    have h : (t-s)*(t+s-2*e) = 0 := by linear_combination ht-hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hd))
  have he : t-s = 2*(r^2+b^2) := by linear_combination (hb-hr)/2
  dsimp
  rw [div_pow (sign*b),mul_pow,hsg]
  constructor
  · have hp : 0 < r^2+b^2 := lt_of_le_of_ne (by positivity) (by
      intro h; apply hd; linarith)
    linarith
  · have h : r^2+b^2 = t-e := by linarith
    rw [show 16*((r/4)^2 + 1*b^2/4^2) = r^2+b^2 by ring,h,ht]

/-- **Proved:** The two axes, diagonal and graph of a primitive cube root
give independent Hermitian coefficients. Their intersection table has
determinant minus three.
**Intuition:** The fourth algebraic correspondence detects the imaginary direction. -/
@[unconditional]
theorem graph_test (u v d g : ℝ) (ω : ℂ) (hi : ω.im ≠ 0)
    (h₁ : u+d+g = 0) (h₂ : v+d+g = 0) (h₃ : (d : ℂ) + g*ω = 0) :
    (u = 0 ∧ v = 0 ∧ d = 0 ∧ g = 0) ∧
    (!![0,1,1,1; 1,0,1,1; 1,1,0,3; 1,1,3,0] : Matrix (Fin 4) (Fin 4) ℤ).det = -3 := by
  have him := congrArg Complex.im h₃
  simp at him
  have hg : g = 0 := him.resolve_right hi
  simp [hg] at h₃
  refine ⟨⟨by linarith, by linarith,h₃,hg⟩, ?_⟩
  rw [det_succ_row_zero]
  norm_num [Fin.sum_univ_four, det_fin_three, submatrix, Fin.succAbove]

abbrev Modes := ℂ × ℂ
def left (p : Modes) : Modes := (p.1,-p.2)
def right (p : Modes) : Modes := (-I*p.2,-I*p.1)

/-- **Proved:** In the two quotient coordinates the exchange keeps one
ordinate and reverses the other. Reflection multiplies the exchanged
ordinates by minus i and negates the common base coordinate.
**Intuition:** Pulling back dx/Y gives the two signed operators on forms. -/
@[unconditional]
theorem on_quotients {a w y : ℂ} (ha : a^2 = -3) (hw : w ≠ 0) :
    let h := exchange a (w,y)
    let b := reflect I (w,y)
    let read := fun p : ℂ × ℂ ↦ (ordinate a p.1 p.2,ordinate (-a) p.1 p.2)
    base h.1 = base w ∧ read h = left (read (w,y)) ∧
    base b.1 = -base w ∧ read b = right (read (w,y)) := by
  simp only [exchange, reflect, base, ordinate, left, right, Prod.mk.injEq]
  refine ⟨?_,⟨?_,?_⟩,?_,⟨?_,?_⟩⟩ <;> field_simp <;> ring_nf <;> simp [show a^4 = 9 by rw [show a^4 = (a^2)^2 by ring,ha]; norm_num,show a^3 = -3*a by
    rw [pow_succ,ha]] <;> ring

private theorem isoL : Isometry left := by
  apply Isometry.of_dist_eq
  intro x y
  simp [Prod.dist_eq,left]

private theorem isoR : Isometry right := by
  apply Isometry.of_dist_eq
  intro x y
  rw [Prod.dist_eq,Prod.dist_eq]
  simp only [right,dist_eq_norm,← mul_sub]
  simp [max_comm]

/-- **Proved:** The three-bond energy bounds both amplitudes uniformly.
**Intuition:** The sheet sign supplies a nonzero loop defect. -/
@[unconditional]
theorem sheet_gap (u v : Modes) :
    ‖u‖^2 + ‖v‖^2 ≤ 11 * energy left right u v := by
  have he := loop_bound isoL isoR u v
  have ha : left (right v) = -right (left v) := by ext <;> simp [left,right]
  have hn : ‖right (left v)‖ = ‖v‖ := by
    simpa [show left 0 = 0 by rfl,show right 0 = 0 by simp [right]]
      using (isoR.dist_eq (left v) (left 0)).trans (isoL.dist_eq v 0)
  rw [ha,dist_eq_norm,show -right (left v) - right (left v) =
      -((2:ℝ) • right (left v)) by rw [two_smul]; abel,norm_neg,norm_smul,hn] at he
  norm_num at he
  have hu := norm_le_norm_sub_add u v
  rw [← dist_eq_norm] at hu
  have hu' := pow_le_pow_left₀ (norm_nonneg _) hu 2
  unfold energy at *
  nlinarith [sq_nonneg (dist u v - ‖v‖),sq_nonneg (dist u (left v)),
    sq_nonneg (dist u (right v))]

abbrev Tensor := Modes × Modes

def pure (x y : Modes) : Tensor :=
  ((x.1*y.1,x.1*y.2),(x.2*y.1,x.2*y.2))
def L (p : Tensor) : Tensor := ((p.1.1,-p.1.2),(-p.2.1,p.2.2))
def R (p : Tensor) : Tensor := ((-p.2.2,-p.2.1),(-p.1.2,-p.1.1))

/-- **Proved:** The simultaneous tensor actions on pure tensors extend to
commuting maps. The common fixed space is exactly one line.
**Intuition:** A second copy cancels the central sign. -/
@[unconditional]
theorem tensor_law (x y : Modes) (p : Tensor) :
    L (pure x y) = pure (left x) (left y) ∧
    R (pure x y) = pure (right x) (right y) ∧
    L (R p) = R (L p) ∧
    (L p = p ∧ R p = p ↔ ∃ z : ℂ, p = ((z,0),(0,-z))) := by
  refine ⟨by simp [L,pure,left],?_,by simp [L,R],?_⟩
  · have h (a b : ℂ) : -I*a*(-I*b) = -(a*b) := by
      linear_combination a*b*Complex.I_sq
    simp only [R,pure,right,h]
  · constructor
    · rintro ⟨hl,hr⟩
      simp only [L,R,Prod.ext_iff] at hl hr
      refine ⟨p.1.1,?_⟩
      simp only [Prod.ext_iff]
      exact ⟨⟨trivial,by linear_combination -hl.1.2/2⟩,
        ⟨by linear_combination -hl.2.1/2,hr.2.2.symm⟩⟩
    · rintro ⟨z,rfl⟩
      simp [L,R]

/-- **Proved:** No positive lower bound on the full doubled space survives.
**Intuition:** A gap on a single sheet does not settle the invariant sector. -/
@[unconditional]
theorem doubled_obstruction : ∃ p : Tensor, p ≠ 0 ∧ energy L R p p = 0 := by
  refine ⟨((1,0),(0,-1)),?_,?_⟩
  · intro h
    have e := congrArg (fun p : Tensor ↦ p.1.1) h
    exact one_ne_zero e
  · simp [energy,L,R]

/-- **Proved:** With two simultaneous copies the energy still controls distance
to the entire fixed line, with a constant independent of the input.
**Intuition:** Project out only the invariant sector that the bond test misses. -/
@[unconditional]
theorem doubled_bound (u v : Tensor) :
    ∃ z : ℂ, dist v ((z,0),(0,-z)) ^ 2 ≤ 2 * energy L R u v := by
  refine ⟨v.1.1,?_⟩
  have hs (x : ℂ) : dist x 0 ≤ dist x (-x) := by
    rw [dist_zero_right, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x,norm_smul]
    norm_num
    linarith [norm_nonneg x]
  have hp : dist v ((v.1.1,0),(0,-v.1.1)) ≤ max (dist v (L v)) (dist v (R v)) := by
    simp only [Prod.dist_eq,L,R,max_le_iff]
    exact ⟨⟨le_max_of_le_left (le_max_of_le_left (le_max_of_le_left le_rfl)),
      le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (hs _)))⟩,
      ⟨le_max_of_le_left (le_max_of_le_right (le_max_of_le_left (hs _))),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right le_rfl))⟩⟩
  have aux (p : Tensor) : dist v p ^ 2 ≤ 2 * (dist u v ^ 2 + dist u p ^ 2) := by
    have h := dist_triangle v u p
    rw [dist_comm v u] at h
    nlinarith [pow_le_pow_left₀ dist_nonneg h 2,sq_nonneg (dist u v - dist u p)]
  apply (pow_le_pow_left₀ dist_nonneg hp 2).trans
  unfold energy
  rcases max_choice (dist v (L v)) (dist v (R v)) with h|h <;> rw [h] <;>
    linarith [aux (L v),aux (R v),sq_nonneg (dist u (L v)),sq_nonneg (dist u (R v))]

/-- The six units in coordinates 1, λ, with λ² = λ - 1. -/
def unitList : Fin 6 → ZMod 4 × ZMod 4 :=
  ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

/-- Representatives 1 and 1-2λ = √(-3), multiplied by a unit. -/
def residue (b : Bool) (i : Fin 6) : ZMod 4 × ZMod 4 :=
  let (x,y) := unitList i
  if b then (x+2*y,-2*x-y) else (x,y)

/-- **Proved:** Every residue of odd norm occurs exactly once among the two
unit orbits. The conjugate half-period shifts differ by a lattice point.
**Intuition:** A central-value calculation needs only two residue sums. -/
@[unconditional]
theorem ray_classes :
    (∀ x y : ZMod 4, (x^2+x*y+y^2)^2 = 1 ↔
      ∃! p : Bool × Fin 6, residue p.1 p.2 = (x,y)) ∧
    (∀ l : ℂ, (1-2*l)/2 - 1/2 = -l) := by
  constructor
  · simp only [ExistsUnique]
    decide
  · intro l
    ring

/-- **Proved:** In any finite number of elliptic coordinates, the axial
readings and the two graph readings on each pair detect every Hermitian
matrix, here written as real diagonal and complex off-diagonal entries.
**Intuition:** The order-three endomorphism is needed on every pair. -/
@[unconditional]
theorem all_pairs {n : ℕ} (ω : ℂ) (hi : ω.im ≠ 0) (D : Fin n → ℝ)
    (B : Fin n → Fin n → ℂ) (hd : ∀ i, D i = 0)
    (hb : ∀ i j, i < j → D i + D j + 2*(B i j).re = 0)
    (hc : ∀ i j, i < j → D i + D j + 2*(ω * B i j).re = 0) :
    ∀ i j, i < j → B i j = 0 := by
  intro i j hij
  have hr : (B i j).re = 0 := by linarith [hd i,hd j,hb i j hij]
  have ht := hc i j hij
  rw [hd,hd,Complex.mul_re,hr] at ht
  have hz : ω.im * (B i j).im = 0 := by linarith
  exact Complex.ext hr ((mul_eq_zero.mp hz).resolve_left hi)

/-- Direct enumeration of the affine equation with one point at infinity. -/
def points {p : ℕ} [NeZero p] (l : ZMod p) : ℕ :=
  1 + (Finset.univ.filter fun q : ZMod p × ZMod p ↦
    q.2^2 = q.1*(q.1-1)*(q.1-l)).card

/-- **Proved:** The reductions at three and at one of the primes over seven
each have four points. The other prime over seven gives twelve.
**Intuition:** Two different residue characteristics bound the torsion.
The conjugate control keeps the prime above seven visible. -/
@[unconditional]
theorem reduction_counts :
    points (2 : ZMod 3) = 4 ∧ points (3 : ZMod 7) = 4 ∧ points (5 : ZMod 7) = 12 := by
  decide

end

end UniversalRelativityCert.Frontiers.HarmonicPeriodsAndSheetEnergy
