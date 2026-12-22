import UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation
import UniversalRelativityCert.Frontiers.TrefoilTransverseDefectSobolevHexagonAndE6InE8
import UniversalRelativityCert.Frontiers.FiveObserverShearDescentAndVonMangoldt

/-!
# The Roman hexagon on a two-return grid

**Proved:** The six Roman phases first occupy uniform arc midpoints at order six.
The trefoil pair lies on edge midpoints of the unshifted square mesh at that order.
**Intuition:** A tile centre and a shared edge midpoint test different transverse phases.

**Scope:** Uniform product meshes on two circle coordinates, without smoothness.
**Verification status:** The mesh origin, equal resolutions, and which two phases
to record must be specified. No planar tiling or physical spacing is inferred.
-/

namespace UniversalRelativityCert.Frontiers.RomanHexagonMidpointGrid

open UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid
open UniversalRelativityCert.FoundingObject.RealLeafDualityAndPrime2Link
open UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation
open UniversalRelativityCert.Frontiers.TrefoilTransverseDefectSobolevHexagonAndE6InE8

noncomputable section

/-- The grid lines in the coordinate based at a are the N-th roots times a.
An arc midpoint is displaced by half a step. -/
def Mid (N : ℕ) (a z : ℂ) : Prop := (z/a)^N = -1

def centre (M N : ℕ) (a b : ℂ) (p : ℂ × ℂ) :=
  Mid M a p.1 ∧ Mid N b p.2

def edge (N : ℕ) (p : ℂ × ℂ) := p.1^N = 1 ∧ p.2^N = -1

def knot (f : Flag) := trefoilMap (phase f)

private lemma nz (f : Flag) : phase f ≠ 0 := (quarter _).val_ne_zero _

private lemma coded_pow (m : ℤ) (N : ℕ) :
    (quarter m).val 3 ^ N = (quarter (m*N)).val 3 := by
  induction N with
  | zero => simp [quarter, realLeaf_zero]
  | succ N ih =>
    rw [pow_succ, ih, ← SolenoidHistory.mul_val]
    unfold quarter
    rw [← realLeaf_add]
    push_cast
    congr 2
    ring

/-- **Proved:** The full marked hexagon occupies unshifted arc midpoints exactly
at orders 6 modulo 12. Even refinements place the old centres on grid lines. -/
@[unconditional]
theorem midpoint_iff (N : ℕ) :
    (∀ f, Mid N 1 (phase f)) ↔ N % 12 = 6 := by
  constructor
  · intro h
    have he : (quarter 1).val 3 ^ N = (quarter 1).val 3 ^ 6 :=
      (show phase (1,false) ^ N = -1 by simpa [Mid] using h (1,false)).trans
        (six_phases.2.2 (1,false)).symm
    rw [coded_pow, coded_pow, quarter_level] at he
    norm_num at he
    omega
  · intro h f
    have e : N = 12 * (N/12) + 6 := by omega
    rw [Mid, div_one, e, pow_add, pow_mul, show 12 = 6 * 2 by decide, pow_mul,
      six_phases.2.2]
    norm_num

/-- **Proved:** On the trefoil the same midpoint test puts the square coordinate
on a grid line and the cube coordinate halfway along it. The rectangular 3 by 2 grid
instead has all six points at tile centres. -/
@[unconditional]
theorem edge_iff (N : ℕ) :
    ((∀ f, edge N (knot f)) ↔ N % 12 = 6) ∧
    (∀ f, centre 3 2 1 1 (knot f)) := by
  refine ⟨?_, ?_⟩
  · rw [← midpoint_iff]
    constructor
    · intro h f
      have e := h f
      have hr := trefoil_faithful_and_hexagon_section.1 (phase f) (nz f)
      rw [Mid, div_one, ← hr, div_pow]
      change (knot f).2 ^ N / (knot f).1 ^ N = -1
      rw [e.1, e.2, div_one]
    intro h f
    have he : phase f ^ N = -1 := by simpa [Mid] using h f
    unfold edge knot trefoilMap
    dsimp
    rw [← pow_mul, ← pow_mul, mul_comm 2 N, mul_comm 3 N, pow_mul, pow_mul, he]
    norm_num
  intro f
  simp only [centre, Mid, knot, trefoilMap, div_one, ← pow_mul]
  exact ⟨six_phases.2.2 f, six_phases.2.2 f⟩

/-- **Proved:** At any unshifted square tile centre the transverse defect raised
to the mesh order equals minus one. No such point can lie on the exact trefoil. -/
@[unconditional]
theorem transverse_obstruction (N : ℕ) (p : ℂ × ℂ) (hp : centre N N 1 1 p) :
    (toTauDelta p.1 p.2).1 ^ N = 1 ∧ (toTauDelta p.1 p.2).2 ^ N = -1 ∧
      p.1 ^ 3 ≠ p.2 ^ 2 := by
  simp only [centre, Mid, div_one] at hp
  have h (z : ℂ) (k : ℕ) : (z ^ k)^N = (z ^ N)^k := by
    rw [← pow_mul, mul_comm, pow_mul]
  simp only [toTauDelta, div_pow, h p.1 3, h p.2 2, hp.1, hp.2]
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro e
  have he := congrArg (fun z : ℂ ↦ z^N) e
  change (p.1 ^ 3)^N = (p.2 ^ 2)^N at he
  rw [h, h p.2, hp.1, hp.2] at he
  norm_num at he

open UniversalRelativityCert.Frontiers.FiveObserverShearDescentAndVonMangoldt
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
open UniversalRelativityCert.Frontiers.ArakiWoodsFactorialityAndPenroseTypeIII1

/-- The exponent action of the integral role-exchange matrix. -/
def exchange (p : ℂ × ℂ) := (p.2 / p.1, p.2)

/-- **Proved:** On additive lifts the paper's role exchange induces exactly this
multiplicative coordinate change. It is involutive on the torus, commutes with all
power maps, and carries the trefoil to the graph of cubing.
**Intuition:** The first new coordinate recovers the whole return. -/
@[unconditional]
theorem exchange_transport (x y : ℝ) (p : ℂ × ℂ) (hu : p.1 ≠ 0) (hv : p.2 ≠ 0)
    (N : ℕ) (f : Flag) :
    shearT.mulVec ![(x : ℂ), (y : ℂ)] = ![((y-x : ℝ) : ℂ), (y : ℂ)] ∧
    exchange ((realLeaf x).val 1, (realLeaf y).val 1) =
      ((realLeaf (y-x)).val 1, (realLeaf y).val 1) ∧
    exchange (exchange p) = p ∧
    exchange (p.1^N,p.2^N) = ((exchange p).1^N,(exchange p).2^N) ∧
    exchange (knot f) = (phase f, phase f ^ 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [shearT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [exchange, sub_eq_add_neg, realLeaf_add, realLeaf_neg, div_eq_mul_inv]
  · apply Prod.ext
    · change p.2 / (p.2 / p.1) = p.1
      field_simp
    · rfl
  · simp [exchange, div_pow]
  · exact Prod.ext (trefoil_faithful_and_hexagon_section.1 _ (nz f)) rfl

private lemma sheared (f : Flag) : exchange (knot f) = (phase f, phase f ^ 3) :=
  Prod.ext (trefoil_faithful_and_hexagon_section.1 _ (nz f)) rfl

/-- **Proved:** After the role exchange all six flags lie at tile centres precisely
for square meshes of order 6 modulo 12. They stay distinct at every such level.
**Intuition:** The marked six by six mesh is the first common resolution. -/
@[unconditional]
theorem sheared_centre_iff (N : ℕ) :
    ((∀ f, centre N N 1 1 (exchange (knot f))) ↔ N % 12 = 6) ∧
    Function.Injective (fun f ↦ exchange (knot f)) := by
  constructor
  · rw [← midpoint_iff]
    constructor
    · intro h f
      simpa only [sheared] using (show Mid N 1 (exchange (knot f)).1 from (h f).1)
    intro h f
    rw [sheared]
    refine ⟨h f, ?_⟩
    change Mid N 1 (phase f ^ 3)
    have he : phase f ^ N = -1 := by simpa [Mid] using h f
    rw [Mid, div_one, ← pow_mul, mul_comm 3 N, pow_mul, he]
    norm_num
  intro f g he
  change exchange (knot f) = exchange (knot g) at he
  rw [sheared, sheared] at he
  exact six_phases.1 (congrArg Prod.fst he)

/-- **Proved:** Even a translated square mesh carrying the six sheared marks
must have order divisible by six. The mesh origin need not be fixed in this bound. -/
@[unconditional]
theorem origin_free_bound (N : ℕ) (a b : ℂ) (ha : a ≠ 0)
    (h : ∀ f, centre N N a b (exchange (knot f))) : 6 ∣ N := by
  have e (f : Flag) : phase f ^ N = -(a ^ N) := by
    have hh := (h f).1
    rw [sheared, Mid, div_pow, div_eq_iff (pow_ne_zero N ha), neg_one_mul] at hh
    exact hh
  have he : (quarter 1).val 3 ^ N = (quarter 3).val 3 ^ N :=
    (e (1,false)).trans (e (0,true)).symm
  rw [coded_pow, coded_pow, quarter_level] at he
  norm_num at he
  omega

/-- Squared length of the second basis vector after the role exchange when
the two original unit vectors have inner product c. -/
def sideSq (c : ℝ) :=
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![1,c;c,1]
  let T : Matrix (Fin 2) (Fin 2) ℝ := !![-1,1;0,1]
  (T.transpose * G * T) 1 1

/-- **Proved:** The two sheared sides have squared lengths 1 and 2+2c. Golden
side ratio requires precisely the 72 degree inner product. Square input fails.
**Intuition:** This relative metric test distinguishes edge lengths from singular values. -/
@[unconditional]
theorem golden_side_test (c : ℝ) :
    sideSq c = 2+2*c ∧ (sideSq c = phi^2 ↔ c = Real.cos (2*Real.pi/5)) ∧
    sideSq 0 = 2 ∧ sideSq 0 ≠ phi^2 := by
  have side (a : ℝ) : sideSq a = 2+2*a := by
    simp [sideSq, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have he : Real.cos (2*Real.pi/5) = (phi-1)/2 := by
    rw [show 2*Real.pi/5 = 2*(Real.pi/5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five, phi]
    nlinarith
  rw [side, side, he, phi_sq]
  refine ⟨rfl, by constructor <;> intro <;> linarith, by norm_num, ?_⟩
  unfold phi
  intro e
  nlinarith

/-- **Proved:** Among positive one-turn cover levels at least two, the fifth is
the only one for which two unit sides 1 and the turn give golden length after exchange.
**Intuition:** This test selects a metric among a family of possible metrics.
The midpoint incidence alone does not impose that metric. -/
@[unconditional]
theorem fifth_return_iff (d : ℕ+) (hd : 2 ≤ (d : ℕ)) :
    let z := (realLeaf 1).val d
    ‖z‖ = 1 ∧ ‖(-1 : ℂ)‖ = 1 ∧ (‖1 + z‖ = phi ↔ (d : ℕ) = 5) := by
  intro z
  have hu : ‖z‖ = 1 := (realLeaf 1).norm_eq d
  refine ⟨hu, by simp, ?_⟩
  have he : ‖1 + z‖ ^ 2 = sideSq z.re := by
    have hz := Complex.sq_norm z
    rw [hu, Complex.normSq_apply] at hz
    rw [(golden_side_test _).1, Complex.sq_norm, Complex.normSq_apply]
    simp
    nlinarith
  have hp : 0 < phi := by unfold phi; positivity
  have hs : ‖1 + z‖ = phi ↔ sideSq z.re = phi^2 := by
    rw [← he]
    constructor
    · intro h; rw [h]
    intro h
    nlinarith [norm_nonneg (1+z)]
  have hcos : z.re = Real.cos (2 * Real.pi / (d : ℝ)) := by
    change (Complex.exp (↑(2 * Real.pi * 1 / (d:ℝ)) * Complex.I)).re = _
    rw [Complex.exp_ofReal_mul_I_re, mul_one]
  rw [hs, (golden_side_test _).2.1, hcos]
  have hpos : 0 < (d : ℝ) := by positivity
  constructor
  · intro h
    have h2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    have hpi := Real.pi_pos
    have hi := Real.injOn_cos (x₁ := 2 * Real.pi / (d:ℝ)) (x₂ := 2 * Real.pi / 5)
      ⟨by positivity, (div_le_iff₀ hpos).mpr (by nlinarith)⟩
      ⟨by positivity, by linarith⟩ h
    field_simp at hi
    exact_mod_cast hi.symm
  intro h
  simp [h]

/-- Shearing orthonormal coordinates with real parameter k. -/
def squareSide (k : ℝ) := Real.sqrt (k^2+1)

/-- **Proved:** A literal golden side from a square requires shear squared equal to
phi. No integer shear has this property.
**Intuition:** A change of the grid lattice and a change of basis on it differ. -/
@[unconditional]
theorem square_shear_test (k : ℝ) :
    (squareSide k = phi ↔ k^2 = phi) ∧ (∀ m : ℤ, squareSide m ≠ phi) := by
  have hp : 0 < phi := by unfold phi; positivity
  have h (x : ℝ) : squareSide x = phi ↔ x^2 = phi := by
    rw [squareSide, Real.sqrt_eq_iff_mul_self_eq (by positivity) hp.le, ← sq, phi_sq]
    constructor <;> intro <;> linarith
  refine ⟨h k, ?_⟩
  intro m hm
  have he := (h m).mp hm
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : (1:ℝ) < (m:ℝ)^2 := by
    rw [he, phi]
    nlinarith [Real.sqrt_nonneg 5]
  have h2 : (m:ℝ)^2 < 2 := by
    rw [he, phi]
    nlinarith
  have hi : (1:ℤ) < m^2 := by exact_mod_cast h1
  have hj : m^2 < (2:ℤ) := by exact_mod_cast h2
  omega

/-- The six actual positions of the marked itinerary, indexed in time order. -/
def stops : Fin 6 → Flag :=
  ![(1,false), (0,true), (2,false), (2,true), (0,false), (1,true)]

def mid6 (j : Fin 6) := (quarter (2 * (j.val : ℤ) + 1)).val 3

/-- **Proved:** In tile indices the six stops are (i,3i+1) modulo six. The walk
spans two rows and visits six centres. It does not occupy all 36 sites. -/
@[unconditional]
theorem centre_walk (i : Fin 6) :
    exchange (knot (stops i)) = (mid6 i, mid6 (3*i+1)) ∧
    (3*i+1 = 1 ∨ 3*i+1 = 4) ∧
    (∀ j : Fin 6, exchange (knot (stops j)) ≠ (mid6 i, mid6 0)) := by
  have hw (j : Fin 6) : exchange (knot (stops j)) = (mid6 j, mid6 (3*j+1)) := by
    rw [sheared, phase, coded_pow, mid6, mid6, Prod.mk.injEq, quarter_level, quarter_level]
    revert j
    decide
  refine ⟨hw i, ?_, ?_⟩
  · revert i
    decide
  intro j he
  have he' := congrArg Prod.snd ((hw j).symm.trans he)
  change mid6 (3*j+1) = mid6 0 at he'
  have hne : ∀ k : Fin 6, mid6 (3*k+1) ≠ mid6 0 := by
    simp only [mid6, ne_eq, quarter_level]
    decide
  exact hne j he'

/-- A transverse coordinate computed by undoing the role exchange and using the
existing trefoil defect, with no assigned row labels. -/
def defect (i j : Fin 6) :=
  let p := exchange (mid6 i, mid6 j)
  (toTauDelta p.1 p.2).2

def lane (i j : Fin 6) := j - (3*i+1)

def transverse (k : Fin 6) := (quarter (2 * (k.val : ℤ))).val 3

private lemma mid_ne (i : Fin 6) : mid6 i ≠ 0 := (quarter _).val_ne_zero _

private lemma transverse_inj : Function.Injective transverse := by
  have h : ∀ i j, transverse i = transverse j → i = j := by
    simp only [transverse, quarter_level]
    decide
  exact fun _ _ ↦ h _ _

/-- **Proved:** The original transverse defect on every sheared tile centre is the
sixth root labelled by j−3i−1. The defect is one exactly on the marked itinerary.
**Intuition:** The thirty additional centres carry five other displacements. -/
@[unconditional]
theorem defect_index (i j : Fin 6) :
    defect i j = transverse (lane i j) ∧ (defect i j = 1 ↔ j = 3*i+1) := by
  have hd : defect i j = mid6 j / (mid6 i)^3 := by
    have hi := mid_ne i
    have hj := mid_ne j
    change (mid6 j / mid6 i)^3 / mid6 j ^ 2 = _
    field_simp
  have add (a b : ℤ) : (quarter a).val 3 * (quarter b).val 3 = (quarter (a+b)).val 3 := by
    rw [← SolenoidHistory.mul_val]
    unfold quarter
    rw [← realLeaf_add]
    push_cast
    congr 2
    ring
  have h : defect i j = transverse (lane i j) := by
    rw [hd, div_eq_iff (pow_ne_zero 3 (mid_ne i))]
    simp only [mid6, transverse, coded_pow, add, quarter_level]
    clear hd
    revert i j
    decide
  have ht : transverse 0 = 1 := by simp [transverse, quarter, realLeaf_zero]
  refine ⟨h, ?_⟩
  rw [h, ← ht, transverse_inj.eq_iff, lane, sub_eq_zero]

/-- **Proved:** All 36 tile centres are distinct. Changing from row to measured
defect index is a bijection. Each fixed defect has exactly one centre per column. -/
@[unconditional]
theorem all_centres :
    Function.Injective (fun p : Fin 6 × Fin 6 ↦ (mid6 p.1, mid6 p.2)) ∧
    Function.Bijective (fun p : Fin 6 × Fin 6 ↦ (p.1, lane p.1 p.2)) ∧
    (∀ i k : Fin 6, ∃! j, defect i j = transverse k) ∧
    (∀ i j : Fin 6, centre 6 6 1 1 (mid6 i, mid6 j)) := by
  have hi : Function.Injective mid6 := by
    have h : ∀ i j, mid6 i = mid6 j → i = j := by
      simp only [mid6, quarter_level]
      decide
    exact fun _ _ ↦ h _ _
  have hm (i : Fin 6) : Mid 6 1 (mid6 i) := by
    have he := congrArg Prod.fst (centre_walk i).1
    rw [sheared] at he
    change phase (stops i) = mid6 i at he
    rw [← he]
    exact (midpoint_iff 6).mpr rfl _
  refine ⟨?_, ?_, ?_, fun i j ↦ ⟨hm i, hm j⟩⟩
  · intro a b e
    exact Prod.ext (hi (congrArg Prod.fst e)) (hi (congrArg Prod.snd e))
  · let e : (Fin 6 × Fin 6) ≃ (Fin 6 × Fin 6) :=
      { toFun := fun p ↦ (p.1, lane p.1 p.2)
        invFun := fun p ↦ (p.1, p.2+(3*p.1+1))
        left_inv := by intro p; simp [lane]
        right_inv := by intro p; simp [lane] }
    exact e.bijective
  intro i k
  simp only [(defect_index i _).1, transverse_inj.eq_iff, lane, sub_eq_iff_eq_add]
  exact existsUnique_eq

/-- **Proved:** The midpoint condition alone admits every odd integral shear index
in the nonnegative family. At index three the first coordinate differs from the
recovered phase for every flag, despite identical centre membership.
**Intuition:** The anchor exchange needs more than incidence. -/
@[unconditional]
theorem shear_control (k : ℕ) (f : Flag) :
    let p := knot f
    (centre 6 6 1 1 (p.2^k / p.1,p.2) ↔ Odd k) ∧ p.2^3 / p.1 ≠ phase f := by
  intro p
  have h := (edge_iff 6).1.mpr rfl f
  change p.1 ^ 6 = 1 ∧ p.2 ^ 6 = -1 at h
  constructor
  · simp only [centre, Mid, div_one, div_pow, h.1, h.2, and_true]
    rw [← pow_mul, mul_comm k, pow_mul, h.2]
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_one_pow]
      norm_num [Nat.not_odd_iff_even.mpr he]
    · rw [ho.neg_one_pow]
      simp [ho]
  intro e
  have he : (phase f ^ 3)^3 = phase f * phase f ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 (nz f))).mp e
  have hh : (phase f ^ 3)^3 = phase f ^ 6 * (phase f * phase f ^ 2) := by ring
  rw [hh, six_phases.2.2, neg_one_mul] at he
  exact (mul_ne_zero (nz f) (pow_ne_zero 2 (nz f))) (neg_eq_self.mp he)

end

end UniversalRelativityCert.Frontiers.RomanHexagonMidpointGrid
