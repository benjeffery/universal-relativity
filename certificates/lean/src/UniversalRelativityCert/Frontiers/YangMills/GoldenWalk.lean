import UniversalRelativityCert.Frontiers.PenroseFixedCutWalk
import UniversalRelativityCert.Frontiers.YangMills.TransportDefect

/-!
# The parity of the fixed-cut walk as a column connection

**Proved:** Every eight consecutive integer observations of a regular cut
include both parities. The corresponding honeycomb bound is uniform in the cut.
**Intuition:** A face sees a change of class, even when an entire class is missed.

**Scope:** Integral regular shifts, centred mirror, unit ticks, fixed graph.
**Verification status:** Reading the parity as a vertical sign is a choice.
No continuum dynamics or smoothness of the founder is assumed.
-/
namespace UniversalRelativityCert.Frontiers.YangMills.GoldenWalk
open UniversalRelativityCert.Frontiers.PenroseFixedCutWalk
open UniversalRelativityCert.Frontiers.PenroseWallClearance
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor (phi)
open UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy (FieldSpace)
open UniversalRelativityCert.Frontiers.YangMills.TransportDefect (covered form uniform)

noncomputable section

def signAt (h : Lift) (i : ℤ) := decide (total (tile h i) % 2 = 1)

/-- **Proved:** The first eight translates of any phase come within a tenth
of any target modulo one.
**Intuition:** The largest circular spacing is less than a fifth. -/
@[unconditional]
theorem eight (i : ℤ) (z : ℝ) :
    ∃ j : ℕ, j ≤ 7 ∧ ∃ n : ℤ, |(phi-1)*((i:ℝ)+j)-n-z| < 1/10 := by
  have hg : 1618/1000 < phi ∧ phi < 1619/1000 := by
    unfold phi
    constructor <;> nlinarith [Real.sqrt_nonneg 5,
      show (Real.sqrt 5)^2 = 5 from Real.sq_sqrt (by norm_num)]
  let t := (phi-1)*i-z
  let m := ⌊t⌋
  let r := t-m
  have lo : 0 ≤ r := sub_nonneg.mpr (Int.floor_le t)
  have hi : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  suffices ∃ j : ℕ, j ≤ 7 ∧ ∃ k : ℤ, |r+(phi-1)*j-k| < 1/10 by
    obtain ⟨j,hj,k,hk⟩ := this
    refine ⟨j,hj,m+k,?_⟩
    rw [show (phi-1)*((i:ℝ)+j)-((m+k:ℤ):ℝ)-z = r+(phi-1)*j-k by
      simp only [r,t,Int.cast_add]; ring]
    exact hk
  rcases lt_or_ge r (8/100) with h₀|h₀
  · exact ⟨0,by decide,0,by norm_num; rw [abs_lt]; constructor <;> linarith⟩
  rcases lt_or_ge r (22/100) with h₁|h₁
  · exact ⟨3,by decide,2,by rw [abs_lt]; norm_num; constructor <;> linarith⟩
  rcases lt_or_ge r (34/100) with h₂|h₂
  · exact ⟨6,by decide,4,by rw [abs_lt]; norm_num; constructor <;> linarith⟩
  rcases lt_or_ge r (46/100) with h₃|h₃
  · exact ⟨1,by decide,1,by rw [abs_lt]; norm_num; constructor <;> linarith⟩
  rcases lt_or_ge r (60/100) with h₄|h₄
  · exact ⟨4,by decide,3,by rw [abs_lt]; norm_num; constructor <;> linarith⟩
  rcases lt_or_ge r (72/100) with h₅|h₅
  · exact ⟨7,by decide,5,by rw [abs_lt]; norm_num; constructor <;> linarith⟩
  rcases lt_or_ge r (84/100) with h₆|h₆
  · exact ⟨2,by decide,2,by rw [abs_lt]; norm_num; constructor <;> linarith⟩
  exact ⟨5,by decide,4,by rw [abs_lt]; norm_num; constructor <;> linarith⟩

private theorem read_tick (h : Lift) (i : ℤ) (n : ℤ) :
    let c := total h % 5
    total (tile h i) = c - floors ((c:ℝ)/5) ((phi-1)*i-n) := by
  intro c
  let p := (c:ℝ)/5
  have hp : ⌊p⌋ = 0 := by
    have hc : 0 ≤ (c:ℝ) ∧ (c:ℝ) < 5 := by
      exact_mod_cast (show 0 ≤ c ∧ c < 5 by unfold c; omega)
    apply Int.floor_eq_zero_iff.mpr
    unfold p
    constructor <;> linarith
  rw [tile_total]
  change c - floors p i - floors p ((phi-1)*i) = c - floors p ((phi-1)*i-n)
  unfold floors
  rw [Int.floor_sub_intCast, Int.floor_add_intCast,hp,
    show p - ((phi-1)*i-n) = p - (phi-1)*i+n by ring,
    show p + ((phi-1)*i-n) = p + (phi-1)*i-n by ring,
    Int.floor_add_intCast,Int.floor_sub_intCast]
  omega

private theorem centre_test {p t : ℝ} (hp : 1/5 ≤ p ∧ p ≤ 4/5) (ht : |t| < 1/10) :
    floors p t = 0 := by
  rw [abs_lt] at ht
  have h₁ : ⌊p-t⌋ = 0 := Int.floor_eq_zero_iff.mpr (by constructor <;> linarith)
  have h₂ : ⌊p+t⌋ = 0 := Int.floor_eq_zero_iff.mpr (by constructor <;> linarith)
  rw [floors,h₁,h₂,add_zero]

private theorem opposite_test {p t : ℝ} (hp : 1/5 ≤ p ∧ p ≤ 4/5)
    (hs : p ≤ 2/5 ∨ 3/5 ≤ p) (ht : |t-1/2| < 1/10) :
    floors p t = -1 ∨ floors p t = 1 := by
  rw [abs_lt] at ht
  have test (l r : ℤ) (h : (l:ℝ) ≤ p-t ∧ p-t < l+1 ∧ (r:ℝ) ≤ p+t ∧ p+t < r+1) :
      floors p t = l+r := by
    rw [floors,Int.floor_eq_iff.mpr ⟨h.1,h.2.1⟩,Int.floor_eq_iff.mpr h.2.2]
  rcases hs with h|h
  · left
    exact test (-1) 0 (by norm_num; repeat' first | linarith | constructor!)
  · right
    exact test 0 1 (by norm_num; repeat' first | linarith | constructor!)

/-- **Proved:** Every run of eight sampled classes contains a change of parity.
**Intuition:** The regions near zero and half a turn give opposite observations. -/
@[unconditional]
theorem changes {h : Lift} (hh : regular h) : covered (signAt h) 7 := by
  intro i
  by_contra! hn
  have same (j : ℕ) (hj : j ≤ 7) : signAt h (i+j) = signAt h i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,← add_assoc,← hn j (by omega),ih (by omega)]
  obtain ⟨j,hj,n,hn'⟩ := eight i 0
  obtain ⟨k,hk,m,hm⟩ := eight i (1/2)
  rw [sub_zero] at hn'
  let c := total h % 5
  have hd := (shift_iff _).mp hh
  have hc : 1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 4 := by
    exact_mod_cast (show 1 ≤ c ∧ c ≤ 4 by unfold c; omega)
  have hp : 1/5 ≤ (c:ℝ)/5 ∧ (c:ℝ)/5 ≤ 4/5 := by constructor <;> linarith
  have hs : (c:ℝ)/5 ≤ 2/5 ∨ 3/5 ≤ (c:ℝ)/5 := by
    rcases (show c ≤ 2 ∨ 3 ≤ c by omega) with e|e
    · left
      exact div_le_div_of_nonneg_right (by exact_mod_cast e) (by norm_num)
    · right
      exact div_le_div_of_nonneg_right (by exact_mod_cast e) (by norm_num)
  have e := (same j hj).trans (same k hk).symm
  unfold signAt at e
  rw [read_tick h _ n, read_tick h (i+k) m] at e
  simp only [Int.cast_add,Int.cast_natCast] at e
  rw [centre_test hp hn'] at e
  rcases opposite_test hp hs hm with ht|ht <;> rw [ht] at e <;> simp at e <;> omega

/-- **Proved:** The parity connection has a common lower bound for every regular
integral cut, on the whole infinite graph.
**Intuition:** A finite return estimate controls a spatially varying connection. -/
@[unconditional]
theorem walk_gap {h : Lift} (hh : regular h) (u v : FieldSpace) :
    ‖u‖^2 + ‖v‖^2 ≤ 2060 * form (signAt h) u v := by
  have e := uniform (changes hh) u v
  norm_num at e
  exact e


section Relative
open UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation
  (Flag quarter flip changeLine phase_transport phase_poly)
open UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid
open UniversalRelativityCert.FoundingObject.RealLeafDualityAndPrime2Link

local notation "P" => UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation.phase

def turn : ℂ := tauSol.val 3

def neighbour (b : Bool) : ℂ :=
  let f : Flag := (1,false)
  if b then P (changeLine f) / P f else P (flip f) / P f

private theorem poly : turn ^ 2 - turn + 1 = 0 := phase_poly

private theorem conjugate : star turn = 1-turn := by
  have hu : ‖turn‖ = 1 := tauSol.norm_eq 3
  apply mul_left_cancel₀ (show turn ≠ 0 from tauSol.val_ne_zero 3)
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
  push_cast
  linear_combination poly

/-- **Proved:** At the flag of code one, the line and end changes have
inverse relative phases. They give the two adjacent vertices.
**Intuition:** The observer reads a relative location using the two Roman moves. -/
@[unconditional]
theorem neighbours : neighbour false = 1-turn ∧ neighbour true = turn := by
  let f : Flag := (1,false)
  have hx : P f = (quarter 1).val 3 := rfl
  have hn : P f ≠ 0 := (quarter 1).val_ne_zero 3
  have hsq : P f ^ 2 = turn := by
    rw [hx,pow_two,← SolenoidHistory.mul_val]
    unfold turn quarter
    rw [← realLeaf_add,tauSol_eq_realLeaf_half]
    norm_num
  have he : (realLeaf 1).val 3 = turn ^ 2 := by
    unfold turn
    rw [pow_two,← SolenoidHistory.mul_val,tauSol_eq_realLeaf_half,← realLeaf_add]
    norm_num
  change P (flip f) / P f = 1-turn ∧ P (changeLine f) / P f = turn
  rw [(phase_transport f).1,(phase_transport f).2.1,he,div_eq_iff hn,div_eq_iff hn]
  constructor
  · apply mul_right_cancel₀ hn
    rw [inv_mul_cancel₀ hn,mul_assoc,← pow_two,hsq]
    linear_combination poly
  · apply mul_right_cancel₀ hn
    rw [mul_assoc,inv_mul_cancel₀ hn,mul_one,mul_assoc,← pow_two,hsq,pow_two]

def overlap (r : ℂ) : ℂ := (1+r)/2

/-- **Proved:** The six phase ratios multiply to one. The product of the
six consecutive line overlaps in cyclic order is negative.
**Intuition:** Intermediate projections can retain a sign beyond endpoint transport. -/
@[unconditional]
theorem circuit : turn ^ 6 = 1 ∧ overlap turn ^ 6 = -27/64 := by
  have h : turn ^ 3 = -1 := by linear_combination (turn+1)*poly
  have e : overlap turn ^ 2 = 3/4*turn := by unfold overlap; linear_combination poly/4
  rw [show 6 = 2*3 from rfl,pow_mul,pow_mul,e,mul_pow,← pow_mul,mul_comm 2 3,pow_mul,h]
  norm_num

def faceProduct (b c : Bool) :=
  let a := overlap (neighbour c)
  let t := overlap (-neighbour c)
  a * star t * (a * star a) * (overlap (-neighbour b) * star (overlap (neighbour b)))

private theorem links (b : Bool) :
    let a := overlap (neighbour b)
    let t := overlap (-neighbour b)
    a * star a = 3/4 ∧ t * star t = 1/4 ∧
    a * star t = (if b then 1 else -1)*(2*turn-1)/4 ∧
    t * star a = -(a * star t) := by
  cases b <;> simp only [neighbours.1,neighbours.2,overlap,star_div₀,star_add,star_sub,
    star_neg,star_one,star_ofNat,conjugate,Bool.false_eq_true,↓reduceIte]
  all_goals
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination -poly/4
    · linear_combination -poly/4
    · linear_combination poly/4
    · linear_combination poly/2

/-- **Proved:** The actual six overlaps from the two neighbouring columns
give a negative product exactly when their Roman moves differ.
**Intuition:** The two vertex projections on each shared edge stay fixed. -/
@[unconditional]
theorem shared_face (b c : Bool) :
    faceProduct b c = if b = c then 9/64 else -9/64 := by
  unfold faceProduct
  dsimp only
  rw [(links c).1,(links c).2.2.1,(links b).2.2.2,(links b).2.2.1]
  cases b <;> cases c <;> simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
  all_goals first | linear_combination -3*poly/16 | linear_combination 3*poly/16

/-- **Proved:** For every regular cut one of each seven consecutive face
products of Roman overlaps is exactly minus nine sixty-fourths.
**Intuition:** The phase of the loop detects the change between two adjacent columns. -/
@[unconditional]
theorem walk_product {h : Lift} (hh : regular h) (i : ℤ) :
    ∃ m : ℕ, m < 7 ∧ faceProduct (signAt h (i+m)) (signAt h (i+m+1)) = -9/64 := by
  obtain ⟨m,hm,he⟩ := changes hh i
  exact ⟨m,hm,by rw [shared_face, ite_eq_right he]⟩

end Relative

end
end UniversalRelativityCert.Frontiers.YangMills.GoldenWalk
