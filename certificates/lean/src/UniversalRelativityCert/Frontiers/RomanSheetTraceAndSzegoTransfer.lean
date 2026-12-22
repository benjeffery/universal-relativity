import UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation
import UniversalRelativityCert.Frontiers.RomanEdgeRefinementAndClosedTransport
import UniversalRelativityCert.Physics.NObserverCauchyBlaschkeCovolume
import UniversalRelativityCert.Frontiers.YangMills.GrowingRankAllPlacesMirrorCovolumeGap

/-!
# Reading the winding of the Roman incidences

**Proved:** An ordered pole trace reads the relative phase of two histories. On the orbit
of three double legs this gives every character needed to distinguish the finite sheets.
**Intuition:** A return invisible on the incidence hexagon can still move the observer.

**Scope:** Nonpolar histories, the finite cyclic orbit and the paper's Pauli frame.
**Verification status:** The equatorial readout, normal orientation and radial scaling
are comparison inputs. No smoothness of the founder or physical transfer law is used.
-/

namespace UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer

open Matrix
open UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation
open UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1
open UniversalRelativityCert.FoundingObject.RecursiveCoversAndSolenoid
open UniversalRelativityCert.FoundingObject.RealLeafDualityAndPrime2Link
open UniversalRelativityCert.Physics.NObserverCauchyBlaschkeCovolume

noncomputable section

def equator (z : ℂ) : Fin 3 → ℝ := ![z.re, z.im, 0]
def normal : Fin 3 → ℝ := ![0, 0, 1]

/-- Read two marked phases with the same normal. -/
def ordered (x y : ℂ) : ℂ :=
  trace (poleProj normal * poleProj (equator x) * poleProj (equator y))

private lemma unit_mul {x : ℂ} (hx : ‖x‖ = 1) : x * star x = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]
  norm_num

/-- **Proved:** The three actual projections recover the relative phase. The two-point
kernel keeps only its real part.
**Intuition:** Swapping two observations reverses the orientation of the measurement. -/
@[unconditional]
theorem trace_readout (x y : ℂ) :
    (‖x‖ = 1 → IsUnitAxis (equator x)) ∧ IsUnitAxis normal ∧
    4 * ordered x y - 1 = y * star x ∧
    ordered y x = star (ordered x y) ∧
    trace (poleProj (equator x) * poleProj (equator y)) =
      ((1 + (y * star x).re : ℝ) / 2 : ℂ) := by
  have h (a b : ℂ) : 4 * ordered a b - 1 = b * star a := by
    simp [ordered, poleProj, pauliRefl, equator, normal, trace, Matrix.mul_apply,
      Fin.sum_univ_two]
    apply Complex.ext <;> simp <;> ring
  refine ⟨?_, ?_, h x y, ?_, ?_⟩
  · intro hx
    have he := Complex.sq_norm x
    rw [hx, Complex.normSq_apply] at he
    simp [IsUnitAxis, dot3, equator, Fin.sum_univ_succ]
    nlinarith
  · norm_num [IsUnitAxis, dot3, normal, Fin.sum_univ_succ]
  · have h' := congrArg star (h x y)
    simp only [star_sub, star_mul, star_star, star_one, star_ofNat] at h'
    linear_combination (h y x - h') / 4
  · rw [trace_poleProj_mul]
    simp [dot3, equator, Fin.sum_univ_succ]
    ring

/-- A circuit lasts three double legs. -/
def root (n : ℕ+) : ℂ := (realLeaf 3).val (3*n)
def read (n : ℕ+) (q : State) (k : ℕ) :=
  4 * ordered (q.2.val (3*n)) ((visit^[3*k] q).2.val (3*n)) - 1

private lemma visit_phase (n : ℕ+) (q : State) (k : ℕ) :
    (visit^[3*k] q).2.val (3*n) = root n ^ k * q.2.val (3*n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
    have hh : realLeaf 1 * (realLeaf 1 * realLeaf 1) = realLeaf 3 := by
      rw [← realLeaf_add, ← realLeaf_add]
      norm_num
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, double_leg]
    rw [← mul_assoc (realLeaf 1) (realLeaf 1), ← mul_assoc, mul_assoc _ _ (realLeaf 1), hh,
      SolenoidHistory.mul_val, ih, pow_succ', mul_assoc]
    rfl

/-- **Proved:** Every starting history gives the same primitive character. Reading at
a divisor level is raising the finer readout to the covering degree.
**Intuition:** No absolute phase or choice of sheet enters the recovered winding. -/
@[unconditional]
theorem native_character (n : ℕ+) (q : State) (k : ℕ) :
    IsPrimitiveRoot (root n) (n : ℕ) ∧ ‖root n‖ = 1 ∧
    read n q k = root n ^ k ∧
    (read n q k = 1 ↔ (n : ℕ) ∣ k) ∧
    ∀ m : ℕ+, read (n*m) q k ^ (m : ℕ) = read n q k := by
  have test (l : ℕ) : root n ^ l = 1 ↔ (n : ℕ) ∣ l := by
    rw [← fibre_period n q l, visit_phase, mul_left_eq_self₀,
      or_iff_left (q.2.val_ne_zero _)]
  have obs (j : ℕ+) : read j q k = root j ^ k := by
    unfold read
    rw [(trace_readout _ _).2.2.1, visit_phase, mul_assoc, unit_mul (q.2.norm_eq _), mul_one]
  refine ⟨⟨(test _).2 dvd_rfl, fun l ↦ (test l).1⟩, (realLeaf 3).norm_eq _,
    obs n, by rw [obs, test], ?_⟩
  intro m
  rw [obs, obs, ← pow_mul, mul_comm k, pow_mul]
  unfold root
  rw [← mul_assoc, (realLeaf 3).compat]

/-- Repeated products of the measured complex readout. -/
def modes (n : ℕ+) (q : State) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ read n q i.val ^ j.val

private lemma obs (n : ℕ+) (q : State) (k : ℕ) :
    read n q k = root n ^ k := (native_character n q k).2.2.1

private lemma unit_obs (n : ℕ+) (q : State) (k : ℕ) :
    ‖read n q k‖ = 1 := by
  rw [obs, norm_pow, (native_character n q k).2.1, one_pow]

private lemma inj_obs (n : ℕ+) (q : State) :
    Function.Injective (fun i : Fin n ↦ read n q i.val) := by
  intro i j h
  simp only [obs] at h
  exact Fin.ext ((native_character n q 0).1.pow_inj i.isLt j.isLt h)

private lemma root_pair (n : ℕ+) (q : State) (i j : Fin n) :
    (read n q i.val * star (read n q j.val)) ^ (n : ℕ) = 1 := by
  have h (a : ℕ) : read n q a ^ (n : ℕ) = 1 := by
    rw [obs, ← pow_mul, mul_comm a, pow_mul, (native_character n q 0).1.pow_eq_one, one_pow]
  rw [mul_pow, ← star_pow, h, h, star_one, one_mul]

private lemma modes_symm (n : ℕ+) (q : State) (i j : Fin n) :
    modes n q i j = modes n q j i := by
  simp only [modes, obs, ← pow_mul, mul_comm i.val j.val]

/-- **Proved:** The character columns are orthogonal with squared norm n. The complete
sum separates all sheets, even when the underlying level-three flag is unchanged.
**Intuition:** One measured character and all its products suffice for reconstruction. -/
@[unconditional]
theorem sheet_orthogonality (n : ℕ+) (q : State) :
    (modes n q)ᴴ * modes n q = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  rw [Matrix.mul_apply]
  have step (l : Fin n) :
      (modes n q)ᴴ i l * modes n q l j =
        (read n q j.val * star (read n q i.val)) ^ l.val := by
    rw [Matrix.conjTranspose_apply, modes_symm n q l i, modes_symm n q l j]
    simp only [modes, mul_pow, star_pow, mul_comm]
  simp_rw [step]
  by_cases hij : i = j
  · subst j
    rw [unit_mul (unit_obs _ _ _)]
    simp
  · have hne : read n q j.val * star (read n q i.val) ≠ 1 := by
      intro h
      apply hij
      apply inj_obs n q
      change read n q i.val = read n q j.val
      apply mul_right_cancel₀ (show star (read n q i.val) ≠ 0 from
        star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [unit_obs]; norm_num)))
      rw [h, unit_mul (unit_obs _ _ _)]
    rw [Fin.sum_univ_eq_sum_range (fun l ↦
      (read n q j.val * star (read n q i.val)) ^ l), geom_sum_eq hne, root_pair n q j i]
    simp [hij]

/-- Interior observers obtained from the winding by one common radial contraction. -/
def observers (n : ℕ+) (q : State) (r : ℝ) (i : Fin n) : ℂ := r * read n q i.val

private lemma radius (n : ℕ+) (q : State) {r : ℝ} (hr : 0 ≤ r) (i : Fin n) :
    ‖observers n q r i‖ = r := by
  rw [observers, norm_mul, unit_obs, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- **Proved:** The normalised Szegő determinant is positive at every finite rank for
positive radius below one. Replacing the readout by its real part forces collisions at
all ranks above two.
**Intuition:** The order of the projections matters for the growing observer family. -/
@[unconditional]
theorem determinant_contrast (n : ℕ+) (q : State) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    0 < (szegoNormMatrix (observers n q r)).det.re ∧
    (2 < (n : ℕ) →
      (szegoNormMatrix (fun i : Fin n ↦ ((observers n q r i).re : ℂ))).det = 0) := by
  have ha (i : Fin n) : ‖observers n q r i‖ < 1 := by rw [radius n q hr.le]; exact hu
  constructor
  · apply ((det_szego_pos_and_dup_zero _ ha).1 _).2
    intro i j he
    exact inj_obs n q (mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) he)
  intro hn
  have hb (i : Fin n) : ‖((observers n q r i).re : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (ha i)
  apply ((det_szego_pos_and_dup_zero _ hb).2 _).2
  let i : Fin n := ⟨1, by omega⟩
  let j : Fin n := ⟨(n : ℕ) - 1, by omega⟩
  refine ⟨i, j, fun e ↦ by have := congrArg Fin.val e; dsimp [i, j] at this; omega, ?_⟩
  have hc : read n q j.val = star (read n q i.val) := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mp (show ‖read n q i.val‖ ≠ 0 by
      rw [unit_obs]; norm_num))
    rw [unit_mul (unit_obs _ _ _), obs, obs, ← pow_add,
      show i.val + j.val = (n : ℕ) by dsimp [i, j]; omega, (native_character n q 0).1.pow_eq_one]
  simp [observers, hc]

/-- Common scalar in the finite Fourier decomposition. -/
def factor (n : ℕ+) (r : ℝ) : ℝ := (1 - r^2) / (1 - (r^2) ^ (n : ℕ))

def weights (n : ℕ+) (r : ℝ) (j : Fin n) : ℂ := (factor n r : ℂ) * (r^2 : ℂ)^j.val

private lemma r_sq {r : ℝ} (hr : 0 < r) (hu : r < 1) : r^2 < 1 := by nlinarith

private lemma fac_pos (n : ℕ+) {r : ℝ} (hr : 0 < r) (hu : r < 1) : 0 < factor n r :=
  div_pos (sub_pos.mpr (r_sq hr hu))
    (sub_pos.mpr (pow_lt_one₀ (sq_nonneg _) (r_sq hr hu) n.ne_zero))

/-- **Proved:** The native normalised Szegő matrix is the exact finite Fourier sum with
a geometric weight on modes. The denominator accounts for all repeated powers.
**Intuition:** Taking powers before identifying sheets retains the aliased tail. -/
@[unconditional]
theorem szego_expansion (n : ℕ+) (q : State) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    szegoNormMatrix (observers n q r) =
      modes n q * diagonal (weights n r) * (modes n q)ᴴ := by
  ext i j
  let z := read n q i.val * star (read n q j.val)
  have hz : z ^ (n : ℕ) = 1 := root_pair n q i j
  have hz1 : ‖z‖ = 1 := by simp [z, unit_obs]
  have hne : (r : ℂ)^2 * z ≠ 1 := by
    intro he
    have := congrArg norm he
    rw [norm_mul, norm_pow, hz1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
      norm_one] at this
    exact (r_sq hr hu).ne this
  have hw : (1:ℂ) - ((r:ℂ)^2) ^ (n:ℕ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (pow_lt_one₀ (sq_nonneg _) (r_sq hr hu) n.ne_zero)).ne'
  have hprod : observers n q r i * star (observers n q r j) = (r : ℂ)^2 * z := by
    simp [observers, z]
    ring
  have term (l : Fin n) :
      (modes n q * diagonal (weights n r)) i l * (modes n q)ᴴ l j =
        factor n r * ((r : ℂ)^2 * z) ^ l.val := by
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp only [modes, weights, z, star_pow, mul_pow]
    ring
  rw [Matrix.mul_apply]
  simp_rw [term]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun l ↦ ((r : ℂ)^2 * z)^l),
    geom_sum_eq hne, mul_pow, hz, mul_one]
  simp only [szegoNormMatrix, radius n q hr.le, hprod, ← sq, Real.sqrt_sq
    (sub_nonneg.mpr (r_sq hr hu).le), factor]
  push_cast
  rw [← neg_sub 1 ((r : ℂ)^2 * z), ← neg_sub 1 (((r:ℂ)^2) ^ (n:ℕ)),
    neg_div_neg_eq, ← mul_div_assoc, div_mul_cancel₀ _ hw]

/-- **Proved:** All n character columns diagonalise the same matrix. Each eigenvalue is
n times its corresponding weight, with no fitted spectral parameter.
**Intuition:** The ratio between consecutive modes is the squared observer radius. -/
@[unconditional]
theorem szego_spectrum (n : ℕ+) (q : State) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    szegoNormMatrix (observers n q r) * modes n q =
      modes n q * diagonal (fun j ↦ (n : ℂ) * weights n r j) := by
  rw [szego_expansion n q hr hu, Matrix.mul_assoc, sheet_orthogonality,
    Matrix.mul_smul, Matrix.mul_one]
  ext i j
  rw [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.mul_diagonal, smul_eq_mul]
  ring

/-- **Proved:** The measured modes form a basis. The determinant of the native matrix
is the product of all mode weights including their common normalisation. -/
@[unconditional]
theorem exact_covolume (n : ℕ+) (q : State) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    (modes n q).det ≠ 0 ∧
    (szegoNormMatrix (observers n q r)).det = ∏ j : Fin n, (n : ℂ) * weights n r j := by
  have he := congrArg Matrix.det (sheet_orthogonality n q)
  rw [det_mul, det_smul, det_one, mul_one] at he
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hv : (modes n q).det ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact pow_ne_zero _ hn he.symm
  refine ⟨hv, mul_right_cancel₀ hv ?_⟩
  have hd := congrArg Matrix.det (szego_spectrum n q hr hu)
  rw [det_mul, det_mul, det_diagonal, mul_comm (modes n q).det] at hd
  exact hd

/-- The native matrix divided by its constant-mode eigenvalue. -/
def transfer (n : ℕ+) (q : State) (r : ℝ) :=
  ((n : ℂ) * factor n r)⁻¹ • szegoNormMatrix (observers n q r)

def wave (n : ℕ+) (q : State) (j : ℕ) : Fin n → ℂ :=
  fun i ↦ read n q i.val ^ j

/-- **Proved:** The vacuum-normalised matrix acts on the j-th measured wave by r^(2j)
through the entire non-aliased range. -/
@[unconditional]
theorem mode_action (n : ℕ+) (q : State) {r : ℝ} (hr : 0 < r) (hu : r < 1)
    {j : ℕ} (hj : j < (n : ℕ)) :
    transfer n q r *ᵥ wave n q j = ((r : ℂ)^2)^j • wave n q j := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hf : (factor n r : ℂ) ≠ 0 := by exact_mod_cast (fac_pos n hr hu).ne'
  funext i
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i ⟨j,hj⟩)
    (szego_spectrum n q hr hu)
  rw [Matrix.mul_diagonal] at h
  rw [transfer, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  change _ * (szegoNormMatrix (observers n q r) * modes n q) i ⟨j,hj⟩ = _
  rw [h]
  simp only [modes, weights, wave]
  field_simp

/-- **Proved:** Pullback from n to nm sends mode j to mode mj. This is equality of
readings on histories before any spectral calculation.
**Intuition:** A coarse frequency cannot be held at the same index on a finer sheet. -/
@[unconditional]
theorem wave_pullback (n m : ℕ+) (q : State) (j : ℕ) (i : Fin (n*m : ℕ+)) :
    wave (n*m) q ((m : ℕ)*j) i = read n q i.val ^ j := by
  rw [wave, pow_mul, (native_character n q i.val).2.2.2.2]

/-- Compatibility on every coarse mode after pulling its actual observed function back. -/
def Sews (n m : ℕ+) (q : State) (r s : ℝ) : Prop :=
  ∀ j : ℕ, j < (n : ℕ) →
    transfer (n*m) q s *ᵥ wave (n*m) q ((m : ℕ)*j) =
      ((r : ℂ)^2)^j • wave (n*m) q ((m : ℕ)*j)

/-- **Proved:** Compatibility on every pulled back character is equivalent to one power
law for the two radii whenever there is a nonconstant coarse character.
**Intuition:** Testing one nonconstant mode determines the transport of all modes. -/
@[unconditional]
theorem sewing_iff (n m : ℕ+) (hn : 1 < (n : ℕ)) (q : State) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hsu : s < 1) :
    Sews n m q r s ↔ s ^ (m : ℕ) = r := by
  have fine (j : ℕ) (hj : j < (n : ℕ)) : (m : ℕ)*j < ((n*m : ℕ+) : ℕ) := by
    rw [PNat.mul_coe, mul_comm (n : ℕ)]
    exact Nat.mul_lt_mul_of_pos_left hj m.pos
  constructor
  · intro h
    have ho := h 1 hn
    rw [mode_action _ _ hs hsu (fine 1 hn), mul_one, pow_one] at ho
    have e := congrFun ho ⟨0, (n*m).pos⟩
    simp only [Pi.smul_apply, smul_eq_mul, wave, obs, pow_zero, one_pow, mul_one] at e
    rw [← pow_mul, mul_comm 2, pow_mul] at e
    have hsq : (s ^ (m : ℕ))^2 = r^2 := by exact_mod_cast e
    nlinarith [pow_pos hs (m : ℕ)]
  · intro he j hj
    rw [mode_action _ _ hs hsu (fine j hj), pow_mul, ← pow_mul (s : ℂ) 2 (m : ℕ), mul_comm 2, pow_mul,
      ← Complex.ofReal_pow, he]

/-- Minus the log of the first nonconstant eigenvalue after vacuum normalisation. -/
def gap (r : ℝ) := -Real.log (r^2)

/-- **Proved:** Exact sewing preserves the extensive log gap. No positive per-step
lower bound survives all refinements of even one nontrivial coarse level.
**Intuition:** The same decay can be uniformly positive per unit time only with
a corresponding choice of physical timestep. -/
@[unconditional]
theorem refinement_gap (n : ℕ+) (hn : 1 < (n : ℕ)) (q : State)
    {r : ℝ} (hr : 0 < r) (hu : r < 1) (s : ℕ+ → ℝ)
    (hs : ∀ m, 0 < s m) (hsu : ∀ m, s m < 1)
    (hc : ∀ m, Sews n m q r (s m)) :
    0 < gap r ∧ (∀ m : ℕ+, (m : ℝ) * gap (s m) = gap r) ∧
      ∀ δ : ℝ, 0 < δ → ∃ m : ℕ+, gap (s m) < δ := by
  have law (m : ℕ+) : (m : ℝ) * gap (s m) = gap r := by
    have h := (sewing_iff n m hn q hr (hs m) (hsu m)).mp (hc m)
    unfold gap
    rw [mul_neg, ← Real.log_pow, ← pow_mul, mul_comm 2, pow_mul, h]
  refine ⟨neg_pos.mpr (Real.log_neg (by positivity) (r_sq hr hu)), law, ?_⟩
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (gap r / δ)
  let m : ℕ+ := ⟨k+1, by omega⟩
  have hm : (k : ℝ) < (m : ℝ) := by simp [m]
  have he := (div_lt_iff₀ hδ).mp (hk.trans hm)
  rw [← law m] at he
  exact ⟨m, lt_of_mul_lt_mul_left he (by positivity)⟩

/-- Positive total clock length, divided between the sheets. -/
def scale (T : ℝ) (n : ℕ+) := Real.exp (-T / (2 * (n : ℝ)))

private lemma scale_lt (n : ℕ+) {T : ℝ} (hT : 0 < T) : scale T n < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hT) (by positivity))

/-- **Proved:** A positive total length gives compatible radii at every multiple.
Conversely an everywhere compatible tower on levels at least two has one total length.
**Intuition:** Sewing determines the shape but leaves the duration uncalibrated. -/
@[unconditional]
theorem coherent_scales (q : State) :
    (∀ T : ℝ, 0 < T → ∀ n m : ℕ+, 1 < (n : ℕ) →
      Sews n m q (scale T n) (scale T (n*m)) ∧ gap (scale T n) = T / (n : ℝ)) ∧
    (∀ r : ℕ+ → ℝ, (∀ n, 0 < r n) → (∀ n, r n < 1) →
      (∀ n m : ℕ+, 1 < (n : ℕ) → Sews n m q (r n) (r (n*m))) →
      ∃ T : ℝ, 0 < T ∧ ∀ n : ℕ+, 1 < (n : ℕ) → r n = scale T n) := by
  constructor
  · intro T hT n m hn
    refine ⟨(sewing_iff n m hn q (Real.exp_pos _) (Real.exp_pos _)
      (scale_lt (n*m) hT)).2 ?_, ?_⟩
    · rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    · unfold scale gap
      rw [Real.log_pow, Real.log_exp]
      push_cast
      ring
  intro r hr hu hc
  have law (n m : ℕ+) (hn : 1 < (n : ℕ)) :
      (m : ℝ) * Real.log (r (n*m)) = Real.log (r n) := by
    rw [← Real.log_pow, (sewing_iff n m hn q (hr _) (hr _) (hu _)).mp (hc n m hn)]
  refine ⟨-4 * Real.log (r 2), mul_pos_of_neg_of_neg (by norm_num)
    (Real.log_neg (hr _) (hu _)), ?_⟩
  intro n hn
  have e := law 2 n (by decide)
  rw [mul_comm (2 : ℕ+)] at e
  have f := law n 2 hn
  norm_num at f
  unfold scale
  rw [← Real.exp_log (hr n)]
  congr 1
  rw [← e, ← f]
  field_simp
  ring

open UniversalRelativityCert.Frontiers.YangMills.GrowingRankAllPlacesMirrorCovolumeGap

/-- **Proved:** The existing Yang–Mills ratio criterion cannot hold with a uniform
positive relative margin for these measured transfers on every refinement.
**Intuition:** The obstruction concerns the entire sheet space at a common transfer time.
It does not rule out a physical gauge-invariant sector or a varying time unit. -/
@[unconditional]
theorem no_uniform_margin (n : ℕ+) (hn : 1 < (n : ℕ)) (q : State)
    {r : ℝ} (hr : 0 < r) (hu : r < 1) (s : ℕ+ → ℝ)
    (hs : ∀ m, 0 < s m) (hsu : ∀ m, s m < 1)
    (hc : ∀ m, Sews n m q r (s m))
    (budget c : ℕ+ → ℝ) (hb : ∀ m, 0 < budget m) (hp : ∀ m, 0 < c m)
    (hbound : ∀ m, s m ^ 2 ≤ budget m / (budget m + c m)) :
    ∀ δ : ℝ, 0 < δ → ∃ m, c m < δ * budget m := by
  intro δ hδ
  obtain ⟨m, hm⟩ := (refinement_gap n hn q hr hu s hs hsu hc).2.2 (Real.log (1 + δ))
    (Real.log_pos (by linarith))
  have e := (all_coupling_spectral_gap_floor (pow_pos (hs m) 2) zero_lt_one (hp m) (hb m)
    (by rw [div_one]; exact hbound m)).2.1
  rw [div_one] at e
  refine ⟨m, (div_lt_iff₀ (hb m)).mp ?_⟩
  by_contra! h
  have hle := Real.log_le_log (by linarith : 0 < 1 + δ) (add_le_add_right h 1)
  exact hm.not_ge (hle.trans e)

open UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
  (hdet crossRatio mob propEq)


/-- The earlier time chart followed by [X:Y] ↦ [X:3Y-X]. No division at a pole. -/
def sheetChart (f : Flag) : ℂ × ℂ :=
  let z := fun g ↦ (phase g, (1 : ℂ))
  let a := z (1,false)
  let b := z (0,true)
  let c := z (1,true)
  let X := hdet (z f) a * hdet b c
  let Y := hdet (z f) c * hdet b a
  (X, 3*Y-X)

/-- Homogeneous coordinates indexed by line and end. -/
def frame (f : Flag) : ℚ × ℚ :=
  if f.2 then ![(1,2),(-1,1),(2,1)] f.1 else ![(1,0),(0,1),(1,1)] f.1

private lemma chart_finite (f : Flag) (hf : f ≠ (1,true)) :
    propEq (sheetChart f) (marked (code f), 3 - marked (code f)) := by
  let z := fun g ↦ (phase g, (1 : ℂ))
  have h (a b : Flag) (hne : a ≠ b) : hdet (z a) (z b) ≠ 0 := by
    simpa [hdet, z] using sub_ne_zero.mpr (six_phases.1.ne hne)
  let Y := hdet (z f) (z (1,true)) * hdet (z (0,true)) (z (1,false))
  have hy : Y ≠ 0 := mul_ne_zero (h _ _ hf) (h _ _ (by decide))
  let X := hdet (z f) (z (1,false)) * hdet (z (0,true)) (z (1,true))
  have hc : marked (code f) = X/Y := rfl
  refine ⟨Y, hy, ?_⟩
  rw [hc]
  change (X, 3*Y-X) = (Y*(X/Y), Y*(3-X/Y))
  ext <;> field_simp

/-- **Proved:** One double leg cycles the homogeneous frame 0,1,∞ and the harmonic
triple 2,−1,1/2. The coordinates come from the actual six measured phases.
**Intuition:** The full time itinerary interlaces a projective frame and its harmonic
conjugates. Each row needs an initial flag, and the return permutes the three roles. -/
@[unconditional]
theorem frame_from_phases (f : Flag) :
    propEq (sheetChart f) (((frame f).1 : ℂ), ((frame f).2 : ℂ)) ∧
    propEq (mob !![0,1;-1,1] (frame f)) (frame (changeLine (flip f))) ∧
    (changeLine (flip f)).2 = f.2 ∧ ‖phase f‖ = 1 := by
  have move : ∀ g, propEq (mob !![0,1;-1,1] (frame g)) (frame (changeLine (flip g))) ∧
      (changeLine (flip g)).2 = g.2 := by
    rintro ⟨i,b⟩
    refine ⟨⟨if (i,b) = ((0:Fin 3),false) ∨ (i,b) = (2,true) then -1 else 1, ?_, ?_⟩, ?_⟩
    all_goals fin_cases i <;> cases b <;>
      norm_num [mob, frame, changeLine, TwoLegBridgeAndRomanNormalisation.flip]
  refine ⟨?_, (move f).1, (move f).2, (quarter _).norm_eq _⟩
  by_cases hf : f = (1,true)
  · subst f
    let X := (phase (1,true) - phase (1,false)) * (phase (0,true) - phase (1,true))
    have hx : X ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (six_phases.1.ne (by decide)))
      (sub_ne_zero.mpr (six_phases.1.ne (by decide)))
    refine ⟨-X, neg_ne_zero.mpr hx, ?_⟩
    norm_num [X, frame, sheetChart, hdet]
  obtain ⟨c,hc,he⟩ := chart_finite f hf
  rw [he]
  have h0 : marked (code (1,false)) = 0 := by
    change crossRatio ((quarter 1).val 3, 1) ((quarter 3).val 3, 1)
      ((quarter (-1)).val 3, 1) ((quarter 1).val 3, 1) = 0
    simp [crossRatio, hdet]
  have h1 : marked (code (0,true)) = 1 := by
    have h (g : Flag) (hg : (0,true) ≠ g) : phase (0,true) - phase g ≠ 0 :=
      sub_ne_zero.mpr (six_phases.1.ne hg)
    change crossRatio (phase (1,false),1) (phase (0,true),1) (phase (1,true),1)
      (phase (0,true),1) = 1
    simp only [crossRatio, hdet, mul_one, one_mul]
    rw [mul_comm, div_self (mul_ne_zero (h _ (by decide)) (h _ (by decide)))]
  have h5 : marked (code (2,false)) = 3/2 := orbit_cross_ratios.1
  have h7 : marked (code (2,true)) = 2 := orbit_cross_ratios.2.1
  have h9 : marked (code (0,false)) = 3 := orbit_cross_ratios.2.2
  obtain ⟨i,b⟩ := f
  fin_cases i <;> cases b
  · erw [h9]
    refine ⟨c*3, mul_ne_zero hc (by norm_num), ?_⟩
    norm_num [frame]
  · erw [h1]
    refine ⟨c, hc, ?_⟩
    norm_num [frame]
  · erw [h0]
    refine ⟨c*3, mul_ne_zero hc (by norm_num), ?_⟩
    norm_num [frame]
  · contradiction
  · erw [h5]
    refine ⟨c*(3/2), mul_ne_zero hc (by norm_num), ?_⟩
    norm_num [frame]
  · erw [h7]
    refine ⟨c, hc, ?_⟩
    norm_num [frame]


/-- Source frame 0,1,∞. Read the last image in the reciprocal chart. -/
def marks (b y h : ℂ) : Fin 3 → ℂ × ℂ := ![(b,1), (y,1), (1,h)]

def change (b a c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a,b;c,1]

/-- **Proved:** Every admissible triple of image readings reconstructs a unique
normalised matrix. Its determinant is nonzero and it acts on all three source marks.
**Intuition:** The first mark measures a shift, the second gives scale after correction
for both other readings, and the reciprocal third measures relative shear. -/
@[unconditional]
theorem reconstruct_frame (b y h : ℂ) (hby : b ≠ y) (hbh : b*h ≠ 1) (hyh : y*h ≠ 1) :
    let a := (y-b)/(1-y*h)
    let c := a*h
    (change b a c).det ≠ 0 ∧
    (∀ i, propEq (mob (change b a c) (marks 0 1 0 i)) (marks b y h i)) ∧
    ∀ (B A C : ℂ), (∀ i, propEq (mob (change B A C) (marks 0 1 0 i)) (marks b y h i)) →
      B = b ∧ A = a ∧ C = c := by
  intro a c
  have hd := sub_ne_zero.mpr hyh.symm
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hby.symm) hd
  have eq : a * (1-y*h) = y-b := div_mul_cancel₀ _ hd
  have hc : c+1 ≠ 0 := by
    intro e
    apply hbh
    unfold c at e
    linear_combination h * eq - (1-y*h) * e
  refine ⟨?_, ?_, ?_⟩
  · have hh : (change b a c).det = a * (1-b*h) := by
      simp [change, Matrix.det_fin_two, c]
      ring
    rw [hh]
    exact mul_ne_zero ha (sub_ne_zero.mpr hbh.symm)
  · intro i
    fin_cases i
    · exact ⟨1, one_ne_zero, by simp [change, mob, marks]⟩
    · refine ⟨c+1, hc, ?_⟩
      simp [change, mob, marks, c]
      linear_combination eq
    · exact ⟨a, ha, by simp [change, mob, marks, c]⟩
  intro B A C hp
  obtain ⟨u,_,hu⟩ := hp 0
  obtain ⟨v,_,hv⟩ := hp 1
  obtain ⟨w,_,hw⟩ := hp 2
  simp [change, mob, marks] at hu hv hw
  have hB : B = b := by rw [hu.1, ← hu.2, one_mul]
  have hC : C = A*h := by rw [hw.1, hw.2]
  have hA : A = a := by
    apply mul_right_cancel₀ hd
    rw [eq]
    linear_combination hv.1 - hB - y * hv.2 + y * hC
  exact ⟨hB, hA, by rw [hC,hA]⟩

/-- **Proved:** Each frame reading can be changed while both others stay fixed.
All three examples admit nonsingular reconstruction. -/
@[unconditional]
theorem each_mark_needed (i : Fin 3) :
    ∃ b y h : ℂ, b ≠ y ∧ b*h ≠ 1 ∧ y*h ≠ 1 ∧
      ∀ j, marks b y h j = marks 0 1 0 j ↔ j ≠ i := by
  fin_cases i
  · refine ⟨-1,1,0, by norm_num, by norm_num, by norm_num, ?_⟩
    intro j
    fin_cases j <;> norm_num [marks]
  · refine ⟨0,2,0, by norm_num, by norm_num, by norm_num, ?_⟩
    intro j
    fin_cases j <;> norm_num [marks]
  · refine ⟨0,1,-1, by norm_num, by norm_num, by norm_num, ?_⟩
    intro j
    fin_cases j <;> norm_num [marks]

/-- **Proved:** On the affine chart the image is a shift plus a scaled fraction.
The scale is the determinant. The reciprocal of its divided difference is affine
with slope c divided by the determinant.
**Intuition:** The scale is corrected for shear even when all three marks move. -/
@[unconditional]
theorem shift_scale_shear (b a c z : ℂ) (hd : (change b a c).det ≠ 0)
    (hz : z ≠ 0) (hp : c*z+1 ≠ 0) :
    let D := (change b a c).det
    let y := (a*z+b)/(c*z+1)
    y = b + D*z/(c*z+1) ∧ z/(y-b) = (1+c*z)/D := by
  intro D y
  have he : y = b + D*z/(c*z+1) := by
    have det : D = a - b*c := by simp [D, change, Matrix.det_fin_two]
    rw [det, show y = (a*z+b)/(c*z+1) from rfl, div_eq_iff hp, add_mul, div_mul_cancel₀ _ hp]
    ring
  refine ⟨he, ?_⟩
  change D ≠ 0 at hd
  rw [he, add_sub_cancel_left]
  field_simp
  ring

open UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
  (lamP lamM lamP_lamM_algebra)

def turn : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,1]
def half : Matrix (Fin 2) (Fin 2) ℂ := !![-1,2;-2,1]

/-- **Proved:** The lift of the three-cycle cubes to minus the identity. Its two
finite fixed points are exactly the paper's Eisenstein polar cross-ratios. -/
@[unconditional]
theorem polar_frame (z : ℂ) :
    turn^3 = -1 ∧ half^2 = (-3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    turn * half = half * turn ∧
    (hdet (mob turn (z,1)) (z,1) = 0 ↔ z = lamP ∨ z = lamM) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [turn, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [half, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [turn, half, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨_, _, _, _, hs, hp, _⟩ := lamP_lamM_algebra
  have h : hdet (mob turn (z,1)) (z,1) = (z-lamP)*(z-lamM) := by
    simp [hdet, mob, turn]
    linear_combination z * hs - hp
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Proved:** A nonscalar projective involution commuting with the three-cycle
is a nonzero multiple of the displayed half-turn. Commutation up to scale suffices.
**Intuition:** Once the cycle and a commuting involution are required, the companion
of each mark is determined, even with complex transport allowed. -/
@[unconditional]
theorem unique_half (M : Matrix (Fin 2) (Fin 2) ℂ) (hd : M.det ≠ 0)
    (hn : ∀ a : ℂ, M ≠ a • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (t u : ℂ) (hc : M * turn = t • (turn * M)) (hs : M^2 = u • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    t = 1 ∧ ∃ a : ℂ, a ≠ 0 ∧ M = a • half := by
  have h := congrArg (fun X ↦ trace (X * M⁻¹)) hc
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M
    (isUnit_iff_ne_zero.mpr hd), Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hd), Matrix.mul_one, trace_smul] at h
  have ht : t = 1 := by
    simpa [turn, trace, Fin.sum_univ_two] using h.symm
  rw [ht, one_smul] at hc
  have e := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 0) hc
  have f := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 1) hc
  have g := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 1) hs
  simp [turn, sq, Matrix.mul_apply, Fin.sum_univ_two] at e f g
  have hb : M 0 1 ≠ 0 := by
    intro hz
    apply hn (M 0 0)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← e, ← f, hz]
  have he : M 0 0 + M 1 1 = 0 := by
    apply mul_left_cancel₀ hb
    linear_combination g
  refine ⟨ht, M 0 1 / 2, div_ne_zero hb (by norm_num), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [half]
  all_goals first | linear_combination (he + f) / 2 |
    linear_combination (he - f) / 2 | linear_combination -e

def opposite (f : Flag) : Flag := (-f.1, !f.2)

/-- **Proved:** The half-turn exchanges the frame and the companion triple and
negates the original phase. The harmonic test uses homogeneous coordinates at infinity. -/
@[unconditional]
theorem harmonic_companion (f : Flag) :
    phase (opposite f) = -phase f ∧
    propEq (mob !![-1,2;-2,1] (frame f)) (frame (opposite f)) ∧
    crossRatio (frame (changeLine (flip f)))
      (frame f) (frame (changeLine (flip (changeLine (flip f))))) (frame (opposite f)) = -1 := by
  have add : (quarter 6).val 3 = -1 := by
    have h : quarter 6 = realLeaf (1/2) * realLeaf (1/2) * realLeaf (1/2) := by
      rw [← realLeaf_add, ← realLeaf_add]
      unfold quarter
      norm_num
    rw [h, ← tauSol_eq_realLeaf_half, SolenoidHistory.mul_val, SolenoidHistory.mul_val,
      ← sq, ← pow_succ]
    have h3 := tauSol.compat 1 3
    rw [one_mul, PNat.val_ofNat, tauSol_val_one] at h3
    exact h3
  have hc : ∀ g : Flag, (4 * (3:ℤ)) ∣ code (opposite g) - (code g + 6) := by decide
  constructor
  · rw [phase, (quarter_level _ (code f + 6) 3).mpr (hc f)]
    have h : quarter (code f + 6) = quarter (code f) * quarter 6 := by
      unfold quarter
      rw [← realLeaf_add]
      push_cast
      congr 1
      ring
    rw [h, SolenoidHistory.mul_val, add, mul_neg_one, phase]
  obtain ⟨i,b⟩ := f
  let c : ℚ := if b then (if i = 2 then -3 else 3) else (if i = 1 then 1 else -1)
  have v : (-1 - 1 : Fin 3) = 1 := by decide
  refine ⟨⟨c, ?_, ?_⟩, ?_⟩
  all_goals fin_cases i <;> cases b <;>
    norm_num [c, opposite, mob, frame, hdet, crossRatio, changeLine,
      TwoLegBridgeAndRomanNormalisation.flip, v]

end

end UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer
