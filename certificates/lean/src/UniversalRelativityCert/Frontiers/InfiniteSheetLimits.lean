import Mathlib.Analysis.Normed.Group.Tannery
import UniversalRelativityCert.Frontiers.RomanConductorAndReflection
import UniversalRelativityCert.Frontiers.PenroseFrontierSampling
import UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy

/-!
# Infinite sheets over the infinite honeycomb

**Proved:** The binary detector defines a bounded complex coordinate projection, and
one selected state distinguishes all nonnegative ticks and still recurs in norm. Nested
restriction kernels can lose every witness. For independent signed honeycombs the
weighted form has a gap exactly when the sheet coefficients have a positive lower bound.
**Intuition:** The same high characters distinguish three different limit questions.

**Scope:** Equal measured characters are counted once. The complex projection records
the support of the binary detector. The kernel example uses linear local conditions.
**Verification status:** The Hilbert norm, independent layers, fixed flux and coupling
are comparison inputs. No smooth founder, arithmetic realization or gauge limit is used.
-/

namespace UniversalRelativityCert.Frontiers.InfiniteSheetLimits

open UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation (State)
open UniversalRelativityCert.Frontiers.RomanConductorAndReflection hiding energy
open UniversalRelativityCert.Frontiers.PenroseFrontierSampling
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy (ordMod)
open UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy
open scoped ENNReal NNReal

noncomputable section

variable {q : State}

def active (z : Labels q) := orderBit (degree z) = 1

/-- **Proved:** On every genuine nonzero residue the support predicate agrees with
the finite detector, with no choice of a presentation of the character.
**Intuition:** Pullback does not duplicate a measured frequency. -/
@[unconditional]
theorem active_iff (q : State) (n : ℕ+) (j : ℕ) (hj : 1 ≤ j) (hn : j < n) :
    active (label q n j) ↔ coverBit n j = 1 := by
  change orderBit (conductor n q j) = 1 ↔ _
  simp only [coverBit, hj, hn, and_self, ↓reduceIte, ordMod, Nat.mod_eq_of_lt hn, Nat.gcd_comm j,
    (period_law n 1 q j).1]

def high (q : State) (n : ℕ) := label q ⟨7^(n+1), by positivity⟩ 1

/-- **Proved:** Primitive characters of all positive powers of seven are selected. -/
@[unconditional]
theorem high_degree (q : State) (n : ℕ) :
    (degree (high q n) : ℕ) = 7^(n+1) ∧ active (high q n) ∧ n < (degree (high q n) : ℕ) := by
  have hd : (degree (high q n) : ℕ) = 7^(n+1) := by
    change (conductor ⟨7^(n+1), by positivity⟩ q 1 : ℕ) = _
    simpa using (period_law ⟨7^(n+1), by positivity⟩ 1 q 1).1
  refine ⟨hd, ?_, hd.symm ▸ ?_⟩
  · rw [active, hd, orderBit]
    apply ite_eq_left
    exact ⟨dvd_pow_self _ (Nat.succ_ne_zero n), n+1, pow_dvd_pow_of_dvd (by decide) _⟩
  · exact lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_self (by decide))

private lemma mask_le (z : Labels q) (a : ℂ) :
    ‖if orderBit (degree z) = 1 then a else 0‖ ≤ ‖a‖ := by split <;> simp

def select (q : State) : Space q →L[ℂ] Space q :=
  let L : Space q →ₗ[ℂ] Space q :=
    { toFun := fun x ↦ ⟨fun z ↦ if orderBit (degree z) = 1 then x z else 0,
        (lp.memℓp x).mono' (fun z ↦ mask_le z (x z))⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext z
        change (if orderBit (degree z) = 1 then x z + y z else 0) =
          (if orderBit (degree z) = 1 then x z else 0) + (if orderBit (degree z) = 1 then y z else 0)
        by_cases h : orderBit (degree z) = 1 <;> simp [h]
      map_smul' := by
        intro c x
        apply lp.ext
        funext z
        by_cases h : orderBit (degree z) = 1 <;> simp [h] }
  L.mkContinuous 1 (fun x ↦ by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (fun z ↦ mask_le z (x z)))

private lemma selected (x : Space q) (z : Labels q) :
    select q x z = if orderBit (degree z) = 1 then x z else 0 := rfl

/-- **Proved:** The support projection commutes with every completed conductor transfer.
**Intuition:** One can select the channels before or after evolution. -/
@[unconditional]
theorem projection (x : Space q) (t : ℝ≥0) :
    select q (select q x) = select q x ∧ ‖select q x‖ ≤ ‖x‖ ∧
    select q (evolve q t x) = evolve q t (select q x) := by
  refine ⟨?_, lp.norm_mono (by norm_num) (fun z ↦ mask_le z (x z)), ?_⟩
  · apply lp.ext
    funext z
    by_cases h : orderBit (degree z) = 1 <;> simp [selected,h]
  · apply lp.ext
    funext z
    have he (y : Space q) : evolve q t y z = (rate t (degree z) : ℂ) * y z := rfl
    by_cases h : orderBit (degree z) = 1 <;> simp [he, selected, h]

private lemma high_inj (q : State) : Function.Injective (high q) := by
  intro i j h
  have he := congrArg (fun z : Labels q ↦ (degree z : ℕ)) h
  simp only [(high_degree q _).1] at he
  rcases lt_trichotomy i j with hlt|heq|hgt
  · exact absurd he (Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ hlt)).ne
  · exact heq
  · exact absurd he (Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ hgt)).ne'

/-- **Proved:** No square-summable vector has unit modulus on all selected labels.
**Intuition:** Retaining a channel and populating it are different operations. -/
@[unconditional]
theorem no_unit_population (q : State) : ¬ ∃ x : Space q, ∀ z, active z → ‖x z‖ = 1 := by
  rintro ⟨x,hx⟩
  have hi := high_inj q
  have hs : Summable (fun z ↦ ‖x z‖ ^ 2) := by
    simpa using (lp.memℓp x).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)
  have ht := (hs.comp_injective hi).tendsto_atTop_zero
  simp only [Function.comp_def, hx _ (high_degree q _).2.1, one_pow] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

open Filter Topology

private lemma unit_phase (z : Labels q) : ‖z.val‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (pow_orderOf_eq_one _) (degree z).pos.ne'

/-- The winding readout multiplies each measured character by its phase at tick k. -/
def tick (x : Space q) (k : ℕ) : Space q :=
  ⟨fun z ↦ z.val^k * x z, (lp.memℓp x).mono' (fun z ↦ by simp [unit_phase])⟩

private lemma tick_val (x : Space q) (k : ℕ) (z : Labels q) : tick x k z = z.val^k * x z := rfl

open UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer (read native_character)

/-- **Proved:** The phase used at a measured label is the original Roman readout
at the product of the label index and the tick. -/
@[unconditional]
theorem tick_read (x : Space q) (k : ℕ) (n : ℕ+) (j : ℕ) :
    tick x k (label q n j) = read n q (j*k) * x (label q n j) := by
  change read n q j ^ k * _ = _
  rw [(native_character n q j).2.2.1, (native_character n q (j*k)).2.2.1, pow_mul]

/-- **Proved:** Any finite set of channels has a common positive period for all states.
**Intuition:** Even exact phases on finitely many covers alias some integer ticks. -/
@[unconditional]
theorem finite_period (F : Finset (Labels q)) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : Space q, ∀ k, ∀ z ∈ F, tick x (k+m) z = tick x k z := by
  refine ⟨∏ z ∈ F, (degree z : ℕ), Finset.prod_pos (fun z _ ↦ (degree z).pos), ?_⟩
  intro x k z hz
  have hd : orderOf z.val ∣ ∏ y ∈ F, (degree y : ℕ) := Finset.dvd_prod_of_mem _ hz
  rw [tick_val, tick_val, pow_add, orderOf_dvd_iff_pow_eq_one.mp hd, mul_one]

/-- **Proved:** Any injective sequence of selected labels with order larger
than its index supports a single faithful square-summable winding readout.
**Intuition:** The decaying amplitudes are witnesses, with no preferred prime. -/
@[unconditional]
theorem faithful_on (seq : ℕ → Labels q) (hi : Function.Injective seq)
    (haSel : ∀ n, active (seq n)) (hbnd : ∀ n, n < (degree (seq n) : ℕ)) :
    ∃ x : Space q, select q x = x ∧ Function.Injective (tick x) ∧
      ∀ z, z ∉ Set.range seq → x z = 0 := by
  let f (n : ℕ) := (1/2 : ℂ)^n
  let a : Labels q → ℂ := Function.extend seq f 0
  have ha (n : ℕ) : a (seq n) = f n := hi.extend_apply f 0 n
  have ho (z : Labels q) (hz : z ∉ Set.range seq) : a z = 0 :=
    Function.extend_apply' (f := seq) f (0 : Labels q → ℂ) z hz
  have hs : Summable (fun z ↦ ‖a z‖^2) := by
    apply (hi.summable_iff (fun z hz ↦ by simp [ho z hz])).mp
    apply (summable_geometric_of_lt_one (r := ((1:ℝ)/2)^2) (by norm_num) (by norm_num)).congr
    intro n
    simp only [Function.comp_apply, ha, f, norm_pow, norm_div, norm_one, Complex.norm_ofNat]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  let x : Space q := ⟨a, (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
    (by simpa using hs)⟩
  refine ⟨x, ?_, ?_, fun z hz ↦ ho z hz⟩
  · apply lp.ext
    funext z
    rw [selected]
    by_cases h : z ∈ Set.range seq
    · obtain ⟨n,rfl⟩ := h
      exact ite_eq_left (haSel n)
    · rw [show x z = 0 from ho z h]
      simp
  · intro i j he
    let z := seq (max i j)
    have hx : x z ≠ 0 := by
      change a (seq (max i j)) ≠ 0
      rw [ha]
      unfold f
      exact pow_ne_zero _ (by norm_num)
    have hh : z.val^i * x z = z.val^j * x z := congrArg (fun y : Space q ↦ y z) he
    have hp : z.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_phase]; norm_num)
    have hc := (pow_eq_pow_iff_modEq (x := Units.mk0 z.val hp) (n := i) (m := j)).mp
      (Units.ext (by simpa using mul_right_cancel₀ hx hh))
    rw [← orderOf_units] at hc
    have hb : max i j < orderOf z.val := hbnd _
    exact hc.eq_of_lt_of_lt (lt_of_le_of_lt (le_max_left _ _) hb) (lt_of_le_of_lt (le_max_right _ _) hb)

/-- **Proved:** One square-summable state supported on selected channels separates
all nonnegative integer windings. The amplitudes are chosen as a geometric series.
**Intuition:** Arbitrarily long least returns remove exact aliasing. -/
@[unconditional]
theorem faithful_ticks (q : State) :
    ∃ x : Space q, select q x = x ∧ Function.Injective (tick x) := by
  obtain ⟨x,hx,hf,_⟩ := faithful_on (high q) (high_inj q)
    (fun n ↦ (high_degree q n).2.1) (fun n ↦ (high_degree q n).2.2)
  exact ⟨x,hx,hf⟩

/-- **Proved:** At factorial times every square-summable state returns arbitrarily
close to itself in norm. This is convergence for each fixed state.
**Intuition:** Infinite exact resolution does not give a uniform separation margin. -/
@[unconditional]
theorem factorial_return (x : Space q) :
    Tendsto (fun n : ℕ ↦ tick x n.factorial) atTop (𝓝 x) := by
  let F (n : ℕ) (z : Labels q) := ‖tick x n.factorial z - x z‖^2
  have hs : Summable (fun z ↦ ‖x z‖^2) := by
    simpa using (lp.memℓp x).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)
  have ht : Tendsto (fun n ↦ ∑' z, F n z) atTop (𝓝 (∑' _z : Labels q, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ ↦ 0) (hs.mul_left 4)
    · intro z
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (degree z : ℕ)] with n hn
      have hd : orderOf z.val ∣ n.factorial := Nat.dvd_factorial (degree z).pos hn
      simp [F,tick_val, orderOf_dvd_iff_pow_eq_one.mp hd]
    · apply Eventually.of_forall
      intro n z
      have he := norm_sub_le (tick x n.factorial z) (x z)
      rw [show ‖tick x n.factorial z‖ = ‖x z‖ by simp [tick_val,unit_phase]] at he
      unfold F
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (by nlinarith)
  rw [tsum_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh := ht.sqrt
  rw [Real.sqrt_zero] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  have hnorm : ‖tick x n.factorial - x‖^2 = ∑' z, F n z := by
    simpa [lp.coeFn_sub,F] using lp.norm_rpow_eq_tsum
      (by norm_num : 0 < (2:ℝ≥0∞).toReal) (tick x n.factorial - x)
  change Real.sqrt (∑' z, F n z) = ‖tick x n.factorial - x‖
  rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]

open UniversalRelativityCert.Arithmetic.PadicInfinityMonodromySelmerAndFitTwists (selmerSubmodule)

def tailSpace (q : State) (n : ℕ) : Submodule ℂ (Space q) where
  carrier := {x | ∀ z, (degree z : ℕ) ≤ n → x z = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := by
    intro x y hx hy z hz
    change x z + y z = 0
    rw [hx z hz, hy z hz, add_zero]
  smul_mem' := by
    intro c x hx z hz
    change c * x z = 0
    rw [hx z hz, mul_zero]

/-- **Proved:** The identity restriction problem has decreasing kernels with a
selected unit vector at every cutoff and zero intersection on the full Hilbert space.
**Intuition:** A finite witness can escape every bounded conductor window. -/
@[unconditional]
theorem escaping_witness (q : State) :
    Antitone (tailSpace q) ∧
    (∀ n, ∃ x ∈ selmerSubmodule (LinearMap.id : Space q →ₗ[ℂ] Space q) (tailSpace q n),
      select q x = x ∧ ‖x‖ = 1) ∧
    selmerSubmodule (LinearMap.id : Space q →ₗ[ℂ] Space q) (⨅ n, tailSpace q n) = ⊥ := by
  classical
  refine ⟨fun _ _ h _ hx z hz ↦ hx z (le_trans hz h), ?_, eq_bot_iff.mpr ?_⟩
  · intro n
    let x : Space q := lp.single 2 (high q n) 1
    refine ⟨x, ?_, ?_, ?_⟩
    · intro z hz
      exact lp.single_apply_ne _ _ _ (show z ≠ high q n from fun e ↦
        (high_degree q n).2.2.not_ge (e ▸ hz))
    · apply lp.ext
      funext z
      rw [selected]
      by_cases h : z = high q n
      · subst z
        simp [show orderBit (degree (high q n)) = 1 from (high_degree q n).2.1]
      · rw [show x z = 0 from lp.single_apply_ne _ _ _ h]
        simp
    · rw [show x = lp.single (E := fun _ : Labels q ↦ ℂ) 2 (high q n) 1 from rfl,
        lp.norm_single (by norm_num), norm_one]
  · intro x hx
    change x ∈ ⨅ n, tailSpace q n at hx
    change x = 0
    apply lp.ext
    funext z
    exact ((Submodule.mem_iInf _).mp hx (degree z : ℕ)) z le_rfl

abbrev Stack (q : State) := lp (fun _ : Labels q ↦ FieldSpace) 2

def layer (w : Labels q → ℝ) (u v : Stack q) (z : Labels q) :=
  w z * energy (horizontal 1) (vertical 1 stripe) (u z) (v z)

def form (w : Labels q → ℝ) (u v : Stack q) := ∑' z, layer w u v z

def Gapped (w : Labels q → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ u v : Stack q, c * (‖u‖^2 + ‖v‖^2) ≤ form w u v

private lemma squares (u : Stack q) : Summable (fun z ↦ ‖u z‖^2) := by
  simpa using (lp.memℓp u).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)

private lemma sum_sq (u : Stack q) : ∑' z, ‖u z‖^2 = ‖u‖^2 := by
  simpa using (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) u).symm

private lemma pos (u v : FieldSpace) :
    0 ≤ energy (horizontal 1) (vertical 1 stripe) u v := by unfold energy; positivity

/-- **Proved:** Every coupling in the unit interval gives a summable series of
bond energies on the completed stack. -/
@[unconditional]
theorem finite_energy {w : Labels q → ℝ} (hw : ∀ z, w z ∈ Set.Icc (0:ℝ) 1)
    (u v : Stack q) : Summable (layer w u v) := by
  apply Summable.of_nonneg_of_le (fun z ↦ mul_nonneg (hw z).1 (pos _ _)) _
    (((squares u).add (squares v)).mul_left 6)
  intro z
  exact (mul_le_of_le_one_left (pos _ _) (hw z).2).trans (bond_bounds (u z) (v z)).1

/-- **Proved:** A lower bound on the coupling over occupied sectors gives
one sixth that bound for the full form, including infinitely many layers.
**Intuition:** A lower bound can be local to a specified conductor window. -/
@[unconditional]
theorem stack_bound {w : Labels q → ℝ} (hw : ∀ z, w z ∈ Set.Icc (0:ℝ) 1)
    (u v : Stack q) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ z, u z ≠ 0 ∨ v z ≠ 0 → a ≤ w z) :
    a/6 * (‖u‖^2 + ‖v‖^2) ≤ form w u v := by
  rw [← sum_sq u, ← sum_sq v, ← (squares u).tsum_add (squares v), ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (((squares u).add (squares v)).mul_left _) (finite_energy hw u v)
  intro z
  by_cases h : u z ≠ 0 ∨ v z ≠ 0
  · have h1 := mul_le_mul_of_nonneg_left (infinite_gap (u z) (v z)) ha
    have h2 := mul_le_mul_of_nonneg_right (hs z h) (pos (u z) (v z))
    unfold layer
    linarith
  · push Not at h
    simp only [h.1, h.2, norm_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      add_zero, mul_zero]
    exact mul_nonneg (hw z).1 (pos _ _)

private lemma test_layer (w : Labels q → ℝ) (z : Labels q) :
    ∃ u : Stack q, ‖u‖ = 1 ∧ form w u 0 = 3 * w z := by
  classical
  let e : FieldSpace := lp.single 2 (0,0) 1
  have he : ‖e‖ = 1 := by unfold e; rw [lp.norm_single (by norm_num), norm_one]
  let u : Stack q := lp.single 2 z e
  refine ⟨u, by unfold u; rw [lp.norm_single (by norm_num), he], ?_⟩
  unfold form
  rw [tsum_eq_single z]
  · change w z * energy _ _ (u z) 0 = _
    rw [(bond_bounds _ 0).2, show u z = e from lp.single_apply_self _ _ _, he]
    ring
  · intro y hy
    change w y * energy _ _ (u y) 0 = 0
    rw [(bond_bounds _ 0).2, show u y = 0 from lp.single_apply_ne _ _ _ hy]
    simp

/-- **Proved:** The stack has a positive form gap exactly when the coupling
has a strictly positive uniform lower bound.
**Intuition:** A single occupied site on a weakly coupled sheet tests necessity. -/
@[unconditional]
theorem gap_iff {w : Labels q → ℝ} (hw : ∀ z, w z ∈ Set.Icc (0:ℝ) 1) :
    Gapped w ↔ ∃ a : ℝ, 0 < a ∧ ∀ z, a ≤ w z := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c/3, by positivity, fun z ↦ ?_⟩
    obtain ⟨u,hu,he⟩ := test_layer w z
    have hl := h u 0
    rw [he,hu,norm_zero] at hl
    linarith
  · rintro ⟨a,ha,h⟩
    exact ⟨a/6, by positivity, fun u v ↦ stack_bound hw u v ha.le (fun z _ ↦ h z)⟩

/-- **Proved:** Weighting the squared norm by the same coupling preserves
the one-sixth estimate on this domain, even for couplings tending to zero.
**Intuition:** A change of measure acts on both sides of the inequality. -/
@[unconditional]
theorem matched_measure {w : Labels q → ℝ} (hw : ∀ z, w z ∈ Set.Icc (0:ℝ) 1)
    (u v : Stack q) :
    Summable (fun z ↦ w z * (‖u z‖^2 + ‖v z‖^2)) ∧
    (∑' z, w z * (‖u z‖^2 + ‖v z‖^2)) ≤ 6 * form w u v := by
  have hs : Summable (fun z ↦ w z * (‖u z‖^2 + ‖v z‖^2)) :=
    Summable.of_nonneg_of_le (fun z ↦ mul_nonneg (hw z).1 (by positivity))
      (fun z ↦ mul_le_of_le_one_left (by positivity) (hw z).2) ((squares u).add (squares v))
  refine ⟨hs, ?_⟩
  rw [form, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ hs ((finite_energy hw u v).mul_left _)
  intro z
  unfold layer
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (infinite_gap (u z) (v z)) (hw z).1

def inverseDegree (z : Labels q) : ℝ := 1 / (degree z : ℝ)

private lemma admissible (z : Labels q) : inverseDegree z ∈ Set.Icc (0:ℝ) 1 := by
  have hd : (1:ℝ) ≤ (degree z : ℝ) := by exact_mod_cast (degree z).pos
  exact ⟨by unfold inverseDegree; positivity, one_div_le_one_div_of_le (by norm_num) hd
    |>.trans (by norm_num)⟩

/-- **Proved:** The time-one conductor eigenvalues bound every finite conductor
window from below as bond coefficients but give no gap in the full counting norm.
Even the selected labels contain arbitrarily small coefficients.
**Intuition:** A good decay factor can be a bad stiffness. -/
@[unconditional]
theorem cutoff_contrast (q : State) :
    (∀ z : Labels q, inverseDegree z = rate 1 (degree z)) ∧
    (∀ (N : ℕ+) (u v : Stack q), (∀ z, u z ≠ 0 ∨ v z ≠ 0 → degree z ≤ N) →
      (1/(N:ℝ))/6 * (‖u‖^2 + ‖v‖^2) ≤ form inverseDegree u v) ∧
    (∀ a : ℝ, 0 < a → ∃ z : Labels q, active z ∧ inverseDegree z < a) ∧
    ¬ Gapped (inverseDegree (q := q)) := by
  have small (a : ℝ) (ha : 0 < a) : ∃ z : Labels q, active z ∧ inverseDegree z < a := by
    obtain ⟨n,hn⟩ := exists_nat_gt (1/a)
    have h := high_degree q n
    have hd : (n:ℝ) < (degree (high q n) : ℝ) := by exact_mod_cast h.2.2
    exact ⟨high q n,h.2.1, (one_div_lt (by positivity) ha).mpr (hn.trans hd)⟩
  refine ⟨?_, ?_, small, ?_⟩
  · intro z
    have hd : 0 < (degree z : ℝ) := by positivity
    simp [inverseDegree,rate,Real.exp_neg,Real.exp_log hd]
  · intro N u v h
    exact stack_bound admissible u v (by positivity) (fun z hz ↦
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h z hz))
  · intro hg
    obtain ⟨a,ha,h⟩ := (gap_iff admissible).mp hg
    obtain ⟨z,_,hz⟩ := small a ha
    exact hz.not_ge (h z)

/-- The measured sheet transfer and the paired lazy spatial update,
evaluated on the two sublattices before summing over characters. -/
def after (t : ℝ≥0) (u v : Stack q) (z : Labels q) :=
  ‖rate t (degree z) • update (horizontal 1) (vertical 1 stripe) (u z) (v z)‖^2 +
  ‖rate t (degree z) • update (horizontal (-1)) (vertical (-1) stripe) (v z) (u z)‖^2

def dissipated (t : ℝ≥0) (u v : Stack q) (z : Labels q) :=
  (1 - rate t (degree z)^2) * (‖u z‖^2 + ‖v z‖^2) +
  layer (fun y ↦ rate t (degree y)^2) u v z / 6

/-- **Proved:** The actual product update loses at least the sum of the
sheet loss and the transported spatial loss. Together they control every mode.
**Intuition:** A small transfer factor erases the mode before its weak bond
coefficient can produce a slow excitation. -/
@[unconditional]
theorem product_loss (t : ℝ≥0) (u v : Stack q) (z : Labels q) :
    after t u v z + dissipated t u v z ≤ ‖u z‖^2 + ‖v z‖^2 ∧
    (‖u z‖^2 + ‖v z‖^2) / 36 ≤ dissipated t u v z := by
  have hb : rate t (degree z) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.property)
      (Real.log_nonneg (by exact_mod_cast (degree z).pos)))
  have hp : 0 ≤ rate t (degree z) := (Real.exp_pos _).le
  have hw : 0 ≤ 1 - rate t (degree z)^2 := by nlinarith
  simp only [after, dissipated, layer, norm_smul, Real.norm_of_nonneg hp, mul_pow]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (transfer_loss (u z) (v z)) (sq_nonneg (rate t (degree z)))]
  · linarith [mul_le_mul_of_nonneg_left (infinite_gap (u z) (v z)) (sq_nonneg (rate t (degree z))),
      mul_nonneg hw (show 0 ≤ ‖u z‖^2 + ‖v z‖^2 by positivity)]

/-- **Proved:** For any nonnegative sheet time the updated squared norms
are summable and their total contracts by at most 35/36 in counting measure.
**Intuition:** No finite cutoff or minimum transfer eigenvalue is required. -/
@[unconditional]
theorem product_bound (t : ℝ≥0) (u v : Stack q) :
    Summable (after t u v) ∧
    (∑' z, after t u v z) ≤ 35/36 * (‖u‖^2 + ‖v‖^2) := by
  have h (z : Labels q) : after t u v z ≤ 35/36 * (‖u z‖^2 + ‖v z‖^2) := by
    obtain ⟨h1,h2⟩ := product_loss t u v z
    linarith
  have hs := ((squares u).add (squares v)).mul_left (35/36)
  have ha := Summable.of_nonneg_of_le (fun z ↦ by unfold after; positivity) h hs
  refine ⟨ha, ?_⟩
  rw [← sum_sq u, ← sum_sq v, ← (squares u).tsum_add (squares v), ← tsum_mul_left]
  exact ha.tsum_le_tsum h hs

/-- **Proved:** For decreasing linear restrictions on any source, a common
nonzero solution exists precisely when some fixed finite-dimensional subspace
contains a nonzero solution at every level.
**Intuition:** Bounded dimension of separate witnesses does not ensure this
common subspace. -/
@[unconditional]
theorem persistent_space_iff {K X V : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup V] [Module K V] (φ : X →ₗ[K] V)
    (L : ℕ → Submodule K V) (hl : Antitone L) :
    (∃ x : X, x ≠ 0 ∧ φ x ∈ ⨅ i, L i) ↔
    ∃ W : Submodule K X, FiniteDimensional K W ∧
      ∀ n, ∃ x : W, x ≠ 0 ∧ φ x ∈ L n := by
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨Submodule.span K {x}, inferInstance, fun n ↦
      ⟨⟨x,Submodule.subset_span (Set.mem_singleton x)⟩, ?_, (Submodule.mem_iInf _).mp h n⟩⟩
    exact fun e ↦ hx (congrArg Subtype.val e)
  · rintro ⟨W,hW,h⟩
    obtain ⟨n,hn⟩ := fixed_source_limit (φ.comp W.subtype) L hl
    obtain ⟨x,hx,hmem⟩ := h n
    refine ⟨x, fun e ↦ hx (Subtype.ext e), ?_⟩
    change x ∈ selmerSubmodule (φ.comp W.subtype) (⨅ i, L i)
    rw [← hn n le_rfl]
    exact hmem

end

end UniversalRelativityCert.Frontiers.InfiniteSheetLimits
