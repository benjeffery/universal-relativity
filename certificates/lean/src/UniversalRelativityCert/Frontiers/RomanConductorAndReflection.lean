import UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer
import UniversalRelativityCert.Arithmetic.PassivityAndSpectralSingularity
import UniversalRelativityCert.Frontiers.Hodge.W70kAllKAnalyticAndM110kTorsionTower

/-!
# Least return, sewing and positive transfer on Roman sheets

**Proved:** Pullback and primitive character symmetry force the weight to factor through
the order of the measured character. Positive decreasing weights yield a uniform spectral
bound when the order-two weight is strictly below the vacuum.
**Intuition:** Refinement can increase the sheet count without changing a mode's least return.

**Scope:** Finite sheets and diagonal transfers in their full character bases.
**Verification status:** Primitive symmetry, the ordering of weights and the choice
of transfer are additional tests. No smoothness or continuum field action is assumed.
-/

namespace UniversalRelativityCert.Frontiers.RomanConductorAndReflection

open Matrix
open scoped ComplexOrder
open UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation
open UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer
open UniversalRelativityCert.Arithmetic.PassivityAndSpectralSingularity

noncomputable section

private lemma measured_order (n : ℕ+) (q : State) (j : ℕ) :
    orderOf (read n q j) = (n : ℕ) / Nat.gcd n j := by
  have h := (native_character n q j).1
  have hf : IsOfFinOrder (root n) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, n.pos, h.pow_eq_one⟩
  rw [(native_character n q j).2.2.1, hf.orderOf_pow, ← h.eq_orderOf]

/-- Least period of the character evaluated at one circuit. -/
def conductor (n : ℕ+) (q : State) (j : ℕ) : ℕ+ :=
  ⟨orderOf (read n q j), by
    rw [measured_order]
    exact Nat.div_pos (Nat.le_of_dvd n.pos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ n.pos)⟩

/-- **Proved:** The least period is n/gcd(n,j), preserved by every pullback and
equal to one exactly for the constant character. -/
@[unconditional]
theorem period_law (n m : ℕ+) (q : State) (j : ℕ) :
    (conductor n q j : ℕ) = (n : ℕ) / Nat.gcd n j ∧
    conductor (n*m) q ((m : ℕ) * j) = conductor n q j ∧
    (conductor n q j = 1 ↔ (n : ℕ) ∣ j) := by
  refine ⟨measured_order n q j, ?_, ?_⟩
  · apply PNat.eq
    change orderOf (read (n*m) q ((m : ℕ)*j)) = orderOf (read n q j)
    have he : read (n*m) q ((m : ℕ)*j) = read (n*m) q j ^ (m : ℕ) := by
      rw [(native_character _ _ _).2.2.1, (native_character (n*m) q j).2.2.1,
        ← pow_mul, mul_comm j]
    rw [he, (native_character n q j).2.2.2.2]
  · rw [← PNat.coe_inj]
    change orderOf (read n q j) = 1 ↔ _
    rw [orderOf_eq_one_iff, (native_character n q j).2.2.2.1]

/-- **Proved:** Agreement under pullback and equal values on primitive characters
are necessary and sufficient for an order-only multiplier.
**Intuition:** The two requirements relate different levels and different generators
at the same level. Neither prescribes a numerical weight. -/
@[unconditional]
theorem conductor_iff (q : State) (a : ℕ+ → ℕ → ℝ) :
    ((∀ (n m : ℕ+) (j : ℕ), a (n*m) ((m : ℕ)*j) = a n j) ∧
      (∀ (n : ℕ+) (j : ℕ), Nat.Coprime n j → a n j = a n 1)) ↔
    ∀ (n : ℕ+) (j : ℕ), a n j = a (conductor n q j) 1 := by
  constructor
  · rintro ⟨hp, hs⟩ n j
    let d := conductor n q j
    let g : ℕ+ := ⟨Nat.gcd n j, Nat.gcd_pos_of_pos_left _ n.pos⟩
    have hd : (d : ℕ) = (n : ℕ) / Nat.gcd n j := measured_order n q j
    have hg : d*g = n := by
      apply PNat.eq
      rw [PNat.mul_coe, hd]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hj : (g : ℕ) * (j / g) = j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hc : Nat.Coprime d (j / g) := by
      rw [hd]
      exact Nat.coprime_div_gcd_div_gcd g.pos
    have he := hp d g (j / g)
    rw [hg, hj, hs d _ hc] at he
    exact he
  intro h
  constructor
  · intro n m j
    rw [h (n*m), (period_law n m q j).2.1, ← h n j]
  · intro n j hc
    have he : conductor n q j = n := by
      apply PNat.eq
      rw [(period_law n 1 q j).1, hc.gcd_eq_one, Nat.div_one]
    rw [h n j, he]

/-- **Proved:** Complete multiplicativity on primitive degrees and passivity
force a unique power law for the entire compatible family. -/
@[unconditional]
theorem passive_law (q : State) (a : ℕ+ → ℕ → ℝ)
    (hp : ∀ (n m : ℕ+) (j : ℕ), a (n*m) ((m : ℕ)*j) = a n j)
    (hs : ∀ (n : ℕ+) (j : ℕ), Nat.Coprime n j → a n j = a n 1)
    (ha : ∀ n, 0 < a n 1) (hm : ∀ n m, a (n*m) 1 = a n 1 * a m 1)
    (ho : Antitone (fun n ↦ a n 1)) :
    ∃! β : ℝ, 0 ≤ β ∧ ∀ n j, a n j = (conductor n q j : ℝ) ^ (-β) := by
  obtain ⟨β, ⟨hb, hw⟩, hu⟩ :=
    multiplicative_antitone_eq_rpow (w := fun n ↦ a n 1) ha hm ho
  refine ⟨β, ⟨hb, fun n j ↦ ((conductor_iff q a).mp ⟨hp, hs⟩ n j).trans (hw _)⟩, ?_⟩
  rintro γ ⟨hγ,h⟩
  apply hu
  refine ⟨hγ, fun n ↦ ?_⟩
  have he : conductor n q 1 = n := by
    apply PNat.eq
    rw [(period_law n 1 q 1).1, Nat.gcd_one_right, Nat.div_one]
  simpa only [he] using h n 1

/-- Transfer in the original sheet coordinates. -/
def op (n : ℕ+) (q : State) (w : ℕ+ → ℝ) :=
  modes n q * diagonal (fun j : Fin n ↦ (w (conductor n q j.val) : ℂ) / (n : ℂ)) *
    (modes n q)ᴴ

/-- **Proved:** Positive weights give a positive semidefinite sheet operator. Every
character is an eigenvector and its eigenvalue persists on every finer cover.
**Intuition:** The matrix retains distinct characters even when their rates agree. -/
@[unconditional]
theorem positive_operator (n : ℕ+) (q : State) (w : ℕ+ → ℝ) (hw : ∀ d, 0 ≤ w d) :
    (op n q w).PosSemidef ∧
    (∀ j : ℕ, j < (n : ℕ) →
      op n q w *ᵥ wave n q j = (w (conductor n q j) : ℂ) • wave n q j) ∧
    (∀ (m : ℕ+) (j : ℕ), j < (n : ℕ) →
      op (n*m) q w *ᵥ wave (n*m) q ((m : ℕ)*j) =
        (w (conductor n q j) : ℂ) • wave (n*m) q ((m : ℕ)*j)) := by
  have act (d : ℕ+) (j : ℕ) (hj : j < (d : ℕ)) :
      op d q w *ᵥ wave d q j = (w (conductor d q j) : ℂ) • wave d q j := by
    have hn : (d : ℂ) ≠ 0 := by exact_mod_cast d.ne_zero
    funext i
    change (op d q w * modes d q) i ⟨j,hj⟩ = _
    rw [op, Matrix.mul_assoc, sheet_orthogonality, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, Matrix.mul_diagonal, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [modes, wave]
    field_simp
  refine ⟨?_, act n, ?_⟩
  · apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_div]
    exact Complex.zero_le_real.mpr (div_nonneg (hw _) (by positivity))
  intro m j hj
  have hh : (m : ℕ) * j < ((n*m : ℕ+) : ℕ) := by
    rw [PNat.mul_coe, mul_comm (n : ℕ)]
    exact Nat.mul_lt_mul_of_pos_left hj m.pos
  rw [act (n*m) _ hh, (period_law n m q j).2.1]

/-- **Proved:** At any level an order-two sheet bounds the first excitation from
below in log energy for positive antitone weights. Equality is attained at level two.
**Intuition:** New prime powers cannot insert an arbitrarily low positive energy. -/
@[unconditional]
theorem uniform_gap (q : State) (w : ℕ+ → ℝ) (hw : ∀ d, 0 < w d) (ho : Antitone w)
    (h1 : w 1 = 1) (h2 : w 2 < 1) :
    0 < -Real.log (w 2) ∧ conductor 2 q 1 = 2 ∧
    ∀ n : ℕ+, ∀ j : ℕ,
      (w (conductor n q j) = 1 ↔ (n : ℕ) ∣ j) ∧
      (¬ (n : ℕ) ∣ j → -Real.log (w 2) ≤ -Real.log (w (conductor n q j))) := by
  have ht : conductor 2 q 1 = 2 := by
    apply PNat.eq
    rw [(period_law 2 1 q 1).1]
    decide
  refine ⟨neg_pos.mpr (Real.log_neg (hw 2) h2), ht, ?_⟩
  intro n j
  have low (h : ¬ (n : ℕ) ∣ j) : (2 : ℕ+) ≤ conductor n q j := by
    have he : (conductor n q j : ℕ) ≠ 1 :=
      fun e ↦ h ((period_law n 1 q j).2.2.mp (PNat.eq e))
    have := (conductor n q j).pos
    change 2 ≤ (conductor n q j : ℕ)
    omega
  refine ⟨⟨fun h ↦ by
    by_contra hnd
    exact (lt_of_le_of_lt (ho (low hnd)) h2).ne h, fun h ↦ ?_⟩,
    fun h ↦ neg_le_neg (Real.log_le_log (hw _) (ho (low h)))⟩
  rw [(period_law n 1 q j).2.2.mpr h, h1]

/-- Time in the order model, in units where a return of order d costs log d. -/
def rate (t : ℝ) (d : ℕ+) := Real.exp (-t * Real.log (d : ℝ))

/-- **Proved:** The order transfer sews in time, including time zero. -/
@[unconditional]
theorem time_sewing (n : ℕ+) (q : State) (t u : ℝ) :
    op n q (rate 0) = 1 ∧
    op n q (rate t) * op n q (rate u) = op n q (rate (t+u)) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  have h (s : ℝ) :
      op n q (rate s) * modes n q =
        modes n q * diagonal (fun j : Fin n ↦ (rate s (conductor n q j.val) : ℂ)) := by
    ext i j
    rw [op, Matrix.mul_assoc, sheet_orthogonality, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, Matrix.mul_diagonal, Matrix.mul_diagonal, smul_eq_mul]
    field_simp
  have hdet := (exact_covolume n q (by norm_num : (0:ℝ) < 1/2) (by norm_num)).1
  have cancel (A B : Matrix (Fin n) (Fin n) ℂ) (he : A * modes n q = B * modes n q) :
      A = B := by
    have hc := congrArg (fun C ↦ C * (modes n q)⁻¹) he
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.mul_one] using hc
  constructor
  · apply cancel
    rw [h]
    simp [rate]
  apply cancel
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal,
    h]
  congr 2
  funext j
  simp [rate, add_mul, Real.exp_add, mul_comm]

/-- **Proved:** The time-reflected two-point matrix for any list of actual sheet
insertions at arbitrary times is positive semidefinite with complex coefficients.
**Intuition:** Reflection reverses time and takes the adjoint of the entire history.
This tests single insertions, without asserting positivity on a path algebra. -/
@[unconditional]
theorem reflection (n : ℕ+) (q : State) {k : ℕ} (x : Fin k → Fin n) (t : Fin k → ℝ) :
    (of (fun i j ↦ op n q (rate (t i + t j)) (x i) (x j))).PosSemidef := by
  let V : Matrix (Fin k) (Fin n) ℂ := fun i l ↦ op n q (rate (t i)) (x i) l
  have hp (s : ℝ) : (op n q (rate s)).PosSemidef :=
    (positive_operator n q (rate s) (fun _ ↦ (Real.exp_pos _).le)).1
  have he : of (fun i j ↦ op n q (rate (t i + t j)) (x i) (x j)) = V * Vᴴ := by
    ext i j
    rw [of_apply, ← (time_sewing n q (t i) (t j)).2, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.conjTranspose_apply]
    have e := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A l (x j)) (hp (t j)).1.eq
    change star (op n q (rate (t j)) (x j) l) = _ at e
    simp only [V, e]
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose V

/-- **Proved:** The order model has sharp log gap t log 2 on the whole tower. -/
@[unconditional]
theorem rate_gap (q : State) {t : ℝ} (ht : 0 < t) :
    -Real.log (rate t (conductor 2 q 1)) = t * Real.log 2 ∧
    ∀ n : ℕ+, ∀ j : ℕ, ¬ (n : ℕ) ∣ j →
      t * Real.log 2 ≤ -Real.log (rate t (conductor n q j)) := by
  have ho : Antitone (rate t) := by
    intro i j hij
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (Real.log_le_log (by positivity : (0:ℝ) < (i : ℝ))
      (by exact_mod_cast hij)) (by linarith)
  have h1 : rate t 1 = 1 := by simp [rate]
  have h2 : rate t 2 < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (by linarith) (Real.log_pos (by norm_num))
  have h := uniform_gap q (rate t) (fun _ ↦ Real.exp_pos _) ho h1 h2
  have he : -Real.log (rate t 2) = t * Real.log 2 := by simp [rate]
  exact ⟨by rw [h.2.1, he], fun n j hj ↦ he.ge.trans ((h.2.2 n j).2 hj)⟩

open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
open UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes
open UniversalRelativityCert.Frontiers.Hodge.W70kAllKAnalyticAndM110kTorsionTower

/-- The joint product when six entries are priced independently, before imposing
the integer Hodge relations. -/
def price (n : ℕ+) (q : State) (a : Fin 6 → ℕ) : ℕ :=
  ∏ i, (conductor n q (a i) : ℕ)

/-- **Proved:** The two character lists at 110k agree modulo the paper's integral
relation span at every depth. Their products of measured orders differ by 55/4.
**Intuition:** Multiplying individual order weights cannot price this quotient. -/
@[unconditional]
theorem hodge_obstruction (k : ℕ+) (q : State) :
    let A := fun i ↦ (k : ℕ) * orbA110 i
    let B := fun i ↦ (k : ℕ) * orbB110 i
    charVecModZ (110 * k) A - charVecModZ (110 * k) B ∈ m110kHDSpanZ k ∧
    4 * price (110*k) q A = 55 * price (110*k) q B ∧
    price (110*k) q A ≠ price (110*k) q B := by
  intro A B
  have fold (a : Fin 6 → ℕ) :
      price (110*k) q (fun i ↦ (k : ℕ)*a i) =
        ∏ i, 110 / Nat.gcd 110 (a i) := by
    unfold price
    apply Finset.prod_congr rfl
    intro i _
    rw [(period_law 110 k q (a i)).2.1, (period_law 110 k q (a i)).1]
    rfl
  refine ⟨(m110k_all_four_identities_lifted k.pos).1, ?_⟩
  dsimp only [A, B]
  rw [fold, fold]
  decide

open UniversalRelativityCert.Frontiers.RomanSurfaceTropeCirclesPinchesAndWeilRankSchur

/-- Log energy of an actual character, including the constant one. -/
def energy (n : ℕ+) (q : State) (j : ℕ) := Real.log (conductor n q j : ℝ)

/-- **Proved:** The only energy zero is the constant character. With that character
removed, the existing BSD comparison has a rank-independent lower bound for any
positive weights. Each retained mode is a measured character.
**Intuition:** Raising the cover alone cannot produce extra zero modes in this model. -/
@[unconditional]
theorem bsd_nonconstant (n : ℕ+) (q : State) :
    (∀ j : ℕ, energy n q j = 0 ↔ (n : ℕ) ∣ j) ∧
    (∀ w : Fin ((n : ℕ)-1) → ℝ, (∀ i, 0 < w i) →
      ∀ f0 : ℝ, ∀ f : Fin ((n : ℕ)-1) → ℝ,
        Real.log 2 ^ 2 * bsdA 0 w f0 f ≤
          bsdB w (fun i ↦ energy n q (i.val+1)) f) := by
  have lo (j : ℕ) (hj : ¬ (n : ℕ) ∣ j) : Real.log 2 ≤ energy n q j := by
    have h := (rate_gap q (by norm_num : (0:ℝ) < 1)).2 n j hj
    simpa [rate, energy] using h
  constructor
  · intro j
    constructor
    · intro h
      by_contra hnd
      exact (Real.log_pos (by norm_num : (1:ℝ) < 2)).not_ge (h ▸ lo j hnd)
    intro hj
    rw [energy, (period_law n 1 q j).2.2.mpr hj]
    simp
  intro w hw
  apply (bsd_weil_schur_rank_bound_and_gap_dichotomy _ 0 w _ le_rfl hw).2.2.2.1 _ rfl
  intro i
  have hnd : ¬ (n : ℕ) ∣ i.val + 1 :=
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact pow_le_pow_left₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le (lo _ hnd) _

/-- The real diagonal form in the measured mode basis. -/
def spectralForm (n : ℕ+) (q : State) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun j ↦ rate t (conductor n q j.val))

/-- **Proved:** In the existing Schur perturbation test, an insertion on the first
primitive mode has exact threshold 2δ² ≤ n⁻ᵗ. This holds on the diagonal order form.
**Intuition:** Increasing the conductor improves sensitivity only if the coupling to
the new mode persists. No arithmetic zero has been used to supply this coupling. -/
@[unconditional]
theorem schur_threshold (n : ℕ+) (hn : 1 < (n : ℕ)) (q : State) (t δ : ℝ) :
    (∀ x, 0 ≤ Qoff (spectralForm n q t) (Pi.single (⟨1,hn⟩ : Fin n) 1) δ x) ↔
       2 * δ ^ 2 ≤ rate t n := by
  let j : Fin n := ⟨1,hn⟩
  have hj : conductor n q j.val = n := by
    apply PNat.eq
    rw [(period_law n 1 q j.val).1]
    simp [j]
  have he (x : Fin n → ℝ) :
      Qoff (spectralForm n q t) (Pi.single j 1) δ x =
        (∑ i : Fin n, rate t (conductor n q i.val) * x i ^ 2) - 2 * δ^2 * x j ^ 2 := by
    rw [Qoff, single_dotProduct, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [spectralForm, Matrix.mulVec_diagonal]
    ring
  constructor
  · intro h
    have hh := h (Pi.single j 1)
    rw [he] at hh
    simpa [Pi.single_apply, hj, ← sub_nonneg] using hh
  intro h x
  rw [he, sub_nonneg]
  have hs := Finset.single_le_sum (f := fun i : Fin n ↦
    rate t (conductor n q i.val) * x i ^ 2)
    (fun i _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Finset.mem_univ j)
  rw [hj] at hs
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hs

/-! ## Completion in the orthonormal character norm -/

open scoped NNReal ENNReal

/-- Only measured phases, with equal characters across different levels counted once.
This indexes the spectral space, leaving the underlying histories untouched. -/
def Labels (q : State) := {z : ℂ // ∃ (n : ℕ+) (j : ℕ), read n q j = z}

def label (q : State) (n : ℕ+) (j : ℕ) : Labels q := ⟨read n q j, n, j, rfl⟩

abbrev Space (q : State) := lp (fun _ : Labels q ↦ ℂ) 2

def vac (q : State) := label q 1 0

private lemma vac_val (q : State) : (vac q).val = 1 :=
  (native_character _ _ _).2.2.2.1.mpr (dvd_zero _)

def degree {q : State} (z : Labels q) : ℕ+ := ⟨orderOf z.val, by
  obtain ⟨n, j, h⟩ := z.property
  rw [← h]
  exact (conductor n q j).pos⟩

private lemma bounded (t : ℝ≥0) (d : ℕ+) : rate t d ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.property)
    (Real.log_nonneg (by exact_mod_cast d.pos : (1:ℝ) ≤ (d:ℝ)))

private lemma coord_bound (t : ℝ≥0) (d : ℕ+) (x : ℂ) :
    ‖(rate t d : ℂ) * x‖ ≤ ‖x‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ rate t d from (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (norm_nonneg _) (bounded t d)

/-- The contraction on the Hilbert completion of the measured character basis. -/
def evolve (q : State) (t : ℝ≥0) : Space q →L[ℂ] Space q :=
  let L : Space q →ₗ[ℂ] Space q :=
    { toFun := fun x ↦ ⟨fun z ↦ (rate t (degree z) : ℂ) * x z,
        (lp.memℓp x).mono' (fun z ↦ coord_bound t (degree z) (x z))⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext z
        change _ * (x z + y z) = _ * x z + _ * y z
        ring
      map_smul' := by
        intro c x
        apply lp.ext
        funext z
        change _ * (c * x z) = c * (_ * x z)
        ring }
  L.mkContinuous 1 (fun x ↦ by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (fun z ↦ coord_bound t (degree z) (x z)))

private lemma coord (q : State) (t : ℝ≥0) (x : Space q) (z : Labels q) :
    evolve q t x z = (rate t (degree z) : ℂ) * x z := rfl

/-- **Proved:** The completion identifies the lifted character with the original
one and acts on every such coefficient by the finite eigenvalue. Time adds exactly. -/
@[unconditional]
theorem completed_action (q : State) (t u : ℝ≥0) (x : Space q) :
    (∀ (n m : ℕ+) (j : ℕ),
      label q (n*m) ((m : ℕ)*j) = label q n j ∧
      evolve q t x (label q n j) = (rate t (conductor n q j) : ℂ) * x (label q n j)) ∧
    evolve q 0 x = x ∧ evolve q (t+u) x = evolve q t (evolve q u x) ∧
    ‖evolve q t x‖ ≤ ‖x‖ := by
  refine ⟨?_, ?_, ?_, lp.norm_mono (by norm_num) (fun z ↦ coord_bound t (degree z) (x z))⟩
  · intro n m j
    refine ⟨Subtype.ext ?_, rfl⟩
    change read (n*m) q ((m : ℕ)*j) = read n q j
    rw [← (native_character n q j).2.2.2.2 m, (native_character (n*m) q _).2.2.1,
      (native_character (n*m) q j).2.2.1, ← pow_mul, mul_comm j]
  · apply lp.ext
    funext z
    simp [coord, rate]
  · apply lp.ext
    funext z
    simp only [coord, rate, NNReal.coe_add, neg_add, add_mul, Real.exp_add, Complex.ofReal_mul]
    ring

/-- **Proved:** Uniform decay on the vacuum complement holds for arbitrary square
summable coefficients. The order-two character attains the bound exactly.
**Intuition:** The gap survives completion even though no finite cover is retained as
a preferred cutoff. This is the order model in its character norm. -/
@[unconditional]
theorem completed_gap (q : State) (t : ℝ≥0) :
    (∀ x : Space q, x (vac q) = 0 → ‖evolve q t x‖ ≤ rate t 2 * ‖x‖) ∧
    ∃ x : Space q, x (vac q) = 0 ∧ ‖x‖ = 1 ∧ ‖evolve q t x‖ = rate t 2 := by
  constructor
  · intro x hx
    have hp : 0 < rate t 2 := Real.exp_pos _
    rw [← Real.norm_of_nonneg hp.le, ← Complex.norm_real, ← norm_smul]
    apply lp.norm_mono (by norm_num)
    intro z
    rw [coord, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases he : z = vac q
    · simp [he, hx]
    have hd : (2 : ℕ) ≤ (degree z : ℕ) := by
      have hne : (degree z : ℕ) ≠ 1 := by
        intro e
        apply he
        apply Subtype.ext
        rw [vac_val]
        exact orderOf_eq_one_iff.mp e
      have := (degree z).pos
      omega
    have hle : rate t (degree z) ≤ rate t 2 :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (Real.log_le_log (by norm_num : (0:ℝ) < ↑(↑(2:ℕ+) : ℕ)) (by exact_mod_cast hd))
        (neg_nonpos.mpr t.property))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (show 0 ≤ rate t (degree z) from (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  classical
  let z := label q 2 1
  have hne : vac q ≠ z := by
    intro e
    have he := (native_character 2 q 1).2.2.2.1.mp
      (show z.val = 1 from e ▸ vac_val q)
    exact (by decide : ¬ (↑(2:ℕ+) : ℕ) ∣ 1) he
  have hd : degree z = 2 := by
    change conductor 2 q 1 = 2
    apply PNat.eq
    rw [(period_law 2 1 q 1).1]
    decide
  let v : Space q := lp.single 2 z 1
  have hv : ‖v‖ = 1 := by rw [lp.norm_single (by norm_num), norm_one]
  have he : evolve q t v = (rate t 2 : ℂ) • v := by
    apply lp.ext
    funext i
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = z
    · subst i
      simp [coord, hd]
    · simp [coord, v, lp.single_apply, hi]
  refine ⟨v, by simp [v, lp.single_apply, hne], hv, ?_⟩
  rw [he, norm_smul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ rate t 2 from (Real.exp_pos _).le)]

/-- **Proved:** The contraction semigroup is strongly continuous, including at time
zero, on the entire Hilbert space of measured characters.
**Intuition:** The estimate is by a summable tail depending on the state. -/
@[unconditional]
theorem strong_continuity (q : State) (x : Space q) :
    Continuous (fun t : ℝ≥0 ↦ evolve q t x) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hx : Summable (fun z ↦ ‖x z‖ ^ 2) := by
    simpa using (lp.memℓp x).summable hp
  apply continuous_iff_continuousAt.mpr
  intro a
  let F (z : Labels q) (t : ℝ≥0) := ‖evolve q t x z - evolve q a x z‖ ^ 2
  have hh : Continuous (fun t ↦ ∑' z, F z t) := by
    apply continuous_tsum (u := fun z ↦ 4 * ‖x z‖ ^ 2) _ (hx.mul_left 4)
    · intro z t
      have hle : ‖evolve q t x z - evolve q a x z‖ ≤ ‖x z‖ + ‖x z‖ :=
        (norm_sub_le _ _).trans (add_le_add (coord_bound t (degree z) (x z))
          (coord_bound a (degree z) (x z)))
      unfold F
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (by nlinarith)
    · intro z
      simp only [F, coord, rate]
      fun_prop
  have hc : Continuous (fun t ↦ ‖evolve q t x - evolve q a x‖) := by
    convert hh.sqrt using 1
    funext t
    rw [← Real.sqrt_sq (norm_nonneg (evolve q t x - evolve q a x))]
    congr 1
    simpa [F, lp.coeFn_sub] using lp.norm_rpow_eq_tsum hp (evolve q t x - evolve q a x)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa [ContinuousAt] using hc.continuousAt (x := a)

end

end UniversalRelativityCert.Frontiers.RomanConductorAndReflection
