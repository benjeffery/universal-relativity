import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic
import UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface
import UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
import UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1

/-!
# Roman Surface Trope Circles, Pinch Points, Intrinsic `{1/2, 1/3}` Ratios & Weil/Schur Bounds

**Proved:** Unconditional (`𝒱 = ∅`) certificate with four stages:
1. **Trope circles & pinch points (`roman_surface_four_trope_circles_and_six_pinches`):** the four
   sign planes `tropeSign i · n = 0` (sign vectors with entry product `1`) are mapped by `romanMap`
   into the affine planes `tropeSign i · p = -1/2` on the sphere `p · p = 1/4`; the six explicit
   unit axes `pinchAxis k` map to the six points `±(1/2) e_j`; and trope planes and pinch axes form
   a `(4₃, 6₂)` incidence configuration.
2. **Intrinsic ratios & `D₃` (`roman_surface_intrinsic_type_iii1_and_d3_roots`):** distinct trope
   normals have `|u · v| = 1/3` (`rp2Ratio = 1/2`); distinct pinch axes are orthogonal within a
   coordinate pair (`rp2Ratio = 1`) and otherwise have `|u · v| = 1/2` (`rp2Ratio = 1/3`); the
   resulting alternating sequence `romanSingSeq` equals `twoThreeSeq`, hence inherits the existing
   `vacuumOverlapProd → 0` and dense-ratio-set theorems; three scaled pinch axes have Gram matrix
   `d3Gram` (symmetric, `det = 4`, the `D₃ = A₃` Cartan matrix in a non-standard ordering).
3. **Abstract BSD-type rank form (`bsd_weil_schur_rank_bound_and_gap_dichotomy`):** for the
   diagonal forms `bsdA r w f0 f = r f0² + Σ w_j f_j²`, `bsdB w γ f = Σ w_j γ_j² f_j²` with
   `w_j > 0`, proves the floor `r ≤ bsdA r w 1 f` with equality iff `f = 0`, nondegeneracy of
   `bsdB` when all `γ_j ≠ 0`, a spectral gap `m · bsdA ≤ bsdB` when `r = 0`, and an exact zero mode
   when `r > 0`.
4. **Abstract GRH-type Schur threshold (`grh_offline_schur_instability_threshold`):** for a
   positive-definite symmetric `A` with right inverse `Ainv` and `w ≠ 0`, with
   `s = w · Ainv w`, proves `s > 0`, the Cauchy–Schwarz bound `(w · x)² ≤ s (x · A x)`, the exact
   threshold `(∀ x, Qoff δ x ≥ 0) ↔ 2 δ² s ≤ 1`, and the explicit negative witness `x = Ainv w`.
5. **Master (`roman_surface_trope_circles_pinches_and_weil_rank_schur_master`)** bundles 1–4.

**Intuition:** The singular geometry of Steiner's Roman surface (four tangent trope circles and six
pinch points) itself supplies the two angles `arccos(1/3)` and `arccos(1/2)` whose Boltzmann
ratios `{1/2, 1/3}` drive the two-prime Type `III₁` factor, while Parts 3–4 isolate the finite
dimensional rank-one/Schur-complement mechanism behind Weil-positivity style gap arguments.

* **Inputs:** The axes are represented by unit vectors in `ℝ³` up to sign, with the map `romanMap`.
* **Scope:** Parts 1–2 use the specific coordinate realisation of the Roman surface in `ℝ³`
  (four sign trope planes, six explicit pinch representatives, three chosen pinch axes for the
  `D₃` Gram witness). Parts 3–4 treat diagonal and positive-definite quadratic forms in finite
  dimensions, with `r`, `w`, `γ`, `A` and `δ` as parameters.
* **Verification status:** All theorems are unconditional (`𝒱 = ∅`) from standard Lean kernel
  foundations. The geometric comparison uses a trope/pinch alternation and a `D₃` frame.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Frontiers.RomanSurfaceTropeCirclesPinchesAndWeilRankSchur

open scoped BigOperators Matrix
open Matrix Filter Topology
open UniversalRelativityCert.FoundingObject.DegreeTwoObserverSpaceAndRomanSurface (romanMap)
open UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1
  (dot3 IsUnitAxis rp2Ratio)
open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
  (FockConfig globalModRatio vacuumOverlapProd twoThreeSeq
   araki_woods_two_prime_type_iii1_vs_single_prime_control)

/-! ## Part 1: Trope circles, pinch points and the `(4₃, 6₂)` incidence -/

/-- The four trope sign vectors (each with entry product `1`). -/
def tropeSign : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- Integer version of `tropeSign`. -/
def tropeSignInt : Fin 4 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- Unit trope normals `tropeSign i / √3`. -/
noncomputable def tropeNormal (i : Fin 4) (j : Fin 3) : ℝ :=
  tropeSign i j / Real.sqrt 3

/-- Pinch scale `r = 1 / √2`. -/
noncomputable def pinchR : ℝ := 1 / Real.sqrt 2

/-- Six unit pinch axes, paired by coordinate plane `(k / 2 = 0, 1, 2)`. -/
noncomputable def pinchAxis : Fin 6 → Fin 3 → ℝ :=
  ![![0, pinchR, -pinchR], ![0, pinchR, pinchR], ![-pinchR, 0, pinchR],
    ![pinchR, 0, pinchR], ![pinchR, -pinchR, 0], ![pinchR, pinchR, 0]]

/-- Integer sign pattern of `pinchAxis` (`pinchAxis = pinchR • pinchSignInt`). -/
def pinchSignInt : Fin 6 → Fin 3 → ℤ :=
  ![![0, 1, -1], ![0, 1, 1], ![-1, 0, 1], ![1, 0, 1], ![1, -1, 0], ![1, 1, 0]]

/-- The six pinch points `romanMap (pinchAxis k)` on the coordinate axes. -/
noncomputable def pinchImage : Fin 6 → Fin 3 → ℝ :=
  ![![-1 / 2, 0, 0], ![1 / 2, 0, 0], ![0, -1 / 2, 0], ![0, 1 / 2, 0],
    ![0, 0, -1 / 2], ![0, 0, 1 / 2]]

/-- Integer dot product on `ℤ³`. -/
def dotZ (u v : Fin 3 → ℤ) : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private lemma tropeSign_eq (i : Fin 4) (j : Fin 3) : tropeSign i j = (tropeSignInt i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [tropeSign, tropeSignInt]

private lemma pinchAxis_eq (k : Fin 6) (j : Fin 3) :
    pinchAxis k j = pinchR * (pinchSignInt k j : ℝ) := by
  fin_cases k <;> fin_cases j <;> simp [pinchAxis, pinchSignInt]

private lemma tropeSign_fun (i : Fin 4) :
    tropeSign i = fun j => (1 : ℝ) * (tropeSignInt i j : ℝ) := by
  funext j; rw [tropeSign_eq]; ring

private lemma tropeNormal_fun (i : Fin 4) :
    tropeNormal i = fun j => (1 / Real.sqrt 3) * (tropeSignInt i j : ℝ) := by
  funext j; rw [tropeNormal, tropeSign_eq]; ring

private lemma pinchAxis_fun (k : Fin 6) :
    pinchAxis k = fun j => pinchR * (pinchSignInt k j : ℝ) := by
  funext j; exact pinchAxis_eq k j

private lemma dot3_scaled (a b : ℝ) (u v : Fin 3 → ℤ) :
    dot3 (fun j => a * (u j : ℝ)) (fun j => b * (v j : ℝ)) = a * b * (dotZ u v : ℝ) := by
  simp only [dot3, Fin.sum_univ_three, dotZ]; push_cast; ring

private lemma inv_sqrt3_sq : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 : ℝ) / 3 := by
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]

private lemma pinchR_sq : pinchR * pinchR = (1 : ℝ) / 2 := by
  rw [pinchR, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]

private lemma pinchR_ne : pinchR ≠ 0 := by
  rw [pinchR]; positivity

private lemma dot3_tropeNormal (i j : Fin 4) :
    dot3 (tropeNormal i) (tropeNormal j) =
      (1 / 3) * (dotZ (tropeSignInt i) (tropeSignInt j) : ℝ) := by
  rw [tropeNormal_fun, tropeNormal_fun, dot3_scaled, inv_sqrt3_sq]

private lemma dot3_pinchAxis (a b : Fin 6) :
    dot3 (pinchAxis a) (pinchAxis b) =
      (1 / 2) * (dotZ (pinchSignInt a) (pinchSignInt b) : ℝ) := by
  rw [pinchAxis_fun, pinchAxis_fun, dot3_scaled, pinchR_sq]

private lemma dot3_trope_pinch (i : Fin 4) (k : Fin 6) :
    dot3 (tropeSign i) (pinchAxis k) =
      pinchR * (dotZ (tropeSignInt i) (pinchSignInt k) : ℝ) := by
  rw [tropeSign_fun, pinchAxis_fun, dot3_scaled, one_mul]

private lemma trope_int_self : ∀ i : Fin 4, dotZ (tropeSignInt i) (tropeSignInt i) = 3 := by
  decide

private lemma trope_int_dist :
    ∀ i j : Fin 4, i ≠ j → dotZ (tropeSignInt i) (tropeSignInt j) = -1 := by
  decide

private lemma pinch_int_self : ∀ k : Fin 6, dotZ (pinchSignInt k) (pinchSignInt k) = 2 := by
  decide

private lemma pinch_int_pairs : ∀ a b : Fin 6, a ≠ b →
    (a.val / 2 = b.val / 2 → dotZ (pinchSignInt a) (pinchSignInt b) = 0) ∧
    (a.val / 2 ≠ b.val / 2 → dotZ (pinchSignInt a) (pinchSignInt b) = 1 ∨
      dotZ (pinchSignInt a) (pinchSignInt b) = -1) := by
  decide

private lemma incidence_int_rows : ∀ i : Fin 4,
    (Finset.univ.filter
      (fun k : Fin 6 => dotZ (tropeSignInt i) (pinchSignInt k) = 0)).card = 3 := by
  decide

private lemma incidence_int_cols : ∀ k : Fin 6,
    (Finset.univ.filter
      (fun i : Fin 4 => dotZ (tropeSignInt i) (pinchSignInt k) = 0)).card = 2 := by
  decide

private lemma trope_pinch_zero_iff (i : Fin 4) (k : Fin 6) :
    dot3 (tropeSign i) (pinchAxis k) = 0 ↔ dotZ (tropeSignInt i) (pinchSignInt k) = 0 := by
  rw [dot3_trope_pinch, mul_eq_zero, Int.cast_eq_zero]
  exact ⟨fun h => h.resolve_left pinchR_ne, fun h => Or.inr h⟩

/-- Algebraic core of the trope circles: `Σ a = 0`, `Σ a² = 1` force `e₂ = -1/2` and
`Σ (a_i a_j)² = 1/4`. -/
private lemma circle_alg (a0 a1 a2 : ℝ) (h : a0 + a1 + a2 = 0)
    (hu : a0 * a0 + a1 * a1 + a2 * a2 = 1) :
    a1 * a2 + a2 * a0 + a0 * a1 = -1 / 2 ∧
      (a1 * a2) * (a1 * a2) + (a2 * a0) * (a2 * a0) + (a0 * a1) * (a0 * a1) = 1 / 4 := by
  have he2 : a1 * a2 + a2 * a0 + a0 * a1 = -1 / 2 := by
    linear_combination (a0 + a1 + a2) / 2 * h - 1 / 2 * hu
  refine ⟨he2, ?_⟩
  linear_combination (a1 * a2 + a2 * a0 + a0 * a1 - 1 / 2) * he2 + (-2 * a0 * a1 * a2) * h

/--
**Proved:** For each of the four sign vectors `tropeSign i` and every unit `n` with
`tropeSign i · n = 0`, `p = romanMap n` satisfies `tropeSign i · p = -1/2` and `p · p = 1/4`;
the six `pinchAxis k` are unit axes with `romanMap (pinchAxis k) = pinchImage k = ±(1/2) e_j`; each
trope plane contains exactly `3` pinch axes and each pinch axis lies on exactly `2` trope planes.

**Intuition:** These are the four trope conics (circles where tangent planes touch the Roman
surface) and the six pinch points terminating the three double lines, arranged as a `(4₃, 6₂)`
tetrahedral configuration.
-/
@[unconditional]
theorem roman_surface_four_trope_circles_and_six_pinches :
    (∀ i : Fin 4, tropeSign i 0 * tropeSign i 1 * tropeSign i 2 = 1) ∧
    (∀ i : Fin 4, IsUnitAxis (tropeNormal i)) ∧
    (∀ (i : Fin 4) (n : Fin 3 → ℝ), IsUnitAxis n → dot3 (tropeSign i) n = 0 →
      tropeSign i 0 * romanMap n 0 + tropeSign i 1 * romanMap n 1 +
          tropeSign i 2 * romanMap n 2 = -1 / 2 ∧
        dot3 (romanMap n) (romanMap n) = 1 / 4) ∧
    (∀ k : Fin 6, IsUnitAxis (pinchAxis k)) ∧
    (∀ k : Fin 6, romanMap (pinchAxis k) = pinchImage k) ∧
    (∀ i : Fin 4, (Finset.univ.filter
      (fun k : Fin 6 => dot3 (tropeSign i) (pinchAxis k) = 0)).card = 3) ∧
    (∀ k : Fin 6, (Finset.univ.filter
      (fun i : Fin 4 => dot3 (tropeSign i) (pinchAxis k) = 0)).card = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [tropeSign]
  · intro i
    rw [IsUnitAxis, dot3_tropeNormal, trope_int_self]; norm_num
  · intro i n hu h
    simp only [IsUnitAxis, dot3, Fin.sum_univ_three] at hu h ⊢
    simp only [romanMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    fin_cases i <;> simp [tropeSign] at h ⊢
    · obtain ⟨h1, h2⟩ := circle_alg (n 0) (n 1) (n 2) (by linear_combination h)
        (by linear_combination hu)
      exact ⟨by linear_combination h1, by linear_combination h2⟩
    · obtain ⟨h1, h2⟩ := circle_alg (n 0) (-n 1) (-n 2) (by linear_combination h)
        (by linear_combination hu)
      exact ⟨by linear_combination h1, by linear_combination h2⟩
    · obtain ⟨h1, h2⟩ := circle_alg (-n 0) (n 1) (-n 2) (by linear_combination h)
        (by linear_combination hu)
      exact ⟨by linear_combination h1, by linear_combination h2⟩
    · obtain ⟨h1, h2⟩ := circle_alg (-n 0) (-n 1) (n 2) (by linear_combination h)
        (by linear_combination hu)
      exact ⟨by linear_combination h1, by linear_combination h2⟩
  · intro k
    rw [IsUnitAxis, dot3_pinchAxis, pinch_int_self]; norm_num
  · intro k
    have hs := pinchR_sq
    fin_cases k <;> (ext j; fin_cases j) <;>
      simp [romanMap, pinchAxis, pinchImage] <;>
      first
        | linear_combination hs
        | linear_combination (-2 : ℝ) * hs
        | linear_combination (2 : ℝ) * hs
        | linear_combination (-1 : ℝ) * hs
  · intro i
    rw [← incidence_int_rows i]
    congr 1
    exact Finset.filter_congr fun k _ => trope_pinch_zero_iff i k
  · intro k
    rw [← incidence_int_cols k]
    congr 1
    exact Finset.filter_congr fun i _ => trope_pinch_zero_iff i k

/-! ## Part 2: Intrinsic `{1/2, 1/3}` ratios, Type `III₁` transfer and the `D₃` Gram witness -/

/-- Alternating Roman-singularity sequence: trope ratio on even sites, pinch ratio on odd. -/
noncomputable def romanSingSeq (k : ℕ) : ℝ :=
  if Even k then rp2Ratio (tropeNormal 0) (tropeNormal 1)
  else rp2Ratio (pinchAxis 0) (pinchAxis 2)

/-- `D₃ = A₃` Cartan/Gram matrix (in the ordering of `d3Idx`). -/
def d3Gram : Matrix (Fin 3) (Fin 3) ℤ := !![2, -1, -1; -1, 2, 0; -1, 0, 2]

/-- Pinch axes used for the `D₃` witness: `k = 4, 0, 1`. -/
def d3Idx : Fin 3 → Fin 6 := ![4, 0, 1]

private lemma trope_pair (i j : Fin 4) (hij : i ≠ j) :
    |dot3 (tropeNormal i) (tropeNormal j)| = 1 / 3 ∧
      rp2Ratio (tropeNormal i) (tropeNormal j) = 1 / 2 := by
  have habs : |dot3 (tropeNormal i) (tropeNormal j)| = 1 / 3 := by
    rw [dot3_tropeNormal, trope_int_dist i j hij]; norm_num [abs_of_neg]
  refine ⟨habs, ?_⟩
  rw [rp2Ratio, habs]; norm_num

private lemma pinch_pair (a b : Fin 6) (hab : a ≠ b) :
    (a.val / 2 = b.val / 2 →
      dot3 (pinchAxis a) (pinchAxis b) = 0 ∧ rp2Ratio (pinchAxis a) (pinchAxis b) = 1) ∧
    (a.val / 2 ≠ b.val / 2 →
      |dot3 (pinchAxis a) (pinchAxis b)| = 1 / 2 ∧
        rp2Ratio (pinchAxis a) (pinchAxis b) = 1 / 3) := by
  obtain ⟨hsame, hdiff⟩ := pinch_int_pairs a b hab
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hz : dot3 (pinchAxis a) (pinchAxis b) = 0 := by
      rw [dot3_pinchAxis, hsame h]; norm_num
    refine ⟨hz, ?_⟩
    rw [rp2Ratio, hz]; norm_num
  · have habs : |dot3 (pinchAxis a) (pinchAxis b)| = 1 / 2 := by
      rw [dot3_pinchAxis]
      rcases hdiff h with h1 | h1 <;> rw [h1] <;> norm_num [abs_of_neg]
    refine ⟨habs, ?_⟩
    rw [rp2Ratio, habs]; norm_num

private lemma sqrt2_smul_pinchAxis (k : Fin 6) :
    Real.sqrt 2 • pinchAxis k = fun j => (1 : ℝ) * (pinchSignInt k j : ℝ) := by
  funext j
  have h2 : Real.sqrt 2 * pinchR = 1 := by
    rw [pinchR]; field_simp
  rw [Pi.smul_apply, smul_eq_mul, pinchAxis_eq, ← mul_assoc, h2]

private lemma d3Gram_entries : ∀ a b : Fin 3,
    d3Gram a b = dotZ (pinchSignInt (d3Idx a)) (pinchSignInt (d3Idx b)) := by
  intro a b; fin_cases a <;> fin_cases b <;> rfl

/--
**Proved:** Distinct trope normals satisfy `|u · v| = 1/3`, `rp2Ratio = 1/2`; distinct pinch axes
in the same coordinate pair are orthogonal (`rp2Ratio = 1`), otherwise `|u · v| = 1/2`,
`rp2Ratio = 1/3`; `romanSingSeq = twoThreeSeq`, so `vacuumOverlapProd romanSingSeq → 0` and the
realised `globalModRatio romanSingSeq` values are dense in `(0, ∞)`; and `d3Gram` is symmetric
with `det = 4` and equals the Gram matrix of `√2 • pinchAxis k` for `k = 4, 0, 1`.

**Intuition:** The Roman surface's own singular strata (trope circles and pinch points) supply the
two angles whose Boltzmann ratios `{1/2, 1/3}` give a Type `III₁` factor, and the pinch axes span a
`D₃ = A₃` root frame. The sequence alternates by construction.
-/
@[unconditional]
theorem roman_surface_intrinsic_type_iii1_and_d3_roots :
    (∀ i j : Fin 4, i ≠ j →
      |dot3 (tropeNormal i) (tropeNormal j)| = 1 / 3 ∧
        rp2Ratio (tropeNormal i) (tropeNormal j) = 1 / 2) ∧
    (∀ a b : Fin 6, a ≠ b →
      (a.val / 2 = b.val / 2 →
        dot3 (pinchAxis a) (pinchAxis b) = 0 ∧ rp2Ratio (pinchAxis a) (pinchAxis b) = 1) ∧
      (a.val / 2 ≠ b.val / 2 →
        |dot3 (pinchAxis a) (pinchAxis b)| = 1 / 2 ∧
          rp2Ratio (pinchAxis a) (pinchAxis b) = 1 / 3)) ∧
    romanSingSeq = twoThreeSeq ∧
    Tendsto (vacuumOverlapProd romanSingSeq) atTop (nhds 0) ∧
    (∀ x : ℝ, 0 < x →
      x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio romanSingSeq α = r }) ∧
    d3Gram.IsSymm ∧ d3Gram.det = 4 ∧
    (Matrix.of fun a b : Fin 3 =>
        dot3 (Real.sqrt 2 • pinchAxis (d3Idx a)) (Real.sqrt 2 • pinchAxis (d3Idx b))) =
      d3Gram.map (Int.cast : ℤ → ℝ) := by
  have hseq : romanSingSeq = twoThreeSeq := by
    funext k
    unfold romanSingSeq twoThreeSeq
    split_ifs
    · exact (trope_pair 0 1 (by decide)).2
    · exact ((pinch_pair 0 2 (by decide)).2 (by decide)).2
  have hAW := araki_woods_two_prime_type_iii1_vs_single_prime_control.1
  refine ⟨trope_pair, pinch_pair, hseq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hseq]; exact hAW.2.1
  · rw [hseq]; exact hAW.2.2.2
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [Matrix.det_fin_three]; decide
  · ext a b
    rw [Matrix.of_apply, sqrt2_smul_pinchAxis, sqrt2_smul_pinchAxis, dot3_scaled,
      Matrix.map_apply, d3Gram_entries]
    ring

/-! ## Part 3: Abstract BSD-type diagonal rank form -/

/-- Abstract diagonal form `A(f0, f) = r f0² + Σ w_j f_j²`. -/
def bsdA {n : ℕ} (r : ℝ) (w : Fin n → ℝ) (f0 : ℝ) (f : Fin n → ℝ) : ℝ :=
  r * f0 ^ 2 + ∑ j, w j * f j ^ 2

/-- Abstract weighted form `B(f) = Σ w_j γ_j² f_j²`. -/
def bsdB {n : ℕ} (w γ : Fin n → ℝ) (f : Fin n → ℝ) : ℝ :=
  ∑ j, w j * γ j ^ 2 * f j ^ 2

private lemma sum_pos_weight_eq_zero {n : ℕ} (c f : Fin n → ℝ) (hc : ∀ j, 0 < c j) :
    ∑ j, c j * f j ^ 2 = 0 ↔ ∀ j, f j = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by have := hc j; positivity)]
  refine ⟨fun h j => ?_, fun h j _ => by simp [h j]⟩
  have hj := h j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hj with h0 | h0
  · exact absurd h0 (hc j).ne'
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0

/--
**Proved:** For `0 ≤ r` and weights `w_j > 0`: `r ≤ bsdA r w 1 f` with equality iff `f = 0`; if all
`γ_j ≠ 0` then `bsdB w γ f = 0 ↔ f = 0`; if `r = 0` and `m ≤ γ_j²` for all `j` then
`m · bsdA 0 w f0 f ≤ bsdB w γ f`; and if `0 < r` then `bsdA r w 1 0 = r`, `bsdB w γ 0 = 0`.

**Intuition:** A rank-type zero mode (`r > 0`) is exactly what breaks the spectral gap between the
two forms. `**Scope:**` Abstract finite-dimensional statement; no L-function or elliptic curve
data is involved or identified here.
-/
@[unconditional]
theorem bsd_weil_schur_rank_bound_and_gap_dichotomy :
    ∀ (n : ℕ) (r : ℝ) (w γ : Fin n → ℝ), 0 ≤ r → (∀ j, 0 < w j) →
      (∀ f : Fin n → ℝ, r ≤ bsdA r w 1 f) ∧
      (∀ f : Fin n → ℝ, bsdA r w 1 f = r ↔ ∀ j, f j = 0) ∧
      ((∀ j, γ j ≠ 0) → ∀ f : Fin n → ℝ, bsdB w γ f = 0 ↔ ∀ j, f j = 0) ∧
      (∀ m : ℝ, r = 0 → (∀ j, m ≤ γ j ^ 2) →
        ∀ (f0 : ℝ) (f : Fin n → ℝ), m * bsdA 0 w f0 f ≤ bsdB w γ f) ∧
      (0 < r → bsdA r w 1 0 = r ∧ bsdB w γ 0 = 0) := by
  intro n r w γ _ hw
  refine ⟨fun f => ?_, fun f => ?_, fun hγ f => ?_, fun m _ hm f0 f => ?_, fun _ => ?_⟩
  · have : 0 ≤ ∑ j, w j * f j ^ 2 :=
      Finset.sum_nonneg fun j _ => by have := hw j; positivity
    simp only [bsdA]; linarith
  · simp only [bsdA, one_pow, mul_one, add_eq_left]
    exact sum_pos_weight_eq_zero w f hw
  · simp only [bsdB]
    exact sum_pos_weight_eq_zero (fun j => w j * γ j ^ 2) f
      (fun j => mul_pos (hw j) (by have := hγ j; positivity))
  · simp only [bsdA, bsdB, zero_mul, zero_add, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : 0 ≤ w j * f j ^ 2 := by have := hw j; positivity
    nlinarith [hm j]
  · simp [bsdA, bsdB]

/-! ## Part 4: Abstract GRH-type Schur instability threshold -/

/-- Abstract off-line perturbed form `Q_δ(x) = x · A x - 2 δ² (w · x)²`. -/
def Qoff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) (δ : ℝ) (x : Fin d → ℝ) : ℝ :=
  x ⬝ᵥ A *ᵥ x - 2 * δ ^ 2 * (w ⬝ᵥ x) ^ 2

private lemma symm_bilin {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (x y : Fin d → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

private lemma quad_expand {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (x y : Fin d → ℝ) (t : ℝ) :
    (x - t • y) ⬝ᵥ A *ᵥ (x - t • y) =
      x ⬝ᵥ A *ᵥ x - 2 * t * (y ⬝ᵥ A *ᵥ x) + t ^ 2 * (y ⬝ᵥ A *ᵥ y) := by
  have hs := symm_bilin hA x y
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul] at *
  rw [hs]; ring

private lemma psd_of_pd {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hpos : ∀ x : Fin d → ℝ, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) (x : Fin d → ℝ) :
    0 ≤ x ⬝ᵥ A *ᵥ x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (hpos x hx).le

/--
**Proved:** For symmetric `A` with `A * Ainv = 1`, `x · A x > 0` for `x ≠ 0`, and `w ≠ 0`, the
Schur scalar `s = w · Ainv w` is positive, `(w · x)² ≤ s (x · A x)` for all `x`,
`(∀ x, 0 ≤ Qoff A w δ x) ↔ 2 δ² s ≤ 1`, and `1 < 2 δ² s` gives `Qoff A w δ (Ainv w) < 0`.

**Intuition:** A rank-one negative perturbation of a positive form destabilises it exactly when it
exceeds the inverse Schur complement, the finite-dimensional shape of an off-line-zero instability.
`**Scope:**` Abstract finite-dimensional statement; no zeta zeros or explicit formula are used.
-/
@[unconditional]
theorem grh_offline_schur_instability_threshold :
    ∀ (d : ℕ) (A Ainv : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ),
      A.IsSymm → A * Ainv = 1 → (∀ x : Fin d → ℝ, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) → w ≠ 0 →
      0 < w ⬝ᵥ Ainv *ᵥ w ∧
      (∀ x : Fin d → ℝ, (w ⬝ᵥ x) ^ 2 ≤ (w ⬝ᵥ Ainv *ᵥ w) * (x ⬝ᵥ A *ᵥ x)) ∧
      (∀ δ : ℝ, (∀ x : Fin d → ℝ, 0 ≤ Qoff A w δ x) ↔ 2 * δ ^ 2 * (w ⬝ᵥ Ainv *ᵥ w) ≤ 1) ∧
      (∀ δ : ℝ, 1 < 2 * δ ^ 2 * (w ⬝ᵥ Ainv *ᵥ w) → Qoff A w δ (Ainv *ᵥ w) < 0) := by
  intro d A Ainv w hA hinv hpos hw
  set y := Ainv *ᵥ w with hy
  have hAy : A *ᵥ y = w := by rw [hy, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hyne : y ≠ 0 := by
    intro h0; apply hw; rw [← hAy, h0, Matrix.mulVec_zero]
  -- `s = y · A y`
  have hs_eq : w ⬝ᵥ y = y ⬝ᵥ A *ᵥ y := by rw [hAy, dotProduct_comm]
  -- `y · A x = w · x`
  have hyx : ∀ x : Fin d → ℝ, y ⬝ᵥ A *ᵥ x = w ⬝ᵥ x := by
    intro x; rw [symm_bilin hA y x, hAy, dotProduct_comm]
  have hspos : 0 < w ⬝ᵥ y := by rw [hs_eq]; exact hpos y hyne
  have hCS : ∀ x : Fin d → ℝ, (w ⬝ᵥ x) ^ 2 ≤ (w ⬝ᵥ y) * (x ⬝ᵥ A *ᵥ x) := by
    intro x
    have h0 := psd_of_pd hpos (x - ((w ⬝ᵥ x) / (w ⬝ᵥ y)) • y)
    rw [quad_expand hA, hyx, ← hs_eq] at h0
    have hs0 := hspos.ne'
    have key : 0 ≤ (w ⬝ᵥ y) * (x ⬝ᵥ A *ᵥ x) - (w ⬝ᵥ x) ^ 2 := by
      have := mul_nonneg hspos.le h0
      have e : (w ⬝ᵥ y) * (x ⬝ᵥ A *ᵥ x - 2 * ((w ⬝ᵥ x) / (w ⬝ᵥ y)) * (w ⬝ᵥ x) +
          ((w ⬝ᵥ x) / (w ⬝ᵥ y)) ^ 2 * (w ⬝ᵥ y)) =
          (w ⬝ᵥ y) * (x ⬝ᵥ A *ᵥ x) - (w ⬝ᵥ x) ^ 2 := by
        field_simp; ring
      linarith
    linarith
  have hwit : ∀ δ : ℝ, Qoff A w δ y = (w ⬝ᵥ y) * (1 - 2 * δ ^ 2 * (w ⬝ᵥ y)) := by
    intro δ; rw [Qoff, ← hs_eq]; ring
  refine ⟨hspos, hCS, fun δ => ⟨fun h => ?_, fun h x => ?_⟩, fun δ h => ?_⟩
  · have := h y
    rw [hwit] at this
    by_contra hc0
    have hc := lt_of_not_ge hc0
    have : (w ⬝ᵥ y) * (1 - 2 * δ ^ 2 * (w ⬝ᵥ y)) < 0 :=
      mul_neg_of_pos_of_neg hspos (by linarith)
    linarith
  · have hq := psd_of_pd hpos x
    have hc := hCS x
    have hd : 0 ≤ 2 * δ ^ 2 := by positivity
    rw [Qoff]
    nlinarith [mul_le_mul_of_nonneg_left hc hd, mul_le_mul_of_nonneg_right h hq]
  · rw [hwit]
    exact mul_neg_of_pos_of_neg hspos (by linarith)

/-! ## Part 5: Master certificate -/

/--
**Proved:** Conjunction of `roman_surface_four_trope_circles_and_six_pinches`,
`roman_surface_intrinsic_type_iii1_and_d3_roots`, `bsd_weil_schur_rank_bound_and_gap_dichotomy`
and `grh_offline_schur_instability_threshold`, with every statement written out in full.

**Intuition:** One certificate links the Roman surface's singular strata to the two-prime Type
`III₁` switch and records the abstract rank-form and Schur-threshold mechanisms. `**Scope:**`
Parts 3–4 are abstract finite-dimensional statements, not statements about L-functions.
-/
@[unconditional]
theorem roman_surface_trope_circles_pinches_and_weil_rank_schur_master :
    -- Part 1
    ((∀ i : Fin 4, tropeSign i 0 * tropeSign i 1 * tropeSign i 2 = 1) ∧
      (∀ i : Fin 4, IsUnitAxis (tropeNormal i)) ∧
      (∀ (i : Fin 4) (n : Fin 3 → ℝ), IsUnitAxis n → dot3 (tropeSign i) n = 0 →
        tropeSign i 0 * romanMap n 0 + tropeSign i 1 * romanMap n 1 +
            tropeSign i 2 * romanMap n 2 = -1 / 2 ∧
          dot3 (romanMap n) (romanMap n) = 1 / 4) ∧
      (∀ k : Fin 6, IsUnitAxis (pinchAxis k)) ∧
      (∀ k : Fin 6, romanMap (pinchAxis k) = pinchImage k) ∧
      (∀ i : Fin 4, (Finset.univ.filter
        (fun k : Fin 6 => dot3 (tropeSign i) (pinchAxis k) = 0)).card = 3) ∧
      (∀ k : Fin 6, (Finset.univ.filter
        (fun i : Fin 4 => dot3 (tropeSign i) (pinchAxis k) = 0)).card = 2)) ∧
    -- Part 2
    ((∀ i j : Fin 4, i ≠ j →
        |dot3 (tropeNormal i) (tropeNormal j)| = 1 / 3 ∧
          rp2Ratio (tropeNormal i) (tropeNormal j) = 1 / 2) ∧
      (∀ a b : Fin 6, a ≠ b →
        (a.val / 2 = b.val / 2 →
          dot3 (pinchAxis a) (pinchAxis b) = 0 ∧ rp2Ratio (pinchAxis a) (pinchAxis b) = 1) ∧
        (a.val / 2 ≠ b.val / 2 →
          |dot3 (pinchAxis a) (pinchAxis b)| = 1 / 2 ∧
            rp2Ratio (pinchAxis a) (pinchAxis b) = 1 / 3)) ∧
      romanSingSeq = twoThreeSeq ∧
      Tendsto (vacuumOverlapProd romanSingSeq) atTop (nhds 0) ∧
      (∀ x : ℝ, 0 < x →
        x ∈ closure { r : ℝ | ∃ α : FockConfig, globalModRatio romanSingSeq α = r }) ∧
      d3Gram.IsSymm ∧ d3Gram.det = 4 ∧
      (Matrix.of fun a b : Fin 3 =>
          dot3 (Real.sqrt 2 • pinchAxis (d3Idx a)) (Real.sqrt 2 • pinchAxis (d3Idx b))) =
        d3Gram.map (Int.cast : ℤ → ℝ)) ∧
    -- Part 3
    (∀ (n : ℕ) (r : ℝ) (w γ : Fin n → ℝ), 0 ≤ r → (∀ j, 0 < w j) →
      (∀ f : Fin n → ℝ, r ≤ bsdA r w 1 f) ∧
      (∀ f : Fin n → ℝ, bsdA r w 1 f = r ↔ ∀ j, f j = 0) ∧
      ((∀ j, γ j ≠ 0) → ∀ f : Fin n → ℝ, bsdB w γ f = 0 ↔ ∀ j, f j = 0) ∧
      (∀ m : ℝ, r = 0 → (∀ j, m ≤ γ j ^ 2) →
        ∀ (f0 : ℝ) (f : Fin n → ℝ), m * bsdA 0 w f0 f ≤ bsdB w γ f) ∧
      (0 < r → bsdA r w 1 0 = r ∧ bsdB w γ 0 = 0)) ∧
    -- Part 4
    (∀ (d : ℕ) (A Ainv : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ),
      A.IsSymm → A * Ainv = 1 → (∀ x : Fin d → ℝ, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) → w ≠ 0 →
      0 < w ⬝ᵥ Ainv *ᵥ w ∧
      (∀ x : Fin d → ℝ, (w ⬝ᵥ x) ^ 2 ≤ (w ⬝ᵥ Ainv *ᵥ w) * (x ⬝ᵥ A *ᵥ x)) ∧
      (∀ δ : ℝ, (∀ x : Fin d → ℝ, 0 ≤ Qoff A w δ x) ↔ 2 * δ ^ 2 * (w ⬝ᵥ Ainv *ᵥ w) ≤ 1) ∧
      (∀ δ : ℝ, 1 < 2 * δ ^ 2 * (w ⬝ᵥ Ainv *ᵥ w) → Qoff A w δ (Ainv *ᵥ w) < 0)) :=
  ⟨roman_surface_four_trope_circles_and_six_pinches,
    roman_surface_intrinsic_type_iii1_and_d3_roots,
    bsd_weil_schur_rank_bound_and_gap_dichotomy,
    grh_offline_schur_instability_threshold⟩

end UniversalRelativityCert.Frontiers.RomanSurfaceTropeCirclesPinchesAndWeilRankSchur
