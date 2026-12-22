import UniversalRelativityCert.Physics.BrillLindquistBindingAndD3D4GreenIsotropy
import UniversalRelativityCert.Frontiers.RadialFrameAndSchwarzschild

/-!
# Paired harmonic factors and the sign of the binding energy

**Proved:** On symmetric trace-free harmonic jets the product metric satisfies
the scalar constraint with a divergence-free electric flux density. The
two-factor puncture coefficients split the binding energy into a mass term
and a signed term for any finite number of centres.
**Intuition:** A common swap reverses the flux and leaves the metric fixed.
Relative swaps can change the binding energy.

**Scope:** Three-dimensional time-symmetric data, local jets and finite
puncture sums. No spacetime evolution or force law is assumed.
**Verification status:** The product metric and the interpretation of end
coefficients use the continuum comparison in 17SorGeometLOI, equations
(1.1)–(1.6). These two factors are independent of the signed lapse pair.
-/

namespace UniversalRelativityCert.Frontiers.PairedHarmonicChargeAndBinding

open UniversalRelativityCert.Physics.BrillLindquistBindingAndD3D4GreenIsotropy

noncomputable section

abbrev Vec := Fin 3 → ℝ
abbrev Hess := Fin 3 → Fin 3 → ℝ

def productGrad (u v : ℝ) (a b : Vec) : Vec := fun i ↦ v*a i + u*b i

def productHess (u v : ℝ) (a b : Vec) (A B : Hess) : Hess :=
  fun i j ↦ v*A i j + a i*b j + a j*b i + u*B i j

/-- Densitised field for the covector d log(u/v) and metric (uv)² δ. -/
def flux (u v : ℝ) (a b : Vec) : Vec := fun i ↦ v*a i - u*b i

def fluxDiv (u v : ℝ) (a b : Vec) (A B : Hess) :=
  ∑ i, (b i*a i + v*A i i - a i*b i - u*B i i)

/-- **Proved:** The scalar curvature computed by the three-dimensional
Christoffel contraction equals twice the squared metric norm of the field.
The coordinate divergence of the flux density vanishes. Swapping the factors
fixes the metric product and negates the flux.
**Intuition:** One symmetric observation misses the signed comparison. -/
@[unconditional]
theorem constraints {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (a b : Vec) (A B : Hess) (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (ha : lap3 A = 0) (hb : lap3 B = 0) :
    conformalScalarCurv3 2 (u*v) (productGrad u v a b) (productHess u v a b A B) =
      2 * gradSq3 (flux u v a b) / (u*v)^4 ∧
    fluxDiv u v a b A B = 0 ∧ v*u = u*v ∧ flux v u b a = -flux u v a b := by
  have hs (i j) : productHess u v a b A B i j = productHess u v a b A B j i := by
    unfold productHess
    rw [hA i j,hB i j]
    ring
  rw [(conformalScalarCurv3_p2_and_p6_controls _ (mul_pos hu hv) _ _ hs).1]
  refine ⟨?_,?_,mul_comm _ _,?_⟩
  · simp only [lap3,gradSq3,sqNorm,productGrad,productHess,flux,Fin.sum_univ_three] at ha hb ⊢
    field_simp
    linear_combination -4*u*v^2*ha - 4*u^2*v*hb
  · simp only [lap3,fluxDiv,Fin.sum_univ_three] at ha hb ⊢
    linear_combination v*ha - u*hb
  · funext i
    simp [flux]

def mass (a b : ℝ) := a+b
def charge (a b : ℝ) := b-a

/-- **Proved:** Two normalised positive-radius harmonic functions have
constant signed radial flux. A single pair of residues recovers both
functions and the flux at every radius.
**Intuition:** The difference survives when the sum alone cannot separate
the two factors. -/
@[unconditional]
theorem radial_flux {f g : ℝ → ℝ}
    (hf : RadialFrameAndSchwarzschild.Harmonic f)
    (hg : RadialFrameAndSchwarzschild.Harmonic g) :
    ∃ a b : ℝ, ∀ r : ℝ, 0 < r → f r = 1+a/r ∧ g r = 1+b/r ∧
      r^2 * (g r * deriv f r - f r * deriv g r) = charge a b := by
  obtain ⟨a,ha⟩ := RadialFrameAndSchwarzschild.radial_form hf
  obtain ⟨b,hb⟩ := RadialFrameAndSchwarzschild.radial_form hg
  refine ⟨a,b,fun r hr ↦ ⟨ha r hr,hb r hr,?_⟩⟩
  have hd (h : ℝ → ℝ) (c : ℝ) (he : ∀ t, 0 < t → h t = 1+c/t) :
      deriv h r = -c/r^2 := by
    have e : Filter.EventuallyEq (nhds r) h (fun t ↦ 1+c/t) := by
      filter_upwards [lt_mem_nhds hr] with t ht using he t ht
    rw [e.deriv_eq]
    exact (((hasDerivAt_const r c).div (hasDerivAt_id' r) hr.ne').const_add 1).deriv.trans
      (by ring)
  rw [hd f a ha,hd g b hb,ha r hr,hb r hr,charge]
  field_simp
  ring

/-- End mass coefficient from the two regular parts at the puncture. -/
def endMass {n : ℕ} (a b : Fin n → ℝ) (x : Fin n → Vec) (i : Fin n) :=
  a i * (1 + ∑ j ∈ Finset.univ.erase i, b j / euclNorm (fun k ↦ x i k - x j k)) +
  b i * (1 + ∑ j ∈ Finset.univ.erase i, a j / euclNorm (fun k ↦ x i k - x j k))

/-- **Proved:** The independent end mass coefficient equals the native
mass coefficient less the signed interaction at this centre. Summing gives
the difference of the two existing Brill–Lindquist energies.
**Intuition:** Each other centre couples to the opposite factor at this end. -/
@[unconditional]
theorem binding {n : ℕ} (a b : Fin n → ℝ) (x : Fin n → Vec) :
    let m := fun i ↦ mass (a i) (b i)
    let q := fun i ↦ charge (a i) (b i)
    (∀ i, endMass a b x i = mBare m x i - (mBare q x i - q i)) ∧
    mADM m - ∑ i, endMass a b x i = bindingEnergy m x - bindingEnergy q x := by
  intro m q
  have h (i : Fin n) : endMass a b x i = mBare m x i - (mBare q x i - q i) := by
    unfold endMass mBare
    rw [add_sub_cancel_left,mul_add,mul_add,mul_one,mul_one,
      Finset.mul_sum,Finset.mul_sum,add_add_add_comm,add_sub_assoc,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply congrArg ((m i) + ·)
    apply Finset.sum_congr rfl
    intro j _
    unfold m q mass charge
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  refine ⟨h,?_⟩
  rw [← mADM_sub_sum_mBare_eq_bindingEnergy,← mADM_sub_sum_mBare_eq_bindingEnergy]
  simp only [h,Finset.sum_sub_distrib,mADM]
  ring

def pairEnergy (a b c d r : ℝ) :=
  (mass a b + mass c d) -
  (a*(1+d/r) + b*(1+c/r) + (c*(1+b/r) + d*(1+a/r)))

/-- **Proved:** The separation derivative at fixed residues splits into two
terms with opposite signs. A common swap preserves the energy. A single
swap detects the relative sign.
**Intuition:** Like signs oppose the attractive contribution in the
negative derivative. This is a comparison of initial data. -/
@[unconditional]
theorem separation (a b c d r : ℝ) (hr : 0 < r) :
    pairEnergy a b c d r = (charge a b * charge c d - mass a b * mass c d)/r ∧
    -deriv (pairEnergy a b c d) r =
      charge a b * charge c d / r^2 - mass a b * mass c d / r^2 ∧
    pairEnergy b a d c r = pairEnergy a b c d r ∧
    pairEnergy a b c d r - pairEnergy b a c d r = 2*charge a b*charge c d/r := by
  have he : pairEnergy a b c d =
      fun t ↦ (charge a b * charge c d - mass a b * mass c d)/t := by
    funext t
    unfold pairEnergy mass charge
    simp only [div_eq_mul_inv]
    ring
  refine ⟨congrFun he r,?_,?_,?_⟩
  · have h := ((hasDerivAt_const r (charge a b * charge c d - mass a b * mass c d)).div
      (hasDerivAt_id' r) hr.ne').deriv
    simp only [Pi.div_def] at h
    rw [he,h]
    ring
  · unfold pairEnergy mass
    ring
  · unfold pairEnergy mass charge
    ring

/-- **Proved:** Nonnegative residues exclude a net outward energy gradient
in the force convention. Cancellation requires both cross products to vanish.
**Intuition:** Aligned extremal residues saturate the bound. -/
@[unconditional]
theorem balance {a b c d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hr : 0 < r) :
    -deriv (pairEnergy a b c d) r ≤ 0 ∧
    (-deriv (pairEnergy a b c d) r = 0 ↔ a*d = 0 ∧ b*c = 0) := by
  have he : -deriv (pairEnergy a b c d) r = -2*(a*d+b*c)/r^2 := by
    rw [(separation a b c d r hr).2.1]
    unfold charge mass
    ring
  rw [he]
  have h := mul_nonneg ha hd
  have k := mul_nonneg hb hc
  refine ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _),?_⟩
  rw [div_eq_zero_iff]
  simp only [pow_ne_zero 2 hr.ne',or_false]
  constructor
  · intro hz
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]
    ring

/-- **Proved:** For fixed positive factor values, any field density of the
form α du + β dv that satisfies the scalar constraint for every pair of
affine gradients is the alternating flux up to a common sign.
**Intuition:** Equal fractional changes and a one-factor change suffice
to measure the kernel and the normalisation. -/
@[unconditional]
theorem flux_rigidity {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (α β : ℝ)
    (h : ∀ a b : Vec,
      conformalScalarCurv3 2 (u*v) (productGrad u v a b) (productHess u v a b 0 0) =
        2 * gradSq3 (fun i ↦ α*a i + β*b i) / (u*v)^4) :
    (α = v ∧ β = -u) ∨ (α = -v ∧ β = u) := by
  have test (s t : ℝ) : (v*s-u*t)^2 = (α*s+β*t)^2 := by
    let a : Vec := fun _ ↦ s
    let b : Vec := fun _ ↦ t
    have hz : lap3 0 = 0 := by simp [lap3]
    have e := (constraints hu hv a b 0 0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      hz hz).1.symm.trans (h a b)
    have eq := (div_left_inj₀ (by positivity : (u*v)^4 ≠ 0)).mp e
    simp only [gradSq3,sqNorm,Fin.sum_univ_three,flux,a,b] at eq
    linarith
  have hs : α^2 = v^2 := by simpa using (test 1 0).symm
  have he : α*u + β*v = 0 := by
    have he' := test u v
    rw [mul_comm v u,sub_self,zero_pow (by decide : 2 ≠ 0)] at he'
    exact (sq_eq_zero_iff.mp he'.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hα|hα
  · left
    refine ⟨hα,mul_right_cancel₀ hv.ne' ?_⟩
    rw [hα] at he
    linarith
  · right
    refine ⟨hα,mul_right_cancel₀ hv.ne' ?_⟩
    rw [hα] at he
    linarith

/-- Signed end coefficient in the two-centre comparison. -/
def endCharge (a b c d r : ℝ) := b*(1+c/r) - a*(1+d/r)

/-- **Proved:** Finite separation redistributes charge between the ends
with zero net change. Even a locally balanced pair of residues can acquire
nonzero end charge in the presence of a second centre.
**Intuition:** Residue differences and flux measured at a puncture are
different observations. -/
@[unconditional]
theorem end_charge (a b c d r : ℝ) (hr : 0 < r) :
    endCharge a b c d r = charge a b + (b*c-a*d)/r ∧
    endCharge a b c d r + endCharge c d a b r = charge a b + charge c d ∧
    (endCharge a a c d r = 0 ↔ a = 0 ∨ c = d) := by
  unfold endCharge charge
  refine ⟨by ring,by ring,?_⟩
  rw [show a*(1+c/r)-a*(1+d/r) = a*(c-d)/r by ring,div_eq_zero_iff,mul_eq_zero,sub_eq_zero]
  simp [hr.ne']

end

end UniversalRelativityCert.Frontiers.PairedHarmonicChargeAndBinding
