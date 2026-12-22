import UniversalRelativityCert.Frontiers.ProjectiveFrameAndSchwarzian
import UniversalRelativityCert.Physics.IsotropicEinsteinLichnerowiczBlaschkeAnd3DHarmonic

/-!
# The radial lapse as a projective reading

**Proved:** Two normalised radial harmonic functions give a fractional linear
lapse. Distinct legs with equal squared lapse at both ends and positive spatial
factor force opposite residues, as does one radial vacuum test. The resulting
Schwarzschild lapse has zero Schwarzian but positive spacetime curvature for
nonzero mass. Its calibrated reading recovers mass and radius.
**Intuition:** The relation of the clock to the spatial metric carries information
that a projective invariant of the clock alone loses.

**Scope:** Real radial derivatives on the positive half-line and the existing
static isotropic metric, away from the stated coordinate singularities.
**Verification status:** The isotropic radius, asymptotic units, harmonic
equations and either end calibration or a radial vacuum test are supplied.
-/

namespace UniversalRelativityCert.Frontiers.RadialFrameAndSchwarzschild

open Filter Topology
open UniversalRelativityCert.Frontiers.ProjectiveFrameAndSchwarzian
open UniversalRelativityCert.Physics.IsotropicEinsteinLichnerowiczBlaschkeAnd3DHarmonic

noncomputable section

/-- The actual jet in the chosen radial coordinate. -/
def jet (f : ℝ → ℝ) (R : ℝ) : RadialJet2 :=
  ⟨f R, deriv f R, deriv (deriv f) R⟩

def metric (ψ χ : ℝ → ℝ) (R : ℝ) :=
  isoMetric (jet (fun t ↦ χ t / ψ t) R) (jet ψ R) R

/-- The radial Laplace equation with value one at infinity. -/
def Harmonic (f : ℝ → ℝ) :=
  Tendsto f atTop (𝓝 1) ∧ ∀ R : ℝ, 0 < R →
    DifferentiableAt ℝ f R ∧ DifferentiableAt ℝ (deriv f) R ∧
    deriv (deriv f) R + 2/R * deriv f R = 0

private theorem const_pos {f : ℝ → ℝ} (h : ∀ R, 0 < R → HasDerivAt f 0 R) :
    ∃ a, ∀ R, 0 < R → f R = a := by
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun x hx ↦ (h x hx).differentiableAt.differentiableWithinAt)
    (fun {x} hx ↦ (h x hx).deriv)

/-- **Proved:** Every such function has one constant residue at all positive
radii, including the case of zero residue.
**Intuition:** The radial flux is conserved before any mass is named. -/
@[unconditional]
theorem radial_form {f : ℝ → ℝ} (hf : Harmonic f) :
    ∃ b : ℝ, ∀ R : ℝ, 0 < R → f R = 1 + b/R := by
  have h (R : ℝ) (hr : 0 < R) :
      HasDerivAt (fun t ↦ t^2 * deriv f t) 0 R := by
    obtain ⟨_,hd,he⟩ := hf.2 R hr
    apply (((hasDerivAt_id' R).pow 2).mul hd.hasDerivAt).congr_deriv
    simp only [Pi.pow_apply]
    rw [show deriv (deriv f) R = -(2/R * deriv f R) by linarith]
    field_simp
    ring
  obtain ⟨a,ha⟩ := const_pos h
  have ht (R : ℝ) (hr : 0 < R) : HasDerivAt (fun t ↦ f t + a/t) 0 R := by
    apply ((hf.2 R hr).1.hasDerivAt.add
      ((hasDerivAt_const R a).div (hasDerivAt_id' R) hr.ne')).congr_deriv
    rw [← ha R hr]
    field_simp
    ring
  obtain ⟨b,hb⟩ := const_pos ht
  have hl : Tendsto (fun t : ℝ ↦ f t + a/t) atTop (𝓝 1) := by
    simpa using hf.1.add
      (show Tendsto (fun t : ℝ ↦ a/t) atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_id)
  have he : (1:ℝ) = b := tendsto_nhds_unique hl (tendsto_const_nhds.congr'
    (by filter_upwards [eventually_gt_atTop 0] with t ht using (hb t ht).symm))
  refine ⟨-a,fun R hr ↦ ?_⟩
  rw [neg_div]
  linarith [hb R hr]

private theorem rr (M : StaticSphMetric) (ha : M.A.val ≠ 0)
    (hb : M.B.val ≠ 0) (hc : M.C.val ≠ 0) :
    einsteinRR M = M.A.d1*M.C.d1/(2*M.A.val*M.B.val*M.C.val) +
      M.C.d1^2/(4*M.B.val*M.C.val^2) - 1/M.C.val := by
  unfold einsteinRR ricciScalar4D ricciTT ricciRR ricciThTh
  field_simp
  ring

private theorem rr_iso (n p : RadialJet2) (r : ℝ) (hr : r ≠ 0)
    (hn : n.val ≠ 0) (hp : p.val ≠ 0) :
    einsteinRR (isoMetric n p r) =
      2*(n.d1*(p.val+2*r*p.d1)*p.val + 2*n.val*p.d1*(p.val+r*p.d1)) /
        (n.val*r*p.val^6) := by
  rw [rr _ (pow_ne_zero 2 hn) (pow_ne_zero 4 hp)
    (mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 4 hp))]
  simp only [isoMetric,sqJet,pow4Jet,r2Pow4Jet]
  field_simp
  ring

private theorem lapse_eq {ψ χ : ℝ → ℝ} {b c R : ℝ}
    (hb : ∀ r, 0 < r → ψ r = 1 + b/r) (hc : ∀ r, 0 < r → χ r = 1 + c/r)
    (hr : 0 < R) :
    (fun t ↦ χ t / ψ t) =ᶠ[𝓝 R] frac 1 c 1 b := by
  filter_upwards [lt_mem_nhds hr] with t ht
  rw [hc t ht,hb t ht,frac,one_mul]
  rw [show 1+c/t = (t+c)/t by field_simp,show 1+b/t = (t+b)/t by field_simp]
  exact div_div_div_cancel_right₀ (ne_of_gt ht) _ _

/-- **Proved:** For independently chosen residues the native radial Einstein
component factors through their sum. At any regular radius its vanishing
forces the two residues to be opposite.
**Intuition:** Both signs enter the same metric before the vacuum test. -/
@[unconditional]
theorem residue_test {ψ χ : ℝ → ℝ} {b c R : ℝ}
    (hb : ∀ r, 0 < r → ψ r = 1 + b/r) (hc : ∀ r, 0 < r → χ r = 1 + c/r)
    (hr : 0 < R) (hp : R+b ≠ 0) (hn : R+c ≠ 0) :
    einsteinRR (metric ψ χ R) = -2*(b+c)*R^3 / ((R+b)^5*(R+c)) ∧
    (einsteinRR (metric ψ χ R) = 0 ↔ c = -b) := by
  let n := jet (fun t ↦ χ t / ψ t) R
  let p := jet ψ R
  have hN : n.val = (R+c)/(R+b) := by
    simpa [frac,n,jet] using (lapse_eq hb hc hr).self_of_nhds
  have hP : p.val = (R+b)/R := by
    change ψ R = _
    rw [hb R hr]
    field_simp
  have hdN : n.d1 = (b-c)/(R+b)^2 := by
    change deriv _ R = _
    rw [(lapse_eq hb hc hr).deriv_eq]
    have h := ((hasDerivAt_id' R).add_const c).div ((hasDerivAt_id' R).add_const b) hp
    unfold frac
    simp only [one_mul]
    exact h.deriv.trans (by ring)
  have hdP : p.d1 = -b/R^2 := by
    have he : ψ =ᶠ[𝓝 R] fun t ↦ 1 + b/t := by
      filter_upwards [lt_mem_nhds hr] with t ht using hb t ht
    change deriv ψ R = _
    rw [he.deriv_eq]
    exact (((hasDerivAt_const R b).div (hasDerivAt_id' R) hr.ne').const_add 1).deriv.trans
      (by ring)
  have hv := rr_iso n p R hr.ne' (by rw [hN]; exact div_ne_zero hn hp)
    (by rw [hP]; exact div_ne_zero hp hr.ne')
  rw [hN,hP,hdN,hdP] at hv
  have he : einsteinRR (metric ψ χ R) = -2*(b+c)*R^3 / ((R+b)^5*(R+c)) := by
    refine hv.trans ?_
    field_simp
    ring
  refine ⟨he,?_⟩
  rw [he,div_eq_zero_iff]
  simp [hr.ne',hp,hn,add_eq_zero_iff_neg_eq]
  exact eq_comm

private theorem native_jet {m r : ℝ} (hr : 0 < r) (hp : 2*r+m ≠ 0) :
    jet (psiIso m) r = psiIsoJet m r ∧ jet (lapseIso m) r = lapseIsoJet m r := by
  have he : ∀ᶠ t in 𝓝 r, 0 < t ∧ 2*t+m ≠ 0 :=
    (lt_mem_nhds hr).and ((show ContinuousAt (fun t ↦ 2*t+m) r by fun_prop).eventually_ne hp)
  have hψ : deriv (psiIso m) =ᶠ[𝓝 r] psiIsoD1 m := by
    filter_upwards [he] with t ht using (iso_jets_hasDerivAt m t ht.1.ne' ht.2).1.hd1.deriv
  have hN : deriv (lapseIso m) =ᶠ[𝓝 r] lapseIsoD1 m := by
    filter_upwards [he] with t ht using (iso_jets_hasDerivAt m t ht.1.ne' ht.2).2.hd1.deriv
  obtain ⟨a,b⟩ := iso_jets_hasDerivAt m r hr.ne' hp
  unfold jet
  rw [hψ.deriv_eq,hN.deriv_eq,hψ.self_of_nhds,hN.self_of_nhds,a.hd2.deriv,b.hd2.deriv]
  exact ⟨rfl,rfl⟩

private theorem jet_congr {f g : ℝ → ℝ} {r : ℝ} (h : f =ᶠ[𝓝 r] g) :
    jet f r = jet g r := by
  unfold jet
  rw [h.self_of_nhds,h.deriv_eq,h.deriv.deriv_eq]

/-- The global conclusion on both open radial branches, with signed lapse. -/
def VacuumFamily (ψ χ : ℝ → ℝ) (m : ℝ) :=
  ∀ r : ℝ, 0 < r →
      ψ r = 1+m/(2*r) ∧ χ r = 1-m/(2*r) ∧
      (2*r+m ≠ 0 → 2*r-m ≠ 0 →
        metric ψ χ r = isoSchwarzMetric m r ∧
        ∀ θ : ℝ, Real.sin θ ≠ 0 → ∀ μ, ricciFromChristoffel (metric ψ χ r) θ μ μ = 0)

private theorem opposite {ψ χ : ℝ → ℝ} {b : ℝ}
    (hb : ∀ r, 0 < r → ψ r = 1 + b/r) (hc : ∀ r, 0 < r → χ r = 1 + -b/r) :
    VacuumFamily ψ χ (2*b) := by
  have ht (t : ℝ) (h : 0 < t) :
      ψ t = 1+2*b/(2*t) ∧ χ t = 1-2*b/(2*t) := by
    rw [hb t h,hc t h]
    constructor <;> field_simp; ring
  intro r h
  refine ⟨(ht r h).1,(ht r h).2,?_⟩
  intro ha hd
  have ej : ψ =ᶠ[𝓝 r] psiIso (2*b) := by
    filter_upwards [lt_mem_nhds h] with t hy using (ht t hy).1
  have en : (fun t ↦ χ t / ψ t) =ᶠ[𝓝 r] lapseIso (2*b) := by
    filter_upwards [lt_mem_nhds h] with t hy
    rw [(ht t hy).1,(ht t hy).2]
    rfl
  have hM : metric ψ χ r = isoSchwarzMetric (2*b) r := by
    unfold metric isoSchwarzMetric
    rw [jet_congr ej,jet_congr en,(native_jet h ha).1,(native_jet h ha).2]
  refine ⟨hM,?_⟩
  intro θ hθ
  rw [hM]
  exact (iso_schwarzschild_vacuum_einstein r (2*b) θ h.ne' ha hd hθ).2.2.2.2.2.2.2.2

/-- **Proved:** For two normalised harmonic legs a single regular radial
Einstein test fixes their relative sign. The actual derivative jets give
the existing Schwarzschild metric at every regular radius, with all diagonal
Ricci components computed from the Christoffel symbols equal to zero.
**Intuition:** The sign is a compatibility condition across the whole radial family. -/
@[unconditional]
theorem one_radius {ψ χ : ℝ → ℝ} (hψ : Harmonic ψ) (hχ : Harmonic χ)
    {R : ℝ} (hr : 0 < R) (hP : ψ R ≠ 0) (hC : χ R ≠ 0)
    (hv : einsteinRR (metric ψ χ R) = 0) :
    ∃ m : ℝ, VacuumFamily ψ χ m := by
  obtain ⟨b,hb⟩ := radial_form hψ
  obtain ⟨c,hc⟩ := radial_form hχ
  have hp : R+b ≠ 0 := by
    intro h
    apply hP
    rw [hb R hr]
    field_simp
    linarith
  have hn : R+c ≠ 0 := by
    intro h
    apply hC
    rw [hc R hr]
    field_simp
    linarith
  have hs := (residue_test hb hc hr hp hn).2.mp hv
  subst c
  exact ⟨2*b,opposite hb hc⟩

/-- **Proved:** The calibrated lapse has zero local Schwarzian and the
specified phase, dilation and skew on both regular positive-radius branches.
**Intuition:** The lapse measures the radial comparison in a fixed chart. -/
@[unconditional]
theorem clock {m R : ℝ} (hm : m ≠ 0) (hr : 0 < R) (hp : 2*R+m ≠ 0) :
    reading (lapseIso m) R = ((2*R-m)/(2*R+m),4*m/(2*R+m)^2,-2/(2*R+m)) ∧
    schwarzian (lapseIso m) R = 0 := by
  have he : lapseIso m =ᶠ[𝓝 R] frac 2 (-m) 2 m := by
    filter_upwards [lt_mem_nhds hr] with t ht
    unfold lapseIso frac
    rw [show 1-m/(2*t) = (2*t-m)/(2*t) by field_simp,
        show 1+m/(2*t) = (2*t+m)/(2*t) by field_simp,← sub_eq_add_neg]
    exact div_div_div_cancel_right₀ (by positivity) _ _
  have hf := fractional (a := 2) (b := -m) (by intro h; apply hm; linarith) hp
  have hS : schwarzian (lapseIso m) R = schwarzian (frac 2 (-m) 2 m) R := by
    unfold schwarzian skew
    rw [he.deriv_eq,he.deriv.deriv_eq,he.deriv.deriv.deriv_eq]
  refine ⟨?_,hS.trans hf.2.2⟩
  have hJ : reading (lapseIso m) R = reading (frac 2 (-m) 2 m) R := by
    unfold reading skew
    rw [he.self_of_nhds,he.deriv_eq,he.deriv.deriv_eq]
  rw [hJ,hf.2.1,show 2*m - -m*2 = 4*m by ring,← sub_eq_add_neg]

/-- **Proved:** In the chosen radial units the lapse reading reconstructs
the mass, isotropic radius and conformal factor. One common change of length
unit leaves the phase fixed and divides the other two entries by that unit.
**Intuition:** No absolute mass follows from a scale-free frame. -/
@[unconditional]
theorem recover {m R : ℝ} (hm : m ≠ 0) (hr : 0 < R) (hp : 2*R+m ≠ 0) :
    let j := reading (lapseIso m) R
    j.2.1 / j.2.2^2 = m ∧ -(1+j.1)/(2*j.2.2) = R ∧
    2/(1+j.1) = psiIso m R ∧
    ∀ l : ℝ, 0 < l → reading (lapseIso (l*m)) (l*R) = (j.1,j.2.1/l,j.2.2/l) := by
  rw [(clock hm hr hp).1]
  dsimp only
  have hv : 1+(2*R-m)/(2*R+m) = 4*R/(2*R+m) := by field_simp; ring
  rw [hv]
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    norm_num
  · field_simp
    rw [mul_comm R 2,mul_div_cancel_right₀ _ hp]
    norm_num
  · unfold psiIso
    field_simp
    norm_num
  intro l hl
  have he : 2*(l*R)+l*m = l*(2*R+m) := by ring
  rw [(clock (mul_ne_zero hl.ne' hm) (mul_pos hl hr)
    (by rw [he]; exact mul_ne_zero hl.ne' hp)).1,he]
  simp only [Prod.mk.injEq]
  constructor
  · field_simp
  constructor <;> field_simp

/-- **Proved:** The lapse Schwarzian vanishes while the native Kretschmann
scalar is strictly positive. Replacing the spatial factor by the inverse
lapse square preserves the clock but violates the radial vacuum equation.
**Intuition:** Clock flatness alone cannot test spacetime curvature. -/
@[unconditional]
theorem curvature {m R : ℝ} (hm : m ≠ 0) (hr : 0 < R)
    (hp : 2*R+m ≠ 0) (hn : 2*R-m ≠ 0) :
    let j := reading (lapseIso m) R
    schwarzian (lapseIso m) R = 0 ∧
    kretschmann4D (isoSchwarzMetric m R) = 3/4*(1+j.1)^6*j.2.1^2*j.2.2^2 ∧
    0 < kretschmann4D (isoSchwarzMetric m R) ∧
    (naiveIsoMetric m R).A = (isoSchwarzMetric m R).A ∧
    einsteinRR (naiveIsoMetric m R) < 0 := by
  have hk := (iso_schwarzschild_kretschmann R m hr.ne' hp hn).2.2.1
  have bad := (naive_isotropic_einstein_violations R m hr.ne' hp hn).2.2.2.2.2.2 hm
  refine ⟨(clock hm hr hp).2,?_,?_,rfl,bad.1⟩
  · rw [hk,(clock hm hr hp).1]
    dsimp only
    rw [show 1+(2*R-m)/(2*R+m) = 4*R/(2*R+m) by field_simp; ring]
    field_simp
    ring
  · rw [hk]
    positivity

/-- **Proved:** Equal squared lapse at the two ends leaves precisely the
identical-leg case or a positive-mass vacuum family. In the latter case the
signed lapse tends to minus one at the inner end. No field equation is a premise.
**Intuition:** A genuine distinction between equally calibrated ends selects
the relative sign, even if the observer reads only squares at the ends. -/
@[unconditional]
theorem two_ends {ψ χ : ℝ → ℝ} (hψ : Harmonic ψ) (hχ : Harmonic χ)
    (hp : ∀ r : ℝ, 0 < r → 0 < ψ r)
    (hend : Tendsto (fun r ↦ (χ r/ψ r)^2) (𝓝[>] 0) (𝓝 1)) :
    (∀ r : ℝ, 0 < r → χ r = ψ r) ∨
    ∃ m : ℝ, 0 < m ∧ VacuumFamily ψ χ m ∧
      Tendsto (fun r ↦ χ r/ψ r) (𝓝[>] 0) (𝓝 (-1)) := by
  obtain ⟨b,hb⟩ := radial_form hψ
  obtain ⟨c,hc⟩ := radial_form hχ
  have hl : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim (u : ℝ) : Tendsto (fun r ↦ r+u) (𝓝[>] 0) (𝓝 u) := by
    simpa using hl.add_const u
  have he : (fun r ↦ χ r/ψ r) =ᶠ[𝓝[>] 0] fun r ↦ (r+c)/(r+b) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hv : 0 < r := hr
    exact (lapse_eq hb hc hv).self_of_nhds.trans (by simp [frac])
  have hnb (r : ℝ) (h : 0 < r) : r+b ≠ 0 := by
    have hh := hp r h
    rw [hb r h,show 1+b/r = (r+b)/r by field_simp] at hh
    exact ((div_pos_iff_of_pos_right h).mp hh).ne'
  have hn : Tendsto (fun r ↦ (r+c)^2) (𝓝[>] 0) (𝓝 (1*b^2)) := by
    apply (hend.mul ((hlim b).pow 2)).congr'
    filter_upwards [he,self_mem_nhdsWithin] with r hr ht
    rw [hr,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 (hnb r ht))]
  have hsq : c^2 = b^2 := by simpa using tendsto_nhds_unique ((hlim c).pow 2) hn
  by_cases hs : c = b
  · left
    intro r hr
    rw [hb r hr,hc r hr,hs]
  have hv := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hs
  have hb0 : 0 < b := by
    rcases lt_trichotomy b 0 with h|h|h
    · exact (hnb (-b) (by linarith) (by ring)).elim
    · exact (hs (by linarith)).elim
    · exact h
  subst c
  refine Or.inr ⟨2*b,by positivity,opposite hb hc,?_⟩
  have hv := ((hlim (-b)).div (hlim b) hb0.ne').congr' he.symm
  rwa [neg_div, div_self hb0.ne'] at hv

/-- **Proved:** If the two legs differ at any positive radius, the matching
of squared lapse at the ends determines a unique positive mass for this pair.
**Intuition:** The reversal follows from the distinction and its end behaviour. -/
@[unconditional]
theorem distinct_ends {ψ χ : ℝ → ℝ} (hψ : Harmonic ψ) (hχ : Harmonic χ)
    (hp : ∀ r : ℝ, 0 < r → 0 < ψ r)
    (hend : Tendsto (fun r ↦ (χ r/ψ r)^2) (𝓝[>] 0) (𝓝 1))
    (hd : ∃ r : ℝ, 0 < r ∧ χ r ≠ ψ r) :
    ∃! m : ℝ, 0 < m ∧ VacuumFamily ψ χ m ∧
      Tendsto (fun r ↦ χ r/ψ r) (𝓝[>] 0) (𝓝 (-1)) := by
  obtain ⟨r,hr,hn⟩ := hd
  obtain ⟨m,hm,hv,ht⟩ := (two_ends hψ hχ hp hend).resolve_left fun h ↦ hn (h r hr)
  refine ⟨m,⟨hm,hv,ht⟩,?_⟩
  rintro n ⟨_,hv',_⟩
  linarith [(hv 1 one_pos).1,(hv' 1 one_pos).1]

/-- **Proved:** Every real residue produces a normalised harmonic leg.
**Intuition:** The harmonic condition alone selects neither sign nor size. -/
@[unconditional]
theorem model_harmonic (b : ℝ) : Harmonic (fun r ↦ 1+b/r) := by
  have h (r : ℝ) (hr : 0 < r) : HasDerivAt (fun t ↦ 1+b/t) (-b/r^2) r := by
    apply (((hasDerivAt_const r b).div (hasDerivAt_id' r) hr.ne').const_add 1).congr_deriv
    ring
  constructor
  · simpa using (show Tendsto (fun t : ℝ ↦ b/t) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id).const_add (1:ℝ)
  intro r hr
  have he : deriv (fun t ↦ 1+b/t) =ᶠ[𝓝 r] fun t ↦ -b/t^2 := by
    filter_upwards [lt_mem_nhds hr] with t ht using (h t ht).deriv
  have h₂ := ((hasDerivAt_const r (-b)).div ((hasDerivAt_id' r).pow 2)
    (pow_ne_zero 2 hr.ne')).congr_of_eventuallyEq he
  refine ⟨(h r hr).differentiableAt,h₂.differentiableAt,?_⟩
  rw [h₂.deriv,(h r hr).deriv]
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- **Proved:** In the identical-leg branch, every positive residue gives
the same constant clock yet fails the radial vacuum equation.
**Intuition:** The hypothesis distinguishing the two legs is indispensable. -/
@[unconditional]
theorem identical_control {b R : ℝ} (hb : 0 < b) (hr : 0 < R) :
    let ψ := fun r : ℝ ↦ 1+b/r
    ψ R / ψ R = 1 ∧ einsteinRR (metric ψ ψ R) ≠ 0 := by
  have he (r : ℝ) (_ : 0 < r) : (fun t ↦ 1+b/t) r = 1+b/r := rfl
  exact ⟨div_self (by positivity),fun hz ↦ by
    have h := (residue_test he he hr (by positivity) (by positivity)).2.mp hz
    linarith⟩

/-- **Proved:** Every positive residue realises both choices of the second
leg, with the same positive spatial factor and the same squared lapse limit.
Only the opposite choice gives a vacuum metric at regular radii.
**Intuition:** End calibration leaves both the distinction and the length
scale to be measured. -/
@[unconditional]
theorem realise (b : ℝ) (hb : 0 < b) :
    let ψ := fun r : ℝ ↦ 1+b/r
    let χ := fun r : ℝ ↦ 1+ -b/r
    Harmonic ψ ∧ Harmonic χ ∧ (∀ r : ℝ, 0 < r → 0 < ψ r) ∧
    Tendsto (fun r ↦ (ψ r/ψ r)^2) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r ↦ (χ r/ψ r)^2) (𝓝[>] 0) (𝓝 1) ∧
    VacuumFamily ψ χ (2*b) ∧ ∀ r : ℝ, 0 < r → einsteinRR (metric ψ ψ r) ≠ 0 := by
  intro ψ χ
  have hv : ∀ r : ℝ, 0 < r → 0 < ψ r := by intro r hr; unfold ψ; positivity
  refine ⟨model_harmonic b,model_harmonic (-b),hv,?_,?_,
    opposite (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),fun _ hr ↦ (identical_control hb hr).2⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [div_self (hv r hr).ne']
  · have hl : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have ht := (((hl.add_const (-b)).div (hl.add_const b)
      (by simpa using hb.ne')).pow 2)
    simp only [zero_add,neg_div,div_self hb.ne',neg_sq,one_pow] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hd : 0 < r := hr
    dsimp [χ,ψ]
    field_simp

end

end UniversalRelativityCert.Frontiers.RadialFrameAndSchwarzschild
