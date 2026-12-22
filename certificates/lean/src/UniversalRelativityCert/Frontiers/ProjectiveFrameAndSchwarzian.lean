import UniversalRelativityCert.Frontiers.MobiusTriplePairings

/-!
# Phase, dilation and skew in a finite projective chart

**Proved:** The value and first two derivatives reconstruct a normalised
fractional linear map. Local composition transports skew affinely and the
Schwarzian quadratically. The measured harmonic exchange cancels on return.
**Intuition:** Relative dilation survives multiplication of frame matrices
by scalars, but a nonlinear change of chart also changes the skew.

**Scope:** Real finite charts away from poles and critical points.
**Verification status:** A marked coordinate and a differentiable readout
are supplied. An oriented comparison is needed for positive dilation.
-/

namespace UniversalRelativityCert.Frontiers.ProjectiveFrameAndSchwarzian

open Filter Topology
open UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer
  (change marks reconstruct_frame half)
open UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre
  (mob propEq crossRatio hdet crossRatio_mob)

noncomputable section

def skew (f : ℝ → ℝ) (x : ℝ) := deriv (deriv f) x / (2 * deriv f x)
def schwarzian (f : ℝ → ℝ) (x : ℝ) :=
  deriv (deriv (deriv f)) x / deriv f x - 6 * skew f x ^ 2

def reading (f : ℝ → ℝ) (x : ℝ) := (f x, deriv f x, skew f x)

/-- Derivatives exist throughout a neighbourhood, with no global regularity
required across the missing projective pole. -/
def Regular (f : ℝ → ℝ) (x : ℝ) :=
  ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
    DifferentiableAt ℝ (deriv (deriv f)) t

variable {f g : ℝ → ℝ} {x : ℝ}

/-- **Proved:** At regular points with nonzero derivatives the chain rule
multiplies dilations, transports skew with one power and the Schwarzian with two.
**Intuition:** The Schwarzian is unchanged by projective postcomposition. -/
@[unconditional]
theorem transport (hf : Regular f x) (hg : Regular g (f x))
    (ha : deriv f x ≠ 0) (hb : deriv g (f x) ≠ 0) :
    deriv (g ∘ f) x = deriv g (f x) * deriv f x ∧
    skew (g ∘ f) x = skew f x + deriv f x * skew g (f x) ∧
    schwarzian (g ∘ f) x = schwarzian f x + deriv f x ^ 2 * schwarzian g (f x) := by
  unfold Regular at hf hg
  have he := hf.and (hf.self_of_nhds.1.continuousAt.tendsto.eventually hg)
  have h₁ : deriv (g ∘ f) =ᶠ[𝓝 x] fun t ↦ deriv g (f t) * deriv f t := by
    filter_upwards [he] with t h
    exact (h.2.1.hasDerivAt.comp t h.1.1.hasDerivAt).deriv
  have h₂ : deriv (deriv (g ∘ f)) =ᶠ[𝓝 x] fun t ↦
      deriv (deriv g) (f t) * deriv f t ^ 2 + deriv g (f t) * deriv (deriv f) t := by
    refine h₁.deriv.trans ?_
    filter_upwards [he] with t h
    have u := (h.2.2.1.hasDerivAt.comp t h.1.1.hasDerivAt).mul h.1.2.1.hasDerivAt
    exact u.deriv.trans (by simp only [Function.comp_apply]; ring)
  obtain ⟨⟨u,v,w⟩,⟨_,b,c⟩⟩ := he.self_of_nhds
  have h₃ := ((c.hasDerivAt.comp x u.hasDerivAt).mul (v.hasDerivAt.pow 2)).add
    ((b.hasDerivAt.comp x u.hasDerivAt).mul w.hasDerivAt)
  have ht := (h₃.congr_of_eventuallyEq h₂).deriv
  unfold schwarzian skew
  rw [ht,h₂.self_of_nhds,h₁.self_of_nhds]
  simp only [Function.comp_apply, Pi.pow_apply]
  refine ⟨trivial,?_,?_⟩ <;> field_simp <;> ring

/-- **Proved:** For positive local derivatives the logarithmic increment
is additive along the transported base point.
**Intuition:** Positivity depends on a compatible orientation. -/
@[unconditional]
theorem log_transport (hf : Regular f x) (hg : Regular g (f x))
    (ha : 0 < deriv f x) (hb : 0 < deriv g (f x)) :
    0 < deriv (g ∘ f) x ∧
    Real.log (deriv (g ∘ f) x) = Real.log (deriv f x) + Real.log (deriv g (f x)) := by
  rw [(transport hf hg ha.ne' hb.ne').1, Real.log_mul hb.ne' ha.ne', add_comm]
  exact ⟨mul_pos hb ha,rfl⟩

def frac (a b c d t : ℝ) := (a*t+b)/(c*t+d)

private theorem jets {a b c d : ℝ} (hp : c*x+d ≠ 0) :
    HasDerivAt (frac a b c d) ((a*d-b*c)/(c*x+d)^2) x ∧
    HasDerivAt (deriv (frac a b c d)) (-2*c*(a*d-b*c)/(c*x+d)^3) x ∧
    HasDerivAt (deriv (deriv (frac a b c d))) (6*c^2*(a*d-b*c)/(c*x+d)^4) x := by
  have h (t : ℝ) : HasDerivAt (fun z ↦ c*z+d) c t := by
    simpa using ((hasDerivAt_id' t).const_mul c).add_const d
  have first (t : ℝ) (ht : c*t+d ≠ 0) :
      HasDerivAt (frac a b c d) ((a*d-b*c)/(c*t+d)^2) t := by
    apply ((((hasDerivAt_id' t).const_mul a).add_const b).div (h t) ht).congr_deriv
    ring
  have second (t : ℝ) (ht : c*t+d ≠ 0) :
      HasDerivAt (deriv (frac a b c d)) (-2*c*(a*d-b*c)/(c*t+d)^3) t := by
    have he : deriv (frac a b c d) =ᶠ[𝓝 t] fun z ↦ (a*d-b*c)/(c*z+d)^2 := by
      filter_upwards [(h t).continuousAt.eventually_ne ht] with z hz using (first z hz).deriv
    apply HasDerivAt.congr_of_eventuallyEq _ he
    apply ((hasDerivAt_const t (a*d-b*c)).div ((h t).pow 2) (pow_ne_zero _ ht)).congr_deriv
    simp only [Pi.pow_apply]
    field_simp
    ring
  refine ⟨first x hp,second x hp,?_⟩
  have he : deriv (deriv (frac a b c d)) =ᶠ[𝓝 x] fun z ↦ -2*c*(a*d-b*c)/(c*z+d)^3 := by
    filter_upwards [(h x).continuousAt.eventually_ne hp] with z hz using (second z hz).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  apply ((hasDerivAt_const x (-2*c*(a*d-b*c))).div ((h x).pow 3) (pow_ne_zero _ hp)).congr_deriv
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- **Proved:** Away from the pole the derivative has the determinant's sign,
and skew equals minus the denominator slope divided by the denominator.
The Schwarzian vanishes at every such point for a nonsingular matrix.
**Intuition:** Fractional linear maps are the exact comparison family. -/
@[unconditional]
theorem fractional {a b c d : ℝ} (hd : a*d-b*c ≠ 0) (hp : c*x+d ≠ 0) :
    Regular (frac a b c d) x ∧
    reading (frac a b c d) x = ((a*x+b)/(c*x+d),(a*d-b*c)/(c*x+d)^2,-c/(c*x+d)) ∧
    schwarzian (frac a b c d) x = 0 := by
  have reg : Regular (frac a b c d) x := by
    have he : ContinuousAt (fun z ↦ c*z+d) x := by fun_prop
    filter_upwards [he.eventually_ne hp] with t ht
    obtain ⟨h₁,h₂,h₃⟩ := jets (a := a) (b := b) ht
    exact ⟨h₁.differentiableAt,h₂.differentiableAt,h₃.differentiableAt⟩
  obtain ⟨h₁,h₂,h₃⟩ := jets (a := a) (b := b) hp
  refine ⟨reg,?_,?_⟩
  · simp only [reading,skew,h₁.deriv,h₂.deriv,Prod.mk.injEq]
    refine ⟨rfl,trivial,?_⟩
    generalize a*d-b*c = D at hd ⊢
    field_simp
  · unfold schwarzian skew
    rw [h₃.deriv,h₂.deriv,h₁.deriv]
    field_simp
    ring

/-- **Proved:** At any finite base point the reading reconstructs the entire
map wherever both chart values exist. The dilation is positive precisely
when the determinant is positive.
**Intuition:** The three readings describe an oriented change of coordinate. -/
@[unconditional]
theorem reconstruct {a b c d : ℝ} (hd : a*d-b*c ≠ 0) (hp : c*x+d ≠ 0)
    (t : ℝ) (ht : c*(x+t)+d ≠ 0) :
    let j := reading (frac a b c d) x
    (0 < j.2.1 ↔ 0 < a*d-b*c) ∧ 1-j.2.2*t ≠ 0 ∧
    frac a b c d (x+t) = j.1 + j.2.1*t/(1-j.2.2*t) := by
  rw [(fractional hd hp).2.1]
  dsimp only
  have h : 1 - -c/(c*x+d)*t = (c*(x+t)+d)/(c*x+d) := by field_simp; ring
  rw [h]
  refine ⟨div_pos_iff_of_pos_right (sq_pos_of_ne_zero hp),div_ne_zero ht hp,?_⟩
  unfold frac
  rw [← sub_eq_iff_eq_add', div_sub_div _ _ ht hp]
  field_simp [hp,ht]
  ring

/-- **Proved:** Every noncritical second-order reading is attained by a unique
matrix with lower-right entry one. Its third derivative is forced.
**Intuition:** Agreement through second order leaves the Schwarzian as a test. -/
@[unconditional]
theorem unique_model (φ A K : ℝ) (hA : A ≠ 0) :
    let model := frac (A-φ*K) φ (-K) 1
    reading model 0 = (φ,A,K) ∧ schwarzian model 0 = 0 ∧
    ∀ a b c : ℝ, a-b*c ≠ 0 → reading (frac a b c 1) 0 = (φ,A,K) →
      a = A-φ*K ∧ b = φ ∧ c = -K := by
  have h : (A-φ*K)*1-φ*(-K) = A := by ring
  have hi := fractional (x := 0) (a := A-φ*K) (d := 1) (b := φ) (c := -K)
    (by rw [h]; exact hA) (by simp)
  refine ⟨by simpa [h] using hi.2.1,hi.2.2,?_⟩
  intro a b c hd he
  rw [(fractional (a := a) (b := b) (c := c) (d := 1) (x := 0)
    (by simpa using hd) (by simp)).2.1] at he
  simp only [mul_zero,zero_add,one_pow,div_one,mul_one,Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl,rfl⟩
  exact ⟨by ring,rfl,by ring⟩

/-- **Proved:** Any normalised matrix matching three admissible image marks
has the same real reading. The derivative is the determinant, including the
correction for skew times translation.
**Intuition:** The reciprocal third mark records the pole of the chart. -/
@[unconditional]
theorem marked_reading (b y h a u c : ℝ) (hby : b ≠ y) (hbh : b*h ≠ 1) (hyh : y*h ≠ 1)
    (he : ∀ i, propEq (mob (change u a c) (marks 0 1 0 i)) (marks b y h i)) :
    let v := (y-b)/(1-y*h)
    reading (frac a u c 1) 0 = (b,v*(1-b*h),-v*h) := by
  have hs := reconstruct_frame b y h (by exact_mod_cast hby) (by exact_mod_cast hbh)
    (by exact_mod_cast hyh)
  obtain ⟨hu,ha,hc⟩ := hs.2.2 u a c he
  have hu' : u = b := by exact_mod_cast hu
  have ha' : a = (y-b)/(1-y*h) := by exact_mod_cast ha
  have hc' : c = (y-b)/(1-y*h)*h := by exact_mod_cast hc
  have hd := hs.1
  change (change b (((y:ℂ)-b)/(1-y*h)) _).det ≠ 0 at hd
  rw [← hc,← ha,← hu] at hd
  rw [change,Matrix.det_fin_two] at hd
  change (a:ℂ)*1-u*c ≠ 0 at hd
  have hdet : a*1-u*c ≠ 0 := by exact_mod_cast hd
  rw [(fractional hdet (x := 0) (by simp)).2.1]
  simp only [hu',ha',hc',Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

/-- **Proved:** Transporting the reference triple and a finite fourth mark
by the same invertible matrix preserves the recovered coordinate, even when
one of the images is at infinity.
**Intuition:** A fourth mark compares the two frames without choosing a pole. -/
@[unconditional]
theorem fourth {F : Type*} [Field F] (g : Matrix (Fin 2) (Fin 2) F) (hg : g.det ≠ 0)
    (z : F) :
    crossRatio (mob g (0,1)) (mob g (1,1)) (mob g (1,0)) (mob g (z,1)) = z := by
  rw [crossRatio_mob g _ _ _ _ hg (by simp [hdet]) (by simp [hdet])]
  simp [crossRatio,hdet]

/-- **Proved:** A common nonzero rescaling of the matrix leaves the full
reading unchanged.
**Intuition:** Relative dilation is distinct from the choice of representative. -/
@[unconditional]
theorem representative (a b c d l x : ℝ) (hl : l ≠ 0) :
    reading (frac (l*a) (l*b) (l*c) (l*d)) x = reading (frac a b c d) x := by
  have he : frac (l*a) (l*b) (l*c) (l*d) = frac a b c d := by
    funext t
    unfold frac
    rw [mul_assoc,mul_assoc,← mul_add,← mul_add,mul_div_mul_left _ _ hl]
  rw [he]

def harmonic := frac (-1) 2 (-2) 1

/-- **Proved:** The actual half-turn matrix gives readings (2,3,2) and
(0,1/3,-2/3) in this chart. Composition has unit dilation and zero skew.
**Intuition:** The skew on the second leg must be transported first. -/
@[unconditional]
theorem harmonic_return :
    half = change 2 (-1) (-2) ∧
    reading harmonic 0 = (2,3,2) ∧ reading harmonic 2 = (0,1/3,-2/3) ∧
    reading (harmonic ∘ harmonic) 0 = (0,1,0) ∧
    skew harmonic 0 + skew harmonic 2 ≠ 0 := by
  have h (x : ℝ) (hx : -2*x+1 ≠ 0) :=
    fractional (a := -1) (b := 2) (c := -2) (d := 1) (by norm_num) hx
  have h₀ : reading harmonic 0 = (2,3,2) := by
    rw [harmonic,(h 0 (by norm_num)).2.1]
    norm_num
  have h₂ : reading harmonic 2 = (0,1/3,-2/3) := by
    rw [harmonic,(h 2 (by norm_num)).2.1]
    norm_num
  refine ⟨rfl,h₀,h₂,?_⟩
  simp only [reading,Prod.mk.injEq] at h₀ h₂
  have hg : Regular harmonic (harmonic 0) := by rw [h₀.1]; exact (h 2 (by norm_num)).1
  obtain ⟨ha,hk,_⟩ := transport (f := harmonic) (h 0 (by norm_num)).1 hg
    (by rw [h₀.2.1]; norm_num) (by rw [h₀.1,h₂.2.1]; norm_num)
  norm_num [reading,ha,hk,Function.comp_apply,h₀.1,h₂.1,h₀.2.1,h₂.2.1,h₀.2.2,h₂.2.2]

/-- **Proved:** Fixing zero and one still permits every positive derivative
at zero, with skew determined by the derivative.
**Intuition:** Two unframed marks do not fix a relative unit. -/
@[unconditional]
theorem two_marks (r : ℝ) (hr : 0 < r) :
    let f := frac r 0 (r-1) 1
    f 1 = 1 ∧ reading f 0 = (0,r,1-r) := by
  have he := fractional (a := r) (b := 0) (c := r-1) (d := 1) (x := 0)
    (by simpa using hr.ne') (by simp)
  refine ⟨?_,?_⟩
  · simp [frac,hr.ne']
  · rw [he.2.1]
    simp [sub_eq_add_neg,add_comm]

/-- **Proved:** In the chart centred at the two conjugate poles the measured
exchange is multiplication by minus one. The equality includes the affine
pole of the half-turn by using homogeneous coordinates.
**Intuition:** The phase of a half-turn is visible without the affine dilation. -/
@[unconditional]
theorem polar_exchange (z a : ℂ) (ha : a^2 = -3) (hp : 2*z-1+a ≠ 0) :
    let coord := fun p : ℂ × ℂ ↦
      (2*p.1-p.2-a*p.2)/(2*p.1-p.2+a*p.2)
    coord (mob half (z,1)) = -coord (z,1) := by
  have hn : a ≠ 0 := by rintro rfl; norm_num at ha
  have hd : 2*(-z+2) - (-2*z+1) + a*(-2*z+1) ≠ 0 := by
    rw [show 2*(-z+2) - (-2*z+1) + a*(-2*z+1) = -a*(2*z-1+a) by
      linear_combination ha]
    exact mul_ne_zero (neg_ne_zero.mpr hn) hp
  simp only [mob,half,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply,
    neg_one_mul,mul_one]
  rw [← neg_div, div_eq_div_iff hd hp]
  linear_combination (4*z-2)*ha

/-- **Proved:** A cubic perturbation preserves the identity reading at zero
and changes the Schwarzian there by six times its coefficient.
**Intuition:** Matching a frame through second order leaves a third-order test. -/
@[unconditional]
theorem cubic_control (q : ℝ) :
    let f := fun t : ℝ ↦ t + q*t^3
    reading f 0 = (0,1,0) ∧ schwarzian f 0 = 6*q := by
  have h₁ : deriv (fun t : ℝ ↦ t+q*t^3) = fun t ↦ 1+3*q*t^2 := by
    funext t
    exact ((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 3).const_mul q)).deriv.trans
      (by ring)
  have h₂ : deriv (fun t : ℝ ↦ 1+3*q*t^2) = fun t ↦ 6*q*t := by
    funext t
    exact ((((hasDerivAt_id' t).pow 2).const_mul (3*q)).const_add 1).deriv.trans (by ring)
  simp [reading,schwarzian,skew,h₁,h₂]

end

end UniversalRelativityCert.Frontiers.ProjectiveFrameAndSchwarzian
