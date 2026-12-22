import UniversalRelativityCert.Frontiers.InfiniteSheetLimits
import UniversalRelativityCert.Frontiers.RomanHexagonMidpointGrid

/-!
# Modular phases and three-by-three refinement

**Proved:** Sampling a hexagonal modular site reads the Roman winding phase.
The global unitary preserves coefficient support. A hexagonal rotation on the
nine address residues has orbits of sizes one, two and six.
**Intuition:** Modular timing and an operation exposing finer cells play different roles.

**Scope:** Equal subdivisions of a marked two-coordinate mesh, measured characters,
and a specified modular site. The triangular lattice action is on residues.
**Verification status:** The ratio comes from a given hexagonal pair. Its choice,
sampling times, lattice frame and permission to use two transports are inputs.
No smooth founder or dynamical creation of cells is presumed.
-/

namespace UniversalRelativityCert.Frontiers.TriadicModularRefinement

open UniversalRelativityCert.Frontiers.ArakiWoodsTypeIII1TensorFactor
open UniversalRelativityCert.Frontiers.RomanSurfaceToNonCommutingSwitchesAndTypeIII1
open UniversalRelativityCert.Frontiers.RomanHexagonMidpointGrid
open UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation
open UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer (root read native_character)
open UniversalRelativityCert.Frontiers.RomanConductorAndReflection (Space Labels degree label period_law)
open UniversalRelativityCert.Frontiers.InfiniteSheetLimits
open UniversalRelativityCert.Frontiers.PenroseFrontierSampling (orderBit coverBit)
open Filter Topology

noncomputable section

/-- **Proved:** Every configuration keeps its modulus for every modular time.
**Intuition:** On these coordinates even an infinite flow cannot populate a missing mode. -/
@[unconditional]
theorem support_fixed (lam : ℕ → ℝ) (t : ℝ) (x : HInf) (a : FockConfig) :
    ‖globalModU lam t x a‖ = ‖x a‖ ∧ (globalModU lam t x a = 0 ↔ x a = 0) := by
  have h : ‖globalModU lam t x a‖ = ‖x a‖ := by
    change ‖globalModPhase lam t a * x a‖ = _
    rw [norm_mul, norm_globalModPhase, one_mul]
  exact ⟨h, by rw [← norm_eq_zero, h, norm_eq_zero]⟩

def sampleTime (n : ℕ+) := 2 * Real.pi / ((n:ℝ) * Real.log 3)

/-- **Proved:** At a specified fraction of a modular period the two off-diagonal
site phases are the Roman generator and its inverse at every positive order.
**Intuition:** Time sampling reads a chosen level without selecting that level. -/
@[unconditional]
theorem modular_read (q : State) (n : ℕ+) :
    sitePhase (rp2Ratio uHex vHex) (sampleTime n) 2 = read n q 1 ∧
    sitePhase (rp2Ratio uHex vHex) (sampleTime n) 3 = (read n q 1)⁻¹ ∧
    3 * sampleTime (n*3) = sampleTime n := by
  rw [roman_surface_angles_feed_type_iii1_factor.2.1.2.2.2,
    (native_character n q 1).2.2.1, pow_one]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hl : (Real.log 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1:ℝ) < 3)).ne'
  have he : sitePhase (1/3) (sampleTime n) 2 = root n := by
    change Complex.exp _ = Complex.exp (↑(2 * Real.pi * 3 / ((3*n : ℕ+) : ℝ)) * Complex.I)
    congr 1
    rw [one_div, Real.log_inv, sampleTime]
    push_cast
    field_simp
  refine ⟨he, ?_, ?_⟩
  · rw [← he,sitePhase,sitePhase, ← Complex.exp_neg]
    congr 1
    ring
  · unfold sampleTime
    push_cast
    ring

/-- Contragredient phases read on the two site modes in the chosen axial frame. -/
def pairPhase (n : ℕ+) : ℂ × ℂ :=
  (sitePhase (rp2Ratio uHex vHex) (sampleTime n) 2,
   sitePhase (rp2Ratio uHex vHex) (sampleTime n) 3)

def turnPhase (z : ℂ × ℂ) : ℂ × ℂ := (z.2⁻¹, z.1*z.2)

/-- **Proved:** The pair of site phases and its hexagonal turn generate both
independent Roman readouts. Two exponents suffice at every level.
**Intuition:** This needs two address operations. Elapsed time on one site alone
does not supply their independent application. -/
@[unconditional]
theorem phase_address (q : State) (n : ℕ+) (i j : ℕ) :
    turnPhase (pairPhase n) = (read n q 1,1) ∧
    ((pairPhase n)^j)⁻¹ * (turnPhase (pairPhase n))^(i+j) =
      (read n q i, read n q j) := by
  have h : pairPhase n = (root n, (root n)⁻¹) := by
    rw [pairPhase, (modular_read q n).1, (modular_read q n).2.1,
      (native_character n q 1).2.2.1, pow_one]
  have hn : root n ≠ 0 := norm_ne_zero_iff.mp (by rw [(native_character n q 1).2.1]; norm_num)
  have ht : turnPhase (pairPhase n) = (root n,1) := by simp [h,turnPhase,hn]
  rw [ht,h,(native_character n q 1).2.2.1,pow_one,(native_character n q i).2.2.1,
    (native_character n q j).2.2.1]
  refine ⟨rfl,Prod.ext ?_ ?_⟩
  · change (root n ^ j)⁻¹ * root n ^ (i+j) = root n ^ i
    rw [pow_add, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hn), mul_one]
  · change ((root n)⁻¹ ^ j)⁻¹ * (1:ℂ)^(i+j) = root n ^ j
    simp

/-- **Proved:** Exactly the odd subdivision factors preserve the six original
edge midpoints. Three is the least proper such factor.
**Intuition:** In a ternary split the old midpoint stays in the middle child. -/
@[unconditional]
theorem least_split (m : ℕ) :
    ((∀ f, edge (6*m) (knot f)) ↔ m % 2 = 1) ∧
    (1 < m → (∀ f, edge (6*m) (knot f)) → 3 ≤ m) := by
  rw [(edge_iff _).1]
  omega

/-- **Proved:** A mesh retaining the six edge midpoints and containing the
70-cover has precisely the odd multiples of 210 as possible orders. -/
@[unconditional]
theorem joint_mesh (N : ℕ) :
    ((∀ f, edge N (knot f)) ∧ 70 ∣ N) ↔ N % 420 = 210 := by
  rw [(edge_iff _).1]
  omega

/-- **Proved:** Tripling each coordinate preserves both constraints at every depth. -/
@[unconditional]
theorem mesh_tower (j : ℕ) :
    (∀ f, edge (210 * 3^j) (knot f)) ∧ 70 ∣ 210 * 3^j := by
  apply (joint_mesh _).mpr
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ, ← mul_assoc]; omega

abbrev Cell := ZMod 3 × ZMod 3

/-- Rotation through sixty degrees in lattice coordinates with axes sixty degrees apart. -/
def rot {R : Type} [CommRing R] (v : R × R) : R × R := (-v.2,v.1 + v.2)

def hex : Fin 6 → Cell := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

/-- **Proved:** The lattice turn fixes the centre, interchanges the two nonzero
diagonal residues and cycles the six remaining residues exactly once.
**Intuition:** The two exceptional residues arise from arithmetic modulo three. -/
@[unconditional]
theorem cell_orbits :
    rot (0 : Cell) = 0 ∧ rot ((1,1) : Cell) = (-1,-1) ∧ rot ((-1,-1) : Cell) = (1,1) ∧
    (∀ i, rot (hex i) = hex (i+1)) ∧
    (∀ v : Cell, v.1 ≠ v.2 ↔ ∃! i, hex i = v) := by
  simp only [ExistsUnique]
  decide

def address {R : Type} [CommRing R] (v w : R × R) : R × R :=
  (w.1*v.1 + w.2*(rot v).1, w.1*v.2 + w.2*(rot v).2)

/-- **Proved:** A displacement and its turn can address all nine positions
exactly when the displacement is off the diagonal. -/
@[unconditional]
theorem reachability :
    ∀ v : Cell, (∀ x : Cell, ∃ k : Cell, address v k = x) ↔ v.1 ≠ v.2 := by
  decide

/-- **Proved:** Opposite shifts and the turned shift are an integral basis
over every commutative ring. Equal shifts and their turn lose a direction modulo three.
**Intuition:** The inverse address works before and after every reduction. -/
@[unconditional]
theorem opposite_basis {R : Type} [CommRing R] (x k : R × R) :
    (address (1,-1) k = x ↔ k = (-x.2,x.1+x.2)) ∧
    (address (1,1) k = x → x.2 - x.1 = 3*k.2) := by
  simp only [address, rot]
  constructor
  · constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  · rintro rfl
    ring

/-- The centre digit and its eight neighbours, retaining the parent. -/
def child (p : ℤ × ℤ) (d : Fin 3 × Fin 3) : ℤ × ℤ :=
  (3*p.1 + d.1.val - 1, 3*p.2 + d.2.val - 1)

/-- **Proved:** Each fine address has a unique parent and digit pair. The centre
child represents the same centre under refinement.
**Intuition:** Retaining the digits makes the step reversible. -/
@[unconditional]
theorem refinement :
    Function.Bijective (fun y : (ℤ × ℤ) × (Fin 3 × Fin 3) ↦ child y.1 y.2) ∧
    ∀ p, child p (1,1) = (3*p.1,3*p.2) := by
  refine ⟨⟨?_,?_⟩, ?_⟩
  · rintro ⟨⟨a,b⟩,⟨i,j⟩⟩ ⟨⟨c,d⟩,⟨u,v⟩⟩ h
    simp only [child,Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨a,b⟩
    refine ⟨(((a+1)/3,(b+1)/3), (⟨((a+1)%3).toNat,by omega⟩,⟨((b+1)%3).toNat,by omega⟩)), ?_⟩
    simp only [child,Prod.mk.injEq]
    omega
  · intro p
    simp [child]

/-- **Proved:** A digit pair is outside the chosen representative square after
turning. Reduction without a carry loses the next address.
**Intuition:** The nine-residue picture does not give a rotation of nine independent
subtiles with fixed parent. -/
@[unconditional]
theorem carry :
    rot (child (0,0) (2,2)) = child (0,1) (0,0) ∧
    ∀ d, rot (child (0,0) (2,2)) ≠ child (0,0) d := by
  decide

def level (j : ℕ) : ℕ+ := ⟨210 * 3^j, by positivity⟩
def channel (q : State) (j : ℕ) := label q (level j) 30

/-- **Proved:** At every ternary stage, label 30 has order seven times a
power of three and is selected. Cubing the next phase recovers the old phase.
**Intuition:** The tower grows without introducing any new prime after the seed. -/
@[unconditional]
theorem channel_law (q : State) (j : ℕ) :
    (degree (channel q j) : ℕ) = 7*3^j ∧ active (channel q j) ∧
    (channel q (j+1)).val ^ 3 = (channel q j).val := by
  have hd : (degree (channel q j) : ℕ) = 7*3^j := by
    change (UniversalRelativityCert.Frontiers.RomanConductorAndReflection.conductor (level j) q 30 : ℕ) = _
    rw [(period_law _ 1 q 30).1]
    change 210*3^j / Nat.gcd (210*3^j) 30 = _
    have hg : 30 ∣ 210*3^j := dvd_mul_of_dvd_left (by decide) _
    rw [Nat.gcd_eq_right hg, show 210*3^j = 30*(7*3^j) by ring, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨hd, ?_, ?_⟩
  · rw [active, hd, orderBit]
    apply ite_eq_left
    refine ⟨dvd_mul_right _ _, j+1, ?_⟩
    rw [pow_succ']
    exact mul_dvd_mul (by decide) (pow_dvd_pow_of_dvd (by decide) _)
  · have hl : level (j+1) = level j * 3 := by
      apply PNat.eq
      change 210*3^(j+1) = 210*3^j*3
      ring
    change read (level (j+1)) q 30 ^ 3 = read (level j) q 30
    rw [hl]
    exact (native_character (level j) q 30).2.2.2.2 3

/-- **Proved:** Starting at six and tripling both axes forever never
exposes any of the selected characters.
**Intuition:** Ternary subdivision can preserve a seed but cannot supply a missing seven. -/
@[unconditional]
theorem six_misses (q : State) (j k : ℕ) :
    ¬ active (label q ⟨6*3^j, by positivity⟩ k) := by
  intro h
  have he : 7 ∣ (degree (label q ⟨6*3^j, by positivity⟩ k) : ℕ) := by
    unfold active orderBit at h
    split at h
    · exact ‹_ ∧ _›.1
    · exact absurd h zero_ne_one
  let n : ℕ+ := ⟨6*3^j, by positivity⟩
  have hd : 7 ∣ 6*3^j := by
    change 7 ∣ (n : ℕ)
    apply he.trans
    change (UniversalRelativityCert.Frontiers.RomanConductorAndReflection.conductor n q k : ℕ) ∣ (n : ℕ)
    rw [(period_law n 1 q k).1]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hp : Nat.Prime 7 := by decide
  exact (by decide : ¬ 7 ∣ 3) (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left (by decide)))

/-- **Proved:** A single selected square-summable observer supported on this ternary
chain distinguishes every tick, with close returns at factorial times.
**Intuition:** Faithful timing requires neither every prime power nor fresh primes. -/
@[unconditional]
theorem ternary_observer (q : State) :
    ∃ x : Space q, UniversalRelativityCert.Frontiers.InfiniteSheetLimits.select q x = x ∧ Function.Injective (tick x) ∧
      (∀ z, z ∉ Set.range (channel q) → x z = 0) ∧
      Tendsto (fun n : ℕ ↦ tick x n.factorial) atTop (𝓝 x) := by
  have hi : Function.Injective (channel q) := by
    intro i j he
    have h := congrArg (fun z : Labels q ↦ (degree z : ℕ)) he
    simp only [(channel_law q _).1] at h
    have heq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) h
    have hmono : StrictMono (fun m : ℕ ↦ (3:ℕ)^m) :=
      fun _ _ hlt ↦ Nat.pow_lt_pow_right (by decide) hlt
    exact hmono.injective heq
  have hb (j : ℕ) : j < (degree (channel q j) : ℕ) := by
    rw [(channel_law q j).1]
    have := Nat.lt_pow_self (n := j) (by decide : 1 < 3)
    omega
  obtain ⟨x,hx,hf,hs⟩ := faithful_on (channel q) hi (fun j ↦ (channel_law q j).2.1) hb
  exact ⟨x,hx,hf,hs,factorial_return x⟩

end

end UniversalRelativityCert.Frontiers.TriadicModularRefinement
