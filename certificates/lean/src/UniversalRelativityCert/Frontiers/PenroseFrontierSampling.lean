import UniversalRelativityCert.Frontiers.PenroseFixedCutWalk
import UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes
import UniversalRelativityCert.Frontiers.BSD.GrowingRankAllPlacesSelmerCovolumeTower
import UniversalRelativityCert.Frontiers.YangMills.GrowingRankAllPlacesMirrorCovolumeGap

/-!
# What a missed Penrose class can change

**Proved:** Paired lifts are necessary for the order-two Hodge test. Class
sampling changes Selmer dimensions by a restriction rank. Complementary
observations suffice for a two-step contraction under local loss estimates.
**Intuition:** An invisible occurrence can affect a relation, a kernel or a transfer.

**Scope:** The centred mirror walk, character relations on the 70k tower,
finite-dimensional local conditions and transfer estimates on a complement.
**Verification status:** Identifying these observations with cycle data,
arithmetic local conditions or gauge-invariant dynamics requires separate maps.
No smooth founder is used. The walk uses the established real interpolation.
-/

namespace UniversalRelativityCert.Frontiers.PenroseFrontierSampling

open UniversalRelativityCert.Frontiers.PenroseWallClearance (Lift regular total shift_iff)
open UniversalRelativityCert.Frontiers.PenroseFixedCutWalk (tile event three_classes)
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
open UniversalRelativityCert.Frontiers.Hodge.M70kExactOrder2TorsionTowerAndNextPrimes

noncomputable section

def ticks (h : Lift) (j : ℤ) := ∃ k : ℤ, total (tile h k) = j
def cells (h : Lift) (j : ℤ) := ∃ t : ℝ, (∀ i, ¬ event h t i) ∧ total (tile h t) = j
def base (h : Lift) := total h % 5
def sign (h : Lift) : ℤ := if base h ≤ 2 then 1 else -1
def missed (h : Lift) := base h + 2 * sign h

/-- **Proved:** One additional class completes all tick observations along a
regular mirror walk. It never appears among the ticks.
**Intuition:** This specifies the missing test without selecting a lift of it. -/
@[unconditional]
theorem missing_class {h : Lift} (hh : regular h) :
    (∀ j, cells h j ↔ ticks h j ∨ j = missed h) ∧ ¬ ticks h (missed h) := by
  constructor
  · intro j
    rw [cells, ticks, (three_classes hh).1, (three_classes hh).2]
    exact or_assoc.symm
  · rw [ticks, (three_classes hh).2]
    unfold missed sign base
    split <;> omega

section Hodge

private theorem ind_pair (M : ℕ) (w : ℕ → ZMod 2) (i : ℕ) (hl : 0 < i) (hu : i < M) :
    (∑ j ∈ Finset.Ico 1 M, w j * (if j = i then (1 : ZMod 2) else 0)) = w i := by
  rw [Finset.sum_eq_single i (fun _ _ he ↦ by simp [he])
    (fun he ↦ (he (Finset.mem_Ico.mpr ⟨hl,hu⟩)).elim)]
  simp

/-- A functional compatible with the native relation generators, including the
two-term distribution relation at two with its tail removed. -/
def descends (M : ℕ) (w : ℕ → ZMod 2) :=
  ∀ g : RelGen M, pairF2 M w (relVecF2 M g) = 0

/-- **Proved:** The actual two-term Hasse–Davenport generator gives the
value at the double as the sum of the two values half a level apart.
**Intuition:** Equating the two lifts erases the double in characteristic two. -/
@[unconditional]
theorem dyadic_test {M r : ℕ} (hm : 2 ∣ M) (hr : 0 < r) (hu : r < M/2)
    {w : ℕ → ZMod 2} (hw : descends M w) :
    w (2*r) = w r + w (r+M/2) := by
  have he := hw (.hdNoTail 2 r (by decide) hm hr hu)
  have ha : r < M := by omega
  have hb : r + M/2 < M := by omega
  have hc : 2*r < M := by omega
  have eq (i : ℕ) :
      relVecF2 M (.hdNoTail 2 r (by decide) hm hr hu) i =
        (if i = r then 1 else 0) + (if i = r+M/2 then 1 else 0) -
        (if i = 2*r then 1 else 0) := by
    simp only [relVecF2, relVecZ, f2Red, Fin.sum_univ_two]
    simp [Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]
  unfold pairF2 at he
  simp only [eq, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ind_pair M w r hr ha, ind_pair M w (r+M/2) (by omega) hb,
    ind_pair M w (2*r) (by omega) hc] at he
  exact (sub_eq_zero.mp he).symm

/-- **Proved:** A compatible detector of the lifted six-character class
must distinguish a pair of lifts on the embedded level 70, at every depth.
**Intuition:** The arithmetic requires information finer than all five residues. -/
@[unconditional]
theorem split_required {k : ℕ} (hk : 1 ≤ k) {w : ℕ → ZMod 2}
    (hw : descends (70*k) w)
    (hd : (∑ i : Fin 6, w (ka70 k i % (70*k))) ≠ 0) :
    ∃ r : ℕ, 0 < r ∧ r < 35 ∧ w (k*r) ≠ w (k*(r+35)) := by
  by_contra! h
  have hz (r : ℕ) (hl : 0 < r) (hu : r < 35) : w (k*(2*r)) = 0 := by
    have ht := dyadic_test (M := 70*k) (r := k*r) (by omega)
      (Nat.mul_pos hk hl) (by
        have := Nat.mul_lt_mul_of_pos_left hu hk
        rw [show (70*k)/2 = k*35 by omega]
        exact this) hw
    rw [show (70*k)/2 = k*35 by omega, ← Nat.mul_add, ← h r hl hu,
      show 2*(k*r) = k*(2*r) by ring] at ht
    rw [ht, ← two_mul, show (2:ZMod 2) = 0 by decide, zero_mul]
  apply hd
  apply Finset.sum_eq_zero
  intro i _
  have ha : a70 i < 70 := by fin_cases i <;> decide
  rw [ka70, Nat.mod_eq_of_lt (by simpa [mul_comm] using Nat.mul_lt_mul_of_pos_left ha hk :
      k*a70 i < 70*k)]
  fin_cases i
  · exact (h 1 (by decide) (by decide)).trans (hz 18 (by decide) (by decide))
  · exact hz 10 (by decide) (by decide)
  · exact hz 12 (by decide) (by decide)
  · exact hz 21 (by decide) (by decide)
  · exact (h 26 (by decide) (by decide)).symm.trans (hz 13 (by decide) (by decide))
  · exact hz 31 (by decide) (by decide)

/-- **Proved:** The existing tower character detector splits two indices with
the same residue modulo five at every positive k.
**Intuition:** Even observing all four windows and the omitted zero class
cannot recover this test from pointwise five-class weights. -/
@[unconditional]
theorem hodge_separation {k : ℕ} (hk : 1 ≤ k) :
    ∃ w : ℕ → ZMod 2, descends (70*k) w ∧
      (∑ i : Fin 6, w (ka70 k i % (70*k))) = 1 ∧
      ¬ ∃ f : ℕ → ZMod 2, ∀ j : ℕ, 0 < j → j < 70 → w (k*j) = f ((k*j)%5) := by
  obtain ⟨a,b,d,hm,hb,hd⟩ := exists_factor_3_7 (M := 70*k) (by omega) (by omega)
  let w := w737Vec (70*k) b d
  have hw : descends (70*k) w := w737_vanishes_on_relGen hm hb hd
  have : Fact (1 < 70*k) := ⟨by omega⟩
  have hs : (∑ i : Fin 6, w (ka70 k i % (70*k))) = 1 := by
    simpa [w, ZMod.val_one] using w737_pair_u_ka70 (1 : (ZMod (70*k))ˣ) hk hm hb hd
  refine ⟨w,hw,hs,?_⟩
  obtain ⟨r,hl,hu,hn⟩ := split_required hk hw (hs ▸ one_ne_zero)
  rintro ⟨f,hf⟩
  apply hn
  rw [hf r hl (by omega), hf (r+35) (by omega) (by omega), Nat.mul_add,
    show (k*r + k*35)%5 = (k*r)%5 by omega]

/-- A single rule on character orders. No level-dependent choice of weights. -/
def orderBit (d : ℕ) : ZMod 2 := by
  classical
  exact if 7 ∣ d ∧ ∃ n : ℕ, d ∣ 21^n then 1 else 0

def coverBit (M j : ℕ) : ZMod 2 :=
  if 1 ≤ j ∧ j < M then orderBit (ordMod M j) else 0

private theorem cover_eq {M a b D : ℕ} (he : M = 3^a * 7^b * D)
    (hc : Nat.Coprime D 21) : coverBit M = w737Vec M b D := by
  classical
  funext j
  by_cases hj : 1 ≤ j ∧ j < M
  · have hd : ordMod M j ∣ M := by
      refine ⟨Nat.gcd j M, ?_⟩
      rw [ordMod, Nat.mod_eq_of_lt hj.2, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    have hiff : (∃ n : ℕ, ordMod M j ∣ 21^n) ↔ ordMod M j ∣ 3^a * 7^b := by
      constructor
      · rintro ⟨n,hn⟩
        have hd' : ordMod M j ∣ 3^a * 7^b * D := hd.trans (dvd_of_eq he)
        exact ((hc.pow_right n).coprime_dvd_right hn).symm.dvd_of_dvd_mul_right hd'
      intro h
      refine ⟨a+b, h.trans ?_⟩
      rw [show (21:ℕ) = 3*7 by decide,mul_pow]
      exact Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
    simp only [coverBit, ite_eq_left hj, orderBit, w737Vec, hiff,
      inW737_iff_ordMod he hc hj.1 hj.2]
  · simp [coverBit,hj,w737Vec,inW737, show ¬(1 ≤ j ∧ j < M ∧ D ∣ j ∧ ¬7^b*D ∣ j)
      from fun h ↦ hj ⟨h.1,h.2.1⟩]

/-- **Proved:** A single order predicate agrees with the native detector
at each level, commutes with further refinement and distinguishes 20k from
55k in the zero residue class, uniformly through the 70k tower.
**Intuition:** Refinement preserves this relation witness even when every
observation based on the five-class projection identifies the two inputs. -/
@[unconditional]
theorem coherent_detector {k : ℕ} (hk : 1 ≤ k) :
    descends (70*k) (coverBit (70*k)) ∧
    (∑ i : Fin 6, coverBit (70*k) (ka70 k i % (70*k))) = 1 ∧
    (∀ M m j : ℕ, 0 < m → coverBit (M*m) (m*j) = coverBit M j) ∧
    coverBit (70*k) (k*20) = 1 ∧ coverBit (70*k) (k*55) = 0 := by
  have transport (M m j : ℕ) (hm : 0 < m) : coverBit (M*m) (m*j) = coverBit M j := by
    have he : 1 ≤ m*j ↔ 1 ≤ j := by
      rw [show 1 ≤ m*j ↔ 0 < m*j from Iff.rfl, Nat.mul_pos_iff_of_pos_left hm]
      rfl
    simp only [coverBit,he,show M*m = m*M by ring, Nat.mul_lt_mul_left hm]
    rw [mul_comm m M,ordMod_mul_lift hm]
  obtain ⟨a,b,d,hm,hb,hd⟩ := exists_factor_3_7 (M := 70*k) (by omega) (by omega)
  refine ⟨?_, ?_, transport, ?_⟩
  · rw [cover_eq hm hd]
    exact w737_vanishes_on_relGen hm hb hd
  · have : Fact (1 < 70*k) := ⟨by omega⟩
    rw [cover_eq hm hd]
    simpa [ZMod.val_one] using w737_pair_u_ka70 (1 : (ZMod (70*k))ˣ) hk hm hb hd
  · rw [transport 70 k 20 hk,transport 70 k 55 hk,
      cover_eq (by decide : 70 = 3^0 * 7^1 * 10) (by decide)]
    decide

end Hodge

section BSD

open UniversalRelativityCert.Arithmetic.PadicInfinityMonodromySelmerAndFitTwists
open UniversalRelativityCert.Frontiers.BSD.GrowingRankAllPlacesSelmerCovolumeTower
open Module (finrank)

variable {K X V : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup V] [Module K V]

/-- Keep the simultaneous local tests at the sampled classes. This models
class-indexed linear conditions, excluding history-dependent ones. -/
def tests (P : ℤ → Prop) (L : ℤ → Submodule K V) : Submodule K V where
  carrier := {x | ∀ j, P j → x ∈ L j}
  zero_mem' := fun j _ ↦ (L j).zero_mem
  add_mem' := fun hx hy j hj ↦ (L j).add_mem (hx j hj) (hy j hj)
  smul_mem' := fun a _ hx j hj ↦ (L j).smul_mem a (hx j hj)

/-- **Proved:** The full intersection is exactly the tick intersection
refined by one additional local condition.
**Intuition:** Repeated visits to the same class add no new linear constraint. -/
@[unconditional]
theorem full_tests {h : Lift} (hh : regular h) (L : ℤ → Submodule K V) :
    tests (cells h) L = tests (ticks h) L ⊓ L (missed h) := by
  ext x
  change (∀ j, cells h j → x ∈ L j) ↔ (∀ j, ticks h j → x ∈ L j) ∧ x ∈ L (missed h)
  simp only [(missing_class hh).1]
  constructor
  · intro hi
    exact ⟨fun j hj ↦ hi j (Or.inl hj), hi _ (Or.inr rfl)⟩
  rintro ⟨hi,hm⟩ j (hj|rfl)
  · exact hi j hj
  · exact hm

/-- Residual localisation into the quotient by a newly imposed condition. -/
def residualMap (φ : X →ₗ[K] V) (A B : Submodule K V) :=
  B.mkQ.comp (φ.comp (selmerSubmodule φ A).subtype)

variable [FiniteDimensional K X]

/-- **Proved:** For arbitrary localisation, the dimension lost is exactly
the rank of the extra quotient map restricted to the old Selmer space.
**Intuition:** Only local directions reached by surviving global classes count. -/
@[unconditional]
theorem restriction_rank (φ : X →ₗ[K] V) (A B : Submodule K V) :
    finrank K (selmerSubmodule φ A) = finrank K (selmerSubmodule φ (A ⊓ B)) +
      finrank K (LinearMap.range (residualMap φ A B)) := by
  let S := selmerSubmodule φ A
  let u := residualMap φ A B
  have he : (LinearMap.ker u).map S.subtype = selmerSubmodule φ (A ⊓ B) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y.property, ?_⟩
      exact (Submodule.Quotient.mk_eq_zero B).mp (show B.mkQ (φ y.val) = 0 from hy)
    · rintro ⟨ha,hb⟩
      exact ⟨⟨x,ha⟩, (Submodule.Quotient.mk_eq_zero B).mpr hb, rfl⟩
  rw [← he, Submodule.finrank_map_subtype_eq, add_comm]
  exact (LinearMap.finrank_range_add_finrank_ker u).symm

/-- **Proved:** The hidden local codimension splits exactly into loss on the
global Selmer side and gain on the dual side. In particular it bounds the loss.
**Intuition:** A missed constraint can be invisible globally and still affect the dual. -/
@[unconditional]
theorem selmer_split [FiniteDimensional K V] {h : Lift} (hh : regular h) (L : ℤ → Submodule K V)
    (φ : X →ₗ[K] V) (B : V →ₗ[K] V →ₗ[K] K)
    (hB : ∀ x, (∀ y, B x y = 0) → x = 0) :
    let A := tests (ticks h) L
    let F := tests (cells h) L
    let r := finrank K (LinearMap.range (residualMap φ A (L (missed h))))
    finrank K (selmerSubmodule φ A) = finrank K (selmerSubmodule φ F) + r ∧
    finrank K (selmerDualSubmodule φ B A) + finrank K A =
      finrank K (selmerDualSubmodule φ B F) + finrank K F + r ∧
    r + finrank K F ≤ finrank K A := by
  intro A F r
  have he : F = A ⊓ L (missed h) := full_tests hh L
  have hr : finrank K (selmerSubmodule φ A) = finrank K (selmerSubmodule φ F) + r := by
    rw [he]
    exact restriction_rank φ _ _
  have hd := selmer_euler_characteristic_nat φ B hB A
  have hf := selmer_euler_characteristic_nat φ B hB F
  refine ⟨hr, by omega, ?_⟩
  let g : A →ₗ[K] V ⧸ L (missed h) := (L (missed h)).mkQ.comp A.subtype
  have him : LinearMap.range (residualMap φ A (L (missed h))) ≤ LinearMap.range g := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨φ x.1, x.2⟩,rfl⟩
  have hle : r ≤ finrank K (LinearMap.range g) := Submodule.finrank_mono him
  have hh' := restriction_rank (LinearMap.id : V →ₗ[K] V) A (L (missed h))
  change finrank K A = finrank K ↥(A ⊓ L (missed h) : Submodule K V) +
    finrank K (LinearMap.range g) at hh'
  rw [he]
  omega

/-- **Proved:** One missing class can cost the entire dimension at identity
localisation. At zero localisation the same constraint costs nothing.
**Intuition:** There is no one-dimensional bound from the number of missed labels. -/
@[unconditional]
theorem extreme_tests {h : Lift} (hh : regular h) (K V : Type*) [Field K]
    [AddCommGroup V] [Module K V] :
    let L : ℤ → Submodule K V := fun j ↦ if j = missed h then ⊥ else ⊤
    tests (ticks h) L = ⊤ ∧ tests (cells h) L = ⊥ ∧
    selmerSubmodule (LinearMap.id : V →ₗ[K] V) (tests (cells h) L) = ⊥ ∧
    selmerSubmodule (0 : V →ₗ[K] V) (tests (cells h) L) = ⊤ := by
  intro L
  have ht : tests (ticks h) L = ⊤ := by
    apply top_unique
    intro x _ j hj
    have hn : j ≠ missed h := fun he ↦ (missing_class hh).2 (he ▸ hj)
    simp [L,hn]
  have hf : tests (cells h) L = ⊥ := by rw [full_tests hh, ht]; simp [L]
  rw [hf]
  exact ⟨ht,rfl,by simp [selmerSubmodule],by simp [selmerSubmodule]⟩

/-- **Proved:** With the full Selmer dimension formula and a nondegenerate
alternating form on the residual part, the reduced tick dimension has the
rank parity exactly when the additional restriction has even rank.
**Intuition:** A parity agreement does not rule out loss of an even number
of dimensions. The arithmetic hypotheses require separate verification. -/
@[unconditional]
theorem parity_test {h : Lift} (hh : regular h)
    {U W D : Type*} [AddCommGroup U] [Module (ZMod 2) U] [FiniteDimensional (ZMod 2) U]
    [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup D] [Module (ZMod 2) D] [FiniteDimensional (ZMod 2) D]
    (L : ℤ → Submodule (ZMod 2) W) (φ : U →ₗ[ZMod 2] W)
    (B : D →ₗ[ZMod 2] D →ₗ[ZMod 2] ZMod 2)
    (halt : ∀ x, B x x = 0) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0)
    {r e : ℕ} (he : finrank (ZMod 2) (selmerSubmodule φ (tests (cells h) L)) =
      r + e + finrank (ZMod 2) D) :
    let A := tests (ticks h) L
    (finrank (ZMod 2) (selmerSubmodule φ A) - e) % 2 = r % 2 ↔
      Even (finrank (ZMod 2) (LinearMap.range (residualMap φ A (L (missed h))))) := by
  intro A
  have hr := restriction_rank φ A (L (missed h))
  rw [full_tests hh] at he
  obtain ⟨k,hk⟩ := even_finrank_of_alt_nondeg_zmod2 D B halt hnd
  rw [Nat.even_iff]
  unfold A at *
  omega

/-- **Proved:** For a decreasing family of local conditions with fixed
finite-dimensional global source, one finite restriction already cuts out
the entire infinite intersection, including when the local space is infinite.
**Intuition:** Growth at infinity needs new global directions or a different
notion of completion. There is no bound here on the stabilisation depth. -/
@[unconditional]
theorem fixed_source_limit (φ : X →ₗ[K] V) (L : ℕ → Submodule K V) (hl : Antitone L) :
    ∃ n : ℕ, ∀ m ≥ n, selmerSubmodule φ (L m) = selmerSubmodule φ (⨅ i, L i) := by
  classical
  let S (i : ℕ) := selmerSubmodule φ (L i)
  have hs : Antitone S := fun _ _ h ↦ Submodule.comap_mono (hl h)
  have hex : ∃ d : ℕ, ∃ i, finrank K (S i) = d := ⟨_,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec hex
  have he (i : ℕ) (hi : n ≤ i) : S i = S n := by
    apply Submodule.eq_of_le_of_finrank_le (hs hi)
    rw [hn]
    exact Nat.find_min' hex ⟨i,rfl⟩
  refine ⟨n, fun m hm ↦ le_antisymm ?_ (Submodule.comap_mono (iInf_le L m))⟩
  intro x hx
  change φ x ∈ ⨅ i, L i
  rw [Submodule.mem_iInf]
  intro i
  have ht : x ∈ S (max i m) := by rw [he _ (by omega), ← he m hm]; exact hx
  exact hs (le_max_left i m) ht

end BSD

section YM

open UniversalRelativityCert.Frontiers.YangMills.GrowingRankAllPlacesMirrorCovolumeGap

/-- Shift representative. The same tick sets apply to every lift of this class. -/
def offset (c : ℤ) : Lift := ![c,0,0,0,0]

private theorem tick_pair (c : ℤ) (hc : 1 ≤ c ∧ c ≤ 4) (j : ℤ) :
    ticks (offset c) j ↔ j = c ∨ j = c + (if c ≤ 2 then 1 else -1) := by
  have ht : total (offset c) = c := by simp [total,offset]
  have hm : total (offset c) % 5 = c := by omega
  have hr : regular (offset c) := (shift_iff _).mpr (by omega)
  unfold ticks
  simpa only [hm] using (three_classes hr).2 j

/-- **Proved:** Opposite shifts one and four partition the four windows at
integer ticks. Opposite shifts two and three observe exactly the same pair.
**Intuition:** Reversal by itself need not repair an observation defect. -/
@[unconditional]
theorem reversal_pairs (j : ℤ) :
    (ticks (offset 1) j ↔ j = 1 ∨ j = 2) ∧
    (ticks (offset 4) j ↔ j = 4 ∨ j = 3) ∧
    (ticks (offset 2) j ↔ j = 2 ∨ j = 3) ∧
    (ticks (offset 3) j ↔ j = 2 ∨ j = 3) := by
  rw [tick_pair 1 (by decide), tick_pair 4 (by decide),
    tick_pair 2 (by decide), tick_pair 3 (by decide)]
  norm_num
  tauto

variable {E : Type*}

/-- Sum over observed classes once each. No frequency or time averaging. -/
def seen (h : Lift) (D : ℤ → E → ℝ) (x : E) : ℝ := by
  classical
  exact ∑ j ∈ Finset.Icc (1:ℤ) 4, if ticks h j then D j x else 0

def allEnergy (D : ℤ → E → ℝ) (x : E) := ∑ j ∈ Finset.Icc (1:ℤ) 4, D j x

/-- **Proved:** The two complementary tick observations recover the full
sum for every state. The middle pair has identical sums.
**Intuition:** Combine records of the same intermediate state. -/
@[unconditional]
theorem coverage (D : ℤ → E → ℝ) (x : E) :
    seen (offset 1) D x + seen (offset 4) D x = allEnergy D x ∧
    seen (offset 2) D x = seen (offset 3) D x := by
  classical
  unfold seen allEnergy
  rw [← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨h₁,h₄,_⟩ := reversal_pairs j
    rw [Finset.mem_Icc] at hj
    simp only [h₁,h₄]
    split_ifs <;> first | ring1 | exfalso; omega
  · apply Finset.sum_congr rfl
    intro j _
    obtain ⟨_,_,h₂,h₃⟩ := reversal_pairs j
    simp only [h₂,h₃]

variable [NormedAddCommGroup E]

/-- **Proved:** Output loss of the first step and input loss of the second
on complementary tick sets imply contraction of their composition. The maps
need not commute. The lower observation bound is required only on the range
of the first step.
**Intuition:** Use the intermediate configuration before compressing either leg. -/
@[unconditional]
theorem two_step_bound (A B : E → E) (D : ℤ → E → ℝ) {a κ : ℝ}
    (ha : 0 < a) (hk : 0 < κ)
    (hobs : ∀ x, κ * ‖A x‖^2 ≤ allEnergy D (A x))
    (hA : ∀ x, a * seen (offset 1) D (A x) ≤ ‖x‖^2 - ‖A x‖^2)
    (hB : ∀ y, a * seen (offset 4) D y ≤ ‖y‖^2 - ‖B y‖^2)
    (hpos : ∀ y, 0 ≤ seen (offset 4) D y) (x : E) :
    (1+a*κ)*‖B (A x)‖^2 ≤ ‖x‖^2 := by
  have hle : ‖B (A x)‖^2 ≤ ‖A x‖^2 := by
    linarith [hB (A x), mul_nonneg ha.le (hpos (A x))]
  have ht := hobs x
  rw [← (coverage D (A x)).1] at ht
  have hu := mul_le_mul_of_nonneg_left ht ha.le
  have hv := mul_le_mul_of_nonneg_left hle (mul_pos ha hk).le
  linarith [hA x, hB (A x)]

/-- **Proved:** For a reflected Rayleigh ratio realised on a nonzero state,
the two local losses give a positive logarithmic floor. If their product
with the coverage constant is at least m times the physical step length,
the rate is at least m/2 whenever the step length is at most 1/m.
**Intuition:** A dimensionless contraction may vanish while the rate survives. -/
@[unconditional]
theorem reflected_rate {a κ ρ τ m : ℝ} (ha : 0 < a) (hk : 0 < κ)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hm : 0 < m)
    (hcal : m*τ ≤ a*κ) (hsmall : m*τ ≤ 1)
    {x y : E} (hx : x ≠ 0) (hr : ρ*‖x‖^2 = ‖y‖^2)
    (hb : (1+a*κ)*‖y‖^2 ≤ ‖x‖^2) :
    Real.log (1+a*κ) ≤ -Real.log ρ ∧ 0 < m/2 ∧ m/2 ≤ -Real.log ρ / τ := by
  have hc := mul_pos ha hk
  have hp : 0 < ‖x‖^2 := pow_pos (norm_pos_iff.mpr hx) _
  have he : ρ / 1 ≤ 1 / (1+a*κ) := by
    rw [div_one, le_div_iff₀ (by positivity : 0 < 1+a*κ)]
    apply le_of_mul_le_mul_right _ hp
    rw [← hr] at hb
    linarith
  have hf := all_coupling_spectral_gap_floor hρ zero_lt_one hc zero_lt_one he
  simp only [div_one] at hf
  refine ⟨hf.2.1, half_pos hm, ?_⟩
  rw [le_div_iff₀ hτ]
  apply le_trans _ (hf.1.trans hf.2.1)
  rw [le_div_iff₀ (by positivity : 0 < 1+a*κ)]
  nlinarith [mul_le_mul_of_nonneg_right hsmall hc.le]

/-- **Proved:** Two opposite outer cuts recover the intersection of all four
local tests. Two opposite middle cuts recover only the same two tests.
**Intuition:** The second observation must cover the missing conditions. -/
@[unconditional]
theorem complementary_tests {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (L : ℤ → Submodule K V) :
    tests (ticks (offset 1)) L ⊓ tests (ticks (offset 4)) L =
      tests (fun j ↦ 1 ≤ j ∧ j ≤ 4) L ∧
    tests (ticks (offset 2)) L = tests (ticks (offset 3)) L := by
  constructor
  · ext x
    change ((∀ j, ticks (offset 1) j → x ∈ L j) ∧ (∀ j, ticks (offset 4) j → x ∈ L j)) ↔
      (∀ j, 1 ≤ j ∧ j ≤ 4 → x ∈ L j)
    constructor
    · rintro ⟨hl,hr⟩ j hj
      obtain ⟨h₁,h₄,_⟩ := reversal_pairs j
      by_cases hk : j ≤ 2
      · exact hl j (h₁.mpr (by omega))
      exact hr j (h₄.mpr (by omega))
    · intro hx
      constructor
      · intro j hj
        have := (reversal_pairs j).1.mp hj
        exact hx j (by omega)
      · intro j hj
        have := (reversal_pairs j).2.1.mp hj
        exact hx j (by omega)
  · have he : ticks (offset 2) = ticks (offset 3) := by
      funext j
      exact propext ((reversal_pairs j).2.2.1.trans (reversal_pairs j).2.2.2.symm)
    rw [he]

/-- **Proved:** A unit mode confined to class one has zero measured loss
in both middle schedules. Both steps can be identities even when the total
energy is exactly the squared norm.
**Intuition:** Repeating a blind observation cannot certify contraction. -/
@[unconditional]
theorem blind_mode :
    ∃ D : ℤ → ℝ → ℝ, (∀ x, allEnergy D x = ‖x‖^2) ∧
      (∀ x, seen (offset 2) D x = 0 ∧ seen (offset 3) D x = 0) ∧
      ¬ (∀ x : ℝ, (1+1)*‖id (id x)‖^2 ≤ ‖x‖^2) := by
  classical
  let D : ℤ → ℝ → ℝ := fun j x ↦ if j = 1 then ‖x‖^2 else 0
  refine ⟨D, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · simp [allEnergy, D]
  · have he : seen (offset 2) D x = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j = 1
      · subst j
        have hn : ¬ ticks (offset 2) 1 := by rw [(reversal_pairs 1).2.2.1]; decide
        simp [hn]
      simp [D,hj]
    exact ⟨he,(coverage D x).2.symm.trans he⟩
  intro he
  have := he 1
  norm_num at this

end YM

end
end UniversalRelativityCert.Frontiers.PenroseFrontierSampling
