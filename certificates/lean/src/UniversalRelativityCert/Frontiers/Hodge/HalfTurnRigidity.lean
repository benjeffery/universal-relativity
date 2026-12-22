import UniversalRelativityCert.Frontiers.RelativeHexagon

/-!
# Three conjugates separate the half-turn lifts

**Proved:** The level-70 six-tuple is the unique balanced choice in its
half-turn fibre at every common refinement. A linear combination of three
residue sums counts swaps, even across arbitrarily many copies.
**Intuition:** The exchange detected in the winding record can move the
character out of the Hodge subspace.

**Scope:** Ordered character tuples with fixed reductions modulo 35,
pulled back to level 70k. The test concerns rational Hodge type.
**Verification status:** The Fermat comparison and tuple are supplied.
No smooth founder or algebraic cycle realisation is used.
-/

namespace UniversalRelativityCert.Frontiers.Hodge.HalfTurnRigidity

open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy
open UniversalRelativityCert.Frontiers.RelativeHexagon
open UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation (State)
open UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer (read)

abbrev Mask := Fin 6 → Bool

def liftEntry (b : Mask) (i : Fin 6) := a70 i + if b i then 35 else 0

def count (b : Mask) := ∑ i : Fin 6, if b i then 1 else 0

/-- **Proved:** Each change of lift negates precisely its own Roman phase.
**Intuition:** Each mask is an actual choice of signs on measured characters. -/
@[unconditional]
theorem signs (k : ℕ+) (q : State) (b : Mask) (i : Fin 6) :
    read (level k) q (k.val * liftEntry b i) =
      (if b i then -1 else 1) * read (level k) q (ka70 k.val i) := by
  cases h : b i <;> simp [liftEntry,h,ka70,opposite]

/-- A unit downstairs admits a unit lift even when the refinement adds
a prime dividing the original representative. -/
private theorem lift_unit {k t : ℕ} (hk : 0 < k) (ht : t.Coprime 70) :
    ∃ u : ℕ, u.Coprime (70*k) ∧ u ≡ t [MOD 70] := by
  let : NeZero (70*k) := ⟨by positivity⟩
  have hd := dvd_mul_right 70 k
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime t ht)
  refine ⟨(u.val).val,ZMod.val_coe_unit_coprime u,?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← map_natCast (ZMod.castHom hd (ZMod 70)), ZMod.natCast_zmod_val]
  rw [ZMod.unitsMap_def] at hu
  exact (congrArg Units.val hu).trans (ZMod.coe_unitOfCoprime t ht)

private theorem scaled {u t : ℕ} (a : Fin 6 → ℕ) (hut : u ≡ t [MOD 70]) (k : ℕ) :
    resSum (70*k) u (fun i ↦ k*a i) = k * resSum 70 t a := by
  unfold resSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm 70 k,show u*(k*a i) = k*(u*a i) by ring,Nat.mul_mod_mul_left]
  exact congrArg (k * ·) (hut.mul_right (a i))

private theorem balance_down {k t : ℕ} {a : Fin 6 → ℕ} (hk : 0 < k)
    (h : ∀ u : ℕ, u.Coprime (70*k) → 2 * resSum (70*k) u (fun i ↦ k*a i) = 2*3*(70*k))
    (ht : t.Coprime 70) : resSum 70 t a = 210 := by
  obtain ⟨u,hu,hut⟩ := lift_unit hk ht
  have he := scaled a hut k
  have H := h u hu
  rw [he] at H
  apply Nat.eq_of_mul_eq_mul_left hk
  omega

private theorem one_slot (i : Fin 6) (x : Bool) :
    let a := a70 i + if x then 35 else 0
    (29*a)%70 + (33*a)%70 + (11*a70 i)%70 =
      (11*a)%70 + (29*a70 i)%70 + (33*a70 i)%70 + 35 * (if x then 1 else 0) := by
  fin_cases i <;> cases x <;> decide

/-- **Proved:** The deviations of the 29 and 33 residue sums minus the
deviation at 11 equal 35 times the number of changed entries.
**Intuition:** Simultaneous swaps have the same sign in this comparison. -/
@[unconditional]
theorem certificate (b : Mask) :
    resSum 70 29 (liftEntry b) + resSum 70 33 (liftEntry b) =
      resSum 70 11 (liftEntry b) + 210 + 35 * count b := by
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ one_slot i (b i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at e
  have h (t : ℕ) (ht : t.Coprime 70) : resSum 70 t a70 = 210 := by
    have := isHodge_a70.2.2.2 t ht
    omega
  have a := h 11 (by decide)
  have c := h 29 (by decide)
  have d := h 33 (by decide)
  unfold resSum at *
  unfold count liftEntry
  omega

private theorem empty_iff (b : Mask) : count b = 0 ↔ ∀ i, b i = false := by
  simp [count]

/-- **Proved:** At every positive common refinement, only the unchanged
tuple in the half-turn family meets the full Hodge character test.
**Intuition:** An operator exchanging a detected pair needs another
geometric factor to compensate for the change of type. -/
@[unconditional]
theorem rigid {k : ℕ} (hk : 0 < k) (b : Mask) :
    isHodge (70*k) 3 (fun i ↦ k * liftEntry b i) ↔ ∀ i, b i = false := by
  constructor
  · intro h
    have h' {t : ℕ} := balance_down (t := t) (a := liftEntry b) hk h.2.2.2
    have e := certificate b
    rw [h' (t := 29) (by decide),h' (t := 33) (by decide),h' (t := 11) (by decide)] at e
    exact (empty_iff b).mp (by omega)
  · intro hb
    simp only [liftEntry,hb,Bool.false_eq_true,ite_false,add_zero]
    exact isHodge_ka70 hk

/-- **Proved:** In any finite product of these ordered blocks, balance of
the total residue sums for all units forbids every nonempty swap mask.
**Intuition:** Distinct copies cannot cancel this type defect, even if only
the total type of the product is tested. -/
@[unconditional]
theorem no_cancellation {k n : ℕ} (hk : 0 < k) (b : Fin n → Mask)
    (h : ∀ u : ℕ, u.Coprime (70*k) →
      (∑ j, resSum (70*k) u (fun i ↦ k * liftEntry (b j) i)) = n * (3*(70*k))) :
    ∀ j i, b j i = false := by
  have down (t : ℕ) (ht : t.Coprime 70) :
      (∑ j, resSum 70 t (liftEntry (b j))) = n * 210 := by
    obtain ⟨u,hu,hut⟩ := lift_unit hk ht
    apply Nat.eq_of_mul_eq_mul_left hk
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ (scaled (liftEntry (b j)) hut k).symm) ?_
    rw [h u hu]
    ring
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ certificate (b j))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,← Finset.mul_sum] at e
  rw [down 29 (by decide),down 33 (by decide),down 11 (by decide)] at e
  have he : (∑ j, count (b j)) = 0 := by omega
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _),
    Finset.mem_univ,true_implies] at he
  exact fun j ↦ (empty_iff _).mp (he j)

end UniversalRelativityCert.Frontiers.Hodge.HalfTurnRigidity
