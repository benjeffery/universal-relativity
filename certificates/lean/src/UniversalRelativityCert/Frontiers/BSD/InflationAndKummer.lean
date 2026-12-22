import UniversalRelativityCert.Frontiers.PenroseFrontierSampling

/-!
# Complementary inflation windows and simultaneous local tests

**Proved:** Four translated tick windows or two opposite cell windows recover
all four class constraints. Their multiplicities differ.
**Intuition:** Seeing every condition can take longer than visiting a cell.

**Scope:** Regular fixed cuts and a common source with class-indexed conditions.
**Verification status:** Assigning actual places or Selmer conditions to these
classes needs a compatible map. The arithmetic twist is tested separately.
-/
namespace UniversalRelativityCert.Frontiers.BSD.InflationAndKummer
open UniversalRelativityCert.Arithmetic.PadicInfinityMonodromySelmerAndFitTwists (selmerSubmodule)
open UniversalRelativityCert.Frontiers.PenroseWallClearance
open UniversalRelativityCert.Frontiers.PenroseFixedCutWalk
open UniversalRelativityCert.Frontiers.PenroseFrontierSampling

/-- **Proved:** Opposite full windows cover every class. Opposite ticks can miss both extremes.
**Intuition:** The half-cycle reverses the residue. -/
@[unconditional]
theorem half_cycle {h : Lift} (hh : regular h) (j : ℤ) :
    ((cells h j ∨ cells (step (step h)) j) ↔ 1 ≤ j ∧ j ≤ 4) ∧
    ((ticks h j ∨ ticks (step (step h)) j) ↔
      (if total h % 5 = 1 ∨ total h % 5 = 4 then 1 ≤ j ∧ j ≤ 4 else j = 2 ∨ j = 3)) := by
  have hs := (interior_hit (step h) (interior_hit h hh).1).1
  have he : total (step (step h)) = 9 * total h := by
    rw [(reduce_step _ 0).2.2.2.2.2, (reduce_step _ 0).2.2.2.2.2]
    ring
  have hd := (shift_iff _).mp hh
  unfold cells ticks
  rw [(three_classes hh).1,(three_classes hs).1,(three_classes hh).2,(three_classes hs).2,he]
  have h4 : total h % 5 = 1 ∨ total h % 5 = 2 ∨ total h % 5 = 3 ∨ total h % 5 = 4 := by omega
  have e : 9 * total h % 5 = 5 - total h % 5 := by omega
  rw [e]
  rcases h4 with h|h|h|h <;> rw [h] <;> norm_num <;> omega

/-- **Proved:** Four consecutive tick windows cover precisely the classes one to four.
**Intuition:** Inflation moves the hidden condition into view. -/
@[unconditional]
theorem full_cycle {h : Lift} (hh : regular h) (j : ℤ) :
    (ticks h j ∨ ticks (step h) j ∨ ticks (step (step h)) j ∨
      ticks (step (step (step h))) j) ↔ 1 ≤ j ∧ j ≤ 4 := by
  conv_lhs => rhs; rw [or_left_comm]
  rw [← or_assoc, (half_cycle hh j).2,
    (half_cycle (interior_hit h hh).1 j).2, (reduce_step _ 0).2.2.2.2.2]
  have hd := (shift_iff _).mp hh
  rw [Int.mul_emod 3 (total h)]
  have h4 : total h % 5 = 1 ∨ total h % 5 = 2 ∨ total h % 5 = 3 ∨ total h % 5 = 4 := by omega
  rcases h4 with h|h|h|h <;> rw [h] <;> norm_num <;> omega

/-- **Proved:** A regular offset first sees class one on the fourth tick window.
**Intuition:** The worst-case delay is attained. -/
@[unconditional]
theorem three_insufficient :
    ∃ h : Lift, regular h ∧ ¬ ticks h 1 ∧ ¬ ticks (step h) 1 ∧
      ¬ ticks (step (step h)) 1 ∧ ticks (step (step (step h))) 1 := by
  let h := offset 3
  have e : total h = 3 := by simp [h,offset,total]
  have hh : regular h := (shift_iff _).mpr (by rw [e]; decide)
  have h' := (interior_hit h hh).1
  have h'' := (interior_hit _ h').1
  have h''' := (interior_hit _ h'').1
  refine ⟨h,hh,?_⟩
  unfold ticks
  rw [(three_classes hh).2,(three_classes h').2,(three_classes h'').2,(three_classes h''').2]
  simp only [(reduce_step _ 0).2.2.2.2.2,e]
  norm_num


open Classical in
/-- **Proved:** The four cell counts are 2,4,4,2 and the tick counts are 1,3,3,1.
**Intuition:** Dropping the last cell costs one occurrence in every class. -/
@[unconditional]
theorem multiplicities {h : Lift} (hh : regular h) (j : ℤ) (hj : 1 ≤ j ∧ j ≤ 4) :
    let visits := fun P : Lift → ℤ → Prop =>
      (if P h j then 1 else 0 : ℕ) + (if P (step h) j then 1 else 0) +
      (if P (step (step h)) j then 1 else 0) +
      (if P (step (step (step h))) j then 1 else 0)
    visits cells = (if j = 1 ∨ j = 4 then 2 else 4) ∧ visits ticks = (if j = 1 ∨ j = 4 then 1 else 3) := by
  have h' := (interior_hit h hh).1
  have h'' := (interior_hit _ h').1
  have h''' := (interior_hit _ h'').1
  have hd := (shift_iff _).mp hh
  have h4 : total h % 5 = 1 ∨ total h % 5 = 2 ∨ total h % 5 = 3 ∨ total h % 5 = 4 := by omega
  have localCells {k : Lift} (hk : regular k) :
      cells k j ↔ j = base k ∨ j = base k + sign k ∨ j = base k + 2*sign k :=
    (three_classes hk).1 j
  have localTicks {k : Lift} (hk : regular k) :
      ticks k j ↔ j = base k ∨ j = base k + sign k := (three_classes hk).2 j
  have e (k : Lift) : base (step k) = 3*base k % 5 := by
    unfold base
    rw [(reduce_step _ 0).2.2.2.2.2,Int.mul_emod 3 (total k)]
    rfl
  change base h = 1 ∨ base h = 2 ∨ base h = 3 ∨ base h = 4 at h4
  simp only [localCells hh,localCells h',localCells h'',localCells h''',
    localTicks hh,localTicks h',localTicks h'',localTicks h''',sign,e]
  obtain ⟨lo,hi⟩ := hj
  rcases h4 with ha|ha|ha|ha <;> rw [ha] <;> interval_cases j <;> decide

variable {K X V : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup V] [Module K V]

def observed (φ : X →ₗ[K] V) (L : ℤ → Submodule K V) (P : ℤ → Prop) :=
  selmerSubmodule φ (tests P L)

private theorem join_tests (φ : X →ₗ[K] V) (L : ℤ → Submodule K V) (P Q : ℤ → Prop) :
    observed φ L P ⊓ observed φ L Q = observed φ L (fun j ↦ P j ∨ Q j) := by
  ext x
  change ((∀ j, P j → φ x ∈ L j) ∧ (∀ j, Q j → φ x ∈ L j)) ↔
    (∀ j, P j ∨ Q j → φ x ∈ L j)
  simp only [or_imp,forall_and]

/-- **Proved:** Both schedules recover the same preimage of the four local
conditions for every common localisation map, even in infinite dimension.
**Intuition:** Repeated conditions do not cost additional rank. -/
@[unconditional]
theorem recover {h : Lift} (hh : regular h) (φ : X →ₗ[K] V) (L : ℤ → Submodule K V) :
    observed φ L (ticks h) ⊓ (observed φ L (ticks (step h)) ⊓
      (observed φ L (ticks (step (step h))) ⊓ observed φ L (ticks (step (step (step h)))))) =
      observed φ L (fun j ↦ 1 ≤ j ∧ j ≤ 4) ∧
    observed φ L (cells h) ⊓ observed φ L (cells (step (step h))) =
      observed φ L (fun j ↦ 1 ≤ j ∧ j ≤ 4) := by
  simp only [join_tests]
  exact ⟨congrArg (observed φ L) (funext fun j ↦ propext (full_cycle hh j)),
    congrArg (observed φ L) (funext fun j ↦ propext (half_cycle hh j).1)⟩

end UniversalRelativityCert.Frontiers.BSD.InflationAndKummer
