import UniversalRelativityCert.Frontiers.HarmonicPeriodsAndSheetEnergy
import UniversalRelativityCert.Frontiers.PenroseFrontierSampling

/-!
# The 70k character detector and the six-bond energy

**Proved:** The paired lifts have opposite Roman readings at every level.
The exchange acts by parity modulation and gives a uniform two-mode bound.
**Intuition:** A relative sign can obstruct simultaneous agreement.

**Scope:** Roman characters and a two-mode space with the maximum norm.
**Verification status:** The pair is ordered for calculation. The exchange
on its two amplitudes and the energy are supplied. No electric field is assumed.
-/
namespace UniversalRelativityCert.Frontiers.RelativeHexagon
open UniversalRelativityCert.Frontiers.TwoLegBridgeAndRomanNormalisation (State)
open UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer (read root native_character)
open UniversalRelativityCert.Frontiers.PenroseFrontierSampling
open UniversalRelativityCert.Frontiers.Hodge.M70kUniversalF2ObstructionDichotomy (ka70)
open UniversalRelativityCert.Frontiers.HarmonicPeriodsAndSheetEnergy (Modes)
open UniversalRelativityCert.Frontiers.YangMills.InfiniteHoneycombHolonomy (energy loop_bound)

noncomputable section
def level (k : ℕ+) : ℕ+ := 70*k

/-- **Proved:** Adding half the period negates the measured character.
**Intuition:** The sign survives arbitrary common pullback. -/
@[unconditional]
theorem opposite (k : ℕ+) (q : State) (r : ℕ) :
    read (level k) q (k.val*(r+35)) = -read (level k) q (k.val*r) := by
  let n := level k
  have hn : n.val = 70*k.val := rfl
  have half : root n ^ (k.val*35) = -1 := by
    have h := native_character n q (k.val*35)
    have h2 : (root n ^ (k.val*35))^2 = 1 := by
      rw [← pow_mul, show k.val*35*2 = n.val by omega]
      exact h.1.pow_eq_one
    have hne : root n ^ (k.val*35) ≠ 1 := by
      rw [← h.2.2.1,ne_eq,h.2.2.2.1]
      exact Nat.not_dvd_of_pos_of_lt (by have := k.pos; omega) (by have := k.pos; omega)
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (h2.trans (one_pow 2).symm)).resolve_left hne
  rw [(native_character n q _).2.2.1,(native_character n q _).2.2.1,
    Nat.mul_add,pow_add,half,mul_neg_one]

def S (k : ℕ+) (q : State) (r : ℕ) (x : Modes) : Modes :=
  (read (level k) q (k.val*r)*x.1, read (level k) q (k.val*(r+35))*x.2)

def T (x : Modes) : Modes := (x.2,x.1)

/-- **Proved:** Winding anticommutes with the exchange of the two amplitudes.
**Intuition:** The order of the two operations is observable. -/
@[unconditional]
theorem odd (k : ℕ+) (q : State) (r : ℕ) (x : Modes) :
    S k q r (T x) = -T (S k q r x) := by
  simp [S,T,opposite]

/-- **Proved:** Every compatible binary detector of the six-tuple separates a pair with anticommuting winding and exchange.
**Intuition:** The detector need not pick a unique pair. -/
@[unconditional]
theorem detect (k : ℕ+) (q : State) (w : ℕ → ZMod 2)
    (h : descends (70*k.val) w)
    (hd : (∑ i : Fin 6, w (ka70 k.val i % (70*k.val))) ≠ 0) :
    ∃ r : ℕ, 0 < r ∧ r < 35 ∧ w (k.val*r) ≠ w (k.val*(r+35)) ∧
      ∀ x, S k q r (T x) = -T (S k q r x) := by
  obtain ⟨r,hl,hr,hw⟩ := split_required k.pos h hd
  exact ⟨r,hl,hr,hw,odd k q r⟩

/-- **Proved:** The two-amplitude energy controls both norms with constant eleven for every level, history and pair.
**Intuition:** The signed loop prevents a common fixed vector. -/
@[unconditional]
theorem gap (k : ℕ+) (q : State) (r : ℕ) (u v : Modes) :
    ‖u‖^2 + ‖v‖^2 ≤ 11 * energy (S k q r) T u v := by
  have hu (i : ℕ) : ‖read (level k) q i‖ = 1 := by
    have h := native_character (level k) q i
    rw [h.2.2.1,norm_pow,h.2.1,one_pow]
  have hs : Isometry (S k q r) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [Prod.dist_eq,Prod.dist_eq]
    simp only [S,dist_eq_norm,← mul_sub,norm_mul,hu,one_mul]
  have ht : Isometry T := by
    apply Isometry.of_dist_eq
    intro x y
    simp [T,Prod.dist_eq,max_comm]
  have he := loop_bound hs ht u v
  have hn : ‖T (S k q r v)‖ = ‖v‖ := by
    simpa [show S k q r 0 = 0 by simp [S],show T 0 = 0 by rfl]
      using (ht.dist_eq (S k q r v) (S k q r 0)).trans (hs.dist_eq v 0)
  rw [odd,dist_eq_norm,show -T (S k q r v) - T (S k q r v) =
      -((2:ℝ) • T (S k q r v)) by rw [two_smul]; abel,norm_neg,norm_smul,hn] at he
  norm_num at he
  have ht' := norm_le_norm_sub_add u v
  rw [← dist_eq_norm] at ht'
  have hu' := pow_le_pow_left₀ (norm_nonneg _) ht' 2
  unfold energy at *
  nlinarith [sq_nonneg (dist u v - ‖v‖),sq_nonneg (dist u (S k q r v)),
    sq_nonneg (dist u (T v))]

/-- **Proved:** The order detector distinguishes the opposite readings at indices 20k and 55k.
**Intuition:** One lift carries the factor of two. -/
@[unconditional]
theorem concrete (k : ℕ+) (q : State) :
    coverBit (70*k.val) (k.val*20) = 1 ∧ coverBit (70*k.val) (k.val*55) = 0 ∧
    read (level k) q (k.val*55) = -read (level k) q (k.val*20) :=
  ⟨(coherent_detector k.pos).2.2.2.1,(coherent_detector k.pos).2.2.2.2,opposite k q 20⟩

def record (k : ℕ+) (q : State) (r : ℕ) (v : Modes) (m : ℕ) : ℂ :=
  (read (level k) q (k.val*r))^m * v.1 +
  (read (level k) q (k.val*(r+35)))^m * v.2

/-- **Proved:** Exchange multiplies the record by the parity character.
**Intuition:** A temporal sign exchanges the mode labels. -/
@[unconditional]
theorem modulation (k : ℕ+) (q : State) (r : ℕ) (v : Modes) (m : ℕ) :
    record k q r (T v) m = (-1:ℂ)^m * record k q r v m := by
  unfold record T
  rw [opposite,neg_pow]
  have hs : ((-1:ℂ)^m)^2 = 1 := by rw [← pow_mul,mul_comm m 2,pow_mul]; norm_num
  linear_combination -(read (level k) q (k.val*r))^m * v.2 * hs

/-- **Proved:** The square of winding commutes with exchange.
**Intuition:** Even ticks cannot detect the relative sign. -/
@[unconditional]
theorem doubled (k : ℕ+) (q : State) (r : ℕ) (v : Modes) :
    S k q r (S k q r (T v)) = T (S k q r (S k q r v)) := by
  simp [S,T,opposite]

/-- **Proved:** With identity transport the pair at zero contains a fixed mode.
**Intuition:** The uniform bound requires a mixing mechanism. -/
@[unconditional]
theorem no_exchange (k : ℕ+) (q : State) :
    ∃ v : Modes, v ≠ 0 ∧ energy (S k q 0) id v v = 0 := by
  have h : S k q 0 (1,0) = (1,0) := by
    simp [S,(native_character (level k) q 0).2.2.1]
  exact ⟨(1,0),by simp,by simp [energy,h]⟩
end
end UniversalRelativityCert.Frontiers.RelativeHexagon
