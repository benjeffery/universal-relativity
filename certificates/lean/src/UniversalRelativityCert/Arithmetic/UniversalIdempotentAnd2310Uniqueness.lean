import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

/-!
# Universal Fixed-Subgroup Idempotent Criterion and All-Primorial Uniqueness of 2310

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalization establishing the universal
prime-power `iff` criterion for fixed-subgroup idempotents in `ZMod N`, exact prime-power
evaluations for powers of `11`, the permanent always-fixed prime classification and
all-primorial uniqueness of `P₅ = 2310` for `b = 11`, and an honest base comparison at
`P₅ = 2310` across `b ∈ {11, 15, 23}`:
1. **Universal Fixed-Subgroup Idempotent Criterion (all `N ≥ 1`, all `a : ℤ`):**
   Proves `has_fix_idem_iff_prime_powers`: there exists an idempotent `e : ZMod N` whose fixed
   set `{z | e * z = z}` equals `{z | (a : ZMod N) * z = z}` if and only if for every prime
   `p ∣ N`, either `¬ ((p : ℤ) ∣ (a - 1))` or `((p ^ (N.factorization p) : ℕ) : ℤ) ∣ (a - 1)`.
   Also proves uniqueness (`fix_idem_unique`) and the squarefree corollary
   (`has_fix_idem_of_squarefree`).
2. **Targeted Prime-Power Evaluations for `11 ^ (2 * k + 1)` and `11 ^ 2`:**
   - `N = 4620` (`2 ^ 2`): fails for all odd `11 ^ (2 * k + 1)`, succeeds for `11 ^ 2` (`e = 4081`).
   - `N = 6930` (`3 ^ 2`): succeeds for all odd `11 ^ (2 * k + 1)`, fails for `11 ^ 2`.
   - `N = 11550` (`5 ^ 2`): fails for `11 ^ 1`, `11 ^ 3`, and `11 ^ 2`, heals at `11 ^ 5` (`e = 4851`).
   - `N = 16170` (`7 ^ 2`): succeeds for `11 ^ 1`, `11 ^ 5`, and `11 ^ 2` (`e = 15631`), fails for `11 ^ 3`.
   - `N = 25410` (`11 ^ 2`): succeeds for all odd `11 ^ (2 * k + 1)` and for `11 ^ 2` (`e = 11011`).
   - `N = 120` (`2 ^ 3`): fails for all odd `11 ^ (2 * k + 1)`, succeeds for `11 ^ 2` (`e = 1`).
3. **Permanent Always-Fixed Primes `{2, 5}` and All-Primorial Uniqueness of `2310 = P₅`:**
   Proves `always_fixed_eq_two_five`: a prime `p` satisfies `∀ k, 11 ^ (2 * k + 1) % p = 1`
   if and only if `p = 2 ∨ p = 5`. Classifies `{2, 3, 5, 7, 11, 13}` into always `{2, 5}`,
   periodic `{7}`, and never `{3, 11, 13}`, proves exact `(always, periodic, never)` counts on
   every prime set up to `{2, 3, 5, 7, 11}` and the universal bound `always = 2 ∧ 3 ≤ never`
   whenever `{2, 3, 5, 7, 11, 13} ⊆ S`, and concludes that among all primorial prefixes
   `P_n` (`n ≥ 1`, unbounded), `n = 5` (`P₅ = 2310`) is strictly unique in satisfying
   `always = never ∧ 1 ≤ periodic`.
4. **Honest Base Comparison at `P₅ = 2310`:**
   Certifies that `b = 11`, `b = 15`, and `b = 23` all realize the `(2, 1, 2)` count profile
   on `{2, 3, 5, 7, 11}`, with `b = 11` uniquely realizing the partition
   `({2, 5}, {7}, {3, 11})` and being the smallest base in `{11, 15, 23}`.
5. **Headline Synthesis (`universal_idempotent_and_2310_uniqueness_headline`):**
   Packages all four parts into one self-contained `@[unconditional]` certificate.

**Intuition:** In `ZMod N`, the existence of a canonical fixed-subgroup projector is a pure
prime-power dichotomy: at every maximal prime power `p ^ k ‖ N`, the multiplier `a - 1` must
either be a unit or vanish modulo `p ^ k`. For `b = 11`, the odd-power return map pins
always-fixed primes permanently to `{2, 5}` while `{3, 11, 13}` never return to `1`, making
`2310 = P₅` the unique balanced primorial with a periodic prime, though `(2, 1, 2)` itself is
shared with `b = 15` and `b = 23`.

* **Scope:** Sections 1 and 2 work over commutative modular rings `ZMod N` (`N ≥ 1`) and
  integer multipliers `a : ℤ`. Sections 3 and 4 restrict to the odd-power return map
  `k ↦ b ^ (2 * k + 1) mod p` on primes and finite prime sets (notably initial primorial
  prefixes `firstPrimes n` and the comparison set `b ∈ {11, 15, 23}`).
* **Verification status:** Every theorem in this module is unconditional (`𝒱 = ∅`) from
  standard Lean kernel foundations (`[propext, Classical.choice, Quot.sound]`). Identifying
  fixed-subgroup idempotents in `ZMod N`, the primorial `P₅ = 2310`, or the base `b = 11`
  with physical observer-history structures requires a separate derivation from the founding
  datum, and Section 4 explicitly shows that the `(2, 1, 2)` count alone does not force `b = 11`.
-/

set_option autoImplicit false

namespace UniversalRelativityCert.Arithmetic.UniversalIdempotentAnd2310Uniqueness

/-! ## Section 1: Universal Fixed-Subgroup Idempotent Criterion -/

/-- Existence of an idempotent in `ZMod N` matching the fixed set of multiplication by `a`. -/
def HasFixIdem (N : ℕ) (a : ℤ) : Prop :=
  ∃ e : ZMod N, e * e = e ∧ ∀ z : ZMod N, e * z = z ↔ (a : ZMod N) * z = z

/-- Every idempotent in `ZMod (p ^ k)` (for prime `p` and any `k : ℕ`) is `0` or `1`. -/
private theorem zmod_prime_pow_idem_eq_zero_or_one {p k : ℕ} (hp : p.Prime)
    {e : ZMod (p ^ k)} (he : e * e = e) : e = 0 ∨ e = 1 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hdvd : ((p ^ k : ℕ) : ℤ) ∣ (e.val : ℤ) * ((e.val : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    calc
      e * (e - 1) = e * e - e := by ring
      _ = 0 := by rw [he, sub_self]
  by_cases hpe : (p : ℤ) ∣ (e.val : ℤ)
  · left
    have hndvd : ¬ (p : ℤ) ∣ ((e.val : ℤ) - 1) := by
      intro h1
      have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hpe h1)
      exact hp.not_dvd_one this
    have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) ((e.val : ℤ) - 1) := by
      push_cast
      exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd).pow_left
    have hz : ((e.val : ℤ) : ZMod (p ^ k)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (e.val : ℤ) (p ^ k)).mpr
        (hcop.dvd_of_dvd_mul_right hdvd)
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hz
  · right
    have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) (e.val : ℤ) := by
      push_cast
      exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpe).pow_left
    have hz : (((e.val : ℤ) - 1 : ℤ) : ZMod (p ^ k)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((e.val : ℤ) - 1) (p ^ k)).mpr
        (hcop.dvd_of_dvd_mul_left hdvd)
    have hsub : e - 1 = 0 := by
      simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val] using hz
    exact sub_eq_zero.mp hsub

/-- Prime-power fixed-subgroup idempotent dichotomy in `ZMod (p ^ k)` (`k ≥ 1`). -/
private theorem zmod_prime_pow_has_fix_idem_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (a : ℤ) :
    HasFixIdem (p ^ k) a ↔
      (¬ ((p : ℤ) ∣ (a - 1)) ∨ ((p ^ k : ℕ) : ℤ) ∣ (a - 1)) := by
  constructor
  · rintro ⟨e, he, hfix⟩
    rcases zmod_prime_pow_idem_eq_zero_or_one hp he with rfl | rfl
    · left
      intro ⟨q, hq⟩
      let z : ZMod (p ^ k) := ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))
      have haz : (a : ZMod (p ^ k)) * z = z := by
        have hzero : ((a - 1 : ℤ) : ZMod (p ^ k)) * z = 0 := by
          change ((a - 1 : ℤ) : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = 0
          rw [hq]
          have hcast :
              ((p * q : ℤ) : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) =
                (((p ^ k : ℕ) : ℤ) : ZMod (p ^ k)) * (q : ZMod (p ^ k)) := by
            push_cast
            have hpow' : (p : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ (k - 1) =
                (p : ZMod (p ^ k)) ^ k := by
              rw [← pow_succ', show k - 1 + 1 = k by omega]
            calc
              (p : ZMod (p ^ k)) * (q : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ (k - 1)
                  = ((p : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ (k - 1)) * (q : ZMod (p ^ k)) := by
                      ring
              _ = (p : ZMod (p ^ k)) ^ k * (q : ZMod (p ^ k)) := by rw [hpow']
          rw [hcast]
          have hpk0 : (p : ZMod (p ^ k)) ^ k = 0 := by
            simpa only [Nat.cast_pow] using (ZMod.natCast_self (p ^ k))
          simp [hpk0]
        calc
          (a : ZMod (p ^ k)) * z = ((a - 1 : ℤ) : ZMod (p ^ k)) * z + z := by
            push_cast; ring
          _ = z := by rw [hzero, zero_add]
      have hz0 : z = 0 := by simpa using ((hfix z).mpr haz).symm
      have hdvd : p ^ k ∣ p ^ (k - 1) := (ZMod.natCast_eq_zero_iff (p ^ (k - 1)) (p ^ k)).mp hz0
      have hle : p ^ k ≤ p ^ (k - 1) := Nat.le_of_dvd (Nat.pow_pos hp.pos) hdvd
      have hlt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    · right
      have h1 : (1 : ZMod (p ^ k)) = (a : ZMod (p ^ k)) := by
        simpa using ((hfix 1).mp (by simp)).symm
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [← h1, sub_self]
  · rintro (hndvd | hdvd)
    · refine ⟨0, by simp, fun z => ⟨fun hz => by simp [(by simpa using hz.symm : z = 0)], ?_⟩⟩
      intro haz
      have hzero : ((a - 1 : ℤ) : ZMod (p ^ k)) * z = 0 := by
        calc
          ((a - 1 : ℤ) : ZMod (p ^ k)) * z = (a : ZMod (p ^ k)) * z - z := by
            push_cast; ring
          _ = 0 := by rw [haz, sub_self]
      have hcop : IsCoprime (a - 1) ((p ^ k : ℕ) : ℤ) := by
        push_cast
        exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd).symm.pow_right
      rcases hcop with ⟨u, v, huv⟩
      have hz0 : z = 0 := by
        have h1 : ((u * (a - 1) + v * (p ^ k : ℕ) : ℤ) : ZMod (p ^ k)) * z = z := by
          rw [huv]; simp
        rw [← h1]
        push_cast
        have hpk0 : (p : ZMod (p ^ k)) ^ k = 0 := by
          simpa only [Nat.cast_pow] using (ZMod.natCast_self (p ^ k))
        rw [hpk0, mul_zero, add_zero]
        calc
          (u : ZMod (p ^ k)) * ((a : ZMod (p ^ k)) - 1) * z
              = (u : ZMod (p ^ k)) * (((a - 1 : ℤ) : ZMod (p ^ k)) * z) := by
                  push_cast; ring
          _ = 0 := by rw [hzero, mul_zero]
      simp [hz0]
    · refine ⟨1, by simp, fun z => ?_⟩
      have ha1 : (a : ZMod (p ^ k)) = 1 := by
        have hz : ((a - 1 : ℤ) : ZMod (p ^ k)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) (p ^ k)).mpr hdvd
        push_cast at hz
        exact sub_eq_zero.mp hz
      simp [ha1]

/-- Multiplicativity of `HasFixIdem` across coprime moduli via CRT. -/
private theorem hasFixIdem_mul_iff {m n : ℕ} (hcop : Nat.Coprime m n) (a : ℤ) :
    HasFixIdem (m * n) a ↔ HasFixIdem m a ∧ HasFixIdem n a := by
  let f : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  have hfa : f (a : ZMod (m * n)) = ((a : ZMod m), (a : ZMod n)) := by
    rw [map_intCast]; rfl
  constructor
  · rintro ⟨e, he, hfix⟩
    have hfe : f e * f e = f e := by rw [← map_mul, he]
    refine ⟨⟨(f e).1, congrArg Prod.fst hfe, fun z₁ => ?_⟩,
            ⟨(f e).2, congrArg Prod.snd hfe, fun z₂ => ?_⟩⟩
    · have hz := hfix (f.symm (z₁, 0))
      have h1 : e * f.symm (z₁, 0) = f.symm (z₁, 0) ↔ (f e).1 * z₁ = z₁ := by
        rw [← f.injective.eq_iff, map_mul, f.apply_symm_apply]; simp [Prod.ext_iff]
      have h2 : (a : ZMod (m * n)) * f.symm (z₁, 0) = f.symm (z₁, 0) ↔
          (a : ZMod m) * z₁ = z₁ := by
        rw [← f.injective.eq_iff, map_mul, hfa, f.apply_symm_apply]; simp [Prod.ext_iff]
      rw [← h1, ← h2]; exact hz
    · have hz := hfix (f.symm (0, z₂))
      have h1 : e * f.symm (0, z₂) = f.symm (0, z₂) ↔ (f e).2 * z₂ = z₂ := by
        rw [← f.injective.eq_iff, map_mul, f.apply_symm_apply]; simp [Prod.ext_iff]
      have h2 : (a : ZMod (m * n)) * f.symm (0, z₂) = f.symm (0, z₂) ↔
          (a : ZMod n) * z₂ = z₂ := by
        rw [← f.injective.eq_iff, map_mul, hfa, f.apply_symm_apply]; simp [Prod.ext_iff]
      rw [← h1, ← h2]; exact hz
  · rintro ⟨⟨e₁, he₁, hfix₁⟩, ⟨e₂, he₂, hfix₂⟩⟩
    refine ⟨f.symm (e₁, e₂), ?_, fun z => ?_⟩
    · rw [← map_mul]; congr 1; exact Prod.ext he₁ he₂
    · rw [← f.injective.eq_iff, map_mul, f.apply_symm_apply,
          ← f.injective.eq_iff, map_mul, hfa]
      simp only [Prod.ext_iff, Prod.fst_mul, Prod.snd_mul]
      exact and_congr (hfix₁ (f z).1) (hfix₂ (f z).2)

/--
**Proved:** For every nonzero modulus `N : ℕ` and every integer `a : ℤ`, `ZMod N` contains
an idempotent `e` satisfying `∀ z : ZMod N, e * z = z ↔ (a : ZMod N) * z = z` if and only
if for every prime `p ∣ N`, either `¬ ((p : ℤ) ∣ (a - 1))` or
`((p ^ (N.factorization p) : ℕ) : ℤ) ∣ (a - 1)`.

**Intuition:** Decomposing `ZMod N` by CRT into maximal prime-power factors `ZMod (p ^ k)`
forces each local idempotent to be `0` or `1`, so `a - 1` can neither vanish nor stay a unit
modulo `p ^ k` unless it is either coprime to `p` or divisible by the full prime power `p ^ k`.
-/
@[unconditional]
theorem has_fix_idem_iff_prime_powers {N : ℕ} (hN : N ≠ 0) (a : ℤ) :
    (∃ e : ZMod N, e * e = e ∧ ∀ z : ZMod N, e * z = z ↔ (a : ZMod N) * z = z) ↔
      ∀ p : ℕ, p.Prime → p ∣ N →
        (¬ ((p : ℤ) ∣ (a - 1)) ∨ ((p ^ (N.factorization p) : ℕ) : ℤ) ∣ (a - 1)) := by
  change HasFixIdem N a ↔ _
  induction N using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨fun _ p hp hp1 => absurd hp1 hp.not_dvd_one,
             fun _ => ⟨0, by simp, fun _ => ⟨fun _ => Subsingleton.elim _ _,
                                            fun _ => Subsingleton.elim _ _⟩⟩⟩
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      let k := n.factorization p
      have hk_pos : 1 ≤ k := hp.factorization_pos_of_dvd hN hp_dvd
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      let M := n / p ^ k
      have hmul : p ^ k * M = n := Nat.mul_div_cancel' hpk_dvd
      have hM_ne : M ≠ 0 := fun hM0 => by rw [hM0, mul_zero] at hmul; exact hN hmul.symm
      have hpk_gt1 : 1 < p ^ k :=
        lt_of_lt_of_le hp.one_lt (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hk_pos)
      have hM_lt : M < n := Nat.div_lt_self (Nat.pos_of_ne_zero hN) hpk_gt1
      have hndvd_M : ¬ p ∣ M := by
        intro hpM
        have hdvd' : p ^ (k + 1) ∣ n := by
          rw [← hmul, pow_succ]; exact mul_dvd_mul_left (p ^ k) hpM
        have hle : k + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hN).mp hdvd'
        change k + 1 ≤ k at hle; omega
      have hcop : Nat.Coprime (p ^ k) M :=
        (hp.coprime_iff_not_dvd.mpr hndvd_M).pow_left k
      have hstep : HasFixIdem n a ↔ HasFixIdem (p ^ k) a ∧ HasFixIdem M a := by
        rw [← hmul]; exact hasFixIdem_mul_iff hcop a
      have hfact_eq : ∀ q : ℕ, q.Prime → q ≠ p → M.factorization q = n.factorization q := by
        intro q hq hqp
        have hq_ndvd_pk : ¬ q ∣ p ^ k := fun hd =>
          hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd))
        rw [← hmul, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hM_ne,
            Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq_ndvd_pk, zero_add]
      rw [hstep, zmod_prime_pow_has_fix_idem_iff hp hk_pos a, ih M hM_lt hM_ne]
      constructor
      · rintro ⟨hpk_cond, hM_cond⟩ q hq hqn
        by_cases hqp : q = p
        · subst hqp; exact hpk_cond
        · have hq_ndvd_pk : ¬ q ∣ p ^ k := fun hd =>
            hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd))
          have hqM : q ∣ M := by
            rw [← hmul] at hqn; exact (hq.dvd_mul.mp hqn).resolve_left hq_ndvd_pk
          rw [← hfact_eq q hq hqp]
          exact hM_cond q hq hqM
      · intro hall
        refine ⟨hall p hp hp_dvd, fun q hq hqM => ?_⟩
        have hqn : q ∣ n := by rw [← hmul]; exact dvd_mul_of_dvd_right hqM (p ^ k)
        have hqp : q ≠ p := fun heq => hndvd_M (heq ▸ hqM)
        rw [hfact_eq q hq hqp]
        exact hall q hq hqn

/--
**Proved:** Whenever two idempotents `e₁, e₂ : ZMod N` have the same fixed subgroup as
multiplication by `a : ℤ`, they are equal (`e₁ = e₂`).

**Intuition:** In any commutative ring, an idempotent is completely determined by the set of
elements it fixes, so the fixed-subgroup projector is canonical whenever it exists.
-/
@[unconditional]
theorem fix_idem_unique {N : ℕ} {a : ℤ} {e₁ e₂ : ZMod N}
    (he₁ : e₁ * e₁ = e₁) (h₁ : ∀ z : ZMod N, e₁ * z = z ↔ (a : ZMod N) * z = z)
    (he₂ : e₂ * e₂ = e₂) (h₂ : ∀ z : ZMod N, e₂ * z = z ↔ (a : ZMod N) * z = z) :
    e₁ = e₂ := by
  have h12 : e₁ * e₂ = e₂ := (h₁ e₂).mpr ((h₂ e₂).mp he₂)
  have h21 : e₂ * e₁ = e₁ := (h₂ e₁).mpr ((h₁ e₁).mp he₁)
  calc
    e₁ = e₂ * e₁ := h21.symm
    _ = e₁ * e₂ := mul_comm e₂ e₁
    _ = e₂ := h12

/--
**Proved:** For every squarefree `N : ℕ` and every integer `a : ℤ`, `ZMod N` possesses a
fixed-subgroup idempotent for multiplication by `a`.

**Intuition:** Squarefree moduli have every prime exponent equal to `1`, so the prime-power
dichotomy collapses to the law of excluded middle `¬ p ∣ (a - 1) ∨ p ∣ (a - 1)`.
-/
@[unconditional]
theorem has_fix_idem_of_squarefree {N : ℕ} (hsq : Squarefree N) (a : ℤ) :
    ∃ e : ZMod N, e * e = e ∧ ∀ z : ZMod N, e * z = z ↔ (a : ZMod N) * z = z := by
  rw [has_fix_idem_iff_prime_powers hsq.ne_zero a]
  intro p hp hpN
  have hfact : N.factorization p = 1 := by
    have hge : 1 ≤ N.factorization p := hp.factorization_pos_of_dvd hsq.ne_zero hpN
    have hle : N.factorization p ≤ 1 := by
      by_contra hgt
      have hsq_dvd : p * p ∣ N := by
        rw [← sq]
        exact (hp.pow_dvd_iff_le_factorization hsq.ne_zero).mpr (by omega)
      exact hp.not_isUnit (hsq p hsq_dvd)
    omega
  rw [hfact, pow_one]
  exact (Classical.em ((p : ℤ) ∣ (a - 1))).symm

/-- Kernel-fast annihilator-and-Bezout certificate from integer divisibility witnesses. -/
private theorem isFixIdem_of_int_witness {N : ℕ} {a e u : ℤ}
    (he : (N : ℤ) ∣ e * e - e)
    (hann : (N : ℤ) ∣ e * (a - 1))
    (hbez : (N : ℤ) ∣ (a - 1) * u - (1 - e)) :
    (e : ZMod N) * (e : ZMod N) = (e : ZMod N) ∧
      ∀ z : ZMod N, (e : ZMod N) * z = z ↔ (a : ZMod N) * z = z := by
  have he' : (e : ZMod N) * (e : ZMod N) = (e : ZMod N) := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (e * e - e) N).mpr he
    push_cast at h; exact sub_eq_zero.mp h
  have hann' : (e : ZMod N) * ((a : ZMod N) - 1) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (e * (a - 1)) N).mpr hann
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_one] using h
  have hbez' : ((a : ZMod N) - 1) * (u : ZMod N) = 1 - (e : ZMod N) := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ((a - 1) * u - (1 - e)) N).mpr hbez
    push_cast at h; exact sub_eq_zero.mp h
  refine ⟨he', fun z => ⟨?_, ?_⟩⟩
  · intro hz
    have h0 : ((a : ZMod N) - 1) * z = 0 := by
      calc
        ((a : ZMod N) - 1) * z = ((a : ZMod N) - 1) * ((e : ZMod N) * z) := by rw [hz]
        _ = ((e : ZMod N) * ((a : ZMod N) - 1)) * z := by ring
        _ = 0 := by rw [hann', zero_mul]
    calc
      (a : ZMod N) * z = ((a : ZMod N) - 1) * z + z := by ring
      _ = z := by rw [h0, zero_add]
  · intro hz
    have h0 : ((a : ZMod N) - 1) * z = 0 := by
      calc
        ((a : ZMod N) - 1) * z = (a : ZMod N) * z - z := by ring
        _ = 0 := by rw [hz, sub_self]
    have h1 : (1 - (e : ZMod N)) * z = 0 := by
      calc
        (1 - (e : ZMod N)) * z = (((a : ZMod N) - 1) * (u : ZMod N)) * z := by rw [hbez']
        _ = (u : ZMod N) * (((a : ZMod N) - 1) * z) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact (sub_eq_zero.mp (by simpa [sub_mul] using h1)).symm

private theorem factorization_eq_of_pow_dvd_not_succ {N p k : ℕ} (hp : p.Prime) (hN : N ≠ 0)
    (hdvd : p ^ k ∣ N) (hndvd : ¬ p ^ (k + 1) ∣ N) :
    N.factorization p = k := by
  have hle : k ≤ N.factorization p := (hp.pow_dvd_iff_le_factorization hN).mp hdvd
  have hlt : ¬ k + 1 ≤ N.factorization p := fun h =>
    hndvd ((hp.pow_dvd_iff_le_factorization hN).mpr h)
  omega

private theorem prime_cases_of_dvd_2310_sq {N p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (hN : N ∣ 2 ^ 2 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2 * 11 ^ 2) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  have h := dvd_trans hpN hN
  have hfac : ∀ q : ℕ, q.Prime → p ∣ q ^ 2 → p = q := fun q hq hd =>
    (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  rcases hp.dvd_mul.mp h with h1 | h11
  · rcases hp.dvd_mul.mp h1 with h2 | h7
    · rcases hp.dvd_mul.mp h2 with h3 | h5
      · rcases hp.dvd_mul.mp h3 with h2' | h3'
        · exact Or.inl (hfac 2 (by norm_num) h2')
        · exact Or.inr (Or.inl (hfac 3 (by norm_num) h3'))
      · exact Or.inr (Or.inr (Or.inl (hfac 5 (by norm_num) h5)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hfac 7 (by norm_num) h7))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hfac 11 (by norm_num) h11))))

private theorem eleven_odd_pow_mod_four (k : ℕ) : (11 : ℤ) ^ (2 * k + 1) % 4 = 3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show (11 : ℤ) ^ (2 * (k + 1) + 1) = (11 : ℤ) ^ (2 * k + 1) * 121 by ring]; omega

private theorem eleven_odd_pow_mod_three (k : ℕ) : (11 : ℤ) ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show (11 : ℤ) ^ (2 * (k + 1) + 1) = (11 : ℤ) ^ (2 * k + 1) * 121 by ring]; omega

/-! ## Section 2: Exact Prime-Power Evaluations for `11 ^ (2 * k + 1)` and `11 ^ 2` -/

/--
**Proved:** At `N = 4620 = 2 ^ 2 * 3 * 5 * 7 * 11`, no odd power `11 ^ (2 * k + 1)` (`k : ℕ`)
possesses a fixed-subgroup idempotent in `ZMod 4620`, whereas the even power `11 ^ 2` does,
with explicit idempotent `e = 4081 : ZMod 4620`.

**Intuition:** Because `11 ^ (2 * k + 1) - 1 ≡ 2 (mod 4)` for every `k`, the `2 ^ 2` factor
permanently obstructs all odd powers, while `11 ^ 2 - 1 = 120` is divisible by `4` and heals.
-/
@[unconditional]
theorem eval_4620_odd_fail_even_succeed :
    (∀ k : ℕ, ¬ HasFixIdem 4620 ((11 : ℤ) ^ (2 * k + 1))) ∧
      ((4081 : ZMod 4620) * (4081 : ZMod 4620) = (4081 : ZMod 4620) ∧
        ∀ z : ZMod 4620,
          (4081 : ZMod 4620) * z = z ↔ (((11 : ℤ) ^ 2 : ℤ) : ZMod 4620) * z = z) := by
  constructor
  · intro k h
    rw [HasFixIdem, has_fix_idem_iff_prime_powers (by norm_num)] at h
    have h2 := h 2 (by norm_num) (by norm_num)
    rw [factorization_eq_of_pow_dvd_not_succ (p := 2) (k := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at h2
    have hm := eleven_odd_pow_mod_four k
    rcases h2 with hndvd | hdvd
    · exact hndvd (by omega)
    · norm_num at hdvd; omega
  · exact isFixIdem_of_int_witness (N := 4620) (a := (11 : ℤ) ^ 2) (e := 4081) (u := 43)
      (by norm_num) (by norm_num) (by norm_num)

/--
**Proved:** At `N = 6930 = 2 * 3 ^ 2 * 5 * 7 * 11`, every odd power `11 ^ (2 * k + 1)` (`k : ℕ`)
possesses a fixed-subgroup idempotent in `ZMod 6930`, whereas the even power `11 ^ 2` does not.

**Intuition:** Mod `3`, odd powers of `11` sit at `2` so `11 ^ (2 * k + 1) - 1` is a unit,
whereas `11 ^ 2 - 1 = 120` has `3`-adic valuation `1 ∈ (0, 2)` and fails at `3 ^ 2`.
-/
@[unconditional]
theorem eval_6930_odd_succeed_sq_fail :
    (∀ k : ℕ, HasFixIdem 6930 ((11 : ℤ) ^ (2 * k + 1))) ∧
      ¬ HasFixIdem 6930 ((11 : ℤ) ^ 2) := by
  constructor
  · intro k
    rw [HasFixIdem, has_fix_idem_iff_prime_powers (by norm_num)]
    intro p hp hpN
    rcases prime_cases_of_dvd_2310_sq hp hpN (by norm_num) with rfl | rfl | rfl | rfl | rfl
    · rw [factorization_eq_of_pow_dvd_not_succ (p := 2) (k := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), pow_one]
      exact (Classical.em _).symm
    · left; have hm := eleven_odd_pow_mod_three k; omega
    · rw [factorization_eq_of_pow_dvd_not_succ (p := 5) (k := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), pow_one]
      exact (Classical.em _).symm
    · rw [factorization_eq_of_pow_dvd_not_succ (p := 7) (k := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), pow_one]
      exact (Classical.em _).symm
    · rw [factorization_eq_of_pow_dvd_not_succ (p := 11) (k := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), pow_one]
      exact (Classical.em _).symm
  · intro h
    rw [HasFixIdem, has_fix_idem_iff_prime_powers (by norm_num)] at h
    have h3 := h 3 (by norm_num) (by norm_num)
    rw [factorization_eq_of_pow_dvd_not_succ (p := 3) (k := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at h3
    norm_num at h3

/--
**Proved:** At `N = 11550 = 2 * 3 * 5 ^ 2 * 7 * 11`, fixed-subgroup idempotents fail for
`11 ^ 1`, `11 ^ 3`, and `11 ^ 2`, and succeed (heal) at `11 ^ 5` with explicit idempotent
`e = 4851 : ZMod 11550`.

**Intuition:** Raising `11` to the `5`-th power raises `v₅(11 ^ m - 1)` from `1` to `2`,
allowing `5 ^ 2` to absorb `11 ^ 5 - 1 = 161050 = 25 * 6442` and restore a canonical projector.
-/
@[unconditional]
theorem eval_11550_heal_at_five :
    ¬ HasFixIdem 11550 ((11 : ℤ) ^ 1) ∧
      ¬ HasFixIdem 11550 ((11 : ℤ) ^ 3) ∧
      ¬ HasFixIdem 11550 ((11 : ℤ) ^ 2) ∧
      ((4851 : ZMod 11550) * (4851 : ZMod 11550) = (4851 : ZMod 11550) ∧
        ∀ z : ZMod 11550,
          (4851 : ZMod 11550) * z = z ↔ (((11 : ℤ) ^ 5 : ℤ) : ZMod 11550) * z = z) := by
  have hf5 : (11550 : ℕ).factorization 5 = 2 :=
    factorization_eq_of_pow_dvd_not_succ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rw [HasFixIdem, has_fix_idem_iff_prime_powers (by norm_num)] at h
    have h5 := h 5 (by norm_num) (by norm_num); rw [hf5] at h5; norm_num at h5
  · intro h; rw [HasFixIdem, has_fix_idem_iff_prime_powers (by norm_num)] at h
    have h5 := h 5 (by norm_num) (by norm_num); rw [hf5] at h5; norm_num at h5
  · intro h; rw [HasFixIdem, has_fix_idem_iff_prime_powers (by norm_num)] at h
    have h5 := h 5 (by norm_num) (by norm_num); rw [hf5] at h5; norm_num at h5
  · exact isFixIdem_of_int_witness (N := 11550) (a := (11 : ℤ) ^ 5) (e := 4851) (u := 43)
      (by norm_num) (by norm_num) (by norm_num)

/--
**Proved:** At `N = 16170 = 2 * 3 * 5 * 7 ^ 2 * 11`, fixed-subgroup idempotents succeed for
`11 ^ 1`, `11 ^ 5`, and `11 ^ 2` (with explicit idempotent `e = 15631 : ZMod 16170`), and fail
for `11 ^ 3`.

**Intuition:** Because `ord_7(11) = 3`, `11 ^ 3 - 1 = 1330` acquires a single factor of `7`
and triggers the `7 ^ 2` obstruction, while `11 ^ 1`, `11 ^ 2`, and `11 ^ 5` stay coprime to `7`.
-/
@[unconditional]
theorem eval_16170_cube_fail_others_succeed :
    HasFixIdem 16170 ((11 : ℤ) ^ 1) ∧
      ¬ HasFixIdem 16170 ((11 : ℤ) ^ 3) ∧
      HasFixIdem 16170 ((11 : ℤ) ^ 5) ∧
      ((15631 : ZMod 16170) * (15631 : ZMod 16170) = (15631 : ZMod 16170) ∧
        ∀ z : ZMod 16170,
          (15631 : ZMod 16170) * z = z ↔ (((11 : ℤ) ^ 2 : ℤ) : ZMod 16170) * z = z) := by
  have hf2 : (16170 : ℕ).factorization 2 = 1 :=
    factorization_eq_of_pow_dvd_not_succ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf3 : (16170 : ℕ).factorization 3 = 1 :=
    factorization_eq_of_pow_dvd_not_succ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf5 : (16170 : ℕ).factorization 5 = 1 :=
    factorization_eq_of_pow_dvd_not_succ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf7 : (16170 : ℕ).factorization 7 = 2 :=
    factorization_eq_of_pow_dvd_not_succ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf11 : (16170 : ℕ).factorization 11 = 1 :=
    factorization_eq_of_pow_dvd_not_succ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hok : ∀ a : ℤ, ¬ ((7 : ℤ) ∣ (a - 1)) → HasFixIdem 16170 a := by
    intro a ha
    rw [HasFixIdem, has_fix_idem_iff_prime_powers (by norm_num)]
    intro p hp hpN
    rcases prime_cases_of_dvd_2310_sq hp hpN (by norm_num) with rfl | rfl | rfl | rfl | rfl
    · rw [hf2, pow_one]; exact (Classical.em _).symm
    · rw [hf3, pow_one]; exact (Classical.em _).symm
    · rw [hf5, pow_one]; exact (Classical.em _).symm
    · exact Or.inl ha
    · rw [hf11, pow_one]; exact (Classical.em _).symm
  refine ⟨hok _ (by norm_num), ?_, hok _ (by norm_num), ?_⟩
  · intro h; rw [HasFixIdem, has_fix_idem_iff_prime_powers (by norm_num)] at h
    have h7 := h 7 (by norm_num) (by norm_num); rw [hf7] at h7; norm_num at h7
  · exact isFixIdem_of_int_witness (N := 16170) (a := (11 : ℤ) ^ 2) (e := 15631) (u := 274)
      (by norm_num) (by norm_num) (by norm_num)

/--
**Proved:** At `N = 25410 = 2 * 3 * 5 * 7 * 11 ^ 2`, every odd power `11 ^ (2 * k + 1)`
(`k : ℕ`) possesses a fixed-subgroup idempotent in `ZMod 25410`, and `11 ^ 2` possesses the
explicit idempotent `e = 11011 : ZMod 25410`.

**Intuition:** Every positive power of `11` satisfies `11 ^ m ≡ -1 (mod 11)` after subtracting
`1`, so `11 ^ m - 1` is always a unit modulo `11 ^ 2` and never triggers the `11 ^ 2` obstruction.
-/
@[unconditional]
theorem eval_25410_all_succeed :
    (∀ k : ℕ, HasFixIdem 25410 ((11 : ℤ) ^ (2 * k + 1))) ∧
      ((11011 : ZMod 25410) * (11011 : ZMod 25410) = (11011 : ZMod 25410) ∧
        ∀ z : ZMod 25410,
          (11011 : ZMod 25410) * z = z ↔ (((11 : ℤ) ^ 2 : ℤ) : ZMod 25410) * z = z) := by
  constructor
  · intro k
    rw [HasFixIdem, has_fix_idem_iff_prime_powers (by norm_num)]
    intro p hp hpN
    rcases prime_cases_of_dvd_2310_sq hp hpN (by norm_num) with rfl | rfl | rfl | rfl | rfl
    · rw [factorization_eq_of_pow_dvd_not_succ (p := 2) (k := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), pow_one]
      exact (Classical.em _).symm
    · rw [factorization_eq_of_pow_dvd_not_succ (p := 3) (k := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), pow_one]
      exact (Classical.em _).symm
    · rw [factorization_eq_of_pow_dvd_not_succ (p := 5) (k := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), pow_one]
      exact (Classical.em _).symm
    · rw [factorization_eq_of_pow_dvd_not_succ (p := 7) (k := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), pow_one]
      exact (Classical.em _).symm
    · left
      intro h11
      have hd : (11 : ℤ) ∣ (11 : ℤ) ^ (2 * k + 1) := dvd_pow_self 11 (by omega)
      have : (11 : ℤ) ∣ 1 := by simpa using dvd_sub hd h11
      omega
  · exact isFixIdem_of_int_witness (N := 25410) (a := (11 : ℤ) ^ 2) (e := 11011) (u := 120)
      (by norm_num) (by norm_num) (by norm_num)

/--
**Proved:** At `N = 120 = 2 ^ 3 * 3 * 5`, no odd power `11 ^ (2 * k + 1)` (`k : ℕ`) possesses a
fixed-subgroup idempotent in `ZMod 120`, whereas `11 ^ 2` possesses the identity idempotent `e = 1`.

**Intuition:** Since `11 ^ 2 - 1 = 120`, multiplication by `11 ^ 2` fixes all of `ZMod 120`,
while every odd power satisfies `11 ^ (2 * k + 1) - 1 ≡ 2 (mod 4)` and fails at `2 ^ 3`.
-/
@[unconditional]
theorem eval_120_odd_fail_sq_identity :
    (∀ k : ℕ, ¬ HasFixIdem 120 ((11 : ℤ) ^ (2 * k + 1))) ∧
      ((1 : ZMod 120) * (1 : ZMod 120) = (1 : ZMod 120) ∧
        ∀ z : ZMod 120,
          (1 : ZMod 120) * z = z ↔ (((11 : ℤ) ^ 2 : ℤ) : ZMod 120) * z = z) := by
  constructor
  · intro k h
    rw [HasFixIdem, has_fix_idem_iff_prime_powers (by norm_num)] at h
    have h2 := h 2 (by norm_num) (by norm_num)
    rw [factorization_eq_of_pow_dvd_not_succ (p := 2) (k := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at h2
    have hm := eleven_odd_pow_mod_four k
    rcases h2 with hndvd | hdvd
    · exact hndvd (by omega)
    · norm_num at hdvd; omega
  · exact isFixIdem_of_int_witness (N := 120) (a := (11 : ℤ) ^ 2) (e := 1) (u := 0)
      (by norm_num) (by norm_num) (by norm_num)

/-! ## Section 3: Permanent Always-Fixed `{2, 5}` and All-Primorial Uniqueness of `2310` -/

open scoped Classical

/-- A prime `p` is always-fixed for base `b` if every odd power satisfies `b ^ (2 * k + 1) % p = 1`. -/
def isAlways (b p : ℕ) : Prop :=
  ∀ k : ℕ, b ^ (2 * k + 1) % p = 1

/-- A prime `p` is never-fixed for base `b` if no odd power satisfies `b ^ (2 * k + 1) % p = 1`. -/
def isNever (b p : ℕ) : Prop :=
  ∀ k : ℕ, b ^ (2 * k + 1) % p ≠ 1

/-- A prime `p` is periodic for base `b` if it is neither always-fixed nor never-fixed. -/
def isPeriodic (b p : ℕ) : Prop :=
  ¬ isAlways b p ∧ ∃ k : ℕ, b ^ (2 * k + 1) % p = 1

/-- Specialization of `isAlways` to base `11`. -/
abbrev isAlways11 (p : ℕ) : Prop := isAlways 11 p

/-- Specialization of `isPeriodic` to base `11`. -/
abbrev isPeriodic11 (p : ℕ) : Prop := isPeriodic 11 p

/-- Specialization of `isNever` to base `11`. -/
abbrev isNever11 (p : ℕ) : Prop := isNever 11 p

/-- The first `n` prime numbers as a `Finset ℕ`. -/
noncomputable def firstPrimes (n : ℕ) : Finset ℕ :=
  (Finset.range n).image (Nat.nth Nat.Prime)

private theorem isAlways_of_mod_eq_one {b p : ℕ} (hp : 1 < p) (h : b % p = 1) : isAlways b p := by
  intro k
  have hmod : Nat.ModEq p b 1 := by rw [Nat.ModEq, h, Nat.mod_eq_of_lt hp]
  have hpow : Nat.ModEq p (b ^ (2 * k + 1)) (1 ^ (2 * k + 1)) := hmod.pow (2 * k + 1)
  rw [one_pow] at hpow
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hp] using hpow

private theorem isNever_of_dvd {b p : ℕ} (h : p ∣ b) : isNever b p := by
  intro k
  rw [Nat.mod_eq_zero_of_dvd (dvd_pow h (by omega))]
  omega

private theorem isNever_of_mod_eq_two_mod_three {b : ℕ} (h : b % 3 = 2) : isNever b 3 := by
  intro k
  have hmod : b ^ (2 * k + 1) % 3 = 2 := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have : b ^ (2 * (k + 1) + 1) = b ^ (2 * k + 1) * (b * b) := by ring
      rw [this, Nat.mul_mod, ih]
      have hbb : b * b % 3 = 1 := by rw [Nat.mul_mod, h]
      rw [hbb]
  omega

private theorem isPeriodic_of_witness {b p k : ℕ} (h0 : b % p ≠ 1) (hk : b ^ (2 * k + 1) % p = 1) :
    isPeriodic b p :=
  ⟨fun ha => h0 (by simpa using ha 0), ⟨k, hk⟩⟩

/--
**Proved:** A prime `p : ℕ` satisfies `∀ k : ℕ, 11 ^ (2 * k + 1) % p = 1` if and only if
`p = 2 ∨ p = 5`.

**Intuition:** Evaluating at `k = 0` forces `11 ≡ 1 (mod p)`, so `p` must divide `10 = 2 * 5`;
conversely both `2` and `5` fix `11` and hence every odd power of `11`.
-/
@[unconditional]
theorem always_fixed_eq_two_five :
    ∀ p : ℕ, p.Prime → (isAlways11 p ↔ p = 2 ∨ p = 5) := by
  intro p hp
  constructor
  · intro halw
    have h0 : 11 % p = 1 := by simpa using halw 0
    have hd10 : p ∣ 10 := by
      have hdiv := Nat.div_add_mod 11 p
      rw [h0] at hdiv
      exact ⟨11 / p, by omega⟩
    rcases hp.dvd_mul.mp (show p ∣ 2 * 5 from hd10) with h2 | h5
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)
  · rintro (rfl | rfl)
    · exact isAlways_of_mod_eq_one (by norm_num) (by norm_num)
    · exact isAlways_of_mod_eq_one (by norm_num) (by norm_num)

private theorem isAlways11_two : isAlways11 2 :=
  (always_fixed_eq_two_five 2 (by norm_num)).mpr (Or.inl rfl)

private theorem isAlways11_five : isAlways11 5 :=
  (always_fixed_eq_two_five 5 (by norm_num)).mpr (Or.inr rfl)

private theorem isPeriodic11_seven : isPeriodic11 7 :=
  isPeriodic_of_witness (k := 1) (by norm_num) (by norm_num)

private theorem isNever11_three : isNever11 3 :=
  isNever_of_mod_eq_two_mod_three (by norm_num)

private theorem isNever11_eleven : isNever11 11 :=
  isNever_of_dvd (by norm_num)

private theorem isNever11_thirteen : isNever11 13 := by
  intro k
  have h12 : 11 ^ 12 % 13 = 1 := by norm_num
  have hmod : ∀ m : ℕ, 11 ^ m % 13 = 11 ^ (m % 12) % 13 := by
    intro m
    have hdiv := (Nat.div_add_mod m 12).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod (11 ^ 12), h12, one_pow,
        Nat.mod_eq_of_lt (by norm_num : 1 < 13), one_mul, Nat.mod_mod]
  rw [hmod (2 * k + 1)]
  have hodd : (2 * k + 1) % 12 = 1 ∨ (2 * k + 1) % 12 = 3 ∨ (2 * k + 1) % 12 = 5 ∨
      (2 * k + 1) % 12 = 7 ∨ (2 * k + 1) % 12 = 9 ∨ (2 * k + 1) % 12 = 11 := by omega
  rcases hodd with hr | hr | hr | hr | hr | hr <;> rw [hr] <;> norm_num

private theorem filter_subset_eq {S T : Finset ℕ} {P : ℕ → Prop}
    (hsub : T ⊆ S) (hT : ∀ x ∈ T, P x) (hrest : ∀ x ∈ S, x ∉ T → ¬ P x) :
    S.filter P = T := by
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hxS, hxP⟩ => by_contra fun hxT => hrest x hxS hxT hxP,
         fun hxT => ⟨hsub hxT, hT x hxT⟩⟩

private theorem not_isAlways_of_isNever {b p : ℕ} (h : isNever b p) : ¬ isAlways b p :=
  fun ha => h 0 (ha 0)

private theorem not_isPeriodic_of_isAlways {b p : ℕ} (h : isAlways b p) : ¬ isPeriodic b p :=
  fun hp => hp.1 h

private theorem not_isPeriodic_of_isNever {b p : ℕ} (h : isNever b p) : ¬ isPeriodic b p := by
  rintro ⟨_, k, hk⟩; exact h k hk

private theorem not_isNever_of_isAlways {b p : ℕ} (h : isAlways b p) : ¬ isNever b p :=
  fun hn => hn 0 (h 0)

private theorem not_isNever_of_isPeriodic {b p : ℕ} (h : isPeriodic b p) : ¬ isNever b p := by
  rcases h with ⟨_, k, hk⟩; exact fun hn => hn k hk

private theorem partition_P5_eq {b : ℕ} {A P N : Finset ℕ}
    (hsubA : A ⊆ ({2, 3, 5, 7, 11} : Finset ℕ))
    (hsubP : P ⊆ ({2, 3, 5, 7, 11} : Finset ℕ))
    (hsubN : N ⊆ ({2, 3, 5, 7, 11} : Finset ℕ))
    (hcov : ∀ x ∈ ({2, 3, 5, 7, 11} : Finset ℕ), x ∈ A ∨ x ∈ P ∨ x ∈ N)
    (hA : ∀ x ∈ A, isAlways b x)
    (hP : ∀ x ∈ P, isPeriodic b x)
    (hN : ∀ x ∈ N, isNever b x) :
    ({2, 3, 5, 7, 11} : Finset ℕ).filter (isAlways b) = A ∧
      ({2, 3, 5, 7, 11} : Finset ℕ).filter (isPeriodic b) = P ∧
      ({2, 3, 5, 7, 11} : Finset ℕ).filter (isNever b) = N := by
  refine ⟨?_, ?_, ?_⟩
  · refine filter_subset_eq hsubA hA fun x hx hxA ha => ?_
    rcases (hcov x hx).resolve_left hxA with hxP | hxN
    · exact (hP x hxP).1 ha
    · exact not_isAlways_of_isNever (hN x hxN) ha
  · refine filter_subset_eq hsubP hP fun x hx hxP hp => ?_
    rcases hcov x hx with hxA | hxP' | hxN
    · exact not_isPeriodic_of_isAlways (hA x hxA) hp
    · exact hxP hxP'
    · exact not_isPeriodic_of_isNever (hN x hxN) hp
  · refine filter_subset_eq hsubN hN fun x hx hxN hn => ?_
    rcases hcov x hx with hxA | hxP | hxN'
    · exact not_isNever_of_isAlways (hA x hxA) hn
    · exact not_isNever_of_isPeriodic (hP x hxP) hn
    · exact hxN hxN'

private theorem filter_11_counts_prefix :
    (({2} : Finset ℕ).filter isAlways11 = {2} ∧
      ({2} : Finset ℕ).filter isPeriodic11 = ∅ ∧
      ({2} : Finset ℕ).filter isNever11 = ∅) ∧
    (({2, 3} : Finset ℕ).filter isAlways11 = {2} ∧
      ({2, 3} : Finset ℕ).filter isPeriodic11 = ∅ ∧
      ({2, 3} : Finset ℕ).filter isNever11 = {3}) ∧
    (({2, 3, 5} : Finset ℕ).filter isAlways11 = {2, 5} ∧
      ({2, 3, 5} : Finset ℕ).filter isPeriodic11 = ∅ ∧
      ({2, 3, 5} : Finset ℕ).filter isNever11 = {3}) ∧
    (({2, 3, 5, 7} : Finset ℕ).filter isAlways11 = {2, 5} ∧
      ({2, 3, 5, 7} : Finset ℕ).filter isPeriodic11 = {7} ∧
      ({2, 3, 5, 7} : Finset ℕ).filter isNever11 = {3}) ∧
    (({2, 3, 5, 7, 11} : Finset ℕ).filter isAlways11 = {2, 5} ∧
      ({2, 3, 5, 7, 11} : Finset ℕ).filter isPeriodic11 = {7} ∧
      ({2, 3, 5, 7, 11} : Finset ℕ).filter isNever11 = {3, 11}) := by
  have ha2 := isAlways11_two
  have ha5 := isAlways11_five
  have hp7 := isPeriodic11_seven
  have hn3 := isNever11_three
  have hn11 := isNever11_eleven
  have h1 : ∀ x ∈ ({2} : Finset ℕ), x = 2 := fun x hx => by simpa using hx
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact filter_subset_eq (by decide) (by rintro x hx; rw [h1 x hx]; exact ha2)
      (by intro x hx hx'; exact absurd hx hx')
  · exact filter_subset_eq (by decide) (by simp)
      (by intro x hx _ hp; rw [h1 x hx] at hp; exact not_isPeriodic_of_isAlways ha2 hp)
  · exact filter_subset_eq (by decide) (by simp)
      (by intro x hx _ hn; rw [h1 x hx] at hn; exact not_isNever_of_isAlways ha2 hn)
  · exact filter_subset_eq (by decide)
      (by intro x hx; simp at hx; subst hx; exact ha2)
      (by intro x hx hx' ha; simp at hx hx'; rcases hx with rfl | rfl
          · exact hx' rfl
          · exact not_isAlways_of_isNever hn3 ha)
  · exact filter_subset_eq (by decide) (by simp)
      (by intro x hx _ hp; simp at hx; rcases hx with rfl | rfl
          · exact not_isPeriodic_of_isAlways ha2 hp
          · exact not_isPeriodic_of_isNever hn3 hp)
  · exact filter_subset_eq (by decide)
      (by intro x hx; simp at hx; subst hx; exact hn3)
      (by intro x hx hx' hn; simp at hx hx'; rcases hx with rfl | rfl
          · exact not_isNever_of_isAlways ha2 hn
          · exact hx' rfl)
  · exact filter_subset_eq (by decide)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by intro x hx hx' ha; simp at hx hx'; rcases hx with rfl | rfl | rfl
          · exact hx'.1 rfl
          · exact not_isAlways_of_isNever hn3 ha
          · exact hx'.2 rfl)
  · exact filter_subset_eq (by decide) (by simp)
      (by intro x hx _ hp; simp at hx; rcases hx with rfl | rfl | rfl
          · exact not_isPeriodic_of_isAlways ha2 hp
          · exact not_isPeriodic_of_isNever hn3 hp
          · exact not_isPeriodic_of_isAlways ha5 hp)
  · exact filter_subset_eq (by decide)
      (by intro x hx; simp at hx; subst hx; exact hn3)
      (by intro x hx hx' hn; simp at hx hx'; rcases hx with rfl | rfl | rfl
          · exact not_isNever_of_isAlways ha2 hn
          · exact hx' rfl
          · exact not_isNever_of_isAlways ha5 hn)
  · exact filter_subset_eq (by decide)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by intro x hx hx' ha; simp at hx hx'; rcases hx with rfl | rfl | rfl | rfl
          · exact hx'.1 rfl
          · exact not_isAlways_of_isNever hn3 ha
          · exact hx'.2 rfl
          · exact hp7.1 ha)
  · exact filter_subset_eq (by decide)
      (by intro x hx; simp at hx; subst hx; exact hp7)
      (by intro x hx hx' hp; simp at hx hx'; rcases hx with rfl | rfl | rfl | rfl
          · exact not_isPeriodic_of_isAlways ha2 hp
          · exact not_isPeriodic_of_isNever hn3 hp
          · exact not_isPeriodic_of_isAlways ha5 hp
          · exact hx' rfl)
  · exact filter_subset_eq (by decide)
      (by intro x hx; simp at hx; subst hx; exact hn3)
      (by intro x hx hx' hn; simp at hx hx'; rcases hx with rfl | rfl | rfl | rfl
          · exact not_isNever_of_isAlways ha2 hn
          · exact hx' rfl
          · exact not_isNever_of_isAlways ha5 hn
          · exact not_isNever_of_isPeriodic hp7 hn)
  · exact partition_P5_eq (by decide) (by decide) (by decide) (by decide)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by intro x hx; simp at hx; subst hx; exact hp7)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)

/--
**Proved:** Exact `(always, periodic, never)` classification counts for base `11` on the
initial prime sets `{2}`, `{2, 3}`, `{2, 3, 5}`, `{2, 3, 5, 7}`, and `{2, 3, 5, 7, 11}`,
together with the universal lower bound `always = 2 ∧ 3 ≤ never` on every finite set `S` of
primes containing `{2, 3, 5, 7, 11, 13}`.

**Intuition:** Adding `13` permanently breaks the balance `always = never = 2` achieved at
`{2, 3, 5, 7, 11}` because `always` is frozen at `{2, 5}` while `never` reaches at least `3`.
-/
@[unconditional]
theorem classification_counts_and_universal_bound :
    ((({2} : Finset ℕ).filter isAlways11).card = 1 ∧
      (({2} : Finset ℕ).filter isPeriodic11).card = 0 ∧
      (({2} : Finset ℕ).filter isNever11).card = 0) ∧
    ((({2, 3} : Finset ℕ).filter isAlways11).card = 1 ∧
      (({2, 3} : Finset ℕ).filter isPeriodic11).card = 0 ∧
      (({2, 3} : Finset ℕ).filter isNever11).card = 1) ∧
    ((({2, 3, 5} : Finset ℕ).filter isAlways11).card = 2 ∧
      (({2, 3, 5} : Finset ℕ).filter isPeriodic11).card = 0 ∧
      (({2, 3, 5} : Finset ℕ).filter isNever11).card = 1) ∧
    ((({2, 3, 5, 7} : Finset ℕ).filter isAlways11).card = 2 ∧
      (({2, 3, 5, 7} : Finset ℕ).filter isPeriodic11).card = 1 ∧
      (({2, 3, 5, 7} : Finset ℕ).filter isNever11).card = 1) ∧
    ((({2, 3, 5, 7, 11} : Finset ℕ).filter isAlways11).card = 2 ∧
      (({2, 3, 5, 7, 11} : Finset ℕ).filter isPeriodic11).card = 1 ∧
      (({2, 3, 5, 7, 11} : Finset ℕ).filter isNever11).card = 2) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ S →
      (S.filter isAlways11).card = 2 ∧ 3 ≤ (S.filter isNever11).card) := by
  obtain ⟨⟨h1a, h1p, h1n⟩, ⟨h2a, h2p, h2n⟩, ⟨h3a, h3p, h3n⟩,
          ⟨h4a, h4p, h4n⟩, ⟨h5a, h5p, h5n⟩⟩ := filter_11_counts_prefix
  refine ⟨⟨by rw [h1a]; decide, by rw [h1p]; decide, by rw [h1n]; decide⟩,
          ⟨by rw [h2a]; decide, by rw [h2p]; decide, by rw [h2n]; decide⟩,
          ⟨by rw [h3a]; decide, by rw [h3p]; decide, by rw [h3n]; decide⟩,
          ⟨by rw [h4a]; decide, by rw [h4p]; decide, by rw [h4n]; decide⟩,
          ⟨by rw [h5a]; decide, by rw [h5p]; decide, by rw [h5n]; decide⟩, ?_⟩
  intro S hP hsub
  have hSa : S.filter isAlways11 = {2, 5} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpS, hpa⟩; exact (always_fixed_eq_two_five p (hP p hpS)).mp hpa
    · rintro (rfl | rfl)
      · exact ⟨hsub (by decide), isAlways11_two⟩
      · exact ⟨hsub (by decide), isAlways11_five⟩
  have hSn : ({3, 11, 13} : Finset ℕ) ⊆ S.filter isNever11 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter]
    rcases hp with rfl | rfl | rfl
    · exact ⟨hsub (by decide), isNever11_three⟩
    · exact ⟨hsub (by decide), isNever11_eleven⟩
    · exact ⟨hsub (by decide), isNever11_thirteen⟩
  exact ⟨by rw [hSa]; decide,
         calc 3 = ({3, 11, 13} : Finset ℕ).card := by decide
              _ ≤ (S.filter isNever11).card := Finset.card_le_card hSn⟩

private theorem firstPrimes_small :
    firstPrimes 1 = {2} ∧
      firstPrimes 2 = {2, 3} ∧
      firstPrimes 3 = {2, 3, 5} ∧
      firstPrimes 4 = {2, 3, 5, 7} ∧
      firstPrimes 5 = {2, 3, 5, 7, 11} ∧
      firstPrimes 6 = {2, 3, 5, 7, 11, 13} := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    rw [← (by decide : Nat.count Nat.Prime 2 = 0)]; exact Nat.nth_count (by norm_num)
  have h1 : Nat.nth Nat.Prime 1 = 3 := by
    rw [← (by decide : Nat.count Nat.Prime 3 = 1)]; exact Nat.nth_count (by norm_num)
  have h2 : Nat.nth Nat.Prime 2 = 5 := by
    rw [← (by decide : Nat.count Nat.Prime 5 = 2)]; exact Nat.nth_count (by norm_num)
  have h3 : Nat.nth Nat.Prime 3 = 7 := by
    rw [← (by decide : Nat.count Nat.Prime 7 = 3)]; exact Nat.nth_count (by norm_num)
  have h4 : Nat.nth Nat.Prime 4 = 11 := by
    rw [← (by decide : Nat.count Nat.Prime 11 = 4)]; exact Nat.nth_count (by norm_num)
  have h5 : Nat.nth Nat.Prime 5 = 13 := by
    rw [← (by decide : Nat.count Nat.Prime 13 = 5)]; exact Nat.nth_count (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [firstPrimes, h0]
  · ext x; simp [firstPrimes, Finset.range_add_one, h0, h1]; tauto
  · ext x; simp [firstPrimes, Finset.range_add_one, h0, h1, h2]; tauto
  · ext x; simp [firstPrimes, Finset.range_add_one, h0, h1, h2, h3]; tauto
  · ext x; simp [firstPrimes, Finset.range_add_one, h0, h1, h2, h3, h4]; tauto
  · ext x; simp [firstPrimes, Finset.range_add_one, h0, h1, h2, h3, h4, h5]; tauto

/--
**Proved:** The product of `firstPrimes 5` equals the fifth primorial `2310`, and among ALL
primorial prefixes `firstPrimes n` with `1 ≤ n` (no upper bound on `n`), `n = 5` is strictly
unique in satisfying both `always = never` and `1 ≤ periodic` for base `11`.

**Intuition:** Every prefix below `n = 5` either lacks a periodic prime (`n ≤ 3`) or is
unbalanced (`n = 4`), while every prefix with `n ≥ 6` contains `{2, 3, 5, 7, 11, 13}` and
therefore has `always = 2 < 3 ≤ never`.
-/
@[unconditional]
theorem primorial_balanced_iff_eq_five {n : ℕ} (hn : 1 ≤ n) :
    (firstPrimes 5).prod id = 2310 ∧
      (((firstPrimes n).filter isAlways11).card = ((firstPrimes n).filter isNever11).card ∧
        1 ≤ ((firstPrimes n).filter isPeriodic11).card ↔ n = 5) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := firstPrimes_small
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := classification_counts_and_universal_bound
  refine ⟨by rw [f5]; decide, ?_, ?_⟩
  · rintro ⟨heq, hper⟩
    by_cases hlt : n < 6
    · interval_cases n
      · rw [f1] at hper; omega
      · rw [f2] at hper; omega
      · rw [f3] at hper; omega
      · rw [f4] at heq; omega
      · rfl
    · have hsub : ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ firstPrimes n := by
        rw [← f6]; exact Finset.image_subset_image (Finset.range_mono (by omega))
      have hprimes : ∀ p ∈ firstPrimes n, p.Prime := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
      have hb := c6 (firstPrimes n) hprimes hsub
      omega
  · rintro rfl; rw [f5]; omega

/-! ## Section 4: Honest Base Comparison at `P₅ = 2310` -/

private theorem isNever23_five : isNever 23 5 := by
  intro k
  have h : (23 ^ (2 * k + 1)) % 5 = 3 ∨ (23 ^ (2 * k + 1)) % 5 = 2 := by
    induction k with
    | zero => left; norm_num
    | succ k ih =>
      rw [show 23 ^ (2 * (k + 1) + 1) = 23 ^ (2 * k + 1) * 529 by ring]
      rcases ih with h3 | h2
      · right; omega
      · left; omega
  rcases h with h3 | h2 <;> omega

/-- Predicate asserting that base `b` achieves the exact partition `({2, 5}, {7}, {3, 11})`
on `{2, 3, 5, 7, 11}`. -/
def hasPartition2310_11 (b : ℕ) : Prop :=
  ({2, 3, 5, 7, 11} : Finset ℕ).filter (isAlways b) = {2, 5} ∧
    ({2, 3, 5, 7, 11} : Finset ℕ).filter (isPeriodic b) = {7} ∧
    ({2, 3, 5, 7, 11} : Finset ℕ).filter (isNever b) = {3, 11}

/--
**Proved:** On the prime set `{2, 3, 5, 7, 11}` of `P₅ = 2310`, all three bases `11`, `15`,
and `23` achieve the exact count triple `(always, periodic, never) = (2, 1, 2)`:
- `b = 11`: `({2, 5}, {7}, {3, 11})`,
- `b = 15`: `({2, 7}, {11}, {3, 5})`,
- `b = 23`: `({2, 11}, {7}, {3, 5})`.
Among `b ∈ {11, 15, 23}`, `b = 11` is uniquely distinguished by the partition
`({2, 5}, {7}, {3, 11})` and is strictly the smallest base.

**Intuition:** The balanced count `(2, 1, 2)` at `P₅ = 2310` is not unique to `b = 11`, so
any selection of `b = 11` over `b = 15` or `b = 23` must invoke minimality or the specific
`({2, 5}, {7}, {3, 11})` role assignment rather than the count triple alone.
-/
@[unconditional]
theorem base_comparison_2310 :
    let P5 : Finset ℕ := {2, 3, 5, 7, 11}
    ((P5.filter (isAlways 11) = {2, 5} ∧ P5.filter (isPeriodic 11) = {7} ∧
        P5.filter (isNever 11) = {3, 11}) ∧
      (P5.filter (isAlways 11)).card = 2 ∧
      (P5.filter (isPeriodic 11)).card = 1 ∧
      (P5.filter (isNever 11)).card = 2) ∧
    ((P5.filter (isAlways 15) = {2, 7} ∧ P5.filter (isPeriodic 15) = {11} ∧
        P5.filter (isNever 15) = {3, 5}) ∧
      (P5.filter (isAlways 15)).card = 2 ∧
      (P5.filter (isPeriodic 15)).card = 1 ∧
      (P5.filter (isNever 15)).card = 2) ∧
    ((P5.filter (isAlways 23) = {2, 11} ∧ P5.filter (isPeriodic 23) = {7} ∧
        P5.filter (isNever 23) = {3, 5}) ∧
      (P5.filter (isAlways 23)).card = 2 ∧
      (P5.filter (isPeriodic 23)).card = 1 ∧
      (P5.filter (isNever 23)).card = 2) ∧
    (∀ b ∈ ({11, 15, 23} : Finset ℕ), hasPartition2310_11 b ↔ b = 11) ∧
    (∀ b ∈ ({11, 15, 23} : Finset ℕ), 11 ≤ b) := by
  intro P5
  have h11 : P5.filter (isAlways 11) = {2, 5} ∧ P5.filter (isPeriodic 11) = {7} ∧
      P5.filter (isNever 11) = {3, 11} := filter_11_counts_prefix.2.2.2.2
  have h15 : P5.filter (isAlways 15) = {2, 7} ∧ P5.filter (isPeriodic 15) = {11} ∧
      P5.filter (isNever 15) = {3, 5} :=
    partition_P5_eq (by decide) (by decide) (by decide) (by decide)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact isAlways_of_mod_eq_one (by norm_num) (by norm_num)
          · exact isAlways_of_mod_eq_one (by norm_num) (by norm_num))
      (by intro x hx; simp at hx; subst hx
          exact isPeriodic_of_witness (k := 2) (by norm_num) (by norm_num))
      (by intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact isNever_of_dvd (by norm_num)
          · exact isNever_of_dvd (by norm_num))
  have h23 : P5.filter (isAlways 23) = {2, 11} ∧ P5.filter (isPeriodic 23) = {7} ∧
      P5.filter (isNever 23) = {3, 5} :=
    partition_P5_eq (by decide) (by decide) (by decide) (by decide)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact isAlways_of_mod_eq_one (by norm_num) (by norm_num)
          · exact isAlways_of_mod_eq_one (by norm_num) (by norm_num))
      (by intro x hx; simp at hx; subst hx
          exact isPeriodic_of_witness (k := 1) (by norm_num) (by norm_num))
      (by intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact isNever_of_mod_eq_two_mod_three (by norm_num)
          · exact isNever23_five)
  refine ⟨⟨h11, by rw [h11.1]; decide, by rw [h11.2.1]; decide, by rw [h11.2.2]; decide⟩,
          ⟨h15, by rw [h15.1]; decide, by rw [h15.2.1]; decide, by rw [h15.2.2]; decide⟩,
          ⟨h23, by rw [h23.1]; decide, by rw [h23.2.1]; decide, by rw [h23.2.2]; decide⟩,
          ?_, ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨fun _ => rfl, fun _ => h11⟩
    · refine ⟨fun h => ?_, fun h => by omega⟩
      have h7 : (7 : ℕ) ∈ ({2, 5} : Finset ℕ) := by rw [← h.1, h15.1]; decide
      exact absurd h7 (by decide)
    · refine ⟨fun h => ?_, fun h => by omega⟩
      have h11' : (11 : ℕ) ∈ ({2, 5} : Finset ℕ) := by rw [← h.1, h23.1]; decide
      exact absurd h11' (by decide)
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> omega

/-! ## Section 5: Headline Synthesis -/

/--
**Proved:** Unconditional (`𝒱 = ∅`) synthesis uniting: (1) the universal prime-power
fixed-subgroup idempotent criterion in `ZMod N` for all `N ≠ 0` and `a : ℤ`, uniqueness, and
the squarefree corollary; (2) the exact prime-power evaluations at `4620`, `6930`, `11550`,
`16170`, `25410`, and `120`; (3) the permanent always-fixed classification `{2, 5}` for base
`11`, exact prefix counts with the universal bound `always = 2 ∧ 3 ≤ never` on prime sets
containing `{2, 3, 5, 7, 11, 13}`, and unbounded all-primorial uniqueness of `P₅ = 2310`; and
(4) the honest base comparison across `b ∈ {11, 15, 23}` at `P₅ = 2310`.

**Intuition:** Certifies in one self-contained theorem that prime-power idempotent existence
reduces to a local `0`/`1` dichotomy, that `2310 = P₅` is the unique balanced primorial with a
periodic prime for `b = 11`, and that the `(2, 1, 2)` count profile itself is shared by
`b = 11`, `15`, and `23`.
-/
@[unconditional]
theorem universal_idempotent_and_2310_uniqueness_headline :
    (∀ {N : ℕ}, N ≠ 0 → ∀ a : ℤ,
      HasFixIdem N a ↔
        ∀ p : ℕ, p.Prime → p ∣ N →
          (¬ ((p : ℤ) ∣ (a - 1)) ∨ ((p ^ (N.factorization p) : ℕ) : ℤ) ∣ (a - 1))) ∧
    (∀ {N : ℕ} {a : ℤ} {e₁ e₂ : ZMod N},
      e₁ * e₁ = e₁ → (∀ z : ZMod N, e₁ * z = z ↔ (a : ZMod N) * z = z) →
      e₂ * e₂ = e₂ → (∀ z : ZMod N, e₂ * z = z ↔ (a : ZMod N) * z = z) →
      e₁ = e₂) ∧
    (∀ {N : ℕ}, Squarefree N → ∀ a : ℤ, HasFixIdem N a) ∧
    ((∀ k : ℕ, ¬ HasFixIdem 4620 ((11 : ℤ) ^ (2 * k + 1))) ∧
      ((4081 : ZMod 4620) * (4081 : ZMod 4620) = (4081 : ZMod 4620) ∧
        ∀ z : ZMod 4620,
          (4081 : ZMod 4620) * z = z ↔ (((11 : ℤ) ^ 2 : ℤ) : ZMod 4620) * z = z)) ∧
    ((∀ k : ℕ, HasFixIdem 6930 ((11 : ℤ) ^ (2 * k + 1))) ∧
      ¬ HasFixIdem 6930 ((11 : ℤ) ^ 2)) ∧
    (¬ HasFixIdem 11550 ((11 : ℤ) ^ 1) ∧
      ¬ HasFixIdem 11550 ((11 : ℤ) ^ 3) ∧
      ¬ HasFixIdem 11550 ((11 : ℤ) ^ 2) ∧
      ((4851 : ZMod 11550) * (4851 : ZMod 11550) = (4851 : ZMod 11550) ∧
        ∀ z : ZMod 11550,
          (4851 : ZMod 11550) * z = z ↔ (((11 : ℤ) ^ 5 : ℤ) : ZMod 11550) * z = z)) ∧
    (HasFixIdem 16170 ((11 : ℤ) ^ 1) ∧
      ¬ HasFixIdem 16170 ((11 : ℤ) ^ 3) ∧
      HasFixIdem 16170 ((11 : ℤ) ^ 5) ∧
      ((15631 : ZMod 16170) * (15631 : ZMod 16170) = (15631 : ZMod 16170) ∧
        ∀ z : ZMod 16170,
          (15631 : ZMod 16170) * z = z ↔ (((11 : ℤ) ^ 2 : ℤ) : ZMod 16170) * z = z)) ∧
    ((∀ k : ℕ, HasFixIdem 25410 ((11 : ℤ) ^ (2 * k + 1))) ∧
      ((11011 : ZMod 25410) * (11011 : ZMod 25410) = (11011 : ZMod 25410) ∧
        ∀ z : ZMod 25410,
          (11011 : ZMod 25410) * z = z ↔ (((11 : ℤ) ^ 2 : ℤ) : ZMod 25410) * z = z)) ∧
    ((∀ k : ℕ, ¬ HasFixIdem 120 ((11 : ℤ) ^ (2 * k + 1))) ∧
      ((1 : ZMod 120) * (1 : ZMod 120) = (1 : ZMod 120) ∧
        ∀ z : ZMod 120,
          (1 : ZMod 120) * z = z ↔ (((11 : ℤ) ^ 2 : ℤ) : ZMod 120) * z = z)) ∧
    (∀ p : ℕ, p.Prime → (isAlways11 p ↔ p = 2 ∨ p = 5)) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ S →
      (S.filter isAlways11).card = 2 ∧ 3 ≤ (S.filter isNever11).card) ∧
    (firstPrimes 5).prod id = 2310 ∧
    (∀ {n : ℕ}, 1 ≤ n →
      (((firstPrimes n).filter isAlways11).card = ((firstPrimes n).filter isNever11).card ∧
        1 ≤ ((firstPrimes n).filter isPeriodic11).card ↔ n = 5)) ∧
    (let P5 : Finset ℕ := {2, 3, 5, 7, 11};
      (P5.filter (isAlways 11)).card = 2 ∧ (P5.filter (isPeriodic 11)).card = 1 ∧
        (P5.filter (isNever 11)).card = 2 ∧
      (P5.filter (isAlways 15)).card = 2 ∧ (P5.filter (isPeriodic 15)).card = 1 ∧
        (P5.filter (isNever 15)).card = 2 ∧
      (P5.filter (isAlways 23)).card = 2 ∧ (P5.filter (isPeriodic 23)).card = 1 ∧
        (P5.filter (isNever 23)).card = 2 ∧
      (∀ b ∈ ({11, 15, 23} : Finset ℕ), hasPartition2310_11 b ↔ b = 11) ∧
      (∀ b ∈ ({11, 15, 23} : Finset ℕ), 11 ≤ b)) := by
  have hbc := base_comparison_2310
  exact ⟨fun hN a => has_fix_idem_iff_prime_powers hN a,
         fun he₁ h₁ he₂ h₂ => fix_idem_unique he₁ h₁ he₂ h₂,
         fun hsq a => has_fix_idem_of_squarefree hsq a,
         eval_4620_odd_fail_even_succeed,
         eval_6930_odd_succeed_sq_fail,
         eval_11550_heal_at_five,
         eval_16170_cube_fail_others_succeed,
         eval_25410_all_succeed,
         eval_120_odd_fail_sq_identity,
         always_fixed_eq_two_five,
         classification_counts_and_universal_bound.2.2.2.2.2,
         (primorial_balanced_iff_eq_five (n := 5) (by norm_num)).1,
         fun hn => (primorial_balanced_iff_eq_five hn).2,
         ⟨hbc.1.2.1, hbc.1.2.2.1, hbc.1.2.2.2,
          hbc.2.1.2.1, hbc.2.1.2.2.1, hbc.2.1.2.2.2,
          hbc.2.2.1.2.1, hbc.2.2.1.2.2.1, hbc.2.2.1.2.2.2,
          hbc.2.2.2.1, hbc.2.2.2.2⟩⟩

end UniversalRelativityCert.Arithmetic.UniversalIdempotentAnd2310Uniqueness
