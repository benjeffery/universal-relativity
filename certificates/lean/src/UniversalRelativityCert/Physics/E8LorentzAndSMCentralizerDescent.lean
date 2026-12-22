import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import UniversalRelativityCert.Meta.Epistemic

set_option autoImplicit false

/-!
# Explicit 240-Root `E₈` Torus Survival Census, `so(1, 3)` Lorentz Algebra & Real-Form Signature Ledger

**Proved:** Unconditional (`𝒱 = ∅`) Lean 4 formalisation of the discrete root-system,
centraliser-invariance, canonical `so(1, 3)` Lorentz algebra, and `so(p, q)` real-form
signature ledger:
1. **Explicit 240-Root `E₈` Census (`2×`-Scaled `ℤ⁸` Coordinates):**
   Constructs `e8Roots : List R8` directly from `7` integer `D₈` chunks (`112` roots with two
   `±2` entries and six `0`s) and `4` spinor chunks (`128` roots with all entries `±1` and an
   even number of `-1`s). Proves `e8Roots.length = 240`, `e8Roots.Nodup` (via explicit index
   recovery, zero quadratic pair checks), closure under negation, and that every root satisfies
   `ip4 α α = 8` (i.e. `ipE8 α α = 2`), `4 ∣ sum8 α`, and `Even (sum8 α)`.
2. **Exact Torus Survival Census, `D₄` 24-Cell & `SU(3)_c` / `Q_em` / `B - L` Invariance:**
   Uses the exact `2×`-scaled coordinates of the nested torus basis `(vDiag, v5, v1, v0)`,
   simple colour roots `(c1, c2)`, `BmL3 = 3 • BmL` (with `BmL = (2/5)•(YB - 3•YD)`), and
   `Qem3 = (3 • (rA + rC) + BmL3) / 2`.
   Proves exact mutual orthogonality `ip4 v_a v_b = if a = b then 16 else 0` and exact survival
   counts across all `240` roots:
   - `r = 0`: `240` (`eq0` and `mod 3`),
   - `r = 1` (`vDiag`): `84` (`84`),
   - `r = 2` (`vDiag, v5`): `60` (`60`),
   - `r = 3` (`vDiag, v5, v1`): `40` (`40`),
   - `r = 4` (`vDiag, v5, v1, v0`): `24` (`24`),
   with pointwise equality of `survivesMod3 r` and `survivesEq0 r` on every root. Proves the
   `24` surviving roots at `r = 4` are duplicate-free, negation-closed, and have the exact
   `24`-cell (`D₄`) inner-product histogram `(1 at +8, 1 at -8, 8 at +4, 8 at -4, 6 at 0)` at
   every vertex. Proves all `6` `SU(3)_c` roots lie in `e8Roots` and `d4Roots`, are orthogonal
   to all four torus vectors, and are fixed pointwise by `W_col 0, 1, 2`; proves `Qem3` and
   `BmL3` are orthogonal to all four torus vectors, fixed pointwise by `W_col 0, 1, 2`, have
   `ip4 = 48` (`ipE8 = 4/3`), and annihilate all `6` `SU(3)_c` roots.
3. **Canonical `so(1, 3)` Lorentz Algebra & `6 × 6` Adjoint Killing Matrix:**
   Defines the explicit `4 × 4` integer matrices `lorMat : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ`
   for `(J₁, J₂, J₃, K₁, K₂, K₃)` preserving `η = diag(-1, 1, 1, 1)`, verifies all `36`
   commutator relations `[J_i, J_j] = ε_{ijk} J_k`, `[J_i, K_j] = ε_{ijk} K_k`,
   `[K_i, K_j] = -ε_{ijk} J_k`, computes the exact `6 × 6` adjoint Killing matrix
   `K13 = diag(-4, -4, -4, 4, 4, 4)` (`det = -4096 < 0`, inertia `(+3, -3)`, and
   `K13 a b = 2 * trace (lorMat a * lorMat b)`), and contrasts it with the compact `so(4)`
   boost-sign negative control (`K04 = diag(-4,-4,-4,-4,-4,-4)`, `det = +4096 > 0`).
4. **Exact `E₈(-24)_A` vs. `E₈(-248)` / `E₈(+8)` Real-Form Signature Ledger:**
   Proves `soPos p q + soNeg p q = soDim p q` for all `p, q : ℕ` and certifies the exact
   dimension/inertia compatibility ledger across `r = 0..4`, `G₃ ∩ τ(G₃)`, compact
   `E₈(-248)` / `E₈(+8)_cc`, and split `E₈(+8)_split`. The full `248`-dimensional `E₈`
   Chevalley Lie bracket and its real-form Killing-inertia computations lie outside the
   scope of this Lean certificate; here the kernel verifies the discrete `240`-root lattice,
   reflection actions, defining and adjoint `so(1, 3)` vs. `so(4)` matrices, and the
   `so(p, q)` signature arithmetic.

**Intuition:** Among all real forms of `E₈` compatible with the four-torus ladder, only
`E₈(-24)_A = E₈(-24)_C` at `r = 0` simultaneously retains a compact `su(3)_c` (`(0, -8)`),
invariant `Q_em` and `B - L`, and a commuting non-compact Lorentz factor `so(1, 3)` (`(+3, -3)`)
inside `[Z_{A,Q,BL}]`, while the nested torus constraints prune the `240` roots cleanly down
to the `24`-cell `D₄`.
-/

namespace UniversalRelativityCert.Physics.E8LorentzAndSMCentralizerDescent

open scoped BigOperators Matrix

/-!
## Section 1: `R8` Arithmetic & Explicit 240-Root `E₈` Census
-/

/--
Compact `8`-coordinate integer record for fast kernel-decidable `2×`-scaled `E₈` geometry.
-/
@[ext]
structure R8 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int
  deriving DecidableEq, Repr

def ip4 (u v : R8) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 +
  u.x4 * v.x4 + u.x5 * v.x5 + u.x6 * v.x6 + u.x7 * v.x7

def sum8 (u : R8) : Int :=
  u.x0 + u.x1 + u.x2 + u.x3 + u.x4 + u.x5 + u.x6 + u.x7

def neg8 (u : R8) : R8 :=
  ⟨-u.x0, -u.x1, -u.x2, -u.x3, -u.x4, -u.x5, -u.x6, -u.x7⟩

def add8 (u v : R8) : R8 :=
  ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3,
   u.x4 + v.x4, u.x5 + v.x5, u.x6 + v.x6, u.x7 + v.x7⟩

def sub8 (u v : R8) : R8 := add8 u (neg8 v)

def smul8 (c : Int) (u : R8) : R8 :=
  ⟨c * u.x0, c * u.x1, c * u.x2, c * u.x3, c * u.x4, c * u.x5, c * u.x6, c * u.x7⟩

def get8 (u : R8) : Nat → Int
  | 0 => u.x0 | 1 => u.x1 | 2 => u.x2 | 3 => u.x3
  | 4 => u.x4 | 5 => u.x5 | 6 => u.x6 | 7 => u.x7
  | _ => 0

/--
Exact Weyl reflection along a `2×`-scaled `E₈` root `r` (`ip4 r r = 8`).
-/
def refl8 (r v : R8) : R8 := sub8 v (smul8 (ip4 r v / 4) r)

/--
Exact double reflection along an orthogonal `E₈` root pair `(x, y)`.
-/
def pairRefl8 (p : R8 × R8) (v : R8) : R8 := refl8 p.2 (refl8 p.1 v)

private def coordAt (i x y : Nat) (sx sy : Int) : Int :=
  if i = x then sx else if i = y then sy else 0

private def mkD8 (i j : Nat) (si sj : Int) : R8 :=
  ⟨coordAt 0 i j si sj, coordAt 1 i j si sj, coordAt 2 i j si sj, coordAt 3 i j si sj,
   coordAt 4 i j si sj, coordAt 5 i j si sj, coordAt 6 i j si sj, coordAt 7 i j si sj⟩

private def signBit (mask i : Nat) : Int :=
  if (mask / 2 ^ i) % 2 = 1 then -1 else 1

private def mkHalf (mask : Nat) : R8 :=
  ⟨signBit mask 0, signBit mask 1, signBit mask 2, signBit mask 3,
   signBit mask 4, signBit mask 5, signBit mask 6, signBit mask 7⟩

private def negCount (mask : Nat) : Nat :=
  (mask % 2) + ((mask / 2) % 2) + ((mask / 4) % 2) + ((mask / 8) % 2) +
  ((mask / 16) % 2) + ((mask / 32) % 2) + ((mask / 64) % 2) + ((mask / 128) % 2)

private def d8Chunk (i : Nat) : List R8 :=
  (List.range 8).flatMap fun j =>
    if i < j then
      [mkD8 i j (-2) (-2), mkD8 i j (-2) 2, mkD8 i j 2 (-2), mkD8 i j 2 2]
    else []

private def halfChunk (b : Nat) : List R8 :=
  ((List.range 64).map (fun k => b * 64 + k) |>.filter fun m => negCount m % 2 = 0).map mkHalf

/--
The `112` integer `D₈` roots of `E₈` in `2×`-scaled coordinates.
-/
def d8Roots : List R8 :=
  d8Chunk 0 ++ d8Chunk 1 ++ d8Chunk 2 ++ d8Chunk 3 ++ d8Chunk 4 ++ d8Chunk 5 ++ d8Chunk 6

/--
The `128` half-integer spinor roots of `E₈` in `2×`-scaled coordinates.
-/
def halfRoots : List R8 :=
  halfChunk 0 ++ halfChunk 1 ++ halfChunk 2 ++ halfChunk 3

/--
All `240` roots of `E₈` in `2×`-scaled `ℤ⁸` coordinates.
-/
def e8Roots : List R8 := d8Roots ++ halfRoots

private def decodeHalf (u : R8) : Nat :=
  (if u.x0 = -1 then 1 else 0) + (if u.x1 = -1 then 2 else 0) +
  (if u.x2 = -1 then 4 else 0) + (if u.x3 = -1 then 8 else 0) +
  (if u.x4 = -1 then 16 else 0) + (if u.x5 = -1 then 32 else 0) +
  (if u.x6 = -1 then 64 else 0) + (if u.x7 = -1 then 128 else 0)

private lemma decodeHalf_mkHalf {m : Nat} (hm : m < 256) : decodeHalf (mkHalf m) = m := by
  have hb : ∀ i : Nat, (if signBit m i = -1 then 2 ^ i else 0) = ((m / 2 ^ i) % 2) * 2 ^ i := by
    intro i; unfold signBit
    by_cases h : (m / 2 ^ i) % 2 = 1
    · simp [h]
    · simp [h]; omega
  unfold decodeHalf mkHalf; dsimp only
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]; omega

private lemma d8Chunk_nodup_and_first (i : Nat) (hi : i < 7) :
    (d8Chunk i).Nodup ∧ (d8Chunk i).all (fun u => u.x0 % 2 == 0) = true := by
  have hlen : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hlen with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

private lemma d8_chunk_disj :
    ∀ a b : Fin 7, a < b → ∀ x ∈ d8Chunk a.val, ∀ y ∈ d8Chunk b.val, x ≠ y := by
  intro a b hab x hx y hy hxy
  subst hxy
  have ha : get8 x a.val ≠ 0 := by
    fin_cases a
    · exact by have := List.all_eq_true.mp (by decide : (d8Chunk 0).all (fun u => get8 u 0 != 0) = true) x hx; simpa using this
    · exact by have := List.all_eq_true.mp (by decide : (d8Chunk 1).all (fun u => get8 u 1 != 0) = true) x hx; simpa using this
    · exact by have := List.all_eq_true.mp (by decide : (d8Chunk 2).all (fun u => get8 u 2 != 0) = true) x hx; simpa using this
    · exact by have := List.all_eq_true.mp (by decide : (d8Chunk 3).all (fun u => get8 u 3 != 0) = true) x hx; simpa using this
    · exact by have := List.all_eq_true.mp (by decide : (d8Chunk 4).all (fun u => get8 u 4 != 0) = true) x hx; simpa using this
    · exact by have := List.all_eq_true.mp (by decide : (d8Chunk 5).all (fun u => get8 u 5 != 0) = true) x hx; simpa using this
    · exact by have := List.all_eq_true.mp (by decide : (d8Chunk 6).all (fun u => get8 u 6 != 0) = true) x hx; simpa using this
  have h0 : get8 x a.val = 0 := by
    have hall : ∀ (k : Nat) (h : k < 7), (d8Chunk k).all (fun u => decide (∀ t : Fin 7, t.val < k → get8 u t.val = 0)) = true := by
      intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hx' := List.all_eq_true.mp (hall b.val b.isLt) x hy
    exact (of_decide_eq_true hx') a hab
  exact ha h0

private lemma d8_nodup : d8Roots.Nodup := by
  have hd := d8_chunk_disj
  have hn : ∀ k : Fin 7, (d8Chunk k.val).Nodup := fun k => (d8Chunk_nodup_and_first k.val k.isLt).1
  unfold d8Roots
  simp only [List.nodup_append, List.mem_append]
  refine ⟨⟨⟨⟨⟨⟨hn 0, hn 1, fun x h0 y h1 => hd 0 1 (by decide) x h0 y h1⟩,
    hn 2, fun x h y hy => by
      rcases h with h | h
      · exact hd 0 2 (by decide) x h y hy
      · exact hd 1 2 (by decide) x h y hy⟩,
    hn 3, fun x h y hy => by
      rcases h with (h | h) | h
      · exact hd 0 3 (by decide) x h y hy
      · exact hd 1 3 (by decide) x h y hy
      · exact hd 2 3 (by decide) x h y hy⟩,
    hn 4, fun x h y hy => by
      rcases h with ((h | h) | h) | h
      · exact hd 0 4 (by decide) x h y hy
      · exact hd 1 4 (by decide) x h y hy
      · exact hd 2 4 (by decide) x h y hy
      · exact hd 3 4 (by decide) x h y hy⟩,
    hn 5, fun x h y hy => by
      rcases h with (((h | h) | h) | h) | h
      · exact hd 0 5 (by decide) x h y hy
      · exact hd 1 5 (by decide) x h y hy
      · exact hd 2 5 (by decide) x h y hy
      · exact hd 3 5 (by decide) x h y hy
      · exact hd 4 5 (by decide) x h y hy⟩,
    hn 6, fun x h y hy => by
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hd 0 6 (by decide) x h y hy
      · exact hd 1 6 (by decide) x h y hy
      · exact hd 2 6 (by decide) x h y hy
      · exact hd 3 6 (by decide) x h y hy
      · exact hd 4 6 (by decide) x h y hy
      · exact hd 5 6 (by decide) x h y hy⟩

private lemma halfChunk_nodup_and_range (b : Nat) (hb : b < 4) :
    (halfChunk b).Nodup ∧ ∀ u ∈ halfChunk b, b * 64 ≤ decodeHalf u ∧ decodeHalf u < (b + 1) * 64 := by
  have hidx : (((List.range 64).map (fun k => b * 64 + k)).filter fun m => negCount m % 2 = 0).Nodup :=
    (List.nodup_range.map (fun _ _ h => by omega)).filter _
  refine ⟨hidx.map_on ?_, ?_⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    have hm₁' : m₁ < 256 := by
      have hm := List.mem_of_mem_filter hm₁
      rcases List.mem_map.mp hm with ⟨k, hk, rfl⟩
      have := List.mem_range.mp hk; omega
    have hm₂' : m₂ < 256 := by
      have hm := List.mem_of_mem_filter hm₂
      rcases List.mem_map.mp hm with ⟨k, hk, rfl⟩
      have := List.mem_range.mp hk; omega
    have := congrArg decodeHalf heq
    rwa [decodeHalf_mkHalf hm₁', decodeHalf_mkHalf hm₂'] at this
  · intro u hu
    rcases List.mem_map.mp hu with ⟨m, hm, rfl⟩
    rcases List.mem_map.mp (List.mem_of_mem_filter hm) with ⟨k, hk, rfl⟩
    have hk' := List.mem_range.mp hk
    rw [decodeHalf_mkHalf (by omega)]; omega

private lemma half_nodup : halfRoots.Nodup := by
  have hd : ∀ a b : Nat, a < b → a < 4 → b < 4 →
      ∀ x ∈ halfChunk a, ∀ y ∈ halfChunk b, x ≠ y := by
    intro a b hab ha hb x hx y hy hxy
    subst hxy
    have hxa := (halfChunk_nodup_and_range a ha).2 x hx
    have hxb := (halfChunk_nodup_and_range b hb).2 x hy
    omega
  have hn : ∀ b : Nat, b < 4 → (halfChunk b).Nodup := fun b hb => (halfChunk_nodup_and_range b hb).1
  unfold halfRoots
  simp only [List.nodup_append, List.mem_append]
  refine ⟨⟨⟨hn 0 (by omega), hn 1 (by omega), fun x h0 y h1 => hd 0 1 (by omega) (by omega) (by omega) x h0 y h1⟩,
    hn 2 (by omega), fun x h y h2 => ?_⟩,
    hn 3 (by omega), fun x h y h3 => ?_⟩
  · rcases h with h0 | h1
    · exact hd 0 2 (by omega) (by omega) (by omega) x h0 y h2
    · exact hd 1 2 (by omega) (by omega) (by omega) x h1 y h2
  · rcases h with (h0 | h1) | h2
    · exact hd 0 3 (by omega) (by omega) (by omega) x h0 y h3
    · exact hd 1 3 (by omega) (by omega) (by omega) x h1 y h3
    · exact hd 2 3 (by omega) (by omega) (by omega) x h2 y h3

private lemma e8_all_of_chunks (p : R8 → Bool)
    (hd : ∀ i : Fin 7, (d8Chunk i.val).all p = true)
    (hh : ∀ b : Fin 4, (halfChunk b.val).all p = true) :
    e8Roots.all p = true := by
  simp only [e8Roots, d8Roots, halfRoots, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hd 0, hd 1⟩, hd 2⟩, hd 3⟩, hd 4⟩, hd 5⟩, hd 6⟩,
    ⟨⟨⟨hh 0, hh 1⟩, hh 2⟩, hh 3⟩⟩

private lemma e8_countP_eq (p : R8 → Bool) :
    e8Roots.countP p =
      (d8Chunk 0).countP p + (d8Chunk 1).countP p + (d8Chunk 2).countP p +
      (d8Chunk 3).countP p + (d8Chunk 4).countP p + (d8Chunk 5).countP p +
      (d8Chunk 6).countP p +
      (halfChunk 0).countP p + (halfChunk 1).countP p +
      (halfChunk 2).countP p + (halfChunk 3).countP p := by
  simp only [e8Roots, d8Roots, halfRoots, List.countP_append]; omega

private lemma e8_length_eq :
    d8Roots.length = 112 ∧ halfRoots.length = 128 ∧ e8Roots.length = 240 := by
  have hd : (d8Chunk 0).length = 28 ∧ (d8Chunk 1).length = 24 ∧ (d8Chunk 2).length = 20 ∧
      (d8Chunk 3).length = 16 ∧ (d8Chunk 4).length = 12 ∧ (d8Chunk 5).length = 8 ∧
      (d8Chunk 6).length = 4 := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hh : (halfChunk 0).length = 32 ∧ (halfChunk 1).length = 32 ∧
      (halfChunk 2).length = 32 ∧ (halfChunk 3).length = 32 := by
    refine ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [d8Roots, List.length_append]; omega
  · simp only [halfRoots, List.length_append]; omega
  · simp only [e8Roots, d8Roots, halfRoots, List.length_append]; omega

private lemma d8_mem_iff (u : R8) :
    u ∈ d8Roots ↔
      u ∈ d8Chunk 0 ∨ u ∈ d8Chunk 1 ∨ u ∈ d8Chunk 2 ∨ u ∈ d8Chunk 3 ∨
      u ∈ d8Chunk 4 ∨ u ∈ d8Chunk 5 ∨ u ∈ d8Chunk 6 := by
  simp [d8Roots]

private lemma half_mem_iff (u : R8) :
    u ∈ halfRoots ↔
      u ∈ halfChunk 0 ∨ u ∈ halfChunk 1 ∨ u ∈ halfChunk 2 ∨ u ∈ halfChunk 3 := by
  simp [halfRoots]

private lemma mem_e8Roots_dec (u : R8) :
    (u ∈ e8Roots) ↔
      (u ∈ d8Chunk 0 ∨ u ∈ d8Chunk 1 ∨ u ∈ d8Chunk 2 ∨ u ∈ d8Chunk 3 ∨
       u ∈ d8Chunk 4 ∨ u ∈ d8Chunk 5 ∨ u ∈ d8Chunk 6 ∨
       u ∈ halfChunk 0 ∨ u ∈ halfChunk 1 ∨ u ∈ halfChunk 2 ∨ u ∈ halfChunk 3) := by
  simp only [e8Roots, List.mem_append, d8_mem_iff, half_mem_iff, or_assoc]

private def inE8Bool (u : R8) : Bool :=
  (d8Chunk 0).contains u || (d8Chunk 1).contains u || (d8Chunk 2).contains u ||
  (d8Chunk 3).contains u || (d8Chunk 4).contains u || (d8Chunk 5).contains u ||
  (d8Chunk 6).contains u ||
  (halfChunk 0).contains u || (halfChunk 1).contains u ||
  (halfChunk 2).contains u || (halfChunk 3).contains u

private lemma inE8Bool_iff (u : R8) : inE8Bool u = true ↔ u ∈ e8Roots := by
  simp only [inE8Bool, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, mem_e8Roots_dec,
    or_assoc]

/--
**Proved:** The explicit `2×`-scaled `E₈` root list `e8Roots = d8Roots ++ halfRoots` satisfies
`d8Roots.length = 112`, `halfRoots.length = 128`, `e8Roots.length = 240`, `e8Roots.Nodup`,
closure under negation, and for every `α ∈ e8Roots`, `ip4 α α = 8`, `4 ∣ sum8 α`, and
`Even (sum8 α)`.

**Intuition:** Exhibits all `240` roots of `E₈` directly inside Lean's kernel (`112` integer
`D₈` roots plus `128` even-sign half-integer spinor roots) without external certificates.
-/
@[unconditional]
theorem e8_roots_240_valid :
    d8Roots.length = 112 ∧
    halfRoots.length = 128 ∧
    e8Roots.length = 240 ∧
    e8Roots.Nodup ∧
    (∀ α ∈ e8Roots, ip4 α α = 8 ∧ 4 ∣ sum8 α ∧ Even (sum8 α)) ∧
    (∀ α ∈ e8Roots, neg8 α ∈ e8Roots) := by
  have hlen := e8_length_eq
  have hdeven : d8Roots.all (fun u => u.x0 % 2 == 0) = true := by
    simp only [d8Roots, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨(d8Chunk_nodup_and_first 0 (by omega)).2, (d8Chunk_nodup_and_first 1 (by omega)).2⟩,
      (d8Chunk_nodup_and_first 2 (by omega)).2⟩, (d8Chunk_nodup_and_first 3 (by omega)).2⟩,
      (d8Chunk_nodup_and_first 4 (by omega)).2⟩, (d8Chunk_nodup_and_first 5 (by omega)).2⟩,
      (d8Chunk_nodup_and_first 6 (by omega)).2⟩
  have hhodd : halfRoots.all (fun u => u.x0 == 1 || u.x0 == -1) = true := by
    simp only [halfRoots, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩
  have hdisj : ∀ x ∈ d8Roots, ∀ y ∈ halfRoots, x ≠ y := by
    intro x hx y hy hxy; subst hxy
    have he := List.all_eq_true.mp hdeven x hx
    have ho := List.all_eq_true.mp hhodd x hy
    simp only [beq_iff_eq, Bool.or_eq_true] at he ho; omega
  have hnd : e8Roots.Nodup := List.nodup_append.mpr ⟨d8_nodup, half_nodup, hdisj⟩
  have hnorm : e8Roots.all (fun u => ip4 u u == 8) = true :=
    e8_all_of_chunks _ (fun i => by fin_cases i <;> decide) (fun b => by fin_cases b <;> decide)
  have hsum4 : e8Roots.all (fun u => sum8 u % 4 == 0) = true :=
    e8_all_of_chunks _ (fun i => by fin_cases i <;> decide) (fun b => by fin_cases b <;> decide)
  have hneg_d : ∀ i : Fin 7, (d8Chunk i.val).all (fun u => (d8Chunk i.val).contains (neg8 u)) = true :=
    fun i => by fin_cases i <;> decide
  have hneg_h : ∀ b : Fin 4, (halfChunk b.val).all (fun u => (halfChunk (3 - b.val)).contains (neg8 u)) = true :=
    fun b => by fin_cases b <;> decide
  have hneg : ∀ α ∈ e8Roots, neg8 α ∈ e8Roots := by
    intro α hα; rw [mem_e8Roots_dec] at hα ⊢
    rcases hα with h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (by simpa [List.contains_eq_mem] using List.all_eq_true.mp (hneg_d 0) α h)
    · exact Or.inr (Or.inl (by simpa [List.contains_eq_mem] using List.all_eq_true.mp (hneg_d 1) α h))
    · exact Or.inr (Or.inr (Or.inl (by simpa [List.contains_eq_mem] using List.all_eq_true.mp (hneg_d 2) α h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [List.contains_eq_mem] using List.all_eq_true.mp (hneg_d 3) α h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [List.contains_eq_mem] using List.all_eq_true.mp (hneg_d 4) α h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [List.contains_eq_mem] using List.all_eq_true.mp (hneg_d 5) α h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [List.contains_eq_mem] using List.all_eq_true.mp (hneg_d 6) α h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa [List.contains_eq_mem] using List.all_eq_true.mp (hneg_h 0) α h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [List.contains_eq_mem] using List.all_eq_true.mp (hneg_h 1) α h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [List.contains_eq_mem] using List.all_eq_true.mp (hneg_h 2) α h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [List.contains_eq_mem] using List.all_eq_true.mp (hneg_h 3) α h))))))))
  refine ⟨hlen.1, hlen.2.1, hlen.2.2, hnd, ?_, hneg⟩
  intro α hα
  have hn : ip4 α α = 8 := by simpa using List.all_eq_true.mp hnorm α hα
  have hs : sum8 α % 4 = 0 := by simpa using List.all_eq_true.mp hsum4 α hα
  have hd4 : 4 ∣ sum8 α := Int.dvd_of_emod_eq_zero hs
  refine ⟨hn, hd4, ?_⟩
  obtain ⟨k, hk⟩ := hd4
  exact ⟨2 * k, by omega⟩

/--
**Proved:** Negative controls: the short vector `(2, 0, 0, 0, 0, 0, 0, 0)` has `ip4 = 4 ≠ 8`
and lies outside `e8Roots`, and the odd-sign half-integer vector `(-1, 1, 1, 1, 1, 1, 1, 1)`
has `sum8 = 6` (`¬ 4 ∣ 6`) and lies outside `e8Roots`.

**Intuition:** Confirms the norm-`8` and mod-`4` sum conditions cleanly reject non-roots.
-/
@[unconditional]
theorem e8_nonroot_negative_controls :
    let shortVec : R8 := ⟨2, 0, 0, 0, 0, 0, 0, 0⟩
    let oddSignVec : R8 := ⟨-1, 1, 1, 1, 1, 1, 1, 1⟩
    ip4 shortVec shortVec = 4 ∧ shortVec ∉ e8Roots ∧
    ip4 oddSignVec oddSignVec = 8 ∧ ¬ (4 ∣ sum8 oddSignVec) ∧ oddSignVec ∉ e8Roots := by
  dsimp only
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · intro h; have := (inE8Bool_iff ⟨2, 0, 0, 0, 0, 0, 0, 0⟩).mpr h; revert this; decide
  · rintro ⟨k, hk⟩
    have h6 : sum8 ⟨-1, 1, 1, 1, 1, 1, 1, 1⟩ = 6 := by decide
    omega
  · intro h; have := (inE8Bool_iff ⟨-1, 1, 1, 1, 1, 1, 1, 1⟩).mpr h; revert this; decide

/-!
## Section 2: Exact 240-Root Torus Survival Census, `D₄` 24-Cell & `SU(3)_c` / `Q_em` / `B - L`
-/

/--
Marker root `rA = ![-1, 1, -1, -1, -1, -1, -1, 1]` in `2×`-scaled `R8`.
-/
def rA : R8 := ⟨-1, 1, -1, -1, -1, -1, -1, 1⟩

/--
Marker root `rC = ![0, 0, 0, -2, 0, 0, 2, 0]` in `2×`-scaled `R8`.
-/
def rC : R8 := ⟨0, 0, 0, -2, 0, 0, 2, 0⟩

/--
The three colour-preserving exchange root pairs `col3` (`W₀, W₁, W₅`) in `2×`-scaled `R8`.
-/
def colPair : Fin 3 → R8 × R8
  | 0 => (⟨-2, 0, 0, 0, 0, 0, -2, 0⟩, ⟨1, 1, -1, 1, -1, -1, -1, 1⟩)
  | 1 => (⟨-1, -1, -1, 1, -1, -1, -1, 1⟩, ⟨0, 2, 0, 0, 0, 0, -2, 0⟩)
  | 2 => (⟨-1, 1, 1, 1, -1, -1, -1, 1⟩, ⟨0, 0, -2, 0, 0, 0, -2, 0⟩)

/--
Exact `W_col k` double reflection on `2×`-scaled `R8`.
-/
def Wcol (k : Fin 3) (v : R8) : R8 := pairRefl8 (colPair k) v

/--
Four orthogonal `Ω`-negated torus directions `(vDiag, v5, v1, v0)` in `2×`-scaled `R8`.
-/
def vDiag : R8 := sub8 rA rC
def v0 : R8 := sub8 (colPair 0).1 (colPair 0).2
def v1 : R8 := sub8 (colPair 1).1 (colPair 1).2
def v5 : R8 := sub8 (colPair 2).1 (colPair 2).2

def vOrd : Fin 4 → R8
  | 0 => vDiag | 1 => v5 | 2 => v1 | 3 => v0

/--
Simple roots `c1 = B0 + B1` and `c2 = B2` of `SU(3)_c` and all `6` colour roots in `R8`.
-/
def c1 : R8 := ⟨0, 0, 0, 0, 0, -2, 0, -2⟩
def c2 : R8 := ⟨0, 0, 0, 0, -2, 2, 0, 0⟩
def colourRoots6 : List R8 :=
  [c1, c2, add8 c1 c2, neg8 c1, neg8 c2, neg8 (add8 c1 c2)]

/--
`3 • BmL` (`2×`-scaled `R8`), corresponding to `BmL = (2/5)•(YB - 3•YD)`.
-/
def BmL3 : R8 := ⟨-3, 3, -3, 3, 1, 1, 3, -1⟩

/--
`3 • Q_em` (`2×`-scaled `R8`), satisfying `2 • Qem3 = 3 • (rA + rC) + BmL3`.
-/
def Qem3 : R8 := ⟨-3, 3, -3, -3, -1, -1, 3, 1⟩

/--
Survival predicate `ip4 α v = 0` for the first `r` vectors of `(vDiag, v5, v1, v0)`.
-/
def survivesEq0 (r : Nat) (α : R8) : Bool :=
  (List.range r).all fun k =>
    match k with
    | 0 => ip4 α vDiag == 0
    | 1 => ip4 α v5 == 0
    | 2 => ip4 α v1 == 0
    | 3 => ip4 α v0 == 0
    | _ => true

/--
Survival predicate `⟨α, v⟩ ≡ 0 (mod 3)`, i.e. `ip4 α v % 12 = 0` (since `ip4 = 4 * ipE8`).
-/
def survivesMod3 (r : Nat) (α : R8) : Bool :=
  (List.range r).all fun k =>
    match k with
    | 0 => ip4 α vDiag % 12 == 0
    | 1 => ip4 α v5 % 12 == 0
    | 2 => ip4 α v1 % 12 == 0
    | 3 => ip4 α v0 % 12 == 0
    | _ => true

/--
The `24` surviving roots at level `r = 4` (the `24`-cell `D₄`).
-/
def d4Roots : List R8 := e8Roots.filter (survivesEq0 4)

/--
**Proved:** Across all `240` `E₈` roots, the nested torus directions `(vDiag, v5, v1, v0)`
are mutually orthogonal (`ip4 v_a v_b = if a = b then 16 else 0`), and the survival counts for
`eq0` (`⟨α, v⟩ = 0`) and `mod 3` (`⟨α, v⟩ ≡ 0 mod 3`, i.e. `12 ∣ ip4 α v`) are identically
`(240, 84, 60, 40, 24)` for `r = 0, 1, 2, 3, 4`, with pointwise equality on every root.

**Intuition:** Shows that the `mod 3` phase-invariance filter along the nested Galois ladder
never admits any spurious `±3`-charged root: surviving mod `3` is identically orthogonality,
stepping down `240 → 84 → 60 → 40 → 24`.
-/
@[unconditional]
theorem e8_root_torus_survival_census :
    (∀ a b : Fin 4, ip4 (vOrd a) (vOrd b) = if a = b then 16 else 0) ∧
    (e8Roots.countP (survivesEq0 0) = 240 ∧ e8Roots.countP (survivesMod3 0) = 240) ∧
    (e8Roots.countP (survivesEq0 1) = 84 ∧ e8Roots.countP (survivesMod3 1) = 84) ∧
    (e8Roots.countP (survivesEq0 2) = 60 ∧ e8Roots.countP (survivesMod3 2) = 60) ∧
    (e8Roots.countP (survivesEq0 3) = 40 ∧ e8Roots.countP (survivesMod3 3) = 40) ∧
    (e8Roots.countP (survivesEq0 4) = 24 ∧ e8Roots.countP (survivesMod3 4) = 24) ∧
    (∀ r ∈ [0, 1, 2, 3, 4], ∀ α ∈ e8Roots, survivesMod3 r α = survivesEq0 r α) := by
  have hcnt : ∀ (r : Nat) (n : Nat),
      (d8Chunk 0).countP (survivesEq0 r) + (d8Chunk 1).countP (survivesEq0 r) +
      (d8Chunk 2).countP (survivesEq0 r) + (d8Chunk 3).countP (survivesEq0 r) +
      (d8Chunk 4).countP (survivesEq0 r) + (d8Chunk 5).countP (survivesEq0 r) +
      (d8Chunk 6).countP (survivesEq0 r) +
      (halfChunk 0).countP (survivesEq0 r) + (halfChunk 1).countP (survivesEq0 r) +
      (halfChunk 2).countP (survivesEq0 r) + (halfChunk 3).countP (survivesEq0 r) = n →
      e8Roots.countP (survivesEq0 r) = n := fun r n h => by rw [e8_countP_eq]; exact h
  have heq : ∀ r ∈ [0, 1, 2, 3, 4],
      e8Roots.all (fun α => survivesMod3 r α == survivesEq0 r α) = true := by
    intro r hr
    rcases by simpa using hr with rfl | rfl | rfl | rfl | rfl <;>
      exact e8_all_of_chunks _ (fun i => by fin_cases i <;> decide) (fun b => by fin_cases b <;> decide)
  have hpt : ∀ r ∈ [0, 1, 2, 3, 4], ∀ α ∈ e8Roots, survivesMod3 r α = survivesEq0 r α := by
    intro r hr α hα
    simpa using List.all_eq_true.mp (heq r hr) α hα
  have hcm : ∀ r ∈ [0, 1, 2, 3, 4],
      e8Roots.countP (survivesMod3 r) = e8Roots.countP (survivesEq0 r) := fun r hr =>
    List.countP_congr (fun α hα => by rw [hpt r hr α hα])
  have hc0 : e8Roots.countP (survivesEq0 0) = 240 := hcnt 0 240 (by decide)
  have hc1 : e8Roots.countP (survivesEq0 1) = 84 := hcnt 1 84 (by decide)
  have hc2 : e8Roots.countP (survivesEq0 2) = 60 := hcnt 2 60 (by decide)
  have hc3 : e8Roots.countP (survivesEq0 3) = 40 := hcnt 3 40 (by decide)
  have hc4 : e8Roots.countP (survivesEq0 4) = 24 := hcnt 4 24 (by decide)
  refine ⟨?_, ⟨hc0, by rw [hcm 0 (by simp), hc0]⟩, ⟨hc1, by rw [hcm 1 (by simp), hc1]⟩,
    ⟨hc2, by rw [hcm 2 (by simp), hc2]⟩, ⟨hc3, by rw [hcm 3 (by simp), hc3]⟩,
    ⟨hc4, by rw [hcm 4 (by simp), hc4]⟩, hpt⟩
  intro a b; fin_cases a <;> fin_cases b <;> decide

private def d4Lit : List R8 :=
  [⟨0,0,0,-2,-2,0,0,0⟩, ⟨0,0,0,2,2,0,0,0⟩, ⟨0,0,0,-2,0,-2,0,0⟩,
   ⟨0,0,0,2,0,2,0,0⟩, ⟨0,0,0,-2,0,0,0,2⟩, ⟨0,0,0,2,0,0,0,-2⟩,
   ⟨0,0,0,0,-2,2,0,0⟩, ⟨0,0,0,0,2,-2,0,0⟩, ⟨0,0,0,0,-2,0,0,-2⟩,
   ⟨0,0,0,0,2,0,0,2⟩, ⟨0,0,0,0,0,-2,0,-2⟩, ⟨0,0,0,0,0,2,0,2⟩,
   ⟨-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,-1,-1,-1,1,1,1⟩, ⟨-1,1,-1,-1,1,-1,1,1⟩,
   ⟨1,-1,1,1,1,1,-1,1⟩, ⟨1,-1,1,-1,-1,1,-1,1⟩, ⟨1,-1,1,-1,1,-1,-1,1⟩,
   ⟨-1,1,-1,1,-1,1,1,-1⟩, ⟨-1,1,-1,1,1,-1,1,-1⟩, ⟨-1,1,-1,-1,-1,-1,1,-1⟩,
   ⟨1,-1,1,1,-1,1,-1,-1⟩, ⟨1,-1,1,1,1,-1,-1,-1⟩, ⟨1,-1,1,-1,-1,-1,-1,-1⟩]

private lemma d4Roots_eq_d4Lit : d4Roots = d4Lit := by
  have hd0 : (d8Chunk 0).filter (survivesEq0 4) = [] := by decide
  have hd1 : (d8Chunk 1).filter (survivesEq0 4) = [] := by decide
  have hd2 : (d8Chunk 2).filter (survivesEq0 4) = [] := by decide
  have hd3 : (d8Chunk 3).filter (survivesEq0 4) =
    [⟨0,0,0,-2,-2,0,0,0⟩, ⟨0,0,0,2,2,0,0,0⟩, ⟨0,0,0,-2,0,-2,0,0⟩,
     ⟨0,0,0,2,0,2,0,0⟩, ⟨0,0,0,-2,0,0,0,2⟩, ⟨0,0,0,2,0,0,0,-2⟩] := by decide
  have hd4 : (d8Chunk 4).filter (survivesEq0 4) =
    [⟨0,0,0,0,-2,2,0,0⟩, ⟨0,0,0,0,2,-2,0,0⟩, ⟨0,0,0,0,-2,0,0,-2⟩, ⟨0,0,0,0,2,0,0,2⟩] := by decide
  have hd5 : (d8Chunk 5).filter (survivesEq0 4) =
    [⟨0,0,0,0,0,-2,0,-2⟩, ⟨0,0,0,0,0,2,0,2⟩] := by decide
  have hd6 : (d8Chunk 6).filter (survivesEq0 4) = [] := by decide
  have hh0 : (halfChunk 0).filter (survivesEq0 4) =
    [⟨-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,-1,-1,-1,1,1,1⟩, ⟨-1,1,-1,-1,1,-1,1,1⟩] := by decide
  have hh1 : (halfChunk 1).filter (survivesEq0 4) =
    [⟨1,-1,1,1,1,1,-1,1⟩, ⟨1,-1,1,-1,-1,1,-1,1⟩, ⟨1,-1,1,-1,1,-1,-1,1⟩] := by decide
  have hh2 : (halfChunk 2).filter (survivesEq0 4) =
    [⟨-1,1,-1,1,-1,1,1,-1⟩, ⟨-1,1,-1,1,1,-1,1,-1⟩, ⟨-1,1,-1,-1,-1,-1,1,-1⟩] := by decide
  have hh3 : (halfChunk 3).filter (survivesEq0 4) =
    [⟨1,-1,1,1,-1,1,-1,-1⟩, ⟨1,-1,1,1,1,-1,-1,-1⟩, ⟨1,-1,1,-1,-1,-1,-1,-1⟩] := by decide
  simp only [d4Roots, e8Roots, d8Roots, halfRoots, List.filter_append,
    hd0, hd1, hd2, hd3, hd4, hd5, hd6, hh0, hh1, hh2, hh3]
  rfl

/--
**Proved:** The `24` surviving roots `d4Roots` at level `r = 4` are duplicate-free, closed
under negation, all satisfy `ip4 α α = 8`, and every vertex has the exact `24`-cell (`D₄`)
inner-product histogram `(1 at +8, 1 at -8, 8 at +4, 8 at -4, 6 at 0)`.

**Intuition:** Confirms the `r = 4` torus-fixed root system is exactly the `24`-cell `D₄`.
-/
@[unconditional]
theorem d4_24cell_inner_product_profile :
    d4Roots.length = 24 ∧
    d4Roots.Nodup ∧
    (∀ α ∈ d4Roots, neg8 α ∈ d4Roots) ∧
    (∀ α ∈ d4Roots,
      d4Roots.countP (fun β => ip4 α β == 8) = 1 ∧
      d4Roots.countP (fun β => ip4 α β == -8) = 1 ∧
      d4Roots.countP (fun β => ip4 α β == 4) = 8 ∧
      d4Roots.countP (fun β => ip4 α β == -4) = 8 ∧
      d4Roots.countP (fun β => ip4 α β == 0) = 6) := by
  have hlen : d4Roots.length = 24 := by
    rw [d4Roots, ← List.countP_eq_length_filter]
    exact e8_root_torus_survival_census.2.2.2.2.2.1.1
  have hnd : d4Roots.Nodup := e8_roots_240_valid.2.2.2.1.filter _
  have hneg : d4Lit.all (fun α => d4Lit.contains (neg8 α)) = true := by decide
  have hprof : d4Lit.all (fun α =>
      d4Lit.countP (fun β => ip4 α β == 8) == 1 &&
      d4Lit.countP (fun β => ip4 α β == -8) == 1 &&
      d4Lit.countP (fun β => ip4 α β == 4) == 8 &&
      d4Lit.countP (fun β => ip4 α β == -4) == 8 &&
      d4Lit.countP (fun β => ip4 α β == 0) == 6) = true := by decide
  refine ⟨hlen, hnd, ?_, ?_⟩
  · intro α hα
    rw [d4Roots_eq_d4Lit] at hα ⊢
    simpa [List.contains_eq_mem] using List.all_eq_true.mp hneg α hα
  · intro α hα
    rw [d4Roots_eq_d4Lit] at hα ⊢
    have hp := List.all_eq_true.mp hprof α hα
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩

/--
**Proved:** All `6` `SU(3)_c` roots (`±c1, ±c2, ±(c1 + c2)`) lie in `e8Roots` and `d4Roots`,
are orthogonal to all four torus directions `(vDiag, v5, v1, v0)`, and are fixed pointwise by
all three `W_col` double reflections. Both `BmL3 = 3 • BmL` and `Qem3 = 3 • Q_em` (with
`smul8 2 Qem3 = add8 (smul8 3 (add8 rA rC)) BmL3`, `ip4 = 48`) are orthogonal to all four torus
directions, fixed pointwise by all three `W_col` reflections, and annihilate all `6` `SU(3)_c`
roots. Negative control: `Qem3 + c1` breaks `SU(3)_c` neutrality (`ip4 (Qem3 + c1) c1 = 8 ≠ 0`).

**Intuition:** Certifies that the entire `SU(3)_c ⊕ u(1)_{Q_em} ⊕ u(1)_{B-L}` Cartan-and-root
scaffold survives untouched through all five levels `r = 0..4` of the torus descent.
-/
@[unconditional]
theorem su3c_Qem_BmL_invariance_and_neutrality :
    (colourRoots6.length = 6 ∧ colourRoots6.Nodup) ∧
    (∀ c ∈ colourRoots6, c ∈ e8Roots ∧ c ∈ d4Roots) ∧
    (∀ c ∈ colourRoots6, ∀ a : Fin 4, ip4 c (vOrd a) = 0) ∧
    (∀ c ∈ colourRoots6, ∀ k : Fin 3, Wcol k c = c) ∧
    (smul8 2 Qem3 = add8 (smul8 3 (add8 rA rC)) BmL3 ∧ ip4 Qem3 Qem3 = 48 ∧ ip4 BmL3 BmL3 = 48) ∧
    (∀ a : Fin 4, ip4 Qem3 (vOrd a) = 0 ∧ ip4 BmL3 (vOrd a) = 0) ∧
    (∀ k : Fin 3, Wcol k Qem3 = Qem3 ∧ Wcol k BmL3 = BmL3) ∧
    (∀ c ∈ colourRoots6, ip4 c Qem3 = 0 ∧ ip4 c BmL3 = 0) ∧
    (ip4 (add8 Qem3 c1) c1 = 8 ∧ ip4 (add8 Qem3 c1) c1 ≠ 0) := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, ?_, by decide, ?_, ?_, ?_, by decide⟩
  · have h : colourRoots6.all (fun c => inE8Bool c && survivesEq0 4 c) = true := by decide
    intro c hc
    have hh := List.all_eq_true.mp h c hc
    simp only [Bool.and_eq_true] at hh
    have hm : c ∈ e8Roots := (inE8Bool_iff c).mp hh.1
    exact ⟨hm, List.mem_filter.mpr ⟨hm, hh.2⟩⟩
  · intro c hc a
    have h : colourRoots6.all (fun x =>
        ip4 x vDiag == 0 && ip4 x v5 == 0 && ip4 x v1 == 0 && ip4 x v0 == 0) = true := by decide
    have hh := List.all_eq_true.mp h c hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    fin_cases a
    · exact hh.1.1.1
    · exact hh.1.1.2
    · exact hh.1.2
    · exact hh.2
  · intro c hc k
    have h : colourRoots6.all (fun x =>
        Wcol 0 x == x && Wcol 1 x == x && Wcol 2 x == x) = true := by decide
    have hh := List.all_eq_true.mp h c hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    fin_cases k
    · exact hh.1.1
    · exact hh.1.2
    · exact hh.2
  · intro a; fin_cases a <;> decide
  · intro k; fin_cases k <;> decide
  · intro c hc
    have h : colourRoots6.all (fun x => ip4 x Qem3 == 0 && ip4 x BmL3 == 0) = true := by decide
    have hh := List.all_eq_true.mp h c hc
    simpa [Bool.and_eq_true, beq_iff_eq] using hh

/-!
## Section 3: Canonical `so(1, 3)` Lorentz Algebra & `6 × 6` Adjoint Killing Matrix
-/

/--
Minkowski metric `η = diag(-1, 1, 1, 1)`.
-/
def eta13 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.diagonal ![-1, 1, 1, 1]

/--
Canonical `4 × 4` matrix basis `(J₁, J₂, J₃, K₁, K₂, K₃)` of `so(1, 3)`.
-/
def lorMat : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![0, 0,  0, 0; 0,  0, 0,  0; 0, 0, 0, -1; 0,  0, 1, 0]
  | 1 => !![0, 0,  0, 0; 0,  0, 0,  1; 0, 0, 0,  0; 0, -1, 0, 0]
  | 2 => !![0, 0,  0, 0; 0,  0, -1, 0; 0, 1, 0,  0; 0,  0, 0, 0]
  | 3 => !![0, 1,  0, 0; 1,  0, 0,  0; 0, 0, 0,  0; 0,  0, 0, 0]
  | 4 => !![0, 0,  1, 0; 0,  0, 0,  0; 1, 0, 0,  0; 0,  0, 0, 0]
  | 5 => !![0, 0,  0, 1; 0,  0, 0,  0; 0, 0, 0,  0; 1,  0, 0, 0]

/--
Levi-Civita symbol `ε_{ijk}` on `Fin 3`.
-/
def eps3 (i j k : Fin 3) : ℤ :=
  match i.val, j.val, k.val with
  | 0, 1, 2 => 1 | 1, 2, 0 => 1 | 2, 0, 1 => 1
  | 0, 2, 1 => -1 | 2, 1, 0 => -1 | 1, 0, 2 => -1
  | _, _, _ => 0

/--
Structure constants `f_{a,b}^c` of `so(1, 3)` on `(J₁, J₂, J₃, K₁, K₂, K₃)`.
-/
def struct13 (a b c : Fin 6) : ℤ :=
  if h : a.val < 3 ∧ b.val < 3 ∧ c.val < 3 then
    eps3 ⟨a.val, h.1⟩ ⟨b.val, h.2.1⟩ ⟨c.val, h.2.2⟩
  else if h : a.val < 3 ∧ 3 ≤ b.val ∧ 3 ≤ c.val then
    eps3 ⟨a.val, h.1⟩ ⟨b.val - 3, by omega⟩ ⟨c.val - 3, by omega⟩
  else if h : 3 ≤ a.val ∧ b.val < 3 ∧ 3 ≤ c.val then
    -eps3 ⟨b.val, h.2.1⟩ ⟨a.val - 3, by omega⟩ ⟨c.val - 3, by omega⟩
  else if h : 3 ≤ a.val ∧ 3 ≤ b.val ∧ c.val < 3 then
    -eps3 ⟨a.val - 3, by omega⟩ ⟨b.val - 3, by omega⟩ ⟨c.val, h.2.2⟩
  else 0

/--
Adjoint matrix `ad_a` of `so(1, 3)` (`(ad_a)_{c,b} = f_{a,b}^c`).
-/
def ad13 (a : Fin 6) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun c b => struct13 a b c

/--
Exact `6 × 6` adjoint Killing matrix `K13 a b = tr(ad_a · ad_b)` of `so(1, 3)`.
-/
def K13 : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun a b => Matrix.trace (ad13 a * ad13 b)

/--
Compact `so(4)` negative control basis `(J₁, J₂, J₃, K'₁, K'₂, K'₃)` with skew-symmetric boosts.
-/
def so4Mat : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => lorMat 0 | 1 => lorMat 1 | 2 => lorMat 2
  | 3 => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 4 => !![0, 0, -1, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]
  | 5 => !![0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]

/--
Structure constants of compact `so(4)` (`[K'_i, K'_j] = +ε_{ijk} J_k`).
-/
def struct04 (a b c : Fin 6) : ℤ :=
  if h : 3 ≤ a.val ∧ 3 ≤ b.val ∧ c.val < 3 then
    eps3 ⟨a.val - 3, by omega⟩ ⟨b.val - 3, by omega⟩ ⟨c.val, h.2.2⟩
  else struct13 a b c

/--
Adjoint matrix of compact `so(4)`.
-/
def ad04 (a : Fin 6) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun c b => struct04 a b c

/--
Exact `6 × 6` adjoint Killing matrix of compact `so(4)`.
-/
def K04 : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun a b => Matrix.trace (ad04 a * ad04 b)

private lemma K13_eq_diag : K13 = Matrix.diagonal ![-4, -4, -4, 4, 4, 4] := by
  ext a b; fin_cases a <;> fin_cases b <;> decide

private lemma K04_eq_diag : K04 = Matrix.diagonal ![-4, -4, -4, -4, -4, -4] := by
  ext a b; fin_cases a <;> fin_cases b <;> decide

/--
**Proved:** The `6` matrices `lorMat : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ` preserve `η = diag(-1,1,1,1)`
(`Xᵀ η + η X = 0`), are traceless, satisfy all `36` `so(1, 3)` commutation relations
`[J_i, J_j] = ε_{ijk} J_k`, `[J_i, K_j] = ε_{ijk} K_k`, `[K_i, K_j] = -ε_{ijk} J_k`, and yield
the exact adjoint Killing matrix `K13 = diag(-4, -4, -4, 4, 4, 4)` with `K13.det = -4096 < 0`,
inertia `(3, 3)`, and `K13 a b = 2 * trace (lorMat a * lorMat b)`.

**Intuition:** Certifies the exact canonical Lorentz algebra `so(1, 3)` (matching the explicit
`6D` basis inside `[Z_{A,Q,BL}]` of `E₈(-24)_A` at `r = 0`) with its split-signature Killing
form `(+3, -3)`.
-/
@[unconditional]
theorem lorentz_so13_matrix_algebra :
    (∀ a : Fin 6, (lorMat a)ᵀ * eta13 + eta13 * lorMat a = 0 ∧ Matrix.trace (lorMat a) = 0) ∧
    (∀ a b : Fin 6, lorMat a * lorMat b - lorMat b * lorMat a =
      ∑ c : Fin 6, struct13 a b c • lorMat c) ∧
    (∀ i j : Fin 3, lorMat ⟨i.val + 3, by omega⟩ * lorMat ⟨j.val + 3, by omega⟩ -
      lorMat ⟨j.val + 3, by omega⟩ * lorMat ⟨i.val + 3, by omega⟩ =
      ∑ k : Fin 3, (-eps3 i j k) • lorMat ⟨k.val, by omega⟩) ∧
    K13 = Matrix.diagonal ![-4, -4, -4, 4, 4, 4] ∧
    K13.det = -4096 ∧ K13.det < 0 ∧
    (∀ a b : Fin 6, K13 a b = 2 * Matrix.trace (lorMat a * lorMat b)) := by
  have hpres : ∀ a : Fin 6, (lorMat a)ᵀ * eta13 + eta13 * lorMat a = 0 ∧ Matrix.trace (lorMat a) = 0 := by
    intro a; fin_cases a <;> constructor <;> decide
  have hbr : ∀ a b : Fin 6, lorMat a * lorMat b - lorMat b * lorMat a =
      ∑ c : Fin 6, struct13 a b c • lorMat c := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hboost : ∀ i j : Fin 3, lorMat ⟨i.val + 3, by omega⟩ * lorMat ⟨j.val + 3, by omega⟩ -
      lorMat ⟨j.val + 3, by omega⟩ * lorMat ⟨i.val + 3, by omega⟩ =
      ∑ k : Fin 3, (-eps3 i j k) • lorMat ⟨k.val, by omega⟩ := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hdet : K13.det = -4096 := by rw [K13_eq_diag, Matrix.det_diagonal]; norm_num [Fin.prod_univ_six]
  have htr : ∀ a b : Fin 6, K13 a b = 2 * Matrix.trace (lorMat a * lorMat b) := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  exact ⟨hpres, hbr, hboost, K13_eq_diag, hdet, by omega, htr⟩

/--
**Proved:** Negative control: replacing the symmetric Lorentz boosts with skew-symmetric
rotations `so4Mat` gives the exact `so(4)` commutator table (`[K'_i, K'_j] = +ε_{ijk} J_k`)
and strictly negative-definite Killing matrix `K04 = diag(-4, -4, -4, -4, -4, -4)` with
`K04.det = 4096 > 0`, distinct from `so(1, 3)` (`K04 ≠ K13`).

**Intuition:** Shows the boost commutator sign `[K_i, K_j] = -ε_{ijk} J_k` is exactly what
separates non-compact Lorentz `so(1, 3)` (`(+3, -3)`) from compact `so(4)` (`(0, -6)`).
-/
@[unconditional]
theorem compact_so4_boost_sign_negative_control :
    (∀ a b : Fin 6, so4Mat a * so4Mat b - so4Mat b * so4Mat a =
      ∑ c : Fin 6, struct04 a b c • so4Mat c) ∧
    (∀ i j : Fin 3, so4Mat ⟨i.val + 3, by omega⟩ * so4Mat ⟨j.val + 3, by omega⟩ -
      so4Mat ⟨j.val + 3, by omega⟩ * so4Mat ⟨i.val + 3, by omega⟩ =
      ∑ k : Fin 3, eps3 i j k • so4Mat ⟨k.val, by omega⟩) ∧
    K04 = Matrix.diagonal ![-4, -4, -4, -4, -4, -4] ∧
    K04.det = 4096 ∧ K04.det > 0 ∧ K04 ≠ K13 := by
  have hbr : ∀ a b : Fin 6, so4Mat a * so4Mat b - so4Mat b * so4Mat a =
      ∑ c : Fin 6, struct04 a b c • so4Mat c := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hboost : ∀ i j : Fin 3, so4Mat ⟨i.val + 3, by omega⟩ * so4Mat ⟨j.val + 3, by omega⟩ -
      so4Mat ⟨j.val + 3, by omega⟩ * so4Mat ⟨i.val + 3, by omega⟩ =
      ∑ k : Fin 3, eps3 i j k • so4Mat ⟨k.val, by omega⟩ := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hdet : K04.det = 4096 := by rw [K04_eq_diag, Matrix.det_diagonal]; norm_num [Fin.prod_univ_six]
  have hne : K04 ≠ K13 := by
    intro h; have h33 := congrFun (congrFun h 3) 3
    rw [K04_eq_diag, K13_eq_diag] at h33; norm_num at h33
  exact ⟨hbr, hboost, K04_eq_diag, hdet, by omega, hne⟩

/-!
## Section 4: `E₈(-24)_A` vs. `E₈(-248)` / `E₈(+8)` Real-Form Signature Ledger
-/

/--
Dimension, positive inertia, and negative inertia formulas for `so(p, q)`.
-/
def soDim (p q : ℕ) : ℕ := (p + q) * (p + q - 1) / 2
def soPos (p q : ℕ) : ℕ := p * q
def soNeg (p q : ℕ) : ℕ := p * (p - 1) / 2 + q * (q - 1) / 2

/--
Certified Killing inertia `(dim, n_+, n_-)` of a real semisimple/reductive Lie algebra.
-/
structure SigLedger where
  dim : ℕ
  nPos : ℕ
  nNeg : ℕ
  deriving DecidableEq, Repr

def soSig (p q : ℕ) : SigLedger := ⟨soDim p q, soPos p q, soNeg p q⟩

/--
Compact `su(3)_c` inertia `(8, 0, 8)` vs. split `sl(3, ℝ)` inertia `(8, 5, 3)`.
-/
def su3CompactSig : SigLedger := ⟨8, 0, 8⟩
def sl3SplitSig : SigLedger := ⟨8, 5, 3⟩

/--
**Proved:** Exact Killing-inertia partition `soPos p q + soNeg p q = soDim p q` for all `p, q : ℕ`,
together with the exact dimension/inertia compatibility ledger for `E₈(-24)_A = E₈(-24)_C`
on `g^{Γ_r}` (with compact `su(3)_c` `(8, 0, 8)`):
- `r = 0`: `so(9, 3)` (`66, 27, 39`), `[Z_{A,BL}] = so(3, 3)` (`15, 9, 6`),
  `[Z_{A,Q,BL}] = so(3, 1) ≅ so(1, 3)` (`6, 3, 3`, matching `K13`),
- `r = 1`: `so(9, 2)` (`55, 18, 37`), `[Z_{A,BL}] = so(3, 2)` (`10, 6, 4`),
  `[Z_{A,Q,BL}] = su(2) = so(3, 0)` (`3, 0, 3`),
- `r = 2`: `so(8, 2)` (`45, 16, 29`), `[Z_{A,BL}] = so(2, 2)` (`6, 4, 2 ≠ 3, 3`),
  `[Z_{A,Q,BL}] = 0` (`0, 0, 0`),
- `r = 3`: `so(7, 2)` (`36, 14, 22`), `[Z_{A,BL}] = sl(2, ℝ) = so(1, 2)` (`3, 2, 1`),
  `[Z_{A,Q,BL}] = 0` (`0, 0, 0`),
- `r = 4`: `so(6, 2)` (`28, 12, 16`), `[Z_{A,BL}] = 0`, `[Z_{A,Q,BL}] = 0`,
- `G₃ ∩ τ(G₃)`: `so(11, 2)` (`78, 22, 56`), `[Z_{A,BL}] = so(5, 2)` (`21, 10, 11`),
  `[Z_{A,Q,BL}] = so(5, 0)` (`10, 0, 10`).
Negative controls: `E₈(-248)` and `E₈(+8)_cc` yield strictly compact `so(12 - r, 0)` (`n_+ = 0 ≠ 3`)
and `so(13, 0)`; `E₈(+8)_split` gives non-compact `sl(3, ℝ)` (`(8, 5, 3) ≠ (8, 0, 8)`).
This theorem certifies the exact `so(p, q)` arithmetic ledger and uniqueness window;
identifying these signatures with the `248`-dimensional `E₈` Killing inertias lies outside
this Lean file.

**Intuition:** Shows `r = 0` in `E₈(-24)_A = E₈(-24)_C` is the unique descent level matching both
compact `su(3)_c` (`(0, -8)`) and a `6D` Lorentz factor `so(1, 3)` (`(+3, -3)`) inside `[Z_{A,Q,BL}]`.
-/
@[unconditional]
theorem e8_m24_and_realform_signature_ledger :
    (∀ p q : ℕ, soPos p q + soNeg p q = soDim p q) ∧
    (soSig 9 3 = ⟨66, 27, 39⟩ ∧ soSig 3 3 = ⟨15, 9, 6⟩ ∧ soSig 3 1 = ⟨6, 3, 3⟩ ∧
      soSig 1 3 = soSig 3 1) ∧
    (soSig 9 2 = ⟨55, 18, 37⟩ ∧ soSig 3 2 = ⟨10, 6, 4⟩ ∧ soSig 3 0 = ⟨3, 0, 3⟩) ∧
    (soSig 8 2 = ⟨45, 16, 29⟩ ∧ soSig 2 2 = ⟨6, 4, 2⟩ ∧ soSig 2 2 ≠ soSig 1 3 ∧
      soSig 2 0 = ⟨1, 0, 1⟩) ∧
    (soSig 7 2 = ⟨36, 14, 22⟩ ∧ soSig 1 2 = ⟨3, 2, 1⟩ ∧ soSig 1 0 = ⟨0, 0, 0⟩) ∧
    (soSig 6 2 = ⟨28, 12, 16⟩ ∧ soSig 0 2 = ⟨1, 0, 1⟩ ∧ soSig 0 0 = ⟨0, 0, 0⟩) ∧
    (soSig 11 2 = ⟨78, 22, 56⟩ ∧ soSig 5 2 = ⟨21, 10, 11⟩ ∧ soSig 5 0 = ⟨10, 0, 10⟩) ∧
    (∀ r : ℕ, r ≤ 4 → soPos (12 - r) 0 = 0 ∧ soPos (12 - r) 0 ≠ soPos 1 3) ∧
    (soPos 13 0 = 0 ∧ soPos 13 0 ≠ soPos 1 3) ∧
    (sl3SplitSig ≠ su3CompactSig ∧ sl3SplitSig.nPos + sl3SplitSig.nNeg = sl3SplitSig.dim ∧
      su3CompactSig.nPos + su3CompactSig.nNeg = su3CompactSig.dim) := by
  have hpart : ∀ p q : ℕ, soPos p q + soNeg p q = soDim p q := fun p q => by
    unfold soPos soNeg soDim
    have hp : 2 ∣ p * (p - 1) := (Nat.even_mul_pred_self p).two_dvd
    have hq : 2 ∣ q * (q - 1) := (Nat.even_mul_pred_self q).two_dvd
    have hsum : 2 * (p * q) + p * (p - 1) + q * (q - 1) = (p + q) * (p + q - 1) := by
      cases p with
      | zero => simp
      | succ p' =>
        cases q with
        | zero => simp
        | succ q' =>
          have hs : p' + 1 + (q' + 1) - 1 = p' + q' + 1 := by omega
          rw [hs, Nat.add_sub_cancel, Nat.add_sub_cancel]; ring
    omega
  refine ⟨hpart, by decide, by decide, by decide, by decide, by decide, by decide,
    fun r hr => by unfold soPos; omega, by decide, by decide⟩

/-!
## Section 5: Headline Theorem
-/

/--
**Proved:** Unconditional (`𝒱 = ∅`) headline certificate bundling the explicit `240`-root `E₈`
census (`112 + 128`, `Nodup`, `ip4 = 8`, `4 ∣ sum8`), the nested `(vDiag, v5, v1, v0)` survival
census `(240, 84, 60, 40, 24)` (`eq0 = mod 3` pointwise), the `24`-cell `D₄` inner-product
profile, `W_col` and torus invariance plus `Q_em` / `B - L` neutrality of all `6` `SU(3)_c`
roots, the canonical `4 × 4` `so(1, 3)` Lorentz algebra with Killing matrix
`K13 = diag(-4, -4, -4, 4, 4, 4)` (`det = -4096`) contrasted with compact `so(4)`
(`K04 = diag(-4,-4,-4,-4,-4,-4)`, `det = +4096`), and the `E₈(-24)_A` vs. `E₈(-248)` /
`E₈(+8)` real-form `so(p, q)` signature ledger.

**Intuition:** Summarises the complete kernel-verified discrete root survival, `D₄` `24`-cell,
`SU(3)_c` / `Q_em` / `B - L` invariance, and `so(1, 3)` Lorentz signature spine for the descent.
-/
@[unconditional]
theorem e8_lorentz_and_sm_centralizer_descent_headline :
    (e8Roots.length = 240 ∧ e8Roots.Nodup ∧
      (∀ α ∈ e8Roots, ip4 α α = 8 ∧ 4 ∣ sum8 α ∧ Even (sum8 α))) ∧
    (e8Roots.countP (survivesEq0 0) = 240 ∧ e8Roots.countP (survivesEq0 1) = 84 ∧
      e8Roots.countP (survivesEq0 2) = 60 ∧ e8Roots.countP (survivesEq0 3) = 40 ∧
      e8Roots.countP (survivesEq0 4) = 24 ∧
      (∀ r ∈ [0, 1, 2, 3, 4], ∀ α ∈ e8Roots, survivesMod3 r α = survivesEq0 r α)) ∧
    (d4Roots.length = 24 ∧ d4Roots.Nodup ∧
      (∀ c ∈ colourRoots6, c ∈ d4Roots ∧ (∀ a : Fin 4, ip4 c (vOrd a) = 0) ∧
        (∀ k : Fin 3, Wcol k c = c) ∧ ip4 c Qem3 = 0 ∧ ip4 c BmL3 = 0) ∧
      (∀ k : Fin 3, Wcol k Qem3 = Qem3 ∧ Wcol k BmL3 = BmL3)) ∧
    (K13 = Matrix.diagonal ![-4, -4, -4, 4, 4, 4] ∧ K13.det = -4096 ∧
      K04 = Matrix.diagonal ![-4, -4, -4, -4, -4, -4] ∧ K04.det = 4096 ∧ K04 ≠ K13) ∧
    (soSig 9 3 = ⟨66, 27, 39⟩ ∧ soSig 3 3 = ⟨15, 9, 6⟩ ∧ soSig 1 3 = ⟨6, 3, 3⟩ ∧
      soSig 9 2 = ⟨55, 18, 37⟩ ∧ soSig 8 2 = ⟨45, 16, 29⟩ ∧
      soSig 7 2 = ⟨36, 14, 22⟩ ∧ soSig 6 2 = ⟨28, 12, 16⟩ ∧
      soSig 11 2 = ⟨78, 22, 56⟩ ∧ sl3SplitSig ≠ su3CompactSig) := by
  obtain ⟨_, _, helen, hend, hvalid, _⟩ := e8_roots_240_valid
  obtain ⟨_, hc0, hc1, hc2, hc3, hc4, hpt⟩ := e8_root_torus_survival_census
  obtain ⟨hd4len, hd4nd, _, _⟩ := d4_24cell_inner_product_profile
  obtain ⟨_, hcolMem, hcolOrth, hcolW, _, _, hQBW, hcolN, _⟩ := su3c_Qem_BmL_invariance_and_neutrality
  obtain ⟨_, _, _, hK13, hdet13, _, _⟩ := lorentz_so13_matrix_algebra
  obtain ⟨_, _, hK04, hdet04, _, hne⟩ := compact_so4_boost_sign_negative_control
  obtain ⟨_, hR0, hR1, hR2, hR3, hR4, hInt, _, _, hSp⟩ := e8_m24_and_realform_signature_ledger
  exact ⟨⟨helen, hend, hvalid⟩,
    ⟨hc0.1, hc1.1, hc2.1, hc3.1, hc4.1, hpt⟩,
    ⟨hd4len, hd4nd,
      fun c hc => ⟨(hcolMem c hc).2, hcolOrth c hc, hcolW c hc, (hcolN c hc).1, (hcolN c hc).2⟩,
      hQBW⟩,
    ⟨hK13, hdet13, hK04, hdet04, hne⟩,
    ⟨hR0.1, hR0.2.1, by rw [hR0.2.2.2, hR0.2.2.1],
      hR1.1, hR2.1, hR3.1, hR4.1, hInt.1, hSp.1⟩⟩

end UniversalRelativityCert.Physics.E8LorentzAndSMCentralizerDescent
