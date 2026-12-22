import UniversalRelativityCert.Frontiers.MobiusTriplePairings

/-!
# Two elliptic quotients of the harmonic sextic

**Proved:** The six measured marks give the stated binary form. Its quadratic
splittings detect simultaneous exchange. The two quotient equations, differential
coefficients and lifted transport laws hold over fields with the displayed scalars.
**Intuition:** The relative sheet sign survives even when the base motions commute.

**Scope:** The measured frame, a double cover and its nonzero affine chart.
**Verification status:** Branching the cover at all six marks is an input.
The equations use no smoothness assumption on the founder.
-/

namespace UniversalRelativityCert.Frontiers.GenusTwoHarmonicDescent

open UniversalRelativityCert.Frontiers.MobiusTriplePairings
open UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer (frame)
open Matrix

noncomputable section

/-- Carry the homogeneous scale through w = 2x - 1, including infinity. -/
def point (b : Bool) (i : Fin 3) : ℚ × ℚ :=
  let p := frame (i,b)
  (2*p.1-p.2,p.2)

def lin (b : Bool) (i : Fin 3) (w z : ℚ) :=
  (point b i).2*w - (point b i).1*z

def quad (m : Match) (i : Fin 3) : Fin 3 → ℚ :=
  let p := point false i
  let q := point true (assign m i)
  ![p.2*q.2, -(p.1*q.2+p.2*q.1), p.1*q.1]

def delta (m : Match) := (Matrix.of (quad m)).det

/-- **Proved:** Pairing the actual homogeneous factors preserves the sextic
with its scalar. Linear dependence of the three quadratics characterises the
four admissible exchanges.
**Intuition:** The determinant detects the exchange without constructing a lift. -/
@[unconditional]
theorem measured (m : Match) (w z : ℚ) :
    (∏ i, lin false i w z * lin true (assign m i) w z) =
      -4*z*w*(w^2-z^2)*(w^2-9*z^2) ∧
    (delta m = 0 ↔ ∃ M, swaps M m) ∧
    (delta m ≠ 0 → delta m ^ 2 = 72^2) := by
  rw [exchange_iff]
  rcases m with ⟨k,b⟩
  fin_cases k <;> cases b <;>
    norm_num [Fin.prod_univ_three, lin, point, frame, assign, delta, det_fin_three, quad] <;>
    ring

variable {K : Type*} [Field K]

def quintic (w : K) := w*(w^2-1)*(w^2-9)
def cubic (a x : K) := (x+2*a)*(x^2-4)
def base (w : K) := w - 3/w
def ordinate (a w y : K) := y*(w+a)/w^2

/-- **Proved:** For either square root of minus three the point map lands on
a cubic. Completing its cube gives a constant twist. The pullback of dx/Y has
coefficient w-a against dw/y, written without dividing by Y.
**Intuition:** Reversing the square root exchanges the elliptic observations. -/
@[unconditional]
theorem quotient_map {a w y : K} (ha : a^2 = -3) (hw : w ≠ 0)
    (hy : y^2 = quintic w) :
    ordinate a w y ^ 2 = cubic a (base w) ∧
    27*cubic a (base w) = (3*base w+2*a)^3 - 192*a ∧
    (1+3/w^2)*y = (w-a)*ordinate a w y := by
  unfold ordinate cubic base
  unfold quintic at hy
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    rw [hy]
    ring_nf
    simp only [ha]
    ring
  · generalize w - 3/w = x
    linear_combination (-8*a-36*x)*ha
  · field_simp
    linear_combination y*ha

/-- **Proved:** The two elliptic pullback coefficients recover both original
coefficients over any field where twice the square root is invertible.
**Intuition:** Each single quotient loses a differential. -/
@[unconditional]
theorem recover_forms (a u v : K) (h : 2*a ≠ 0) :
    let p := v - a*u
    let q := v + a*u
    (q-p)/(2*a) = u ∧ (a*(p+q))/(2*a) = v := by
  dsimp
  constructor <;> apply (div_eq_iff h).mpr <;> ring

def exchange (a : K) (p : K × K) : K × K := (-3/p.1, a^3*p.2/p.1^3)
def reflect (i : K) (p : K × K) : K × K := (-p.1,i*p.2)
def deck (p : K × K) : K × K := (p.1,-p.2)

/-- **Proved:** Both lifts preserve the equation on the chart. The exchange
squares to identity, reflection squares to the deck exchange, and commuting
the two introduces precisely that exchange.
**Intuition:** A loop invisible on the line can be visible on its double cover. -/
@[unconditional]
theorem lift_law {a i w y : K} (ha : a^2 = -3) (hi : i^2 = -1)
    (h3 : (3 : K) ≠ 0) (hw : w ≠ 0) (hy : y^2 = quintic w) :
    let p := (w,y)
    (exchange a p).2^2 = quintic (exchange a p).1 ∧
    (reflect i p).2^2 = quintic (reflect i p).1 ∧
    exchange a (exchange a p) = p ∧ reflect i (reflect i p) = deck p ∧
    exchange a (reflect i p) = deck (reflect i (exchange a p)) := by
  have h6 : a^6 = -27 := by rw [show a^6 = (a^2)^3 by ring, ha]; ring
  simp only [exchange, reflect, deck, Prod.mk.injEq]
  refine ⟨?_, ?_, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · rw [div_pow, mul_pow, ← pow_mul, show 3*2 = 6 by decide, h6, hy]
    unfold quintic
    field_simp
    ring
  · rw [mul_pow,hi,hy]
    unfold quintic
    ring
  · field_simp
  · field_simp
    linear_combination -y*h6
  · simp
  · linear_combination y*hi
  · field_simp
  · ring

/-- **Proved:** The outer and rescaled equations agree with the quintic
under the indicated changes of ordinate. Both normalised equations reduce
to the same nonsingular cubic polynomial at three.
**Intuition:** Resolving the collision separates two elliptic observations. -/
@[unconditional]
theorem collision (w : ℚ) (u : ZMod 3) :
    quintic w = (w^2-1)*w*(w^2-9) ∧
    quintic (3*w) = (-3)^3 * (w*(w^2-1)*(1-9*w^2)) ∧
    (u^2-1)*u*(u^2-9) = u^2*(u^3-u) ∧
    u*(u^2-1)*(1-9*u^2) = u^3-u ∧
    3*u^2-1 ≠ 0 := by
  refine ⟨by unfold quintic; ring,by unfold quintic; ring,?_⟩
  revert u
  decide

end

end UniversalRelativityCert.Frontiers.GenusTwoHarmonicDescent
