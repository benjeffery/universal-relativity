import UniversalRelativityCert.Frontiers.HarmonicPeriodsAndSheetEnergy

/-!
# Two independent point classes on a twist of the six-mark quotient

**Proved:** A quadratic twist carries a pair of points related by the
order-three symmetry. Six binary local equations leave exactly four
independent parameters detected by two places. The proposed point and
torsion columns form a basis on those parameters.
**Intuition:** A shared branch set can hide a change in arithmetic rank.

**Scope:** This is one twist over the Eisenstein field. The finite algebra
below does not implement the global Kummer sequence.
**Verification status:** The twist, places and identification of the six
local equations with descent data are external to the return construction.
-/
namespace UniversalRelativityCert.Frontiers.BSD.HarmonicTwist

def cubic {K : Type*} [CommRing K] (l d x : K) := x * (x-d) * (x-d*l)

/-- **Proved:** Multiplication by the square of the sixth root followed by
translation by the twist parameter cyclically permutes the factors.
**Intuition:** This cubic symmetry transports the marked point to a partner. -/
@[unconditional]
theorem rotate {K : Type*} [CommRing K] {l : K} (hl : l^2-l+1 = 0) (d x : K) :
    let r := fun z ↦ (l-1)*z+d
    cubic l d (r x) = cubic l d x ∧ r (r (r x)) = x := by
  dsimp only [cubic]
  constructor
  · linear_combination (x^3*l - 2*x^3 - d*x^2*l + 3*d*x^2 - x*d^2)*hl
  · linear_combination (x*l - 2*x + d)*hl

/-- **Proved:** The same ordinate gives two points for the displayed twist.
**Intuition:** The choice of abscissa seven constructs a test twist directly. -/
@[unconditional]
theorem pair {K : Type*} [CommRing K] {l : K} (hl : l^2-l+1 = 0) :
    let d := 42*(7-l)
    cubic l d (7*d) = (d^2)^2 ∧ cubic l d ((7*l-6)*d) = (d^2)^2 := by
  intro d
  have h : cubic l d (7*d) = (d^2)^2 := by unfold cubic d; ring
  refine ⟨h,?_⟩
  rw [show (7*l-6)*d = (l-1)*(7*d)+d by ring, (rotate hl d (7*d)).1, h]

/-- Record valuation and Euler sign of a nonzero residue modulo p²,
dividing out at most one p. A zero unit sign signals insufficient precision. -/
def localCode (p n : ℤ) : ℕ × ℤ :=
  let e := if n % p = 0 then 1 else 0
  (e, ((n / p^e) % p)^((p.toNat-1)/2) % p)

/-- The first five columns generate the possible square classes. The last
column is the twist. The entries use the lifts of the specified residue roots. -/
def row (p l : ℤ) :=
  ((l^2-l+1) % (p^2), [-1,2,3-l,2+l,7-l,42*(7-l)].map (localCode p))

/-- **Proved:** The three chosen lifts solve the quadratic modulo the prime
square, and all six unit signs at each lift have the displayed values.
**Intuition:** The two primes over seven carry different valuation columns. -/
@[unconditional]
theorem residues :
    row 7 31 = (0,[(0,6),(0,1),(1,6),(0,6),(0,1),(1,6)]) ∧
    row 7 19 = (0,[(0,6),(0,1),(0,6),(1,6),(0,1),(1,6)]) ∧
    row 43 1426 = (0,[(0,42),(0,42),(0,42),(0,1),(1,1),(1,42)]) := by
  decide

/-- **Proved:** The first and third primes see different valuation parities
on each of the two displayed point pairs.
**Intuition:** A single place loses a distinction that the other recovers. -/
@[unconditional]
theorem pointBits :
    let record := fun p l : ℤ ↦
      let d := 42*(7-l)
      [7*d,6*d,(7*l-6)*d,7*(l-1)*d].map fun x ↦
        if x % (p^3) = 0 then 3 else if x % (p^2) = 0 then 2 else if x % p = 0 then 1 else 0
    record 7 31 = [2,1,1,2] ∧ record 43 1426 = [1,1,2,1] := by
  decide

abbrev Bit := ZMod 2

private theorem twice (x : Bit) : x + x = 0 := by revert x; decide

/-- At these three places the local torsion generators have (valuation,
unit sign) records ((0,1),(1,0)) and ((1,1),(0,1)). -/
def torsionSpan (x i y j : Bit) :=
  ∃ m n : Bit, x = n ∧ i = m+n ∧ y = m ∧ j = n

/-- Local unit signs obtained from the five columns of the residue table.
The first and third places are retained as a control. -/
def outer (s a x u z t b y v w : Bit) :=
  torsionSpan x (s+x+u) y (t+y+v) ∧ torsionSpan z (s+a+x) w (t+b+y)

def localTests (s a x u z t b y v w : Bit) :=
  outer s a x u z t b y v w ∧ torsionSpan u (s+x+u) v (t+y+v)

private theorem span_iff (x i y j : Bit) :
    torsionSpan x i y j ↔ i+x+y = 0 ∧ j+x = 0 := by
  simp only [torsionSpan]
  constructor
  · rintro ⟨m,n,rfl,rfl,rfl,rfl⟩
    exact ⟨by linear_combination twice j + twice y, twice j⟩
  · rintro ⟨h,g⟩
    exact ⟨y,x,rfl,by linear_combination h - twice x - twice y,rfl,
      by linear_combination g - twice x⟩

/-- **Proved:** The local spans from the residue table impose exactly the
six displayed binary equations.
**Intuition:** At each place valuations fix the two local torsion coefficients. -/
@[unconditional]
theorem equations (s a x u z t b y v w : Bit) :
    localTests s a x u z t b y v w ↔
      s+u+y = 0 ∧ t+y+v+x = 0 ∧ s+x+v = 0 ∧ t+y+v+u = 0 ∧
      s+a+x+z+w = 0 ∧ t+b+y+z = 0 := by
  have h : s+x+u+x+y = s+u+y := by linear_combination twice x
  have g : s+x+u+u+v = s+x+v := by linear_combination twice u
  simp only [localTests,outer,span_iff,h,g]
  tauto

/-- **Proved:** The class with first coordinate -2(2+λ) and second coordinate
one passes both observed places and fails the conjugate seven.
**Intuition:** Reading four bits requires the omitted compatibility check. -/
@[unconditional]
theorem missing_place :
    outer 1 1 0 1 0 0 0 0 0 0 ∧ ¬ localTests 1 1 0 1 0 0 0 0 0 0 := by
  rw [equations]
  simp only [outer,span_iff]
  decide

/-- **Proved:** Every solution is uniquely reconstructed from the two valuation
bits at the first seven and the two at 43. All four-bit records lift.
**Intuition:** The second seven imposes a compatibility check on the first. -/
@[unconditional]
theorem reconstruct (s a x u z t b y v w : Bit) :
    localTests s a x u z t b y v w ↔
      u = x ∧ v = y ∧ s = x+y ∧ t = x ∧ a = y+z+w ∧ b = x+y+z := by
  rw [equations]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    have hu : u = x := by linear_combination h₄ - h₂
    subst u
    have hv : v = y := by linear_combination h₃ - h₁
    subst v
    refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    · linear_combination h₁ - twice x - twice y
    · linear_combination h₂ - twice y - twice x
    · linear_combination h₅ - h₁ - twice z - twice w
    · linear_combination h₆ - h₂ - twice z
  · rintro ⟨hu,hv,hs,ht,ha,hb⟩
    rw [hu,hv,hs,ht,ha,hb]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · linear_combination twice x + twice y
    · linear_combination twice x + twice y
    · linear_combination twice x + twice y
    · linear_combination twice x + twice y
    · linear_combination twice x + twice y + twice z + twice w
    · linear_combination twice x + twice y + twice z

/-- Coordinates at (7,3) and (43,7) of a combination of T₀,T₁,P,Q. -/
def columns (i j m n : Bit) : Bit × Bit × Bit × Bit :=
  (j+n,i+m,j+m,i+m+n)

/-- **Proved:** Each admissible record has unique coefficients on the four
displayed columns, with a two-sided explicit inverse.
**Intuition:** The rotated partner contributes a second independent bit. -/
@[unconditional]
theorem basis :
    (∀ x y z w : Bit, columns (z+x+w) (x+w+y) (z+x+w+y) (w+y) = (x,y,z,w)) ∧
    (∀ i j m n : Bit, let (x,y,z,w) := columns i j m n;
                       (z+x+w,x+w+y,z+x+w+y,w+y) = (i,j,m,n)) := by
  decide


/-- **Proved:** When the two halves cancel at the centre, multiplication by
the conjugate half-sum eliminates the common root number from the derivative.
A nonzero real pairing forces the derivative factor to be nonzero.
**Intuition:** The relative phase survives multiplication by the conjugate. -/
@[unconditional]
theorem derivative_test (A B W : ℂ) (h : A + W * star A = 0)
    (hne : B * star A + A * star B ≠ 0) :
    (B - W * star B) * star A = B * star A + A * star B ∧
    B - W * star B ≠ 0 := by
  have e : (B - W * star B) * star A = B * star A + A * star B := by
    linear_combination -(star B) * h
  refine ⟨e,fun hz ↦ hne ?_⟩
  rw [← e,hz,zero_mul]

end UniversalRelativityCert.Frontiers.BSD.HarmonicTwist
