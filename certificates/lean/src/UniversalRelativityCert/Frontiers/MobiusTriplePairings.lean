import UniversalRelativityCert.Frontiers.TriadicModularRefinement

/-!
# Two marked triples and the two steps of the harmonic half-turn

**Proved:** Nine cross-pairs belong to six complete matchings. Four matchings
admit a simultaneous projective exchange in the measured frame. The integral
half-turn gives two successive index-three steps and a nine-element quotient.
**Intuition:** Projective return can conceal a change of integral scale.

**Scope:** Two triples in the calculated harmonic configuration, with their
integral coordinate lattice carried explicitly. No knot projection is used.
**Verification status:** Choosing an integral lift and iterating it as refinement
are extra operations. No smooth founder or identification with elapsed time is assumed.
-/

namespace UniversalRelativityCert.Frontiers.MobiusTriplePairings

open Matrix
open UniversalRelativityCert.FoundingObject.ProjectiveCentreCurvatureAndCubicFibre (mob hdet)
open UniversalRelativityCert.Frontiers.RomanSheetTraceAndSzegoTransfer (frame half turn)
open UniversalRelativityCert.Frontiers.TriadicModularRefinement (Cell rot hex)

noncomputable section

abbrev Match := Fin 3 × Bool
def assign (m : Match) (i : Fin 3) := if m.2 then m.1 - i else i + m.1

/-- **Proved:** The two signs and three shifts exhaust the six bijections.
Each individual cross-pair occurs once in each family.
**Intuition:** A choice of one partner leaves two ways to complete a matching. -/
@[unconditional]
theorem six_matchings :
    (∀ m : Match, Function.Bijective (assign m)) ∧
    (∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃! m : Match, assign m 0 = a ∧ assign m 1 = b ∧ assign m 2 = c) ∧
    (∀ i j : Fin 3, ∀ m : Match, assign m i = j ↔ m = (j-i,false) ∨ m = (j+i,true)) := by
  constructor
  · intro m
    have hi : ∀ k : Match, ∀ i j, assign k i = assign k j → i = j := by decide
    exact Finite.injective_iff_bijective.mp (fun i j ↦ hi m i j)
  simp only [ExistsUnique]
  decide

/-- The actual measured homogeneous frame over the complex numbers. -/
def mark (b : Bool) (i : Fin 3) : ℂ × ℂ :=
  (((frame (i,b)).1 : ℂ), ((frame (i,b)).2 : ℂ))

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def swaps (M : Mat) (m : Match) :=
  M.det ≠ 0 ∧ ∀ i,
    hdet (mob M (mark false i)) (mark true (assign m i)) = 0 ∧
    hdet (mob M (mark true (assign m i))) (mark false i) = 0

def mirror (k : Fin 3) : Mat :=
  ![!![-1,-1;-2,1], !![-1,2;1,1], !![-2,1;-1,2]] k

private lemma mirrors (k : Fin 3) : swaps (mirror k) (k,false) := by
  constructor
  · fin_cases k <;> norm_num [mirror, det_fin_two]
  · intro i
    fin_cases k <;> fin_cases i <;> norm_num [mirror,mark,frame,assign,hdet,mob]

private lemma companion : swaps half (0,true) := by
  constructor
  · norm_num [half, det_fin_two]
  · intro i
    fin_cases i <;> norm_num [half,mark,frame,assign,hdet,mob]

private lemma excluded (M : Mat) (k : Fin 3) (hk : k ≠ 0) : ¬ swaps M (k,true) := by
  rintro ⟨hd,h⟩
  have h0 := (h 0).1
  have h1 := (h 1).1
  have h2 := (h 2).1
  have hr := (h 0).2
  apply hd
  rw [det_fin_two]
  suffices M 0 0 = 0 ∧ M 1 0 = 0 by simp [this.1,this.2]
  fin_cases k
  · exact absurd rfl hk
  · norm_num [mark,frame,assign,hdet,mob] at h0 h1 h2 hr
    constructor
    · linear_combination (7*h0-h1+2*h2-3*hr)/9
    · linear_combination (2*h0+h1-2*h2+3*hr)/9
  · norm_num [mark,frame,assign,hdet,mob] at h0 h1 h2 hr
    constructor
    · linear_combination (5*h0-4*h1+2*h2-6*hr)/9
    · linear_combination (-2*h0-2*h1+h2-3*hr)/9

/-- **Proved:** The three shifts and the harmonic companion are exactly the
matchings realised in both directions by one nonsingular complex matrix.
**Intuition:** The companion adds one exchange to each of three disjoint pairs. -/
@[unconditional]
theorem exchange_iff (m : Match) :
    (∃ M, swaps M m) ↔ m.2 = false ∨ m = (0,true) := by
  rcases m with ⟨k,b⟩
  cases b
  · exact iff_of_true ⟨mirror k,mirrors k⟩ (Or.inl rfl)
  · constructor
    · rintro ⟨M,h⟩
      by_cases hk : k = 0
      · subst k; exact Or.inr rfl
      · exact (excluded M k hk h).elim
    · rintro (h|h)
      · contradiction
      · rw [h]; exact ⟨half,companion⟩

/-- **Proved:** Each cross-pair has a simultaneous exchange. Exactly the
harmonic pairs also occur in a different exchange matching. -/
@[unconditional]
theorem pair_test (i j : Fin 3) :
    (∃ M, swaps M (j-i,false)) ∧
    ((∃ m : Match, m ≠ (j-i,false) ∧ assign m i = j ∧ ∃ M, swaps M m) ↔ j = -i) := by
  refine ⟨⟨_,mirrors _⟩,?_⟩
  simp only [exchange_iff, six_matchings.2.2]
  revert i j
  decide

abbrev LiftIndex := Option (Fin 3)
def integral : LiftIndex → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![-1,2;-2,1]
  | some k => ![!![-1,-1;-2,1], !![-1,2;1,1], !![-2,1;-1,2]] k

def eps : LiftIndex → ℤ
  | none => -1
  | some _ => 1

def step (k : LiftIndex) := mob (integral k)

/-- **Proved:** The four specified integral lifts induce the actual exchanges,
have determinant of absolute value three and square to signed three times identity.
**Intuition:** The second step restores the projective point and changes the vector. -/
@[unconditional]
theorem lift_law (k : LiftIndex) :
    (integral k).map (Int.cast : ℤ → ℂ) = (match k with | none => half | some j => mirror j) ∧
    (integral k).det = -3 * eps k ∧
    ∀ p : ℤ × ℤ, step k (step k p) = (3*eps k*p.1,3*eps k*p.2) := by
  have e : ∀ a : LiftIndex, (integral a).det = -3 * eps a := by
    intro a
    cases a with
    | none => norm_num [integral,eps,det_fin_two]
    | some j => fin_cases j <;> norm_num [integral,eps,det_fin_two]
  refine ⟨?_, e k, ?_⟩
  · ext i j
    cases k with
    | none => fin_cases i <;> fin_cases j <;> norm_num [integral,half]
    | some a => fin_cases a <;> fin_cases i <;> fin_cases j <;> norm_num [integral,mirror]
  · rintro ⟨x,y⟩
    cases k with
    | none => simp [step,integral,eps,mob]; constructor <;> ring
    | some a => fin_cases a <;> simp [step,integral,eps,mob] <;> constructor <;> ring

private lemma multiple (k : LiftIndex) (p : ℤ × ℤ) (h : 3 ∣ p.1 + p.2) :
    3 ∣ (step k p).1 ∧ 3 ∣ (step k p).2 := by
  cases k with
  | none => simp [step,integral,mob]; omega
  | some a => fin_cases a <;> simp [step,integral,mob] <;> omega

/-- **Proved:** All four integral lifts have the same image, the kernel of
coordinate sum modulo three. Two successive lifts, even different ones, have
image exactly the vectors divisible by three in both coordinates.
**Intuition:** Branch choices change the residual transport on the common lattice. -/
@[unconditional]
theorem lattice_chain (k l : LiftIndex) (p : ℤ × ℤ) :
    ((∃ x, step k x = p) ↔ 3 ∣ p.1 + p.2) ∧
    ((∃ x, step k (step l x) = p) ↔ 3 ∣ p.1 ∧ 3 ∣ p.2) := by
  have first (a : LiftIndex) (v : ℤ × ℤ) :
      (∃ x, step a x = v) ↔ 3 ∣ v.1 + v.2 := by
    constructor
    · rintro ⟨x,rfl⟩
      cases a with
      | none => simp [step,integral,mob]; omega
      | some j => fin_cases j <;> simp [step,integral,mob] <;> omega
    · intro h
      obtain ⟨⟨u,hu⟩,⟨w,hw⟩⟩ := multiple a v h
      refine ⟨(eps a*u,eps a*w),?_⟩
      have hl := (lift_law a).2.2 v
      have ee : step a v = (3*u,3*w) := Prod.ext hu hw
      rw [ee] at hl
      cases a with
      | none => simp [step,integral,mob,eps,Prod.ext_iff] at hl ⊢; omega
      | some j => fin_cases j <;> simp [step,integral,mob,eps,Prod.ext_iff] at hl ⊢ <;> omega
  refine ⟨first k p, ?_⟩
  constructor
  · rintro ⟨x,rfl⟩
    exact multiple k _ ((first l _).mp ⟨x,rfl⟩)
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    let w := (eps k*u,eps k*v)
    obtain ⟨x,hx⟩ := (first l (step k w)).mpr ((first k _).mp ⟨w,rfl⟩)
    refine ⟨x,?_⟩
    rw [hx,(lift_law k).2.2]
    cases k <;> simp [w,eps,Prod.ext_iff] <;> omega

/-- **Proved:** Negating the second basis coordinate transports the paper's
return matrix to the hexagonal rotation. The harmonic lift is twice that return
minus the identity. Modulo three the resulting map has diagonal image and kernel.
**Intuition:** The two exceptional nonzero residues lie in the intermediate lattice. -/
@[unconditional]
theorem rotation_bridge :
    half = (2 : ℂ) • turn - 1 ∧
    (∀ x y : ℂ, mob turn (x,-y) = ((rot (x,y)).1,-(rot (x,y)).2)) ∧
    (∀ x y : ℤ, step none (x,-y) =
      (2*(rot (x,y)).1-x, -(2*(rot (x,y)).2-y))) ∧
    (∀ v : Cell, (2 : ZMod 3) • rot v - v = (v.2-v.1,v.2-v.1)) := by
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [half,turn,Matrix.one_apply]
  · intro x y
    simp [turn,mob,rot]
    ring
  · intro x y
    simp [step,integral,mob,rot]
    constructor <;> ring
  · decide

def pairReturn (p : Fin 3 × Fin 3) := (p.1+1,p.2-1)

def endMark (i : Fin 3) : ℤ × ℤ := ![(1,0),(0,1),(1,1)] i
def nearMark (i : Fin 3) : ℤ × ℤ := ![(1,2),(-1,1),(2,1)] i

def residue (v : ℤ × ℤ) : Cell := (v.1,v.2)
def outside (v : Cell) : Prop := v.1 + v.2 ≠ 0
/-- The reciprocal of the nonzero coordinate sum in the three-element field equals
the sum itself. Only directions outside the shared line use this chart. -/
def localIndex (v : Cell) : ZMod 3 := v.2 * (v.1+v.2)

/-- **Proved:** The harmonic matrix carries the first integral triple to the second
in reversed indexing up to sign. The second triple reduces to the single shared
direction, while the first occupies every other projective direction exactly once.
**Intuition:** Both endpoints have the same three local choices in their own frames. -/
@[unconditional]
theorem directions :
    (∀ i : Fin 3,
      frame (i,false) = (((endMark i).1 : ℚ),((endMark i).2 : ℚ)) ∧
      frame (i,true) = (((nearMark i).1 : ℚ),((nearMark i).2 : ℚ)) ∧
      (step none (endMark i) = nearMark (-i) ∨ step none (endMark i) = -nearMark (-i)) ∧
      residue (nearMark i) ≠ 0 ∧ ¬ outside (residue (nearMark i)) ∧
      localIndex (residue (endMark i)) = (i.val : ZMod 3)) ∧
    (∀ v : Cell, outside v ↔ ∃! i : Fin 3, ∃ c : ZMod 3, c ≠ 0 ∧
      v = c • residue (endMark i)) := by
  unfold outside
  simp only [ExistsUnique]
  decide

def coordinates (p : Fin 3 × Fin 3) : Cell :=
  (localIndex (residue (endMark p.1)),localIndex (residue (endMark (-p.2))))

/-- **Proved:** In the two local frames the nine pairs are affine addresses.
The common return translates by the diagonal generator and the companion swaps
coordinates. Exactly the doubly matched pairs occupy the diagonal.
**Intuition:** A difference between two addresses can be a vector without either
address being a distinguished origin. -/
@[unconditional]
theorem affine_transport :
    Function.Bijective coordinates ∧
    (∀ p, coordinates (pairReturn p) = coordinates p + (1,1)) ∧
    (∀ i j : Fin 3, coordinates (-j,-i) = (coordinates (i,j)).swap) ∧
    (∀ i j : Fin 3, (coordinates (i,j)).1 = (coordinates (i,j)).2 ↔ j = -i) := by
  constructor
  · have hi : ∀ p r, coordinates p = coordinates r → p = r := by decide
    exact ⟨fun p r ↦ hi p r, by unfold Function.Surjective; decide⟩
  · decide

/-- **Proved:** A single simultaneous return has exactly three addresses
on each orbit. Allowing independent return counts makes all nine accessible. -/
@[unconditional]
theorem independent_legs :
    (∀ p r : Cell, (∃ k : ZMod 3, r = p + (k,k)) ↔ r.1-r.2 = p.1-p.2) ∧
    (∀ p r : Cell, ∃! k : Cell, r = p + (k.1,0) + (0,k.2)) := by
  simp only [ExistsUnique]
  decide

abbrev Pair := Fin 3 × Fin 3
def harmonic (p : Pair) := p.2 = -p.1

/-- Apply the same exchange to both marks and reorder by the two triples. -/
def act (m : Match) (p : Pair) : Pair :=
  (if m.2 then m.1-p.2 else p.2-m.1, assign m p.1)

inductive Reach (p : Pair) : Pair → Prop where
  | start : Reach p p
  | advance {r : Pair} : Reach p r → Reach p (pairReturn r)
  | exchange {r : Pair} {m : Match} : Reach p r → (∃ M, swaps M m) → Reach p (act m r)

/-- **Proved:** Arbitrary words in the double leg and all simultaneous exchanges
have precisely two orbits, the three harmonic pairs and the six others.
**Intuition:** A common projective move cannot cross the distinction detected by the
number of allowed matchings. -/
@[unconditional]
theorem reach_iff (p r : Pair) : Reach p r ↔ (harmonic p ↔ harmonic r) := by
  have hret : ∀ x, harmonic x ↔ harmonic (pairReturn x) := by unfold harmonic; decide
  have hex : ∀ (x : Pair) (m : Match), (m.2 = false ∨ m = (0,true)) →
      (harmonic x ↔ harmonic (act m x)) := by unfold harmonic; decide
  constructor
  · intro h
    induction h with
    | start => rfl
    | advance _ ih => exact ih.trans (hret _)
    | exchange _ he ih => exact ih.trans (hex _ _ ((exchange_iff _).mp he))
  · intro h
    let s := act (0,true) p
    have hs : Reach p s := .exchange .start ⟨half,companion⟩
    have enumeration : ∀ a b : Pair, (harmonic a ↔ harmonic b) →
        b = a ∨ b = pairReturn a ∨ b = pairReturn (pairReturn a) ∨
        b = act (0,true) a ∨ b = pairReturn (act (0,true) a) ∨
        b = pairReturn (pairReturn (act (0,true) a)) := by unfold harmonic; decide
    rcases enumeration p r h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .start
    · exact .advance .start
    · exact .advance (.advance .start)
    · exact hs
    · exact .advance hs
    · exact .advance (.advance hs)

/-- **Proved:** The actual double leg moves every cross-pair, whereas every
linear action on residue vectors fixes zero. There is no equivariant bijection.
**Intuition:** Identifying the nine pairs with the nine vectors needs an origin
or an affine change of action. -/
@[unconditional]
theorem origin_obstruction :
    (∀ p : Fin 3 × Fin 3,
      let d := TwoLegBridgeAndRomanNormalisation.changeLine ∘ TwoLegBridgeAndRomanNormalisation.flip
      (d (p.1,false),d (p.2,true)) =
        (((pairReturn p).1,false),((pairReturn p).2,true))) ∧
    ∀ T : Cell → Cell, T 0 = 0 →
      ¬ ∃ e : (Fin 3 × Fin 3) ≃ Cell, ∀ p, e (pairReturn p) = T (e p) := by
  refine ⟨by decide, ?_⟩
  rintro T ht ⟨e,h⟩
  obtain ⟨p,hp⟩ := e.surjective 0
  have hh := h p
  rw [hp,ht,← hp] at hh
  exact (show ∀ v, pairReturn v ≠ v by decide) p (e.injective hh)

end

end UniversalRelativityCert.Frontiers.MobiusTriplePairings
