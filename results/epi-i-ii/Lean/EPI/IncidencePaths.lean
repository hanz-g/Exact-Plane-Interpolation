import EPI.IncidenceChecks

/-! The two disjoint alternating paths and the exact fibers of the quadratic pencil on the twenty-two finite marked contacts. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

abbrev Label := Fin 22

/-- Orientation is unimportant for switching branches at a node. -/
def Across (r : Fin 9) (a b : Label) :=
  node r = (a,b) ∨ node r = (b,a)

variable {K : Type*} [Field K] {x : Point K}

def Orbit (x : Point K) (i j : Label) :=
  contact x i * contact x j = 2

def AffineNode (x : Point K) (i : Label) :=
  (Term.atPoint x (X (t i)) / Term.atPoint x (Y (t i)),
   Term.atPoint x (Z (t i)) / Term.atPoint x (Y (t i)))

theorem switches (h : Open x) (s : value system x = 0) {r : Fin 9}
    {a b : Label} (c : Across r a b) : AffineNode x a = AffineNode x b := by
  suffices y : AffineNode x (node r).1 = AffineNode x (node r).2 by
    rcases c with c|c <;> rw [c] at y
    · exact y
    exact y.symm
  have f := (h.chart r).1
  have g := (h.chart r).2
  have e := cross_eq s r
  exact Prod.ext ((div_eq_div_iff f g).mpr (sub_eq_zero.mp e.1))
    ((div_eq_div_iff f g).mpr (sub_eq_zero.mp e.2))

def exchange (i : Label) : Label := ⟨(i.val+11)%22,by omega⟩

theorem orbit_exchange (s : value system x = 0) (i : Label) : Orbit x i (exchange i) := by
  refine Fin.addCases (m:=11) (n:=11) ?_ ?_ i
  · intro j
    have e : exchange (j.castAdd 11) = j.natAdd 11 := by fin_cases j <;> rfl
    rw [e]
    exact orbit_eq s j
  intro j
  have e : exchange (j.natAdd 11) = j.castAdd 11 := by fin_cases j <;> rfl
  rw [e,Orbit,mul_comm]
  exact orbit_eq s j

def quotient (u : K) := (u*u+2)/u

theorem orbit_iff (h : Open x) (s : value system x = 0) (i j : Label) :
    Orbit x i j ↔ exchange i = j := by
  constructor
  · intro v
    apply h.distinct
    exact mul_left_cancel₀ (h.nonzero i) ((orbit_exchange s i).trans v.symm)
  rintro rfl
  exact orbit_exchange s i

theorem fiber_iff (h : Open x) (s : value system x = 0) (i j : Label) :
    quotient (contact x i) = quotient (contact x j) ↔ i=j ∨ exchange i = j := by
  rw [quotient,quotient,div_eq_div_iff (h.nonzero i) (h.nonzero j),
    ← orbit_iff h s,Orbit,← h.distinct.eq_iff,← sub_eq_zero,
    ← sub_eq_zero (a:=contact x i) (b:=contact x j),
    ← sub_eq_zero (a:=contact x i * contact x j) (b:=2),← mul_eq_zero]
  rw [show ∀ a b : K, (a*a+2)*b - (b*b+2)*a = (a-b)*(a*b-2) by intros; ring]

/-- A walk lists each contact in order. The last pair is also a fiber. -/
inductive Walk (x : Point K) : List Label → List (Fin 9) → Prop
  | last {i j} : Orbit x i j → Walk x [i,j] []
  | via {i a b rest r nodes} : Orbit x i a → Across r a b →
      AffineNode x a = AffineNode x b → Walk x (b::rest) nodes →
      Walk x (i::a::b::rest) (r::nodes)

def longPath : List Label := [0,11,19,8,15,4,5,16,20,9,17,6,7,18,14,3]
def shortPath : List Label := [1,12,21,10,13,2]

theorem paths (h : Open x) (s : value system x = 0) :
    Walk x longPath [7,2,0,8,3,1,6] ∧ Walk x shortPath [5,4] := by
  have v {i a b : Label} {rest r nodes} (p : exchange i = a) (q : Across r a b)
      (u : Walk x (b::rest) nodes) : Walk x (i::a::b::rest) (r::nodes) :=
    .via ((orbit_iff h s i a).mpr p) q (switches h s q) u
  constructor
  · unfold longPath
    exact v rfl (.inr rfl) (v rfl (.inr rfl) (v rfl (.inl rfl) (v rfl (.inl rfl)
      (v rfl (.inr rfl) (v rfl (.inl rfl) (v rfl (.inl rfl) (.last (orbit_exchange s 14))))))))
  · unfold shortPath
    exact v rfl (.inl rfl) (v rfl (.inr rfl) (.last (orbit_exchange s 13)))

theorem cover : (longPath ++ shortPath).Nodup ∧ ∀ i : Label, i ∈ longPath ++ shortPath := by
  decide +kernel

end Marked

end
end EPI.Incidence
