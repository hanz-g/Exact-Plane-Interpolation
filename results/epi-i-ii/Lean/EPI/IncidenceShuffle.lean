import EPI.IncidenceSeed

/-! Frobenius preserves the incidence system up to a permutation of contacts and two row signs. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

/-- The permutation on parameters induced by θ ↦ −θ at the starting point. -/
def frob : Index → Index :=
  ![0,1,2,3,4,5,6,7,8,9,10,14,13,12,11,28,20,26,19,18,16,32,25,24,23,22,17,31,15,30,29,27,21]

theorem frob_left (i : Fin 11) : frob (i.castAdd 22) = i.castAdd 22 := by
  fin_cases i <;> rfl

theorem frob_twice (i : Index) : frob (frob i) = i := by
  fin_cases i <;> rfl

variable {R : Type*} [CommRing R]

private theorem flip_difference {x y : R} (h : x-y = 0) : y-x = 0 :=
  sub_eq_zero.mpr (sub_eq_zero.mp h).symm

private theorem flip_product {x y z : R} (h : x*y-z = 0) : y*x-z = 0 :=
  (congrArg (· - z) (mul_comm y x)).trans h

/-- The last node reverses orientation. Three of the free orbits
have their representative exchanged with the partner. -/
theorem shuffle {x : Point R} (h : value system x = 0) :
    value system (x ∘ frob) = 0 := by
  funext i
  fin_cases i
  · exact congrFun h 3
  · exact congrFun h 2
  · exact congrFun h 1
  · exact congrFun h 0
  · exact congrFun h 10
  · exact congrFun h 11
  · exact congrFun h 8
  · exact congrFun h 9
  · exact congrFun h 6
  · exact congrFun h 7
  · exact congrFun h 4
  · exact congrFun h 5
  · exact congrFun h 14
  · exact congrFun h 15
  · exact congrFun h 12
  · exact congrFun h 13
  · exact congrFun h 18
  · exact congrFun h 19
  · exact congrFun h 16
  · exact congrFun h 17
  · exact flip_difference (congrFun h 20)
  · exact flip_difference (congrFun h 21)
  · exact congrFun h 25
  · exact congrFun h 24
  · exact congrFun h 23
  · exact congrFun h 22
  · exact flip_product (congrFun h 28)
  · exact congrFun h 31
  · exact flip_product (congrFun h 26)
  · exact congrFun h 30
  · exact congrFun h 29
  · exact congrFun h 27
  · exact flip_product (congrFun h 32)

theorem conjugate {x : Point (Quad R)} (h : value system x = 0) :
    value system (starRingEnd (Quad R) ∘ x ∘ frob) = 0 := by
  rw [← value_map,shuffle h]
  exact funext fun _ => map_zero _

theorem frob_start : starRingEnd k ∘ start ∘ frob = start := by
  funext i
  fin_cases i <;> rfl

end Marked

end
end EPI.Incidence
