import EPI.CuspExpansion

/-! The eighteen finite branches, ordered by the original incidence. Divisibility is obtained from actual parameter values, using the projective scaling at each node. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

def systemClass (d m n : ℕ) : Div := (d,fun i => if i=0 then m else n)

theorem first_order (t : f ∈ sections v (systemClass d m n)) :
    f ∈ markedIdeal (v 0) ^ m := by
  simpa [ordersOf,systemClass] using (mem_sections.mp t).2 0

theorem other_order (t : f ∈ sections v (systemClass d m n)) {j : Ten} (l : j ≠ 0) :
    f ∈ markedIdeal (v j) ^ n := by
  simpa [ordersOf,systemClass,l] using (mem_sections.mp t).2 j

theorem slope_site (x : Point K) (j : Ten) (i : Fin 2) :
    markCoordinate (site x j) i = pointOn x j i.succ / pointOn x j 0 := by
  fin_cases i <;> rfl

theorem origin_divides (e : FieldOfDefinition →+* K) (j : Ten) (b : Bool) (i : Fin 2) :
    vanishAt (branch (point e) (ordered j,b)) ∣ pull (point e) (originAt (site (point e) j) i) := by
  let w := branch (point e) (ordered j,b)
  have t := parameter_mark (opens e) (point_solves e) (ordered j,b)
  have z : Parallel (atPair (point e) w) (pointOn (point e) j) := by
    rw [actual_node];exact t
  have r : eval w (pull (point e) (originAt (site (point e) j) i)) = 0 := by
    rw [pull_at,originAt,map_sub,map_mul,eval_X,eval_X,eval_C,slope_site,sub_eq_zero,
      div_mul_eq_mul_div,eq_div_iff (chart e j)]
    exact (z i.succ 0).trans (mul_comm _ _)
  have u := pull_hom (point e) (origin_hom (site (point e) j) i)
  obtain ⟨a,_,s⟩ := Torsion.point_factor (d:=5) (branch_ne _ _) u r
  exact ⟨a,s.symm⟩

abbrev Pairs := Fin 9 × Bool

def spot (x : Point K) (u : Pairs) := branch x (some u.1,u.2)
def linear (x : Point K) (u : Pairs) := vanishAt (spot x u)

theorem finite_order (e : FieldOfDefinition →+* K) (u : Pairs)
    (h : F.IsHomogeneous d) (t : affine F ∈ sections (site (point e)) (systemClass d m n)) :
    linear (point e) u ^ n ∣ pull (point e) F := by
  obtain ⟨j,l⟩ := reordered.surjective (some u.1)
  have a : j ≠ 0 := fun z => by subst j;change none = some u.1 at l;contradiction
  apply branch_order h (other_order t a)
  intro i
  rw [linear,spot,← l]
  exact origin_divides e j _ _

end
end EPI.Incidence.Coble.Cusp
