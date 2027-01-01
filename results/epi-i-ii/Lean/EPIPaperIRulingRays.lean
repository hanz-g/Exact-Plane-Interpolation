import EPIPaperIRulingReadLabel

/-! Primitive phrasings of the two residual equations for local algebras. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.ModifiedChart
open EPI.Incidence.Coble.BridgeProduct
open EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.LabelFrame
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees
open Polynomial
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type u} [CommRing A] [CommRing B] {x y z : A}
variable {ρ : Plane K →+* A}

open EPI.Incidence.Coble.Moments
open EPI.PolynomialJet Bridge
variable {e : FieldOfDefinition →+* K} {F : Expansion K 11} {E : Expansion K 1}
variable {a b : K} {γ : Bin K →+* A}

def fastRay (e : FieldOfDefinition →+* K) (F : Expansion K 11) (E : Expansion K 1)
    (a b : K) (γ : Bin K →+* A) (j : Fin 11) : A × A :=
  direction (matrix e F E a b γ) (γ (MvPolynomial.C (parameters (point e) j)))

def slowRay (e : FieldOfDefinition →+* K) (F : Expansion K 11) (E : Expansion K 1)
    (a b : K) (γ : Bin K →+* A) (_ : Fin 1) : A × A :=
  pole (matrix e F E a b γ)

theorem connected [IsLocalRing A] (z : A) (h : IsIdempotentElem z) : z = 0 ∨ z = 1 := by
  change z*z = z at h
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self z with u|u
  · exact .inr (u.mul_left_cancel (h.trans (mul_one z).symm))
  left
  apply u.mul_left_cancel
  rw [sub_mul,one_mul,h,sub_self,mul_zero]

theorem fast_of_area (p : Active e F E a b γ) {j : Fin 11}
    (h : NewtonFrame.area (x,y) (fastRay e F E a b γ j) = 0) :
    ModelPoint F (ProjectiveRows.closed γ) x y := by
  rw [fastRay,area_direction,neg_eq_zero,NewtonFrame.section_value] at h
  rw [p.fast,p.tests.fast]
  exact Finset.prod_eq_zero (Finset.mem_univ j) h

theorem fast_area [CharZero K] [IsLocalRing A] (p : Active e F E a b γ) (l : IsCoprime x y)
    (h : ModelPoint F (ProjectiveRows.closed γ) x y) :
    ∃! j, NewtonFrame.area (x,y) (fastRay e F E a b γ j) = 0 := by
  simp only [fastRay,area_direction,neg_eq_zero]
  exact actual_fast p connected l h

theorem slow_area (p : Active e F E a b γ) (j : Fin 1) :
    ModelPoint E (ProjectiveRows.closed γ) x y ↔
      NewtonFrame.area (x,y) (slowRay e F E a b γ j) = 0 := by
  rw [p.slow,p.tests.slow,slowRay,area_pole]

end
end EPI.Incidence.Coble.RulingPoint
