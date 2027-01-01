import EPIPaperIRulingSplit

/-! An arbitrary active frame evaluates the intrinsic labels at every rational specialization. -/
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

variable {δ : Bin K →+* K}

def toFrame (p : Active e F E a b δ) : FastContacts.Frame K :=
  let T := matrix e F E a b δ
  ⟨T.s,T.r,T.q,T.t,p.tests.det.ne_zero⟩

theorem by_frame (p : Active e F E a b δ) (h : ∀ t, δ (MvPolynomial.C t) = t) :
    Reads e F E (ProjectiveRows.closed δ) (toFrame p) := by
  constructor
  · intro x y
    rw [p.fast,p.tests.fast,productAt,Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ,true_and,Function.comp_apply,RingHom.comp_apply,h,sub_eq_zero]
    rfl
  intro x y
  rw [p.slow,p.tests.slow]
  rfl

theorem ray_tag [CharZero K] (p : Active e F E a b δ) (h : ∀ t, δ (MvPolynomial.C t) = t)
    (x y : K) (j : Fin 11) :
    Tagged e F E (ProjectiveRows.closed δ) x y j ↔
      NewtonFrame.area (x,y) (fastRay e F E a b δ j) = 0 := by
  rw [tag_iff (by_frame p h),fastRay,area_direction,neg_eq_zero,NewtonFrame.section_value,
    h,sub_eq_zero]
  rfl

end
end EPI.Incidence.Coble.RulingPoint
