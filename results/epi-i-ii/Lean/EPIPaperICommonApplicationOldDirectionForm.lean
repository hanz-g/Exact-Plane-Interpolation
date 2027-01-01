import EPIPaperICommonApplicationDirectionByTwoLabels
import EPIEllipticMarkedCubicTwoEvaluations

/-! The defining binary form of a marked old direction has the actual determinants as its endpoint values. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies (SpecOf)
open EPI.Incidence.Coble.ProjCoordinates (space ground)
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.MarkLine (linear rationalAt valueAt)
open EPI.Incidence.Coble.PlaneBlowup (ray ray_eq ray_rev)
open EPI.Incidence.Image
open Scheme.IdealSheafData
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {P : SpecOf K ⟶ space K 1}
    {b : SpecOf K ⟶ SpecOf (Polynomial K)}
variable {U V w : Fin 2 → K}
open scoped Matrix
open EPI.Elliptic.MarkedCubic EPI.CobleOppositeRuling
variable (d : Bool → Fin 2 → K) (x : K)

def directionForm : BinaryForm K 1 :=
  interpolate (fun i => wedge (d i) (labelledVector (d false) (d true) x))

theorem direction_form_end :
    endpoint (directionForm d x) =
      fun i => wedge (d i) (labelledVector (d false) (d true) x) :=
  ends_interpolate _

theorem direction_form_value (a b : K) :
    linearValue (directionForm d x) a b = (x*b - a)*wedge (d false) (d true) := by
  rw [directionForm,evaluate_interpolate]
  simp only [labelledVector,wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem direction_form_zero : linearValue (directionForm d x) x 1 = 0 := by
  rw [direction_form_value,mul_one,sub_self,zero_mul]

theorem direction_form_iff (p : wedge (d false) (d true) ≠ 0) (z : K) :
    linearValue (directionForm d x) z 1 = 0 ↔ x = z := by
  rw [direction_form_value,mul_one,mul_eq_zero,or_iff_left p,sub_eq_zero]

end
end EPI.Incidence.Coble.TwoWeights.Applications
