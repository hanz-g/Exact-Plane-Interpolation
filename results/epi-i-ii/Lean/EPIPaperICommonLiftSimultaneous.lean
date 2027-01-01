import EPIMotionLiftedLine

/-! Retain the moving strict transforms in the actual simultaneous line, before any velocity is chosen. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
open TangentBase
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

variable {R : Type u} [CommRing R]
variable {F : TangentBase.Family v R} {A : Reduction F.b F.σ v} (P : ∀ w, TangentBase.Slice F A w)

open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
attribute [local instance] Hartogs.over


theorem with_lines (a : Div) :
    ∃ L : LiftedLine (fun w => (P w).model.direction) (strict v a),
    (∀ w, L.N w = markedLine (separate_motion F.distinct w) a) ∧
    ∀ (C : Realized K (strict v a)) (w : Motion K),
      extendsIn _ L C w ↔ ∀ f ∈ sections v a, Normal.Lift v a f w := by
  obtain ⟨u,-⟩ := strict_change F.σ F.sep (separate F.distinct) A.i A.plane F.atCentre a
  choose k _ using fun w => strict_change (F.eval w) F.sep (separate_motion F.distinct w)
    (P w).model.f (P w).plane (F.atVector w) a
  let L : LiftedLine (fun w => (P w).model.direction) (strict v a) :=
    ⟨markedLine F.sep a,u,fun w => markedLine (separate_motion F.distinct w) a,fun w => (k w).symm⟩
  exact ⟨L,fun _ => rfl,fun C w => rigid_lift_iff w F.distinct (P w).model.j (P w).centralPlane C (L.onSlice w)⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
