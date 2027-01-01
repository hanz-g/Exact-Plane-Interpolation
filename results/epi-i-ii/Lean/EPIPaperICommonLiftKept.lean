import EPIMarkedJointFamily
import EPIPaperICommonLiftSimultaneous

/-! The two jet tests on identified moving marked bundles. -/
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
open EPIOneMarkedRees Cusp Bridge SmoothingWithArcs EPIShared.ActualAtSitesMatrix
attribute [local instance] Hartogs.over


variable {f s : Bin K} (C : Realized K (strict v fast)) (B : Realized K (strict v slow))


theorem marked_joint (a : Actual v fast f) (b : Actual v slow s)
    (h : Controls C B v f s) :
    ∃ (L : LiftedLine (fun w => (P w).model.direction) (strict v fast))
      (Q : LiftedLine (fun w => (P w).model.direction) (strict v slow)),
      (∀ w, L.N w = markedLine (separate_motion F.distinct w) fast) ∧
      (∀ w, Q.N w = markedLine (separate_motion F.distinct w) slow) ∧
      Joint C B v f s _ L Q := by
  have := A.closed F.onto
  have := CentreCohomology.integral (separate F.distinct)
  have : ∀ w, IsClosedImmersion (P w).model.direction.j := fun w => (P w).model.isClosed
  obtain ⟨L,x,m⟩ := with_lines P fast
  obtain ⟨Q,y,n⟩ := with_lines P slow
  exact ⟨L,Q,x,y,joint_of C B (fun w => (P w).model.direction) L Q (fun l : Form K => l)
    (A.generated F.onto F.ker) (fun w => (P w).evaluates)
    (fun w t => (m C w).mp t f a.mem) (fun w t => (n B w).mp t s b.mem) h⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
