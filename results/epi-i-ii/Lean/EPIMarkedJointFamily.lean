import EPIMotionLiftedLine
import EPIJointConormalRow

/-! One central inclusion and the same slice for the two boundary maps. -/
namespace EPI.Incidence.Coble.TangentBase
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
variable {F : Family v R} {A : Reduction F.b F.σ v} (P : ∀ w, Slice F A w)

open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees Cusp Bridge SmoothingWithArcs EPIShared.ActualAtSitesMatrix
attribute [local instance] Hartogs.over

variable {f s : Bin K} (C : Realized K (strict v fast)) (B : Realized K (strict v slow))

theorem joint_slices (a : Actual v fast f) (b : Actual v slow s)
    (h : Controls C B v f s) :
    ∃ (L : LiftedLine (fun w => (P w).model.direction) (strict v fast))
      (Q : LiftedLine (fun w => (P w).model.direction) (strict v slow)),
      Joint C B v f s _ L Q := by
  have := A.closed F.onto
  have := CentreCohomology.integral (separate F.distinct)
  have : ∀ w, IsClosedImmersion (P w).model.direction.j := fun w => (P w).model.isClosed
  obtain ⟨L,m⟩ := lifted P fast
  obtain ⟨Q,n⟩ := lifted P slow
  exact ⟨L,Q,joint_of C B (fun w => (P w).model.direction) L Q (fun l : Form K => l)
    (A.generated F.onto F.ker) (fun w => (P w).evaluates)
    (fun w t => (m C w).mp t f a.mem) (fun w t => (n B w).mp t s b.mem) h⟩

end
end EPI.Incidence.Coble.TangentBase
