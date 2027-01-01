import EPIMarkedJointFamily
import EPIMarkedConormalControl
import EPITwoConormalTests

/-! Both central equations, both actual boundary classes, one family. -/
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

open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees Cusp Bridge SmoothingWithArcs EPIShared.ActualAtSitesMatrix
attribute [local instance] Hartogs.over

variable {f s : Bin K} (C : Realized K (strict v fast)) (B : Realized K (strict v slow))

structure Matched (v : Ten → K × K) (f s : Bin K)
    (C : Realized K (strict v fast)) (B : Realized K (strict v slow)) (F : Family v R) : Prop where
  data : ∃ (A : Reduction F.b F.σ v) (P : ∀ w, Slice F A w)
    (L : LiftedLine (fun w => (P w).model.direction) (strict v fast))
    (Q : LiftedLine (fun w => (P w).model.direction) (strict v slow)),
    Joint C B v f s _ L Q ∧ ReadsClasses C B v f s (familyClass _ L C) (familyClass _ Q B)

theorem matched_on (F : Family v R) (a : Actual v fast f) (b : Actual v slow s)
    (h : AllFrames v f s) : Matched v f s C B F := by
  constructor
  obtain ⟨A⟩ := reduce_to F.sep F.atCentre
  let P := fun w => Classical.choice (slice F A w)
  obtain ⟨L,Q,u⟩ := joint_slices P C B a b (control F.distinct h C B)
  exact ⟨A,P,L,Q,u,read_classes C B _ L Q u⟩

def ConormalPair (v : Ten → K × K) (f s : Bin K) : Prop :=
  ∃ (e : Function.Injective v) (C : Realized K (strict v fast)) (B : Realized K (strict v slow)),
    (planeEquiv e fast C.section₀).val = f ∧ (planeEquiv e slow B.section₀).val = s ∧
    Matched v f s C B (TangentBase.simultaneous e)

theorem conormal_pair (e : Function.Injective v) (a : Actual v fast f) (b : Actual v slow s)
    (r : h0 v fast = 1) (t : h0 v slow = 1) (h : AllFrames v f s) : ConormalPair v f s := by
  obtain ⟨X,hX⟩ := realize_equation e a r
  obtain ⟨Y,hY⟩ := realize_equation e b t
  exact ⟨e,X,Y,hX,hY,matched_on X Y _ a b h⟩

end
end EPI.Incidence.Coble.TangentBase
