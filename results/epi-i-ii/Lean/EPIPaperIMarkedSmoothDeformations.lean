import EPIPaperIMarkedSmoothObstruction

/-! The moving surface associated with a velocity is the same for both conormal extensions. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential

open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.SmoothingWithArcs EPI.Incidence.Coble.Bridge
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPI.PolynomialJet
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}

open EPI.Incidence.Coble.Hartogs EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.PlaneBase EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.TangentBase (Family Reduction)
attribute [local instance] Hartogs.over
variable {R : Type u} [CommRing R]

structure Controlled (v : Ten → K × K) (f s : Bin K)
    (C : Realized K (Hartogs.strict v fast)) (B : Realized K (Hartogs.strict v slow))
    (F : Family v R) : Prop where
  data : ∃ (A : Reduction F.b F.σ v) (P : ∀ w, TangentBase.Slice F A w)
    (L : LiftedLine (fun w => (P w).model.direction) (Hartogs.strict v fast))
    (Q : LiftedLine (fun w => (P w).model.direction) (Hartogs.strict v slow)),
    GeometricControl C B _ L Q v f s ∧
    ReadsClasses C B v f s (familyClass _ L C) (familyClass _ Q B)

theorem controlled [PerfectField K] (C : Realized K (Hartogs.strict v fast))
    (B : Realized K (Hartogs.strict v slow)) (F : Family v R)
    (a : Charts v f s) (m : Function.Surjective (jointMap v f s))
    (u : TangentBase.Matched v f s C B F) : Controlled v f s C B F := by
  constructor
  obtain ⟨A,P,L,Q,j,r⟩ := u.data
  have : ∀ w, IsClosedImmersion (P w).model.direction.j := fun w => (P w).model.isClosed
  exact ⟨A,P,L,Q,MarkedSmooth.obstruction C B (fun w => (P w).model.direction) L Q a m j,r⟩

end
end EPI.Incidence.Coble.MarkedSmooth
