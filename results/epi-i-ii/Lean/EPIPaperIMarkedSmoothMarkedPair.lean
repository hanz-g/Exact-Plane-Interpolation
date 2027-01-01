import EPIPaperIMarkedSmoothDeformations

/-! A single pair bears the Picard classes, surface pairings and the conormal obstruction maps on each smooth germ. -/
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

open EPI.Incidence.Coble.FiberEquation (curve)
open EPI.Incidence.Coble.LocalDisk (LocalModel)
open EPI.Incidence.Coble.SectionCurve (Numerical)
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FastCurve
attribute [local instance 2100] Field.toCommRing

structure Deformations (v : Ten → K × K) (f s : Bin K) : Prop where
  frame : Transverse.general v
  charts : Charts v f s
  meet : Meets v f s
  curves : ∃ (m : Function.Injective v) (C : Realized K (Hartogs.strict v fast))
      (B : Realized K (Hartogs.strict v slow)),
    C.ideal = curve v 67 f ∧ B.ideal = curve v 6 s ∧
    (planeEquiv m fast C.section₀).val = f ∧ (planeEquiv m slow B.section₀).val = s ∧
    Controlled v f s C B (TangentBase.simultaneous m)

theorem deformations [CharZero K] {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}
    (H : LocalModel e v f s P Z) (l : Numerical v f s) : Deformations v f s := by
  obtain ⟨m,C,B,p,q,r,u,w⟩ := l.pair.matched
  obtain ⟨_,_,_,_,a⟩ := H.charts (Fin.castLEEmb (by decide))
  exact ⟨projective_frame H.rigid.1.marks,H.charts,meets a H.onto,
    m,C,B,p,q,r,u,controlled C B _ H.charts H.onto w⟩

end
end EPI.Incidence.Coble.MarkedSmooth
