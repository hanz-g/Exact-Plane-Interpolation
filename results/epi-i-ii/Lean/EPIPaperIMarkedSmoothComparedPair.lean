import EPIPaperIMarkedSmoothAllBases

/-! The same central curves and the same tangent family give both compared conormal rows and the smooth germs. -/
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

structure ComparedPair (v : Ten → K × K) (f s : Bin K)
    (C : Realized K (Hartogs.strict v fast)) (B : Realized K (Hartogs.strict v slow))
    (F : Family v R) : Prop where
  data : ∃ (A : Reduction F.b F.σ v) (P : ∀ w, TangentBase.Slice F A w)
    (L : LiftedLine (fun w => (P w).model.direction) (Hartogs.strict v fast))
    (Q : LiftedLine (fun w => (P w).model.direction) (Hartogs.strict v slow)),
    BothRows C B _ L Q v f s ∧
    ReadsClasses C B v f s (familyClass _ L C) (familyClass _ Q B)

theorem compared_pair (C : Realized K (Hartogs.strict v fast))
    (B : Realized K (Hartogs.strict v slow)) (F : Family v R)
    (u : Controlled v f s C B F) : ComparedPair v f s C B F := by
  constructor
  obtain ⟨A,P,L,Q,j,r⟩ := u.data
  have : ∀ w, IsClosedImmersion (P w).model.direction.j := fun w => (P w).model.isClosed
  have := CentreCohomology.integral (Hartogs.separate F.distinct)
  exact ⟨A,P,L,Q,both_rows C B (fun w => (P w).model.direction) L Q j,r⟩

structure MarkedConclusion (v : Ten → K × K) (f s : Bin K) : Prop where
  tests : MarkedTests v f s
  curves : ∃ (m : Function.Injective v) (C : Realized K (Hartogs.strict v fast))
      (B : Realized K (Hartogs.strict v slow)),
    C.ideal = curve v 67 f ∧ B.ideal = curve v 6 s ∧
    (planeEquiv m fast C.section₀).val = f ∧ (planeEquiv m slow B.section₀).val = s ∧
    ComparedPair v f s C B (TangentBase.simultaneous m)

theorem marked_conclusion [PerfectField K] (b : MarkedBase v f s) :
    MarkedConclusion v f s := by
  obtain ⟨m,C,B,x,y,p,q,a⟩ := b.deforms.curves
  exact ⟨marked_tests b,m,C,B,x,y,p,q,compared_pair C B _ a⟩

end
end EPI.Incidence.Coble.MarkedSmooth
