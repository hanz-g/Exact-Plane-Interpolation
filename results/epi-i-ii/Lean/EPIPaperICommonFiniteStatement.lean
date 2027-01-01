import EPIPaperICommonFiniteComplete

/-! The two initial forms on the marked surface of Proposition 2.1, retaining all finite contact orders. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential

open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge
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

open MarkedSmooth (Charts BothRows obstruction both_rows)


open SmoothingWithArcs CentralJets
attribute [local instance] overClosed


def InitialForms (v : Ten → K × K) (f s : Bin K) : Prop :=
  ∃ (m : Function.Injective v) (C : Realized K (Hartogs.strict v fast))
      (B : Realized K (Hartogs.strict v slow)) (X : Actual v fast f) (G : Actual v slow s),
    C.ideal = curve v 67 f ∧ B.ideal = curve v 6 s ∧
    (planeEquiv m fast C.section₀).val = f ∧ (planeEquiv m slow B.section₀).val = s ∧
    IsIntegral C.ideal.subscheme ∧ IsIntegral B.ideal.subscheme ∧ MeetsAway C B ∧
    BothInitialForms C B (TangentBase.simultaneous m) m X G


theorem GeometricPair.initial [Infinite K] (h : GeometricPair v f s)
    (cop : IsRelPrime f s) : InitialForms v f s := by
  obtain ⟨m,C,B,X,Y,x,y,u,w,hc,hb,k,r⟩ := h
  exact ⟨m,C,B,X,Y,x,y,u,w,hc,hb,k,r.initial cop⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
