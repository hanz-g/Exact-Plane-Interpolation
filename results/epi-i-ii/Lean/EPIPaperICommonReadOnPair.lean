import EPIPaperICommonReadJoint

/-! Apply the construction to the very two curves cut out in the algebraic smoothing. -/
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


def GeometricPair (v : Ten → K × K) (f s : Bin K) : Prop :=
  ∃ (m : Function.Injective v) (C : Realized K (Hartogs.strict v fast))
      (B : Realized K (Hartogs.strict v slow)) (X : Actual v fast f) (G : Actual v slow s),
    C.ideal = curve v 67 f ∧ B.ideal = curve v 6 s ∧
    (planeEquiv m fast C.section₀).val = f ∧ (planeEquiv m slow B.section₀).val = s ∧
    IsIntegral C.ideal.subscheme ∧ IsIntegral B.ideal.subscheme ∧ MeetsAway C B ∧
    Paired C B (TangentBase.simultaneous m) m X G

theorem on_pair [CharZero K] {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}
    (H : LocalModel e v f s P Z) (l : Numerical v f s)
    (o : Crossing.One v 67 f 6 s P) (a : MarkedMeet.Crossing v f s P) :
    GeometricPair v f s := by
  obtain ⟨m,C,B,p,q,r,u,w⟩ := l.pair.matched
  have k := meet_at p q o a
  exact ⟨m,C,B,H.fast_smooth.actual,H.smooth.actual,p,q,r,u,
    integral_actual m H.fast_smooth.actual C H.fast_prime,
    integral_actual m H.smooth.actual B H.slow_prime,k,
    paired C B _ m _ _ H.charts H.onto H.fast_prime H.slow_prime H.separate.1 k r u
      (all_frames H) w⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
