import EPIPaperICommonRealizedTests

/-! The curves used in the specialization argument are literally the ideals from the numerical statement of Proposition 2.1. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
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

def InitialTests (v : Ten → K × K) (f s : Bin K) : Prop :=
  ∃ (m : Function.Injective v) (C : Realized K (Hartogs.strict v fast))
      (B : Realized K (Hartogs.strict v slow)) (X : Actual v fast f) (G : Actual v slow s),
    C.ideal = curve v 67 f ∧ B.ideal = curve v 6 s ∧
    (planeEquiv m fast C.section₀).val = f ∧ (planeEquiv m slow B.section₀).val = s ∧
    HigherTests C B (TangentBase.simultaneous m) m X G

theorem initial_tests [CharZero K] {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}
    (H : LocalModel e v f s P Z) (l : Numerical v f s) : InitialTests v f s := by
  obtain ⟨m,C,B,p,q,r,u,w⟩ := l.pair.matched
  exact ⟨m,C,B,H.fast_smooth.actual,H.smooth.actual,p,q,r,u,
    higher_tests C B _ m _ _ H.charts H.onto H.fast_prime H.separate.1 w⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
