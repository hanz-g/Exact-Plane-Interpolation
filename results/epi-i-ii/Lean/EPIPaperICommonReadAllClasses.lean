import EPIPaperICommonLiftVelocityReading

/-! Every class, including the split class, has a fixed reading for all divisor twists. -/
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


variable {i : Function.Injective v} {A B : Div}
  {C : Realized K (Hartogs.strict v A)} {G : Realized K (Hartogs.strict v B)}
  {a : Actual v A f}

def AllReadings (i : Function.Injective v) (C : Realized K (Hartogs.strict v A))
    (G : Realized K (Hartogs.strict v B)) (a : Actual v A f) (s : Bin K)
    (g : C.group → Coker v A) : Prop :=
  ∀ r, Reading i C G a s (g r) r

theorem read_all (g : C.group ≃ₗ[K] Coker v A) (j : Motion K → C.group)
    (o : Function.Surjective (differential v A f))
    (e : ∀ w, g (j w) = differential v A f w)
    (h : ∀ w, Reading i C G a s (differential v A f w) (j w)) :
    AllReadings i C G a s g := by
  intro r
  obtain ⟨w,u⟩ := o (g r)
  have y := h w
  rwa [u,g.injective ((e w).trans u)] at y

theorem projected_onto (h : Function.Surjective (jointMap v f s)) :
    Function.Surjective (differential v fast f) ∧ Function.Surjective (differential v slow s) := by
  constructor
  · intro r
    obtain ⟨w,u⟩ := h (r,0)
    exact ⟨w,congrArg Prod.fst u⟩
  intro r
  obtain ⟨w,u⟩ := h (0,r)
  exact ⟨w,congrArg Prod.snd u⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
