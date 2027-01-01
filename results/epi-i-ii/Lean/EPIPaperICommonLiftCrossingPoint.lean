import EPIPaperICommonOneModel
import EPI.SeamIntegralFiberPlane
import EPIPaperICommonLiftBuildAtlas

/-! The single ordinary crossing of the original strict transforms supplies the reference open for either reading. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R]


open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)

open BlowBase EPI.ActualNormalConnecting
open Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open EPI.PolynomialJet
attribute [local instance] Hartogs.over
attribute [local instance 2100] Field.toCommRing

open EPI.ActualNormalConnecting.Realized
open CentralJets
open EPI.ExtRow
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
variable {K : Type u} [Field K] {v : Ten → K × K} {b : Ten → R × R}
  {A D₀ : Div} {F : Bin K} {w : TestRow A → K}

variable {S : MarkedFibre v b} {C : Realized K (strict v A)}

open Scheme.IdealSheafData
open IntegralFiber (primePoint)

variable {A' : Div} {F' : Bin K} {C' : Realized K (strict v A')}


open Cusp

theorem meet_at {C : Realized K (strict v fast)} {B : Realized K (strict v slow)}
    {f s : Bin K} {P : Fin 2 → K}
    (x : C.ideal = FiberEquation.curve v 67 f) (y : B.ideal = FiberEquation.curve v 6 s)
    (u : Crossing.One v 67 f 6 s P) (w : MarkedMeet.Crossing v f s P) :
    MeetsAway C B := by
  obtain ⟨t,r,l,_,e,_⟩ := u
  exact ⟨P,t,w.1,r,l,by rw [x,y]; exact e⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
