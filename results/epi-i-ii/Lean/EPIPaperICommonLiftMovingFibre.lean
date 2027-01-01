import EPIPaperICommonLiftChosenVelocity
import EPIPaperICommonLiftOnMovingBlowup
import EPIPaperICommonLiftPlaneRepresentative
import EPI.SeamIntegralFiberPlane
import EPIPaperICommonLiftBuildAtlas

/-! The simultaneous first-order slice provides the marked fibre and its equation parameter. -/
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

attribute [local instance 2600] markedRing
open TangentBase
variable {K : Type u} [Field K] {v : Ten → K × K}
variable {G : Family v R} {ρ : Reduction G.b G.σ v} (P : ∀ w, TangentBase.Slice G ρ w)
variable {A A' : Div} {f s : Bin K} {C : Realized K (strict v A)}
  {C' : Realized K (strict v A')}


theorem eps_remainder (x : D K) :
    ∃ y, x = liftK K (residue K x) + DualNumber.eps * y := by
  refine ⟨liftK K x.snd,TrivSqZeroExt.ext ?_ ?_⟩
  · change x.fst = x.fst + 0 * _
    rw [zero_mul,add_zero]
  change x.snd = 0 + (0 * _ + 1 * _)
  rw [zero_mul,zero_add,zero_add,one_mul]
  rfl

def over_motion (w : Motion K) (i : Function.Injective v)
    (j : Surface (Hartogs.coordinates v) ⟶ Surface (Hartogs.coordinates (movingSites v w)))
    (e : down (Hartogs.coordinates v) ≫ planeMap (residue K) = j ≫ down (Hartogs.coordinates (movingSites v w)))
    (z : j.appTop (parameter (movingSites v w) DualNumber.eps) = 0) :
    MarkedFibre v (movingSites v w) :=
  ⟨i,separate_motion i w,residue K,liftK K,rfl,DualNumber.eps,eps_remainder,
    coordinates_residue v w,j,e,z⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
