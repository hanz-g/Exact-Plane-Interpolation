import EPI.SeamIntegralFiberPlane
import EPIPaperICommonLiftTraceIdeal

/-! On any nonempty front containing the intersection, a prime equation gives every hypothesis for the jet atlas. -/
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
variable {R : Type u} [CommRing R] {d : ℕ}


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

variable (X : EquationData S C F w) (B : Front S C)

variable [IsIntegral (Surface (coordinates v))]
  {A' : Div} {F' : Bin K} (C' : Realized K (strict v A'))
  (h : (planeEquiv S.distinct A' C'.section₀).val = F')


include h in
theorem Front.trace :
    B.φ X (res F F') ∈ (traceIdeal C C'.ideal).ideal ⟨B.region.domain,B.region.affine⟩ := by
  have u := reference_zero S.distinct S.σ S.τ S.retract S.sep S.g S.plane (S.line A')
    (S.square A') B.plane B.clean C' le_rfl h
  exact trace_mem S.g C.ideal C'.ideal ⟨B.region.domain,B.region.affine⟩ B.region.inside
    (affineRing (down (coordinates b)) B.plane (MvPolynomial.map S.τ F')) u

include h in
theorem Front.complete [IsIntegral C.ideal.subscheme] (p : Prime F)
    (k : C.ideal = FiberEquation.curve v A.1.toNat F)
    (l : Nonempty B.region.domain)
    (c : ((traceIdeal C C'.ideal).support : Set C.ideal.subscheme) ⊆ B.region.domain) :
    B.Reads X C' F' :=
  ⟨l,B.faithful X l p k,c,B.trace X C' h⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
