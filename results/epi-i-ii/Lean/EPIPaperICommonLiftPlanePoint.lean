import EPI.SeamIntegralFiberPlane
import EPIPaperICommonLiftGenericPoint

/-! The moving plane projection sends the central marked divisor to the plane by the original coefficient change. -/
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


abbrev MarkedFibre.projection (S : MarkedFibre v b) (C : Realized K (strict v A)) :=
  C.through S.g ≫ down (coordinates b)

theorem MarkedFibre.project_at (S : MarkedFibre v b)
    {x : C.ideal.subscheme} {z : SpecOf (Bin K)}
    (r : down (coordinates v) (C.ideal.subschemeι x) = front K z) :
    S.projection C x = front R (PlaneBase.affine S.σ 2 z) := by
  change (S.g ≫ down (coordinates b)) (C.ideal.subschemeι x) = _
  rw [← S.plane,Scheme.Hom.comp_apply,r]
  change (front K ≫ planeMap S.σ) z = _
  exact congrArg (fun m : SpecOf (Bin K) ⟶ PlaneProj R => m z)
    (PlaneBase.chart S.σ (0 : Fin 3))

theorem Front.on_plane : B.region.domain ≤ S.projection C ⁻¹ᵁ face R 0 :=
  B.region.inside.trans ((C.through S.g).preimage_mono B.plane)

theorem Front.reading_eq (p : Bin K) :
    B.reading p = affineRing (S.projection C) B.on_plane (MvPolynomial.map S.τ p) :=
  at_comp (C.through S.g) (down (coordinates b)) B.region.inside B.plane B.on_plane
    (planeRing R (MvPolynomial.map S.τ p))

end
end EPI.Incidence.Coble.TwoWeights.Lift
