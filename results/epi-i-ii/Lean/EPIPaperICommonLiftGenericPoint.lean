import EPI.SeamIntegralFiberPlane
import EPIPaperICommonLiftDenseTest

/-! The prime of the plane equation lifts to the precise divisor on the ten-point blow-up. -/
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


theorem prime_lift (i : Function.Injective v) (r : Prime F) (a : Actual v A F)
    (s : C.ideal = FiberEquation.curve v A.1.toNat F) :
    ∃ y : C.ideal.subscheme,
      down (coordinates v) (C.ideal.subschemeι y) = front K (primePoint r) := by
  let U := outside (coordinates v)
  let x := front K (primePoint r)
  let z : U := ⟨x,IntegralFiber.outside_marks (separate i) r⟩
  have p : z ∈ (C.ideal.comap (plain (coordinates v))).support := by
    rw [s,FiberEquation.curve]
    have q := StrictCurve.on_plain (coordinates v) (FiberEquation.member A.1.toNat F)
    change z ∈ ((StrictCurve.transform (coordinates v)
      (FiberEquation.member A.1.toNat F)).comap (plain (coordinates v))).support
    rw [q,support_comap]
    exact IntegralFiber.prime_mem r (show F.totalDegree = A.1.toNat by rw [← a.degree,Int.toNat_natCast])
  rw [support_comap] at p
  have m : plain (coordinates v) z ∈ C.ideal.support := p
  obtain ⟨y,h⟩ := (show plain (coordinates v) z ∈ Set.range C.ideal.subschemeι from
    (range_subschemeι C.ideal).symm ▸ m)
  refine ⟨y,?_⟩
  rw [h]
  change (plain (coordinates v) ≫ down (coordinates v)) z = _
  rw [plain_down]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.Lift
