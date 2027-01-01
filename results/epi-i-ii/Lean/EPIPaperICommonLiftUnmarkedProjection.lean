import EPI.SeamIntegralFiberPlane
import EPIPaperICommonLiftOneSupport

/-! An unmarked affine point of the central plane is still in the ordinary front open of the moving plane. -/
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

variable (X : EquationData S C F w) (B : Front S C)


variable {P : Fin 2 → K} (avoids : ∀ i, P ≠ markCoordinate (v i))
include avoids in
theorem away_at (i : Function.Injective v) (x : SpecOf K) :
    markedPoint P x ∈ outside (coordinates v) := by
  change markedPoint P x ∉ ((centre (coordinates v)).support : Set (ProjectiveMarks.Plane K))
  rw [ProjectiveMarks.support (separate i),Set.mem_iUnion]
  rintro ⟨j,t⟩
  obtain ⟨k,u⟩ := Function.ne_iff.mp (avoids j)
  have n : Apart P (coordinates v j) :=
    ⟨k,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm u))⟩
  exact Set.disjoint_left.mp (ProjectiveMarks.disjoint n) (Set.mem_range_self x) t

include avoids in
theorem MarkedFibre.regular_point (S : MarkedFibre v b)
    {x : C.ideal.subscheme} {z : SpecOf K}
    (r : down (coordinates v) (C.ideal.subschemeι x) = markedPoint P z) :
    S.projection C x ∈ face R 0 ∧ S.projection C x ∈ outside (coordinates b) := by
  constructor
  · have k := S.project_at (z:=atMark P z) r
    rw [k]
    exact top_le_xZeroParameterization_preimage R (show _ ∈ ⊤ from trivial)
  change (S.g ≫ down (coordinates b)) (C.ideal.subschemeι x) ∈ _
  rw [← S.plane,Scheme.Hom.comp_apply,r]
  change markedPoint P z ∈ PlaneBase.project S.σ 2 ⁻¹ᵁ outside (coordinates b)
  rw [← PlaneBase.support_change S.σ S.sep,S.centres]
  exact away_at avoids S.distinct z

end
end EPI.Incidence.Coble.TwoWeights.Lift
