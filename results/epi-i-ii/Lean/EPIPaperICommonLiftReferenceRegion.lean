import EPI.SeamIntegralFiberPlane
import EPIPaperICommonLiftUnmarkedProjection

/-! The marked intersection singles out one affine reference neighborhood. Its support is the only incidence input to this construction. -/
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


open TopologicalSpace

def MeetsAway (C : Realized K (strict v A)) (C' : Realized K (strict v A')) : Prop :=
  ∃ (P : Fin 2 → K) (t : SpecOf K ⟶ Surface (coordinates v)),
    (∀ i, P ≠ markCoordinate (v i)) ∧ IsClosedImmersion t ∧
    t ≫ down (coordinates v) = markedPoint P ∧ C.ideal ⊔ C'.ideal = t.ker

theorem MeetsAway.symm (m : MeetsAway C C') : MeetsAway C' C := by
  obtain ⟨P,t,a,u,p,k⟩ := m
  exact ⟨P,t,a,u,p,(sup_comm _ _).trans k⟩

theorem MeetsAway.locate (m : MeetsAway C C') (S : MarkedFibre v b) :
    ∃ B : Front S C, Nonempty B.region.domain ∧
      ((traceIdeal C C'.ideal).support : Set C.ideal.subscheme) ⊆ B.region.domain := by
  obtain ⟨P,t,a,u,p,k⟩ := m
  obtain ⟨x,z,h,l⟩ := one_support t k
  have d : down (coordinates v) (C.ideal.subschemeι x) = markedPoint P z := by
    rw [h]
    exact congrArg (fun r : SpecOf K ⟶ ProjectiveMarks.Plane K => r z) p
  let U := (down (coordinates b) ⁻¹ᵁ face R 0) ⊓
    (down (coordinates b) ⁻¹ᵁ outside (coordinates b))
  have g : x ∈ (C.through S.g) ⁻¹ᵁ U := S.regular_point a d
  obtain ⟨V,e,r,i⟩ := Opens.isBasis_iff_nbhd.mp C.ideal.subscheme.isBasis_affineOpens g
  let B : Front S C := ⟨U,inf_le_left,inf_le_right,V,e,i⟩
  exact ⟨B,⟨x,r⟩,fun y hy => (l y hy).symm ▸ r⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
