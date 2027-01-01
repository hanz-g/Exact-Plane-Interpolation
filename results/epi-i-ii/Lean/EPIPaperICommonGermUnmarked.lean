import EPIPaperICommonGermPlane

/-! The full formal branch lies off all ten centres, by its closed point. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}


open IsLocalRing
open BlowBase (coordsOf)

theorem centre_image : centre S (closedPoint S) = closedPoint (PowerSeries S) := by
  have : IsLocalHom (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=S))).hom :=
    IsLocalHom.of_surjective _ (fun x => ⟨PowerSeries.C x,PowerSeries.constantCoeff_C _⟩)
  exact Spec_closedPoint

theorem in_open {Z : Scheme.{u}} (g : SpecOf (PowerSeries S) ⟶ Z)
    {U : Z.Opens} (k : Set.range (centre S ≫ g) ⊆ Set.range U.ι) :
    Set.range g ⊆ Set.range U.ι := by
  obtain ⟨x,e⟩ := k (Set.mem_range_self (f:=⇑(centre S ≫ g)) (closedPoint S))
  change U.ι x = g (centre S (closedPoint S)) at e
  rw [centre_image] at e
  have h : closedPoint (PowerSeries S) ∈ g ⁻¹ᵁ U := by
    change g _ ∈ U
    rw [← e]
    exact x.2
  have s : g ⁻¹ᵁ U = ⊤ := closed_point_mem_iff.mp h
  rintro _ ⟨z,rfl⟩
  refine ⟨⟨g z,?_⟩,rfl⟩
  change z ∈ g ⁻¹ᵁ U
  rw [s]
  trivial

theorem away (i : Function.Injective v) (p : MarkedMeet.Single v A B f s P) (t : AtPoint ρ P) :
    Set.range (plane ρ) ⊆ Set.range (outside (coordsOf v)).ι := by
  apply in_open
  rw [plane_special t]
  rintro _ ⟨x,rfl⟩
  exact Crossing.unmarked (separate i) p ⟨_,rfl⟩

end
end EPI.Incidence.Coble.TwoWeights.Branch
