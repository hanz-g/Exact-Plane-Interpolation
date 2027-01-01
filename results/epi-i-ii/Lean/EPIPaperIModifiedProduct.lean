import EPIPaperIModifiedMultiplicity

/-! An open-cover test for the global product of the strict ideal and an exceptional power. The multiplicity is uniform and the affine windows can all be different. -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A : Type u} [CommRing A] {x y : A} {I : Ideal A}

open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.Saturation
open EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec contract Rees)
open Scheme.IdealSheafData
variable {X₀ Y Z : Scheme.{u}}

theorem global_product (K : Type u) [Field K] [IsLocallyNoetherian X₀] (J D : X₀.IdealSheafData) (m : ℕ)
    (h : ∀ x : X₀, ∃ (Y : Scheme.{u}) (p : Y ⟶ X₀) (q : Y ⟶ SpecOf (Plane K))
      (S : Expansion K m), x ∈ Set.range p ∧ IsOpenImmersion p ∧ IsOpenImmersion q ∧
      Entire S ∧ J.comap p = (sheaf (baseCentre S)).comap q ∧
      D.comap p = (principal (whole S)).comap q) :
    D.comap J.blowupToBase = exceptional J ^ m * residual J D := by
  apply ExceptionalWeight.equal_locally
  intro x
  obtain ⟨Y,p,q,S,t,i,k,a,u,w⟩ := h (J.blowupToBase x)
  obtain ⟨r⟩ := roof _ _ u
  obtain ⟨l⟩ := square a .old
  obtain ⟨b⟩ := square a .bridge
  have e : x ∈ Set.range (toModification r l) ∪ Set.range (toModification r b) := by
    rw [cover_region]
    exact t
  rcases e with y|y
  · exact ⟨_,_,open_toModification r l,y,factor_on_region r l a u w⟩
  exact ⟨_,_,open_toModification r b,y,factor_on_region r b a u w⟩

end
end EPI.Incidence.Coble.ModifiedChart
