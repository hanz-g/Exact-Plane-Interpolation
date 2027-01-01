import EPIPaperIModifiedCover

/-! Over a common open base, the proper transform is covered by the restrictions of the two solution schemes with their prescribed maps to the plane. -/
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

variable {J D : X₀.IdealSheafData} {p : Y ⟶ X₀} {q : Y ⟶ SpecOf (Plane K)}
variable (r : Roof J (baseCentre S) p q) (f : Square S i)

abbrev ChartCut (r : Roof J (baseCentre S) p q) (D : X₀.IdealSheafData) (f : Square S i)
    (j : sectionRegion r f ⟶ (J.comap D.subschemeι).blowup) :=
  IsPullback (pullback.fst (toFace r f) (slice S i))
    j (toModification r f) (J.blowupMap D.subschemeι)

def Matched (r : Roof J (baseCentre S) p q) (D : X₀.IdealSheafData)
    (l : Square S .old) (b : Square S .bridge) : Prop :=
  ∃ j k, ChartCut r D l j ∧ ChartCut r D b k ∧ IsOpenImmersion j ∧ IsOpenImmersion k ∧
    Set.range j ∪ Set.range k =
      ((J.comap D.subschemeι).blowupToBase ≫ D.subschemeι) ⁻¹' Set.range p

theorem matched [IsLocallyNoetherian X₀] [IsOpenImmersion p] [IsOpenImmersion q]
    (a : Entire S) (u : J.comap p = (sheaf (baseCentre S)).comap q)
    (w : D.comap p = (principal (whole S)).comap q)
    (l : Square S .old) (b : Square S .bridge) : Matched r D l b := by
  obtain ⟨j,v⟩ := section_square r l a u w
  obtain ⟨k,z⟩ := section_square r b a u w
  refine ⟨j,k,v,z,BlowCenter.open_of_square v,BlowCenter.open_of_square z,?_⟩
  rw [BlowCenter.over_range v,BlowCenter.over_range z,← Set.preimage_union,
    cover_region,← J.blowupMap_blowupToBase]
  rfl

theorem restricted [IsLocallyNoetherian X₀] [IsOpenImmersion p] [IsOpenImmersion q]
    (a : Entire S) (u : J.comap p = (sheaf (baseCentre S)).comap q)
    (w : D.comap p = (principal (whole S)).comap q) :
    ∃ (r : Roof J (baseCentre S) p q) (l : Square S .old) (b : Square S .bridge),
      Matched r D l b := by
  obtain ⟨r⟩ := roof _ _ u
  obtain ⟨l⟩ := square a .old
  obtain ⟨b⟩ := square a .bridge
  exact ⟨r,l,b,matched r a u w l b⟩

end
end EPI.Incidence.Coble.ModifiedChart
