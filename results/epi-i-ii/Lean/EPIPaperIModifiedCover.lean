import EPIPaperIModifiedSections

/-! The two open subschemes really cover the inverse image of the original open, before and after cutting out the strict transform. -/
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

theorem section_restrict :
    IsPullback (toCurve r f) (pullback.fst (toFace r f) (slice S i) ≫ toOriginal r f)
      (slice S i ≫ faceMap S i) q :=
  (IsPullback.of_hasPullback (toFace r f) (slice S i)).flip.paste_vert (region_square r f)

theorem section_range :
    Set.range (toCurve r f) = (slice S i ≫ faceMap S i) ⁻¹' Set.range q :=
  BlowCenter.over_range (section_restrict r f).flip

instance open_toCurve [IsOpenImmersion q] : IsOpenImmersion (toCurve r f) :=
  BlowCenter.open_of_square (section_restrict r f).flip

variable (l : Square S .old) (b : Square S .bridge)

theorem cover_region :
    Set.range (toModification r l) ∪ Set.range (toModification r b) =
      J.blowupToBase ⁻¹' Set.range p := by
  rw [← BlowCenter.over_range r.down]
  ext x
  constructor
  · rintro (⟨u,rfl⟩|⟨v,rfl⟩)
    · exact ⟨pullback.fst r.affine l.patch u,rfl⟩
    exact ⟨pullback.fst r.affine b.patch v,rfl⟩
  rintro ⟨y,rfl⟩
  have u : r.affine y ∈ l.patch.opensRange ⊔ b.patch.opensRange := by
    rw [(covers l b).2];trivial
  change r.affine y ∈ Set.range l.patch ∨ r.affine y ∈ Set.range b.patch at u
  rcases u with a|a
  · have z : y ∈ Set.range (pullback.fst r.affine l.patch) := by
      rw [Scheme.Pullback.range_fst]
      exact a
    obtain ⟨z,rfl⟩ := z
    exact Or.inl ⟨z,rfl⟩
  have z : y ∈ Set.range (pullback.fst r.affine b.patch) := by
    rw [Scheme.Pullback.range_fst]
    exact a
  obtain ⟨z,rfl⟩ := z
  exact Or.inr ⟨z,rfl⟩

end
end EPI.Incidence.Coble.ModifiedChart
