import EPI.SeamPlaneBaseMarks

/-! Each labelled copy is preserved as an open subscheme, including over nonreduced rings. -/
namespace EPI.Incidence.Coble.PlaneBase
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.Copies (SpecOf)
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable (σ : R →+* S)
open EPI.Incidence.Coble.ProjectiveMarks
variable {W : Ten → Fin 2 → R} {j k : Ten}
theorem index {x y : SpecOf R} (h : component R j x = component R k y) : j = k :=
  Copies.index_unique j k x y ((Copies.affineIso 10 R).hom.homeomorph.injective h)

theorem label (j : Ten) :
    transport σ ⁻¹ᵁ (component R j).opensRange = (component S j).opensRange := by
  ext z
  change transport σ z ∈ Set.range (component R j) ↔ z ∈ Set.range (component S j)
  obtain ⟨k,x,rfl⟩ := components_cover z
  rw [← Scheme.Hom.comp_apply,on_copy,Scheme.Hom.comp_apply]
  constructor
  · rintro ⟨y,h⟩
    obtain rfl := index h
    exact Set.mem_range_self _
  rintro ⟨y,h⟩
  obtain rfl := index h
  exact Set.mem_range_self _

theorem section_square (j : Ten) :
    IsPullback (ofRing σ) (component S j) (component R j) (transport σ) :=
  IsOpenImmersion.isPullback _ _ _ _ (on_copy σ j) (label σ j)

theorem label_square (W : Ten → Fin 2 → R) (j : Ten) :
    IsPullback (ofRing σ) (component S j ≫ marks (change σ W) ≫ ProjectiveMarks.base S)
      (component R j ≫ marks W ≫ ProjectiveMarks.base R) (ofRing σ) := by
  rw [← Category.assoc,on_mark,to_base,← Category.assoc,on_mark,to_base]
  exact IsPullback.of_vert_isIso ⟨by simp⟩

end
end EPI.Incidence.Coble.PlaneBase
