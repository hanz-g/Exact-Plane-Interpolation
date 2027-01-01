import EPI.SeamCopiesMap

/-! Two cartesian squares. Each label is preserved, and the whole inverse image of any open is the union of its copies. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {X Y Z : Scheme.{u}} {n : ℕ}
theorem range_along (f : X ⟶ Y) (z : total n Y) :
    z ∈ Set.range (along n f) ↔ forget n Y z ∈ Set.range f := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨forget n X x,by rw [← Scheme.Hom.comp_apply,← over,Scheme.Hom.comp_apply]⟩
  · obtain ⟨i,y,rfl⟩ := cover z
    rw [at_copy]
    rintro ⟨x,rfl⟩
    exact ⟨sectionOf X i x,along_apply ..⟩

theorem restrict (n : ℕ) (f : X ⟶ Y) [IsOpenImmersion f] :
    IsPullback (forget n X) (along n f) f (forget n Y) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (over n f)
  ext z
  exact (range_along f z).symm

theorem fixes_label (i : Fin n) (f : X ⟶ Y) (z : total n X) :
    along n f z ∈ Set.range (sectionOf Y i) ↔ z ∈ Set.range (sectionOf X i) := by
  obtain ⟨j,x,rfl⟩ := cover z
  rw [along_apply]
  constructor
  · rintro ⟨y,h⟩
    obtain rfl := index_unique i j _ _ h
    exact ⟨x,rfl⟩
  · rintro ⟨y,h⟩
    obtain rfl := index_unique i j _ _ h
    exact ⟨f x,rfl⟩

theorem label_square (i : Fin n) (f : X ⟶ Y) :
    IsPullback f (sectionOf X i) (sectionOf Y i) (along n f) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (along_copy i f)
  ext z
  exact fixes_label i f z

end
end EPI.Incidence.Coble.Copies
