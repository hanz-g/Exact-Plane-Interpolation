import EPI.SeamCopiesProjection

/-! An actual finite split algebra is the full scheme-theoretic inverse image of its base open. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {A B : Type u} [CommRing A] [CommRing B] {n : ℕ}
variable [Algebra A B] (e : B ≃ₐ[A] (Fin n → A))
variable {Z : Scheme.{u}} (f : SpecOf A ⟶ Z)

def display : SpecOf B ⟶ total n Z := (split e).inv ≫ along n f

theorem display_over : display e f ≫ forget n Z = projection A B ≫ f := by
  rw [display,Category.assoc,over,← Category.assoc,inv_base]

instance display_open [IsOpenImmersion f] : IsOpenImmersion (display e f) := by
  unfold display
  infer_instance

theorem display_read (i : Fin n) :
    Spec.map (CommRingCat.ofHom (read e i)) ≫ display e f = f ≫ sectionOf Z i := by
  rw [← split_restrict,display,Category.assoc,Iso.hom_inv_id_assoc,along_copy]

theorem display_range (z : total n Z) :
    z ∈ Set.range (display e f) ↔ forget n Z z ∈ Set.range f := by
  rw [← range_along f z]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(split e).inv x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(split e).hom x,by rw [← Scheme.Hom.comp_apply,display,Iso.hom_inv_id_assoc]⟩

theorem full_preimage [IsOpenImmersion f] :
    IsPullback (projection A B) (display e f) f (forget n Z) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (display_over e f)
  ext z
  exact (display_range e f z).symm

end
end EPI.Incidence.Coble.Copies
