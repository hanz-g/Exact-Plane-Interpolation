import EPI.SeamCopiesAtlas

/-! The glued projection, its full affine inverse images and the sections on every equation. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {X Y Z : Scheme.{u}} {n : ℕ}
variable {J : Type u} {p : J → Patch n Z}
variable (h : Covers p)

def route : glued h ⟶ Z := (iso h).hom ≫ forget n Z

def copy (i : Fin n) : Z ⟶ glued h := sectionOf Z i ≫ (iso h).inv

instance copy_open (i : Fin n) : IsOpenImmersion (copy h i) := by
  unfold copy
  infer_instance

theorem copy_route (i : Fin n) : copy h i ≫ route h = 𝟙 Z := by
  rw [copy,route,Category.assoc,Iso.inv_hom_id_assoc,on_copy]

theorem evaluation_copy (j : J) (i : Fin n) :
    evaluation (p j) i ≫ inclusion h j = (p j).toBase ≫ copy h i := by
  rw [← cancel_mono (iso h).hom,Category.assoc,inclusion_iso,evaluated,copy,
    Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem inclusion_route (j : J) :
    inclusion h j ≫ route h = projectionOf (p j) ≫ (p j).toBase := by
  rw [route,← Category.assoc,inclusion_iso]
  exact (above (p j)).w.symm

theorem inclusion_range (j : J) (x : glued h) :
    x ∈ Set.range (inclusion h j) ↔ route h x ∈ Set.range (p j).toBase := by
  change _ ↔ forget n Z ((iso h).hom x) ∈ _
  rw [← above_range]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,by rw [← Scheme.Hom.comp_apply,inclusion_iso]⟩
  · rintro ⟨y,h'⟩
    exact ⟨y,(iso h).hom.homeomorph.injective (show (iso h).hom _ = (iso h).hom _ by
      rw [← Scheme.Hom.comp_apply,inclusion_iso,h'])⟩

theorem fiber_square (j : J) :
    IsPullback (projectionOf (p j)) (inclusion h j) (p j).toBase (route h) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (inclusion_route h j)
  ext z
  exact (inclusion_range h j z).symm

end
end EPI.Incidence.Coble.Copies
