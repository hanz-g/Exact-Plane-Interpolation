import EPI.SeamCopiesComponents

/-! Changing the base by an isomorphism preserves every chosen global section and the projection. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {X Y Z : Scheme.{u}} {n : ℕ}
theorem along_id (n : ℕ) (Z : Scheme.{u}) : along n (𝟙 Z) = 𝟙 _ := by
  apply Sigma.hom_ext
  intro i
  change sectionOf Z i ≫ _ = sectionOf Z i ≫ _
  rw [along_copy,Category.id_comp,Category.comp_id]

def bundleIso (n : ℕ) (e : X ≅ Y) : total n X ≅ total n Y where
  hom := along n e.hom
  inv := along n e.inv
  hom_inv_id := by rw [← along_comp,Iso.hom_inv_id,along_id]
  inv_hom_id := by rw [← along_comp,Iso.inv_hom_id,along_id]

theorem bundle_copy (e : X ≅ Y) (i : Fin n) :
    sectionOf X i ≫ (bundleIso n e).hom = e.hom ≫ sectionOf Y i :=
  along_copy i e.hom

variable {J : Type u} {p : J → Patch n Z} (h : Covers p)

def globalIso (e : Z ≅ Y) : glued h ≅ total n Y := iso h ≪≫ bundleIso n e

theorem global_copy (e : Z ≅ Y) (i : Fin n) :
    copy h i ≫ (globalIso h e).hom = e.hom ≫ sectionOf Y i := by
  rw [globalIso,Iso.trans_hom,← Category.assoc,copy_iso,bundle_copy]

theorem global_over (e : Z ≅ Y) :
    (globalIso h e).hom ≫ forget n Y = route h ≫ e.hom := by
  change ((iso h).hom ≫ along n e.hom) ≫ _ = ((iso h).hom ≫ forget n Z) ≫ _
  rw [Category.assoc,over,Category.assoc]

end
end EPI.Incidence.Coble.Copies
