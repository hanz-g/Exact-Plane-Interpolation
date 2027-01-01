import EPI.SeamCopiesDisjoint

/-! Lifting an open immersion to all labelled copies. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {X Y Z : Scheme.{u}} {n : ℕ}
def along (n : ℕ) (f : X ⟶ Y) : total n X ⟶ total n Y :=
  Sigma.desc (f:=family n X) (fun i => f ≫ sectionOf Y i)

theorem along_copy (i : Fin n) (f : X ⟶ Y) :
    sectionOf X i ≫ along n f = f ≫ sectionOf Y i := Sigma.ι_comp_desc _ _

theorem along_apply (i : Fin n) (f : X ⟶ Y) (x : X) :
    along n f (sectionOf X i x) = sectionOf Y i (f x) := by
  rw [← Scheme.Hom.comp_apply,along_copy,Scheme.Hom.comp_apply]

theorem over (n : ℕ) (f : X ⟶ Y) : along n f ≫ forget n Y = forget n X ≫ f := by
  apply Sigma.hom_ext
  intro i
  change sectionOf X i ≫ _ ≫ _ = sectionOf X i ≫ _ ≫ _
  rw [← Category.assoc,along_copy,Category.assoc,on_copy,← Category.assoc,on_copy,
    Category.comp_id,Category.id_comp]

theorem along_comp (n : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    along n (f ≫ g) = along n f ≫ along n g := by
  apply Sigma.hom_ext
  intro i
  change sectionOf X i ≫ _ = sectionOf X i ≫ _ ≫ _
  rw [along_copy,← Category.assoc,along_copy,Category.assoc,Category.assoc,along_copy]

instance along_open (n : ℕ) (f : X ⟶ Y) [IsOpenImmersion f] : IsOpenImmersion (along n f) := by
  apply isOpenImmersion_sigmaDesc
  intro i j h
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply] at e
  exact h (index_unique j i _ _ e).symm

end
end EPI.Incidence.Coble.Copies
