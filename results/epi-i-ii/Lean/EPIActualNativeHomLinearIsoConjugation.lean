import EPIActualNativeHomScalar

/-! Conjugate two true native Hom spaces over exactly the same global
coefficient map. This preserves the literal native morphism and does
not substitute a different scalar module. -/
noncomputable section
namespace EPI.ActualNativeHomScalar
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}

def actualNativeHomLinearIsoConjugation (a : R →+* Γ(X,⊤))
    {A B A' B' : X.Modules} (e : A' ≅ A) (f : B ≅ B') :
    letI : Module R (A ⟶ B) := actualNativeHomModule a A B
    letI : Module R (A' ⟶ B') := actualNativeHomModule a A' B'
    (A ⟶ B) ≃ₗ[R] (A' ⟶ B') := by
  let _ : Module R (A ⟶ B) := actualNativeHomModule a A B
  let _ : Module R (A' ⟶ B') := actualNativeHomModule a A' B'
  refine
    { toFun := fun m => e.hom ≫ m ≫ f.hom
      invFun := fun m => e.inv ≫ m ≫ f.inv
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro m n
    simp only [Preadditive.add_comp,Preadditive.comp_add]
  · intro r m
    change e.hom ≫ (m ≫ B.globalSectionsSmul (a r)) ≫ f.hom =
      (e.hom ≫ m ≫ f.hom) ≫ B'.globalSectionsSmul (a r)
    simp only [Category.assoc]
    rw [globalSectionsSmul_naturality f.hom (a r)]
  · intro m
    change e.inv ≫ (e.hom ≫ m ≫ f.hom) ≫ f.inv = m
    simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id,Category.comp_id]
  · intro m
    change e.hom ≫ (e.inv ≫ m ≫ f.inv) ≫ f.hom = m
    simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,Category.comp_id]

theorem actual_native_Hom_linear_iso_conjugation_apply (a : R →+* Γ(X,⊤))
    {A B A' B' : X.Modules} (e : A' ≅ A) (f : B ≅ B') (m : A ⟶ B) :
    actualNativeHomLinearIsoConjugation a e f m = e.hom ≫ m ≫ f.hom := rfl

end EPI.ActualNativeHomScalar
