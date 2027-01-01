import EPI.SeamCopiesDisjoint

/-! Spec of a finite product and the component maps on its factors. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {A B : Type u} [CommRing A] [CommRing B] {n : ℕ}
abbrev SpecOf (A : Type u) [CommRing A] := LineScheme.affine A

def specIso (e : A ≃+* B) : SpecOf B ≅ SpecOf A where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,show e.toRingHom.comp e.symm.toRingHom =
      RingHom.id B from RingHom.ext (fun x => e.apply_symm_apply x),CommRingCat.ofHom_id,Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,show e.symm.toRingHom.comp e.toRingHom =
      RingHom.id A from RingHom.ext (fun x => e.symm_apply_apply x),CommRingCat.ofHom_id,Spec.map_id]

abbrev lifted (n : ℕ) (A : Type u) [CommRing A] (_ : ULift.{u} (Fin n)) :=
  CommRingCat.of A

def up (n : ℕ) (A : Type u) [CommRing A] :
    (Fin n → A) ≃+* (ULift.{u} (Fin n) → A) :=
  { toFun := fun x j => x j.down
    invFun := fun x j => x (.up j)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }

def affineIso (n : ℕ) (A : Type u) [CommRing A] :
    total n (SpecOf A) ≅ SpecOf (Fin n → A) :=
  (Sigma.reindex (Equiv.ulift.{u,0} (α:=Fin n)).symm (fun j => Spec (lifted n A j))) ≪≫
    asIso (sigmaSpec.{u,u} (lifted n A)) ≪≫ specIso (up n A)

theorem affine_restrict (i : Fin n) :
    sectionOf (SpecOf A) i ≫ (affineIso n A).hom =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin n => A) i)) := by
  let v := fun j => Spec (lifted n A j)
  let z := (Equiv.ulift.{u,0} (α:=Fin n)).symm
  have h : sectionOf (SpecOf A) i ≫ (Sigma.reindex z v).hom = Sigma.ι v (z i) :=
    Sigma.ι_reindex_hom z v i
  erw [affineIso,Iso.trans_hom,Iso.trans_hom,← Category.assoc,h,← Category.assoc,asIso_hom]
  erw [ι_sigmaSpec.{u,u} (lifted n A) (z i)]
  exact (Spec.map_comp (CommRingCat.ofHom (up n A).toRingHom)
    (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ULift.{u} (Fin n) => A) (z i)))).symm

end
end EPI.Incidence.Coble.Copies
