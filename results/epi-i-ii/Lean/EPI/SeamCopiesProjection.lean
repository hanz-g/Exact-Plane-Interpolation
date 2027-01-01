import EPI.SeamCopiesAffine
import EPI.SeamCopiesSquares

/-! The affine splitting remembers evaluation at every label and the original projection to the base. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {A B : Type u} [CommRing A] [CommRing B] {n : ℕ}
variable [Algebra A B] (e : B ≃ₐ[A] (Fin n → A))
def projection (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : SpecOf B ⟶ SpecOf A :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

def split : total n (SpecOf A) ≅ SpecOf B :=
  affineIso n A ≪≫ specIso e.toRingEquiv

def read (i : Fin n) : B →+* A := (Pi.evalRingHom (fun _ : Fin n => A) i).comp e.toRingHom

theorem split_restrict (i : Fin n) :
    sectionOf (SpecOf A) i ≫ (split e).hom = Spec.map (CommRingCat.ofHom (read e i)) := by
  rw [split,Iso.trans_hom,← Category.assoc,affine_restrict]
  exact (Spec.map_comp (CommRingCat.ofHom e.toRingHom)
    (CommRingCat.ofHom (Pi.evalRingHom (fun _ : Fin n => A) i))).symm

theorem read_base (i : Fin n) (a : A) : read e i (algebraMap A B a) = a := by
  change e (algebraMap A B a) i = a
  rw [e.commutes]
  rfl

theorem split_base : (split e).hom ≫ projection A B = forget n (SpecOf A) := by
  apply Sigma.hom_ext
  intro i
  change sectionOf (SpecOf A) i ≫ _ ≫ _ = sectionOf (SpecOf A) i ≫ _
  rw [← Category.assoc,split_restrict,on_copy,projection,← Spec.map_comp,← CommRingCat.ofHom_comp,
    show (read e i).comp (algebraMap A B) = RingHom.id A from RingHom.ext (read_base e i),
    CommRingCat.ofHom_id,Spec.map_id]

theorem inv_base : (split e).inv ≫ forget n (SpecOf A) = projection A B := by
  rw [← split_base e,Iso.inv_hom_id_assoc]

end
end EPI.Incidence.Coble.Copies
