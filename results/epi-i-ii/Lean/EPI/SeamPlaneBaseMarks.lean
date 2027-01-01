import EPI.SeamPlaneBaseProjective

/-! Base extension preserves the separation of the marked sections and their ordered morphisms. -/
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
def change (W : Ten → Fin 2 → R) : Ten → Fin 2 → S := fun j => σ ∘ W j

theorem apart (d : Separated W) : Separated (change σ W) := by
  intro j k h
  obtain ⟨i,t⟩ := d h
  exact ⟨i,by simpa only [map_sub] using! t.map σ⟩

theorem on_section (w : Fin 2 → R) :
    markedPoint (σ ∘ w) ≫ project σ 2 = ofRing σ ≫ markedPoint w := by
  rw [ofRing,pull_section,markedPoint,front,Category.assoc,chart,
    atMark,affine,pointOver,front,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have t : (MvPolynomial.eval (σ ∘ w)).comp (MvPolynomial.map σ) =
      MvPolynomial.eval₂Hom σ (σ ∘ w) := by ext <;> simp
  rw [t]

def transport : SpecOf (Ten → S) ⟶ SpecOf (Ten → R) :=
  (Copies.affineIso 10 S).inv ≫ Copies.along 10 (ofRing σ) ≫ (Copies.affineIso 10 R).hom

theorem on_copy (j : Ten) :
    component S j ≫ transport σ = ofRing σ ≫ component R j := by
  rw [component,transport,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc,
    Copies.along_copy,Category.assoc,component]

theorem on_marks (W : Ten → Fin 2 → R) :
    marks (change σ W) ≫ project σ 2 = transport σ ≫ marks W := by
  apply (components S).hom_ext
  change ∀ j : Ten, component S j ≫ marks (change σ W) ≫ project σ 2 =
    component S j ≫ transport σ ≫ marks W
  intro j
  rw [← Category.assoc,on_mark,← Category.assoc,on_copy,Category.assoc,on_mark]
  exact on_section σ _

end
end EPI.Incidence.Coble.PlaneBase
