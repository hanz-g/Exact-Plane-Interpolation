import BiranIINativeSelectedAttachingHyperplanePullback
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Same selected global schematic intersection, local attaching
intersection, actual central/local line comparison, and actual
retained-label projective line target. This is module- and
scheme-level transport; no cohomology assumption enters. -/
namespace BiranII.NativeCentralSeamActualLineTransport
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSelectedAttachingHyperplanePullback
open BiranII.ProjectiveLabelledHyperplaneMap
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

def nativeCentralSeamLineIsoViaLocal
    {X B R P Q : Scheme.{u}} (j : Q ⟶ X) (g : B ⟶ X) (n : R ⟶ B)
    (eR : R ≅ Q) (hR : eR.hom ≫ j = n ≫ g)
    (M : X.Modules) (L : B.Modules) (eL : (pullback g).obj M ≅ L)
    (eLoc : R ≅ P) (T : P.Modules)
    (eTrace : (pullback n).obj L ≅ (pullback eLoc.hom).obj T) :
    (pullback j).obj M ≅ (pullback (eR.symm ≪≫ eLoc).hom).obj T := by
  have h' : j = eR.inv ≫ (n ≫ g) := by
    apply (cancel_epi eR.hom).mp
    simpa only [← Category.assoc,Iso.hom_inv_id,Category.id_comp] using hR
  exact (pullbackCongr h').app M ≪≫
    ((pullbackComp eR.inv (n ≫ g)).app M).symm ≪≫
    (pullback eR.inv).mapIso (((pullbackComp n g).app M).symm ≪≫
      (pullback n).mapIso eL ≪≫ eTrace) ≪≫
    (pullbackComp eR.inv eLoc.hom).app T

theorem actual_native_central_seam_iso_ground_via_local
    {X B R P Q S : Scheme.{u}} (j : Q ⟶ X) (n : R ⟶ B)
    (rX : X ⟶ S) (rB : B ⟶ S) (rP : P ⟶ S)
    (eR : R ≅ Q) (eLoc : R ≅ P)
    (hR : eR.hom ≫ j ≫ rX = n ≫ rB)
    (hLoc : eLoc.hom ≫ rP = n ≫ rB) :
    (eR.symm ≪≫ eLoc).hom ≫ rP = j ≫ rX := by
  apply (cancel_epi eR.hom).mp
  calc
    eR.hom ≫ (eR.symm ≪≫ eLoc).hom ≫ rP = eLoc.hom ≫ rP := by
      simp only [Iso.trans_hom,Iso.symm_hom,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
    _ = n ≫ rB := hLoc
    _ = eR.hom ≫ j ≫ rX := hR.symm

theorem actual_native_local_attaching_target_ground
    (k : Type u) [Field k] {B E : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k)) (rE : E ⟶ Spec (CommRingCat.of k))
    (b : B ⟶ E) (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (hB : b ≫ rE = rB)
    (hW : w ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) = rE)
    (D : B.IdealSheafData) (eLoc : D.subscheme ≅
      Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
    (hRead : eLoc.hom ≫ projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)) =
      (D.subschemeι ≫ b) ≫ w) :
    eLoc.hom ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) =
      D.subschemeι ≫ rB := by
  rw [← actual_native_attaching_hyperplane_ground k,← Category.assoc,hRead,Category.assoc,hW,Category.assoc,hB]

end
end BiranII.NativeCentralSeamActualLineTransport
