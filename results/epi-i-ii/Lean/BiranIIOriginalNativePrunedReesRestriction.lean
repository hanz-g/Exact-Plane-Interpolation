import BiranIIOriginalNativePrunedTauParameter
import Mathlib.AlgebraicGeometry.OpenImmersion

namespace BiranII.OriginalNativePrunedReesRestriction
open AlgebraicGeometry CategoryTheory
open reesAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable {A : Type u} [CommRing A]
variable (J : Ideal (Polynomial A)) (d : A)
local notation "Xτ" => (Polynomial.X : Polynomial A)
local notation "H" => (J.affineBlowup Xτ (Localization.Away Xτ))
local notation "den" => (algebraMap (Polynomial A) H (Polynomial.C d))
local notation "Hd" => Localization.Away den
local notation "Uτ" hx:arg => HomogeneousLocalization.Away (grade J) (monomialDegreeOne hx)

abbrev originalNativeTauAwayCoeff (hx : Xτ ∈ J) : Polynomial A →+* Uτ hx :=
  algebraMap (Polynomial A) (Uτ hx)

def originalNativePrunedReesRestriction (hx : Xτ ∈ J) : Uτ hx →+* Hd :=
  (algebraMap H Hd).comp
    (awayEquivAffineBlowup (Localization.Away Xτ) hx).toAlgHom.toRingHom

theorem actual_native_pruned_rees_restriction_open
    (hx : Xτ ∈ J) :
    IsOpenImmersion (Spec.map (@CommRingCat.ofHom (Uτ hx) Hd _ _
      (originalNativePrunedReesRestriction J d hx))) := by
  let e : CommRingCat.of (Uτ hx) ≅ CommRingCat.of H :=
    (awayEquivAffineBlowup (Localization.Away Xτ) hx).toRingEquiv.toCommRingCatIso
  let a : CommRingCat.of (Uτ hx) ⟶ CommRingCat.of Hd :=
    @CommRingCat.ofHom (Uτ hx) Hd _ _ (originalNativePrunedReesRestriction J d hx)
  let b : CommRingCat.of H ⟶ CommRingCat.of Hd := @CommRingCat.ofHom H Hd _ _ (algebraMap H Hd)
  have hab : e.hom ≫ b = a := by
    apply CommRingCat.hom_ext
    rfl
  have hs : Spec.map a = Spec.map b ≫ Spec.map e.hom :=
    (congrArg Spec.map hab.symm).trans (Spec.map_comp e.hom b)
  let _ : IsOpenImmersion (Spec.map b) := IsOpenImmersion.of_isLocalization den
  let _ : IsOpenImmersion (Spec.map e.hom) := inferInstance
  exact hs.symm ▸ (inferInstance : IsOpenImmersion (Spec.map b ≫ Spec.map e.hom))

end
end BiranII.OriginalNativePrunedReesRestriction
