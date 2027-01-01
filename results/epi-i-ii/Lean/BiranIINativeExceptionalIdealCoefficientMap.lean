import BiranIIOriginalFirstNativeExceptionalIdealSheaf
import BiranIISecondClosedFiberAffineIdealReadback
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! On the same native Rees schemes, the exceptional ideal pulls back to
the native exceptional ideal of the actual mapped coefficient ideal.
Only the coefficient-arrow commutation is required, not flatness.
This pins the original ideal inclusion for the p_* evaluation bridge. -/
namespace BiranII.NativeExceptionalIdealCoefficientMap
open AlgebraicGeometry CategoryTheory reesAlgebra
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_exceptional_ideal_coefficient_map
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (J : Ideal A)
    (l : Proj (grade (J.map f)) ⟶ Proj (grade J))
    (h : l ≫ Proj.toSpecCoeff (grade J) =
      Proj.toSpecCoeff (grade (J.map f)) ≫ Spec.map (CommRingCat.ofHom f)) (n : ℕ) :
    (firstNativeExceptionalIdealSheaf J ^ n).comap l =
      firstNativeExceptionalIdealSheaf (J.map f) ^ n := by
  have hK : ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker).comap
      (Spec.map (CommRingCat.ofHom f)) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J.map f)))).ker := by
    simp only [Scheme.Hom.ker_Spec_map]
    rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
    change ofIdealTop ((((Ideal.Quotient.mk J).ker).map f).map
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom) =
        ofIdealTop (((Ideal.Quotient.mk (J.map f)).ker).map
          (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom)
    simp only [Ideal.mk_ker]
  rw [Scheme.IdealSheafData.comap_pow]
  congr 1
  unfold firstNativeExceptionalIdealSheaf
  rw [← comap_comp,h,comap_comp,hK]

end
end BiranII.NativeExceptionalIdealCoefficientMap
