import BiranIIOriginalFirstNativeExceptionalIdealSheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! Base change of the actual exceptional ideal (not its pulled module) along the
native Rees Proj map and its exact projection square. No flatness is used here. -/
namespace BiranII.SecondNativeExceptionalIdealOnCut
open AlgebraicGeometry CategoryTheory reesAlgebra
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem native_exceptional_ideal_on_same_rees_cut
    {B B₀ : Type u} [CommRing B] [CommRing B₀] (f : B →+* B₀) (J : Ideal B)
    (Gr : grade J →+*ᵍ grade (J.map f))
    (hi : HomogeneousIdeal.irrelevant (grade (J.map f)) ≤
      (HomogeneousIdeal.irrelevant (grade J)).map Gr)
    (h : Proj.map Gr hi ≫ Proj.toSpecCoeff (R := B) (grade J) =
      Proj.toSpecCoeff (R := B₀) (grade (J.map f)) ≫ Spec.map (CommRingCat.ofHom f)) :
    (firstNativeExceptionalIdealSheaf J).comap (Proj.map Gr hi) =
      firstNativeExceptionalIdealSheaf (J.map f) := by
  have hK :
      ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker).comap
          (Spec.map (CommRingCat.ofHom f)) =
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J.map f)))).ker := by
    simp only [Scheme.Hom.ker_Spec_map]
    rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
    change ofIdealTop ((((Ideal.Quotient.mk J).ker).map f).map
      (Scheme.ΓSpecIso (CommRingCat.of B₀)).inv.hom) =
        ofIdealTop (((Ideal.Quotient.mk (J.map f)).ker).map
          (Scheme.ΓSpecIso (CommRingCat.of B₀)).inv.hom)
    simp only [Ideal.mk_ker]
  unfold firstNativeExceptionalIdealSheaf
  rw [← Scheme.IdealSheafData.comap_comp, h, Scheme.IdealSheafData.comap_comp, hK]

theorem actual_horizontal_ideal_on_lifted_cut_open
    {B B₀ : Type u} [CommRing B] [CommRing B₀] (f : B →+* B₀) (J : Ideal B)
    (Gr : grade J →+*ᵍ grade (J.map f))
    (hi : HomogeneousIdeal.irrelevant (grade (J.map f)) ≤
      (HomogeneousIdeal.irrelevant (grade J)).map Gr)
    (h : Proj.map Gr hi ≫ Proj.toSpecCoeff (R := B) (grade J) =
      Proj.toSpecCoeff (R := B₀) (grade (J.map f)) ≫ Spec.map (CommRingCat.ofHom f))
    {X T : Scheme.{u}} (H : X.IdealSheafData) (n : ℕ)
    (j : Proj (grade J) ⟶ X) (l : T ⟶ X) (ℓ : Proj (grade (J.map f)) ⟶ T)
    (hl : ℓ ≫ l = Proj.map Gr hi ≫ j)
    (hH : H.comap j = firstNativeExceptionalIdealSheaf J ^ n) :
    (H.comap l).comap ℓ = firstNativeExceptionalIdealSheaf (J.map f) ^ n := by
  rw [← Scheme.IdealSheafData.comap_comp, hl, Scheme.IdealSheafData.comap_comp, hH,
    Scheme.IdealSheafData.comap_pow, native_exceptional_ideal_on_same_rees_cut f J Gr hi h]

end
end BiranII.SecondNativeExceptionalIdealOnCut
