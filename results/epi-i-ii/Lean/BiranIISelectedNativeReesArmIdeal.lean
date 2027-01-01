import BiranIISecondClosedFiberAffineIdealReadback

/-! Read the literal affine ideal on the chosen selected-scalar chart.
The input square may be the just-constructed native selected marked arm;
the center on the target and its original affine cut ideal are not changed. -/
namespace BiranII.SelectedNativeReesArmIdeal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_selected_arm_center_is_original_ideal_extension
    {Y Y' : Scheme.{u}} {B T : CommRingCat.{u}}
    (D : Y.IdealSheafData) (J : Ideal B) (q : B ⟶ T)
    (j : Spec B ⟶ Y) (y : Y' ⟶ Y) (j' : Spec T ⟶ Y')
    (H : IsPullback (Spec.map q) j' j y)
    (hD : D.comap j = ofIdealTop (J.map (Scheme.ΓSpecIso B).inv.hom)) :
    (D.comap y).comap j' =
      ofIdealTop ((J.map q.hom).map (Scheme.ΓSpecIso T).inv.hom) := by
  calc
    (D.comap y).comap j' = D.comap (j' ≫ y) := (comap_comp D j' y).symm
    _ = D.comap (Spec.map q ≫ j) := congrArg (D.comap ·) H.w.symm
    _ = (D.comap j).comap (Spec.map q) := comap_comp D (Spec.map q) j
    _ = (ofIdealTop (J.map (Scheme.ΓSpecIso B).inv.hom)).comap (Spec.map q) :=
      congrArg (fun I : (Spec B).IdealSheafData => I.comap (Spec.map q)) hD
    _ = _ := comap_ofIdealTop_map_ΓSpecIso_inv q J

end
end BiranII.SelectedNativeReesArmIdeal
