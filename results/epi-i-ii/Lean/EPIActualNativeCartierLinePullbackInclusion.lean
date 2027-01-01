import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-! Rigid native comparison for a Cartier ideal and its actual inverse
image. Equality of ideal sheaves transports the supplied isomorphism
before any pullback-module construction, so only the official native
Cartier comparison is used. -/
namespace EPI.ActualNativeCartierLinePullbackInclusion
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
set_option autoImplicit false
universe u v w

private theorem cancel_iso_on_right {C₀ : Type v} [Category.{w} C₀]
    {A B D F : C₀} (a : A ≅ D) (g : B ≅ D) (ι : D ⟶ F) :
    (a ≪≫ g.symm).hom ≫ g.hom ≫ ι = a.hom ≫ ι := by
  rw [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc]

theorem actual_native_cartier_line_pullback_with_inclusion
    {T Z : Scheme.{u}} (j : T ⟶ Z) (H : Z.IdealSheafData) (C : T.IdealSheafData)
    (hEq : H.comap j = C) (hH : H.IsEffectiveCartier) (hC : C.IsEffectiveCartier)
    {M : T.Modules} (a : M ≅ C.sheaf) :
    ∃ b : M ≅ (Scheme.Modules.pullback j).obj H.sheaf,
      b.hom ≫ (Scheme.Modules.pullback j).map H.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso j).hom = a.hom ≫ C.sheafι := by
  subst C
  let : IsIso (H.pullbackSheafHom j) := H.isIso_pullbackSheafHom j hH hC
  let g : (Scheme.Modules.pullback j).obj H.sheaf ≅ (H.comap j).sheaf :=
    asIso (H.pullbackSheafHom j)
  refine ⟨a ≪≫ g.symm,?_⟩
  rw [← H.pullbackSheafHom_sheafι j]
  let O : T.Modules := SheafOfModules.unit T.ringCatSheaf
  let ι : (H.comap j).sheaf ⟶ O := (H.comap j).sheafι
  change (a ≪≫ g.symm).hom ≫ g.hom ≫ ι = a.hom ≫ ι
  exact cancel_iso_on_right (C₀ := T.Modules) a g ι

end
end EPI.ActualNativeCartierLinePullbackInclusion
