import EPIActualNativeIteratedGlobalPullbackFrameTopValue

/-! Restrict the actual held iterated top-frame value to any true source open by abstract native unit morphism naturality. -/
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem native_unit_map_restrict_top {Z : Scheme.{u}} (P : Z.Modules) (m : O Z ⟶ P)
    (W : Z.Opens) :
    m.app W (1 : Γ(Z,W)) = P.presheaf.map W.leTop.op (m.app ⊤ (1 : Γ(Z,⊤))) := by
  have hNat : m.app W (Z.presheaf.map W.leTop.op (1 : Γ(Z,⊤))) =
      P.presheaf.map W.leTop.op (m.app ⊤ (1 : Γ(Z,⊤))) :=
    ConcreteCategory.congr_hom (m.mapPresheaf.naturality W.leTop.op) (1 : Γ(Z,⊤))
  rw [map_one] at hNat
  exact hNat

theorem actual_native_iterated_global_pullback_frame_from_open_value
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X)
    (hq : g ≫ f = q) (M : X.Modules) (e : O Y ≅ (pullback f).obj M)
    (U : X.Opens) (s : Γ(M,U))
    (hf : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ U)
    (he : e.hom.app ⊤ (1 : Γ(Y,⊤)) = actualNativePullSectionLE f M U ⊤ hf s)
    (W : Z.Opens) (hW : W ≤ q ⁻¹ᵁ U) :
    (actualNativeIteratedGlobalPullbackFrame f g q hq M e).hom.app W (1 : Γ(Z,W)) =
      actualNativePullSectionLE q M U W hW s := by
  let P := (pullback q).obj M
  let m : O Z ⟶ P := (actualNativeIteratedGlobalPullbackFrame f g q hq M e).hom
  let hG : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ ⊤ := le_rfl
  let hL : (⊤ : Z.Opens) ≤ (g ≫ f) ⁻¹ᵁ U := hG.trans (g.preimage_mono hf)
  have hQ : (⊤ : Z.Opens) ≤ q ⁻¹ᵁ U := by rw [← hq]; exact hL
  have hTop : m.app ⊤ (1 : Γ(Z,⊤)) = actualNativePullSectionLE q M U ⊤ hQ s :=
    actual_native_iterated_global_pullback_frame_from_open_top_value f g q hq M e U s hf he hQ
  exact (native_unit_map_restrict_top P m W).trans
    ((congrArg (P.presheaf.map W.leTop.op).hom hTop).trans
      (actualNativePullSectionLE_restrict_source q M U hQ le_top s))

end EPI.ActualNativePulledFrameUnit
