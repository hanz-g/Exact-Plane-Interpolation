import TauCeti.AlgebraicGeometry.IdealSheaf.QuotientSequence
import EPIClosedSectionImage

/-! Transport the native IJ → J → i_* i^* J sequence from the canonical closed subscheme to any closed immersion, preserving the adjunction unit. -/
namespace EPI.NativeIdealProductLayerPullback
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory CategoryTheory.Limits
open EPI.ExtRow.Thickening BiranII.NativeClosedLineDiagram
set_option autoImplicit false
noncomputable section
universe u
variable {X G : Scheme.{u}} (j : G ⟶ X) [IsClosedImmersion j]
  (J : X.IdealSheafData) (h : j.ker * J ≤ J)

private theorem rename :
    ∃ e : nativePushPullLine j J.sheaf ≅ nativePushPullLine j.ker.subschemeι J.sheaf,
      nativePushPullLineUnit j J.sheaf ≫ e.hom = nativePushPullLineUnit j.ker.subschemeι J.sheaf :=
  change_source j j.ker.subschemeι (asIso j.toImage) (Scheme.Hom.toImage_imageι j) J.sheaf

def actual_native_ideal_product_layer_pullback_iso :
    cokernel ((j.ker * J).sheafHomOfLE h) ≅
      (pushforward j).obj ((Scheme.Modules.pullback j).obj J.sheaf) :=
  (cokernelIsCokernel ((j.ker * J).sheafHomOfLE h)).coconePointUniqueUpToIso
    (j.ker.shortExact_restrictionSequence J).gIsCokernel ≪≫ (rename j J).choose.symm

theorem actual_native_ideal_product_layer_pullback_iso_π :
    cokernel.π ((j.ker * J).sheafHomOfLE h) ≫
      (actual_native_ideal_product_layer_pullback_iso j J h).hom =
        (pullbackPushforwardAdjunction j).unit.app J.sheaf := by
  let e := (rename j J).choose
  let b : cokernel ((j.ker * J).sheafHomOfLE h) ≅ nativePushPullLine j.ker.subschemeι J.sheaf := (cokernelIsCokernel ((j.ker * J).sheafHomOfLE h)).coconePointUniqueUpToIso
    (j.ker.shortExact_restrictionSequence J).gIsCokernel
  have r : cokernel.π ((j.ker * J).sheafHomOfLE h) ≫ b.hom =
      nativePushPullLineUnit j.ker.subschemeι J.sheaf :=
    (cokernelIsCokernel ((j.ker * J).sheafHomOfLE h)).comp_coconePointUniqueUpToIso_hom
      (j.ker.shortExact_restrictionSequence J).gIsCokernel WalkingParallelPair.one
  change _ ≫ b.hom ≫ e.inv = nativePushPullLineUnit j J.sheaf
  rw [← Category.assoc,r,← (rename j J).choose_spec]
  rw [Category.assoc, show (rename j J).choose.hom ≫ e.inv = 𝟙 _ from e.hom_inv_id,Category.comp_id]

end
end EPI.NativeIdealProductLayerPullback
