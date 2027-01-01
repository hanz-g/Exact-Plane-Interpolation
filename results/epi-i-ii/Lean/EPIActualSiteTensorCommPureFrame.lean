import EPIActualNativeOpenTensorPairFrame

/-! The canonical named Tau site tensor symmetry swaps the actual
pure section and therefore the exact chosen ambient open frame.
This is not an independently chosen abstract tensor comparison. -/
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory Scheme.Modules
open EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}}
private abbrev PMod (X : Scheme.{u}) := PresheafOfModulesOfCommRing.{u} X.sheaf.obj
private abbrev asP (M : X.Modules) : PMod X := M.val
private abbrev raw (M N : X.Modules) := MonoidalCategory.tensorObj (C := PMod X) (asP M) (asP N)
private abbrev Sh (X : Scheme.{u}) := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
private abbrev eta {X : Scheme.{u}} (P : PresheafOfModules.{u} X.ringCatSheaf.obj) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P

theorem pureSection_tensorProductComm (M N : X.Modules) (U : X.Opens)
    (s : Γ(M,U)) (t : Γ(N,U)) :
    Scheme.Modules.Hom.app (X := X) (TauCeti.SheafOfModules.tensorProductComm X.sheaf M N).hom U
      (pureSection M N U s t) = pureSection N M U t s := by
  let f : raw M N ⟶ raw N M := (BraidedCategory.braiding (asP M) (asP N)).hom
  have h : (TauCeti.SheafOfModules.tensorProductComm X.sheaf M N).hom = (Sh X).map f := by
    change (𝟙 _) ≫ (Sh X).map f ≫ (𝟙 _) = (Sh X).map f
    rw [Category.id_comp,Category.comp_id]
  have hv : f.app (op U) (s ⊗ₜ[Γ(X,U)] t) = t ⊗ₜ[Γ(X,U)] s := rfl
  rw [h]
  exact (sheafification_map_native_pure_input f U (s ⊗ₜ[Γ(X,U)] t)).trans
    (congrArg ((eta (raw N M)).app (op U)).hom hv)

theorem actual_native_open_tensor_pair_frame_comm
    (M N : X.Modules) (U : X.Opens)
    (a : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι)
    (b : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ N.restrict U.ι) :
    Scheme.Modules.Hom.app (X := X) (TauCeti.SheafOfModules.tensorProductComm X.sheaf M N).hom U
      (ambientCompatibleFrameSection (siteTensor M N) U (actualNativeOpenTensorPairFrame M N U a b)) =
      ambientCompatibleFrameSection (siteTensor N M) U (actualNativeOpenTensorPairFrame N M U b a) := by
  let g : siteTensor M N ⟶ siteTensor N M :=
    (TauCeti.SheafOfModules.tensorProductComm X.sheaf M N).hom
  exact (congrArg (g.app U).hom (actual_native_open_tensor_pair_frame_is_pure M N U a b)).trans
    ((pureSection_tensorProductComm M N U (ambientCompatibleFrameSection M U a)
      (ambientCompatibleFrameSection N U b)).trans
      (actual_native_open_tensor_pair_frame_is_pure N M U b a).symm)

end
end EPI.ActualSiteTensorSection
