import EPIActualSiteTensorLocalFrameValue
import EPIActualLiteralOpenTensorTopPureValue

/-! The actual native site tensor frame of any two native line
frames on an actual open, using the official literal open tensor
restriction and its exact pure-section readback. This is generic
in the original scheme and both original modules. -/
noncomputable section
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.ActualLiteralOpenTensorChain BiranII.LiteralOpenTensorRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actualNativeOpenTensorPairFrame
    {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens)
    (e : O U.toScheme ≅ M.restrict U.ι) (f : O U.toScheme ≅ N.restrict U.ι) :
    O U.toScheme ≅ (siteTensor M N).restrict U.ι :=
  (TauCeti.SheafOfModules.tensorProductUnitIsoLeft U.toScheme.sheaf (O U.toScheme)).symm ≪≫
    TauCeti.SheafOfModules.tensorProductCongrLeft U.toScheme.sheaf (N := O U.toScheme) e ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight U.toScheme.sheaf (M := M.restrict U.ι) f ≪≫
    (actualLiteralOpenRestrictTensorIso U M N).symm

theorem actual_native_open_tensor_pair_frame_is_pure
    {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens)
    (e : O U.toScheme ≅ M.restrict U.ι) (f : O U.toScheme ≅ N.restrict U.ι) :
    ambientCompatibleFrameSection (siteTensor M N) U (actualNativeOpenTensorPairFrame M N U e f) =
      pureSection M N U (ambientCompatibleFrameSection M U e) (ambientCompatibleFrameSection N U f) := by
  let s : Γ(M.restrict U.ι,⊤) := e.hom.app ⊤ (1 : Γ(U.toScheme,⊤))
  let t : Γ(N.restrict U.ι,⊤) := f.hom.app ⊤ (1 : Γ(U.toScheme,⊤))
  let J := actualLiteralOpenRestrictTensorIso U M N
  let L₀ := (TauCeti.SheafOfModules.tensorProductUnitIsoLeft U.toScheme.sheaf (O U.toScheme)).symm
  let L₁ := TauCeti.SheafOfModules.tensorProductCongrLeft U.toScheme.sheaf (N := O U.toScheme) e
  let L₂ := TauCeti.SheafOfModules.tensorProductCongrRight U.toScheme.sheaf (M := M.restrict U.ι) f
  have hLocal : (L₀ ≪≫ L₁ ≪≫ L₂).hom.val.app (op ⊤) (1 : Γ(U.toScheme,⊤)) =
      pureSection (M.restrict U.ι) (N.restrict U.ι) ⊤ s t :=
    actual_local_tensor_frame_value_at_one e f
  have hFrame :
      (actualNativeOpenTensorPairFrame M N U e f).hom.app ⊤ (1 : Γ(U.toScheme,⊤)) =
        J.inv.val.app (op ⊤) (pureSection (M.restrict U.ι) (N.restrict U.ι) ⊤ s t) := by
    change J.inv.val.app (op ⊤) ((L₀ ≪≫ L₁ ≪≫ L₂).hom.val.app (op ⊤) (1 : Γ(U.toScheme,⊤))) = _
    exact congrArg (J.inv.val.app (op ⊤)).hom hLocal
  let D := siteTensor M N
  let E := nativeOpenTopLinearEquiv D U
  have hv := congrArg (fun x : Γ(D.restrict U.ι,⊤) => E x) hFrame
  have ht : E (J.inv.val.app (op ⊤) (pureSection (M.restrict U.ι) (N.restrict U.ι) ⊤ s t)) =
      pureSection M N U (nativeOpenTopLinearEquiv M U s) (nativeOpenTopLinearEquiv N U t) :=
    actual_literal_open_tensor_inverse_pure_at_top U M N s t
  exact hv.trans ht

end EPI.ActualSiteTensorSection
