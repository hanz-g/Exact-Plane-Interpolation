import EPIActualNativeTensorPairMapFrameValues

/-! Actual weighted target tensor, trivializing its left factor,
retaining the middle radius frame, mapping the normal frame by
a calibrated scalar, and merging the two actual power frames. -/
noncomputable section
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actualNativeNestedTensorTrivialLeftIso {X : Scheme.{u}} {M R N P Q : X.Modules}
    (e : M≅O X) (f : N≅P) (g : siteTensor R P≅Q) :
    siteTensor (siteTensor M R) N ≅ Q :=
  let e₀ : siteTensor M R ≅ R :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := R) e ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf R ≪≫ Iso.refl R
  actualNativeTensorPairMapIso e₀ f ≪≫ g

theorem actual_native_nested_tensor_trivial_left_scalar
    {X : Scheme.{u}} {M R N P Q : X.Modules}
    (e : M≅O X) (f : N≅P) (g : siteTensor R P≅Q) (U : X.Opens)
    (a : O U.toScheme ≅ M.restrict U.ι) (b : O U.toScheme ≅ R.restrict U.ι)
    (c : O U.toScheme ≅ N.restrict U.ι) (d : O U.toScheme ≅ P.restrict U.ι)
    (w : O U.toScheme ≅ Q.restrict U.ι) (s t : Γ(X,U))
    (he : e.hom.app U (ambientCompatibleFrameSection M U a)=s)
    (hf : f.hom.app U (ambientCompatibleFrameSection N U c)=t • ambientCompatibleFrameSection P U d)
    (hg : g.hom.app U (ambientCompatibleFrameSection (siteTensor R P) U
      (actualNativeOpenTensorPairFrame R P U b d))=ambientCompatibleFrameSection Q U w) :
    (actualNativeNestedTensorTrivialLeftIso e f g).hom.app U
      (ambientCompatibleFrameSection (siteTensor (siteTensor M R) N) U
        (actualNativeOpenTensorPairFrame (siteTensor M R) N U
          (actualNativeOpenTensorPairFrame M R U a b) c)) =
      (s*t) • ambientCompatibleFrameSection Q U w := by
  let e₀ : siteTensor M R ≅ R :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := R) e ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf R ≪≫ Iso.refl R
  let a₀ : Γ(M,U) := ambientCompatibleFrameSection M U a
  let b₀ : Γ(R,U) := ambientCompatibleFrameSection R U b
  let l₀ : siteTensor M R ≅ siteTensor (O X) R :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := R) e
  let k₀ : siteTensor (O X) R ≅ R :=
    TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf R
  have hPure := actual_native_open_tensor_pair_frame_is_pure M R U a b
  have hl : l₀.hom.app U (ambientCompatibleFrameSection (siteTensor M R) U
      (actualNativeOpenTensorPairFrame M R U a b))=pureSection (O X) R U s b₀ :=
    (congrArg (l₀.hom.app U).hom hPure).trans
      ((pureSection_tensorCongrLeft (N := R) e U a₀ b₀).trans
        (congrArg (fun x => pureSection (O X) R U x b₀) he))
  have hL : e₀.hom.app U (ambientCompatibleFrameSection (siteTensor M R) U
      (actualNativeOpenTensorPairFrame M R U a b))=s • ambientCompatibleFrameSection R U b := by
    change (Iso.refl R).hom.app U (k₀.hom.app U (l₀.hom.app U _))=s • b₀
    have hK : k₀.hom.app U (pureSection (O X) R U s b₀)=s • b₀ :=
      pureSection_tensorUnitIsoLeft R U s b₀
    exact (congrArg (fun z => (Iso.refl R).hom.app U (k₀.hom.app U z)) hl).trans
      ((congrArg ((Iso.refl R).hom.app U).hom hK).trans (by rfl))
  have hP := actual_native_tensor_pair_map_frame_value e₀ f U
    (actualNativeOpenTensorPairFrame M R U a b) c b d s t hL hf
  change g.hom.app U ((actualNativeTensorPairMapIso e₀ f).hom.app U _) = _
  exact (congrArg (g.hom.app U).hom hP).trans
    ((g.hom.app_smul (s*t) _).trans (congrArg ((s*t) • ·) hg))
end EPI.ActualSiteTensorSection
