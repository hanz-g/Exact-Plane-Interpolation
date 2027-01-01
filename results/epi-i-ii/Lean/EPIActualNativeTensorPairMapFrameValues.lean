import EPIActualNativeOpenTensorPairFrame

/-! Coefficients of an actual pair tensor in both native frames
multiply. The left-unitor specialization gives the same literal
coefficient when a factor has a fixed global trivialization. -/
noncomputable section
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actualNativeTensorPairMapIso {X : Scheme.{u}} {A B C D : X.Modules}
    (e : A ≅ C) (f : B ≅ D) : siteTensor A B ≅ siteTensor C D :=
  TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := B) e ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := C) f

theorem actual_native_tensor_pair_map_frame_value
    {X : Scheme.{u}} {A B C D : X.Modules} (e : A ≅ C) (f : B ≅ D)
    (U : X.Opens) (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι)
    (c : O U.toScheme ≅ C.restrict U.ι) (d : O U.toScheme ≅ D.restrict U.ι)
    (r s : Γ(X,U))
    (he : e.hom.app U (ambientCompatibleFrameSection A U a) = r • ambientCompatibleFrameSection C U c)
    (hf : f.hom.app U (ambientCompatibleFrameSection B U b) = s • ambientCompatibleFrameSection D U d) :
    (actualNativeTensorPairMapIso e f).hom.app U
      (ambientCompatibleFrameSection (siteTensor A B) U (actualNativeOpenTensorPairFrame A B U a b)) =
      (r*s) • ambientCompatibleFrameSection (siteTensor C D) U (actualNativeOpenTensorPairFrame C D U c d) := by
  let a₀ := ambientCompatibleFrameSection A U a
  let b₀ := ambientCompatibleFrameSection B U b
  let c₀ := ambientCompatibleFrameSection C U c
  let d₀ := ambientCompatibleFrameSection D U d
  let l : siteTensor A B ≅ siteTensor C B :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := B) e
  let k : siteTensor C B ≅ siteTensor C D :=
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := C) f
  have ha := actual_native_open_tensor_pair_frame_is_pure A B U a b
  have hd := actual_native_open_tensor_pair_frame_is_pure C D U c d
  change k.hom.app U (l.hom.app U
    (ambientCompatibleFrameSection (siteTensor A B) U (actualNativeOpenTensorPairFrame A B U a b))) = _
  exact (congrArg (fun z => k.hom.app U (l.hom.app U z)) ha).trans
    ((congrArg (k.hom.app U).hom (pureSection_tensorCongrLeft (N := B) e U a₀ b₀)).trans
      ((pureSection_tensorCongrRight (M := C) f U (e.hom.app U a₀) b₀).trans
        ((congrArg₂ (pureSection C D U) he hf).trans
          ((pureSection_smul_smul C D U r s c₀ d₀).trans (congrArg ((r*s) • ·) hd.symm)))))

theorem actual_native_tensor_left_trivialized_frame_value
    {X : Scheme.{u}} {A B C : X.Modules} (e : A ≅ O X) (f : B ≅ C)
    (U : X.Opens) (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι)
    (c : O U.toScheme ≅ C.restrict U.ι) (r s : Γ(X,U))
    (he : e.hom.app U (ambientCompatibleFrameSection A U a) = r)
    (hf : f.hom.app U (ambientCompatibleFrameSection B U b) = s • ambientCompatibleFrameSection C U c) :
    Scheme.Modules.Hom.app (X := X) (TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := B) e ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf B ≪≫ f).hom U
      (ambientCompatibleFrameSection (siteTensor A B) U (actualNativeOpenTensorPairFrame A B U a b)) =
      (r*s) • ambientCompatibleFrameSection C U c := by
  let a₀ := ambientCompatibleFrameSection A U a
  let b₀ := ambientCompatibleFrameSection B U b
  let l : siteTensor A B ≅ siteTensor (O X) B :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := B) e
  let k : siteTensor (O X) B ≅ B :=
    TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf B
  have hP := actual_native_open_tensor_pair_frame_is_pure A B U a b
  have hl : l.hom.app U (ambientCompatibleFrameSection (siteTensor A B) U
      (actualNativeOpenTensorPairFrame A B U a b)) = pureSection (O X) B U r b₀ :=
    (congrArg (l.hom.app U).hom hP).trans
      ((pureSection_tensorCongrLeft (N := B) e U a₀ b₀).trans
        (congrArg (fun x => pureSection (O X) B U x b₀) he))
  change f.hom.app U (k.hom.app U (l.hom.app U _)) = _
  exact (congrArg (fun z => f.hom.app U (k.hom.app U z)) hl).trans
    ((congrArg (f.hom.app U).hom (pureSection_tensorUnitIsoLeft B U r b₀)).trans
      ((f.hom.app_smul r b₀).trans ((congrArg (r • ·) hf).trans (smul_smul r s _))))

end EPI.ActualSiteTensorSection
