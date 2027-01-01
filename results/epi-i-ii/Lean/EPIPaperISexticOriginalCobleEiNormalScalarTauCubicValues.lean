import EPIPaperISexticOriginalCobleEiNormalSquareCalibrated
import EPIActualNativeSwappedTrivializationCoefficient

/-! Read the calibrated old normal iso on the actual chosen native
E_i frames, from the τ and F/C² generator values. The same common
Gamma factor cancels, with its actual coefficient, not only degree. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualNativeAmbientHomCoefficientOverlap
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v
private abbrev J := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev G := originalCobleStrictTransformIdeal K
private abbrev N (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj ((Scheme.Modules.pullback (j K v)).obj (J K v).sheaf)
private abbrev L (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj (G K).sheaf
private abbrev J₂ (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj (((originalCobleOldExceptionalIdeal K)^2).sheaf)
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev z (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_Ei_normal_scalar_of_tau_and_cubic_values
    (i : Fin 10) (eτ : O (E K i) ≅ siteTensor (L K i) (N K v i))
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (z K i)).obj (D K i).sheaf)
    (F : OriginalCobleEiCubicTensorProductData K i)
    (e : N K v i ≅ J₂ K i) (U : (E K i).Opens)
    (a : O U.toScheme ≅ (N K v i).restrict U.ι)
    (b : O U.toScheme ≅ (J₂ K i).restrict U.ι)
    (c : O U.toScheme ≅ (L K i).restrict U.ι) (r : Γ(E K i,U))
    (hTrace : ambientNativeHomFrameCoefficient e.hom U a b =
      ambientNativeHomFrameCoefficient (originalCobleEiNormalToCubicTensorBridge K v i eτ eZ F).hom U
        (actualNativeOpenTensorPairFrame (N K v i) (L K i) U a c)
        (actualNativeOpenTensorPairFrame (J₂ K i) (L K i) U b c))
    (hτ : eτ.hom.app U (1 : Γ(E K i,U)) =
      ambientCompatibleFrameSection (siteTensor (L K i) (N K v i)) U
        (actualNativeOpenTensorPairFrame (L K i) (N K v i) U c a))
    (hCube : (originalCobleEiActualCubicTensorFrame K i eZ F).hom.app U (1 : Γ(E K i,U)) =
      r • ambientCompatibleFrameSection (siteTensor (J₂ K i) (L K i)) U
        (actualNativeOpenTensorPairFrame (J₂ K i) (L K i) U b c)) :
    ambientNativeHomFrameCoefficient e.hom U a b = r := by
  exact hTrace.trans (actual_native_coefficient_of_swapped_trivialization_comparison
    (N K v i) (J₂ K i) (L K i) eτ (originalCobleEiActualCubicTensorFrame K i eZ F)
    U a b c r hτ hCube)

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
