import EPIPaperISexticOriginalCobleEiCubicTensorProductData
import EPIPaperISexticOriginalCobleDVRSecondEiTauNormalAllFrames
import EPIActualNativeLineTensorCancelAmbientCoefficient

/-! The original N_old ≅ J_old² with literal normal/cubic
calibration of the native Hom coefficient. The same τ frame and
same F/C² frame are retained in this strengthened comparison. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport
open EPI.ActualNativeLineHomCancellation EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open EPI.ActualNativeAmbientHomCoefficientOverlap
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v
private abbrev I := (originalCobleDVRSecondGlobalWToSecond K v).ker
private abbrev J := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev G := originalCobleStrictTransformIdeal K
private abbrev N (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj ((Scheme.Modules.pullback (j K v)).obj (J K v).sheaf)
private abbrev L (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj (G K).sheaf
private abbrev J₂ (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj (((originalCobleOldExceptionalIdeal K)^2).sheaf)
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev z (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def originalCobleEiNormalToCubicTensorBridge (i : Fin 10)
    (eτ : O (E K i) ≅ siteTensor (L K i) (N K v i))
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (z K i)).obj (D K i).sheaf)
    (F : OriginalCobleEiCubicTensorProductData K i) :
    siteTensor (N K v i) (L K i) ≅ siteTensor (J₂ K i) (L K i) :=
  TauCeti.SheafOfModules.tensorProductComm (E K i).sheaf (N K v i) (L K i) ≪≫
    eτ.symm ≪≫ originalCobleEiActualCubicTensorFrame K i eZ F

theorem original_coble_actual_Ei_normal_square_calibrated_coefficients
    (i : Fin 10)
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (z K i)).obj (D K i).sheaf)
    (F : OriginalCobleEiCubicTensorProductData K i) :
    ∃ (eτ : O (E K i) ≅ siteTensor (L K i) (N K v i)) (e : N K v i ≅ J₂ K i),
      (∀ (U : (Y K v).Opens) (a : O U.toScheme ≅ (I K v).sheaf.restrict U.ι)
        (b : O U.toScheme ≅ (J K v).sheaf.restrict U.ι)
        (c : O ((j K v) ⁻¹ᵁ U).toScheme ≅ (G K).sheaf.restrict ((j K v) ⁻¹ᵁ U).ι),
        OriginalCobleEiTauNormalFrameReadback K v i eτ U a b c) ∧
      ∀ (U : (E K i).Opens) (a : O U.toScheme ≅ (N K v i).restrict U.ι)
        (b : O U.toScheme ≅ (J₂ K i).restrict U.ι) (c : O U.toScheme ≅ (L K i).restrict U.ι),
        ambientNativeHomFrameCoefficient e.hom U a b =
          ambientNativeHomFrameCoefficient (originalCobleEiNormalToCubicTensorBridge K v i eτ eZ F).hom U
            (actualNativeOpenTensorPairFrame (N K v i) (L K i) U a c)
            (actualNativeOpenTensorPairFrame (J₂ K i) (L K i) U b c) := by
  obtain ⟨eτ,hτ⟩ := original_coble_actual_Ei_tau_normal_frame_all_values K v i
  have hG := originalCobleOldStrictTransform_regular_principal_everywhere K
  have hV := original_coble_actual_old_ambient_ideal_regular_principal_everywhere K v
  have hJ : RegularPrincipalAroundEveryPoint ((originalCobleOldExceptionalIdeal K)^2) := by
    intro x
    obtain ⟨U,hU,a,ha⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K x
    exact ⟨U,hU,a^2,(Commute.isRegular_iff (fun r => mul_comm (a^2) r)).mpr (ha 2).1,(ha 2).2⟩
  let p₀ := p K i
  have hN : HasNativeCofinalFrames (N K v i) :=
    pullback_hasNativeCofinalFrames p₀ ((Scheme.Modules.pullback (j K v)).obj (J K v).sheaf)
      (pullback_hasNativeCofinalFrames (j K v) (J K v).sheaf (ideal_hasNativeCofinalFrames (J K v) hV))
  have hL : HasNativeCofinalFrames (L K i) :=
    pullback_hasNativeCofinalFrames p₀ (G K).sheaf (ideal_hasNativeCofinalFrames (G K) hG)
  have hJ₂ : HasNativeCofinalFrames (J₂ K i) :=
    pullback_hasNativeCofinalFrames p₀ (((originalCobleOldExceptionalIdeal K)^2).sheaf)
      (ideal_hasNativeCofinalFrames _ hJ)
  obtain ⟨e,he⟩ := actual_native_siteTensor_common_line_cancel_ambient_coefficients
    (N K v i) (J₂ K i) (L K i) hN hJ₂ hL
      (originalCobleEiNormalToCubicTensorBridge K v i eτ eZ F)
  exact ⟨eτ,e,hτ,he⟩

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
