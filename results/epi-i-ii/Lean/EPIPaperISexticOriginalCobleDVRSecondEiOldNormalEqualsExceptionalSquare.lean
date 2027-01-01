import EPIPaperISexticOriginalCobleOldEiGammaTotalProductPullback
import EPIPaperISexticOriginalCobleDVRSecondOldComponentNormalLine
import EPIPaperISexticOriginalCobleOldEiCubicFactorPullbackFromUnion
import EPIActualNativePullbackTensorCofinalIso
import EPIActualNativeRegularIdealSiteTensorProductIso
import EPIActualNativeLineTensorCancelIso

/-! The true old component's normal line on the original E_i
equals the square of the true old exceptional ideal module there.
This comparison uses the same actual cubic frame on Γ∪E_i and
the actual global τ product frame, not a degree-only replacement. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport
open EPI.ActualNativeRegularIdealProductSameInsertion EPI.ActualSiteTensorSection
open EPI.ActualNativeLineHomCancellation EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev G := originalCobleStrictTransformIdeal K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev z (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_old_component_normal_line_on_Ei_equals_exceptional_square
    (i : Fin 10)
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (z K i)).obj (D K i).sheaf) :
    Nonempty ((Scheme.Modules.pullback (p K i)).obj
      ((Scheme.Modules.pullback (j K v)).obj (V K v).sheaf) ≅
      (Scheme.Modules.pullback (p K i)).obj ((J K)^2).sheaf) := by
  let P := Scheme.Modules.pullback (p K i)
  let N₀ := (Scheme.Modules.pullback (j K v)).obj (V K v).sheaf
  let L := P.obj (G K).sheaf
  let N := P.obj N₀
  let J₂ := P.obj ((J K)^2).sheaf
  have hG := originalCobleOldStrictTransform_regular_principal_everywhere K
  have hV := original_coble_actual_old_ambient_ideal_regular_principal_everywhere K v
  have hJ : RegularPrincipalAroundEveryPoint ((J K)^2) := by
    intro x
    obtain ⟨U,hU,a,ha⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K x
    exact ⟨U,hU,a^2,(Commute.isRegular_iff (fun r => mul_comm (a^2) r)).mpr (ha 2).1,(ha 2).2⟩
  have hGf : HasNativeCofinalFrames (G K).sheaf := ideal_hasNativeCofinalFrames (G K) hG
  have hJf : HasNativeCofinalFrames ((J K)^2).sheaf := ideal_hasNativeCofinalFrames ((J K)^2) hJ
  have hNf : HasNativeCofinalFrames N₀ :=
    pullback_hasNativeCofinalFrames (j K v) (V K v).sheaf (ideal_hasNativeCofinalFrames (V K v) hV)
  obtain ⟨eN⟩ := original_coble_actual_old_component_normal_line_tensor_Gamma_is_unit K v
  obtain ⟨eP⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames (p K i) (G K).sheaf N₀ hGf hNf
  let eNorm : siteTensor N L ≅ O (E K i) :=
    TauCeti.SheafOfModules.tensorProductComm (E K i).sheaf N L ≪≫
      eP.symm ≪≫ P.mapIso eN ≪≫ EPI.ActualPullbackOpenFrame.pullbackUnitIso (p K i)
  obtain ⟨eProd,_⟩ := exists_actual_native_regular_ideal_site_tensor_product_iso ((J K)^2) (G K) hJ hG
  obtain ⟨eJG⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames (p K i) ((J K)^2).sheaf (G K).sheaf hJf hGf
  let u := P.map (((J K)^2 * G K).sheafHomOfLE (original_coble_old_total_twice_Gamma_ideal_le_cubic K i))
  let _ : IsIso u := original_coble_old_Ei_Gamma_total_product_pulled_inclusion_isIso K i
  let eC : O (E K i) ≅ P.obj (D K i).sheaf :=
    originalCobleOldEiCubicFactorPullbackFrame K i eZ
  let eCubic : siteTensor J₂ L ≅ O (E K i) :=
    eJG.symm ≪≫ P.mapIso eProd ≪≫ asIso u ≪≫ eC.symm
  exact actual_native_siteTensor_common_line_cancel_iso N J₂ L
    (pullback_hasNativeCofinalFrames (p K i) N₀ hNf)
    (pullback_hasNativeCofinalFrames (p K i) ((J K)^2).sheaf hJf)
    (pullback_hasNativeCofinalFrames (p K i) (G K).sheaf hGf) (eNorm ≪≫ eCubic.symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
