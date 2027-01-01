import EPIPaperISexticOriginalCobleDVRSecondActualOldNormalAllFrames
import EPIActualNativePullbackUnitTensorAllFrames
import EPIPaperISexticOriginalCobleStrictTransformExceptionalFibreIntersection

/-! The actual τ-product frame on the original X₀ pulls to the same
actual individual E_i. Keep the exact two consecutive native frame
values, so the later common Γ-line cancellation is normalized. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularProductNormalLine
open EPI.ActualNativeRegularIdealProductSameInsertion EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev j : S K ⟶ Y K v :=
  originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev I := (originalCobleDVRSecondGlobalWToSecond K v).ker
private abbrev J := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev N₀ := (pullback (j K v)).obj (J K v).sheaf
private abbrev L (i : Fin 10) := (pullback (p K i)).obj (D K).sheaf
private abbrev N (i : Fin 10) := (pullback (p K i)).obj (N₀ K v)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev V (U : (Y K v).Opens) := (j K v) ⁻¹ᵁ U
private abbrev W (i : Fin 10) (U : (Y K v).Opens) := (p K i) ⁻¹ᵁ V K v U

def OriginalCobleEiTauNormalFrameReadback
    (i : Fin 10) (e : O (E K i) ≅ siteTensor (L K i) (N K v i))
    (U : (Y K v).Opens) (a : O U.toScheme ≅ (I K v).sheaf.restrict U.ι)
    (b : O U.toScheme ≅ (J K v).sheaf.restrict U.ι)
    (c : O (V K v U).toScheme ≅ (D K).sheaf.restrict (V K v U).ι) : Prop :=
  actualNativeIncludedIdealValue (I K v) U (ambientCompatibleFrameSection (I K v).sheaf U a) *
    actualNativeIncludedIdealValue (J K v) U (ambientCompatibleFrameSection (J K v).sheaf U b) =
      (Y K v).presheaf.map U.leTop.op (originalCobleDVRSecondGlobalParameter K v) →
  (D K).sheafι.app (V K v U) (ambientCompatibleFrameSection (D K).sheaf (V K v U) c) =
    (j K v).app U ((I K v).sheafι.app U (ambientCompatibleFrameSection (I K v).sheaf U a)) →
  e.hom.app (W K v i U) (1 : Γ(E K i,W K v i U)) =
    ambientCompatibleFrameSection (siteTensor (L K i) (N K v i)) (W K v i U)
      (actualNativePullbackTensorTargetFrame (p K i) (D K).sheaf (N₀ K v) (V K v U)
        c (pullbackOpenFrame (j K v) U (J K v).sheaf b))

theorem original_coble_actual_Ei_tau_normal_frame_all_values (i : Fin 10) :
    ∃ e : O (E K i) ≅ siteTensor (L K i) (N K v i),
      ∀ (U : (Y K v).Opens) (a : O U.toScheme ≅ (I K v).sheaf.restrict U.ι)
        (b : O U.toScheme ≅ (J K v).sheaf.restrict U.ι)
        (c : O (V K v U).toScheme ≅ (D K).sheaf.restrict (V K v U).ι),
        OriginalCobleEiTauNormalFrameReadback K v i e U a b c := by
  obtain ⟨e₀,he₀⟩ := original_coble_actual_old_component_tau_normal_frame_all_actual_values K v
  have hD : HasNativeCofinalFrames (D K).sheaf :=
    ideal_hasNativeCofinalFrames (D K) (originalCobleOldStrictTransform_regular_principal_everywhere K)
  have hJ : HasNativeCofinalFrames (N₀ K v) :=
    pullback_hasNativeCofinalFrames (j K v) (J K v).sheaf
      (ideal_hasNativeCofinalFrames (J K v) (original_coble_actual_old_ambient_ideal_regular_principal_everywhere K v))
  obtain ⟨e,he⟩ := actual_pullback_unit_tensor_frame_all_values (p K i) (D K).sheaf (N₀ K v) hD hJ e₀
  refine ⟨e,?_⟩
  intro U a b c hEq hc
  exact he (V K v U) c (pullbackOpenFrame (j K v) U (J K v).sheaf b)
    (he₀ U a b c hEq hc)

end EPIPaperISexticProj.E0AlgebraicSpecialization
