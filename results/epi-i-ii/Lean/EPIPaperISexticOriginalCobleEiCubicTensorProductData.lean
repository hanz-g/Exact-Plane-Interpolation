import EPIPaperISexticOriginalCobleDVRSecondEiOldNormalEqualsExceptionalSquare
import EPIActualNativePullbackTensorAllFramesIso

/-! Keep the actual cubic factor comparison with both its native
same-inclusion ideal multiplication and the fixed all-frame
Scheme.Modules.pullback tensor iso. This data is needed to normalize the same
old normal line on both genuine ordered contacts. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport
open EPI.ActualNativeRegularIdealProductSameInsertion EPI.ActualSiteTensorSection
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev G := originalCobleStrictTransformIdeal K
private abbrev J := (originalCobleOldExceptionalIdeal K)^2
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev z (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev M := (J K).sheaf
private abbrev N := (G K).sheaf
private abbrev P (i : Fin 10) : (S K).Modules ⥤ (E K i).Modules := Scheme.Modules.pullback (p K i)
private abbrev MP (i : Fin 10) : (E K i).Modules := (P K i).obj (M K)
private abbrev NP (i : Fin 10) : (E K i).Modules := (P K i).obj (N K)
private abbrev TP (i : Fin 10) : (E K i).Modules := (P K i).obj (siteTensor (M K) (N K))
private abbrev CT (i : Fin 10) : (E K i).Modules := siteTensor (MP K i) (NP K i)

structure OriginalCobleEiCubicTensorProductData (i : Fin 10) where
  productIso : siteTensor (M K) (N K) ≅ (J K*G K).sheaf
  product_same_inclusion : productIso.hom ≫ (J K*G K).sheafι =
    (TauCeti.SheafOfModules.tensorProductIso (S K).sheaf (M K) (N K)).hom ≫
      tensorSheafificationComparison (J K) (N K) ≫ inclusion (J K) (N K) ≫ (G K).sheafι
  pullIso : TP K i ≅ CT K i
  pull_on_frames :
    ∀ (U : (S K).Opens) (a : O U.toScheme ≅ (M K).restrict U.ι)
      (b : O U.toScheme ≅ (N K).restrict U.ι)
      (V : (E K i).Opens) (hV : V ≤ (p K i) ⁻¹ᵁ U) (r : Γ(E K i,V)),
      pullIso.hom.app V
        (r • (TP K i).presheaf.map (homOfLE hV).op
          (ambientCompatibleFrameSection (TP K i)
            ((p K i) ⁻¹ᵁ U) (actualNativePullbackTensorSourceFrame (p K i) (M K) (N K) U a b))) =
      r • (CT K i).presheaf.map (homOfLE hV).op
        (ambientCompatibleFrameSection (CT K i) ((p K i) ⁻¹ᵁ U)
          (actualNativePullbackTensorTargetFrame (p K i) (M K) (N K) U a b))

theorem exists_original_coble_Ei_cubic_tensor_product_data (i : Fin 10) :
    Nonempty (OriginalCobleEiCubicTensorProductData K i) := by
  have hG := originalCobleOldStrictTransform_regular_principal_everywhere K
  have hJ : RegularPrincipalAroundEveryPoint (J K) := by
    intro x
    obtain ⟨U,hU,a,ha⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K x
    exact ⟨U,hU,a^2,(Commute.isRegular_iff (fun r => mul_comm (a^2) r)).mpr (ha 2).1,(ha 2).2⟩
  obtain ⟨eProduct,hProduct⟩ := exists_actual_native_regular_ideal_site_tensor_product_iso
    (J K) (G K) hJ hG
  obtain ⟨ePull,hPull⟩ := actual_native_pullback_tensor_iso_on_all_frames (p K i) (M K) (N K)
    (ideal_hasNativeCofinalFrames (J K) hJ) (ideal_hasNativeCofinalFrames (G K) hG)
  let eP : TP K i ≅ CT K i := ePull
  exact ⟨{productIso := eProduct,product_same_inclusion := hProduct,pullIso := eP,pull_on_frames := hPull}⟩

def originalCobleEiActualCubicTensorFrame (i : Fin 10)
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (z K i)).obj (D K i).sheaf)
    (F : OriginalCobleEiCubicTensorProductData K i) :
    O (E K i) ≅ CT K i := by
  let Q := P K i
  let u := Q.map ((J K*G K).sheafHomOfLE (original_coble_old_total_twice_Gamma_ideal_le_cubic K i))
  let _ : IsIso u := original_coble_old_Ei_Gamma_total_product_pulled_inclusion_isIso K i
  exact originalCobleOldEiCubicFactorPullbackFrame K i eZ ≪≫ (asIso u).symm ≪≫
    Q.mapIso F.productIso.symm ≪≫ F.pullIso

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
