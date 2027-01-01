import EPIPaperISexticOriginalCobleActualEiCalibratedWeightOne
import EPIPaperISexticOriginalCobleEiNormalSquareCalibrated
import EPIPaperISexticOriginalCobleOriginalCubicSquareOnOldGammaExceptionalUnion

/-! Keep one fixed actual cubic and one actual global τ/cubic
normal comparison on each original E_i; both ordered contacts
will use precisely these same choices. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeAmbientHomCoefficientOverlap EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K v
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev z (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev G := originalCobleStrictTransformIdeal K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev N := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev W₀ := (originalCobleDVRSecondGlobalWToSecond K v).ker
private abbrev L (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj (G K).sheaf
private abbrev N₀ : (S K).Modules := (Scheme.Modules.pullback (j K v)).obj (N K v).sheaf
private abbrev N' (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj (N₀ K v)
private abbrev H (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj ((J K)^2).sheaf
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

structure OriginalCobleEiPhysicalCubicCalibrationData (i : Fin 10) where
  c : planeGrade K 3
  κ : K
  κ_ne : κ≠0
  cubic_node_ne : originalCobleCubicAtNode K (originalCobleFinTenOrder i) c.val≠0
  cubic_dehom : originalCobleCubicDehomPullback K c=
    Polynomial.C κ * originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i)
  a : Z K i ⟶ (originalCobleOldCubicFrameNeighbourhood K i c).toScheme
  ha : a≫(originalCobleOldCubicFrameNeighbourhood K i c).ι=z K i
  cubicFrame : (O (S K)).restrict (originalCobleOldCubicFrameNeighbourhood K i c).ι ≅
    (D K i).sheaf.restrict (originalCobleOldCubicFrameNeighbourhood K i c).ι
  cubic_inclusion : cubicFrame.hom≫(restrictFunctor (originalCobleOldCubicFrameNeighbourhood K i c).ι).map
    ((D K i).sheafι≫originalCobleOldCubicSquarePulledArrow K c) =
      (restrictFunctor (originalCobleOldCubicFrameNeighbourhood K i c).ι).map (originalCobleOldSexticPulledArrow K)
  F : OriginalCobleEiCubicTensorProductData K i
  eτ : O (E K i) ≅ siteTensor (L K i) (N' K v i)
  eNorm : N' K v i ≅ H K i
  tau_read :
    ∀ (U : (Y K v).Opens) (a : O U.toScheme ≅ (W₀ K v).sheaf.restrict U.ι)
      (b : O U.toScheme ≅ (N K v).sheaf.restrict U.ι)
      (g : O ((j K v) ⁻¹ᵁ U).toScheme ≅ (G K).sheaf.restrict ((j K v) ⁻¹ᵁ U).ι),
      OriginalCobleEiTauNormalFrameReadback K v i eτ U a b g
  normal_trace :
    ∀ (U : (E K i).Opens) (aa : O U.toScheme ≅ (N' K v i).restrict U.ι)
      (b : O U.toScheme ≅ (H K i).restrict U.ι) (g : O U.toScheme ≅ (L K i).restrict U.ι),
      ambientNativeHomFrameCoefficient eNorm.hom U aa b =
        ambientNativeHomFrameCoefficient
          (originalCobleEiNormalToCubicTensorBridge K v i eτ
            (originalCobleOldCubicFrameOnUnionFromAmbient K i (originalCobleOldCubicFrameNeighbourhood K i c) a ha cubicFrame) F).hom U
          (actualNativeOpenTensorPairFrame (N' K v i) (L K i) U aa g)
          (actualNativeOpenTensorPairFrame (H K i) (L K i) U b g)
  radiusIso : (Scheme.Modules.pullback (j K v)).obj ((J₂ K v)^2).sheaf ≅ ((J K)^2).sheaf
  radius_same_inclusion : radiusIso.hom≫((J K)^2).sheafι=nativePulledIncludedIdeal (j K v) ((J₂ K v)^2)

theorem exists_original_coble_Ei_physical_cubic_calibration_data (i : Fin 10) :
    Nonempty (OriginalCobleEiPhysicalCubicCalibrationData K v i) := by
  obtain ⟨c,κ,hκ,hNode,hC,a,ha,e,_,he,_⟩ :=
    original_coble_single_cubic_square_trivialises_on_actual_Gamma_union_Ei K i
  obtain ⟨F⟩ := exists_original_coble_Ei_cubic_tensor_product_data K i
  let eZ' := originalCobleOldCubicFrameOnUnionFromAmbient K i (originalCobleOldCubicFrameNeighbourhood K i c) a ha e
  obtain ⟨eτ,eNorm,hτ,hTrace⟩ :=
    original_coble_actual_Ei_normal_square_calibrated_coefficients K v i eZ' F
  obtain ⟨eR,heR⟩ := original_coble_actual_second_first_exceptional_power_on_old_native_module K v 2
  exact ⟨⟨c,κ,hκ,hNode,hC,a,ha,e,he,F,eτ,eNorm,hτ,hTrace,eR,heR⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
