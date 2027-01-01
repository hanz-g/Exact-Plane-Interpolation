import EPIPaperISexticOriginalCobleActualEiPrescribedCubicTensorValue
import EPIPaperISexticOriginalCobleEiNormalScalarTauCubicValues
import EPIPaperISexticOriginalCobleActualEiCalibratedWeightOne

/-! Exact physical normal scalar on a chosen original labelled
cofinal chart: the true common cubic tensor value and true τ pair
cancel the SAME Γ frame. The resulting global weight-one iso reads
(α C²)^−1 against the actual oldEquation and squared radius. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open BiranII EPIPaperI.CobleSecondBlowupChart
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualIdealRegularFrame
open EPI.ActualNativeAmbientHomCoefficientOverlap EPI.ActualNativePulledIdealGeneratorFrameBasis
open EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev Y := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev z (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev G := originalCobleStrictTransformIdeal K
private abbrev J₂ := originalCobleDVRSecondPulledFirstExceptionalIdeal K (v K)
private abbrev N := originalCobleDVRSecondActualOldAmbientIdeal K (v K)
private abbrev W₀ := (originalCobleDVRSecondGlobalWToSecond K (v K)).ker
private abbrev L (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj (G K).sheaf
private abbrev N₀ : (S K).Modules := (Scheme.Modules.pullback (j K)).obj (N K).sheaf
private abbrev N' (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj (N₀ K)
private abbrev H (i : Fin 10) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj ((J K)^2).sheaf
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K (v K) i
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev u := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
private abbrev I := (originalCobleDVRSecondCenter K (v K)).ideal (U K)
private abbrev R₀ := CommRingCat.of (actualReesChart (I K) (Q K).s)
private abbrev g₀ := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K) (Q K).s
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_Ei_weight_one_calibrated_cubic_value
    (i : Fin 10) (c : planeGrade K 3)
    (a : Z K i ⟶ (originalCobleOldCubicFrameNeighbourhood K i c).toScheme)
    (ha : a≫(originalCobleOldCubicFrameNeighbourhood K i c).ι=z K i)
    (eC : (O (S K)).restrict (originalCobleOldCubicFrameNeighbourhood K i c).ι ≅
      (D K i).sheaf.restrict (originalCobleOldCubicFrameNeighbourhood K i c).ι)
    (heC : eC.hom≫(restrictFunctor (originalCobleOldCubicFrameNeighbourhood K i c).ι).map
      ((D K i).sheafι≫originalCobleOldCubicSquarePulledArrow K c) =
        (restrictFunctor (originalCobleOldCubicFrameNeighbourhood K i c).ι).map (originalCobleOldSexticPulledArrow K))
    (F : OriginalCobleEiCubicTensorProductData K i)
    (eτ : O (E K i) ≅ siteTensor (L K i) (N' K i)) (e : N' K i ≅ H K i)
    (hτ : ∀ (R : (Y K).Opens) (b : O R.toScheme ≅ (W₀ K).sheaf.restrict R.ι)
      (d : O R.toScheme ≅ (N K).sheaf.restrict R.ι)
      (g : O (j K ⁻¹ᵁ R).toScheme ≅ (G K).sheaf.restrict (j K ⁻¹ᵁ R).ι),
      OriginalCobleEiTauNormalFrameReadback K (v K) i eτ R b d g)
    (hTrace : ∀ (R : (E K i).Opens) (b : O R.toScheme ≅ (N' K i).restrict R.ι)
      (d : O R.toScheme ≅ (H K i).restrict R.ι) (g : O R.toScheme ≅ (L K i).restrict R.ι),
      ambientNativeHomFrameCoefficient e.hom R b d =
        ambientNativeHomFrameCoefficient
          (originalCobleEiNormalToCubicTensorBridge K (v K) i eτ
            (originalCobleOldCubicFrameOnUnionFromAmbient K i (originalCobleOldCubicFrameNeighbourhood K i c) a ha eC) F).hom R
          (actualNativeOpenTensorPairFrame (N' K i) (L K i) R b g)
          (actualNativeOpenTensorPairFrame (H K i) (L K i) R d g))
    (eR : (Scheme.Modules.pullback (j K)).obj ((J₂ K)^2).sheaf ≅ ((J K)^2).sheaf)
    (heR : eR.hom≫((J K)^2).sheafι=nativePulledIncludedIdeal (j K) ((J₂ K)^2))
    (r : C K i) (hT : r.A.val≤(T K).val) (hR : r.A.val≤π K ⁻¹ᵁ (U K).val)
    (hOld : j K ⁻¹ᵁ r.A.val≤originalCobleOldEiCubicContactNeighbourhood K i c)
    (w : Γ(Y K,(T K).val))
    (hRead : ∀ h : (⊤ : (Spec (R₀ K)).Opens)≤(g₀ K)⁻¹ᵁ (T K).val,
      (Scheme.ΓSpecIso (R₀ K)).hom ((g₀ K).appLE (T K).val ⊤ h w) =
        reesChartRatio (I K) (Q K).s (Q K).t)
    (hw : r.oldEquation=(Y K).presheaf.map (homOfLE hT).op w)
    (hr : r.radius=(π K).appLE (U K).val r.A.val hR (u K)) :
    let V : (S K).Opens := (j K) ⁻¹ᵁ r.A.val
    let W : (E K i).Opens := (f K i) ⁻¹ᵁ r.A.val
    let hP := (original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K) r.A.val hR).trans
      (originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K))
    let M₀ : (E K i).Modules := (Scheme.Modules.pullback (f K i)).obj (N K).sheaf
    let M₁ : (E K i).Modules := (Scheme.Modules.pullback (f K i)).obj ((J₂ K)^2).sheaf
    let b₀ : O W.toScheme ≅ M₀.restrict W.ι :=
      pullbackOpenFrame (f K i) r.A.val (N K).sheaf
        (generatorOpenIso (N K) r.A r.oldEquation r.old_regular.left r.old_ideal r.A.val le_rfl)
    let b₁ : O W.toScheme ≅ M₁.restrict W.ι :=
      pullbackOpenFrame (f K i) r.A.val ((J₂ K)^2).sheaf
        (originalCobleActualEiRadiusPowerFrame K (v K) i r 2)
    let e₀ : M₀ ≅ M₁ := originalCobleActualEiCalibratedWeightOneIso K (v K) i e eR
    ∃ b : (Γ(S K,V))ˣ,
      (↑b : Γ(S K,V))=(j K).app r.A.val ((π K).appLE (U K).val r.A.val hR (α K)) *
        (originalCobleOldPulledCubicCoefficient K c 0 V hP)^2 ∧
      (let s : Γ(E K i,W) := (p K i).app V (↑b⁻¹ : Γ(S K,V))
       e₀.hom.app W (ambientCompatibleFrameSection M₀ W b₀) =
         s • ambientCompatibleFrameSection M₁ W b₁) := by
  obtain ⟨_,hAff,hReg,hJ⟩ := original_coble_actual_Ei_chart_radius_generates_regularly_on_old K (v K) i r
  let V : (S K).Opens := (j K) ⁻¹ᵁ r.A.val
  let W : (E K i).Opens := (f K i) ⁻¹ᵁ r.A.val
  let V₀ : (S K).affineOpens := ⟨V,hAff⟩
  let eA := originalCobleActualEiPrescribedTauExceptionalFrame K (A₀ K) (Q K) i r hT
  let eB := originalCobleActualEiPrescribedTauOldFrame K (A₀ K) (Q K) i r hT
  let eG := originalCobleActualEiPrescribedTauGammaFrame K (A₀ K) (Q K) i r hT
  let eJ := actualNativeIdealPowerGeneratorFrame (J K) V₀ ((j K).app r.A.val r.radius) hReg hJ 2
  let bN := pullbackOpenFrame (p K i) V (N₀ K) (pullbackOpenFrame (j K) r.A.val (N K).sheaf eB)
  let bH := pullbackOpenFrame (p K i) V ((J K)^2).sheaf eJ
  let bL := pullbackOpenFrame (p K i) V (G K).sheaf eG
  let eZ := originalCobleOldCubicFrameOnUnionFromAmbient K i (originalCobleOldCubicFrameNeighbourhood K i c) a ha eC
  obtain ⟨b,hb,hB⟩ := original_coble_actual_Ei_prescribed_cubic_tensor_value K i c a ha eC heC F r hT hR hOld w hRead hw hr hAff hReg hJ
  have hTup := original_coble_actual_Ei_prescribed_tau_frame_values K (A₀ K) (Q K) w hRead i r hT hw
  have hτvalue := hτ r.A.val eA eB eG hTup.1 hTup.2.2.2
  let s : Γ(E K i,W) := (p K i).app V (↑b⁻¹ : Γ(S K,V))
  have hs : ambientNativeHomFrameCoefficient e.hom W bN bH = s :=
    original_coble_actual_Ei_normal_scalar_of_tau_and_cubic_values K (v K) i eτ eZ F e W bN bH bL s
      (hTrace W bN bH bL) hτvalue hB
  exact ⟨b,hb,original_coble_actual_Ei_calibrated_weight_one_frame_value K (v K) i e eR heR r
    hAff hReg hJ eB hTup.2.1 s hs⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
