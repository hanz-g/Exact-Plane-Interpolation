import EPIPaperISexticOriginalCobleDVRSecondActualEulerProduct
import EPIPaperISexticOriginalCobleEiCubicTensorFrameSmallerOldOpen
import EPIPaperISexticOriginalCobleDVRActualGammaACofinalOldResidual
import EPIPaperISexticOriginalCobleDVRSecondEiPrescribedTauFrames
import EPIPaperISexticOriginalCobleOldEiCubicContactNeighbourhood
import EPIPaperISexticOriginalCobleEiChartRadiusRegularOld
import EPIActualNativeIdealPowerGeneratorFrame

/-! The actual old cofinal chart with prescribed corrected g/radius
and prescribed cubic neighbourhood has the exact F/C² tensor value.
Both factors are the same physical τ-pair and squared old radius;
the scalar is 1/(α C²) in the true old section ring. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualNativeRestrictedCommonFrame EPI.ActualOpenModuleFrame EPI.ActualSiteTensorSection
open EPI.ActualNativePulledIdealGeneratorFrameBasis EPI.ActualNativePulledFrameUnit EPI.ActualPullbackOpenFrame
open BiranII EPIPaperI.CobleSecondBlowupChart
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
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev z (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev G := originalCobleStrictTransformIdeal K
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K (v K) i
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev u := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
private abbrev I := (originalCobleDVRSecondCenter K (v K)).ideal (U K)
private abbrev R₀ := CommRingCat.of (actualReesChart (I K) (Q K).s)
private abbrev g₀ := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K) (Q K).s
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_Ei_prescribed_cubic_tensor_value
    (i : Fin 10) (c : planeGrade K 3)
    (a : Z K i ⟶ (originalCobleOldCubicFrameNeighbourhood K i c).toScheme)
    (ha : a≫(originalCobleOldCubicFrameNeighbourhood K i c).ι=z K i)
    (e : (O (S K)).restrict (originalCobleOldCubicFrameNeighbourhood K i c).ι ≅
      (D K i).sheaf.restrict (originalCobleOldCubicFrameNeighbourhood K i c).ι)
    (he : e.hom≫(restrictFunctor (originalCobleOldCubicFrameNeighbourhood K i c).ι).map
      ((D K i).sheafι≫originalCobleOldCubicSquarePulledArrow K c) =
        (restrictFunctor (originalCobleOldCubicFrameNeighbourhood K i c).ι).map (originalCobleOldSexticPulledArrow K))
    (F : OriginalCobleEiCubicTensorProductData K i)
    (r : C K i) (hT : r.A.val≤(T K).val) (hR : r.A.val≤π K ⁻¹ᵁ (U K).val)
    (hOld : j K ⁻¹ᵁ r.A.val≤originalCobleOldEiCubicContactNeighbourhood K i c)
    (w : Γ(Y K,(T K).val))
    (hRead : ∀ h : (⊤ : (Spec (R₀ K)).Opens)≤(g₀ K)⁻¹ᵁ (T K).val,
      (Scheme.ΓSpecIso (R₀ K)).hom ((g₀ K).appLE (T K).val ⊤ h w) =
        reesChartRatio (I K) (Q K).s (Q K).t)
    (hw : r.oldEquation=(Y K).presheaf.map (homOfLE hT).op w)
    (hr : r.radius=(π K).appLE (U K).val r.A.val hR (u K))
    (hAff : IsAffineOpen (j K ⁻¹ᵁ r.A.val))
    (hReg : IsRegular ((j K).app r.A.val r.radius))
    (hJ : (J K).ideal (⟨j K ⁻¹ᵁ r.A.val,hAff⟩ : (S K).affineOpens)=
      Ideal.span {((j K).app r.A.val r.radius)}) :
    let V : (S K).Opens := (j K) ⁻¹ᵁ r.A.val
    let W : (E K i).Opens := (p K i) ⁻¹ᵁ V
    let V₀ : (S K).affineOpens := ⟨V,hAff⟩
    let hP := (original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K) r.A.val hR).trans
      (originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K))
    let eJ := actualNativeIdealPowerGeneratorFrame (J K) V₀ ((j K).app r.A.val r.radius) hReg hJ 2
    let eG := originalCobleActualEiPrescribedTauGammaFrame K (A₀ K) (Q K) i r hT
    let eZ : O (Z K i) ≅ (Scheme.Modules.pullback (z K i)).obj (D K i).sheaf :=
      originalCobleOldCubicFrameOnUnionFromAmbient K i (originalCobleOldCubicFrameNeighbourhood K i c) a ha e
    let B : (E K i).Modules := siteTensor ((Scheme.Modules.pullback (p K i)).obj ((J K)^2).sheaf)
      ((Scheme.Modules.pullback (p K i)).obj (G K).sheaf)
    let frame : O W.toScheme ≅ B.restrict W.ι :=
      actualNativePullbackTensorTargetFrame (p K i) ((J K)^2).sheaf (G K).sheaf V eJ eG
    ∃ b : (Γ(S K,V))ˣ,
      (↑b : Γ(S K,V))=(j K).app r.A.val ((π K).appLE (U K).val r.A.val hR (α K)) *
        (originalCobleOldPulledCubicCoefficient K c 0 V hP)^2 ∧
      (let r₀ : Γ(E K i,W) := (p K i).app V (↑b⁻¹ : Γ(S K,V))
       (originalCobleEiActualCubicTensorFrame K i eZ F).hom.app W (1 : Γ(E K i,W)) =
         r₀ • ambientCompatibleFrameSection B W frame) := by
  let V : (S K).Opens := (j K) ⁻¹ᵁ r.A.val
  let V₀ : (S K).affineOpens := ⟨V,hAff⟩
  let hP := (original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K) r.A.val hR).trans
    (originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K))
  let a₀ := (j K).app r.A.val ((π K).appLE (U K).val r.A.val hR (α K))
  let b₀ := (j K).app r.A.val ((π K).appLE (U K).val r.A.val hR (u K))
  let g := (j K).app r.A.val ((π K).appLE (U K).val r.A.val hR (Q K).s.val)
  let eJ := actualNativeIdealPowerGeneratorFrame (J K) V₀ ((j K).app r.A.val r.radius) hReg hJ 2
  let eG := originalCobleActualEiPrescribedTauGammaFrame K (A₀ K) (Q K) i r hT
  have hTau := original_coble_actual_Ei_prescribed_tau_frame_values K (A₀ K) (Q K) w hRead i r hT hw
  have hRes := original_coble_actual_GammaA_cofinal_old_residual K (A₀ K) (Q K) r.A.val hR
  have hC := original_coble_old_Ei_cubic_contact_neighbourhood_coeff_unit K i c V hOld hP
  have hJ' : actualNativeIncludedIdealValue ((J K)^2) V
      (ambientCompatibleFrameSection ((J K)^2).sheaf V eJ)=b₀^2 :=
    (actual_native_ideal_power_generator_frame_included_value (J K) V₀
      ((j K).app r.A.val r.radius) hReg hJ 2).trans (congrArg (fun x => ((j K).app r.A.val x)^2) hr)
  have hG' : actualNativeIncludedIdealValue (G K) V
      (ambientCompatibleFrameSection (G K).sheaf V eG)=g :=
    hTau.2.2.2.trans (congrArg ((j K).app r.A.val).hom hTau.2.2.1)
  exact original_coble_actual_Ei_cubic_tensor_frame_on_smaller_old_open K i c
    (originalCobleOldCubicFrameNeighbourhood K i c) a ha e he F V (hOld.trans inf_le_left) hP eJ eG
    a₀ b₀ g hRes.2 hC hJ' hG' hRes.1

end EPIPaperISexticProj.E0AlgebraicSpecialization
