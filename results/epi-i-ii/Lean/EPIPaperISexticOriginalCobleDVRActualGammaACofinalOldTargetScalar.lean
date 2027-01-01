import EPIPaperISexticOriginalCobleDVRActualGammaAOldExtendingCalibratedScalar
import EPIPaperICobleWholePlaneXZeroScalarPullback
import EPIPaperISexticOriginalCobleDVRSecondOldCofinalFirstSection
import EPIActualNativePullbackDirectSubopenValue

/-! Restrict the one actual old extending-target ell·α^q frame comparison to every genuine cofinal old preimage, preserving the same structural ell scalar. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPIPaperI.CobleWholePlaneXZeroConstants
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open EPI.ActualNativeLaurentChartReadback EPI.ActualNativeRegularProductPullback
open EPI.ActualSmallerOpenPullbackFrame EPI.ActualNativePulledFrameUnit
open EPI.ActualNativeDoubleProductImage
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev U₀ := originalCobleDVRSecondAffineOldOpen K (v K) (U K)
private abbrev r := originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K)
private abbrev T := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev S := OriginalCobleGluedOldArm K
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev j := originalCobleDVRSecondCentralOldInclusion K (v K)≫originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
private abbrev M (n : ℤ) := originalCobleOldNativePulledTwistInt K n
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev B₀ (q : ℕ) (n : ℤ) := product ((D K)^q) (product ((J K)^(2*q)) (M K n))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev n (d : ℕ) := d%6
private abbrev q (d : ℕ) := d/6

theorem original_coble_actual_GammaA_cofinal_old_target_scalar_value
    (d : ℕ) (A : OriginalCobleExtendingTargetOldInsertionData K (v K) d (q d))
    (e : B₀ K (q d) ((n d : ℤ)+((6*q d : ℕ):ℤ)) ≅ M K (n d : ℤ))
    (he : e.hom≫originalCobleOldNativePulledSexticPower K (q d) (n d)=
      doubleProductι ((J K)^(2*q d)) ((D K)^(q d)) (M K ((n d : ℤ)+((6*q d : ℕ):ℤ))))
    (R : (X K).Opens) (hT : R≤T K) (hR : R≤p K ⁻¹ᵁ (U K).val)
    (b : O R.toScheme ≅ (B K d).restrict R.ι)
    (hb : b=nativeDirectSubopenFrame hT (B K d) (originalCobleActualGammaARawTotalTargetFrame K d)) :
    let V := j K ⁻¹ᵁ R
    let hV := original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K) R hR
    let hF := hV.trans (originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K))
    let a : Γ(S K,V) := (j K).app R ((p K).appLE (U K).val R hR (α K))
    (originalCobleActualOldExtendingCalibratedIso K d A e).hom.app V
      (ambientCompatibleFrameSection ((pullback (j K)).obj (B K d)) V
        (pullbackOpenFrame (j K) R (B K d) b)) =
      (originalCobleActualOldXzeroFrameScalarOn K V hF d * a^(q d)) • ambientCompatibleFrameSection (M K (n d : ℤ)) V
        (originalCoblePulledSexticPowerFramedData K (p₀ K) (q d) (n d) 0 V hF).sourceFrame := by
  let V := j K ⁻¹ᵁ R
  let hV := original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K) R hR
  let hF := originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K)
  let h₀ := (originalCobleDVRSecondGlobalPrincipalOpen_old_g_preimage K (v K) (r K)).ge
  let E := originalCobleActualOldExtendingCalibratedIso K d A e
  let L := (pullback (j K)).obj (B K d)
  let N := M K (n d : ℤ)
  let c₀ := (originalCoblePulledSexticPowerFramedData K (p₀ K) (q d) (n d) 0 (U₀ K).val hF).sourceFrame
  let c₁ := (originalCoblePulledSexticPowerFramedData K (p₀ K) (q d) (n d) 0 V (hV.trans hF)).sourceFrame
  let s := ambientCompatibleFrameSection L (U₀ K).val (restrictedPulledProductFrame (j K) (B K d) (T K)
    (U₀ K).val h₀ (originalCobleActualGammaARawTotalTargetFrame K d))
  let t := ambientCompatibleFrameSection N (U₀ K).val c₀
  let ρ := (S K).presheaf.map (homOfLE hV).op
  let a₀ := originalCobleDVRSecondAffineReduction K (v K) (U K) (α K)
  let a := (j K).app R ((p K).appLE (U K).val R hR (α K))
  have ha : a=ρ a₀ := original_coble_actual_old_cofinal_first_section_reduction K (v K) (U K) R hR (α K)
  have hS : ambientCompatibleFrameSection L V (pullbackOpenFrame (j K) R (B K d) b) =
      L.presheaf.map (homOfLE hV).op s :=
    (congrArg (fun b => ambientCompatibleFrameSection L V (pullbackOpenFrame (j K) R (B K d) b)) hb).trans
      (actual_native_pullback_direct_subopen_frame_value (j K) (B K d) hT (U₀ K).val h₀ hV
        (originalCobleActualGammaARawTotalTargetFrame K d))
  let G := Proj.twistingSheaf (planeGrade K) (n d : ℤ)
  let P := originalCobleSexticPowerFrameOpen K 0
  let e₀ := originalCobleSexticPowerTwistFrame K (n d : ℤ) 0
  let t₀ := ambientCompatibleFrameSection G P e₀
  have hC₀ : t=actualNativePullSectionLE (p₀ K) G P (U₀ K).val hF t₀ :=
    actual_smaller_open_pullback_frame_ambient_section (p₀ K) P (U₀ K).val hF G e₀
  have hC₁ : ambientCompatibleFrameSection N V c₁=actualNativePullSectionLE (p₀ K) G P V (hV.trans hF) t₀ :=
    actual_smaller_open_pullback_frame_ambient_section (p₀ K) P V (hV.trans hF) G e₀
  have hC : N.presheaf.map (homOfLE hV).op t=ambientCompatibleFrameSection N V c₁ :=
    (congrArg (N.presheaf.map (homOfLE hV).op).hom hC₀).trans
      ((actualNativePullSectionLE_restrict_source (p₀ K) G P hF hV t₀).trans hC₁.symm)
  let ell₀ := originalCobleActualOldXzeroFrameScalarOn K (U₀ K).val hF d
  let ellV := originalCobleActualOldXzeroFrameScalarOn K V (hV.trans hF) d
  have hell : ρ ell₀=ellV :=
    actual_plane_Xzero_scalar_restrict K (p₀ K) (U₀ K).val V hF hV
      (originalCobleActualPlaneCutXzeroScalar K d)
  have hFull : E.hom.app (U₀ K).val s=(ell₀*a₀^(q d))•t :=
    original_coble_actual_GammaA_old_extending_calibrated_scalar_value K d A e he
  have hVal : ρ (ell₀*a₀^(q d))=ellV*a^(q d) :=
    (map_mul ρ.hom ell₀ (a₀^(q d))).trans
      (congrArg₂ (·*·) hell ((map_pow ρ.hom a₀ (q d)).trans (congrArg (·^(q d)) ha.symm)))
  calc
    _ = E.hom.app V (L.presheaf.map (homOfLE hV).op s) := congrArg (E.hom.app V).hom hS
    _ = N.presheaf.map (homOfLE hV).op (E.hom.app (U₀ K).val s) :=
      ConcreteCategory.congr_hom (E.hom.mapPresheaf.naturality (homOfLE hV).op) s
    _ = N.presheaf.map (homOfLE hV).op ((ell₀*a₀^(q d))•t) := congrArg (N.presheaf.map (homOfLE hV).op).hom hFull
    _ = (ρ (ell₀*a₀^(q d))) • N.presheaf.map (homOfLE hV).op t := N.map_smul (homOfLE hV) (ell₀*a₀^(q d)) t
    _ = _ := congrArg₂ (fun x y => x•y) hVal hC

end EPIPaperISexticProj.E0AlgebraicSpecialization
