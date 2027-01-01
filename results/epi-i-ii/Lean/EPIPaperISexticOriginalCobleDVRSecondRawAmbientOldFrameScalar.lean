import EPIPaperISexticOriginalCobleDVRFirstPhysicalProductFrameOldScalar
import EPIPaperISexticOriginalCobleDVRSecondGlobalNativePrincipalRange
import EPIPaperISexticOriginalCobleOldExtendingTargetInsertionData
import EPIActualNativeRestrictedPullbackCompositeFrameValue
import EPIPaperISexticOriginalCobleDVRSecondPhysicalRawTargetFrame

/-! Read the same native raw ambient basis on the actual second g-arm through the same old insertion comparison, retaining the one structural plane-cut scalar. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev Old := OriginalCobleGluedOldArm K
private abbrev j₀ := originalCobleDVROldToFirst K v
private abbrev j₂ := originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v
private abbrev p := originalCobleDVRSecondGlobalProjection K v
private abbrev p₁ := originalCobleDVRFirstProjection K v
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev J₀ := originalCobleOldExceptionalIdeal K
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H (i : Fin 3) := Proj.basicOpen (G K) (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev H₀ (i : Fin 3) := Proj.basicOpen (planeGrade K) (MvPolynomial.X i : MvPolynomial (Fin 3) K)
private abbrev P := OriginalCobleDVRSecondCentralPairIndex K v
private abbrev V (r : P K v) := (originalCobleDVRSecondGlobalPrincipalOpen K v r.U r.tg).val
private abbrev Wₐ (r : P K v) := originalCobleDVRSecondAffineOldOpen K v r.U
private abbrev W (r : P K v) := (Wₐ K v r).val
private abbrev ρ (r : P K v) := originalCobleDVRSecondAffineReduction K v r.U
private abbrev h₂ (r : P K v) := (originalCobleDVRSecondGlobalPrincipalOpen_old_g_preimage K v r).ge

theorem original_coble_actual_raw_second_ambient_Xzero_frame_scalar
    (r : P K v)
    (hi : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K)) ∈ G K 1)
    (hU : r.U.val ≤ (p₁ K v) ⁻¹ᵁ H K 0)
    (hW : W K v r ≤ (p₀ K) ⁻¹ᵁ H₀ K 0)
    (u : Γ(F K v,r.U.val)) (hu : IsSMulRegular Γ(F K v,r.U.val) u)
    (hu₀ : IsSMulRegular Γ(Old K,W K v r) (ρ K v r u))
    (hJ : (J K v).ideal r.U = Ideal.span (Set.singleton u))
    (hJ₀ : (J₀ K).ideal (Wₐ K v r) = Ideal.span (Set.singleton (ρ K v r u))) (d q : ℕ)
    (A : OriginalCobleExtendingTargetOldInsertionData K v d q) :
    let M := originalCobleDVRSecondExtendingAmbient K v d q
    let N := originalCobleOldActualInnerProduct K d q
    let e := original_Coble_DVR_first_physical_ambient_frame K v r.U 0 hi hU u hu hJ d (2*q)
    let e' := original_Coble_native_second_raw_ambient_frame K v r.U r.tg d q e
    let b := originalCobleActualOldPhysicalMarkedProductFrame K v r.U 0 hW u hu₀ hJ₀ d (2*q)
    (originalCobleOldActualAmbientProductIso K v d q A.firstIso).hom.app (W K v r)
      (ambientCompatibleFrameSection ((pullback (j₂ K v)).obj M) (W K v r)
        (restrictedPulledProductFrame (j₂ K v) M (V K v r) (W K v r) (h₂ K v r) e')) =
      originalCobleActualOldXzeroFrameScalarOn K (W K v r) hW d •
        ambientCompatibleFrameSection N (W K v r) b := by
  let L := originalCobleDVRFirstMarkedPlaneTwist K v d (2*q)
  let M := originalCobleDVRSecondExtendingAmbient K v d q
  let N := originalCobleOldActualInnerProduct K d q
  let e := original_Coble_DVR_first_physical_ambient_frame K v r.U 0 hi hU u hu hJ d (2*q)
  let e' := original_Coble_native_second_raw_ambient_frame K v r.U r.tg d q e
  let b := originalCobleActualOldPhysicalMarkedProductFrame K v r.U 0 hW u hu₀ hJ₀ d (2*q)
  let x := originalCobleDVRSecondCentralOldInclusion K v
  let hx := originalCobleDVRSecondCentralOldInclusion_over_old K v
  let c := originalCobleDVRSecondExtendingAmbient_old_pullbackComp K v x hx d q
  let hp := original_Coble_second_principal_chart_over_actual_first_affine K v r.U r.tg
  let E := actual_old_section_second_projection K v x hx
  let z := ambientCompatibleFrameSection ((pullback (j₂ K v)).obj M) (W K v r)
    (restrictedPulledProductFrame (j₂ K v) M (V K v r) (W K v r) (h₂ K v r) e')
  have hC : c.hom.app (W K v r) z =
      ambientCompatibleFrameSection ((pullback (j₀ K v)).obj L) (W K v r)
        (pullbackOpenFrame (j₀ K v) r.U.val L e) :=
    actual_native_restricted_pullback_composite_frame_whole_value
      (p K v) (j₂ K v) (j₀ K v) E L r.U.val (V K v r) hp (h₂ K v r) e
  change A.firstIso.hom.app (W K v r) (c.hom.app (W K v r) z) =
      originalCobleActualOldXzeroFrameScalarOn K (W K v r) hW d •
        ambientCompatibleFrameSection N (W K v r) b
  exact (congrArg (A.firstIso.hom.app (W K v r)).hom hC).trans
    (original_coble_actual_first_marked_product_Xzero_frame_on_old_scalar K v r.U hi hU hW u hu hu₀ hJ hJ₀
      d (2*q) A.firstIso A.first_same_insertion)

end EPIPaperISexticProj.E0AlgebraicSpecialization
