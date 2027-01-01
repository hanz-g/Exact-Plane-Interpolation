import EPIPaperISexticOriginalCobleDVRFirstPlaneFrameXzeroRestricted
import EPIPaperISexticOriginalCobleDVRFirstPlaneXzeroGenericSquareValue
import EPIPaperISexticOriginalCobleDVRFirstPhysicalProductOldFrame
import EPIActualNativePulledProductSameInsertionFrameValue

/-! The actual first X0 marked product frame maps to the same global base-field scalar as the actual positive plane-cut frame, without changing the actual included exceptional generator or the old marked product basis. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWholePlaneXZeroConstants
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativeSectionSubopenFrame
open EPI.ActualNativeRegularProductPullback EPI.ActualIdealTimesRegularFrame EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev Old := OriginalCobleGluedOldArm K
private abbrev j := originalCobleDVROldToFirst K v
private abbrev p := originalCobleDVRFirstProjection K v
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev J₀ := originalCobleOldExceptionalIdeal K
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H (i : Fin 3) := Proj.basicOpen (G K) (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev H₀ (i : Fin 3) := Proj.basicOpen (planeGrade K) (MvPolynomial.X i : MvPolynomial (Fin 3) K)
private abbrev V (U : (F K v).affineOpens) := originalCobleDVRSecondAffineOldOpen K v U
private abbrev ρ (U : (F K v).affineOpens) := originalCobleDVRSecondAffineReduction K v U
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_old_marked_product_included_generic_Xzero_target
    (U : (F K v).affineOpens)
    (hV : (V K v U).val ≤ (p₀ K) ⁻¹ᵁ H₀ K 0)
    (u : Γ(F K v,U.val))
    (hu₀ : IsSMulRegular Γ(Old K,(V K v U).val) (ρ K v U u))
    (hJ₀ : (J₀ K).ideal (V K v U) = Ideal.span (Set.singleton (ρ K v U u))) (d m : ℕ) :
    let N := originalCobleOldActualPulledTwist K d
    let Q := product ((J₀ K)^m) N
    let b := originalCobleActualOldPhysicalMarkedProductFrame K v U 0 hV u hu₀ hJ₀ d m
    let k := restrictedPulledProductFrame (p₀ K) (Proj.twistingSheaf (planeGrade K) (d:ℤ))
      (H₀ K 0) (V K v U).val hV (originalCobleActualOldPlaneXzeroFrame K d)
    (productι ((J₀ K)^m) N).app (V K v U).val (ambientCompatibleFrameSection Q (V K v U).val b) =
      originalCobleDVRSecondAffineReduction K v U (u^m) •
        ambientCompatibleFrameSection N (V K v U).val k := by
  let N := originalCobleOldActualPulledTwist K d
  let kPhysical := originalCobleActualOldPhysicalPlaneFrame K (V K v U).val 0 hV d
  let k := restrictedPulledProductFrame (p₀ K) (Proj.twistingSheaf (planeGrade K) (d:ℤ))
    (H₀ K 0) (V K v U).val hV (originalCobleActualOldPlaneXzeroFrame K d)
  have hk : kPhysical=k :=
    original_coble_actual_old_plane_frame_is_restricted_Xzero K (V K v U).val hV d
  exact (original_Coble_actual_old_physical_marked_product_frame_included_value K v U 0 hV u hu₀ hJ₀ d m).trans
    ((congrArg (fun r : Γ(Old K,(V K v U).val) =>
      r • ambientCompatibleFrameSection N (V K v U).val kPhysical)
      (map_pow (ρ K v U) u m).symm).trans
      (congrArg (fun e : O (V K v U).val.toScheme ≅ N.restrict (V K v U).val.ι =>
        originalCobleDVRSecondAffineReduction K v U (u^m) •
          ambientCompatibleFrameSection N (V K v U).val e) hk))
end EPIPaperISexticProj.E0AlgebraicSpecialization
