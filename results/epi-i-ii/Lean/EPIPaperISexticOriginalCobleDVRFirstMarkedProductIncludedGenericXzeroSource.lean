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

theorem original_coble_actual_first_marked_product_included_generic_Xzero_source
    (U : (F K v).affineOpens)
    (hi : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K)) ∈ G K 1)
    (hU : U.val ≤ (p K v) ⁻¹ᵁ H K 0)
    (u : Γ(F K v,U.val)) (hu : IsSMulRegular Γ(F K v,U.val) u)
    (hJ : (J K v).ideal U = Ideal.span (Set.singleton u)) (d m : ℕ) :
    let M := originalCobleDVRFirstPulledPlaneTwist K v d
    let P := originalCobleDVRFirstMarkedPlaneTwist K v d m
    let a := original_Coble_DVR_first_physical_ambient_frame K v U 0 hi hU u hu hJ d m
    let c := restrictedPulledProductFrame (p K v) (Proj.twistingSheaf (G K) (d:ℤ))
      (H K 0) U.val hU (originalCobleActualDVRPlaneXzeroFrame K d)
    (productι ((J K v)^m) M).app U.val (ambientCompatibleFrameSection P U.val a) =
      u^m • ambientCompatibleFrameSection M U.val c := by
  let M := originalCobleDVRFirstPulledPlaneTwist K v d
  let cPhysical := originalCobleDVRFirstPhysicalPlaneFrame K v U 0 hi hU d
  let c := restrictedPulledProductFrame (p K v) (Proj.twistingSheaf (G K) (d:ℤ))
    (H K 0) U.val hU (originalCobleActualDVRPlaneXzeroFrame K d)
  have hc : cPhysical=c :=
    original_coble_actual_first_plane_frame_is_restricted_Xzero K v U hU d
  exact (original_Coble_DVR_first_physical_ambient_frame_included_value K v U 0 hi hU u hu hJ d m).trans
    (congrArg (fun e : O U.val.toScheme ≅ M.restrict U.val.ι =>
      u^m • ambientCompatibleFrameSection M U.val e) hc)
end EPIPaperISexticProj.E0AlgebraicSpecialization
