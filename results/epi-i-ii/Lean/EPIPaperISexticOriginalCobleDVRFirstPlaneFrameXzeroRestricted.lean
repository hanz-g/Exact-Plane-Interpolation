import EPIPaperISexticOriginalCobleDVRPlaneCutXzeroFrameScalar
import EPIPaperISexticOriginalCobleOldPulledTwistSquareComparison
import EPIActualNativeSquareFullPullbackFrameScalar
import EPIPaperISexticOriginalCobleDVRFirstPhysicalFrameIncludedValue
/-! Actual old plane comparison on each first X0 chart. Both
ordered contacts will read the same single base-field λ_d fixed on
the whole old plane chart. No old coordinate coefficient-one theorem
or branchwise scalar is assumed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWholePlaneXZeroConstants
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeRegularProductPullback EPI.ActualNativePulledFrameUnit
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
private abbrev σ := originalCobleDVRPlaneCut K
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H := Proj.basicOpen (G K) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev H₀ := Proj.basicOpen (planeGrade K) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K)
private abbrev M (d : ℕ) := Proj.twistingSheaf (G K) (d : ℤ)
private abbrev N (d : ℕ) := Proj.twistingSheaf (planeGrade K) (d : ℤ)
private abbrev hCut : H₀ K ≤ (σ K) ⁻¹ᵁ H K := (originalCobleDVRPlaneCut_preimage_X₀ K).ge
private abbrev hi : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K)) ∈ G K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ 0)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
/-- Both named physical frames are exactly the restricted pullbacks
of the same signed X0 frames used in the plane-cut scalar theorem. -/
theorem original_coble_actual_first_plane_frame_is_restricted_Xzero
    (U : (F K v).affineOpens) (hU : U.val≤(p K v) ⁻¹ᵁ H K) (d : ℕ) :
    originalCobleDVRFirstPhysicalPlaneFrame K v U 0 (hi K) hU d =
      restrictedPulledProductFrame (p K v) (M K d) (H K) U.val hU
        (originalCobleActualDVRPlaneXzeroFrame K d) := rfl

omit v in
theorem original_coble_actual_old_plane_frame_is_restricted_Xzero
    (V : (Old K).Opens) (hV : V≤(p₀ K) ⁻¹ᵁ H₀ K) (d : ℕ) :
    originalCobleActualOldPhysicalPlaneFrame K V 0 hV d =
      restrictedPulledProductFrame (p₀ K) (N K d) (H₀ K) V hV
        (originalCobleActualOldPlaneXzeroFrame K d) := rfl
end EPIPaperISexticProj.E0AlgebraicSpecialization
