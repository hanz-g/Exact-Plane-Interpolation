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
set_option linter.defProp false in
def original_coble_actual_first_plane_Xzero_generic_square_value
    (U : (F K v).affineOpens)
    (hU : U.val≤(p K v) ⁻¹ᵁ H K)
    (hV : (j K v) ⁻¹ᵁ U.val≤(p₀ K) ⁻¹ᵁ H₀ K) (d : ℕ) :=
  actual_native_square_full_pullback_frame_value_of_scalar (p K v) (j K v) (p₀ K) (σ K)
    (originalCobleDVROldToFirst_over_plane K v) (M K d) (N K d)
    (originalCobleDVRPlaneTwistingCut_positive_iso K d)
    (originalCobleDVRFirstPulledPlaneTwist_old_actual_iso K v d)
    (original_coble_actual_old_pulled_twist_square_comparison K v d)
    (H K) U.val (H₀ K) hU (hCut K) hV
    (originalCobleActualDVRPlaneXzeroFrame K d) (originalCobleActualOldPlaneXzeroFrame K d)
    (actualPlaneXZeroBaseScalar K (originalCobleActualPlaneCutXzeroScalar K d))
    (original_Coble_actual_plane_cut_Xzero_scalar_value K d)
end EPIPaperISexticProj.E0AlgebraicSpecialization
