import EPIPaperISexticOriginalCobleDVRPlaneCutXzeroFrames
import EPIPaperICobleWholePlaneXZeroChosenNativeScalar
/-! Instantiate the fixed generic named whole-plane scalar exactly once on these three literal actual frames. The nonzero and value results are the existing generic choice results, not a new giant actual existential proof. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPIPaperI.CobleWholePlaneXZeroConstants EPIPaperI.CriticalProjectiveX0WeightFrame
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeRegularProductPullback EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Old := OriginalCobleGluedOldArm K
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H (i : Fin 3) := Proj.basicOpen (G K) (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev H₀ (i : Fin 3) := Proj.basicOpen (planeGrade K) (MvPolynomial.X i : MvPolynomial (Fin 3) K)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev σ := originalCobleDVRPlaneCut K
private abbrev M (d : ℕ) := Proj.twistingSheaf (G K) (d : ℤ)
private abbrev N (d : ℕ) := Proj.twistingSheaf (planeGrade K) (d : ℤ)
private abbrev hT : H₀ K 0 ≤ (σ K) ⁻¹ᵁ H K 0 := (originalCobleDVRPlaneCut_preimage_X₀ K).ge
private abbrev hi : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K)) ∈ G K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ 0)
private abbrev hi₀ : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K) ∈ planeGrade K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ 0)

def originalCobleActualPlaneCutXzeroScalar (d : ℕ) : K :=
  actualPlaneXZeroChosenNativeFrameScalar K ((Scheme.Modules.pullback (σ K)).obj (M K d)) (N K d)
    (originalCobleDVRPlaneTwistingCut_positive_iso K d)
    (originalCobleActualCutPlaneXzeroFrame K d) (originalCobleActualOldPlaneXzeroFrame K d)

omit [CharZero K] [IsAlgClosed K] in
theorem original_Coble_actual_plane_cut_Xzero_scalar_ne (d : ℕ) :
    originalCobleActualPlaneCutXzeroScalar K d≠0 :=
  actual_plane_Xzero_chosen_native_scalar_ne K ((Scheme.Modules.pullback (σ K)).obj (M K d)) (N K d)
    (originalCobleDVRPlaneTwistingCut_positive_iso K d)
    (originalCobleActualCutPlaneXzeroFrame K d) (originalCobleActualOldPlaneXzeroFrame K d)

set_option linter.defProp false in
def original_Coble_actual_plane_cut_Xzero_scalar_value (d : ℕ) :=
  actual_plane_Xzero_chosen_native_scalar_value K ((Scheme.Modules.pullback (σ K)).obj (M K d)) (N K d)
    (originalCobleDVRPlaneTwistingCut_positive_iso K d)
    (originalCobleActualCutPlaneXzeroFrame K d) (originalCobleActualOldPlaneXzeroFrame K d)
end EPIPaperISexticProj.E0AlgebraicSpecialization
