import EPIPaperISexticOriginalCobleOldPhysicalPlaneCanonicalFrame
import EPIPaperISexticOriginalCobleDVRPlaneTwistingCutCoordinateSection
import EPIActualNativePulledProductSameInsertionSmallFrameValue
/-! Own the three same literal actual plane coordinate frames, independently of choosing a whole-plane scalar. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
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
def originalCobleActualDVRPlaneXzeroFrame (d : ℕ) :
    O (H K 0).toScheme ≅ (M K d).restrict (H K 0).ι :=
  signedNativeChartFrame (G K) (hi K) (H K 0) le_rfl (d : ℤ)

def originalCobleActualOldPlaneXzeroFrame (d : ℕ) :
    O (H₀ K 0).toScheme ≅ (N K d).restrict (H₀ K 0).ι :=
  signedNativeChartFrame (planeGrade K) (hi₀ K) (H₀ K 0) le_rfl (d : ℤ)

def originalCobleActualCutPlaneXzeroFrame (d : ℕ) :
    O (H₀ K 0).toScheme ≅ ((Scheme.Modules.pullback (σ K)).obj (M K d)).restrict (H₀ K 0).ι :=
  restrictedPulledProductFrame (σ K) (M K d) (H K 0) (H₀ K 0) (hT K)
    (originalCobleActualDVRPlaneXzeroFrame K d)

end EPIPaperISexticProj.E0AlgebraicSpecialization
