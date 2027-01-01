import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteOldResidualReadback
import EPIPaperISexticOriginalCobleDVRFirstPhysicalFrameIncludedValue
import EPIActualRegularPrincipalClosedAffine

/-! The exact whole chosen physical Γ_A unit cut admits the first
native product frame using its original radius u and plane X₀.
There is no independent arbitrary regular generator. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualRegularPrincipalClosedAffine EPI.ActualRegularPrincipalPullback
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeRegularIdealPullback EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K (v K)
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_GammaA_first_unit_open_has_point (A : D K) :
    ∃ x : F K, x ∈ (U K A).val := by
  obtain ⟨e,_,_⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso K A
  let j := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
  let E := Spec.map (CommRingCat.ofHom e.toRingHom)
  let z : Spec (CommRingCat.of (SrcA K)) := originalCobleActualABranchPrime K (false,0)
  let x := j (E z)
  let k := originalCobleDVRSecondCenterInclusion K (v K)
  have hx : x ∈ k ⁻¹ᵁ (U K A).val :=
    (congrArg (fun S : Set (OriginalCobleActualStrictTransform K) => x∈S)
      (originalCobleDVRSecondCenterAffineChart_range K (v K) (U K A))).mp ⟨E z,rfl⟩
  exact ⟨k x,(Scheme.Hom.mem_preimage k).mp hx⟩

theorem original_coble_actual_GammaA_first_radius_is_regular (A : D K) :
    IsRegular (u K A) := by
  have hJ : RegularPrincipalAroundEveryPoint (J K) := by
    intro x
    obtain ⟨W,hx,a,ha,hs⟩ := originalCobleDVRFirstMarkedExceptionalPower_regularPrincipal_everywhere K (v K) 1 x
    exact ⟨W,hx,a,ha,by simpa only [pow_one] using hs⟩
  exact affine_generator_regular_of_regular_principal_atlas (J K) hJ (U K A) (u K A)
    (originalCobleDVRActualGammaAFrameRadius_generates K A)

def originalCobleActualGammaAFirstPhysicalProductFrame (A : D K) (d m : ℕ) :
    O (U K A).val.toScheme ≅ (originalCobleDVRFirstMarkedPlaneTwist K (v K) d m).restrict (U K A).val.ι :=
  let hX : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K)) ∈ originalCobleDVRPlaneGrading K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ 0)
  let hU := original_Coble_DVR_unit_cut_le_plane_Xzero K (v K) (C K).t (A.α*A.y)
  original_Coble_DVR_first_physical_ambient_frame K (v K) (U K A) 0 hX hU
    (u K A) (original_coble_actual_GammaA_first_radius_is_regular K A).left
    (originalCobleDVRActualGammaAFrameRadius_generates K A) d m

theorem original_coble_actual_GammaA_first_physical_frame_value (A : D K) (d m : ℕ) :
    let hX : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K)) ∈ originalCobleDVRPlaneGrading K 1 :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ 0)
    let hU := original_Coble_DVR_unit_cut_le_plane_Xzero K (v K) (C K).t (A.α*A.y)
    let M := originalCobleDVRFirstPulledPlaneTwist K (v K) d
    let P := originalCobleDVRFirstMarkedPlaneTwist K (v K) d m
    (productι ((J K)^m) M).app (U K A).val
      (ambientCompatibleFrameSection P (U K A).val (originalCobleActualGammaAFirstPhysicalProductFrame K A d m)) =
      (u K A)^m • ambientCompatibleFrameSection M (U K A).val
        (originalCobleDVRFirstPhysicalPlaneFrame K (v K) (U K A) 0 hX hU d) :=
  original_Coble_DVR_first_physical_ambient_frame_included_value K (v K) (U K A) 0 _ _
    (u K A) (original_coble_actual_GammaA_first_radius_is_regular K A).left
    (originalCobleDVRActualGammaAFrameRadius_generates K A) d m

end EPIPaperISexticProj.E0AlgebraicSpecialization
