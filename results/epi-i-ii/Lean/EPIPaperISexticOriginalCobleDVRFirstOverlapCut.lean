import EPIPaperISexticOriginalCobleDVRFirstTwoArmCover
import EPIPaperISexticOriginalCobleDVRNativeRightCut
import EPIPaperISexticOriginalCobleDVRLeftCoeffFibre

/-! Specialize the very same original old Coble left Rees arm and the
original right complement into the recovered actual first family.
Their overlap comparison is built by two literal pullback lifts,
so it is not inferred from coincident composites to the plane. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane parameterization)
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open TwoOpenBase TwoOpenRees TwoOpenRelativeGlue OverOriginalPlane
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private theorem cut_overlap_base_comm :
    ((sourceOverlapRight (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (originalCobleDVRNativeRightCut K v)) ≫ Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVRNativeRightOpen K v) = (((sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (originalCobleDVRMarkedProjCut K v)) ≫ (originalCobleDVRLeftProjection K v)) ≫ (originalCobleDVRPlaneParameterization K) := by
  let i₀ := Scheme.Opens.ι (X := (originalPlane K)) (centerComplement (originalCobleOldCenterIdeal K))
  let i := Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVRNativeRightOpen K v)
  have hr : (originalCobleDVRNativeRightCut K v) ≫ i = i₀ ≫ (originalCobleDVRPlaneCut K) := (originalCobleDVRNativeRightCut_plane_cartesian K v).w
  have hl : (originalCobleDVRMarkedProjCut K v) ≫ (originalCobleDVRLeftProjection K v) = (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))))) := (originalCobleDVRMarkedProjCut_closed_base_cartesian K v).w
  have hφ : (parameterization K) ≫ (originalCobleDVRPlaneCut K) = (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))))) ≫ (originalCobleDVRPlaneParameterization K) := originalCobleDVRPlaneCut_native_X₀_arrow K
  have h₀ : (sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ ((actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ (parameterization K)) = (sourceOverlapRight (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ i₀ :=
    actualSourceOverlap_over_originalPlane (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)
  calc
    _ = (sourceOverlapRight (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ ((originalCobleDVRNativeRightCut K v) ≫ i) := Category.assoc _ _ _
    _ = (sourceOverlapRight (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (i₀ ≫ (originalCobleDVRPlaneCut K)) := congrArg (fun h => (sourceOverlapRight (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ h) hr
    _ = ((sourceOverlapRight (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ i₀) ≫ (originalCobleDVRPlaneCut K) := (Category.assoc _ _ _).symm
    _ = ((sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ ((actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ (parameterization K))) ≫ (originalCobleDVRPlaneCut K) := congrArg (fun h => h ≫ (originalCobleDVRPlaneCut K)) h₀.symm
    _ = (sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ ((parameterization K) ≫ (originalCobleDVRPlaneCut K)) := by simp only [Category.assoc]
    _ = (sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ ((Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))))) ≫ (originalCobleDVRPlaneParameterization K)) := congrArg (fun h => (sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ h) hφ
    _ = (sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ ((actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K)))))) ≫ (originalCobleDVRPlaneParameterization K) := by simp only [Category.assoc]
    _ = (sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ ((originalCobleDVRMarkedProjCut K v) ≫ (originalCobleDVRLeftProjection K v)) ≫ (originalCobleDVRPlaneParameterization K) := congrArg (fun h => (sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ h ≫ (originalCobleDVRPlaneParameterization K)) hl.symm
    _ = _ := by simp only [Category.assoc]

private def nativeDVRBaseOverlapCut : ((sourceOverlap (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)).toScheme) ⟶ (originalCobleDVRNativeBaseOverlap K v).toScheme :=
  (isPullback_morphismRestrict (originalCobleDVRPlaneParameterization K) (originalCobleDVRNativeRightOpen K v)).lift ((sourceOverlapRight (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (originalCobleDVRNativeRightCut K v)) (((sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (originalCobleDVRMarkedProjCut K v)) ≫ (originalCobleDVRLeftProjection K v))
    (cut_overlap_base_comm K v)

private theorem nativeDVRBaseOverlapCut_snd :
    nativeDVRBaseOverlapCut K v ≫ (originalCobleDVRNativeBaseOverlap K v).ι = ((sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (originalCobleDVRMarkedProjCut K v)) ≫ (originalCobleDVRLeftProjection K v) :=
  (isPullback_morphismRestrict (originalCobleDVRPlaneParameterization K) (originalCobleDVRNativeRightOpen K v)).lift_snd _ _ (cut_overlap_base_comm K v)

/-- The old overlap maps into the actual native overlap by its
original two projections to the relative base and left Rees scheme. -/
def originalCobleDVRFirstOverlapCut : ((sourceOverlap (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)).toScheme) ⟶ ((originalCobleDVRNativeReesOverlap K v).toScheme) :=
  (originalCobleDVRNativeReesOverlap_left_isPullback K v).lift
    (nativeDVRBaseOverlapCut K v) ((sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (originalCobleDVRMarkedProjCut K v)) (nativeDVRBaseOverlapCut_snd K v)

theorem originalCobleDVRFirstOverlapCut_left :
    originalCobleDVRFirstOverlapCut K v ≫ ((originalCobleDVRNativeReesOverlap K v).ι) = (sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (originalCobleDVRMarkedProjCut K v) :=
  (originalCobleDVRNativeReesOverlap_left_isPullback K v).lift_snd
    _ _ (nativeDVRBaseOverlapCut_snd K v)

theorem originalCobleDVRFirstOverlapCut_right :
    originalCobleDVRFirstOverlapCut K v ≫ (originalCobleDVRNativeOverlapRight K v) = (sourceOverlapRight (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (originalCobleDVRNativeRightCut K v) := by
  let k := originalCobleDVRFirstOverlapCut K v
  have hA : k ≫ (originalCobleDVRNativeOverlapProjection K v) = nativeDVRBaseOverlapCut K v :=
    (originalCobleDVRNativeReesOverlap_left_isPullback K v).lift_fst
      _ _ (nativeDVRBaseOverlapCut_snd K v)
  have hB : nativeDVRBaseOverlapCut K v ≫ (morphismRestrict (originalCobleDVRPlaneParameterization K) (originalCobleDVRNativeRightOpen K v)) = (sourceOverlapRight (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (originalCobleDVRNativeRightCut K v) :=
    (isPullback_morphismRestrict (originalCobleDVRPlaneParameterization K) (originalCobleDVRNativeRightOpen K v)).lift_fst _ _ (cut_overlap_base_comm K v)
  change k ≫ ((originalCobleDVRNativeOverlapProjection K v) ≫ (morphismRestrict (originalCobleDVRPlaneParameterization K) (originalCobleDVRNativeRightOpen K v))) = (sourceOverlapRight (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K)) ≫ (originalCobleDVRNativeRightCut K v)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun h => h ≫ (morphismRestrict (originalCobleDVRPlaneParameterization K) (originalCobleDVRNativeRightOpen K v))) hA).trans hB)


end EPIPaperISexticProj.E0AlgebraicSpecialization
