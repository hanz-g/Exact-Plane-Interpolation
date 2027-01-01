import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalEulerProjection
import EPIPaperISexticOriginalCobleDVRSecondWLocalReciprocalEulerProjection

/-! The actual whole Γ_A reciprocal Euler projection is the one from the exact
ordered first-affine pair. Cancel only the certified base-change iso to
transport a genuine global projection's local compatibility to the
native coefficient chart; no global Euler projection is asserted. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIOneMarkedRees HomogeneousLocalization BiranII EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev f (A : D K) := A.α*A.y
private abbrev U (A : D K) := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K (v K) (C K).t (f K A)
private abbrev E (A : D K) := (originalCobleDVRCanonicalNativeGammaUnitSections K (v K) (C K).t (f K A)).hom.hom
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev a := originalCobleGammaConormalAChart K
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev R (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A


theorem original_Coble_DVR_actual_GammaA_local_reciprocal_Euler_compatibility
    (A : D K) (Q : R K A) (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q)
    (p_z : OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K) ⟶ Proj (grade K))
    (h : pullback.snd (a K) (q K) ≫ p_z =
      originalCobleDVRActualGammaAReciprocalEulerProjection K A Q P) :
    pullback.snd (j K A) (q K) ≫ p_z =
      originalCobleDVRSecondW_localReciprocalEulerProjection K (v K) (U K A) Q.t P.s P.R
        (originalCobleDVRActualGammaAReciprocalEulerDelta K A) := by
  let EΓ := originalCobleDVRActualGammaAFiniteEulerPullbackIso K A Q
  let b := originalCobleDVRActualGammaAFiniteEuler_base_change K A Q
  apply (cancel_epi EΓ.hom).mp
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z => z ≫ p_z) b.isoPullback_hom_snd).trans
      (h.trans (congrArg (fun z => EΓ.hom ≫ z)
        (original_Coble_W_reciprocal_axis_projection_is_local_one_zero K (v K) (U K A) Q.t P.s P.R
          (originalCobleDVRActualGammaAReciprocalEulerDelta K A)))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
