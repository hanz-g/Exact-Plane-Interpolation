import EPIPaperISexticOriginalCobleDVRActualGammaATranslatedFiniteEulerProjection

/-! The actual whole Γ_A Euler projection is the one from the exact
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
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev C := originalCobleActualGammaATranslatedFiniteEulerChart K
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
private abbrev f (A : D K) := A.α*A.y
private abbrev U (A : D K) := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K (v K) (C K).t (f K A)
private abbrev E (A : D K) := (originalCobleDVRCanonicalNativeGammaUnitSections K (v K) (C K).t (f K A)).hom.hom
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev a := originalCobleGammaConormalAChart K
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev R (A : D K) := OriginalCobleDVRActualGammaATranslatedReferenceOrderedData K A


theorem original_Coble_DVR_actual_translated_GammaA_local_Euler_compatibility
    (A : D K) (Q : R K A)
    (p_z : OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K) ⟶ Proj (grade K))
    (h : pullback.snd (a K) (q K) ≫ p_z =
      originalCobleDVRActualGammaATranslatedFiniteEulerProjection K A Q) :
    pullback.snd (j K A) (q K) ≫ p_z =
      originalCobleDVRSecondW_localEulerProjection K (v K) (U K A) Q.t Q.s Q.R
        (originalCobleDVRActualGammaATranslatedFiniteEulerDelta K A) := by
  let EΓ := originalCobleDVRActualGammaATranslatedFiniteEulerPullbackIso K A Q
  let b := originalCobleDVRActualGammaATranslatedFiniteEuler_base_change K A Q
  apply (cancel_epi EΓ.hom).mp
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z => z ≫ p_z) b.isoPullback_hom_snd).trans h)

end EPIPaperISexticProj.E0AlgebraicSpecialization
