import EPIPaperISexticOriginalCobleDVRFirstGenericGlobalMarkedBlowup

/-! The actual first generic pullback morphism is the open immersion
over τ≠0, not an arbitrary map of the two surfaces. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
theorem originalCobleDVRFirstGenericBlowupToFirst_isOpenImmersion :
    IsOpenImmersion (originalCobleDVRFirstGenericBlowupToFirst K v) :=
  MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (originalCobleDVRFirstProjection K v)
      (originalCobleDVRGenericPlaneToDVR K)).flip
    (originalCobleDVRGenericPlaneToDVR_isOpenImmersion K)
end EPIPaperISexticProj.E0AlgebraicSpecialization
