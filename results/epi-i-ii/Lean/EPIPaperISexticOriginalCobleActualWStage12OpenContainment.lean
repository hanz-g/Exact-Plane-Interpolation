import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarData

/-! Actual original hT gives the required iterated W open. No scalar
    comparison, raw/canonical section, or displayed theorem. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPIPaperI.CobleSecondBlowupChart BiranII
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
open Stage11SignedNative
namespace Stage12NativeReadback

abbrev stage12OriginalI (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
abbrev stage12OriginalPrincipalOpen (A : D K) (r : actualReesIndex (stage12OriginalI K A)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K A) r).val
abbrev stage12OriginalWToSecond := originalCobleDVRSecondGlobalWToSecond K (v K)

set_option maxRecDepth 4096 in
theorem actual_stage12_original_raw_open_to_iterated
    (A : D K) (r : actualReesIndex (stage12OriginalI K A))
    (T : (W K).Opens) (hT : T ≤ stage12OriginalWToSecond K ⁻¹ᵁ stage12OriginalPrincipalOpen K A r) :
    T ≤ w K ⁻¹ᵁ (i K ⁻¹ᵁ stage12OriginalPrincipalOpen K A r) := by
  rw [← Scheme.Hom.comp_preimage, originalCobleDVRSecondGlobalWToCentral_over_ambient K (v K)]
  exact hT

end Stage12NativeReadback
end EPIPaperISexticProj.E0AlgebraicSpecialization
