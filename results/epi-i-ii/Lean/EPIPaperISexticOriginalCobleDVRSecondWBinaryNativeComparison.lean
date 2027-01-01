import EPIPaperISexticOriginalCobleDVRSecondWBinaryToOldArrow

/-! The exact original binary comparison is this very composite of native pullback maps, not a new isomorphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev g := originalCobleDVRSecondGlobalWToGamma K v
private abbrev E := originalCobleStrictTransformIsoSource K
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev f := (E K).inv ≫ a K
private abbrev p := originalCobleDVRSecondWToBinaryGamma K v

theorem original_Coble_actual_W_binary_native_comparison
    (M : (OriginalCobleGluedOldArm K).Modules) :
    originalCobleDVRSecondW_pullback_old_via_binary_Gamma K v M =
      (pullbackComp (g K v) (a K)).app M ≪≫
        (pullbackCongr (original_Coble_actual_W_binary_to_old_arrow K v).symm).app M ≪≫
        ((pullbackComp (p K v) (f K)).app M).symm := by
  unfold originalCobleDVRSecondW_pullback_old_via_binary_Gamma; rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
