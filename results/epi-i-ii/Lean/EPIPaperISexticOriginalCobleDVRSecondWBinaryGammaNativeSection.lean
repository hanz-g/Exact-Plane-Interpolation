import EPIPaperISexticOriginalCobleDVRSecondWBinaryNativeComparison
import EPIActualNativePullbackChosenSquareLESection

/-! Same native binary comparison section theorem, using the separately proved exact comparison iso and abstract section transport. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections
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

theorem original_Coble_actual_W_from_binary_Gamma_native_section
    (M : (OriginalCobleGluedOldArm K).Modules)
    (U : (OriginalCobleGluedOldArm K).Opens)
    (V : (OriginalCobleActualStrictTransform K).Opens)
    (V' : (Proj (grade K)).Opens)
    (T : (OriginalCobleDVRSecondGlobalExceptionalOverGamma K v).Opens)
    (hV : V ≤ a K ⁻¹ᵁ U) (hT : T ≤ g K v ⁻¹ᵁ V)
    (hV' : V' ≤ f K ⁻¹ᵁ U) (hT' : T ≤ p K v ⁻¹ᵁ V')
    (s : Γ(M,U)) :
    (originalCobleDVRSecondW_pullback_old_via_binary_Gamma K v M).hom.app T
      (actualNativePullSectionLE (g K v) ((pullback (a K)).obj M) V T hT
        (actualNativePullSectionLE (a K) M U V hV s)) =
      actualNativePullSectionLE (p K v) ((pullback (f K)).obj M) V' T hT'
        (actualNativePullSectionLE (f K) M U V' hV' s) :=
  actual_native_pullback_square_LE_section_of_chosen_comparison (a K) (g K v) (f K) (p K v)
    (original_Coble_actual_W_binary_to_old_arrow K v).symm M
    (originalCobleDVRSecondW_pullback_old_via_binary_Gamma K v M)
    (original_Coble_actual_W_binary_native_comparison K v M) U V V' T hV hT hV' hT' s

end EPIPaperISexticProj.E0AlgebraicSpecialization
