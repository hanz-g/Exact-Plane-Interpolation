import EPIPaperISexticOriginalCobleDVRSecondWFromOldGamma
import EPIActualNativeTriplePullbackSquareSection

/-! One exact specialization of native triple-pullback section readback
to the original W section comparison. The same original old Γ arrow
and same physical native restriction opens appear. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev p := originalCobleDVRSecondGlobalProjection K v
private abbrev i := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev g := originalCobleDVRSecondGlobalWToGamma K v
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev j := originalCobleDVROldToFirst K v
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev Old := OriginalCobleGluedOldArm K

theorem original_Coble_actual_W_from_old_Gamma_native_section
    (M : (F K v).Modules)
    (U : (F K v).Opens) (U₁ : (X K v).Opens)
    (U₂ : (OriginalCobleDVRSecondCentralFibre K v).Opens)
    (V₁ : (Old K).Opens) (V₂ : (OriginalCobleActualStrictTransform K).Opens)
    (T : (OriginalCobleDVRSecondGlobalExceptionalOverGamma K v).Opens)
    (hu₁ : U₁ ≤ (p K v) ⁻¹ᵁ U) (hu₂ : U₂ ≤ (i K v) ⁻¹ᵁ U₁)
    (hu₃ : T ≤ (w K v) ⁻¹ᵁ U₂)
    (hv₁ : V₁ ≤ (j K v) ⁻¹ᵁ U) (hv₂ : V₂ ≤ (a K) ⁻¹ᵁ V₁)
    (hv₃ : T ≤ (g K v) ⁻¹ᵁ V₂) (s : Γ(M,U)) :
    (originalCobleDVRSecond_W_pullback_from_old_Gamma K v M).hom.app T
      (actualNativePullSectionLE (w K v) ((pullback (i K v)).obj ((pullback (p K v)).obj M)) U₂ T hu₃
        (actualNativePullSectionLE (i K v) ((pullback (p K v)).obj M) U₁ U₂ hu₂
          (actualNativePullSectionLE (p K v) M U U₁ hu₁ s))) =
      actualNativePullSectionLE (g K v) ((pullback (a K)).obj ((pullback (j K v)).obj M)) V₂ T hv₃
        (actualNativePullSectionLE (a K) ((pullback (j K v)).obj M) V₁ V₂ hv₂
          (actualNativePullSectionLE (j K v) M U V₁ hv₁ s)) :=
  actual_native_triple_pullback_square_LE_section (p K v) (i K v) (w K v)
    (j K v) (a K) (g K v) (originalCobleDVRSecond_W_to_first_via_old_Gamma K v)
      M U U₁ U₂ V₁ V₂ T hu₁ hu₂ hu₃ hv₁ hv₂ hv₃ s

end EPIPaperISexticProj.E0AlgebraicSpecialization
