import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarData

/-! The original extending ambient is literally the first marked
    plane twist pulled by p, before the two actual later pullbacks.
    The native threefold section is therefore exactly firstGen.
    No raw chart frame, binary readback, or global scalar is used. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
open Stage11SignedNative
namespace Stage12NativeReadback

set_option maxRecDepth 4096 in
theorem actual_stage12_native_threefold_first_pull_eq_firstGen
    (A : D K) (d q : ℕ)
    (U₁ : (OriginalCobleDVRSecondGlobalRees K (v K)).Opens)
    (U₂ : (OriginalCobleDVRSecondCentralFibre K (v K)).Opens)
    (T : (W K).Opens)
    (hu₁ : U₁ ≤ p K ⁻¹ᵁ (U K A).val) (hu₂ : U₂ ≤ i K ⁻¹ᵁ U₁)
    (hu₃ : T ≤ w K ⁻¹ᵁ U₂) :
    actualNativePullSectionLE (w K)
      ((Scheme.Modules.pullback (i K)).obj (originalCobleDVRSecondExtendingAmbient K (v K) d q))
      U₂ T hu₃
      (actualNativePullSectionLE (i K)
        (originalCobleDVRSecondExtendingAmbient K (v K) d q)
        U₁ U₂ hu₂
        (actualNativePullSectionLE (p K) (M K d q) (U K A).val U₁ hu₁
          (originalCobleActualGammaAFirstProductGeneratorSection K A d q))) =
      firstGen K A d q U₁ U₂ T hu₁ hu₂ hu₃ :=
  rfl
end Stage12NativeReadback
end EPIPaperISexticProj.E0AlgebraicSpecialization
