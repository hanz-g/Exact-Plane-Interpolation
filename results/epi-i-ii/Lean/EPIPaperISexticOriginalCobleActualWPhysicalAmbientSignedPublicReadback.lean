import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarIsoApp
import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarSignedValue

/-! Combine the section identifications over the shared aliases for the chart data. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
open Stage11SignedNative
namespace Stage12NativeReadback

set_option maxRecDepth 4096 in
theorem actual_stage12_signed_public_readback
    (A : D K) (hV : (U₀ K A).val ≤ p₀ K ⁻¹ᵁ X₀ K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (d q : ℕ)
    (U₁ : (OriginalCobleDVRSecondGlobalRees K (v K)).Opens)
    (U₂ : (OriginalCobleDVRSecondCentralFibre K (v K)).Opens)
    (T : (W K).Opens)
    (hu₁ : U₁ ≤ p K ⁻¹ᵁ (U K A).val) (hu₂ : U₂ ≤ i K ⁻¹ᵁ U₁) (hu₃ : T ≤ w K ⁻¹ᵁ U₂)
    (hT : T ≤ g K ⁻¹ᵁ V K A) (hT' : T ≤ b K ⁻¹ᵁ V' K A) :
    (originalCobleDVRSecondWNativeAmbientSignedIso K (v K) d q).hom.app T
      (firstGen K A d q U₁ U₂ T hu₁ hu₂ hu₃) =
        (ell K d T * binaryScalar K A e he d T hT') • signedGen K A e he d q T hT' :=
  (actual_stage11_signed_ambient_iso_application K d q T (firstGen K A d q U₁ U₂ T hu₁ hu₂ hu₃)).trans
    (actual_stage11_signed_generator_value K A hV e he d q U₁ U₂ T hu₁ hu₂ hu₃ hT hT')
end Stage12NativeReadback
end EPIPaperISexticProj.E0AlgebraicSpecialization
