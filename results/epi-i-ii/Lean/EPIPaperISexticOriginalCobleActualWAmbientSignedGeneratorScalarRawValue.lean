import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarOldValue
import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarBinaryValue

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
namespace Stage11SignedNative
theorem actual_stage11_raw_generator_value
    (A : D K) (hV : (U₀ K A).val ≤ p₀ K ⁻¹ᵁ X₀ K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (d q : ℕ)
    (U₁ : (OriginalCobleDVRSecondGlobalRees K (v K)).Opens)
    (U₂ : (OriginalCobleDVRSecondCentralFibre K (v K)).Opens)
    (T : (W K).Opens)
    (hu₁ : U₁ ≤ p K ⁻¹ᵁ (U K A).val) (hu₂ : U₂ ≤ i K ⁻¹ᵁ U₁) (hu₃ : T ≤ w K ⁻¹ᵁ U₂)
    (hT : T ≤ g K ⁻¹ᵁ V K A) (hT' : T ≤ b K ⁻¹ᵁ V' K A) :
    (rawIso K d q).hom.app T ((fromGamma K d q).hom.app T (firstGen K A d q U₁ U₂ T hu₁ hu₂ hu₃)) = (ell K d T * binaryScalar K A e he d T hT') • (binaryGen K A e he d q T hT') :=
  native_map_two_scalars (rawIso K d q).hom T (ell K d T) (binaryScalar K A e he d T hT')
    (actual_stage11_old_generator_value K A hV d q U₁ U₂ T hu₁ hu₂ hu₃ hT)
    (actual_stage11_binary_generator_value K A hV e he d q T hT hT')
end Stage11SignedNative
end EPIPaperISexticProj.E0AlgebraicSpecialization
