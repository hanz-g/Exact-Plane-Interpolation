import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarData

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
theorem actual_stage11_binary_generator_value
    (A : D K) (hV : (U₀ K A).val ≤ p₀ K ⁻¹ᵁ X₀ K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (d q : ℕ) (T : (W K).Opens) (hT : T ≤ g K ⁻¹ᵁ V K A) (hT' : T ≤ b K ⁻¹ᵁ V' K A) :
    (rawIso K d q).hom.app T (oldGen K A hV d q T hT) = binaryScalar K A e he d T hT' • (binaryGen K A e he d q T hT') :=
  original_Coble_actual_W_old_Gamma_to_signed_ambient_generator K A e he hV d q T hT hT'
end Stage11SignedNative
end EPIPaperISexticProj.E0AlgebraicSpecialization
