import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarCastValue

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
theorem actual_stage11_cast_scalar_generator_value
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (d q : ℕ) (T : (W K).Opens) (hT' : T ≤ b K ⁻¹ᵁ V' K A) :
    (originalCobleActualWAmbientDegreeCastIso K d q).hom.app T ((ell K d T * binaryScalar K A e he d T hT') • (binaryGen K A e he d q T hT')) = (ell K d T * binaryScalar K A e he d T hT') • (signedGen K A e he d q T hT') :=
  native_map_scalar_value (originalCobleActualWAmbientDegreeCastIso K d q).hom T (ell K d T * binaryScalar K A e he d T hT')
    (actual_stage11_cast_generator_value K A e he d q T hT')
end Stage11SignedNative
end EPIPaperISexticProj.E0AlgebraicSpecialization
