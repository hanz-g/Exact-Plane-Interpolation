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
theorem actual_stage11_cast_generator_value
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (d q : ℕ) (T : (W K).Opens) (hT' : T ≤ b K ⁻¹ᵁ V' K A) :
    (originalCobleActualWAmbientDegreeCastIso K d q).hom.app T (binaryGen K A e he d q T hT') = signedGen K A e he d q T hT' :=
  actual_native_pulled_signed_generator_degree_cast (grade K) (b K)
    (originalCobleGammaP20InDegree d (2*q)) (n d q)
    (originalCobleDVRSecondWAmbientSignedDegree d q) (coordZ_grade K) (V' K A)
    (zLe K A e he) T hT'
end Stage11SignedNative
end EPIPaperISexticProj.E0AlgebraicSpecialization
