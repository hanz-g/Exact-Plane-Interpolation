import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarData
import EPIPaperISexticOriginalCobleActualWCanonicalAmbientSignedGeneratorValue

/-! Work only with the exact binary smaller open and the canonical
    signed native frame there. No raw Rees, first-source chart or
    global ambient scalar proof is elaborated in this independent leaf. -/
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
abbrev canonicalSection
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (d q : ℕ) (T : (W K).Opens) (hT' : T ≤ b K ⁻¹ᵁ V' K A) : Γ(S K d q,T) :=
  ambientCompatibleFrameSection (S K d q) T
    (originalCobleWCanonicalAmbientFrameOnPhysicalOpen K (v K) d q 1 T
      (hT'.trans ((b K).preimage_mono (zLe K A e he))))

/-! Independently typecheck the unchanged public readback proposition,
    without elaborating a cross-private theorem application. -/
set_option maxRecDepth 4096 in
def canonicalPublicReadbackProp
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (d q : ℕ) (T : (W K).Opens) (hT' : T ≤ b K ⁻¹ᵁ V' K A) : Prop :=
    (originalCobleDVRSecondWNativeAmbientSignedIso K (v K) d q).hom.app T
      (canonicalSection K A e he d q T hT') =
        signedGen K A e he d q T hT'
end Stage12NativeReadback
end EPIPaperISexticProj.E0AlgebraicSpecialization
