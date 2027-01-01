import EPIPaperISexticOriginalBinaryZNativePullGeneratorCoherence
import EPIPaperISexticOriginalCobleActualWAmbientSignedGeneratorScalarData

/-! Bind just the binary native pulled generator to the actual same
    chosen GammaA readback parameters. No canonical frame, raw chart
    ambient module, or full public Canon comparison. -/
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
theorem actual_stage12_literal_Z_pull_eq_signedGen
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (d q : ℕ) (T : (W K).Opens) (hT' : T ≤ b K ⁻¹ᵁ V' K A) :
    actualNativePullSectionLE (b K) (L' K d q) (V' K A) T hT'
      (Proj.twistingSheaf.epiThinChartGenerator (n d q)
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)
        (originalCobleDVRSecondWBinaryLiteralDegreeOne K 1) (V' K A) (zLe K A e he)) =
      signedGen K A e he d q T hT' :=
  actual_native_binary_literal_Z_generator_eq_coordZ K (b K) (n d q) (V' K A) (zLe K A e he) T hT'
end Stage12NativeReadback
end EPIPaperISexticProj.E0AlgebraicSpecialization
