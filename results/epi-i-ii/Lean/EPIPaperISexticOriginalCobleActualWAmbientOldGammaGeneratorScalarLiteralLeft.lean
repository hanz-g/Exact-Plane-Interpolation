import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalarLiteralCore

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage10LiteralScope
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularProductPullback EPI.ActualNativePullbackSections EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-! The original literal left native section, with the complete original
15-parameter telescope; parameters absent from this operand are
named with a leading underscore. Its inferred section type is checked. -/
abbrev Left
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (A : OriginalCobleDVRActualGammaAEulerFrameData K)
    (_hV : (originalCobleDVRSecondAffineOldOpen K (originalCobleDVRActualEulerCechArc K)
      (originalCobleDVRActualGammaAFrameUnitOpen K A)).val ≤ (originalCobleGluedOldProjection K) ⁻¹ᵁ
        Proj.basicOpen (planeGrade K) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K))
    (d q : ℕ)
    (U₁ : (OriginalCobleDVRSecondGlobalRees K (v K)).Opens)
    (U₂ : (OriginalCobleDVRSecondCentralFibre K (v K)).Opens)
    (T : (OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)).Opens)
    (hu₁ : U₁ ≤ p K ⁻¹ᵁ (U K A).val)
    (hu₂ : U₂ ≤ i K ⁻¹ᵁ U₁) (hu₃ : T ≤ w K ⁻¹ᵁ U₂) (_hv₃ : T ≤ g K ⁻¹ᵁ V₂ K A) :=
  (originalCobleDVRSecondWAmbientIso_from_Gamma K (v K) d q).hom.app T
    (actualNativePullSectionLE (w K) ((pullback (i K)).obj ((pullback (p K)).obj (M K d q))) U₂ T hu₃
      (actualNativePullSectionLE (i K) ((pullback (p K)).obj (M K d q)) U₁ U₂ hu₂
        (actualNativePullSectionLE (p K) (M K d q) (U K A).val U₁ hu₁
          (ambientCompatibleFrameSection (M K d q) (U K A).val (originalCobleActualGammaAFirstPhysicalProductFrame K A d (2*q))))))
end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage10LiteralScope
