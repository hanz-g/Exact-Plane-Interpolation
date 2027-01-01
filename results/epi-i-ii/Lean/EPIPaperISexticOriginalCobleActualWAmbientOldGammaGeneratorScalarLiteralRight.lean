import EPIPaperISexticOriginalCobleActualWAmbientOldGammaGeneratorScalarLiteralCore

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage10LiteralScope
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularProductPullback EPI.ActualNativePullbackSections EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-! The original literal right native section, with the complete original
15-parameter telescope; parameters absent from this operand are
named with a leading underscore. Its inferred section type is checked. -/
abbrev Right
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (A : OriginalCobleDVRActualGammaAEulerFrameData K)
    (hV : (originalCobleDVRSecondAffineOldOpen K (originalCobleDVRActualEulerCechArc K)
      (originalCobleDVRActualGammaAFrameUnitOpen K A)).val ≤ (originalCobleGluedOldProjection K) ⁻¹ᵁ
        Proj.basicOpen (planeGrade K) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K))
    (d q : ℕ)
    (U₁ : (OriginalCobleDVRSecondGlobalRees K (v K)).Opens)
    (U₂ : (OriginalCobleDVRSecondCentralFibre K (v K)).Opens)
    (T : (OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)).Opens)
    (_hu₁ : U₁ ≤ p K ⁻¹ᵁ (U K A).val)
    (_hu₂ : U₂ ≤ i K ⁻¹ᵁ U₁) (_hu₃ : T ≤ w K ⁻¹ᵁ U₂) (hv₃ : T ≤ g K ⁻¹ᵁ V₂ K A) :=
  (originalCobleSecondWToK K (v K)).appLE ⊤ T le_top
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (originalCobleActualPlaneCutXzeroScalar K d)) •
  actualNativePullSectionLE (g K) ((pullback (a K)).obj (N K d q)) (V₂ K A) T hv₃
    (actualNativePullSectionLE (a K) (N K d q) (V₁ K A).val (V₂ K A) le_rfl
      (ambientCompatibleFrameSection (N K d q) (V₁ K A).val (originalCobleActualGammaAOldPhysicalProductFrame K A hV d (2*q))))
end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage10LiteralScope
