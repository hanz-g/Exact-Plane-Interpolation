import EPILemmaSevenTwoNativeLeadingPencilOpen

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII MvPolynomial Module
open EPI.Leading EPI.Matching EPI.Quartet EPI.Quartet.Conic
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open EPI.Quartet.SplitPencil.NativeLeadingPencilOpen
namespace EPI.Quartet.SplitPencil.NativeLeadingPencilOpen.Literal
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion

/-- The actual native projective scheme open and literal homogeneous
symbol space. Every coefficient-field point of that open is realized,
with the same three ordered ray markings, not a finite family. -/
theorem literal_actual_lemma_seven_two (v : Diagram) (r : Fin 3 → K × K)
    (hDistinct : ∀ i j : Fin 3, i ≠ j → area 0 (r i) (r j) ≠ 0) :
    ∃ O : (originalPlane K).Opens,
      O = (parameterization K) ''ᵁ (PrimeSpectrum.basicOpen (testPolynomial r)) ∧
      O ≤ originalOpen K ∧ O ≠ ⊥ ∧
      ∀ (m : Spec (CommRingCat.of K) ⟶ originalPlane K),
        m ≫ Proj.toSpecCoeff (grade K) = 𝟙 (Spec (CommRingCat.of K)) →
        ⊤ ≤ m ⁻¹ᵁ O →
        ∃ A B : K, m = originalPointX₀ B A ∧
          ∃ p : K, ∃ a b c d : K × K, General a b c d ∧
            Directions v p (slope p 0 (r 0)) (slope p 0 (r 1)) (slope p 0 (r 2)) a b c d ∧
            (∀ i : Fin 3, Along p (slope p 0 (r i)) 0 (r i)) ∧
            symbol (orders 1) (sites a b c d) 2 =
              (LinearMap.ker ((chart K 2).constr K (![1,B,A] : Fin 3 → K))).map
                (MvPolynomial.homogeneousSubmodule (Fin 2) K 2).subtype :=
  actual_lemma_seven_two v r hDistinct

end
end EPI.Quartet.SplitPencil.NativeLeadingPencilOpen.Literal
