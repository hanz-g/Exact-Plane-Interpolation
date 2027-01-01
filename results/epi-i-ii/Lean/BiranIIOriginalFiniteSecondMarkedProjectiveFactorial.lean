import BiranIIOriginalFiniteSecondMarkedSmoothGeometry
import BiranIIOriginalFiniteSecondMarkedProjectivity
import BiranIIOriginalFiniteSecondMarkedFactorialDimension

/-! The same actual original twice marked plane is an integral projective
regular/factorial surface of dimension two. These are the precise
native prerequisites of the Chow surface pairing, not a claim about
the nefness of an abstract order vector. -/
namespace BiranII.OriginalFiniteSecondMarkedProjectiveFactorial
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.JointOrdinary
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι] {ρ : Type z} [Fintype ρ]
attribute [local instance] MvPolynomial.gradedAlgebra


open TauCeti.AlgebraicGeometry
open BiranII.OriginalFiniteSecondMarkedSmoothGeometry
open BiranII.OriginalFiniteSecondMarkedProjectivity
open BiranII.OriginalFiniteSecondMarkedFactorialDimension

theorem actual_original_finite_second_marked_projective_factorial
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let I₁ := originalFiniteProjectiveCenter p
    let I₂ : I₁.blowup.IdealSheafData := ⨅ b, (q b).ker
    let X := I₂.blowup
    let π₂ := I₂.blowupToBase ≫ originalGlobalFirstGround p
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π₂⟩
    IsIntegral X ∧ IsProper π₂ ∧ SmoothOfRelativeDimension 2 π₂ ∧
      X.IsProjectiveOver k ∧
      (∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) ∧
      topologicalKrullDim X = 2 := by
  intro I₁ I₂ X π₂ ovX
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  have hGeom := actual_original_finite_second_marked_smooth_geometry p hp q hq hDistinct
  exact ⟨hGeom.1,hGeom.2.1,hGeom.2.2,
    actual_original_finite_second_marked_projectivity p q,
    actual_original_finite_second_marked_factorial_dimension p hp q hq hDistinct⟩

end
end BiranII.OriginalFiniteSecondMarkedProjectiveFactorial
