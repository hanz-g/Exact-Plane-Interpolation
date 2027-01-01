import BiranIIOriginalFiniteSecondMarkedSmoothGeometry
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-! The same actual original twice marked plane has factorial stalks and
dimension two. Rigid smooth surface carrier avoids elaborating the
whole marked geometry during each stalkwise instance search. -/
namespace BiranII.OriginalFiniteSecondMarkedFactorialDimension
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

private theorem rigid_smooth_integral_surface_factorial_dim
    {F : Type u} [Field F] {S : Scheme.{u}}
    (g : S ⟶ Spec (CommRingCat.of F))
    (hI : IsIntegral S) (hS : SmoothOfRelativeDimension 2 g) :
    (∀ x : S, UniqueFactorizationMonoid (S.presheaf.stalk x)) ∧
      topologicalKrullDim S = 2 := by
  let _ : IsIntegral S := hI
  let _ : SmoothOfRelativeDimension 2 g := hS
  let _ : Smooth g := SmoothOfRelativeDimension.smooth 2 g
  refine ⟨?_,topologicalKrullDim_eq_of_smoothOfRelativeDimension g (n := 2)⟩
  intro x
  let _ := isRegularLocalRing_stalk_of_smooth g x
  infer_instance

theorem actual_original_finite_second_marked_factorial_dimension
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let I₂ : (originalFiniteProjectiveCenter p).blowup.IdealSheafData := ⨅ b, (q b).ker
    let X := I₂.blowup
    (∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) ∧
      topologicalKrullDim X = 2 := by
  intro I₂ X
  let π₂ : X ⟶ Spec (CommRingCat.of k) := I₂.blowupToBase ≫ originalGlobalFirstGround p
  have hGeom : IsIntegral X ∧ IsProper π₂ ∧ SmoothOfRelativeDimension 2 π₂ :=
    actual_original_finite_second_marked_smooth_geometry p hp q hq hDistinct
  exact rigid_smooth_integral_surface_factorial_dim π₂ hGeom.1 hGeom.2.2

end
end BiranII.OriginalFiniteSecondMarkedFactorialDimension
