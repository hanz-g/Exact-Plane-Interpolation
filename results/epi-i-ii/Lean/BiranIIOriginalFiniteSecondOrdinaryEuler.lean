import BiranIINativeOfficialOrdinaryMarkedWeightedEuler
import BiranIIOriginalFiniteTwoStageEulerGeometry
import EPIPaperIOriginalLabelledPointDisjointness
import EPIActualNativeFrameTransport

/-! Actual second ordinary weighted Euler comparison on the given original
first blowup, using the exact actual finite q roster and arbitrary cofinal
base line. No added off-center, proper, smooth or integral hypothesis. -/
namespace BiranII.OriginalFiniteSecondOrdinaryEuler
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.CriticalOriginalProjectivePlaneProper EPIPaperI.OriginalLabelledPointDisjointness
open EPI.Incidence.Coble.ProperBridge EPI.ActualNativeFrameTransport
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.SecondCenterDisjointIdealBaseChange
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalFirstSmooth
open BiranII.OriginalOrdinarySingletonOffCenter BiranII.OriginalOrdinarySingletonGlobalFrame
open BiranII.NativeOfficialOrdinaryMarkedWeightedEuler
open BiranII.OriginalFiniteTwoStageEulerGeometry
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_finite_second_ordinary_euler
    (p : ι → k × k) (hp : Function.Injective p)
    {ρ : Type z} [Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k)))
    (Q : (originalFiniteProjectiveCenter p).blowup.Modules)
    (hQ : HasNativeCofinalFrames Q) (nH : ρ → ℕ) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let I₂ : Y.IdealSheafData := ⨅ b, (q b).ker
    let β₂ := I₂.blowupToBase
    let π := originalGlobalFirstGround p
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : I₂.blowup.Over (Spec (CommRingCat.of k)) := ⟨β₂ ≫ π⟩
    let K₂ : Y.IdealSheafData := ∏ b, (q b).ker ^ nH b
    let L₂ := siteTensor ((Scheme.Modules.pullback β₂).obj Q) (K₂.comap β₂).sheaf
    HasNativeCofinalFrames L₂ ∧
      (∀ i : ℕ, Module.Finite k (Cohomology L₂ i)) ∧
      (∀ i : ℕ, Nonempty (Cohomology L₂ (i+2) ≃ₗ[k] Cohomology Q (i+2))) ∧
      ∀ N : ℕ, eulerCharBelow k I₂.blowup L₂ (N+2) =
        eulerCharBelow k Y Q (N+2) - (BiranII.jetLength nH : ℤ) := by
  have hGeom := actual_original_finite_first_geometry p hp
  let _ : IsIntegral (originalFiniteProjectiveCenter p).blowup := hGeom.1
  let _ : IsProper (originalGlobalFirstGround p) := hGeom.2.1
  let _ : SmoothOfRelativeDimension 2 (originalGlobalFirstGround p) := hGeom.2.2
  have hNe := actual_original_finite_second_off_nonempty p hp q hq hDistinct
  exact actual_native_official_ordinary_marked_weighted_euler
    (originalGlobalFirstGround p) q hq hDistinct hNe Q hQ nH

end
end BiranII.OriginalFiniteSecondOrdinaryEuler
