import BiranIIOriginalFiniteFirstOrdinaryEuler
import BiranIIOriginalFiniteSecondOrdinaryEuler

/-! The exact nonnegative-order Euler formula on the SAME original
two-stage marked plane surface of Paper II q:13. The first and second
official blowup centers, their weighted ideals and the actual line
are literal. Existence of a point away from each finite actual
marked roster is proved, not assumed. The original degree is
nonnegative, as it is in the asymptotic q:13 range.
The shifted order −1 case remains separate. -/
namespace BiranII.OriginalFiniteTwoStageOrdinaryEuler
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
open BiranII.OriginalFiniteFirstOrdinaryEuler BiranII.OriginalFiniteSecondOrdinaryEuler
open BiranII.NativeStandardProjectivePlaneIntegral
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 960000 in
theorem actual_original_finite_two_stage_ordinary_nonnegative_euler
    (p : ι → k × k) (hp : Function.Injective p)
    {ρ : Type z} [Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k)))
    (nV : ι → ℕ) (nH : ρ → ℕ) (d : ℕ) :
    let I₁ := originalFiniteProjectiveCenter p
    let Y := I₁.blowup
    let I₂ : Y.IdealSheafData := ⨅ b, (q b).ker
    let β₂ := I₂.blowupToBase
    let π := originalGlobalFirstGround p
    let _ : I₂.blowup.Over (Spec (CommRingCat.of k)) := ⟨β₂ ≫ π⟩
    let L₁ := originalFiniteProjectiveWeightedLine p nV (d : ℤ)
    let K₂ : Y.IdealSheafData := ∏ b, (q b).ker ^ nH b
    let L₂ := siteTensor ((pullback β₂).obj L₁) (K₂.comap β₂).sheaf
    HasNativeCofinalFrames L₂ ∧
      (∀ i : ℕ, Module.Finite k (Cohomology L₂ i)) ∧
      (∀ i : ℕ, Subsingleton (Cohomology L₂ (i+2))) ∧
      ∀ N : ℕ, eulerCharBelow k I₂.blowup L₂ (N+2) =
        ((d+2).choose 2 : ℤ) - (BiranII.jetLength nV : ℤ) - (BiranII.jetLength nH : ℤ) := by
  classical
  intro I₁ Y I₂ β₂ π overX L₁ K₂ L₂
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : I₂.blowup.Over (Spec (CommRingCat.of k)) := overX
  have hFirst := actual_original_finite_first_ordinary_nonnegative_euler p hp nV d
  have hSecond := actual_original_finite_second_ordinary_euler p hp q hq hDistinct L₁ hFirst.1 nH
  obtain ⟨hFrame,hFinite,hHigher,hEuler⟩ := hSecond
  refine ⟨hFrame,hFinite,?_,?_⟩
  · intro i
    obtain ⟨e⟩ := hHigher i
    let _ : Subsingleton (Cohomology L₁ (i+2)) := hFirst.2.2.1 i
    exact e.injective.subsingleton
  intro N
  exact (hEuler N).trans (congrArg (fun r : ℤ => r - (BiranII.jetLength nH : ℤ)) (hFirst.2.2.2 N))

end
end BiranII.OriginalFiniteTwoStageOrdinaryEuler
