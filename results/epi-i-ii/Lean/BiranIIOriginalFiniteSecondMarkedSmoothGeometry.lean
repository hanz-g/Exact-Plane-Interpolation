import BiranIIOriginalFiniteTwoStageEulerGeometry
import BiranIIJointOrdinarySmoothMarks

/-! On the same actual first marked Fin3 blowup, the second blowup
at the supplied original distinct rational roster is an integral
proper smooth surface. The already proved general marked smoothness
theorem supplies the very same official blowup, with no new chart
or near-point choice. -/
namespace BiranII.OriginalFiniteSecondMarkedSmoothGeometry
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

theorem actual_original_finite_second_marked_smooth_geometry
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let π := originalGlobalFirstGround p
    let I₂ : Y.IdealSheafData := ⨅ b, (q b).ker
    let X := I₂.blowup
    let π₂ := I₂.blowupToBase ≫ π
    IsIntegral X ∧ IsProper π₂ ∧ SmoothOfRelativeDimension 2 π₂ := by
  intro Y π I₂ X π₂
  have hFirst := actual_original_finite_first_geometry p hp
  let _ : IsIntegral Y := hFirst.1
  let _ : IsProper π := hFirst.2.1
  let _ : SmoothOfRelativeDimension 2 π := hFirst.2.2
  let _ : IsSeparated π := inferInstance
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  have hOff : (I₂.support.compl : Set ↥Y).Nonempty :=
    actual_original_finite_second_off_nonempty p hp q hq hDistinct
  have hSupp : I₂.support ≠ ⊤ := by
    intro h
    obtain ⟨y,hy⟩ := hOff
    change y ∉ I₂.support at hy
    exact hy ((congrArg (fun U : TopologicalSpace.Closeds Y => y ∈ U) h).mpr
      (show y ∈ (⊤ : TopologicalSpace.Closeds Y) from Set.mem_univ y))
  have hIntegral : IsIntegral X := Scheme.IdealSheafData.isIntegral_blowup (I := I₂) hSupp
  let _ : IsProper I₂.blowupToBase := I₂.isProper_blowupToBase_of_isLocallyNoetherian
  have hProper : IsProper π₂ := inferInstanceAs (IsProper (I₂.blowupToBase ≫ π))
  have hSmooth : SmoothOfRelativeDimension 2 π₂ := smooth_marks π q hq hDistinct
  exact ⟨hIntegral,hProper,hSmooth⟩

end
end BiranII.OriginalFiniteSecondMarkedSmoothGeometry
