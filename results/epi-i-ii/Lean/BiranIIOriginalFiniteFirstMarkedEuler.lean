import BiranIINativeOfficialOrdinaryMarkedWeightedEuler
import BiranIIOriginalFiniteTwoStageEulerGeometry
import BiranIINativeStandardProjectivePlaneIntegral
import EPIPaperIOriginalLabelledPointDisjointness
import EPIActualNativeFrameTransport

/-! The native weighted Euler theorem specialized to the projective plane with all labelled centres explicit. -/
namespace BiranII.OriginalFiniteFirstMarkedEuler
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
open BiranII.NativeStandardProjectivePlaneIntegral
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev rigidPlane (k : Type u) [Field k] : Scheme.{u} := originalPlane k

private abbrev rigidProjection (k : Type u) [Field k] :
    rigidPlane k ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)

private abbrev rigidMarks (k : Type u) [Field k] (ι : Type w) (p : ι → k × k) :
    ι → (Spec (CommRingCat.of k) ⟶ rigidPlane k) :=
  fun j => originalPointX₀ (p j).1 (p j).2

private theorem rigidIntegral (k : Type u) [Field k] : IsIntegral (rigidPlane k) :=
  actual_native_coordinate_projective_space_integral (0 : Fin 3)

private theorem rigidProper (k : Type u) [Field k] : IsProper (rigidProjection k) :=
  original_projective_plane_to_coefficient_isProper k

private theorem rigidSmooth (k : Type u) [Field k] :
    SmoothOfRelativeDimension 2 (rigidProjection k) := smooth_space k 2

private theorem rigidMarksOver (k : Type u) [Field k] (ι : Type w) (p : ι → k × k) :
    ∀ j, rigidMarks k ι p j ≫ rigidProjection k = 𝟙 (Spec (CommRingCat.of k)) :=
  fun j => originalPointX₀_over_coefficients (p j).1 (p j).2

private theorem rigidMarksDistinct (k : Type u) [Field k] (ι : Type w)
    (p : ι → k × k) (hp : Function.Injective p) :
    Function.Injective (fun j => rigidMarks k ι p j (⊥ : PrimeSpectrum k)) := by
  intro i j h
  exact hp (original_point_eq_forces_coordinates (p i).1 (p i).2 (p j).1 (p j).2
    (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)

private theorem rigidOff (k : Type u) [Field k] [CharZero k] (ι : Type w) [Fintype ι]
    (p : ι → k × k) (hp : Function.Injective p) :
    (((⨅ j, (rigidMarks k ι p j).ker :
      (rigidPlane k).IdealSheafData).support.compl) : Set ↥(rigidPlane k)).Nonempty :=
  actual_original_finite_first_off_nonempty p hp


set_option maxHeartbeats 1500000 in
theorem actual_original_finite_first_marked_euler
    {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι]
    (p : ι → k × k) (hp : Function.Injective p)
    (Q : (originalPlane k).Modules) (hQ : HasNativeCofinalFrames Q) (nV : ι → ℕ) :
    let I : (originalPlane k).IdealSheafData := ⨅ j, (originalPointX₀ (p j).1 (p j).2).ker
    let β := I.blowupToBase
    let _ : (originalPlane k).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)⟩
    let _ : I.blowup.Over (Spec (CommRingCat.of k)) := ⟨β ≫ Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)⟩
    let J : (originalPlane k).IdealSheafData := ∏ j, (originalPointX₀ (p j).1 (p j).2).ker ^ nV j
    let L := siteTensor ((Scheme.Modules.pullback β).obj Q) (J.comap β).sheaf
    HasNativeCofinalFrames L ∧
      (∀ d : ℕ, Module.Finite k (Cohomology L d)) ∧
      (∀ d : ℕ, Nonempty (Cohomology L (d+2) ≃ₗ[k] Cohomology Q (d+2))) ∧
      ∀ N : ℕ, eulerCharBelow k I.blowup L (N+2) =
        eulerCharBelow k (originalPlane k) Q (N+2) - (BiranII.jetLength nV : ℤ) :=
  @actual_native_official_ordinary_marked_weighted_euler k _ (originalPlane k) (rigidIntegral k)
    (Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)) (rigidSmooth k) (rigidProper k) ι _ (fun j => originalPointX₀ (p j).1 (p j).2)
    (rigidMarksOver k ι p) (rigidMarksDistinct k ι p hp) (rigidOff k ι p hp) Q hQ nV

end
end BiranII.OriginalFiniteFirstMarkedEuler
