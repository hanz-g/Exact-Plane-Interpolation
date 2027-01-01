import BiranIINativeTwoStageMarkedSignedEuler
import BiranIIOriginalFiniteTwoStageEulerGeometry
import BiranIIOriginalPlaneNonnegativeEulerInputs

/-! Original finite two-stage plane specialization of the actual signed
geometric assembly. The input and conclusion are those of the original
marked P² and the actual second roster q on its first blowup. The two cohomology calculations use one and the same first marked line. The general result is specialized by ordinary theorem application. -/
namespace BiranII.OriginalFiniteTwoStageSignedEuler
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.CriticalOriginalProjectivePlaneProper EPIPaperI.OriginalLabelledPointDisjointness
open EPI.Incidence.Coble.ProperBridge EPI.ActualOpenDualFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.NativeStandardProjectivePlaneIntegral
open BiranII.OriginalPlaneNonnegativeEulerInputs
open BiranII.NativeTwoStageMarkedSignedEuler BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The conclusion over a variable scheme keeps the two cohomology functors small. -/
def signedResult
    {k : Type u} [Field k] (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
    {ρ : Type z} [Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (⨅ i, (m i).ker : Y.IdealSheafData).blowup))
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (nV : ι → ℤ) (nH : ρ → ℤ) (χ₀ : ℤ) : Prop :=
    let I₁ : Y.IdealSheafData := ⨅ i, (m i).ker
    let X₁ := I₁.blowup
    let β₁ := I₁.blowupToBase
    let I₂ : X₁.IdealSheafData := ⨅ b, (q b).ker
    let X₂ := I₂.blowup
    let β₂ := I₂.blowupToBase
    let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
    let _ : X₁.Over (Spec (CommRingCat.of k)) := ⟨β₁ ≫ π⟩
    let _ : X₂.Over (Spec (CommRingCat.of k)) := ⟨β₂ ≫ (β₁ ≫ π)⟩
    ∃ (hCart₁ : ∀ i, ((m i).ker.comap β₁).IsEffectiveCartier) (M₁ : InvertibleSheaf X₁)
      (hCart₂ : ∀ b, ((q b).ker.comap β₂).IsEffectiveCartier) (M₂ : InvertibleSheaf X₂),
      mk M₁ = LineBundleClass.pullback β₁ (mk QB) *
        (∏ i, mk (hCart₁ i).toInvertibleSheaf ^ nV i) ∧
      mk M₂ = LineBundleClass.pullback β₂ (mk M₁) *
        (∏ b, mk (hCart₂ b).toInvertibleSheaf ^ nH b) ∧
      HasNativeCofinalFrames M₁.obj ∧ HasNativeCofinalFrames M₂.obj ∧
      (∀ j : ℕ, Module.Finite k (Cohomology M₁.obj j)) ∧
      (∀ j : ℕ, Module.Finite k (Cohomology M₂.obj j)) ∧
      (∀ j : ℕ, Subsingleton (Cohomology M₁.obj (j+2))) ∧
      (∀ j : ℕ, Subsingleton (Cohomology M₂.obj (j+2))) ∧
      (∀ N : ℕ, 2 * eulerCharBelow k X₁ M₁.obj (N+2) =
        2 * χ₀ - ∑ i, nV i * (nV i+1)) ∧
      ∀ N : ℕ, 2 * eulerCharBelow k X₂ M₂.obj (N+2) =
        2 * χ₀ - (∑ i, nV i * (nV i+1)) - ∑ b, nH b * (nH b+1)

set_option maxHeartbeats 1100000 in
theorem actual_original_finite_two_stage_signed_euler
    {k : Type u} [Field k] [hCharZero : CharZero k]
    {ι : Type w} [hFintype : Fintype ι] (p : ι → k × k) (hp : Function.Injective p)
    {ρ : Type z} [hFintype₂ : Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k)))
    (d : ℕ) (nV : ι → ℤ) (hnV : ∀ j, -1 ≤ nV j)
    (nH : ρ → ℤ) (hnH : ∀ b, -1 ≤ nH b) :
    signedResult (originalPlane k) (Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k))
      (fun j => originalPointX₀ (p j).1 (p j).2) q
      (Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) (d : ℤ))
      (actual_original_plane_nonnegative_cofinal k d) nV nH ((d+2).choose 2 : ℤ) := by
  have hpt : Function.Injective (fun j => originalPointX₀ (p j).1 (p j).2
      (⊥ : PrimeSpectrum k)) := by
    intro i j h
    exact hp (original_point_eq_forces_coordinates (p i).1 (p i).2 (p j).1 (p j).2
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  have hf := actual_original_finite_first_geometry p hp
  exact @actual_native_two_stage_marked_signed_euler k _ (originalPlane k)
    (actual_native_coordinate_projective_space_integral (0 : Fin 3))
    (Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k))
    (smooth_space k 2) (original_projective_plane_to_coefficient_isProper k)
    ι _ (fun j => originalPointX₀ (p j).1 (p j).2)
    (fun j => originalPointX₀_over_coefficients (p j).1 (p j).2)
    hpt (actual_original_finite_first_off_nonempty p hp)
    ρ _ q hq hDistinct (actual_original_finite_second_off_nonempty p hp q hq hDistinct)
    hf.1 hf.2.1 hf.2.2
    (Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) (d : ℤ))
    (actual_original_plane_nonnegative_cofinal k d) nV hnV nH hnH
    ((d+2).choose 2 : ℤ) (actual_original_plane_nonnegative_euler k d)
    (fun j => actual_original_plane_nonnegative_higher_zero k d j)

end
end BiranII.OriginalFiniteTwoStageSignedEuler
