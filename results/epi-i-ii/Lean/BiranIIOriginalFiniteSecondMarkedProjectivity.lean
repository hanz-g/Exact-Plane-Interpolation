import BiranIIOriginalMovingDirectionGlobalSelectedPivot
import EPIOrdinaryProjective
import BiranIIProjectiveRees

/-! Projectivity of the same original two official blowups. The actual
first marked centre and the given second ideal are unchanged. Use the
existing native A projectivity theorem twice with rigid structural maps. -/
namespace BiranII.OriginalFiniteSecondMarkedProjectivity
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] {ι : Type w} {ρ : Type z}
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.ExplicitProjectivity

theorem actual_original_finite_second_marked_projectivity
    (p : ι → k × k)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup)) :
    let I₂ : (originalFiniteProjectiveCenter p).blowup.IdealSheafData := ⨅ b, (q b).ker
    let X := I₂.blowup
    let π₂ := I₂.blowupToBase ≫ originalGlobalFirstGround p
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π₂⟩
    X.IsProjectiveOver k := by
  intro I₂ X π₂ ovX
  let I₁ : (originalPlane k).IdealSheafData := originalFiniteProjectiveCenter p
  let π₀ : originalPlane k ⟶ Spec (CommRingCat.of k) := Proj.toSpecCoeff (grade k)
  have h₀ : Projective π₀ := EPI.Incidence.Coble.CentreCohomology.projPlane k
  let _ : IsLocallyNoetherian (originalPlane k) := h₀.locallyNoetherian
  let _ : IsProper I₁.blowupToBase := I₁.isProper_blowupToBase_of_isLocallyNoetherian
  have h₁ : Projective (originalGlobalFirstGround p) := h₀.blowup I₁
  let _ : IsLocallyNoetherian (originalFiniteProjectiveCenter p).blowup :=
    h₁.locallyNoetherian
  let _ : IsProper I₂.blowupToBase := I₂.isProper_blowupToBase_of_isLocallyNoetherian
  exact h₁.blowup I₂

end
end BiranII.OriginalFiniteSecondMarkedProjectivity
