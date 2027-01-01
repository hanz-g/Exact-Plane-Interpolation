import EPIPaperICommonNefTenSections

/-! I, Proposition 9.2 on actual ten-point blow-ups against every effective Cartier divisor. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)


theorem ten_proposition_9_2 :
    (∀ w : Ten → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j ^ 2) = 1 →
      (Nef K (ten i) w ↔ EPI.Directional.tests v w)) ∧
    (∀ U, ExactCone K (ten i) U → ∀ w ∈ closure U, Nef K (ten i) w) := by
  let d : Separated (coordsOf v) := separate i
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  have : IsIntegral (general v) := integral d
  have : SmoothOfRelativeDimension 2 (general v ↘ Spec (.of K)) := RadialChart.surface_smooth d
  obtain ⟨h,k⟩ := proposition_9_2 (ten_standard i)
  exact ⟨fun w u s => (h w u s).trans (outward_iff i w),k⟩

theorem ten_iff_plane {w : Ten → ℝ} (u : ∀ j, 0 ≤ w j) (s : ∑ j, w j^2 = 1) :
    Nef K (ten i) w ↔ EPI.Directional.positive v w :=
  ((ten_proposition_9_2 i).1 w u s).trans (tests_iff u s)

end
end EPI.Incidence.Coble.GeometricNef
