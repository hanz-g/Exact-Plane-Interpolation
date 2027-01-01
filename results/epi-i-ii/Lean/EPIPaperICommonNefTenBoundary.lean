import EPIPaperIOutwardEffective
import EPIPaperICommonNefUnitBoundary

/-! For unit directions the signed lattice nef condition on ten points is the full geometric one. -/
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

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}


theorem ten_iff_signed (u : ∀ j, 0 ≤ w j) (s : ∑ j, w j^2 = 1) :
    Nef K (ten i) w ↔ Coble.Nef v (1:ℝ) w := by
  rw [ten_iff_plane i u s]
  refine ⟨nef_on_ten u,fun p b d h => ?_⟩
  simpa only [one_mul] using plane_test p h

theorem geometric_rim (h : ExactCone K (ten i) U) (z : w ∈ closure U) :
    (1,w) ∈ frontier (cone K (ten i)) ∧ (∑ j, w j^2) = 1 := by
  let d : Separated (coordsOf v) := separate i
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  have : IsIntegral (general v) := integral d
  have : SmoothOfRelativeDimension 2 (general v ↘ Spec (.of K)) := RadialChart.surface_smooth d
  exact h.frontier (ten_standard i) z

open EPI.Quartet.Asymptotic

theorem exact_of_generic {F : Type*} [Field F] (h : asymptoticCone F U)
    (g : ∀ m d, planeDim m v d = genericDim m d) : ExactCone K (ten i) U := by
  refine ⟨h.1,?_⟩
  intro S e u
  obtain ⟨M,p⟩ := h.2 S e u
  refine ⟨M,?_⟩
  intro m l b a d
  obtain ⟨x,_,z⟩ := generic_witness (p m l b a d)
  have q := (g m (d+1)).le.trans ((genericDim_le _ x _).trans_eq z)
  have y := space_lower m v (d+1)
  rw [ten_sections,expected]
  omega

theorem generic_rim {F : Type*} [Field F] (h : asymptoticCone F U) (z : w ∈ closure U)
    (g : ∀ m d, planeDim m v d = genericDim m d) :
    (1,w) ∈ frontier (cone K (ten i)) ∧ (∑ j, w j^2) = 1 :=
  geometric_rim i (exact_of_generic i h g) z

end
end EPI.Incidence.Coble.GeometricNef
