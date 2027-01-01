import EPIPaperICommonNefOnTen

/-! No generality or subtraction hypothesis on the points in the ten-point criterion. -/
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


theorem ten_sections (t : ℕ) (m : Ten → ℕ) :
    betti K (system (ten i) t m) 0 = planeDim m v (t+1) := by
  rw [ten_system,signed_of_nonneg i (nonnegative t m),← marked_class]
  refine (betti_zero K (markedLine (separate i) (coords t m))).trans ?_
  have e := (planeEquiv i (coords t m)).finrank_eq
  rw [Coble.sections,orders,EPI.PolynomialJet.system_dimension] at e
  simp only [coords,Int.toNat_natCast] at e
  exact e

theorem ten_standard : Standard K (ten i) := by
  intro t m
  refine ⟨ten_chi i t m,?_⟩
  rw [ten_sections,expected]
  have := space_lower m v (t+1)
  omega

theorem outward_iff (w : Ten → ℝ) :
    EmptyTests K (ten i) w ↔ EPI.Directional.tests v w := by
  simp only [EmptyTests,EPI.Directional.tests,ten_sections]

end
end EPI.Incidence.Coble.GeometricNef
