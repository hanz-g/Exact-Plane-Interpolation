import EPIPaperICommonNefExceptionalPrime

/-! For ten points, one can shift by just seven lines, uniformly in the direction and the scale. -/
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

variable {w : Ten → ℝ}


theorem seven (u : ∀ j, 0 ≤ w j) (s : ∑ j, w j^2 = 1) (t : ℕ) :
    0 < expected (t+7) (outward w t) := by
  apply expected_raised u s
  · have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Ten => (1:ℝ)) w
    rw [s] at h
    norm_num [Ten] at h
    norm_num
    nlinarith
  · norm_num [Ten]

theorem sections_seven (u : ∀ j, 0 ≤ w j) (s : ∑ j, w j^2 = 1) (t : ℕ) :
    0 < betti K (system (ten i) (t+7) (outward w t)) 0 := by
  have k := (seven u s t).trans_le ((ten_standard i) _ _).2
  exact_mod_cast k

end
end EPI.Incidence.Coble.GeometricNef
