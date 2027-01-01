import EPIPaperICommonNefSignedCost

/-! Exact h¹ correction for the fixed exceptional part, valid at all ten distinct rational points. -/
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

open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

open EPI.Ten.Nagata
variable {A : Div}

def defect (A : Div) : ℕ := ∑ j, (-A.2 j).toNat.choose 2

theorem fixed_euler (A : Div) (p : 0 ≤ A.1) :
    TwoWeights.euler A⁺ = TwoWeights.euler A + defect A := by
  have k := signed_twice A
  have l := signed_twice A⁺
  rw [norm_formula,k_formula] at k l
  have e : (∑ j, (((A.2 j)^2 + A.2 j) - (((A⁺).2 j)^2 + (A⁺).2 j))) =
      2 * (defect A : ℤ) := by
    rw [defect,Nat.cast_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => local_cost _
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at e
  rw [show (A⁺).1 = A.1 from max_eq_left p] at l
  omega

theorem fixed_first (A : Div) (p : 0 ≤ A.1) :
    betti K (signed i A) 1 = betti K (signed i A⁺) 1 + defect A := by
  have k := betti_difference i A p
  have l := betti_difference i A⁺ (positive A).1
  rw [remove_exceptional i A p] at k
  rw [fixed_euler A p] at l
  omega

end
end EPI.Incidence.Coble.GeometricNef
