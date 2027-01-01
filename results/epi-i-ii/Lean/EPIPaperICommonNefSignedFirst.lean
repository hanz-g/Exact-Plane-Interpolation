import EPIPaperICommonNefSignedTop

/-! Signed Riemann–Roch identifies actual h¹ from the dimension of the truncated plane system. -/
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

theorem betti_difference (A : Div) (p : 0 ≤ A.1) :
    (betti K (signed i A) 0 : ℤ) - betti K (signed i A) 1 = TwoWeights.euler A := by
  have t : euler K (signed i A) = TwoWeights.euler A := chi_signed i A
  rw [surface_euler,signed_h2 i A p] at t
  simpa only [Nat.cast_zero,add_zero] using t

theorem signed_first (A : Div) (p : 0 ≤ A.1) :
    (betti K (signed i A) 1 : ℤ) =
      (planeDim (ordersOf A) v (A.1.toNat+1) : ℤ) - TwoWeights.euler A := by
  rw [← betti_difference i A p,signed_sections i A p]
  omega

end
end EPI.Incidence.Coble.GeometricNef
