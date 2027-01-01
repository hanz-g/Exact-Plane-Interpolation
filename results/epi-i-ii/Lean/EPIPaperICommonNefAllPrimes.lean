import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
import EPIPaperICommonNefBoundaryCorollary

/-! Every codimension one point of the smooth ten-point surface gives an integral Cartier divisor. -/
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



include i in
theorem factorial_ten (x : general v) : UniqueFactorizationMonoid ((general v).presheaf.stalk x) := by
  have : SmoothOfRelativeDimension 2 (general v ↘ Spec (.of K)) := RadialChart.surface_smooth (separate i)
  have := SmoothOfRelativeDimension.smooth 2 (general v ↘ Spec (.of K))
  have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (general v ↘ Spec (.of K)) x
  infer_instance

theorem noetherian_ten (v : Ten → K × K) :
    AlgebraicGeometry.IsNoetherian (general v) := by
  have := proper_surface (coordsOf v)
  exact { toIsLocallyNoetherian := BlowCenter.noetherian (coordsOf v)
          toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (family (coordsOf v)) }

abbrev closureIdeal (x : CodimensionOnePoint X) : X.IdealSheafData :=
  vanishingIdeal ⟨closure {x.val},isClosed_closure⟩

include i in
theorem codim_cartier (x : CodimensionOnePoint (general v)) :
    (closureIdeal x).IsEffectiveCartier := by
  have : AlgebraicGeometry.IsNoetherian (general v) := noetherian_ten v
  have : IsIntegral (general v) := integral (separate i)
  have : ∀ x : general v, UniqueFactorizationMonoid ((general v).presheaf.stalk x) :=
    factorial_ten i
  exact isEffectiveCartier_vanishingIdeal_closure_singleton x.property

theorem prime_class [Infinite K] (x : CodimensionOnePoint (general v)) :
    ∃ A : Div, Effective v A ∧ A ≠ 0 ∧ divisor (codim_cartier i x) = signed i A :=
  curve_coordinates i (codim_cartier i x)

end
end EPI.Incidence.Coble.GeometricNef
