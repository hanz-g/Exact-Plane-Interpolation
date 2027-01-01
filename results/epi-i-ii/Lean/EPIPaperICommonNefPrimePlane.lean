import EPIPaperICommonNefAffinePrime

/-! Every prime polynomial gives an integral effective Cartier strict transform with its exact multiplicities. -/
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

open IntegralFiber
open Copies (SpecOf)
variable {f : Bin K} {A : Div}


include i in
theorem prime_cartier [Infinite K] (a : Actual v A f) :
    (FiberEquation.curve v A.1.toNat f).IsEffectiveCartier := by
  have : IsIntegral (Surface (coordsOf v)) := integral (separate i)
  exact (SectionCurve.residual_class (SectionCurve.total v A.1.toNat) _
    (SectionCurve.nonzero i a) (SectionCurve.total_cut i a)).choose_spec.choose

theorem prime_coordinates [Infinite K] (a : Actual v A f)
    (c : (FiberEquation.curve v A.1.toNat f).IsEffectiveCartier) :
    divisor c = signed i A := by
  have k : Nonnegative A := ⟨a.effective.1,a.positive⟩
  rw [signed_of_nonneg i k]
  exact SectionCurve.actual_class i a c

theorem prime_support (a : Actual v A f) (p : Prime f)
    (z : outside (coordsOf v)) (e : (outside (coordsOf v)).ι z = front K (primePoint p)) :
    plain (coordsOf v) z ∈ (FiberEquation.curve v A.1.toNat f).support := by
  have w : z ∈ ((StrictCurve.transform (coordsOf v)
      (FiberEquation.member A.1.toNat f)).comap (plain (coordsOf v))).support := by
    rw [StrictCurve.on_plain,support_comap]
    change (outside (coordsOf v)).ι z ∈ (FiberEquation.member A.1.toNat f).support
    rw [e]
    exact prime_mem p (by rw [← a.degree,Int.toNat_natCast])
  rw [support_comap] at w
  exact w

end
end EPI.Incidence.Coble.GeometricNef
