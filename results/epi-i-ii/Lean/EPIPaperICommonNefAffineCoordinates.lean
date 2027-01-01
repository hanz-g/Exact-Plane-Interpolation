import EPIPaperICommonNefPrimePlane

/-! All integral divisors whose image meets the unmarked affine chart have their actual strict-transform class. -/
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
variable {B : (general v).IdealSheafData} [IsIntegral B.subscheme]


theorem congr_divisor (c : I.IsEffectiveCartier) (d : J.IsEffectiveCartier) (e : I = J) :
    divisor c = divisor d := by subst J; rfl

theorem affine_curve [Infinite K] (h : B.IsEffectiveCartier) (z : outside (coordsOf v))
    (l : point B = plain (coordsOf v) z) (a : (outside (coordsOf v)).ι z ∈ Set.range (front K)) :
    ∃ (f : Bin K) (A : Div), Prime f ∧ Actual v A f ∧ B = FiberEquation.curve v A.1.toNat f ∧
      divisor h = signed i A := by
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  have : IsLocallyNoetherian (general v) :=
    LocallyOfFiniteType.isLocallyNoetherian (general v ↘ Spec (.of K))
  have y : coheight (point B) = 1 := h.coheight_subschemeι_genericPoint
  rw [l] at y
  obtain ⟨f,p,q⟩ := on_front _ (coheight_down z y) a
  obtain ⟨A,t⟩ := actual_multiplicities v p.ne_zero
  have := IntegralFiber.actual (separate i) t p
  have k := prime_cartier i t
  have e := prime_identity h k (by rw [l]; exact prime_support t p z q)
  exact ⟨f,A,p,t,e,(congr_divisor h k e).trans (prime_coordinates i t k)⟩

end
end EPI.Incidence.Coble.GeometricNef
