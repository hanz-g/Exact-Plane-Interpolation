import EPIPaperICommonNefAllPrimes
import EPI.CoblePieces

/-! Retain the actual irreducible component data lost by the original
native effective-coordinate statement. Every integral effective Cartier
curve of the SAME marked blow-up, and every codimension-one point, has
its exact marked Cartier class in the actual Coble Component model:
the affine branch retains its prime polynomial and exact orders, and
the two other branches retain the native infinity/exceptional cases.
This is the required geometric-to-component link for I Lemmas 2.3,
4.2 and 4.3. It does not assume any new prime classification. -/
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
open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge IntegralFiber
open Copies (SpecOf)
open TauCeti.AlgebraicGeometry (CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
variable {B : (general v).IdealSheafData} [IsIntegral B.subscheme]

theorem curve_component_coordinates [Infinite K] (h : B.IsEffectiveCartier) :
    ∃ A : Div, Coble.Component v A ∧ divisor h = signed i A := by
  by_cases e : point B ∈ Set.range (plain (coordsOf v))
  · obtain ⟨z,l⟩ := e
    by_cases a : (outside (coordsOf v)).ι z ∈ Set.range (front K)
    · obtain ⟨f,A,p,q,_,b⟩ := affine_curve i h z l.symm a
      exact ⟨A,.curve q p,b⟩
    · exact ⟨Coble.plane,.atInfinity,(horizon_curve i h z l.symm a).2⟩
  obtain ⟨j,_,r⟩ := exceptional_curve i h e
  exact ⟨Coble.exceptional j,.exceptional j,r⟩

theorem prime_component_coordinates [Infinite K] (x : CodimensionOnePoint (general v)) :
    ∃ A : Div, Coble.Component v A ∧ divisor (codim_cartier i x) = signed i A :=
  curve_component_coordinates i (codim_cartier i x)

end
end EPI.Incidence.Coble.GeometricNef
