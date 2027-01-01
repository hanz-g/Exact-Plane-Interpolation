import EPIPaperICommonNefFullCone

/-! Intersection with a Weil divisor is the sum of its component intersections with their actual multiplicities. -/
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


def weightMap (d : ℝ) (w : Ten → ℝ) : Div →+ ℝ where
  toFun := pairing d w
  map_zero' := by simp [pairing]
  map_add' A B := by simp [pairing,mul_add,Finset.sum_add_distrib]; ring

theorem form_weil [Infinite K] (D : SchemeWeilDivisor (general v)) (d : ℝ) (w : Ten → ℝ) :
    form K (ten i) (weilClass i D).toMul (d,w) =
      ∑ x ∈ D.support, (D x : ℝ) * form K (ten i) (divisor (codim_cartier i x)) (d,w) := by
  rw [← vector_eq_signed,form_signed]
  change weightMap d w (vectorSum i D) = _
  rw [vectorSum,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_zsmul,zsmul_eq_mul,(prime_class i x).choose_spec.2.2,form_signed]
  rfl

end
end EPI.Incidence.Coble.GeometricNef
