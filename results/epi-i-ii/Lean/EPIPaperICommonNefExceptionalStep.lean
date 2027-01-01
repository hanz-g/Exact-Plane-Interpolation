import EPIPaperICommonNefFixedComponent

/-! A negative multiplicity removes one exceptional component, preserving the actual section count. -/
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


theorem negative_step (j : Ten) (p : A.2 j < 0) :
    betti K (signed i (A - Coble.exceptional j)) 0 = betti K (signed i A) 0 := by
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  let c := (ExceptionalWeight.one_component (show Separated (coordsOf v) from separate i) j).isEffectiveCartier
  have : IsIntegral (ExceptionalWeight.point (coordsOf v) j).subscheme := line_integral i j
  have l : classIntersectionNumber K (general v) (divisor c) (signed i A) < 0 := by
    rw [exceptional_coordinates i j c,signed_intersection]
    simpa [pair,Coble.exceptional,ite_mul] using p
  rw [signed_sub,← exceptional_coordinates i j c,divisor,div_inv_eq_mul]
  exact fixed_component K (X:=general v) (dimension (separate i)).le c l

end
end EPI.Incidence.Coble.GeometricNef
