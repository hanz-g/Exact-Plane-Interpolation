import EPIPaperICommonNefFixedCorrection

/-! Any integral curve of negative intersection may be subtracted without a loss of sections. -/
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
open TauCeti.AlgebraicGeometry (projectiveLine)
variable {B : Div} {C : (general v).IdealSheafData}

theorem remove_integral [IsIntegral C.subscheme] (c : C.IsEffectiveCartier)
    (e : divisor c = signed i B) (p : pair A B < 0) :
    betti K (signed i (A-B)) 0 = betti K (signed i A) 0 := by
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  have l : classIntersectionNumber K (general v) (divisor c) (signed i A) < 0 := by
    rw [e,signed_intersection,commute]
    exact p
  rw [signed_sub,← e,divisor,div_inv_eq_mul]
  exact fixed_component K (X:=general v) (dimension (separate i)).le c l

theorem step_pair (s : Coble.norm B = -1) :
    pair (A-B) B = pair A B + 1 := by
  rw [sub_eq_add_neg,pair_add,pair_neg,← Coble.norm,s]
  omega

theorem step_chi (A B : Div) :
    TwoWeights.euler (A-B) =
      TwoWeights.euler A + TwoWeights.euler (-B) - 1 - pair A B := by
  rw [sub_eq_add_neg,signed_euler_add,neg_pair]
  omega

end
end EPI.Incidence.Coble.GeometricNef
