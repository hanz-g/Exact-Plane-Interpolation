import EPIPaperICommonNefPeelMinusOne

/-! Read the Euler correction from the actual closed curve using the divisor sequence. -/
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

attribute [local instance] overClosed

theorem curve_euler (c : C.IsEffectiveCartier) (e : divisor c = signed i B) :
    LineBundleClass.eulerCharBelow K (1 : LineBundleClass C.subscheme) 2 =
      1 - TwoWeights.euler (-B) := by
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  have h := c.eulerCharBelow_one_subscheme K (n:=1)
    (by exact_mod_cast (dimension (separate i)).le)
  have t := chi_signed i (-B)
  have z := chi_zero i
  rw [chi,signed_neg,← e,divisor,inv_inv] at t
  rw [chi,signed_zero] at z
  exact h.trans (congrArg₂ (· - ·) z t)

def curveGenus (K : Type u) [Field K] (Y : Scheme.{u}) [Y.Over (Spec (.of K))] :=
  Module.finrank K (Cohomology (InvertibleSheaf.trivial Y).obj 1)

theorem genus_euler {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    [IsProper (Y ↘ Spec (.of K))] [GeometricallyIntegral (Y ↘ Spec (.of K))] :
    LineBundleClass.eulerCharBelow K (1 : LineBundleClass Y) 2 =
      1 - (curveGenus K Y : ℤ) := by
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial Y).obj 1
  rw [← LineBundleClass.mk_trivial,LineBundleClass.eulerCharBelow_mk]
  exact TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus_of_geometricallyIntegral K

end
end EPI.Incidence.Coble.GeometricNef
