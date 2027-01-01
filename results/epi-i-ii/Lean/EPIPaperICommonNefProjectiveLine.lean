import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import EPIPaperIActualExceptionalLine
import EPIPaperICommonNefAffineCoordinates

/-! Projective coordinates and each marked exceptional curve are integral. -/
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
open RadialChart


theorem proj_integral (K : Type u) [Field K] (n : ℕ) :
    IsIntegral (ProjCoordinates.space K n) := by
  apply Proj.isIntegral_of_isDomain
  intro h
  have w : MvPolynomial.X (0 : Fin (n+1)) ∈ (HomogeneousIdeal.irrelevant
      (ProjCoordinates.graded K n)).toIdeal := by
    rw [MvPolynomial.irrelevant_eq_span_X]
    exact Ideal.subset_span (Set.mem_range_self _)
  rw [h] at w
  exact MvPolynomial.X_ne_zero _ w

theorem integral_iso {Y : Scheme.{u}} (e : X ≅ Y) [IsIntegral X] : IsIntegral Y := by
  have : Nonempty Y := Nonempty.map e.hom inferInstance
  have : IsOpenImmersion e.inv := MorphismProperty.of_isIso @IsOpenImmersion e.inv
  exact isIntegral_of_isOpenImmersion e.inv

include i in
theorem line_integral (j : Ten) :
    IsIntegral (ExceptionalWeight.point (coordsOf v) j).subscheme := by
  have := proj_integral K 1
  let e := MarkLine.projective (separate i) (chooseAll (separate i)) j
  exact integral_iso e

theorem total_zero (v : Ten → K × K) : mk (SectionCurve.total v 0) = 1 := by
  have t := total_add v 0 0
  exact mul_left_cancel (t.symm.trans (mul_one _).symm)

end
end EPI.Incidence.Coble.GeometricNef
