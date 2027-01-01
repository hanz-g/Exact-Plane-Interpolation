import EPIPaperICommonLatticeSigned

/-! Integral intersection on the whole signed lattice. No effectivity or general position hypothesis. -/
namespace EPI.Incidence.Coble.TwoWeights.Lattice
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked hiding X
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal Cusp
variable {A B D : Div}

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
open BlowBase
open EPI.Incidence.Coble.SectionCurve (total Oplus strictClass)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_toInvertibleSheaf_mul)
open TauCeti.AlgebraicGeometry.Chow
attribute [local instance] MvPolynomial.gradedAlgebra

open TauCeti.AlgebraicGeometry in
theorem difference_product {X : Scheme.{u}} (K : Type u) [Field K]
    [X.Over (Spec (.of K))] [X.IsProjectiveOver K] [IsIntegral X]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]
    (L M U V : LineBundleClass X) :
    classIntersectionNumber K X (L/M) (U/V) =
      classIntersectionNumber K X L U - classIntersectionNumber K X M U -
      (classIntersectionNumber K X L V - classIntersectionNumber K X M V) := by
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  have := isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of K))
  have d := (topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (X ↘ Spec (.of K)) (n:=2)).le
  simp only [div_eq_mul_inv,classIntersectionNumber_mul_left K d,
    classIntersectionNumber_mul_right K d,classIntersectionNumber_inv_left K d,
    classIntersectionNumber_inv_right K d]
  ring

theorem signed_intersection (A B : Div) :
    classIntersectionNumber K (general v) (signed i A) (signed i B) = pair A B := by
  let d : Separated (coordsOf v) := separate i
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  have : IsIntegral (general v) := integral d
  have : SmoothOfRelativeDimension 2 (general v ↘ Spec (.of K)) := RadialChart.surface_smooth d
  rw [signed,signed,difference_product,
    intersection i (positive A) (positive B),intersection i (negative A) (positive B),
    intersection i (positive A) (negative B),intersection i (negative A) (negative B)]
  conv_rhs => rw [← parts A,← parts B]
  simp only [sub_eq_add_neg,pair_add,add_pair,neg_pair,pair_neg]

end
end EPI.Incidence.Coble.TwoWeights.Lattice
