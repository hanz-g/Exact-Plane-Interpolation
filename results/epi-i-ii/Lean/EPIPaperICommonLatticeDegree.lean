import EPIPaperICommonLatticeRestriction

/-! A representative for an arbitrary signed class and the two exact degree formulas on the same curve. -/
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
open BinaryFrame
attribute [local instance] overClosed
variable {C : Realized K (strict v A)}

abbrev whole (D : Div) := (markedLine (separate i) D⁺).tensorProduct (markedLine (separate i) D⁻).dual

theorem whole_class (D : Div) : mk (whole i D) = signed i D := by
  unfold whole signed
  rw [LineBundleClass.mk_tensorProduct,← LineBundleClass.inv_mk,marked_class i,marked_class i,
    div_eq_mul_inv]
  rfl

theorem degree_whole (C : Realized K (strict v A)) [IsIntegral C.ideal.subscheme]
    (p : Nonnegative A) (D : Div) :
    (onCurve C (whole i D)).eulerDegree K = pair D A := by
  have m := restrict_degree i C (whole i D)
  exact m.trans <| (congrArg₂ (classIntersectionNumber K (general v))
    (signed_of_nonneg i p).symm (whole_class i D)).trans <|
      (signed_intersection i A D).trans (commute _ _)

theorem degree_marked (C : Realized K (strict v A)) [IsIntegral C.ideal.subscheme]
    (p : Nonnegative A) (q : Nonnegative D) :
    (onCurve C (markedLine (separate i) D)).eulerDegree K = pair D A :=
  (restrict_degree i C _).trans <| (congrArg (classIntersectionNumber K (general v)
    (strictClass i A)) (marked_class i D)).trans ((intersection i p q).trans (commute _ _))

end
end EPI.Incidence.Coble.TwoWeights.Lattice
