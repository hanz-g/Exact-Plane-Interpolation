import EPIPaperISectionCurveSquare
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral

/-! I, 2.6. The size of each normal obstruction space. -/

namespace EPI.Incidence.NormalDirections
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open EPI.ActualNormalConnecting EPI.Incidence.Coble.SectionCurve
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [X.IsProjectiveOver K] {I : X.IdealSheafData}

section
/-! I, 2.6. Negative curves and the exact size of each block. -/
variable [IsIntegral I.subscheme] [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of K))]

/-- The normal sheaf is the dual of the pulled-back ideal. Its degree
is the actual intersection pairing on the projective surface. -/
theorem negative_normal (h : I.IsEffectiveCartier)
    (z : classIntersectionNumber K X (divisor h) (divisor h) < 0) :
    Subsingleton (Cohomology (normal I) 0) := by
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (I.subscheme ↘ Spec (.of K)) (n:=1)).le
  let L := normalLine h
  rw [square h] at z
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial I.subscheme).obj 0
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial I.subscheme).obj 1
  have := finite_cohomology_of_isProper K L.obj 0
  rw [← normalLine_eq h]
  apply (Module.finrank_eq_zero_iff_of_free K _).mp
  rw [finrank_cohomology_zero_eq_finrank_globalSections]
  have : Subsingleton Γ(L.obj,⊤) := by
    apply subsingleton_of_forall_eq 0
    intro s
    by_contra hs
    exact (not_le_of_gt z) (L.eulerDegree_nonneg_of_ne_zero K s hs)
  exact Module.finrank_zero_of_subsingleton

/-- Length of an obstruction block, with genus expressed by the
first cohomology of the structure sheaf. -/
theorem normal_dimension [GeometricallyIntegral (I.subscheme ↘ Spec (.of K))]
    (h : I.IsEffectiveCartier)
    (z : classIntersectionNumber K X (divisor h) (divisor h) < 0) :
    (Module.finrank K (Cohomology (normal I) 1) : ℤ) =
      (Module.finrank K (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) : ℤ) -
        1 - classIntersectionNumber K X (divisor h) (divisor h) := by
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  have := negative_normal h z
  have h0 : Module.finrank K (Cohomology (normal I) 0) = 0 := Module.finrank_zero_of_subsingleton
  rw [square h,InvertibleSheaf.eulerDegree_eq_finrank_sub,normalLine_eq,
    h0,finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral]
  omega
end

end
end EPI.Incidence.NormalDirections
