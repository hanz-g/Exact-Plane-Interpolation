import EPIPaperICommonNefAllStrict

/-! An integral proper curve need not be smooth for negative degree to exclude global sections. -/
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
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

open TauCeti.AlgebraicGeometry (RelativeDimensionLE relativeDimensionLE_iff_of_field)


theorem negative_curve [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    (b : topologicalKrullDim X ≤ 1) (L : InvertibleSheaf X) (z : L.eulerDegree K < 0) :
    Subsingleton (Cohomology L.obj 0) := by
  have : RelativeDimensionLE 1 (X ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr b
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 0
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 1
  have := finite_cohomology_of_isProper K L.obj 0
  apply (Module.finrank_eq_zero_iff_of_free K _).mp
  rw [finrank_cohomology_zero_eq_finrank_globalSections]
  suffices h : Subsingleton Γ(L.obj,⊤) by exact Module.finrank_zero_of_subsingleton
  refine subsingleton_of_forall_eq 0 fun s => ?_
  by_contra h
  obtain ⟨J,c,e⟩ := L.exists_isEffectiveCartier_of_ne_zero s h
  have := c.isFinite_subschemeι_comp (f:=X ↘ Spec (.of K))
  have p := c.eulerDegree_inv_mk_toInvertibleSheaf K J default
  rw [e,inv_inv,LineBundleClass.eulerDegree_mk] at p
  exact z.not_ge (p.symm ▸ Int.natCast_nonneg _)

end
end EPI.Incidence.Coble.GeometricNef
