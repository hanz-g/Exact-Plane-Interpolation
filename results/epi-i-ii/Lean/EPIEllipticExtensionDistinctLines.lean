import EPIEllipticExtensionSecondLine

/-! Distinct invertible sheaves of the same degree on a smooth proper connected curve are Hom-orthogonal. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {A B M N : X.Modules} {F : X.Modules ≌ X.Modules}
open TauCeti.AlgebraicGeometry
variable [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))]


theorem distinct_lines (L D : InvertibleSheaf X)
    (a : L.eulerDegree K = D.eulerDegree K) (b : LineBundleClass.mk L ≠ LineBundleClass.mk D) :
    Subsingleton (L.obj ⟶ D.obj) := by
  let _ := (InvertibleSheaf.high_degree_hypotheses_of_smooth (k:=K) (X:=X)).choose
  have : RelativeDimensionLE 1 (X ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of K)) (n:=1)).le
  have := finiteDimensional_cohomology_zero_trivial_of_universallyClosed K X
  let T := D.tensorProduct L.dual
  have d : T.eulerDegree K = 0 := by
    rw [show T = D.tensorProduct L.dual from rfl,InvertibleSheaf.eulerDegree_tensorProduct,
      InvertibleSheaf.eulerDegree_dual,a,add_neg_cancel]
  have z (v : Γ(T.obj,⊤)) : v = 0 := by
    by_contra n
    have e := (InvertibleSheaf.eulerDegree_eq_zero_iff_of_ne_zero K T v n).mp d
    unfold T at e
    rw [LineBundleClass.mk_tensorProduct,← LineBundleClass.inv_mk,mul_inv_eq_one] at e
    exact b e.symm
  have w : Subsingleton Γ(T.obj,⊤) := ⟨fun x y => (z x).trans (z y).symm⟩
  refine ⟨fun f g => (read_bijective (F:=L.tensorRightDualEquivalence)
    (LineExtension.trivialization L)).1 ?_⟩
  apply (cohomologyAddEquivOfIso (D.tensorProductObjIso L.dual).symm 0).injective
  apply (cohomologyZeroEquiv T.obj).injective
  exact w.elim _ _

end
end EPI.ExtRow
