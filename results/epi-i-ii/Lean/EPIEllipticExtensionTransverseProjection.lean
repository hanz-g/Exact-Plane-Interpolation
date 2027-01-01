import EPIEllipticExtensionDistinctLines
import EPIEllipticExtensionElementary

/-! For distinct degree-one quotients the projection to the second line exists and is unique without choices of local frames. -/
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

open MonoidalCategory


theorem transverse (h : X.genus K = 1) (L D : InvertibleSheaf X)
    (a : L.eulerDegree K = D.eulerDegree K) (b : LineBundleClass.mk L ≠ LineBundleClass.mk D)
    (R : ExtRow A L.obj) (g : A ⟶ D.obj) :
    ∃! l : R.E ⟶ D.obj, R.i ≫ l = g := by
  let _ : (L.tensorRightDualEquivalence.functor.obj D.obj).IsQuasicoherent := by
    rw [InvertibleSheaf.tensorRightDualEquivalence_functor]
    change (D.obj ⊗ L.dual.obj).IsQuasicoherent
    infer_instance
  exact auxiliary_projection (F:=L.tensorRightDualEquivalence) h R g
    (LineExtension.trivialization L) (distinct_lines L D a b) (distinct_lines D L a.symm b.symm)

end
end EPI.ExtRow
