import EPIEllipticExtensionCartierAuxiliary

/-! An arbitrary nonsplit extension is a single elementary modification of two line bundles at the prescribed Cartier divisor. -/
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


theorem point_model (h : X.genus K = 1) (L : InvertibleSheaf X)
    {I : X.IdealSheafData} (c : I.IsEffectiveCartier)
    (a : L.eulerDegree K = c.toInvertibleSheaf.dual.eulerDegree K)
    (b : LineBundleClass.mk L ≠ LineBundleClass.mk c.toInvertibleSheaf.dual)
    (R : ExtRow (unitLine X) L.obj) (n : ¬ ∃ f : L.obj ⟶ R.E, f ≫ R.p = 𝟙 _) :
    ∃! l : R.E ⟶ (pointRow c).E, R.i ≫ l = (pointRow c).i ∧
      ∃! u : L.obj ⟶ pointQuotient c, u ≠ 0 ∧ l ≫ (pointRow c).p = R.p ≫ u ∧
        R.Same ((pointRow c).along u) := by
  obtain ⟨f,w,t⟩ := transverse h L _ a b R (pointRow c).i
  exact ⟨f,⟨w,R.elementary (pointRow c) f w n⟩,fun l u => t l u.1⟩

end
end EPI.ExtRow
