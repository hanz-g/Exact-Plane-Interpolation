import EPIPaperICommonLiftFromDivisor

/-! Reduction of an equation in a line bundle is literal restriction to the given central fiber. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening BiranII.NativeClosedLineDiagram
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPI.ActualNormalConnecting.LineExtension
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {M : X.Modules} (C : Realized K M)
  {Y : Scheme.{u}} (j : X ⟶ Y) {ε : Γ(Y,⊤)}
  (T : Thickening ε (Thickening.central j)) (N : InvertibleSheaf Y) (e : M ≅ (pullback j).obj N.obj)
  (hp : T.p = Thickening.quotient j)



theorem quotient_one (U : Y.Opens) :
    (Thickening.quotient j).app U (1 : Γ(Y,U)) = (1 : Γ(X,j ⁻¹ᵁ U)) := by
  rw [Thickening.quotient,pushforward_ε]
  change j.app U (1 : Γ(Y,U)) = (1 : Γ(X,j ⁻¹ᵁ U))
  exact _root_.map_one (j.app U).hom

include hp in
theorem reduces {U : Y.Opens} (f : Γ(N.obj,U))
    (k : j.pullbackSections N.obj U f =
      (C.equationArrow ≫ e.hom).app (j ⁻¹ᵁ U) (1 : Γ(X,j ⁻¹ᵁ U))) :
    (T.overLine N).p.app U f = (C.sourceArrow j N e).app U
      (T.p.app U (1 : Γ(Y,U))) := by
  apply (ConcreteCategory.bijective_of_isIso ((Thickening.projection j N).hom.app U)).injective
  have l := congrArg (fun m => (m : N.obj ⟶ nativePushPullLine j N.obj).app U f)
    (line_reduction j N T hp)
  have d : T.p.app U (1 : Γ(Y,U)) = (1 : Γ(X,j ⁻¹ᵁ U)) :=
    (congrArg (fun m => (m : line Y ⟶ Thickening.central j).app U
      (1 : Γ(Y,U))) hp).trans (quotient_one j U)
  have t : C.sourceArrow j N e ≫ (Thickening.projection j N).hom =
      (pushforward j).map (C.equationArrow ≫ e.hom) :=
    by rw [Realized.sourceArrow,lift_equation,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  refine l.trans (k.trans ?_)
  have a := congrArg (fun m => (m : Thickening.central j ⟶ nativePushPullLine j N.obj).app U
    (T.p.app U (1 : Γ(Y,U)))) t
  exact (congrArg (((pushforward j).map (C.equationArrow ≫ e.hom)).app U) d).symm.trans a.symm

end
end EPI.Incidence.Coble.TwoWeights.Lift
