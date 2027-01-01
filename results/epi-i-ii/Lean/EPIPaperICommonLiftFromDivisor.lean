import EPIPaperICommonLiftChart
import EPIPaperIMarkedSmoothEndpoint

/-! The abstract comparison comes from the canonical conormal sequence of the divisor inside the first-order family of the surface. -/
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


abbrev Comparison (R : C.rows) :=
  Square (T.overLine N) (C.sourceArrow j N e) (C.through j)
    (conormalBundle C.cartier) (C.fromDirection j T N e hp) T R

theorem from_divisor [IsClosedImmersion j] [IsIntegral X] (hp : T.p = Thickening.quotient j) :
    ∃ R : C.rows, C.cls R = C.velocityClass j T N e ∧
      Nonempty (Comparison C j T N e hp R) := by
  obtain ⟨a,b,z,h,⟨f,x,_,l,q⟩,u⟩ := MarkedSmooth.anchored C j T N e hp
  exact ⟨⟨_,a,b,z,h⟩,u.symm,⟨⟨_,l,q⟩⟩⟩

include T in
theorem zero_on_divisor : (C.through j).appTop ε = 0 := by
  rw [Realized.through,Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply,central_zero j T,map_zero]

end
end EPI.Incidence.Coble.TwoWeights.Lift
