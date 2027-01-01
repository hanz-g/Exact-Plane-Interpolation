import BiranIINativeClosedLineDiagramPointwise

/-! Keep the diagram equality transport rigid before introducing any
large closed-subscheme object. This is substituted in the actual closed
component/overlap arrows in the next file. -/
namespace BiranII.NativeClosedLineDiagram
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativePushPullLineRestrictionOfTriangle
    {X Y Z : Scheme.{u}} (g : Y ⟶ X) (f : Z ⟶ Y) (h : Z ⟶ X)
    (e : f ≫ g = h) (M : X.Modules) :
    nativePushPullLine g M ⟶ nativePushPullLine h M := by
  subst h
  exact nativePushPullLineCompositeRestriction g f M

theorem nativePushPullLineRestrictionOfTriangle_unit
    {X Y Z : Scheme.{u}} (g : Y ⟶ X) (f : Z ⟶ Y) (h : Z ⟶ X)
    (e : f ≫ g = h) (M : X.Modules) :
    nativePushPullLineUnit g M ≫ nativePushPullLineRestrictionOfTriangle g f h e M =
      nativePushPullLineUnit h M := by
  subst h
  exact nativePushPullLineCompositeRestriction_unit g f M

end
end BiranII.NativeClosedLineDiagram
