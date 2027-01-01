import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The actual adjunction arrow of every closed component and every
closed intersection, with the literal composition to the original scheme. -/
namespace BiranII.NativeClosedLineDiagram
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

abbrev nativePushPullLine {X Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules) : X.Modules :=
  (pushforward g).obj ((pullback g).obj M)

abbrev nativePushPullLineUnit {X Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules) :
    M ⟶ nativePushPullLine g M :=
  (pullbackPushforwardAdjunction g).unit.app M

def nativePushPullLineCompositeRestriction {X Y Z : Scheme.{u}}
    (g : Y ⟶ X) (f : Z ⟶ Y) (M : X.Modules) :
    nativePushPullLine g M ⟶ nativePushPullLine (f ≫ g) M :=
  (pushforward g).map (nativePushPullLineUnit f ((pullback g).obj M)) ≫
    (pushforwardComp f g).hom.app ((pullback f).obj ((pullback g).obj M)) ≫
      (pushforward (f ≫ g)).map ((pullbackComp f g).hom.app M)

end
end BiranII.NativeClosedLineDiagram
