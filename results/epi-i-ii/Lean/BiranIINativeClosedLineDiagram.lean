import BiranIINativeClosedLineTriangle
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! True original inclusion arrows and unit on the closed component
and its overlap; rigid native triangle comparison is imported. -/
namespace BiranII.NativeClosedLineDiagram
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def actualClosedLineRestriction {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I ≤ J) (M : X.Modules) :
    nativePushPullLine I.subschemeι M ⟶ nativePushPullLine J.subschemeι M :=
  nativePushPullLineRestrictionOfTriangle I.subschemeι (Scheme.IdealSheafData.inclusion h) J.subschemeι
    (Scheme.IdealSheafData.inclusion_subschemeι h) M

theorem actualClosedLineRestriction_unit {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I ≤ J) (M : X.Modules) :
    nativePushPullLineUnit I.subschemeι M ≫ actualClosedLineRestriction h M =
      nativePushPullLineUnit J.subschemeι M :=
  nativePushPullLineRestrictionOfTriangle_unit I.subschemeι (Scheme.IdealSheafData.inclusion h)
    J.subschemeι (Scheme.IdealSheafData.inclusion_subschemeι h) M

end
end BiranII.NativeClosedLineDiagram
