import EPIActualAffineOpenPullbackCoordinateData

/-! A categorical equality isolates the literal coefficient composition
from any specialization to large native Rees objects. -/
noncomputable section
namespace EPI.ActualAffineOpenPullbackCoefficient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPI.ActualOpenRangeCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {A B : CommRingCat.{u}} {W X : Scheme.{u}}
variable (j : Spec A ⟶ X) [IsOpenImmersion j] (w : Spec B ⟶ W) (f : W ⟶ X) (k : A ⟶ B)

def ambientTopCoefficient :
    A ⟶ Γ(j.opensRange.toScheme,⊤) :=
  (actual_open_range_coordinate_iso j).inv ≫ j.opensRange.topIso.inv

theorem ambientTopCoefficient_pullback_read
    (D : ActualAffineOpenPullbackCoordinateData j w f k) :
    ambientTopCoefficient j ≫ (morphismRestrict f j.opensRange).appTop ≫ D.read j w f k = k := by
  ext b
  exact D.coordinate b

theorem ambientTopCoefficient_pullback_read_apply
    (D : ActualAffineOpenPullbackCoordinateData j w f k) (b : A) :
    D.read j w f k ((morphismRestrict f j.opensRange).appTop (ambientTopCoefficient j b)) = k b :=
  ConcreteCategory.congr_hom (ambientTopCoefficient_pullback_read j w f k D) b

end EPI.ActualAffineOpenPullbackCoefficient
