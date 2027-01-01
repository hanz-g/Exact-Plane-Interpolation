import EPIActualAffineOpenPullbackCoordinateMap

/-! Coordinate data applied to a fixed original ambient element.
All three readbacks are literal, keeping the dependent native rings
opaque to later scalar computations. -/
noncomputable section
namespace EPI.ActualAffineOpenPullbackCoefficient
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {A B : CommRingCat.{u}} {W X : Scheme.{u}}
variable (j : Spec A ⟶ X) [IsOpenImmersion j] (w : Spec B ⟶ W) (f : W ⟶ X) (k : A ⟶ B)

structure ActualAffineOpenPullbackElementData
    (D : ActualAffineOpenPullbackCoordinateData j w f k) (b : A) where
  ambient : Γ(j.opensRange.toScheme,⊤)
  closed : Γ((f ⁻¹ᵁ j.opensRange).toScheme,⊤)
  ambient_eq : ambient = ambientTopCoefficient j b
  closed_eq : closed = (morphismRestrict f j.opensRange).appTop ambient
  read_eq : D.read j w f k closed = k b

def actualAffineOpenPullbackElementData_of_triangle
    (D : ActualAffineOpenPullbackCoordinateData j w f k)
    (h : ambientTopCoefficient j ≫ (morphismRestrict f j.opensRange).appTop ≫ D.read j w f k = k)
    (b : A) : ActualAffineOpenPullbackElementData j w f k D b :=
  ⟨ambientTopCoefficient j b,(morphismRestrict f j.opensRange).appTop (ambientTopCoefficient j b),
    rfl,rfl,ConcreteCategory.congr_hom h b⟩

end EPI.ActualAffineOpenPullbackCoefficient
