import EPI.ProjCoefficient
import EPI.ActualExtension

/-! The global coefficient in the actual model is induced from the
structural morphism. The same statement holds for every extended ideal. -/
namespace EPI.ChartExtension
open BiranII AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {A : Type u} [CommRing A] (I J : Ideal A)

theorem coefficient_spec :
    coefficient I =
      (reesProjToBaseSpec I).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom :=
  proj_coefficient (ReesG I) (reesAlgebra.gradeZeroEquiv I).toRingHom

theorem weighted_spec :
    weighted I J = (Scheme.IdealSheafData.ofIdealTop
      (J.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)).comap (reesProjToBaseSpec I) :=
  proj_weighted (ReesG I) (reesAlgebra.gradeZeroEquiv I).toRingHom J

end
end EPI.ChartExtension
