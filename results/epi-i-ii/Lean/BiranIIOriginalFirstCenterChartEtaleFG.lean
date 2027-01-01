import BiranIIOriginalFirstCenterChartRees
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Polynomial.Basic

/-! Finite generation for the original first affine center ideal on the
same étale coordinate chart, not a new marking hypothesis. -/
namespace BiranII.OriginalFirstCenterChartEtaleFG
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalSurfaceAffineParameterOpen
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k))
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (BiranII.OriginalSurfaceAffineZeroMark.originalParameterProjection k)).IdealSheafData)

omit [IsOpenImmersion v] in
theorem actual_original_first_chart_center_fg_of_etale_coordinates
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hEtale : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))) :
    (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)).FG := by
  let B := MvPolynomial (Fin 2) k
  let d : CommRingCat.of B ⟶ CommRingCat.of A := CommRingCat.ofHom coord.toRingHom
  let _ : Etale (Spec.map d) := hEtale
  have hL : LocallyOfFiniteType (Spec.map d) := inferInstance
  have hFT : coord.toRingHom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := d)).mp hL
  let _ : Algebra B A := coord.toRingHom.toAlgebra
  let _ : Algebra.FiniteType B A := hFT
  let _ : IsNoetherianRing B := inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin 2) k))
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing B A
  let _ : IsNoetherianRing (Polynomial A) := Polynomial.isNoetherianRing
  exact IsNoetherian.noetherian _

end
end BiranII.OriginalFirstCenterChartEtaleFG
