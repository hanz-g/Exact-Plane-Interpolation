import EPI.SeamProperActual

/-! Polynomial projective space is smooth of the expected relative dimension over the base ring. -/
namespace EPI.Incidence.Coble.ProperBridge
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
open EPI.Incidence.Coble.Copies
variable (R : Type u) [CommRing R] (n : ℕ)

set_option backward.isDefEq.respectTransparency false in
theorem smooth_chart :
    SmoothOfRelativeDimension n (Copies.projection R (MvPolynomial (Fin n) R)) := by
  rw [Copies.projection,HasRingHomProperty.Spec_iff (P:=@SmoothOfRelativeDimension n)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom,RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem smooth_space : SmoothOfRelativeDimension n (ProjCoordinates.ground R n) := by
  apply IsZariskiLocalAtSource.of_openCover (P:=@SmoothOfRelativeDimension n)
    (ProjCoordinates.cover R n)
  intro i
  change SmoothOfRelativeDimension n (ProjCoordinates.inclusion R i ≫ ProjCoordinates.ground R n)
  rw [ProjCoordinates.inclusion_base]
  exact smooth_chart R n

theorem smooth_line (K : Type u) [Field K] :
    SmoothOfRelativeDimension 1 (LineScheme.base K) := by
  rw [← ProjCoordinates.canonical_ground]
  have := smooth_space K 1
  exact inferInstanceAs (SmoothOfRelativeDimension (0+1)
    (ProjCoordinates.canonical K ≫ ProjCoordinates.ground K 1))

end
end EPI.Incidence.Coble.ProperBridge
