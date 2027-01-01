import BiranIIOriginalSurfaceAffineParameterOpen
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The given original étale surface coordinates together with the original
parameter, on precisely the coordinate ring A[τ] of the first chart. -/
namespace BiranII.OriginalFirstPrebaseCoordinateCoeff
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineParameterOpen
set_option autoImplicit false
noncomputable section
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

def originalFirstPrebaseCoordinateCoeff (coord : MvPolynomial (Fin 2) k →ₐ[k] A) :
    MvPolynomial (Option (Fin 2)) k →+* Polynomial A :=
  (Polynomial.mapRingHom (AlgHom.toRingHom coord)).comp
    (MvPolynomial.optionEquivLeft k (Fin 2)).toRingHom

theorem actual_original_first_prebase_coordinate_parameter
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A) :
    originalFirstPrebaseCoordinateCoeff coord (MvPolynomial.X none) = Polynomial.X := by
  change Polynomial.map (AlgHom.toRingHom coord)
    (MvPolynomial.optionEquivLeft k (Fin 2) (MvPolynomial.X none)) = Polynomial.X
  rw [MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X]

theorem actual_original_first_prebase_coordinate_axis
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A) (i : Fin 2) :
    originalFirstPrebaseCoordinateCoeff coord (MvPolynomial.X (some i)) =
      Polynomial.C (coord (MvPolynomial.X i)) := by
  change Polynomial.map (AlgHom.toRingHom coord)
    (MvPolynomial.optionEquivLeft k (Fin 2) (MvPolynomial.X (some i))) =
    Polynomial.C (coord (MvPolynomial.X i))
  rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C]
  rfl

theorem actual_original_first_prebase_coordinate_etale
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hE : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
    (originalFirstPrebaseCoordinateCoeff coord).Etale := by
  let P := MvPolynomial (Fin 2) k
  let Q := MvPolynomial (Option (Fin 2)) k
  let f : P →+* A := AlgHom.toRingHom coord
  let p : P →+* Polynomial P := Polynomial.C
  let a : A →+* Polynomial A := Polynomial.C
  let F : Polynomial P →+* Polynomial A := Polynomial.mapRingHom f
  let eqv : Q ≃+* Polynomial P := (MvPolynomial.optionEquivLeft k (Fin 2)).toRingEquiv
  have H : IsPullback (Spec.map (CommRingCat.ofHom a)) (Spec.map (CommRingCat.ofHom F))
      (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom p)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (polynomial_parameter_ring_pushout f)
  have hFS : Etale (Spec.map (CommRingCat.ofHom F)) :=
    MorphismProperty.of_isPullback (P := @Etale) H hE
  have hF : F.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom F)).mp hFS
  have hq : eqv.toRingHom.Etale := RingHom.Etale.of_bijective eqv.bijective
  exact RingHom.Etale.stableUnderComposition eqv.toRingHom F hq hF

end
end BiranII.OriginalFirstPrebaseCoordinateCoeff
