import EPI.SeamPlaneBaseChart
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Coefficient extension is a pullback on each affine space, without a flatness assumption on the base map. -/
namespace EPI.Incidence.Coble.PlaneBase
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.Copies (SpecOf)
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable (σ : R →+* S)
abbrev ofRing : SpecOf S ⟶ SpecOf R := Spec.map (CommRingCat.ofHom σ)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem poly_pullback (n : ℕ) :
    IsPullback (affine σ n) (Copies.projection S (MvPolynomial (Fin n) S))
      (Copies.projection R (MvPolynomial (Fin n) R)) (ofRing σ) := by
  let := σ.toAlgebra
  apply isPullback_SpecMap_of_isPushout
  exact CommRingCat.isPushout_iff_isPushout.mpr
    (inferInstanceAs (Algebra.IsPushout R (MvPolynomial (Fin n) R) S (MvPolynomial (Fin n) S)))

theorem local_square (i : Fin (n+1)) :
    IsPullback (affine σ n) (inclusion S i ≫ ground S n)
      (inclusion R i ≫ ground R n) (ofRing σ) := by
  rw [inclusion_base,inclusion_base]
  exact poly_pullback σ n

end
end EPI.Incidence.Coble.PlaneBase
