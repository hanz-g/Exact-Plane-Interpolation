import BiranIIOriginalFirstFixedTensorCoordinateScheme

/-! Rigid typed packaging for separately validated ring-to-scheme
proofs, so clients do not elaborate the entire category-theoretic
pullback while naming the dependent chart algebra. -/
namespace BiranII.OriginalFirstFixedTensorCoordinateBundle
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstFixedTensorCoordinateScheme
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u

structure FixedTensorCoordinateChart
    {P S H : Type u} [CommRing P] [CommRing S] [CommRing H]
    (F : P →+* S) (c : S →+* H) (sub : P →+* P) where
  η : P →+* H
  cartesian :
    IsPullback (Spec.map (CommRingCat.ofHom c)) (Spec.map (CommRingCat.ofHom η))
      (Spec.map (CommRingCat.ofHom F)) (Spec.map (CommRingCat.ofHom sub))
  étale : Etale (Spec.map (CommRingCat.ofHom η))

def fixedTensorCoordinateChartOfEquiv
    {P S B H : Type u} [CommRing P] [CommRing S] [CommRing B] [CommRing H]
    [Algebra P S] [Algebra P B] [Algebra S H]
    (e : (S ⊗[P] B) ≃ₐ[S] H) (b : P ≃+* B)
    (sub : P →+* P) (hsub : b.toRingHom.comp sub = algebraMap P B)
    (hE : (algebraMap P S).Etale) :
    FixedTensorCoordinateChart (algebraMap P S) (algebraMap S H) sub :=
  { η := fixedTensorCoordinateRingHom e b
    cartesian := fixed_tensor_coordinate_isPullback e b sub hsub
    étale := fixed_tensor_coordinate_isEtale e b sub hsub
      ((HasRingHomProperty.Spec_iff (P := @Etale)
        (φ := CommRingCat.ofHom (algebraMap P S))).mpr hE) }

end
end BiranII.OriginalFirstFixedTensorCoordinateBundle
