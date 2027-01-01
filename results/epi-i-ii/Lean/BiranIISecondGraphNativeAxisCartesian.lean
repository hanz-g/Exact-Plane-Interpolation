import BiranIISecondGraphNativeAxisTensor

namespace BiranII.SecondGraphNativeAxisTensor
open AlgebraicGeometry CategoryTheory HomogeneousLocalization reesAlgebra
open BiranII.OriginalFirstFixedTensorCoordinateScheme
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

private abbrev specArrow {U W : Type u} [CommRing U] [CommRing W]
    (f : U →+* W) : Spec (CommRingCat.of W) ⟶ Spec (CommRingCat.of U) :=
  Spec.map (CommRingCat.ofHom f)

variable {K S : Type u} [CommRing K] [CommRing S] [Algebra (Plane K) S]

def nativeAxisSpecCoeff (J : Ideal S) (p : Fin 2)
    (hp : algebraMap (Plane K) S (Xaxis K p) ∈ J) :
    Spec (CommRingCat.of (Away (grade J) (monomialDegreeOne hp))) ⟶
      Spec (CommRingCat.of S) :=
  specArrow (nativeAxisCoeff J p hp)

variable [Module.Flat (Plane K) S]

def nativeAxisSpecComparison (J : Ideal S) (p : Fin 2)
    (hJ : (center K).map (algebraMap (Plane K) S) = J)
    (hp : algebraMap (Plane K) S (Xaxis K p) ∈ J) :
    Spec (CommRingCat.of (Away (grade J) (monomialDegreeOne hp))) ⟶
      Spec (CommRingCat.of (Plane K)) :=
  specArrow (nativeAxisTensorRingHom J p hJ hp)

theorem native_axis_tensor_spec_cartesian (J : Ideal S) (p : Fin 2)
    (hJ : (center K).map (algebraMap (Plane K) S) = J)
    (hp : algebraMap (Plane K) S (Xaxis K p) ∈ J) :
    IsPullback (nativeAxisSpecCoeff J p hp) (nativeAxisSpecComparison J p hJ hp)
      (specArrow (algebraMap (Plane K) S)) (specArrow (polynomialAxisSubstitution K p)) := by
  let P : Type u := Plane K
  let B : Type u := modelChart K p
  let H : Type u := Away (grade J) (monomialDegreeOne hp)
  let E : (S ⊗[P] B) ≃ₐ[S] H := nativeAxisTensorIso J p hJ hp
  let e : P ≃+* B := polynomialAxisModelEquiv K p
  let sub : P →+* P := polynomialAxisSubstitution K p
  have he : e.toRingHom.comp sub = algebraMap P B := polynomial_axis_model_structure K p
  have H₀ := fixed_tensor_coordinate_isPullback (P := P) (S := S) (B := B) (H := H) E e sub he
  refine H₀.of_iso
    (fst' := nativeAxisSpecCoeff J p hp)
    (snd' := nativeAxisSpecComparison J p hJ hp)
    (f' := specArrow (algebraMap (Plane K) S))
    (g' := specArrow (polynomialAxisSubstitution K p))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

end
end BiranII.SecondGraphNativeAxisTensor
