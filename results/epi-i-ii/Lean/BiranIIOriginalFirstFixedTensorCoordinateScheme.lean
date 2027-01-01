import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Fixed-schema ring-to-scheme transport for the actual first family:
the non-dependent helper retains both lower arrows and the prescribed
coordinate isomorphism, with separate Cartesian and étaleness facts. -/
namespace BiranII.OriginalFirstFixedTensorCoordinateScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u

private theorem original_chart_tensor_spec_cartesian
    {P S B H : Type u} [CommRing P] [CommRing S] [CommRing B] [CommRing H]
    [Algebra P S] [Algebra P B] [Algebra S H] (e : (S ⊗[P] B) ≃ₐ[S] H) :
    let a : P →+* S := algebraMap P S
    let b : P →+* B := algebraMap P B
    let c : S →+* H := algebraMap S H
    let d : B →+* H := e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
    IsPullback (Spec.map (CommRingCat.ofHom c)) (Spec.map (CommRingCat.ofHom d))
      (Spec.map (CommRingCat.ofHom a)) (Spec.map (CommRingCat.ofHom b)) := by
  intro a b c d
  let E := e.toRingEquiv.toCommRingCatIso
  let L : S →+* S ⊗[P] B := Algebra.TensorProduct.includeLeftRingHom
  let R : B →+* S ⊗[P] B := Algebra.TensorProduct.includeRight.toRingHom
  have hL : CommRingCat.ofHom L ≫ E.hom = (𝟙 _) ≫ CommRingCat.ofHom c := by
    rw [Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (e.toAlgHom) (algebraMap S (S ⊗[P] B) x) = algebraMap S H x
    exact AlgHom.commutes e.toAlgHom x
  have hR : CommRingCat.ofHom R ≫ E.hom = (𝟙 _) ≫ CommRingCat.ofHom d := by
    rw [Category.id_comp]
    rfl
  have hC : IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom b)
      (CommRingCat.ofHom c) (CommRingCat.ofHom d) :=
    (CommRingCat.isPushout_tensorProduct P S B).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) E (by simp) (by simp) hL hR
  exact isPullback_SpecMap_of_isPushout _ _ _ _ hC

def fixedTensorCoordinateRingHom
    {P S B H : Type u} [CommRing P] [CommRing S] [CommRing B] [CommRing H]
    [Algebra P S] [Algebra P B] [Algebra S H]
    (e : (S ⊗[P] B) ≃ₐ[S] H) (b : P ≃+* B) : P →+* H :=
  (e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom).comp b.toRingHom

theorem fixed_tensor_coordinate_isPullback
    {P S B H : Type u} [CommRing P] [CommRing S] [CommRing B] [CommRing H]
    [Algebra P S] [Algebra P B] [Algebra S H]
    (e : (S ⊗[P] B) ≃ₐ[S] H) (b : P ≃+* B)
    (sub : P →+* P) (hsub : b.toRingHom.comp sub = algebraMap P B) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap S H)))
      (Spec.map (CommRingCat.ofHom (fixedTensorCoordinateRingHom e b)))
      (Spec.map (CommRingCat.ofHom (algebraMap P S)))
      (Spec.map (CommRingCat.ofHom sub)) := by
  let d : B →+* H := e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  let η := fixedTensorCoordinateRingHom e b
  let c : S →+* H := algebraMap S H
  let f₀ : P →+* S := algebraMap P S
  have H₀ : IsPullback (Spec.map (CommRingCat.ofHom c)) (Spec.map (CommRingCat.ofHom d))
      (Spec.map (CommRingCat.ofHom f₀)) (Spec.map (CommRingCat.ofHom (algebraMap P B))) :=
    original_chart_tensor_spec_cartesian e
  let eB : Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of P) :=
    Scheme.Spec.mapIso b.toCommRingCatIso.op
  have hη : Spec.map (CommRingCat.ofHom d) ≫ eB.hom = Spec.map (CommRingCat.ofHom η) := by
    change Spec.map (CommRingCat.ofHom d) ≫ Spec.map (CommRingCat.ofHom b.toRingHom) = _
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, η, fixedTensorCoordinateRingHom, d]
  have hB : Spec.map (CommRingCat.ofHom (algebraMap P B)) =
      eB.hom ≫ Spec.map (CommRingCat.ofHom sub) := by
    change Spec.map (CommRingCat.ofHom (algebraMap P B)) =
      Spec.map (CommRingCat.ofHom b.toRingHom) ≫ Spec.map (CommRingCat.ofHom sub)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hsub]
  refine H₀.of_iso (Iso.refl _) (Iso.refl _) eB (Iso.refl _) (by simp) ?_ (by simp) ?_
  · simpa only [Iso.refl_hom, Category.id_comp] using hη
  · simpa only [Iso.refl_hom, Category.comp_id] using hB

theorem fixed_tensor_coordinate_isEtale
    {P S B H : Type u} [CommRing P] [CommRing S] [CommRing B] [CommRing H]
    [Algebra P S] [Algebra P B] [Algebra S H]
    (e : (S ⊗[P] B) ≃ₐ[S] H) (b : P ≃+* B)
    (sub : P →+* P) (hsub : b.toRingHom.comp sub = algebraMap P B)
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (algebraMap P S)))) :
    Etale (Spec.map (CommRingCat.ofHom (fixedTensorCoordinateRingHom e b))) :=
  MorphismProperty.of_isPullback (P := @Etale) (fixed_tensor_coordinate_isPullback e b sub hsub) hEtale

end
end BiranII.OriginalFirstFixedTensorCoordinateScheme
