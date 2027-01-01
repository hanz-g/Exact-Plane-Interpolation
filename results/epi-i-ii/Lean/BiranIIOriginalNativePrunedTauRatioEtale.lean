import BiranIIOriginalNativePrunedTauRatioCartesian
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Étaleness of the same pruned native τ-chart ratio map, via the already
proved chart Cartesian square. The original étale chart is not identified with its target. -/
namespace BiranII.OriginalNativePrunedTauRatioEtale
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open BiranII.OriginalNativePrunedTauRatioCartesian
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (d : A) (coord : AxisPolynomial k →ₐ[k] A)
variable [Algebra (AxisPolynomial k) (Localization.Away d)]

theorem actual_original_localized_coordinate_etale
    (hD : algebraMap (AxisPolynomial k) (Localization.Away d) =
      (algebraMap A (Localization.Away d)).comp coord.toRingHom)
    [hCoord : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))] :
    Etale (Spec.map (@CommRingCat.ofHom (AxisPolynomial k) (Localization.Away d) _ _
      (algebraMap (AxisPolynomial k) (Localization.Away d)))) := by
  let C : CommRingCat := CommRingCat.of (AxisPolynomial k)
  let B : CommRingCat := CommRingCat.of A
  let D : CommRingCat := CommRingCat.of (Localization.Away d)
  let l : Spec D ⟶ Spec B := Spec.map (@CommRingCat.ofHom A (Localization.Away d) _ _
    (algebraMap A (Localization.Away d)))
  let c : Spec B ⟶ Spec C := Spec.map (CommRingCat.ofHom coord.toRingHom)
  let a : Spec D ⟶ Spec C :=
    Spec.map (@CommRingCat.ofHom (AxisPolynomial k) (Localization.Away d) _ _
      (algebraMap (AxisPolynomial k) (Localization.Away d)))
  have eq : a = l ≫ c := by
    dsimp only [a, l, c]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : AxisPolynomial k →+* Localization.Away d =>
      Spec.map (@CommRingCat.ofHom (AxisPolynomial k) (Localization.Away d) _ _ f)) hD
  let _ : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of A) d
  let _ : Etale c := hCoord
  change Etale a
  rw [eq]
  infer_instance

variable (J : Ideal (Polynomial A))
variable [Module.Flat (AxisPolynomial k) (Localization.Away d)]

theorem actual_original_native_pruned_tau_ratio_etale
    (hJ : J.map (Polynomial.mapRingHom (algebraMap A (Localization.Away d))) =
      BiranII.OriginalNativeTauTensorEquiv.nativePrunedTauLocalizedCentre (k := k) d)
    (hx : (Polynomial.X : Polynomial A) ∈ J)
    (ha : ∀ a : Fin 2, Polynomial.C (coord (MvPolynomial.X a)) ∈ J)
    (hD : algebraMap (AxisPolynomial k) (Localization.Away d) =
      (algebraMap A (Localization.Away d)).comp coord.toRingHom)
    [hCoord : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))] :
    Etale (originalNativePrunedTauRatioArrow J d coord ha) := by
  let _ : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)) := hCoord
  let he := actual_original_localized_coordinate_etale d coord hD
  let H := actual_native_pruned_tau_ratio_cartesian J d coord
    (hJ := hJ) (hx := hx) (ha := ha) (hD := hD)
  exact MorphismProperty.of_isPullback (P := @Etale) H.flip he

end
end BiranII.OriginalNativePrunedTauRatioEtale
