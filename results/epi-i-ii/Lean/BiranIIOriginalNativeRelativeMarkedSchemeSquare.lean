import BiranIIOriginalNativeRelativeMarkedFixedArrows
import BiranIIOriginalNativePrunedMarkedRatioComposite
import BiranIIOriginalNativePrunedTauRatioCartesian

/-! The genuine marked scheme equality needed for the fixed native pullback. -/
namespace BiranII.OriginalNativeRelativeMarkedSchemeSquare
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open BiranII.OriginalNativePrunedMarkedLift BiranII.OriginalNativePrunedTauRatioCartesian
open BiranII.OriginalNativeRelativeMarkedFixedArrows
set_option autoImplicit false
noncomputable section
universe u
open BiranII.OriginalNativePrunedMarkedRatioComposite

theorem actual_original_native_pruned_marked_scheme_square
    {k A R : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
    (J : Ideal (Polynomial A)) (g : Polynomial A →+* R)
    (hJ : J.map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) (d : A)
    (hu : IsUnit (g (Polynomial.C d)))
    (coord : AxisPolynomial k →ₐ[k] A)
    (ha : ∀ i : Fin 2, Polynomial.C (coord (MvPolynomial.X i)) ∈ J)
    (t : R) (axes : Fin 2 → R)
    (hParam : g.comp (Polynomial.mapRingHom (algebraMap k A)) =
      Polynomial.eval₂RingHom (algebraMap k R) t)
    (hAxes : ∀ i, g (Polynomial.C (coord (MvPolynomial.X i))) =
      g Polynomial.X * axes i) :
    originalNativePrunedMarkedSpecArrow J g hJ hreg d hu ≫
        originalNativePrunedTauRatioArrow J d coord ha =
      originalNativeRelativeMarkedSlopeSpec axes ≫ originalNativeRelativeRatioBaseArrow (k := k) t := by
  let N : CommRingCat.{u} := CommRingCat.of (NativeMarkPruned J d)
  let Q : CommRingCat.{u} := CommRingCat.of (RelativeRatios k)
  let P : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
  let S : CommRingCat.{u} := CommRingCat.of R
  let r₁ : Q →+* N := nativeTensorRatioCoeff J d coord ha
  let r₂ : Q →+* P :=
    MvPolynomial.map (σ := Fin 2) (Polynomial.eval₂RingHom (algebraMap k R) t)
  let m₁ : N →+* S := nativePrunedMarkedLift J g hJ hreg d hu
  let m₂ : P →+* S := MvPolynomial.eval axes
  have hring : m₁.comp r₁ = m₂.comp r₂ :=
    actual_original_native_pruned_mark_ratio_composite J g hJ hreg d hu coord ha t axes hParam hAxes
  let a : Q ⟶ N := ConcreteCategory.ofHom (C := CommRingCat) (X := Q) (Y := N) r₁
  let b : Q ⟶ P := ConcreteCategory.ofHom (C := CommRingCat) (X := Q) (Y := P) r₂
  let m : N ⟶ S := ConcreteCategory.ofHom (C := CommRingCat) (X := N) (Y := S) m₁
  let f : P ⟶ S := ConcreteCategory.ofHom (C := CommRingCat) (X := P) (Y := S) m₂
  have hc : a ≫ m = b ≫ f := CommRingCat.hom_ext hring
  have hSpec : Spec.map m ≫ Spec.map a = Spec.map f ≫ Spec.map b :=
    (Spec.map_comp a m).symm.trans ((congrArg Spec.map hc).trans (Spec.map_comp b f))
  exact hSpec

end
end BiranII.OriginalNativeRelativeMarkedSchemeSquare
