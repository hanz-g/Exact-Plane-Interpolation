import BiranIIOriginalNativeRelativeMarkedSchemeSquare

/-! Actual native relative marked lift from the isolated strict scheme square. -/
namespace BiranII.OriginalPrunedTauNativeRelativeMarkedLift
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open BiranII.OriginalNativePrunedMarkedLift BiranII.OriginalNativePrunedTauRatioCartesian
open BiranII.OriginalNativeRelativeMarkedFixedArrows
set_option autoImplicit false
noncomputable section
universe u
open BiranII.OriginalNativeRelativeMarkedSchemeSquare

/-- The original native marked point in the actual ratio pullback. -/
def originalPrunedTauNativeRelativeMarkedLift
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
    Spec (CommRingCat.of R) ⟶
    pullback (originalNativePrunedTauRatioArrow J d coord ha)
      (originalNativeRelativeRatioBaseArrow (k := k) t) :=
  pullback.lift (originalNativePrunedMarkedSpecArrow J g hJ hreg d hu)
    (originalNativeRelativeMarkedSlopeSpec axes)
    (actual_original_native_pruned_marked_scheme_square J g hJ hreg d hu coord ha t axes hParam hAxes)

theorem actual_original_pruned_tau_native_relative_marked_lift_projections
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
    let a := originalNativePrunedTauRatioArrow J d coord ha
    let b := originalNativeRelativeRatioBaseArrow (k := k) t
    let s := originalPrunedTauNativeRelativeMarkedLift J g hJ hreg d hu coord ha t axes hParam hAxes
    (s ≫ pullback.fst a b = originalNativePrunedMarkedSpecArrow J g hJ hreg d hu) ∧
      (s ≫ pullback.snd a b = originalNativeRelativeMarkedSlopeSpec axes) :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

end
end BiranII.OriginalPrunedTauNativeRelativeMarkedLift
