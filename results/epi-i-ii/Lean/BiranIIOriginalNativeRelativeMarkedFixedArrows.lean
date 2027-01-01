import BiranIIOriginalNativePrunedMarkedLift
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Individually typed concrete arrows in the actual marked ratio pullback. -/
namespace BiranII.OriginalNativeRelativeMarkedFixedArrows
open AlgebraicGeometry CategoryTheory
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativePrunedMarkedLift
set_option autoImplicit false
noncomputable section
universe u

/-- The coefficient base change in the actual native relative ratio chart. -/
def originalNativeRelativeRatioBaseArrow
    {k R : Type u} [Field k] [CommRing R] [Algebra k R] (t : R) :
    Spec (CommRingCat.of (MvPolynomial (Fin 2) R)) ⟶
      Spec (CommRingCat.of (RelativeRatios k)) :=
  let Q : CommRingCat.{u} := CommRingCat.of (RelativeRatios k)
  let P : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
  let f : Q →+* P :=
    MvPolynomial.map (σ := Fin 2) (Polynomial.eval₂RingHom (algebraMap k R) t)
  Spec.map (ConcreteCategory.ofHom (C := CommRingCat) (X := Q) (Y := P) f)

/-- The actual native pruned marked lift, viewed as an affine scheme arrow. -/
def originalNativePrunedMarkedSpecArrow
    {A R : Type u} [CommRing A] [CommRing R]
    (J : Ideal (Polynomial A)) (g : Polynomial A →+* R)
    (hJ : J.map g = Ideal.span ({g Polynomial.X} : Set R))
    (hreg : IsLeftRegular (g Polynomial.X)) (d : A)
    (hu : IsUnit (g (Polynomial.C d))) :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (NativeMarkPruned J d)) :=
  let N : CommRingCat.{u} := CommRingCat.of (NativeMarkPruned J d)
  let S : CommRingCat.{u} := CommRingCat.of R
  let f : N →+* S := nativePrunedMarkedLift J g hJ hreg d hu
  Spec.map (ConcreteCategory.ofHom (C := CommRingCat) (X := N) (Y := S) f)

/-- The actual original ordered slope graph on the relative ratio plane. -/
def originalNativeRelativeMarkedSlopeSpec
    {R : Type u} [CommRing R] (axes : Fin 2 → R) :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 2) R)) :=
  let P : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
  let S : CommRingCat.{u} := CommRingCat.of R
  let f : P →+* S := MvPolynomial.eval axes
  Spec.map (ConcreteCategory.ofHom (C := CommRingCat) (X := P) (Y := S) f)

end
end BiranII.OriginalNativeRelativeMarkedFixedArrows
