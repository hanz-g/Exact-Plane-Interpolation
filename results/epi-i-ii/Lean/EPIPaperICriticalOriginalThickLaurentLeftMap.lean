import EPIPaperICriticalOriginalRelativeThickLaurentAffineReadback

/-! Type the canonical coefficient arrow of the true Laurent chart once in
CommRingCat, so the quotient's and Ore localization's existing semiring
instances are not synthesized from differently unfolded raw aliases. -/
namespace EPIPaperI.CriticalOriginalThickLaurentLeftMap
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open EPIPaperI.CriticalOriginalRelativeActualThickLaurentScheme
open EPIPaperI.CriticalOriginalRelativeThickLaurentAffineReadback
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u

abbrev originalAwayCoefficientMap (R : CommRingCat.{u}) (z : R) :
    R ⟶ CommRingCat.of (Localization.Away z) :=
  CommRingCat.ofHom (algebraMap R (Localization.Away z))

theorem original_away_coefficient_fraction (R : CommRingCat.{u}) (z x : R) :
    (originalAwayCoefficientMap R z).hom x =
      (Localization.mk x (1 : Submonoid.powers z) : Localization.Away z) :=
  (Localization.mk_one_eq_algebraMap x).symm

theorem original_away_coefficient_mul_inverse (R : CommRingCat.{u}) (z : R) :
    (originalAwayCoefficientMap R z).hom z *
      IsLocalization.Away.invSelf (S := Localization.Away z) z = 1 :=
  IsLocalization.Away.mul_invSelf (S := Localization.Away z) z

abbrev originalThickLaurentCoeffMap (k : Type u) [Field k] (m : ℕ) :
    originalThickCutPolynomialRing k m ⟶ originalThickLaurentRing k m :=
  originalAwayCoefficientMap (originalThickCutPolynomialRing k m) (thickRatioClass k m)

theorem original_thick_laurent_left_affine_readback (k : Type u) [Field k] (m : ℕ) :
    originalAffineReadback (originalThickLaurentLeft k m) = originalThickLaurentCoeffMap k m :=
  original_affine_readback_Spec_map (originalThickLaurentCoeffMap k m)

end
end EPIPaperI.CriticalOriginalThickLaurentLeftMap
