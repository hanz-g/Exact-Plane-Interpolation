import EPIPaperICriticalOriginalRelativeActualThickCutQuotient
import EPIPaperICriticalOriginalProperRelativeWeightedRegularOpenAtlas
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The kernel and closed-immersion property of the actual marked affine
quotient arrow, without elaborating the comparison isomorphism. -/
namespace EPIPaperI.CriticalOriginalRelativeThickCutQuotientKernel
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesCutWeightedIdeal
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeMarkedCutsAndRightCover
open EPIPaperI.CriticalOriginalProperRelativeWeightedLeftHandoff
open EPIPaperI.CriticalOriginalRelativeWeightedCutRegularPrincipal
open EPIPaperI.CriticalOriginalRelativeActualThickCutQuotient
open scoped AlgebraicGeometry BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev originalThickCutPullbackIdeal (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    (Spec (CommRingCat.of (Cut p i a))).IdealSheafData :=
  (originalProperRelativeWeighted p hp n).comap (originalProperRelativeMarkedCutMap p hp i a)

abbrev originalThickCutQuotientRing (p : Marks k) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    CommRingCat.{u} :=
  CommRingCat.of (Cut p i a ⧸ originalActualThickCutIdeal p i a n)

abbrev originalThickCutQuotientRingMap (p : Marks k)
    (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    CommRingCat.of (Cut p i a) ⟶ originalThickCutQuotientRing p n i a :=
  CommRingCat.ofHom (Ideal.Quotient.mk (originalActualThickCutIdeal p i a n))

abbrev originalThickCutQuotientSpec (p : Marks k) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :=
  Spec (originalThickCutQuotientRing p n i a)

abbrev originalThickCutQuotientArrow (p : Marks k) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    originalThickCutQuotientSpec p n i a ⟶ Spec (CommRingCat.of (Cut p i a)) :=
  Spec.map (originalThickCutQuotientRingMap p n i a)

private theorem original_thick_cut_pullback_ideal_eq_ofIdealTop (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    originalThickCutPullbackIdeal p hp n i a = Scheme.IdealSheafData.ofIdealTop
      ((originalActualThickCutIdeal p i a n).map
        (Scheme.ΓSpecIso (CommRingCat.of (Cut p i a))).inv.hom) := by
  change (originalProperRelativeWeighted p hp n).comap
    (cutInclusion p i a ≫ originalRelativeTwoOpenLeft p hp) = _
  rw [Scheme.IdealSheafData.comap_comp, original_proper_full_DVR_weighted_actual_left_eq]
  refine (original_full_DVR_weighted_cut_regular_principal p hp i a n).2.trans ?_
  apply congrArg Scheme.IdealSheafData.ofIdealTop
  change Ideal.span _ =
    (((∏ j : Fin 10, (mark p j) ^ n j).map (cutCoeff p i a)).map
      (Scheme.ΓSpecIso (CommRingCat.of (Cut p i a))).inv.hom)
  rw [original_cut_weighted_product_principal, Ideal.map_span, Set.image_singleton]
  rfl

theorem original_thick_cut_quotient_arrow_ker (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    (originalThickCutQuotientArrow p n i a).ker = originalThickCutPullbackIdeal p hp n i a := by
  change (Spec.map (originalThickCutQuotientRingMap p n i a)).ker = _
  rw [Scheme.Hom.ker_Spec_map]
  change Scheme.IdealSheafData.ofIdealTop
    ((RingHom.ker (Ideal.Quotient.mk (originalActualThickCutIdeal p i a n))).map
      (Scheme.ΓSpecIso (CommRingCat.of (Cut p i a))).inv.hom) = _
  rw [Ideal.mk_ker]
  exact (original_thick_cut_pullback_ideal_eq_ofIdealTop p hp n i a).symm

theorem original_thick_cut_quotient_closedImmersion (p : Marks k)
    (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    IsClosedImmersion (originalThickCutQuotientArrow p n i a) :=
  IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of (Cut p i a))
    (originalActualThickCutIdeal p i a n)

end
end EPIPaperI.CriticalOriginalRelativeThickCutQuotientKernel
