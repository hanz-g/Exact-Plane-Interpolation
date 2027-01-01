import EPIPaperICriticalOriginalRelativeThickCutQuotientKernel

/-! The affine power-quotient coordinates on the original marked scheme
cut. All arrows are typed between their actual bundled affine rings. -/
namespace EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalOriginalRelativeActualThickCutQuotient
open EPIPaperI.CriticalActualRelativeSeparatorWeightedContraction
open EPIPaperI.CriticalOriginalRelativeThickCutQuotientKernel
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

private def weightedCutImageIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] (J : Y.IdealSheafData) (h : f.ker = J) :
    X ≅ J.subscheme := by
  subst J
  exact asIso f.toImage

private theorem weightedCutImageIso_over {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] (J : Y.IdealSheafData) (h : f.ker = J) :
    (weightedCutImageIso f J h).hom ≫ J.subschemeι = f := by
  subst J
  exact f.toImage_imageι

def actualOriginalThickCutQuotientSchemeIso (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    originalThickCutQuotientSpec p n i a ≅ (originalThickCutPullbackIdeal p hp n i a).subscheme :=
  let _ : IsClosedImmersion (originalThickCutQuotientArrow p n i a) :=
    original_thick_cut_quotient_closedImmersion p n i a
  weightedCutImageIso (originalThickCutQuotientArrow p n i a)
    (originalThickCutPullbackIdeal p hp n i a) (original_thick_cut_quotient_arrow_ker p hp n i a)

theorem actualOriginalThickCutQuotientSchemeIso_over_cut (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    (actualOriginalThickCutQuotientSchemeIso p hp n i a).hom ≫
      (originalThickCutPullbackIdeal p hp n i a).subschemeι =
      originalThickCutQuotientArrow p n i a := by
  let _ : IsClosedImmersion (originalThickCutQuotientArrow p n i a) :=
    original_thick_cut_quotient_closedImmersion p n i a
  exact weightedCutImageIso_over (originalThickCutQuotientArrow p n i a)
    (originalThickCutPullbackIdeal p hp n i a) (original_thick_cut_quotient_arrow_ker p hp n i a)

abbrev originalThickCutPolynomialRing (k : Type u) [Field k] (m : ℕ) : CommRingCat.{u} :=
  CommRingCat.of (Plane k ⧸ (exceptionalModelIdeal k) ^ m)

abbrev originalThickCutCoordinateRingMap (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    originalThickCutQuotientRing p n i a ⟶ originalThickCutPolynomialRing k (n i) :=
  (actualRelativeThickCutToPolynomialQuotient p hp i a n).toCommRingCatIso.hom

def actualOriginalThickCutPolynomialSchemeIso (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    Spec (originalThickCutPolynomialRing k (n i)) ≅
      (originalThickCutPullbackIdeal p hp n i a).subscheme :=
  Scheme.Spec.mapIso (actualRelativeThickCutToPolynomialQuotient p hp i a n).toCommRingCatIso.op ≪≫
    actualOriginalThickCutQuotientSchemeIso p hp n i a

theorem actualOriginalThickCutPolynomialSchemeIso_over_cut (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    (actualOriginalThickCutPolynomialSchemeIso p hp n i a).hom ≫
      (originalThickCutPullbackIdeal p hp n i a).subschemeι =
      Spec.map (originalThickCutQuotientRingMap p n i a ≫ originalThickCutCoordinateRingMap p hp n i a) := by
  let f := originalThickCutQuotientRingMap p n i a
  let g := originalThickCutCoordinateRingMap p hp n i a
  let E := actualOriginalThickCutQuotientSchemeIso p hp n i a
  change (Spec.map g ≫ E.hom) ≫ _ = Spec.map (f ≫ g)
  exact (Category.assoc _ _ _).trans ((congrArg (fun t => Spec.map g ≫ t)
    (actualOriginalThickCutQuotientSchemeIso_over_cut p hp n i a)).trans (Spec.map_comp f g).symm)

end
end EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
