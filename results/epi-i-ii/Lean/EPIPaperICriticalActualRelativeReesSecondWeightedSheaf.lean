import EPIPaperICriticalActualRelativeReesSecondAmbientPolynomial
import EPIPaperICriticalActualRelativeReesSecondCutWeightedIdeal
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! The weighted ideal sheaf on the physical affine relative Rees second
fiber. The restriction in this file is along the actual marked open arrow
Spec(CutSecond) → OriginalReesSecond, retaining its canonical inclusion. -/
namespace EPIPaperI.CriticalActualRelativeReesSecondWeightedSheaf
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualMarkedCutSecondOrder EPIPaperI.CriticalActualRelativeReesSecondOpenChart
open EPIPaperI.CriticalActualRelativeReesSecondAmbientPolynomial
open EPIPaperI.CriticalActualRelativeReesSecondCutWeightedIdeal
open scoped AlgebraicGeometry BigOperators

noncomputable section
universe u
variable {k : Type u} [Field k]

def originalSecondWeightedSheaf (p : Marks k) (n : Fin 10 → ℕ) :
    (OriginalReesSecond p).IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop
    ((∏ j : Fin 10, (mark p j) ^ n j).map
      (Scheme.ΓSpecIso (CommRingCat.of (Plane k))).inv.hom)).comap
        (originalReesSecondToPlane p)

theorem actual_second_cut_weighted_sheaf_eq
    (p : Marks k) (i : Fin 10) (a : Fin 2) (n : Fin 10 → ℕ) :
    (originalSecondWeightedSheaf p n).comap (originalCutSecondOpenMap p i a) =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {((Ideal.Quotient.mk (cutSecondIdeal p i a))
            (cutCoeff p i a (axis p i a))) ^ n i}).map
          (Scheme.ΓSpecIso (CommRingCat.of (CutSecond p i a))).inv.hom) := by
  unfold originalSecondWeightedSheaf
  rw [← Scheme.IdealSheafData.comap_comp, originalSecondCut_projection_literally,
    Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
  exact congrArg (fun J : Ideal (CutSecond p i a) =>
    Scheme.IdealSheafData.ofIdealTop
      (J.map (Scheme.ΓSpecIso (CommRingCat.of (CutSecond p i a))).inv.hom))
    (actual_second_cut_weighted_product_principal p i a n)

theorem actual_second_cut_weighted_inclusion_range
    (p : Marks k) (i : Fin 10) (a : Fin 2) (n : Fin 10 → ℕ) :
    Set.range (Scheme.Modules.Hom.app
      ((originalSecondWeightedSheaf p n).comap (originalCutSecondOpenMap p i a)).sheafι ⊤) =
      ((((Ideal.span {((Ideal.Quotient.mk (cutSecondIdeal p i a))
          (cutCoeff p i a (axis p i a))) ^ n i}).map
        (Scheme.ΓSpecIso (CommRingCat.of (CutSecond p i a))).inv.hom) :
          Set Γ(Spec (CommRingCat.of (CutSecond p i a)), ⊤))) := by
  rw [Scheme.IdealSheafData.range_sheafι_app, actual_second_cut_weighted_sheaf_eq]
  exact congrArg (fun I : Ideal Γ(Spec (CommRingCat.of (CutSecond p i a)), ⊤) =>
    (I : Set Γ(Spec (CommRingCat.of (CutSecond p i a)), ⊤)))
    (Scheme.IdealSheafData.sections_ofIdealTop_top _)

end
end EPIPaperI.CriticalActualRelativeReesSecondWeightedSheaf
