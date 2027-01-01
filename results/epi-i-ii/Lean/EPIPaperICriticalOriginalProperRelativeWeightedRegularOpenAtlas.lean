import EPIPaperICriticalOriginalProperRelativeMarkedCutsAndRightCover
import EPIPaperICriticalOriginalProperRelativeWeightedRightUnit
import EPIPaperICriticalOriginalProperRelativeWeightedLeftHandoff
import EPIPaperICriticalOriginalRelativeWeightedCutRegularPrincipal

/-! An explicit regular-principal presentation on a genuine open cover of
the actual proper arbitrary-DVR family. It replaces neither the original
weighted ideal nor its named divisor comparison by a support computation. -/
namespace EPIPaperI.CriticalOriginalProperRelativeWeightedRegularOpenAtlas
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalProperRelativeTwoOpenOverlap
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeMarkedCutsAndRightCover
open EPIPaperI.CriticalOriginalProperRelativeWeightedRightUnit
open EPIPaperI.CriticalOriginalProperRelativeWeightedLeftHandoff
open EPIPaperI.CriticalOriginalRelativeWeightedCutRegularPrincipal
open scoped AlgebraicGeometry

set_option autoImplicit false
universe u
variable {k : Type u} [Field k]

theorem original_proper_relative_weighted_ideal_regular_open_atlas (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    (y : originalRelativeTwoOpenGlued p hp) :
    let J := originalProperRelativeWeighted p hp n
    (∃ (i : Fin 10) (a : Fin 2) (z : Spec (CommRingCat.of (Cut p i a))),
      let q := cutCoeff p i a (axis p i a) ^ n i
      originalProperRelativeMarkedCutMap p hp i a z = y ∧ IsRegular q ∧
        J.comap (originalProperRelativeMarkedCutMap p hp i a) =
          Scheme.IdealSheafData.ofIdealTop
            (Ideal.span (Set.singleton (((Scheme.ΓSpecIso (CommRingCat.of (Cut p i a))).inv.hom)
            q)))) ∨
    (∃ v : (originalProjectiveComplement p).toScheme,
      originalRelativeTwoOpenRight p hp v = y ∧ J.comap (originalRelativeTwoOpenRight p hp) = ⊤) := by
  dsimp only
  rcases original_proper_relative_marked_cuts_or_right_cover p hp y with ⟨i,a,z,hz⟩ | ⟨v,hv⟩
  · refine Or.inl ⟨i, a, z, hz, ?_⟩
    change IsRegular (cutCoeff p i a (axis p i a) ^ n i) ∧
      (originalProperRelativeWeighted p hp n).comap
        (cutInclusion p i a ≫ originalRelativeTwoOpenLeft p hp) = _
    rw [Scheme.IdealSheafData.comap_comp, original_proper_full_DVR_weighted_actual_left_eq]
    exact original_full_DVR_weighted_cut_regular_principal p hp i a n
  · exact Or.inr ⟨v, hv, original_proper_relative_weighted_ideal_on_actual_right_eq_top p hp n⟩

end EPIPaperI.CriticalOriginalProperRelativeWeightedRegularOpenAtlas
