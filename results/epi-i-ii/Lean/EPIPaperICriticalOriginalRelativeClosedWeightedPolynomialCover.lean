import EPIPaperICriticalOriginalRelativeThickPolynomialOverlap

/-! The twenty original thick polynomial maps cover the actual weighted
closed scheme. The true off-center arm contributes no points, because the
restricted weighted ideal itself is the unit ideal, including zero weights. -/
namespace EPIPaperI.CriticalOriginalRelativeClosedWeightedPolynomialCover
open AlgebraicGeometry CategoryTheory TopologicalSpace
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeMarkedCutsAndRightCover
open EPIPaperI.CriticalOriginalProperRelativeWeightedLeftHandoff
open EPIPaperI.CriticalOriginalProperRelativeWeightedRightUnit
open EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open EPIPaperI.CriticalOriginalRelativeActualClosedCutOverlap
open EPIPaperI.CriticalOriginalRelativeThickPolynomialOverlap
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem original_weighted_closed_covered_by_polynomial_cuts (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    (y : (originalProperRelativeWeighted p hp n).subscheme) :
    ∃ (i : Fin 10) (a : Fin 2) (z : Spec (originalThickCutPolynomialRing k (n i))),
      originalClosedCutPolynomialArrow p hp n i a z = y := by
  let J := originalProperRelativeWeighted p hp n
  let R := originalRelativeTwoOpenRight p hp
  have hy : J.subschemeι y ∈ (J.support : Set (originalRelativeTwoOpenGlued p hp)) := by
    rw [← J.range_subschemeι]
    exact ⟨y, rfl⟩
  rcases original_proper_relative_marked_cuts_or_right_cover p hp (J.subschemeι y) with
    ⟨i, a, z, hz⟩ | ⟨z, hz⟩
  · refine ⟨i, a, ?_⟩
    change y ∈ (originalClosedCutPolynomialArrow p hp n i a).opensRange
    rw [original_closed_polynomial_cut_opensRange, original_closed_cut_opensRange]
    exact ⟨z, hz⟩
  · have hz' : z ∈ (J.comap R).support.carrier := by
      rw [Scheme.IdealSheafData.support_comap]
      change R z ∈ (J.support : Set (originalRelativeTwoOpenGlued p hp))
      exact hz.symm ▸ hy
    have htop : J.comap R = ⊤ := original_proper_relative_weighted_ideal_on_actual_right_eq_top p hp n
    rw [htop, Scheme.IdealSheafData.support_top] at hz'
    exact False.elim hz'

theorem original_weighted_closed_polynomial_cut_cover_eq_top (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    (⨆ (i : Fin 10) (a : Fin 2), (originalClosedCutPolynomialArrow p hp n i a).opensRange) =
      (⊤ : (originalProperRelativeWeighted p hp n).subscheme.Opens) := by
  apply top_unique
  intro y _
  obtain ⟨i, a, z, hz⟩ := original_weighted_closed_covered_by_polynomial_cuts p hp n y
  let W := (originalClosedCutPolynomialArrow p hp n i a).opensRange
  let U := ⨆ (j : Fin 10) (b : Fin 2), (originalClosedCutPolynomialArrow p hp n j b).opensRange
  have hW : W ≤ U := le_iSup_of_le i (le_iSup (fun b : Fin 2 =>
    (originalClosedCutPolynomialArrow p hp n i b).opensRange) a)
  have hs : W.carrier ⊆ U.carrier := hW
  exact hs ⟨z, hz⟩

end
end EPIPaperI.CriticalOriginalRelativeClosedWeightedPolynomialCover
