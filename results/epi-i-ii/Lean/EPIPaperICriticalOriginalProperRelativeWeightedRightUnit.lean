import EPIPaperICriticalProperRelativeGlue

/-! On the actual right arm, every weight (including zero) restricts to
the unit ideal. Uses the exact original complement, not an assumed
off-centre open or a support equality for nonunit ideals. -/
namespace EPIPaperI.CriticalOriginalProperRelativeWeightedRightUnit
open AlgebraicGeometry CategoryTheory TopologicalSpace
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProperRelativeProjectiveMarks
open EPIPaperI.CriticalProperRelativeWeightedPullback
open EPIPaperI.CriticalProperRelativeTwoOpenOverlap
open EPIPaperI.CriticalProperRelativeBaseCover
open EPIPaperI.CriticalProperRelativeGlue
open scoped AlgebraicGeometry BigOperators

set_option autoImplicit false
universe u
variable {k : Type u} [Field k]

theorem original_projective_weighted_support_le_total (p : Marks k) (n : Fin 10 → ℕ) :
    (originalProjectiveWeightedBase p n).support ≤ (originalProjectiveCenter p).support := by
  classical
  have hpow (i : Fin 10) :
      ((originalProjectiveMark p i).ker ^ n i).support ≤
        (originalProjectiveMark p i).ker.support := by
    by_cases h : n i = 0
    · simp [h]
    · rw [Scheme.IdealSheafData.support_pow _ _ h]
  have hprod (s : Finset (Fin 10)) :
      (∏ i ∈ s, (originalProjectiveMark p i).ker ^ n i).support ≤
        (∏ i ∈ s, (originalProjectiveMark p i).ker).support := by
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | insert i s hi hs =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        Scheme.IdealSheafData.support_mul, Scheme.IdealSheafData.support_mul]
      exact sup_le_sup (hpow i) hs
  simpa only [originalProjectiveCenter, originalProjectiveWeightedBase, pow_one] using
    (hprod Finset.univ)

theorem original_proper_relative_weighted_ideal_on_actual_right_eq_top
    (p : Marks k) (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    ((originalProjectiveWeightedBase p n).comap
      (originalRelativeTwoOpenProjection p hp)).comap (originalRelativeTwoOpenRight p hp) = ⊤ := by
  rw [← Scheme.IdealSheafData.comap_comp, originalRelativeTwoOpen_right_over_plane]
  apply (Scheme.IdealSheafData.support_eq_bot_iff
    ((originalProjectiveWeightedBase p n).comap (properBaseRight p))).mp
  rw [Scheme.IdealSheafData.support_comap]
  apply bot_unique
  intro x hx
  change properBaseRight p x ∈ (originalProjectiveWeightedBase p n).support at hx
  have hxv : ¬ properBaseRight p x ∈ (originalProjectiveCenter p).support := x.property
  exact (hxv (original_projective_weighted_support_le_total p n hx)).elim

end EPIPaperI.CriticalOriginalProperRelativeWeightedRightUnit
