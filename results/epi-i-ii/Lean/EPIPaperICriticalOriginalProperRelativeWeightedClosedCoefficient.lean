import EPIPaperICriticalOriginalProperRelativeWeightedClosedLeftCartesian
import EPIPaperICriticalOriginalProperRelativeWeightedLeftHandoff

/-! Evaluation of the original full-DVR polynomial on the whole closed
weighted subscheme of the genuine proper family. This zero test is
exactly membership in the original marked fat-point product, using
the already constructed left Cartesian arm and the exact coefficient. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.CriticalOriginalProperRelativeWeightedClosedCoefficient
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeAffineReesGlobalSections
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedLeftHandoff
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedLeftCartesian

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem original_full_DVR_weighted_closed_left_polynomial_zero_iff (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (F : Plane k) :
    (original_actual_weighted_closed_to_left p hp n).appTop (actualTopCoeff p F) = 0 ↔
      F ∈ ∏ j : Fin 10, (mark p j) ^ n j := by
  let J := actualWeightedOnProperRelative p hp n
  let j := originalRelativeTwoOpenLeft p hp
  let g := original_actual_weighted_closed_to_left p hp n
  let e := original_actual_weighted_left_closed_iso p hp n
  let t := actualTopCoeff p F
  let _ : IsIso e.hom := Iso.isIso_hom e
  let _ : IsIso e.hom.appTop := by
    change IsIso (Scheme.Γ.map e.hom.op)
    exact Functor.map_isIso Scheme.Γ _
  have h : g.appTop ≫ e.hom.appTop = (J.comap j).subschemeι.appTop := by
    rw [← Scheme.Hom.comp_appTop, original_actual_weighted_left_closed_iso_hom_comp p hp n]
  have he : e.hom.appTop (g.appTop t) = (J.comap j).subschemeι.appTop t :=
    ConcreteCategory.congr_hom h t
  have hzero : g.appTop t = 0 ↔ t ∈ (J.comap j).sections ⊤ := by
    change g.appTop t = 0 ↔ (J.comap j).subschemeι.appTop t = 0
    rw [← he]
    exact ⟨fun hg => (congrArg e.hom.appTop.hom hg).trans (map_zero e.hom.appTop.hom),
      fun hz => (ConcreteCategory.bijective_of_isIso e.hom.appTop).injective
        (hz.trans (map_zero e.hom.appTop.hom).symm)⟩
  exact hzero.trans (original_proper_full_DVR_weighted_actual_left_coeff p hp n F)

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedClosedCoefficient
