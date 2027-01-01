import V04PointJetMarkedProduct
import Mathlib.RingTheory.Localization.Away.Basic

namespace PlanarI.V04.PointJet
open MvPolynomial
open scoped BigOperators
noncomputable section

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

/-- A principal affine open containing the marked point t and no other marked
point: the separator is a product of coordinate differences. -/
theorem markedPointSeparator (a : ι → Fin 2 → F) (ha : Function.Injective a) (t : ι) :
    ∃ g : MvPolynomial (Fin 2) F, g ∉ pointIdeal (a t) ∧
      ∀ q : ι, q ≠ t → g ∈ pointIdeal (a q) := by
  classical
  have H (q : {q : ι // q ≠ t}) : ∃ j : Fin 2, a t j ≠ a q.1 j :=
    Function.ne_iff.mp (ha.ne q.2.symm)
  choose j hj using H
  let f : ι → MvPolynomial (Fin 2) F := fun q =>
    if h : q = t then 1 else pointParameter (a q) (j ⟨q,h⟩)
  refine ⟨∏ q, f q, ?_, ?_⟩
  · change (MvPolynomial.eval (a t)) (∏ q, f q) ≠ 0
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro q _
    by_cases h : q = t
    · simp [f,h]
    · rw [show f q = pointParameter (a q) (j ⟨q,h⟩) by simp [f,h],
        pointParameter,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C]
      exact sub_ne_zero.mpr (hj ⟨q,h⟩)
  · intro q h
    apply (pointIdeal (a q)).mem_of_dvd (Finset.dvd_prod_of_mem f (Finset.mem_univ q))
    rw [show f q = pointParameter (a q) (j ⟨q,h⟩) by simp [f,h]]
    exact pointParameter_mem (a q) _

/-- On the separator principal open of the original affine plane, the actual
single weighted product ideal becomes precisely the chosen marked factor. The
other factors are units because they contain the element being inverted. -/
theorem map_markedFatPointIdeal_on_separator (a : ι → Fin 2 → F) (n : ι → ℕ)
    (t : ι) (g : MvPolynomial (Fin 2) F)
    (hg : ∀ q : ι, q ≠ t → g ∈ pointIdeal (a q)) :
    (markedFatPointIdeal a n).map (algebraMap _ (Localization.Away g)) =
      ((pointIdeal (a t)).map (algebraMap _ (Localization.Away g))) ^ n t := by
  classical
  let φ := algebraMap (MvPolynomial (Fin 2) F) (Localization.Away g)
  have ht (q : ι) (hq : q ≠ t) : (pointIdeal (a q)).map φ = ⊤ :=
    ((pointIdeal (a q)).map φ).eq_top_of_isUnit_mem
      (Ideal.mem_map_of_mem φ (hg q hq)) (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g)
  change Ideal.mapHom φ (∏ q, pointIdeal (a q) ^ n q) = _
  rw [map_prod, Finset.prod_eq_single t]
  · exact Ideal.map_pow φ (pointIdeal (a t)) (n t)
  · intro q _ hq
    change (pointIdeal (a q) ^ n q).map φ = 1
    rw [Ideal.map_pow, ht q hq, ← Ideal.one_eq_top, one_pow]
  · intro hn
    exact (hn (Finset.mem_univ t)).elim

end
end PlanarI.V04.PointJet
