import EPIPaperICriticalActualRelativeReesChart
import Mathlib.RingTheory.Ideal.Maps

/-! Reconstructed missing full-DVR input. On the original separator cut,
all other mark ideals become the unit ideal; the own two generators
become one via its genuine Rees ratio. This does not invert t or alter the roster. -/
namespace EPIPaperI.CriticalActualRelativeReesCutWeightedIdeal

open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open scoped BigOperators
set_option autoImplicit false

variable {k : Type*} [Field k]

theorem original_cut_own_mark_principal (p : Marks k) (i : Fin 10) (a : Fin 2) :
    (mark p i).map (cutCoeff p i a) =
      Ideal.span ({cutCoeff p i a (axis p i a)} : Set (Cut p i a)) := by
  rw [mark, Ideal.map_span]
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    change cutCoeff p i a (axis p i b) ∈
      Ideal.span ({cutCoeff p i a (axis p i a)} : Set (Cut p i a))
    rw [← ratio_on_cut p i a b]
    exact (Ideal.span ({cutCoeff p i a (axis p i a)} : Set (Cut p i a))).mul_mem_right
      _ (Ideal.mem_span_singleton_self _)
  · refine Ideal.span_le.2 ?_
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact Ideal.subset_span ⟨axis p i a, ⟨a, rfl⟩, rfl⟩

theorem original_cut_weighted_product_principal (p : Marks k) (i : Fin 10)
    (a : Fin 2) (n : Fin 10 → ℕ) :
    (∏ j : Fin 10, (mark p j) ^ n j).map (cutCoeff p i a) =
      Ideal.span {cutCoeff p i a (axis p i a) ^ n i} := by
  let f : Plane k →+* Cut p i a := cutCoeff p i a
  let u : Cut p i a := cutCoeff p i a (axis p i a)
  have hs : IsUnit (f (separator p i)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Cut p i a) (coeff p i a (separator p i))
  have hi : (mark p i).map f = Ideal.span ({u} : Set (Cut p i a)) :=
    original_cut_own_mark_principal p i a
  change (Ideal.mapHom f) (∏ j : Fin 10, (mark p j) ^ n j) =
    Ideal.span ({u ^ n i} : Set (Cut p i a))
  rw [map_prod]
  calc
    (∏ j : Fin 10, Ideal.mapHom f ((mark p j) ^ n j)) =
        Ideal.mapHom f ((mark p i) ^ n i) := by
      refine Finset.prod_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => ?_)
      have htop : (mark p j).map f = ⊤ :=
        ((mark p j).map f).eq_top_of_isUnit_mem
          (Ideal.mem_map_of_mem f (separator_mem_other_mark p hj)) hs
      change ((mark p j) ^ n j).map f = 1
      rw [Ideal.map_pow, htop, ← Ideal.one_eq_top, one_pow]
    _ = _ := by
      change ((mark p i) ^ n i).map f = Ideal.span ({u ^ n i} : Set (Cut p i a))
      rw [Ideal.map_pow]
      exact (congrArg (fun I : Ideal (Cut p i a) => I ^ n i) hi).trans
        (Ideal.span_singleton_pow u (n i))

end EPIPaperI.CriticalActualRelativeReesCutWeightedIdeal
