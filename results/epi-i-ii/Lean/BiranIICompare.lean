import BiranIIAllDegrees

/-! Two finite-cut comparisons. Injectivity only requires exhausting V,
    while surjectivity only requires exhausting the inner equations. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  (F : ∀ j, V →ₗ[K] Layer K j) (J : ∀ j, Layer K j →ₗ[K] Z)
  [FiniteDimensional K V] [FiniteDimensional K Z] {q : ℕ}

theorem filter_over (h : previous J q = ⊤) (hle : ∀ i < q, innerSize J i ≤ outerSize F i) :
    finrank K (orderFlag F q) + ∑ j ∈ Finset.range q, (outerSize F j - innerSize J j) +
      finrank K Z = finrank K V := by
  have e : (∑ j ∈ Finset.range q, (outerSize F j - innerSize J j)) +
      ∑ j ∈ Finset.range q, innerSize J j = ∑ j ∈ Finset.range q, outerSize F j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hle i (Finset.mem_range.mp hi))
  rw [inner_sum, h, finrank_top, outer_sum] at e
  have z := (orderFlag F q).finrank_le
  omega

variable [CharZero K] (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]

omit [FiniteDimensional K Z] in
theorem formal_injective (h : orderFlag F q = ⊥) (hle : ∀ i < q, outerSize F i ≤ innerSize J i) :
    ∃ a b t : K, ∃ ht : t ≠ 0, Function.Injective (genericMap L (tangentFamily F J a b t ht)) := by
  obtain ⟨a,b,t,ht,r⟩ := formal_collision F J L q
  rw [h,finrank_bot,Finset.sum_eq_zero (fun i hi =>
    Nat.sub_eq_zero_of_le (hle i (Finset.mem_range.mp hi)))] at r
  exact ⟨a,b,t,ht, ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero r))⟩

theorem formal_surjective (h : previous J q = ⊤) (hle : ∀ i < q, innerSize J i ≤ outerSize F i) :
    ∃ a b t : K, ∃ ht : t ≠ 0, Function.Surjective (coordinateMap L (tangentFamily F J a b t ht)) := by
  obtain ⟨a,b,t,ht,r⟩ := formal_collision F J L q
  rw [coordinate_kernel] at r
  have z := filter_over F J h hle
  let M := coordinateMap L (tangentFamily F J a b t ht)
  have e := M.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at e
  refine ⟨a,b,t,ht, range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [finrank_pi,Fintype.card_fin]
  change finrank L (ker M) ≤ _ at r
  change finrank L (range M) = _
  have z' := (range M).finrank_le
  rw [finrank_pi,Fintype.card_fin] at z'
  omega

end
end BiranII
