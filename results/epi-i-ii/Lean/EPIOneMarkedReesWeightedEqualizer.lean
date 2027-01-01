import EPIOneMarkedReesZeroDescent

/-! The weighted equalizer on the same genuine one-mark Rees charts.
The chart ideals are extended ideals, not presumed to be set images of the base ideal.
No new ring, open cover, or sheaf identification is made in this file. -/

namespace EPIOneMarkedRees.Overlap.Fractions
noncomputable section
variable {K : Type*} [Field K]

theorem original_weighted_coefficient_pair (p : K × K) (m : ℕ) (t : R K)
    (ht : t ∈ markedIdeal p ^ m) :
    restrictLeft p (nativeCoeff p 0 t) = restrictRight p (nativeCoeff p 1 t) ∧
    nativeCoeff p 0 t ∈ (markedIdeal p ^ m).map (nativeCoeff p 0) ∧
    nativeCoeff p 1 t ∈ (markedIdeal p ^ m).map (nativeCoeff p 1) :=
  ⟨overlap_restrictions_agree_base p t,
    (nativeChart_contraction p 0 m t).mpr ht, (nativeChart_contraction p 1 m t).mpr ht⟩

/-- For compatible sections, testing either chart's extended ideal is equivalent. -/
theorem compatible_nativeChart_weight_iff (p : K × K) (m : ℕ)
    (x : NativeChart p 0) (y : NativeChart p 1) (h : restrictLeft p x = restrictRight p y) :
    x ∈ (markedIdeal p ^ m).map (nativeCoeff p 0) ↔
      y ∈ (markedIdeal p ^ m).map (nativeCoeff p 1) := by
  obtain ⟨t, ⟨hx, hy⟩, _⟩ := actual_twoChart_zero_descent p x y h
  rw [← hx, ← hy]
  exact (nativeChart_contraction p 0 m t).trans (nativeChart_contraction p 1 m t).symm

theorem actual_twoChart_weighted_equalizer (p : K × K) (m : ℕ)
    (x : NativeChart p 0) (y : NativeChart p 1) :
    (restrictLeft p x = restrictRight p y ∧
      x ∈ (markedIdeal p ^ m).map (nativeCoeff p 0) ∧
      y ∈ (markedIdeal p ^ m).map (nativeCoeff p 1)) ↔
    ∃! t : R K, t ∈ markedIdeal p ^ m ∧ nativeCoeff p 0 t = x ∧ nativeCoeff p 1 t = y := by
  constructor
  · rintro ⟨h, hx, _⟩
    obtain ⟨t, ⟨htx, hty⟩, huniq⟩ := actual_twoChart_zero_descent p x y h
    have ht : t ∈ markedIdeal p ^ m := (nativeChart_contraction p 0 m t).mp (by
      rw [htx]
      exact hx)
    exact ⟨t, ⟨ht, htx, hty⟩, fun z hz => huniq z hz.2⟩
  · rintro ⟨t, ⟨ht, rfl, rfl⟩, _⟩
    exact original_weighted_coefficient_pair p m t ht

/-- A compatible pair and only the left extended-ideal test already suffice. -/
theorem actual_twoChart_weighted_descend_from_left (p : K × K) (m : ℕ)
    (x : NativeChart p 0) (y : NativeChart p 1) (h : restrictLeft p x = restrictRight p y)
    (hx : x ∈ (markedIdeal p ^ m).map (nativeCoeff p 0)) :
    ∃! t : R K, t ∈ markedIdeal p ^ m ∧ nativeCoeff p 0 t = x ∧ nativeCoeff p 1 t = y :=
  (actual_twoChart_weighted_equalizer p m x y).mp
    ⟨h, hx, (compatible_nativeChart_weight_iff p m x y h).mp hx⟩

end
end EPIOneMarkedRees.Overlap.Fractions
