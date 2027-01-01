import BiranIIChartSections

/-! If no marked centre occurs on the secondary chart, its ring need
    not be changed. Otherwise descent from the modified chart follows
    from normality at just one of its nonzero point ideals. -/
namespace BiranII
noncomputable section
variable {K B L : Type*} [Field K] [CommRing B] [Algebra K B]
  [Field L] [Algebra K L] [Algebra B L] [IsScalarTower K B L]
  {ι : Type*} (q : ι → B →ₐ[K] K) (v : L) (n : ι → ℕ)

def revisedChart : Submodule K L := by
  classical
  exact if Nonempty ι then changedSections q v n else chartSections K B v

theorem revised_cases (z : L) :
    z ∈ revisedChart q v n ↔ (IsEmpty ι → z ∈ chartSections K B v) ∧
      ∀ i, exceptionalOrder (atPoint (q i)) (n i) (z*v) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    rw [revisedChart,ite_eq_right (not_nonempty_iff.mpr h)]
    exact ⟨fun g => ⟨fun _ => g,fun i => isEmptyElim i⟩,fun g => g.1 h⟩
  | inr h =>
    rw [revisedChart,ite_eq_left h,mem_changed_sections]
    exact ⟨fun g => ⟨fun e => (not_nonempty_iff.mpr e h).elim,g⟩,fun g => g.2⟩

theorem revised_descent [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    [IsFractionRing B L] (h : ∀ i, atPoint (q i) ≠ ⊥) :
    revisedChart q v n ≤ chartSections K B v := by
  intro z hz
  obtain ⟨h0,h1⟩ := (revised_cases q v n z).mp hz
  rcases isEmpty_or_nonempty ι with e|e
  · exact h0 e
  obtain ⟨i⟩ := e
  exact (mem_chart_sections v z).mpr
    (chart_descend _ _ (h i) (exceptional_regular (h1 i)))

end
end BiranII
