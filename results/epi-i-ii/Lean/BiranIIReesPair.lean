import BiranIIFractionPair

/-! A regular pair in I suffices to descend a regular fraction. Neither
generation of I by the pair nor normality is part of this statement. -/
namespace BiranII
noncomputable section
variable {A L : Type*} [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    [IsFractionRing A L] {I : Ideal A}

def hasChartPair (I : Ideal A) : Prop :=
  ∃ f ∈ I, ∃ g ∈ I, f ≠ 0 ∧ g ≠ 0 ∧ ∀ a : A, f ∣ a * g → f ∣ a

theorem rees_fraction_descent (hp : hasChartPair I) (z : L)
    (hz : ∀ f ∈ I, f ≠ 0 → z ∈ reesChart I f L) :
    ∃! t : A, algebraMap A L t = z := by
  obtain ⟨f, hi, g, hj, hf, hg, h⟩ := hp
  obtain ⟨m, a, _, ha⟩ := chart_fraction I f hi hf (hz f hi hf)
  obtain ⟨n, b, _, hb⟩ := chart_fraction I g hj hg (hz g hj hg)
  exact fraction_pair_descent hf h z m n a b ha hb

end
end BiranII
