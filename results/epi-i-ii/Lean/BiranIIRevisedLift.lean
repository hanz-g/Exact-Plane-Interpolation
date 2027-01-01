import BiranIIRevised

/-! Compatibility of a local trivialization with the order imposed on
    the primary chart. No condition about vanishing powers is assumed
    as part of the transition. -/
namespace BiranII
noncomputable section
variable {K A B L : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [Field L] [Algebra K L] [Algebra A L] [Algebra B L]
  [IsScalarTower K B L] [IsFractionRing B L]
  {ι : Type*} (p : ι → A →ₐ[K] K) (n : ι → ℕ) {F : Type*}
  (j : F → ι) (q : F → B →ₐ[K] K) (v : L)

theorem revised_lift
    (h : ∀ f, samePlace (p (j f)) (q f) L) (g : ∀ f, stalkOrder (q f) 0 v)
    {a : A} (ha : ∀ i, a ∈ atPoint (p i) ^ (n i))
    (z : L) (hz : algebraMap A L a = z) (he : z ∈ chartSections K B v) :
    z ∈ revisedChart q v (n ∘ j) := by
  refine (revised_cases _ _ _ _).mpr ⟨fun _ => he,fun f => ?_⟩
  obtain ⟨b,hb⟩ := (mem_chart_sections v z).mp he
  rw [← hb]
  apply ideal_exceptional
  exact overlap_section _ _ (h f) (g f) (ha _) b (by rw [hz,hb])

end
end BiranII
