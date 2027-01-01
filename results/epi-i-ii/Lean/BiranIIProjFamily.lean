import BiranIIProjTwist

/-! A family of genuine Rees-chart elements with the same image at the generic point is pulled
back from a unique base element. This lemma is about the chart rings, not about sections of a
scheme-theoretic twist. -/
namespace BiranII
noncomputable section
universe u
variable {A : Type u} [CommRing A] [IsDomain A] {I : Ideal A}
    (L : Type u) [Field L] [Algebra A L] [IsFractionRing A L]

abbrev projBaseMap (J : Ideal A) (t : projIndex J) : A →+* projChart J t :=
  algebraMap A (projChart J t)

theorem projFamily_descent (hp : hasChartPair I)
    (s : ∀ t : projIndex I, projChart I t)
    (hs : ∀ t t', projFieldMap I L t (s t) = projFieldMap I L t' (s t')) :
    ∃! a : A, ∀ t : projIndex I, projBaseMap I t a = s t := by
  have hne : Nonempty (projIndex I) := by
    obtain ⟨f, hi, _, _, hf, _, _⟩ := hp
    exact ⟨⟨f, hi, hf⟩⟩
  let t₀ := Classical.choice hne
  let z := projFieldMap I L t₀ (s t₀)
  have hz : ∀ g ∈ I, g ≠ 0 → z ∈ reesChart I g L := by
    intro g hg hn
    let t : projIndex I := ⟨g, hg, hn⟩
    dsimp only [z]
    rw [hs t₀ t]
    exact projFieldMap_mem I L t (s t)
  obtain ⟨a, ha, hu⟩ := rees_fraction_descent hp z hz
  refine ⟨a, ?_, ?_⟩
  · intro t
    apply projFieldMap_injective I L t
    unfold projBaseMap
    rw [AlgHom.commutes, ha]
    exact hs t₀ t
  · intro b hb
    apply hu b
    exact ((projFieldMap I L t₀).commutes b).symm.trans
      (congrArg (projFieldMap I L t₀) (hb t₀))

end
end BiranII
