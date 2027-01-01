import BiranIIProjRead
import BiranIIProjFamily

/-! For a global section ring with the indicated restriction data, the
base map is an isomorphism. No common fraction is assumed for a section. -/
namespace BiranII
noncomputable section
universe u
variable {A R : Type u} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
    {I : Ideal A} (r : ∀ t : projIndex I, R →ₐ[A] projChart I t)

include r in
theorem projRead_bijective (hp : hasChartPair I) (hr : ∃ t, Function.Injective (r t)) :
    Function.Bijective (algebraMap A R) := by
  obtain ⟨t, ht⟩ := hr
  constructor
  · intro a b e
    let g := (projFieldMap I (FractionRing A) t).comp (r t)
    apply IsFractionRing.injective A (FractionRing A)
    exact (g.commutes a).symm.trans ((congrArg g e).trans (g.commutes b))
  · intro s
    have hs := projRead_compatible (FractionRing A) r ⟨t, ht⟩ s
    obtain ⟨a, ha, _⟩ := projFamily_descent (FractionRing A) hp (fun v => r v s) hs
    exact ⟨a, ht (((r t).commutes a).trans (ha t))⟩

def projReadEquiv (hp : hasChartPair I) (hr : ∃ t, Function.Injective (r t)) :
    A ≃ₐ[A] R :=
  AlgEquiv.ofBijective (Algebra.ofId A R) (projRead_bijective r hp hr)

end
end BiranII
