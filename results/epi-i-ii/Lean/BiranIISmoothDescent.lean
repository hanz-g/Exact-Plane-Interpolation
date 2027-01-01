import BiranIIParameterShrink
import BiranIISections

/-! All exceptional charts at a smooth point, without assuming
    an etale chart on the whole affine presentation. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} {L : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L]
  (p : A →ₐ[K] K) (sep : ∀ a, (∀ z : A →ₐ[K] K, z a = 0) → a = 0)
  (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)

include sep sm dim

theorem smooth_exceptional (n : ℕ) (a : A) :
    exceptionalOrder (atPoint p) n (algebraMap A L a) ↔ a ∈ atPoint p ^ n := by
  refine ⟨fun h => ?_,ideal_exceptional _⟩
  obtain ⟨b,hb,hb',he⟩ := smooth_parameter p sep sm dim
  obtain ⟨r,hr⟩ := pullback_clear h b hb hb'
  exact he n r a hr

theorem smooth_descent [IsNoetherianRing A] [IsIntegrallyClosed A] (n : ℕ) (z : L) :
    exceptionalOrder (atPoint p) n z ↔ ∃ a ∈ atPoint p ^ n, algebraMap A L a = z := by
  constructor
  · intro hz
    have hne : atPoint p ≠ ⊥ := by
      obtain ⟨b,hb,hb',_⟩ := smooth_parameter p sep sm dim
      intro e
      rw [e,Submodule.mem_bot] at hb
      exact hb' hb
    obtain ⟨a,rfl⟩ := chart_descend (atPoint p) z hne (exceptional_regular hz)
    exact ⟨a,(smooth_exceptional (L := L) p sep sm dim n a).mp hz,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ideal_exceptional _ ha

end
end BiranII
