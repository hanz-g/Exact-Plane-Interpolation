import BiranIICechCover

/-! For a genuine cover the local coefficient space is linearly
    isomorphic to the rational-section model. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} {L ι ρ : Type*} [Field K] [CharZero K]
  [CommRing A] [Algebra K A] [IsDomain A]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
  (B : ρ → Type*) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)] [∀ j, Algebra (B j) L]
  [∀ j, IsScalarTower K (B j) L] [∀ j, IsFractionRing (B j) L]
  (v : ρ → L) (hv : ∀ j, v j ≠ 0) (n : ι → ℕ) (x : ι → A →ₐ[K] K)

theorem blowup_equiv [Nonempty ι]
    (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)
    (sep : ∀ d, (∀ z : A →ₐ[K] K, z d = 0) → d = 0) :
    Nonempty (atlasSections B v n x ≃ₗ[K] cechZero (blowupCover B v hv n x)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨b,hb,hb',_⟩ := smooth_parameter (x i) sep sm dim
  have : Nonempty (blowupLabel B x L) := ⟨.inl ⟨(i,b),hb,hb'⟩⟩
  rw [← blowup_legs B v hv]
  exact cech_equiv _

end
end BiranII
