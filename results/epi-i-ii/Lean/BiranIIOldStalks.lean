import BiranIIOpenPairs

/-! The local rings on the unmodified cover are those of the given
    affine rings. Compatibility recovers the needed regular transitions. -/
namespace BiranII
noncomputable section
variable {L ρ : Type*} [Field L]
  (K A : Type*) [Field K] [Algebra K L] [CommRing A] [Algebra K A]
  [Algebra A L] [IsScalarTower K A L]
  (B : ρ → Type*) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)] [∀ j, Algebra (B j) L]
  [∀ j, IsScalarTower K (B j) L] (v : ρ → L) (hv : ∀ j, v j ≠ 0)

def oldStalks (L : Type*) [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    [∀ j, Algebra (B j) L] [∀ j, IsScalarTower K (B j) L] :
    Option ρ → Set (Submodule K L)
  | none => chartStalks K A L
  | some j => chartStalks K (B j) L

theorem old_valid :
    validPlaces (unmodifiedCover K A B v hv) (oldStalks K A B L) := by
  intro i M h
  cases i with
  | none =>
    obtain ⟨p,rfl⟩ := h
    refine ⟨?_,fun _ _ => stalkSpace_mul p⟩
    rintro z ⟨a,rfl⟩
    exact stalk_regular p (n := 0) (by simp)
  | some j =>
    obtain ⟨p,rfl⟩ := h
    refine ⟨?_,fun _ _ => stalkSpace_mul p⟩
    rintro z ⟨a,rfl⟩
    exact stalk_regular p (n := 0) (by simp)

theorem old_transition
    (h : framesCompatible (unmodifiedCover K A B v hv) (oldStalks K A B L)) :
    ∀ j, regularTransition (K := K) A (B j) (v j) := by
  intro j p q e
  have g : stalkSpace q L ∈ oldStalks K A B L none :=
    ⟨p,mutual_stalk p q e⟩
  have hz := h none (some j) _ g ⟨q,rfl⟩
  change v j / 1 ∈ stalkSpace q L at hz
  rw [div_one] at hz
  exact hz

end
end BiranII
