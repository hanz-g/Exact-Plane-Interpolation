import BiranIISmoothDescent

/-! Intrinsic principal blowup conditions on an arbitrary smooth chart. -/
namespace BiranII
open Module
noncomputable section
universe u
variable {K A : Type u} {L ι : Type*} [Field K] [CharZero K] [CommRing A]
  [Algebra K A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Field L] [Algebra K L] [Algebra A L] [IsFractionRing A L] [IsScalarTower K A L]
  [Nonempty ι] (W : Submodule K L)
  (sep : ∀ a, (∀ z : A →ₐ[K] K, z a = 0) → a = 0)
  (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)
  (n : ι → ℕ) (x : ι → A →ₐ[K] K)

include sep sm dim

theorem smooth_reconcile :
    (fatAtMany id (oldSpace (A := A) W).subtype n x).map
      ((fieldEmbedding K A L).comp (oldSpace (A := A) W).subtype) = upstairs id W n x := by
  ext z
  rw [Submodule.mem_map,mem_upstairs]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v.property,fun i => ideal_exceptional _ ((mem_fatAtMany _ _ _ _ _).mp hv i)⟩
  rintro ⟨hz,h⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨a,_,rfl⟩ := (smooth_descent (x i) sep sm dim _ z).mp (h i)
  refine ⟨⟨a,hz⟩,(mem_fatAtMany _ _ _ _ _).mpr ?_,rfl⟩
  intro j
  exact (smooth_exceptional (L := L) (x j) sep sm dim _ a).mp (h j)

theorem smooth_section_equiv :
    Nonempty (fatAtMany id (oldSpace (A := A) W).subtype n x ≃ₗ[K] upstairs id W n x) := by
  rw [← smooth_reconcile W sep sm dim n x]
  let f := (fieldEmbedding K A L).comp (oldSpace (A := A) W).subtype
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (IsFractionRing.injective A L h)
  exact ⟨Submodule.equivMapOfInjective f hi _⟩

end
end BiranII
