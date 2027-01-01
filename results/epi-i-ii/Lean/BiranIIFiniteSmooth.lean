import BiranIISmoothReconcile
import BiranIIDefectEuler

/-! One centre suffices to recover finite dimensionality. -/
namespace BiranII
open Module
noncomputable section
universe u
variable {K A : Type u} {V : Type*} [Field K] [CharZero K] [CommRing A]
  [Algebra K A] [IsDomain A] [AddCommGroup V] [Module K V]
  (sep : ∀ a, (∀ z : A →ₐ[K] K, z a = 0) → a = 0)
  (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)

include sep in
theorem finite_after_localization (C : V →ₗ[K] A) (p : A →ₐ[K] K) (j : ℕ)
    (c : A) (hp : p c ≠ 0) (B : Type u)
    [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [IsLocalization.Away c B] (F : LocalCoordinates K B)
    (hf : FiniteDimensional K (fatAt id C p j)) : FiniteDimensional K V := by
  obtain ⟨q,rfl⟩ := open_select B c p hp
  have hc : c ≠ 0 := fun e => hp (by rw [e,map_zero])
  have h := open_separates B c hc sep
  let T := toFrame F id h
  apply kernel_finite (chartJets T id (localizeSection B C)
    (fun _ : Unit => j) (fun _ => q))
  rw [chart_ker_is_fat id _ T (fun u => cotangent_euler _ _ (local_span F id h u)),
    fatAtMany,iInf_const,restrict_order B c]
  exact hf

include sep sm dim in
theorem finite_smooth (C : V →ₗ[K] A) (p : A →ₐ[K] K) (j : ℕ)
    (hf : FiniteDimensional K (fatAt id C p j)) : FiniteDimensional K V := by
  obtain ⟨c,hc,hT⟩ := smooth_open p sm dim
  obtain ⟨F⟩ := hT (Localization.Away c)
  exact finite_after_localization sep C p j c hc _ F hf

end
end BiranII
