import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.RingTheory.Localization.BaseChange

/-! Elementary module localization criterion: an injective map with
uniform power denominators element by element gives the exact fraction
coefficient base change. -/
noncomputable section
open scoped TensorProduct

namespace EPI.ActualPowerDenominatorLocalization
universe u v w z
variable {R : Type u} [CommRing R] {L : Type v} [CommRing L] [Algebra R L]
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {N : Type z} [AddCommGroup N] [Module R N] [Module L N] [IsScalarTower R L N]

theorem isLocalizedModule_away_of_injective_of_numerators (r : R) [IsLocalization.Away r L]
    (f : M →ₗ[R] N) (hf : Function.Injective f)
    (h : ∀ x : N, ∃ (n : ℕ) (a : M), r^n • x = f a) :
    IsLocalizedModule.Away r f := by
  refine IsLocalizedModule.Away.mk ?_ h ?_
  · let ρ : L →ₐ[R] Module.End R N := Algebra.lsmul R (A := L) R N
    have he : ρ (algebraMap R L r) = algebraMap R (Module.End R N) r := ρ.commutes r
    have hu : IsUnit (ρ (algebraMap R L r)) :=
      (IsLocalization.Away.algebraMap_isUnit (S := L) r).map ρ.toRingHom
    exact he ▸ hu
  · intro x y hxy
    exact ⟨0,by rw [hf hxy]⟩

/-- The canonical tensor-product equivalence, with the actual linear map
as its degree-one readback. -/
def tensorEquiv_of_injective_of_numerators (r : R) [IsLocalization.Away r L]
    (f : M →ₗ[R] N) (hf : Function.Injective f)
    (h : ∀ x : N, ∃ (n : ℕ) (a : M), r^n • x = f a) :
    L ⊗[R] M ≃ₗ[L] N := by
  let _ : IsLocalizedModule.Away r f := isLocalizedModule_away_of_injective_of_numerators (L := L) r f hf h
  exact (IsLocalizedModule.isBaseChange (Submonoid.powers r) L f).equiv

theorem tensorEquiv_of_injective_of_numerators_tmul (r : R) [IsLocalization.Away r L]
    (f : M →ₗ[R] N) (hf : Function.Injective f)
    (h : ∀ x : N, ∃ (n : ℕ) (a : M), r^n • x = f a)
    (a : L) (m : M) :
    tensorEquiv_of_injective_of_numerators r f hf h (a ⊗ₜ[R] m) = a • f m := by
  let _ : IsLocalizedModule.Away r f := isLocalizedModule_away_of_injective_of_numerators (L := L) r f hf h
  exact IsBaseChange.equiv_tmul (IsLocalizedModule.isBaseChange (Submonoid.powers r) L f) a m

end EPI.ActualPowerDenominatorLocalization
