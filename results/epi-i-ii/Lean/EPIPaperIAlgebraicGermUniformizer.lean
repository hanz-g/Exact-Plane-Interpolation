import EPIPaperIAlgebraicGermRegular

/-! A formal solution with parameter t on a regular curve makes t a uniformizer. Nakayama proves injectivity of the solution map. -/
namespace EPI.Incidence.Coble.AlgebraicGerm
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Implicit
open EPI.Incidence.Coble.MarkedSmooth
open IsLocalRing
universe u
variable {K : Type u} [Field K] {ι κ : Type}
variable {F : κ → Expression ι} {x : ι → K}

open MarkedSlice
attribute [local instance] RingHom.ker_isPrime
variable {A : Type u} [CommRing A]

variable [IsRegularLocalRing A]
variable {t : A} {σ : A →+* PowerSeries K}

theorem principal (r : ringKrullDim A = 1) :
    (maximalIdeal A).IsPrincipal ∧ maximalIdeal A ≠ ⊥ := by
  apply (Submodule.spanFinrank_eq_one_iff _).mp
  have h := (IsRegularLocalRing.spanFinrank_maximalIdeal (R:=A)).trans r
  exact_mod_cast h

theorem parameter (r : ringKrullDim A = 1)
    (u : ∀ a, IsUnit (σ a) → IsUnit a) (e : σ t = PowerSeries.X) :
    maximalIdeal A = Ideal.span {t} := by
  obtain ⟨g,hg : _ = Ideal.span _⟩ := (principal r).1
  have n : t ∈ maximalIdeal A := fun h => PowerSeries.irreducible_X.not_isUnit (e ▸ h.map σ)
  obtain ⟨b,e₁⟩ := Ideal.mem_span_singleton.mp (hg ▸ n : t ∈ Ideal.span {g})
  have m : g ∈ maximalIdeal A := by rw [hg]; exact Ideal.subset_span rfl
  have p := PowerSeries.irreducible_X.isUnit_or_isUnit
    (e.symm.trans ((congrArg σ e₁).trans (map_mul σ _ _)))
  rw [e₁,Ideal.span_singleton_mul_right_unit (u b (p.resolve_left (fun a => m (u g a))))]
  exact hg

theorem injective (m : maximalIdeal A = Ideal.span {t}) (e : σ t = PowerSeries.X) :
    Function.Injective σ := by
  rw [RingHom.injective_iff_ker_eq_bot]
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal A) _
    (IsNoetherian.noetherian _) ?_ (by rw [← Ideal.jacobson_bot];exact maximalIdeal_le_jacobson _)
  intro a ha
  have z := RingHom.mem_ker.mp ha
  have g : a ∈ maximalIdeal A := fun h => not_isUnit_zero (z ▸ h.map σ)
  rw [m] at g
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp g
  rw [map_mul,e] at z
  have u : t ∈ maximalIdeal A := by rw [m]; exact Ideal.subset_span rfl
  have p : b ∈ RingHom.ker σ := (mul_eq_zero.mp z).resolve_left PowerSeries.X_ne_zero
  exact Ideal.mul_mem_mul u p

theorem valuation (r : ringKrullDim A = 1) (a : IsDomain A) : @IsDiscreteValuationRing A _ a :=
  ((IsDiscreteValuationRing.TFAE A (mt isField_iff_maximalIdeal_eq.mp
    (principal r).2)).out 5 1).mp (principal r).1

end
end EPI.Incidence.Coble.AlgebraicGerm
