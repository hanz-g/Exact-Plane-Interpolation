import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! The actual independent quadratic drift coefficients for the original
finite marked roster over a countable coefficient field. No geometric model
descent or generic-arc comparison is assumed or asserted here. -/
namespace BiranII.NativeCountableIndependentDrift
set_option autoImplicit false
noncomputable section

universe u
open Cardinal
open scoped Cardinal

theorem actual_finite_independent_drift
    (k₀ k : Type u) [Field k₀] [Field k] [Algebra k₀ k]
    [Countable k₀] [IsAlgClosed k] [Uncountable k]
    (J : Type u) [Finite J] :
    ∃ b : J → k, AlgebraicIndependent k₀ b := by
  classical
  let _ : FaithfulSMul k₀ k :=
    (faithfulSMul_iff_algebraMap_injective k₀ k).2 (algebraMap k₀ k).injective
  obtain ⟨I, v, hv⟩ := exists_isTranscendenceBasis' k₀ k
  have hk₀ : #k₀ ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hk : ℵ₀ < #k := Cardinal.aleph0_lt_mk
  have hcard : #k = #I :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' v hv hk₀ hk
  have hJI : #J ≤ #I := by
    rw [← hcard]
    exact le_of_lt ((Cardinal.mk_lt_aleph0 J).trans hk)
  obtain ⟨e⟩ := (Cardinal.le_def J I).1 hJI
  exact ⟨v ∘ e, hv.1.comp e e.injective⟩

theorem actual_labelled_plane_independent_drift
    (k₀ k : Type u) [Field k₀] [Field k] [Algebra k₀ k]
    [Countable k₀] [IsAlgClosed k] [Uncountable k]
    (J : Type u) [Finite J] :
    ∃ b : J × Fin 2 → k, AlgebraicIndependent k₀ b :=
  actual_finite_independent_drift k₀ k (J × Fin 2)

end
end BiranII.NativeCountableIndependentDrift
