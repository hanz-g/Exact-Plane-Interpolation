import BiranIIProjField

/-! A single injective affine restriction forces all chart coefficients of
a global regular function to agree in the common fraction field. -/
namespace BiranII
noncomputable section
universe u
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] {I : Ideal A}
    (L : Type u) [Field L] [Algebra A L] [IsFractionRing A L]
    (r : ∀ t : projIndex I, R →ₐ[A] projChart I t)

include L in
theorem projRead_denominator (t : projIndex I) (hr : Function.Injective (r t))
    (s : R) : ∃ m : ℕ, ∃ a ∈ I ^ m,
      s * algebraMap A R t.val ^ m = algebraMap A R a := by
  obtain ⟨m, a, ha, e⟩ := chart_fraction I t.val t.property.1 t.property.2
    (projFieldMap_mem I L t (r t s))
  refine ⟨m, a, ha, hr ?_⟩
  apply projFieldMap_injective I L t
  let h := (projFieldMap I L t).comp (r t)
  change h (s * algebraMap A R t.val ^ m) = h (algebraMap A R a)
  rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes]
  exact e

theorem projRead_compatible (hr : ∃ t, Function.Injective (r t))
    (s : R) (t t' : projIndex I) :
    projFieldMap I L t (r t s) = projFieldMap I L t' (r t' s) := by
  obtain ⟨u, hu⟩ := hr
  obtain ⟨m, a, _, e⟩ := projRead_denominator L r u hu s
  have hn : algebraMap A L u.val ≠ 0 :=
    fun he => u.property.2 (IsFractionRing.to_map_eq_zero_iff.mp he)
  have h (v : projIndex I) :
      projFieldMap I L v (r v s) * algebraMap A L u.val ^ m = algebraMap A L a := by
    have hv := congrArg ((projFieldMap I L v).comp (r v)) e
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes] at hv
    exact hv
  exact mul_right_cancel₀ (pow_ne_zero m hn) ((h t).trans (h t').symm)

end
end BiranII
