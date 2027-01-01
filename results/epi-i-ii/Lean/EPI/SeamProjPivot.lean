import EPI.SeamProjPoint

/-! Comparing two charts over a general ring forces the second pivot to be invertible. -/
namespace EPI.Incidence.Coble.ProjCoordinates
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable [Algebra R S] (i : Fin (n+1)) (φ : MvPolynomial (Fin n) R →ₐ[R] S)
theorem normalized_entry (k : Fin (n+1)) :
    homogeneousMap i φ (X k) = φ (coords R i k) :=
  congrArg φ (dehom_X R i k)

theorem meets (k : Fin (n+1)) (x : PrimeSpectrum S) :
    projective i φ x ∈ Set.range (inclusion R k) ↔ homogeneousMap i φ (X k) ∉ x.asIdeal := by
  change Spec.map (CommRingCat.ofHom φ.toRingHom) x ∈
    (inclusion R i ⁻¹ᵁ (inclusion R k).opensRange) ↔ _
  rw [preimage,normalized_entry]
  rfl

theorem crossing {k : Fin (n+1)} {ψ : MvPolynomial (Fin n) R →ₐ[R] S}
    (h : projective i φ = projective k ψ) :
    IsUnit (homogeneousMap i φ (X k)) := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra t
  obtain ⟨M,d,m⟩ := Ideal.exists_le_maximal _ t
  let x : PrimeSpectrum S := ⟨M,d.isPrime⟩
  have p : projective i φ x ∈ Set.range (inclusion R k) := by
    rw [h]
    exact ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) x,rfl⟩
  exact (meets i φ k x).mp p (m (Ideal.subset_span (Set.mem_singleton _)))

end
end EPI.Incidence.Coble.ProjCoordinates
