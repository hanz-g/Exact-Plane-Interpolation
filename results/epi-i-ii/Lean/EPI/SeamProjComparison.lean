import EPI.SeamProjLift

/-! The full scheme morphisms agree exactly up to a single unit on the homogeneous tuple. -/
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
variable (k : Fin (n+1)) (ψ : MvPolynomial (Fin n) R →ₐ[R] S)
theorem proportional : projective i φ = projective k ψ ↔
    ∃ c : Sˣ, ∀ j, ψ (coords R k j) = (c:S) * φ (coords R i j) := by
  constructor
  · intro h
    obtain ⟨c,d⟩ := (projective_eq i φ k ψ (crossing _ _ h)).mp h
    refine ⟨c,fun j => ?_⟩
    simpa only [normalized_entry,pow_one] using d 1 (X j) (lin R j)
  · rintro ⟨c,d⟩
    have h : IsUnit (homogeneousMap i φ (X k)) := by
      have t := d k
      rw [pivot,map_one] at t
      rw [normalized_entry]
      exact isUnit_of_mul_isUnit_right (show IsUnit ((c:S) * φ (coords R i k))
        by rw [← t];exact isUnit_one)
    refine (projective_eq i φ k ψ h).mpr ⟨c,fun m P hp => ?_⟩
    rw [as_eval,as_eval,show (fun j => ψ (coords R k j)) =
      fun j => (c:S) * φ (coords R i j) from funext d]
    have p : P.IsHomogeneous m := (mem_homogeneousSubmodule _ _).mp hp
    exact p.eval₂_const_mul (algebraMap R S) (fun j => φ (coords R i j)) (c:S)

end
end EPI.Incidence.Coble.ProjCoordinates
