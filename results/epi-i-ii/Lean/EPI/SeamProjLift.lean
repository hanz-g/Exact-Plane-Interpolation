import EPI.SeamProjPivot

/-! Homogeneous equality after a common pivot, with explicit re-evaluation. -/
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
theorem use_pivot (h : IsUnit (homogeneousMap i φ (X k))) :
    projective i φ =
      Spec.map (CommRingCat.ofHom (Away.lift (graded R n) (homogeneousMap i φ) h)) ≫
        Proj.awayι (graded R n) (X k) (lin R k) one_pos := by
  have u : IsUnit (homogeneousMap i φ (X i)) := by rw [fixed]; exact isUnit_one
  exact (mk_projective i φ u).trans (Proj.SpecMap_awayLift_awayι_eq _ (lin R i) one_pos
    (lin R k) one_pos u h)

theorem projective_eq (h : IsUnit (homogeneousMap i φ (X k))) :
    projective i φ = projective k ψ ↔
      ∃ c : Sˣ, ∀ d, ∀ P ∈ graded R n d, homogeneousMap k ψ P = (c:S)^d * homogeneousMap i φ P := by
  have u : IsUnit (homogeneousMap k ψ (X k)) := by rw [fixed];exact isUnit_one
  rw [use_pivot i φ k h,mk_projective k ψ u]
  exact Proj.SpecMap_awayLift_awayι_eq_iff _ _ (lin R k) _ _

theorem as_eval : homogeneousMap i φ = eval₂Hom (algebraMap R S)
    (fun j => φ (coords R i j)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [eval₂Hom_C]
    exact (φ.comp (dehom R i)).commutes _
  · intro j
    rw [normalized_entry]
    exact (MvPolynomial.eval₂_X (algebraMap R S) (fun j => φ (coords R i j)) j).symm

end
end EPI.Incidence.Coble.ProjCoordinates
