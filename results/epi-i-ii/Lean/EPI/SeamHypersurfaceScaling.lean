import EPI.SeamBlowBaseResult
import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing

/-! The principal equations from two representatives of a projective point differ by a unit to the degree, even over nonreduced rings. -/
namespace EPI.Incidence.Coble.Hypersurface
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable {d : ℕ} {F : MvPolynomial (Fin (n+1)) R}
abbrev equation (F : MvPolynomial (Fin (n+1)) R) (i : Fin (n+1)) :=
  ProjCoordinates.dehom R i F

def principal (a : R) : (SpecOf R).IdealSheafData := sheaf (Ideal.span {a})

theorem pull (φ : R →+* S) (a : R) :
    (principal a).comap (Spec.map (CommRingCat.ofHom φ)) = principal (φ a) := by
  rw [principal,pull_spec,Ideal.map_span,Set.image_singleton]
  rfl

theorem same {a b c : R} (t : IsUnit c) (h : b = c * a) :
    principal a = principal b := by
  rw [h,mul_comm,principal,principal,Ideal.span_singleton_mul_right_unit t]

theorem scalar [Algebra R S] (t : F.IsHomogeneous d)
    (φ ψ : MvPolynomial (Fin n) R →ₐ[R] S) (h : projective i φ = projective k ψ) :
    ∃ c : Sˣ, ψ (equation F k) = (c:S) ^ d * φ (equation F i) := by
  obtain ⟨c,e⟩ := (proportional i φ k ψ).mp h
  refine ⟨c,?_⟩
  change homogeneousMap k ψ F = _ * homogeneousMap i φ F
  rw [as_eval,as_eval,show (fun j => ψ (ProjCoordinates.coords R k j)) =
    fun j => (c:S) * φ (ProjCoordinates.coords R i j) from funext e]
  exact t.eval₂_const_mul _ _ _

end
end EPI.Incidence.Coble.Hypersurface
