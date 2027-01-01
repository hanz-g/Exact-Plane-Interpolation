import EPI.SeamMixedOverlap
import TauCeti.AlgebraicGeometry.Gluing.Pushout

/-! Affine tests and contravariance in the coefficient ring. -/
namespace EPI.Incidence.Coble.LineScheme
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
abbrev affine (A : Type u) [CommRing A] := Spec (CommRingCat.of A)

variable {B D : Type u} [CommRing B] [Algebra K B] [CommRing D] [Algebra K D]

def pull (φ : A →ₐ[K] B) : affine B ⟶ affine A :=
  Spec.map (CommRingCat.ofHom φ.toRingHom)

theorem pull_comp (φ : A →ₐ[K] B) (ψ : B →ₐ[K] D) :
    pull (ψ.comp φ) = pull ψ ≫ pull φ :=
  Spec.map_comp (CommRingCat.ofHom φ.toRingHom) (CommRingCat.ofHom ψ.toRingHom)

theorem pull_id (K A : Type u) [Field K] [CommRing A] [Algebra K A] :
    pull (AlgHom.id K A) = 𝟙 (affine A) := Spec.map_id _

theorem pull_injective {φ ψ : A →ₐ[K] B} (h : pull φ = pull ψ) : φ = ψ := by
  have t : CommRingCat.ofHom φ.toRingHom = CommRingCat.ofHom ψ.toRingHom :=
    Spec.map_injective h
  exact AlgHom.ext (fun x => congrArg (fun f => f.hom x) t)

instance iso_pull (e : A ≃ₐ[K] B) : IsIso (pull e.toAlgHom) := by
  refine ⟨pull e.symm.toAlgHom,?_,?_⟩
  · rw [← pull_comp,show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K B from
      AlgHom.ext (fun x => e.apply_symm_apply x),pull_id]
  · rw [← pull_comp,show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A from
      AlgHom.ext (fun x => e.symm_apply_apply x),pull_id]

end
end EPI.Incidence.Coble.LineScheme
