import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.Morphisms.Etale

namespace BiranII.OriginalCenteredEtaleCoordinate
open AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
local notation "Poly" => MvPolynomial (Fin 2) k

/-- Translation by the actual residue of every coordinate, with its literal inverse. -/
def originalCoordinateTranslation (c : Fin 2 → k) : Poly ≃ₐ[k] Poly :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (c i)))
    (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (c i)))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp)

theorem original_coordinate_translation_X (c : Fin 2 → k) (i : Fin 2) :
    originalCoordinateTranslation c (MvPolynomial.X i) =
      MvPolynomial.X i - MvPolynomial.C (c i) :=
  MvPolynomial.aeval_X _ _

def originalCenteredCoordinate (coord : Poly →ₐ[k] A) (rho : A →ₐ[k] k) : Poly →ₐ[k] A :=
  coord.comp (originalCoordinateTranslation (fun i => rho (coord (MvPolynomial.X i)))).toAlgHom

theorem actual_original_centered_etale_coordinate
    (coord : Poly →ₐ[k] A) (rho : A →ₐ[k] k)
    (hEta : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))) :
    Etale (Spec.map (CommRingCat.ofHom (originalCenteredCoordinate coord rho).toRingHom)) ∧
      (∀ i : Fin 2, originalCenteredCoordinate coord rho (MvPolynomial.X i) =
        coord (MvPolynomial.X i) - algebraMap k A (rho (coord (MvPolynomial.X i)))) ∧
      ∀ i : Fin 2, rho (originalCenteredCoordinate coord rho (MvPolynomial.X i)) = 0 := by
  let c : Fin 2 → k := fun i => rho (coord (MvPolynomial.X i))
  let e := originalCoordinateTranslation c
  have hRing : coord.toRingHom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp hEta
  have he : (coord.toRingHom.comp e.toRingEquiv.toRingHom).Etale :=
    RingHom.Etale.respectsIso.2 coord.toRingHom e.toRingEquiv hRing
  have hX (i : Fin 2) : originalCenteredCoordinate coord rho (MvPolynomial.X i) =
      coord (MvPolynomial.X i) - algebraMap k A (rho (coord (MvPolynomial.X i))) := by
    change coord (e (MvPolynomial.X i)) = _
    have heX : e (MvPolynomial.X i) = MvPolynomial.X i - MvPolynomial.C (c i) :=
      original_coordinate_translation_X c i
    rw [heX,map_sub]
    exact congrArg (coord (MvPolynomial.X i) - ·) (coord.commutes (c i))
  refine ⟨(HasRingHomProperty.Spec_iff (P := @Etale)).mpr he,hX,?_⟩
  intro i
  rw [hX,map_sub]
  have hρ : rho (algebraMap k A (rho (coord (MvPolynomial.X i)))) =
      rho (coord (MvPolynomial.X i)) := rho.commutes _
  rw [hρ,sub_self]

end
end BiranII.OriginalCenteredEtaleCoordinate
