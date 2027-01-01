import BiranIINativeRelativeScalarSection
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The actual scalar-extended coordinate map is étale by the true
Cartesian polynomial/tensor square, not by a supplied second chart.
This works for arbitrary coefficient maps. -/
namespace BiranII.NativeRelativeScalarEtale
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open BiranII.NativeRelativeScalarSection
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u
variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A]

theorem actual_native_relative_scalar_coordinate_pushout
    (coord : MvPolynomial (Fin 2) R →ₐ[R] A) :
    IsPushout (CommRingCat.ofHom coord.toRingHom)
      (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S)))
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRightRingHom : A →+* S ⊗[R] A))
      (CommRingCat.ofHom (nativeRelativeScalarSectionCoordinates (S := S) coord).toRingHom) := by
  let Q := MvPolynomial (Fin 2) R
  let Q' := MvPolynomial (Fin 2) S
  let e : S ⊗[R] Q ≃ₐ[S] Q' := MvPolynomial.algebraTensorAlgEquiv R S
  let m : Q →+* Q' := MvPolynomial.map (algebraMap R S)
  let c : Q' →ₐ[S] S ⊗[R] A := nativeRelativeScalarSectionCoordinates coord
  let j : A →+* S ⊗[R] A := Algebra.TensorProduct.includeRightRingHom
  have hLeft : IsPushout (CommRingCat.ofHom (algebraMap R Q))
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom m) (CommRingCat.ofHom (algebraMap S Q')) := by
    refine (CommRingCat.isPushout_tensorProduct R S Q).flip.of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toRingEquiv.toCommRingCatIso
      (by simp) (by simp) ?_ ?_
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro p
      change e ((1 : S) ⊗ₜ[R] p) = m p
      have he : e.symm (m p) = (1 : S) ⊗ₜ[R] p :=
        MvPolynomial.algebraTensorAlgEquiv_symm_map R S p
      exact (congrArg (fun z => e z) he).symm.trans (e.apply_symm_apply (m p))
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      change e (z ⊗ₜ[R] (1 : Q)) = algebraMap S Q' z
      exact e.commutes z
  have hTop : coord.toRingHom.comp (algebraMap R Q) = algebraMap R A :=
    RingHom.ext coord.commutes
  have hBottom : c.toRingHom.comp (algebraMap S Q') = algebraMap S (S ⊗[R] A) :=
    RingHom.ext c.commutes
  have hBig : IsPushout
      (CommRingCat.ofHom (algebraMap R Q) ≫ CommRingCat.ofHom coord.toRingHom)
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom j)
      (CommRingCat.ofHom (algebraMap S Q') ≫ CommRingCat.ofHom c.toRingHom) := by
    rw [← CommRingCat.ofHom_comp, hTop, ← CommRingCat.ofHom_comp, hBottom]
    exact (CommRingCat.isPushout_tensorProduct R S A).flip
  have hComm : CommRingCat.ofHom coord.toRingHom ≫ CommRingCat.ofHom j =
      CommRingCat.ofHom m ≫ CommRingCat.ofHom c.toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change (1 : S) ⊗ₜ[R] coord p = c (m p)
    change _ = Algebra.TensorProduct.map (AlgHom.id S S) coord
      ((MvPolynomial.algebraTensorAlgEquiv R S).symm
        (MvPolynomial.map (algebraMap R S) p))
    rw [MvPolynomial.algebraTensorAlgEquiv_symm_map, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]
  exact hBig.of_left hComm hLeft

theorem actual_native_relative_scalar_coordinate_cartesian_etale
    (coord : MvPolynomial (Fin 2) R →ₐ[R] A)
    (hEta : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRightRingHom : A →+* S ⊗[R] A)))
      (Spec.map (CommRingCat.ofHom (nativeRelativeScalarSectionCoordinates (S := S) coord).toRingHom))
      (Spec.map (CommRingCat.ofHom coord.toRingHom))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S)))) ∧
    Etale (Spec.map (CommRingCat.ofHom
      (nativeRelativeScalarSectionCoordinates (S := S) coord).toRingHom)) := by
  have h := isPullback_SpecMap_of_isPushout _ _ _ _
    (actual_native_relative_scalar_coordinate_pushout (S := S) coord)
  exact ⟨h, MorphismProperty.of_isPullback (P := @Etale) h hEta⟩

end
end BiranII.NativeRelativeScalarEtale
