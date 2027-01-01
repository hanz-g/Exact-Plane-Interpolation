import BiranIINativeOriginalFiniteDvrResidueReadback
import Mathlib.AlgebraicGeometry.Scheme

/-! Original II Prop2.1: preserve the actual native prime-residue
field used by the central-fibre definition, not merely the ordinary
local ring residue field. The finite trait extension's original
closed point and the selected maximal Q give the canonical actual
ring equivalence of native prime fields over b, with exact native
Spec readback. This allows the original central fibre and all marks
to be compared without choosing a new ground field or curve. -/
namespace BiranII.NativeOriginalFiniteDvrClosedPrimeFieldReadback
open IsLocalRing AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_finite_dvr_closed_prime_field_readback
    (R C : Type u) [CommRing R] [IsLocalRing R] [IsAlgClosed (ResidueField R)]
    [CommRing C] [Algebra R C] [Module.Finite R C]
    (Q : Ideal C) [Q.IsMaximal]
    (hb : IsLocalHom ((algebraMap C (Localization.AtPrime Q)).comp (algebraMap R C))) :
    let D := Localization.AtPrime Q
    let b := (algebraMap C D).comp (algebraMap R C)
    let kR := (maximalIdeal R).ResidueField
    let kD := (maximalIdeal D).ResidueField
    ∃ e : kR ≃+* kD,
      e.toRingHom.comp (algebraMap R kR) = (algebraMap D kD).comp b ∧
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R kR)) =
        Spec.map (CommRingCat.ofHom (algebraMap D kD)) ≫ Spec.map (CommRingCat.ofHom b) := by
  intro D b kR kD
  obtain ⟨c,hc⟩ :=
    BiranII.NativeOriginalFiniteDvrResidueReadback.actual_native_original_finite_dvr_residue_readback
      R C Q hb
  let eR : ResidueField R ≃+* kR := RingEquiv.ofBijective
    (algebraMap (R ⧸ maximalIdeal R) (maximalIdeal R).ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField (maximalIdeal R))
  let eD : ResidueField D ≃+* kD := RingEquiv.ofBijective
    (algebraMap (D ⧸ maximalIdeal D) (maximalIdeal D).ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField (maximalIdeal D))
  let e : kR ≃+* kD := eR.symm.trans (c.trans eD)
  have hR (x : R) : eR (residue R x) = algebraMap R kR x :=
    show algebraMap (R ⧸ maximalIdeal R) (maximalIdeal R).ResidueField
      (Ideal.Quotient.mk (maximalIdeal R) x) = algebraMap R (maximalIdeal R).ResidueField x from
      Ideal.algebraMap_quotient_residueField_mk (maximalIdeal R) x
  have hD (x : D) : eD (residue D x) = algebraMap D kD x :=
    show algebraMap (D ⧸ maximalIdeal D) (maximalIdeal D).ResidueField
      (Ideal.Quotient.mk (maximalIdeal D) x) = algebraMap D (maximalIdeal D).ResidueField x from
      Ideal.algebraMap_quotient_residueField_mk (maximalIdeal D) x
  have he : e.toRingHom.comp (algebraMap R kR) = (algebraMap D kD).comp b := by
    ext x
    change eD (c (eR.symm (algebraMap R kR x))) = algebraMap D kD (b x)
    rw [← hR,eR.symm_apply_apply]
    have hc' : c (residue R x) = residue D (b x) := DFunLike.congr_fun hc x
    exact (congrArg eD hc').trans (hD (b x))
  let a : CommRingCat.of R ⟶ CommRingCat.of kR := CommRingCat.ofHom (algebraMap R kR)
  let a' : CommRingCat.of D ⟶ CommRingCat.of kD := CommRingCat.ofHom (algebraMap D kD)
  let u : CommRingCat.of kR ⟶ CommRingCat.of kD := CommRingCat.ofHom e.toRingHom
  let v : CommRingCat.of R ⟶ CommRingCat.of D := CommRingCat.ofHom b
  have hCat : a ≫ u = v ≫ a' := by
    change CommRingCat.ofHom (e.toRingHom.comp (algebraMap R kR)) =
      CommRingCat.ofHom ((algebraMap D kD).comp b)
    exact congrArg CommRingCat.ofHom he
  exact ⟨e,he,(Spec.map_comp a u).symm.trans ((congrArg Spec.map hCat).trans (Spec.map_comp v a'))⟩

end
end BiranII.NativeOriginalFiniteDvrClosedPrimeFieldReadback
