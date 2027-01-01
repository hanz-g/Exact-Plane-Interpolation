import BiranIIReesProjActualRead
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! Algebraic principal generator on each actual affine Rees chart. This is not the assertion of
an invertible sheaf on the scheme. -/
namespace BiranII
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t : actualReesIndex I)

theorem actualReesChart_ideal_principal :
    I.map (algebraMap A (actualReesChart I t)) =
      Ideal.span {algebraMap A (actualReesChart I t) t.val} := by
  let S := Localization.Away t.val
  let B := I.affineBlowup t.val S
  let e : actualReesChart I t ≃ₐ[A] B := reesAlgebra.awayEquivAffineBlowup S t.property.1
  have ec : e.toRingHom.comp (algebraMap A (actualReesChart I t)) = algebraMap A B :=
    RingHom.ext e.commutes
  have h :
      (I.map (algebraMap A (actualReesChart I t))).map e.toRingHom =
        (Ideal.span {algebraMap A (actualReesChart I t) t.val}).map e.toRingHom := by
    rw [Ideal.map_map, ec, Ideal.map_span, Set.image_singleton]
    change I.map (algebraMap A B) = Ideal.span {e (algebraMap A (actualReesChart I t) t.val)}
    rw [e.commutes]
    exact Ideal.map_algebraMap_affineBlowup (S := S) t.property.1
  exact e.toRingEquiv.idealComapOrderIso.symm.injective h

theorem actualReesChart_power_principal (n : ℕ) :
    (I ^ n).map (algebraMap A (actualReesChart I t)) =
      Ideal.span {algebraMap A (actualReesChart I t) t.val ^ n} := by
  rw [Ideal.map_pow, actualReesChart_ideal_principal, Ideal.span_singleton_pow]

variable [IsDomain A]
theorem actualReesChart_coeff_injective :
    Function.Injective (algebraMap A (actualReesChart I t)) := by
  let S := Localization.Away t.val
  let B := I.affineBlowup t.val S
  let e : actualReesChart I t ≃ₐ[A] B := reesAlgebra.awayEquivAffineBlowup S t.property.1
  intro a b hab
  apply Ideal.algebraMap_affineBlowup_injective (I := I) (S := S)
    (IsRegular.of_ne_zero t.property.2).left
  exact (e.commutes a).symm.trans ((congrArg e hab).trans (e.commutes b))

theorem actualReesChart_generator_ne_zero :
    algebraMap A (actualReesChart I t) t.val ≠ 0 := by
  intro h
  apply t.property.2
  apply actualReesChart_coeff_injective I t
  rwa [map_zero]

end
end BiranII
