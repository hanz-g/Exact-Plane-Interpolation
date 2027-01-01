import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Native trait extension for original II Prop 2.1. For the actual
DVR R, original chosen fraction field F, and finite extension E/F
in characteristic zero, take the integral closure in this SAME E
and localize at a maximal ideal over the actual closed mark.
The resulting DVR has fraction field E and its local base ring map
and generic field map commute literally with the original ones. -/
namespace BiranII.NativeOriginalFiniteDvrExtension
open IsLocalRing
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_finite_dvr_extension
    (R F E : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] [CharZero F]
    [Field E] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
    [FiniteDimensional F E] :
    Module.Finite R (integralClosure R E) ∧
    ∃ (Q : Ideal (integralClosure R E)) (hQ : Q.IsMaximal),
      letI : Q.IsPrime := hQ.isPrime
      let C := integralClosure R E
      let D := Localization.AtPrime Q
      let b := (algebraMap C D).comp (algebraMap R C)
      Q.LiesOver (maximalIdeal R) ∧
      IsDiscreteValuationRing D ∧
      IsLocalHom b ∧
      ∃ g : D →+* E,
        letI : Algebra D E := g.toAlgebra
        IsFractionRing D E ∧
        g.comp b = (algebraMap F E).comp (algebraMap R F) := by
  let C := integralClosure R E
  let _ : Algebra.IsSeparable F E := inferInstance
  let _ : IsDedekindDomain C := integralClosure.isDedekindDomain R F E
  let _ : Module.Finite R C := IsIntegralClosure.finite R F E C
  let _ : IsFractionRing C E := IsIntegralClosure.isFractionRing_of_finite_extension R F E C
  let _ : Algebra.IsIntegral R C := IsIntegralClosure.isIntegral_algebra R E
  have hRE : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R F E]
    exact (FaithfulSMul.algebraMap_injective F E).comp (IsFractionRing.injective R F)
  have hRC : Function.Injective (algebraMap R C) := by
    intro x y hxy
    apply hRE
    rw [IsScalarTower.algebraMap_eq R C E]
    exact congrArg (algebraMap C E) hxy
  let _ : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).mpr hRC
  obtain ⟨Q,hQ,hLie⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := C) (maximalIdeal R)
  let _ : Q.IsPrime := hQ.isPrime
  have hUnder : Q.under R = maximalIdeal R := hLie.over.symm
  have hQne : Q ≠ ⊥ := by
    intro hbot
    have hUnderBot : (⊥ : Ideal C).under R = ⊥ := by
      change RingHom.ker (algebraMap R C) = ⊥
      exact (RingHom.injective_iff_ker_eq_bot _).mp hRC
    rw [hbot,hUnderBot] at hUnder
    exact IsDiscreteValuationRing.not_a_field R hUnder.symm
  let D := Localization.AtPrime Q
  let _ : IsDiscreteValuationRing D :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hQne D
  let b : R →+* D := (algebraMap C D).comp (algebraMap R C)
  have hLocal : IsLocalHom b := by
    constructor
    intro x hx
    have hxC : algebraMap R C x ∈ Q.primeCompl :=
      (IsLocalization.AtPrime.isUnit_to_map_iff D Q (algebraMap R C x)).mp hx
    by_contra h
    have hxM : x ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal x).mpr (mem_nonunits_iff.mpr h)
    have hxQ : x ∈ Q.under R := hUnder.symm ▸ hxM
    exact hxC hxQ
  have hS : Q.primeCompl ≤ C⁰ := by
    intro x hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun h => hx (h.symm ▸ Q.zero_mem)
  let u := Localization.mapToFractionRing E Q.primeCompl D hS
  let g : D →+* E := u.toRingHom
  let _ : Algebra D E := g.toAlgebra
  let _ : IsScalarTower C D E := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun x => (u.commutes x).symm)
  let _ : IsFractionRing D E :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.primeCompl D E
  have hComp : g.comp b = (algebraMap F E).comp (algebraMap R F) := by
    ext x
    change u (algebraMap C D (algebraMap R C x)) =
      algebraMap F E (algebraMap R F x)
    rw [u.commutes,← IsScalarTower.algebraMap_apply R C E,
      ← IsScalarTower.algebraMap_apply R F E]
  exact ⟨inferInstance,Q,hQ,hLie,inferInstance,hLocal,g,inferInstance,hComp⟩

end
end BiranII.NativeOriginalFiniteDvrExtension
