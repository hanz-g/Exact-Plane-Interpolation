import EPIPaperISexticOriginalAxisRegularParameterMatch
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! For the original two axis points, the actual target stalk already equals
its integral closure in the actual quotient scheme's function field.
The pushforward-stalk comparison with the normalization sheaf is separate. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem algebraMap_to_integralClosure_bijective (R F : Type*) [CommRing R]
    [CommRing F] [Algebra R F] [IsFractionRing R F] [IsIntegrallyClosed R] :
    Function.Bijective (algebraMap R (integralClosure R F)) := by
  refine ⟨fun a b hab => IsFractionRing.injective R F ?_, fun z => ?_⟩
  · exact congrArg (fun x : integralClosure R F => (x : F)) hab
  · have hz : IsIntegral R (z : F) := z.property
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz
    exact ⟨a, Subtype.ext ha⟩

universe u
variable (K : Type u) [Field K] [CharZero K] (b : Bool)

private theorem literalOriginalAxisLocal_isIntegrallyClosed :
    IsIntegrallyClosed (LiteralOriginalAxisLocal K b) := by
  let L := LiteralOriginalAxisLocal K b
  let Q := LiteralSexticQuotientProj K
  let y := literalOriginalAxisNamedPoint K b
  let _ : IsIntegral Q := originalSexticQuotientProj_isIntegral K
  let _ : IsDomain (Q.presheaf.stalk y) := inferInstanceAs (IsDomain (Q.presheaf.stalk y))
  let e := (literalOriginalAxisStalkEquiv K b).symm
  let _ : IsDomain L := Function.Injective.isDomain e.toRingHom e.injective
  let _ : IsRegularLocalRing L := literalOriginalAxisLocal_regular K b
  have hm : (IsLocalRing.maximalIdeal L).IsPrincipal :=
    ⟨⟨literalOriginalAxisLocalWrite K b (MvPolynomial.X (1 : Fin 2)),
      literalOriginalAxisLocal_maximal_transverse K b⟩⟩
  have hiff : (IsLocalRing.maximalIdeal L).IsPrincipal ↔
      (IsIntegrallyClosed L ∧
        ∀ P : Ideal L, P ≠ ⊥ → P.IsPrime → P = IsLocalRing.maximalIdeal L) :=
    (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain L).out 5 4
      (by rfl) (by rfl) (by decide) (by decide)
  exact (hiff.mp hm).1

theorem originalQAxisParameterPoint_stalk_integrallyClosed :
    IsIntegrallyClosed ((LiteralSexticQuotientProj K).presheaf.stalk
      (originalQAxisParameterPoint K (literalOriginalAxisDen b) (literalOriginalAxisDen_ne_zero b))) := by
  rw [← literalOriginalAxisNamedPoint_eq_parameter K b]
  let _ : IsIntegrallyClosed (LiteralOriginalAxisLocal K b) :=
    literalOriginalAxisLocal_isIntegrallyClosed K b
  exact IsIntegrallyClosed.of_equiv (literalOriginalAxisStalkEquiv K b).symm

theorem originalQAxisParameterPoint_localIntegralClosure_bijective :
    let Q := LiteralSexticQuotientProj K
    let y := originalQAxisParameterPoint K (literalOriginalAxisDen b)
      (literalOriginalAxisDen_ne_zero b)
    let R := Q.presheaf.stalk y
    Function.Bijective (algebraMap R (integralClosure R Q.functionField)) := by
  let Q := LiteralSexticQuotientProj K
  let y := originalQAxisParameterPoint K (literalOriginalAxisDen b)
    (literalOriginalAxisDen_ne_zero b)
  let R := Q.presheaf.stalk y
  let _ : IsIntegrallyClosed R := originalQAxisParameterPoint_stalk_integrallyClosed K b
  exact algebraMap_to_integralClosure_bijective R Q.functionField

end EPIPaperISexticProj
