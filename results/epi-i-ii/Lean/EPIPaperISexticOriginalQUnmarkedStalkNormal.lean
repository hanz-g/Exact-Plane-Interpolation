import EPIPaperISexticOriginalAxisIntegralClosureStalk
import EPIPaperISexticOriginalAOffMarksNormal
import EPIPaperISexticOriginalQAxisParameterExhaustion
import EPIPaperISexticOriginalCobleMarkedTargetOpenCover

/-! Normality of the same Q at its exact unmarked points. No normalization
pushforward or choice of a new representative of the curve. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem originalQ_Y0_stalk_normal_offMarks
    (p : PrimeSpectrum (AffineImageRing K)) (hp : p ∉ Set.range (imagePoint K)) :
    IsIntegrallyClosed ((LiteralSexticQuotientProj K).presheaf.stalk
      (originalY0SpecInclusion K p)) := by
  let p' : Spec (CommRingCat.of (AffineImageRing K)) := p
  let j := originalY0SpecInclusion K
  let _ : IsOpenImmersion j :=
    inferInstanceAs (IsOpenImmersion (originalY0SpecInclusion K))
  let e := (asIso (j.stalkMap p')).commRingCatIsoToRingEquiv
  let e' := (StructureSheaf.stalkIso (AffineImageRing K) p).toRingEquiv
  let _ : IsIntegrallyClosed (Localization.AtPrime p.asIdeal) :=
    originalAAffineLocal_isIntegrallyClosed_offMarks K p hp
  exact IsIntegrallyClosed.of_equiv (e.trans e'.symm).symm

theorem originalQ_stalk_isIntegrallyClosed_off_marks
    (x : LiteralSexticQuotientProj K) (hx : x ∉ Set.range (originalY0MarkedPoint K)) :
    IsIntegrallyClosed ((LiteralSexticQuotientProj K).presheaf.stalk x) := by
  by_cases hA : x ∈ literalSexticQuotientY0Open K
  · obtain ⟨p, rfl⟩ := originalY0SpecInclusion_hits K x hA
    have hp : (show PrimeSpectrum (AffineImageRing K) from p) ∉ Set.range (imagePoint K) := by
      rintro ⟨i, hi⟩
      apply hx
      exact ⟨i, congrArg (originalY0SpecInclusion K) hi⟩
    exact originalQ_Y0_stalk_normal_offMarks K p hp
  · rcases (originalQOffY0_iff_two_parameter_images_for_normalization K x).mp hA with rfl | rfl
    · exact originalQAxisParameterPoint_stalk_integrallyClosed K false
    · exact originalQAxisParameterPoint_stalk_integrallyClosed K true

theorem originalQ_puncture_stalk_isIntegrallyClosedDomain
    (x : LiteralSexticQuotientProj K)
    (hx : x ∈ ((literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K)) :
    IsDomain ((LiteralSexticQuotientProj K).presheaf.stalk x) ∧
      IsIntegrallyClosed ((LiteralSexticQuotientProj K).presheaf.stalk x) := by
  let Q := LiteralSexticQuotientProj K
  let _ : IsIntegral Q := originalSexticQuotientProj_isIntegral K
  exact ⟨inferInstance, originalQ_stalk_isIntegrallyClosed_off_marks K x
    ((originalCobleMarkedPlaneComplement_preimage_mem_iff K x).mp hx)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
