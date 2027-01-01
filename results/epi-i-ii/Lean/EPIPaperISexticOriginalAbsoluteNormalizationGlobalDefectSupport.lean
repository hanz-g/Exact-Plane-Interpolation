import EPIPaperISexticOriginalAbsoluteNormalizationADefectStalkSupport
import EPIPaperISexticOriginalAbsoluteNormalizationRingStalkComparison
import EPIPaperISexticOriginalY0MarkedClosed

/-! Assembly of the true A stalks and the true complement stalks.
No actual normalization sheaf model is unfolded in this module. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj

open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev QQ := LiteralSexticQuotientProj K

omit [CharZero K] [IsAlgClosed K] in
private theorem originalNormalizationADefect_chartRange :
    (originalY0SpecInclusion K).opensRange = literalSexticQuotientY0Open K := by
  unfold originalY0SpecInclusion
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans
    (literalSexticQuotientY0Open K).opensRange_ι

/-- The support of the ACTUAL global normalization defect. -/
def originalNormalizationDefectGlobalSupport : Set (QQ K) :=
  {x | ¬ IsZero ((originalNormalizationDefectAdditivePresheaf K).stalk x)}

omit [IsAlgClosed K] in
theorem originalNormalizationDefectGlobalSupport_subset_A :
    originalNormalizationDefectGlobalSupport K ⊆
      (literalSexticQuotientY0Open K : Set (QQ K)) := by
  intro x hx
  by_contra h
  exact hx (literalOriginalNormalizationDefect_additiveStalk_isZero_off_A K x h)

theorem originalNormalizationDefectGlobalSupport_eq_originalMarks :
    originalNormalizationDefectGlobalSupport K = Set.range (originalY0MarkedPoint K) := by
  ext x
  constructor
  · intro hNZ
    have hx := originalNormalizationDefectGlobalSupport_subset_A K hNZ
    have hRange : x ∈ (originalY0SpecInclusion K).opensRange := by
      rw [originalNormalizationADefect_chartRange K]
      exact hx
    obtain ⟨p, rfl⟩ := (show x ∈ Set.range (originalY0SpecInclusion K) from hRange)
    by_contra hp
    have hp' : p ∉ Set.range (imagePoint K) := by
      rintro ⟨i, hi⟩
      apply hp
      exact ⟨i, congrArg (originalY0SpecInclusion K) hi⟩
    exact hNZ ((originalNormalizationADefect_stalkZero_iff K p).mpr hp')
  · rintro ⟨i, rfl⟩ hZ
    exact ((originalNormalizationADefect_stalkZero_iff K (imagePoint K i)).mp hZ) ⟨i, rfl⟩

theorem originalNormalizationDefectGlobalSupport_isClosed :
    IsClosed (originalNormalizationDefectGlobalSupport K) := by
  rw [originalNormalizationDefectGlobalSupport_eq_originalMarks]
  have he : Set.range (originalY0MarkedPoint K) =
      ⋃ i : ActualE0PairIndex, ({originalY0MarkedPoint K i} : Set (QQ K)) := by
    ext x
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, hi.symm⟩
  rw [he]
  exact isClosed_iUnion_of_finite (originalY0MarkedPoint_isClosed K)

end EPIPaperISexticProj
