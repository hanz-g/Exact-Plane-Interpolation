import EPIPaperISexticOriginalQAxisOpenDispatch
import EPIPaperISexticOriginalAOffMarksRegular
import EPIPaperIOriginalY0TenNonregular

/-! Exact locus within the genuine standard Y₀ open of the same Q. The
complement of this open has a separate axis-endpoint verification. -/
noncomputable section
open AlgebraicGeometry
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalY0_nonregular_iff_marked (x : LiteralSexticQuotientProj K)
    (hx : x ∈ literalSexticQuotientY0Open K) :
    ¬ IsRegularLocalRing ((LiteralSexticQuotientProj K).presheaf.stalk x) ↔
      x ∈ Set.range (originalY0MarkedPoint K) := by
  constructor
  · intro h
    by_contra hm
    obtain ⟨p, rfl⟩ := originalY0SpecInclusion_hits K x hx
    have hp : (p : PrimeSpectrum (AffineImageRing K)) ∉ Set.range (imagePoint K) := by
      rintro ⟨i, hi⟩
      exact hm ⟨i, congrArg (originalY0SpecInclusion K) hi⟩
    exact h (originalY0Stalk_regular_offMarks K p hp)
  · rintro ⟨i, rfl⟩
    exact (originalY0TenNonregular K).2 i

end EPIPaperISexticProj.E0AlgebraicSpecialization
