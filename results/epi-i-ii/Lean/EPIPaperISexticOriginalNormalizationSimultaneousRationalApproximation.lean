import EPIPaperISexticOriginalNormalizationFiniteRationalRepresentatives
import EPIPaperISexticOriginalNormalizationFinitePoleSum
import EPIPaperISexticOriginalBinaryProjSinglePointPole

/-! Actual simultaneous approximation of all local representatives of
an original global normalization principal-parts section. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Q := LiteralSexticQuotientProj K
private abbrev P := Proj (grade K)
private abbrev n := literalOriginalAbsoluteNormalizationToQ K
private abbrev c := literalOriginalAbsoluteNormalizationToSource K
private abbrev p := literalSexticOriginalToQuotient K
private abbrev α := literalOriginalGenericFieldArrow K

theorem originalNormalizationPrincipalParts_simultaneousRationalApproximation
    (s : (originalNormalizationPrincipalPartsSheaf K).obj.obj (op ⊤)) :
    ∃ R : (Q K).functionField, ∀ y : Q K, ∃ r : (Q K).functionField,
      OriginalNormalizationRationalRepresentative K s y r ∧
      ∀ x : literalOriginalAbsoluteNormalization K, n K x = y →
        α K (R - r) ∈ originalBinaryProjRegularSubring K (c K x) := by
  classical
  obtain ⟨S, r, hη, hzero, href⟩ := originalNormalizationPrincipalParts_finite_rationalRepresentatives K s
  have hl (x : P K) : ∃ b : (P K).functionField, x ∈ S →
      b - α K (r (p K x)) ∈ originalBinaryProjRegularSubring K x ∧
        ∀ y : P K, y ≠ x → b ∈ originalBinaryProjRegularSubring K y := by
    by_cases hx : x ∈ S
    · obtain ⟨b, h₁, h₂⟩ := originalBinaryProj_function_with_one_prescribed_pole K x
        (hη x hx) (α K (r (p K x)))
      exact ⟨b, fun _ => ⟨h₁, h₂⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose b hb using hl
  obtain ⟨R, hR⟩ := originalNormalization_finite_sum_matches_actual_fibres K S r b
    (fun x hx => (hb x hx).1) (fun x hx => (hb x hx).2) hzero
  exact ⟨R, fun y => ⟨r y, href y, hR y⟩⟩

end EPIPaperISexticProj
