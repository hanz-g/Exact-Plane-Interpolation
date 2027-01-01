import EPIPaperISexticOriginalAOffMarksNormal
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Localization.Ideal

/-! Every ideal of the actual original A normalization chart is principal,
via its existing X/Z polynomial localization equivalence. -/
noncomputable section
namespace EPIPaperISexticProj

open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

theorem originalSrcA_isPrincipalIdealRing : IsPrincipalIdealRing (SrcA K) := by
  let R := Polynomial K
  let x : R := Polynomial.X
  let L := Localization.Away x
  have hL : IsPrincipalIdealRing L := by
    constructor
    intro J
    let P : Ideal R := J.under R
    let g : R := Submodule.IsPrincipal.generator P
    let f : R →+* L := algebraMap R L
    have hf : (Ideal.span ({g} : Set R)).map f = J := by
      have hP : Ideal.span ({g} : Set R) = P := Ideal.span_singleton_generator P
      exact (congrArg (fun I : Ideal R => I.map f) hP).trans
        (IsLocalization.map_under (Submonoid.powers x) L J)
    have hspan : Ideal.span ({f g} : Set L) = J := by
      rw [Ideal.map_span,Set.image_singleton] at hf
      exact hf
    exact ⟨⟨f g,hspan.symm⟩⟩
  let _ : IsPrincipalIdealRing L := hL
  exact IsPrincipalIdealRing.of_surjective (AChart_gm K).symm.toRingHom (AChart_gm K).symm.surjective

end EPIPaperISexticProj
