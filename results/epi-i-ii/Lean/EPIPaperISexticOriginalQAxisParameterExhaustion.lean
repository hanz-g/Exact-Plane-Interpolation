import EPIPaperISexticOriginalQAxisOpenDispatch
import EPIPaperISexticOriginalBCAxisParameterImage

/-! The same two off-A points of the original sextic. This point-level
comparison is independent of the regularity of either axis stalk. -/
noncomputable section
open AlgebraicGeometry
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem originalQOffY0_iff_two_parameter_images_for_normalization (x : LiteralSexticQuotientProj K) :
    x ∉ literalSexticQuotientY0Open K ↔
      x = originalQAxisParameterPoint K (1 : Fin 3) (by decide) ∨
        x = originalQAxisParameterPoint K (2 : Fin 3) (by decide) := by
  constructor
  · intro hx
    rcases originalQOffY0_axisOpenCases K x hx with hB | hC
    · apply Or.inl
      apply originalQAxisPoint_eq_parameter K (1 : Fin 3) (by decide) x hB.1
      intro j hj
      rcases ((show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j) with rfl | rfl | rfl
      · exact hx
      · exact (hj rfl).elim
      · exact hB.2
    · apply Or.inr
      apply originalQAxisPoint_eq_parameter K (2 : Fin 3) (by decide) x hC.1
      intro j hj
      rcases ((show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j) with rfl | rfl | rfl
      · exact hx
      · exact hC.2
      · exact (hj rfl).elim
  · rintro (rfl | rfl)
    · exact originalQAxisParameterPoint_notInOtherChart K (1 : Fin 3) (by decide) 0 (by decide)
    · exact originalQAxisParameterPoint_notInOtherChart K (2 : Fin 3) (by decide) 0 (by decide)

end EPIPaperISexticProj.E0AlgebraicSpecialization
