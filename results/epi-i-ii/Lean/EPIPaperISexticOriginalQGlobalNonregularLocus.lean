import EPIPaperISexticOriginalY0NonregularLocus
import EPIPaperISexticOriginalAxisRegularParameterMatch

/-! Global nonregular locus of the actual Q. Only assemble the native
Y₀ result, the genuine off-Y₀ dispatcher, endpoint rigidity, and the
regularity of the very same two parameter-image stalks. -/
noncomputable section
open AlgebraicGeometry
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem originalQOffY0_iff_two_parameter_images (x : LiteralSexticQuotientProj K) :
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

variable [CharZero K]

theorem originalQOffY0_stalk_regular (x : LiteralSexticQuotientProj K)
    (hx : x ∉ literalSexticQuotientY0Open K) :
    IsRegularLocalRing ((LiteralSexticQuotientProj K).presheaf.stalk x) := by
  rcases (originalQOffY0_iff_two_parameter_images K x).mp hx with rfl | rfl
  · exact originalQAxisParameterPoint_stalk_regular K false
  · exact originalQAxisParameterPoint_stalk_regular K true

variable [IsAlgClosed K]

theorem originalQ_nonregular_iff_originalMarked (x : LiteralSexticQuotientProj K) :
    ¬ IsRegularLocalRing ((LiteralSexticQuotientProj K).presheaf.stalk x) ↔
      x ∈ Set.range (originalY0MarkedPoint K) := by
  constructor
  · intro hn
    by_cases hx : x ∈ literalSexticQuotientY0Open K
    · exact (originalY0_nonregular_iff_marked K x hx).mp hn
    · exact (hn (originalQOffY0_stalk_regular K x hx)).elim
  · rintro ⟨i, rfl⟩
    exact (originalY0TenNonregular K).2 i

theorem originalQ_nonregularLocus_eq_originalMarks :
    {x : LiteralSexticQuotientProj K |
      ¬ IsRegularLocalRing ((LiteralSexticQuotientProj K).presheaf.stalk x)} =
      Set.range (originalY0MarkedPoint K) :=
  Set.ext (originalQ_nonregular_iff_originalMarked K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
