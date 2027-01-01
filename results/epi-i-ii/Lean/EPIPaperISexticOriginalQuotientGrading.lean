import EPIPaperISexticOriginalProjectiveIdeal
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import Mathlib.RingTheory.GradedAlgebra.RingHom

/-! Descend exactly the original plane grading through the original homogeneous substitution
kernel. No change of carrier, ideal, quotient map, plane coordinates, or field. -/
noncomputable section

namespace EPIPaperISexticProj

attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

def literalSexticHomogeneousProjectiveIdeal : HomogeneousIdeal (planeGrade K) :=
  ⟨literalSexticProjectiveIdeal K, literalSexticProjectiveIdeal_homogeneous K⟩

theorem literalSexticHomogeneousProjectiveIdeal_toIdeal :
    (literalSexticHomogeneousProjectiveIdeal K).toIdeal = literalSexticProjectiveIdeal K := rfl

abbrev literalSexticQuotientPiece (n : ℕ) : Submodule K (SexticLiteralQuot K) :=
  (literalSexticHomogeneousProjectiveIdeal K).quotientGrading n

theorem literalSexticQuotientPiece_mem_iff (n : ℕ) (x : SexticLiteralQuot K) :
    x ∈ literalSexticQuotientPiece K n ↔
      ∃ p : SexticPlanePoly K, p ∈ planeGrade K n ∧
        literalSexticProjectiveQuotient K p = x :=
  TauCeti.GradedAlgebra.mem_quotientPiece_iff (planeGrade K) (literalSexticProjectiveIdeal K)

def literalSexticGradedQuotientHom :
    planeGrade K →+*ᵍ literalSexticQuotientPiece K where
  toRingHom := literalSexticProjectiveQuotient K
  map_mem := by
    intro n p hp
    exact (literalSexticQuotientPiece_mem_iff K n _).mpr ⟨p, hp, rfl⟩

theorem literalSexticGradedQuotientHom_toRingHom :
    (literalSexticGradedQuotientHom K).toRingHom = literalSexticProjectiveQuotient K := rfl

theorem literalSexticGradedQuotientHom_surjective :
    Function.Surjective (literalSexticGradedQuotientHom K) := by
  change Function.Surjective (Ideal.Quotient.mk (literalSexticProjectiveIdeal K))
  exact Ideal.Quotient.mk_surjective

theorem literalSexticGradedQuotientHom_Y (i : Fin 3) :
    literalSexticGradedQuotientHom K (planeY K i) ∈ literalSexticQuotientPiece K 1 :=
  (literalSexticGradedQuotientHom K).map_mem (planeY_grade K i)

end EPIPaperISexticProj
