import EPIPaperISexticOriginalCobleStrictTransformRestriction
import EPIPaperISexticOriginalCobleExceptionalOffCenter
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The Cartier multiplicity formula restricted to the genuine puncture.
Here the actual exceptional ideal is the unit, and the actual strict
transform is the actual pulled sextic ideal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleOldExceptional_comap_actual_puncture :
    (originalCobleOldExceptionalIdeal K).comap (originalCobleOldPuncturedLeg K) = ⊤ := by
  apply (comap_eq_top_iff _ _).mpr
  rw [originalCobleOldExceptional_complement K]
  let U := originalCobleOldPuncturedOpen K
  change U.ι ⁻¹ᵁ U = ⊤
  exact (congrArg (fun V : (OriginalCobleGluedOldArm K).Opens => U.ι ⁻¹ᵁ V)
    U.opensRange_ι).symm.trans (Scheme.Hom.preimage_opensRange U.ι)

theorem originalCobleOld_total_eq_exceptional_sq_strict_on_actual_puncture :
    ((literalSexticOriginalQuotientToPlane K).ker.comap
      (originalCobleGluedOldProjection K)).comap (originalCobleOldPuncturedLeg K) =
    (((originalCobleOldExceptionalIdeal K)^2) * originalCobleStrictTransformIdeal K).comap
      (originalCobleOldPuncturedLeg K) := by
  rw [comap_mul, comap_pow, originalCobleOldExceptional_comap_actual_puncture K,
    ← one_eq_top, one_pow, one_mul]
  exact (originalCobleStrictTransformIdeal_restrict_eq_pulled K).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
