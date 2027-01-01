import EPIPaperISexticOriginalCobleOldArmComplement
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The original sextic off the ten old marks, on the exact native old arm.
The ideal of the schematic closure of this actual open part is the strict
transform ideal. Its restriction as a closure is handled separately. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleOldPuncturedOpen : (OriginalCobleGluedOldArm K).Opens :=
  (originalCobleGluedOldProjection K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K

abbrev originalCobleOldPuncturedLeg :=
  (originalCobleOldPuncturedOpen K).ι

abbrev OriginalCoblePuncturedSextic :=
  pullback (originalCobleOldPuncturedLeg K ≫ originalCobleGluedOldProjection K)
    (literalSexticOriginalQuotientToPlane K)

abbrev originalCoblePuncturedSexticInclusion :
    OriginalCoblePuncturedSextic K ⟶
      Scheme.Opens.toScheme (X := OriginalCobleGluedOldArm K) (originalCobleOldPuncturedOpen K) :=
  pullback.fst (originalCobleOldPuncturedLeg K ≫ originalCobleGluedOldProjection K)
    (literalSexticOriginalQuotientToPlane K)

abbrev originalCoblePuncturedSexticToOld :
    OriginalCoblePuncturedSextic K ⟶ OriginalCobleGluedOldArm K :=
  originalCoblePuncturedSexticInclusion K ≫ originalCobleOldPuncturedLeg K

/-- The actual strict transform: the schematic image of the original sextic
pulled back off all original centers, included into this same old arm. -/
def originalCobleStrictTransformIdeal : (OriginalCobleGluedOldArm K).IdealSheafData :=
  (originalCoblePuncturedSexticToOld K).ker

theorem originalCoblePuncturedSexticInclusion_isClosed :
    IsClosedImmersion (originalCoblePuncturedSexticInclusion K) := by
  let q := literalSexticOriginalQuotientToPlane K
  let r := originalCobleOldPuncturedLeg K ≫ originalCobleGluedOldProjection K
  let _ : IsClosedImmersion q := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  exact (inferInstance : IsClosedImmersion (pullback.fst r q))

/-- Scheme-theoretic kernel, not just the support of the finite labels. -/
theorem originalCoblePuncturedSexticInclusion_ker :
    (originalCoblePuncturedSexticInclusion K).ker =
      ((literalSexticOriginalQuotientToPlane K).ker.comap
        (originalCobleGluedOldProjection K)).comap (originalCobleOldPuncturedLeg K) := by
  let q := literalSexticOriginalQuotientToPlane K
  let j := originalCobleOldPuncturedLeg K
  let π := originalCobleGluedOldProjection K
  let _ : IsClosedImmersion q := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  exact (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion q (j ≫ π)).trans
    (Scheme.IdealSheafData.comap_comp q.ker j π)

end EPIPaperISexticProj.E0AlgebraicSpecialization
