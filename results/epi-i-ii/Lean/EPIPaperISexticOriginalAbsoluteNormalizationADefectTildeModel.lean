import EPIAffineTildeCokernelSupport
import EPIPaperISexticOriginalAbsoluteNormalizationADefectSectionsLength

/-! On the original A chart the original global defect restriction is the
tilde of the genuine affine normalization range quotient. Use the two
already established Γ readbacks directly, without reconstructing a
global affine-companion isIso instance for a large expression. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj

open E0AlgebraicSpecialization
open scoped OriginalANormalizationActions
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

set_option backward.isDefEq.respectTransparency false in
def originalNormalizationADefectTildeIso :
    tilde (ModuleCat.of (AffineImageRing K) (OriginalANormalizationCokernelR K)) ≅
      originalNormalizationARestrictedDefect K := by
  let R := CommRingCat.of (AffineImageRing K)
  let I := ModuleCat.of (AffineImageRing K) (OriginalANormalizationCokernelR K)
  let j := originalY0SpecInclusion K
  let η := literalOriginalAbsNormalizationModuleArrow K
  let D := originalNormalizationARestrictedDefect K
  let a := originalNormalizationARestrictedArrow K
  let G := moduleSpecΓFunctor (R := R)
  let F := tilde.functor R
  let se : G.obj D ≅ cokernel (G.map a) := originalNormalizationA_defectSectionsCokernelIso K
  let qe : G.obj D ≅ I := originalNormalizationADefectSectionsIsoRangeQuotient K
  let ae : F.obj (cokernel (G.map a)) ≅ cokernel a :=
    EPI.AffineTildeCokernelSupport.tildeCokernelIso
      (R := R) a (originalNormalizationA_restrictedUnit_fromTildeIsIso K)
        (originalNormalizationA_restrictedPushforward_fromTildeIsIso K)
  let re : D ≅ cokernel a := EPI.AffineTildeCokernelSupport.restrictCokernelIso j η
  exact F.mapIso (qe.symm ≪≫ se) ≪≫ ae ≪≫ re.symm

end EPIPaperISexticProj
