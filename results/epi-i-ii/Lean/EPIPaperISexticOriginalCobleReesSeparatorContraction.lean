import EPICobleSeparatorContraction
import EPIPaperISexticOriginalCobleReesSexticContraction

/-! The actual closure ideal of the original punctured sextic, restricted to
a separator cut of the actual ten-center old Rees chart. Both localizations
use the same original coefficients, and the assertion is unconditional. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII EPI.CobleSeparatorContraction
open EPIPaperI.ActualPlaneChartZero
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleOldReesStrictTransformIdeal_separator_contract
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K) :
    let R := OriginalCobleOldReesChartRing K t
    let S := Localization.Away (algebraMap (Poly₂ K) R s)
    let α := algebraMap R S
    let u := originalCobleOldReesChartCoeff K t
    let F := originalCobleOldReesSexticPullback K t
    let ρ := algebraMap S (Localization.Away (α u))
    (((originalCobleStrictTransformIdeal K).ideal (originalCobleOldReesAffineOpen K t)).map
      (originalCobleOldReesBaseSections K t).hom).map α =
      ((Ideal.span ({α F} : Set S)).map ρ).comap ρ := by
  let R := OriginalCobleOldReesChartRing K t
  let a : R := algebraMap (Poly₂ K) R s
  let S := Localization.Away a
  let α : R →+* S := algebraMap R S
  let u := originalCobleOldReesChartCoeff K t
  let F := originalCobleOldReesSexticPullback K t
  let I : Ideal R := Ideal.span {F}
  have hΓ :
      ((originalCobleStrictTransformIdeal K).ideal (originalCobleOldReesAffineOpen K t)).map
        (originalCobleOldReesBaseSections K t).hom = exceptionalContraction u I :=
    originalCobleOldReesStrictTransformIdeal_contract_total K t
  have hspan : I.map α = Ideal.span ({α F} : Set S) := by
    change (Ideal.span ({F} : Set R)).map α = _
    rw [Ideal.map_span, Set.image_singleton]
  change (((originalCobleStrictTransformIdeal K).ideal (originalCobleOldReesAffineOpen K t)).map
      (originalCobleOldReesBaseSections K t).hom).map α =
      exceptionalContraction (α u) (Ideal.span ({α F} : Set S))
  exact (congrArg (Ideal.map α) hΓ).trans
    ((exceptionalContraction_map_separator u a I).trans
      (congrArg (exceptionalContraction (α u)) hspan))

end EPIPaperISexticProj.E0AlgebraicSpecialization
