import EPIPaperISexticOriginalCobleExceptionalOnEveryOldReesChart
import EPIPaperISexticOriginalCobleReesTotalSexticIdeal

/-! The exceptional ideal on the specified affine Rees chart of the old component follows from
the calculation on each such chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry BiranII
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleOldReesExceptionalIdeal_on_spec_chart
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) :
    (originalCobleOldExceptionalIdeal K).comap (originalCobleOldReesAffineToGlued K t) =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.singleton
        ((Scheme.ΓSpecIso (CommRingCat.of (OriginalCobleOldReesChartRing K t))).inv
          (originalCobleOldReesChartCoeff K t)))) :=
  originalCobleOldExceptionalIdeal_on_every_actualReesChart K t

end EPIPaperISexticProj.E0AlgebraicSpecialization
