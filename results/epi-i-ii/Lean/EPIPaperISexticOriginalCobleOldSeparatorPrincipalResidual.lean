import EPICobleStrictTransformContraction
import EPIPaperISexticOriginalCobleReesSeparatorContraction

/-! At the actual original separator cut, a genuine double factor with
nonvanishing residual modulo the regular exceptional parameter generates
the actual closure ideal. No temporary normalization chart replaces it. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII
open scoped AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OriginalCobleOldSelectedCutRing
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K) :=
  Localization.Away (algebraMap (Poly₂ K) (OriginalCobleOldReesChartRing K t) s)

abbrev originalCobleOldSelectedCutMap
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K) :
    OriginalCobleOldReesChartRing K t →+* OriginalCobleOldSelectedCutRing K t s :=
  algebraMap _ _

abbrev originalCobleOldSelectedCutException
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K) :
    OriginalCobleOldSelectedCutRing K t s :=
  originalCobleOldSelectedCutMap K t s (originalCobleOldReesChartCoeff K t)

abbrev originalCobleOldSelectedCutSextic
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K) :
    OriginalCobleOldSelectedCutRing K t s :=
  originalCobleOldSelectedCutMap K t s (originalCobleOldReesSexticPullback K t)

theorem originalCobleOldReesStrictTransformIdeal_separator_principal
    (t : actualReesIndex (OriginalCobleOldCoordinateCenter K)) (s : Poly₂ K)
    (g : OriginalCobleOldSelectedCutRing K t s)
    (hu : IsRegular (originalCobleOldSelectedCutException K t s))
    (hp : (Ideal.span ({originalCobleOldSelectedCutException K t s} :
      Set (OriginalCobleOldSelectedCutRing K t s))).IsPrime)
    (hg : g ∉ Ideal.span ({originalCobleOldSelectedCutException K t s} :
      Set (OriginalCobleOldSelectedCutRing K t s)))
    (hF : originalCobleOldSelectedCutSextic K t s =
      (originalCobleOldSelectedCutException K t s)^2 * g) :
    (((originalCobleStrictTransformIdeal K).ideal (originalCobleOldReesAffineOpen K t)).map
      (originalCobleOldReesBaseSections K t).hom).map (originalCobleOldSelectedCutMap K t s) =
        Ideal.span ({g} : Set (OriginalCobleOldSelectedCutRing K t s)) := by
  let S := OriginalCobleOldSelectedCutRing K t s
  let u := originalCobleOldSelectedCutException K t s
  let F := originalCobleOldSelectedCutSextic K t s
  let P : Ideal S := Ideal.span {u}
  let _ : P.IsPrime := hp
  let _ : IsDomain (S ⧸ P) := inferInstance
  have hq : (Ideal.Quotient.mk P g : S ⧸ P) ≠ 0 :=
    fun h => hg (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hReg : IsRegular (Ideal.Quotient.mk (Ideal.span ({u} : Set S)) g) :=
    IsRegular.of_ne_zero hq
  exact (originalCobleOldReesStrictTransformIdeal_separator_contract K t s).trans
    (EPI.CobleStrictTransformContraction.principal_total_transform_contract u g F hu hReg hF)

end EPIPaperISexticProj.E0AlgebraicSpecialization
