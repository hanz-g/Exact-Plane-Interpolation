import EPIPaperISexticOriginalCobleReesTotalSexticIdeal

/-! On the literal localization of the actual original left Rees
chart at the actual exceptional coefficient, the punctured pulled
sextic ideal is exactly the scalar extension of the total equation. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))

theorem originalCobleOldReesLocalizedSextic_comap :
    ((((literalSexticOriginalQuotientToPlane K).ker.comap
      (originalCobleGluedOldProjection K)).comap
        (originalCobleOldPuncturedLeg K)).comap (originalCobleOldReesLocalizedToPuncture K t)) =
      Scheme.IdealSheafData.ofIdealTop
        (((Ideal.span (Set.singleton (originalCobleOldReesSexticPullback K t))).map
          (originalCobleOldReesLocalizationMap K t)).map
            (Scheme.ΓSpecIso (CommRingCat.of (OriginalCobleOldReesChartLocalized K t))).inv.hom) := by
  let J := (literalSexticOriginalQuotientToPlane K).ker.comap (originalCobleGluedOldProjection K)
  let j := originalCobleOldPuncturedLeg K
  let z := originalCobleOldReesLocalizedToPuncture K t
  let a := originalCobleOldReesAffineToGlued K t
  let ℓ := originalCobleOldReesLocalizationArrow K t
  let A := CommRingCat.of (OriginalCobleOldReesChartRing K t)
  let B := CommRingCat.of (OriginalCobleOldReesChartLocalized K t)
  let P : Ideal (OriginalCobleOldReesChartRing K t) :=
    Ideal.span (Set.singleton (originalCobleOldReesSexticPullback K t))
  let ρ : A ⟶ B := CommRingCat.ofHom (originalCobleOldReesLocalizationMap K t)
  calc
    (J.comap j).comap z = J.comap (z ≫ j) := (Scheme.IdealSheafData.comap_comp J z j).symm
    _ = J.comap (ℓ ≫ a) := congrArg (fun f => J.comap f)
      (originalCobleOldReesLocalizedToPuncture_fac K t)
    _ = (J.comap a).comap ℓ := Scheme.IdealSheafData.comap_comp J ℓ a
    _ = (Scheme.IdealSheafData.ofIdealTop (P.map (Scheme.ΓSpecIso A).inv.hom)).comap ℓ :=
      congrArg (fun L : (Spec A).IdealSheafData => L.comap ℓ)
        (originalCobleOldReesTotalSexticIdeal K t)
    _ = _ := Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv ρ P

end EPIPaperISexticProj.E0AlgebraicSpecialization
