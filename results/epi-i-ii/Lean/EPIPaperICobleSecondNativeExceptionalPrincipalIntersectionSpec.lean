import EPIPaperICobleSecondNativeExceptionalPrincipalIntersection

/-! The intersection of the two real open charts in one fixed
exceptional fibre is the spectrum of the localization at the
actual reduced ratio, with the canonical first projection readback. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open scoped AlgebraicGeometry
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

abbrev nativeExceptionalLeftRatioLocalArrow :
    Spec (CommRingCat.of (Localization.Away
      (nativeExceptionalChartQuotient I t (reesChartRatio I t s)))) ⟶
      Spec (CommRingCat.of (nativeExceptionalChartRing I t)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (nativeExceptionalChartRing I t)
    (Localization.Away (nativeExceptionalChartQuotient I t (reesChartRatio I t s)))))

theorem nativeExceptionalFibre_intersection_leftSpecIso :
    ∃ e : pullback (nativeExceptionalFibreChart I t) (nativeExceptionalFibreChart I s) ≅
      Spec (CommRingCat.of (Localization.Away
        (nativeExceptionalChartQuotient I t (reesChartRatio I t s)))),
      e.hom ≫ nativeExceptionalLeftRatioLocalArrow I t s =
        pullback.fst (nativeExceptionalFibreChart I t) (nativeExceptionalFibreChart I s) := by
  let B := nativeExceptionalChartRing I t
  let z : B := nativeExceptionalChartQuotient I t (reesChartRatio I t s)
  let f := nativeExceptionalFibreChart I t
  let g := nativeExceptionalFibreChart I s
  let h := pullback.fst f g
  let l := nativeExceptionalLeftRatioLocalArrow I t s
  have hG : IsOpenImmersion g := nativeExceptionalFibreChart_openImmersion I s
  have hH : IsOpenImmersion h := by
    change IsOpenImmersion (pullback.fst f g)
    infer_instance
  have hL : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of B) z
  have hPull : Set.range h = (f ⁻¹ᵁ g.opensRange : Set ↥(Spec (CommRingCat.of B))) :=
    IsOpenImmersion.range_pullbackFst g f
  have hPre : f ⁻¹ᵁ g.opensRange = PrimeSpectrum.basicOpen z :=
    nativeExceptionalFibreChart_preimage_other_isRatio I t s
  have hLoc : l.opensRange = PrimeSpectrum.basicOpen z :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of B) z
  let sets := fun V : (Spec (CommRingCat.of B)).Opens => (V : Set ↥(Spec (CommRingCat.of B)))
  have hR : Set.range h = Set.range l :=
    hPull.trans ((congrArg sets hPre).trans (congrArg sets hLoc).symm)
  let e := IsOpenImmersion.isoOfRangeEq h l hR
  exact ⟨e,IsOpenImmersion.isoOfRangeEq_hom_fac h l hR⟩

end EPIPaperI.CobleSecondBlowupChart
