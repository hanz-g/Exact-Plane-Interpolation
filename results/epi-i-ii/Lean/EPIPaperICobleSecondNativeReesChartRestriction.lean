import EPIPaperICobleSecondNativeReesSectionGradedMap
import EPIPaperICobleSecondNativeExceptionalOverlapGeometry
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-! Restriction of the *actual* native degree-one Rees chart induced by
a ring restriction and the corresponding denominator. Its coefficient
and ratio readbacks are the literal homogeneous fractions of the same
Rees graded map, and the spectrum square uses the actual chart arrows. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory HomogeneousLocalization BiranII
open scoped AlgebraicGeometry Polynomial
universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (f : A →+* B) (I : Ideal A) (J : Ideal B) (hI : I.map f≤J)
variable (t : actualReesIndex I) (s : actualReesIndex J)
private abbrev F := nativeReesSectionGradedMap f hI

theorem nativeReesSectionGradedMap_actualMonomial (ht : f t.val=s.val) :
    F f I J hI (actualReesMonomial I t)=actualReesMonomial J s := by
  apply Subtype.ext
  change (Polynomial.monomial 1 t.val).map f=Polynomial.monomial 1 s.val
  exact (Polynomial.map_monomial (n := 1) (a := t.val) f).trans (congrArg (Polynomial.monomial 1) ht)

private theorem nativeReesSectionGradedMap_actualCoefficients (a : A) :
    F f I J hI (algebraMap A (reesAlgebra I) a)=algebraMap B (reesAlgebra J) (f a) := by
  apply Subtype.ext
  change (Polynomial.C a).map f=Polynomial.C (f a)
  exact Polynomial.map_C f

/-- Exact literal carrier of the original actualReesChart. -/
def nativeReesChartRestriction (ht : f t.val=s.val) :
    Away (reesAlgebra.grade I) (actualReesMonomial I t) →+*
      Away (reesAlgebra.grade J) (actualReesMonomial J s) :=
  (Away.equivOfEq (R := B) (reesAlgebra.grade J)
      (nativeReesSectionGradedMap_actualMonomial f I J hI t s ht)).toRingHom.comp
    (Away.map (F f I J hI) (actualReesMonomial I t))

private theorem actualReesRatio_mk
    {C : Type u} [CommRing C] (L : Ideal C) (a b : actualReesIndex L) :
    reesChartRatio L a b = (show actualReesChart L a from
      Away.mk (reesAlgebra.grade L) (reesAlgebra.monomialDegreeOne_mem_grade a.property.1) 1
        (actualReesMonomial L b) (by simpa only [one_nsmul] using
          reesAlgebra.monomialDegreeOne_mem_grade b.property.1)) := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers (actualReesMonomial L a))
  simp only [reesChartRatio,Away.isLocalizationElem,pow_one]

theorem nativeReesChartRestriction_ratio (ht : f t.val=s.val)
    (g : actualReesIndex I) (g' : actualReesIndex J) (hg : f g.val=g'.val) :
    nativeReesChartRestriction f I J hI t s ht (reesChartRatio I t g) =
      reesChartRatio J s g' := by
  let htI := reesAlgebra.monomialDegreeOne_mem_grade t.property.1
  let hgI := reesAlgebra.monomialDegreeOne_mem_grade g.property.1
  let htJ := reesAlgebra.monomialDegreeOne_mem_grade s.property.1
  let hgJ := reesAlgebra.monomialDegreeOne_mem_grade g'.property.1
  rw [actualReesRatio_mk I t g,actualReesRatio_mk J s g']
  change (Away.equivOfEq (R := B) (reesAlgebra.grade J)
      (nativeReesSectionGradedMap_actualMonomial f I J hI t s ht))
    (Away.map (F f I J hI) (actualReesMonomial I t)
      (Away.mk (reesAlgebra.grade I) htI 1 (actualReesMonomial I g) hgI)) =
    Away.mk (reesAlgebra.grade J) htJ 1 (actualReesMonomial J g') hgJ
  rw [Away.map_mk,Away.equivOfEq_mk]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk,Away.val_mk]
  exact congrArg (fun z => Localization.mk z _)
    (nativeReesSectionGradedMap_actualMonomial f I J hI g g' hg)

theorem nativeReesChartRestriction_coeff (ht : f t.val=s.val) (a : A) :
    nativeReesChartRestriction f I J hI t s ht (algebraMap A (actualReesChart I t) a) =
      algebraMap B (actualReesChart J s) (f a) := by
  let htI := reesAlgebra.monomialDegreeOne_mem_grade t.property.1
  let htJ := reesAlgebra.monomialDegreeOne_mem_grade s.property.1
  change nativeReesChartRestriction f I J hI t s ht
      (algebraMap A (Away (reesAlgebra.grade I) (actualReesMonomial I t)) a) =
    algebraMap B (Away (reesAlgebra.grade J) (actualReesMonomial J s)) (f a)
  rw [← Away.mk_zero_eq_algebraMap (𝒜 := reesAlgebra.grade I) htI a,
      ← Away.mk_zero_eq_algebraMap (𝒜 := reesAlgebra.grade J) htJ (f a)]
  unfold nativeReesChartRestriction
  simp only [RingHom.comp_apply,RingEquiv.coe_toRingHom,AlgEquiv.coe_toRingEquiv,
    Away.map_mk,Away.equivOfEq_mk]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk,Away.val_mk]
  exact congrArg (fun z => Localization.mk z _) (nativeReesSectionGradedMap_actualCoefficients f I J hI a)

private theorem native_rees_away_denominator_transport
    {a b : reesAlgebra J} (h : a=b)
    (ha : a∈reesAlgebra.grade J 1) (hb : b∈reesAlgebra.grade J 1) :
    Spec.map (CommRingCat.ofHom (Away.equivOfEq (R := B) (reesAlgebra.grade J) h).toRingHom) ≫
      Proj.awayι (reesAlgebra.grade J) a ha Nat.one_pos =
      Proj.awayι (reesAlgebra.grade J) b hb Nat.one_pos := by
  subst b
  simp [Away.equivOfEq,Spec.map_id]

theorem nativeReesChartRestriction_square (ht : f t.val=s.val)
    (hR : HomogeneousIdeal.irrelevant (reesAlgebra.grade J) ≤
      (HomogeneousIdeal.irrelevant (reesAlgebra.grade I)).map (F f I J hI)) :
    ambientNativeChartArrow J s ≫ Proj.map (F f I J hI) hR =
      Spec.map (CommRingCat.ofHom (nativeReesChartRestriction f I J hI t s ht)) ≫
        ambientNativeChartArrow I t := by
  let htI := reesAlgebra.monomialDegreeOne_mem_grade t.property.1
  let htJ := reesAlgebra.monomialDegreeOne_mem_grade s.property.1
  let e := nativeReesSectionGradedMap_actualMonomial f I J hI t s ht
  have he := native_rees_away_denominator_transport J e (GradedRingHom.map_mem _ htI) htJ
  change Proj.awayι (reesAlgebra.grade J) (actualReesMonomial J s) htJ Nat.one_pos ≫
      Proj.map (F f I J hI) hR =
    Spec.map (CommRingCat.ofHom (nativeReesChartRestriction f I J hI t s ht)) ≫
      Proj.awayι (reesAlgebra.grade I) (actualReesMonomial I t) htI Nat.one_pos
  rw [← he,Category.assoc,Proj.awayι_comp_map,← Spec.map_comp_assoc,← CommRingCat.ofHom_comp]
  rfl

end EPIPaperI.CobleSecondBlowupChart
