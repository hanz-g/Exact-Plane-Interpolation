import EPIPaperICobleSecondNativeExceptionalOverlapGeometry

/-! Glue target on one genuine affine-base Rees model: the pullback of
its actual projective projection along Spec(A/I) -> Spec A, not a second
exceptional object chosen from chartwise quotients. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII

universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

abbrev nativeExceptionalCentreArrow :
    Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

abbrev NativeExceptionalFibre :=
  pullback (reesProjToBaseSpec I) (nativeExceptionalCentreArrow I)

abbrev nativeExceptionalFibreToProj : NativeExceptionalFibre I ⟶ Proj (reesAlgebra.grade I) :=
  pullback.fst (reesProjToBaseSpec I) (nativeExceptionalCentreArrow I)

abbrev nativeExceptionalFibreToCentre :
    NativeExceptionalFibre I ⟶ Spec (CommRingCat.of (A ⧸ I)) :=
  pullback.snd (reesProjToBaseSpec I) (nativeExceptionalCentreArrow I)

/-- The map from the actual native principal quotient into the fixed
scheme-theoretic exceptional fibre of the very same projection. -/
def nativeExceptionalFibreChart (t : actualReesIndex I) :
    Spec (CommRingCat.of (nativeExceptionalChartRing I t)) ⟶ NativeExceptionalFibre I :=
  pullback.lift
    (Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient I t)) ≫ ambientNativeChartArrow I t)
    (Spec.map (CommRingCat.ofHom (nativeExceptionalChartBase I t)))
    ((Category.assoc _ _ _).trans (nativeExceptionalChart_isPullback I t).w)

theorem nativeExceptionalFibreChart_proj (t : actualReesIndex I) :
    nativeExceptionalFibreChart I t ≫ nativeExceptionalFibreToProj I =
      Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient I t)) ≫ ambientNativeChartArrow I t :=
  pullback.lift_fst _ _ _

theorem nativeExceptionalFibreChart_centre (t : actualReesIndex I) :
    nativeExceptionalFibreChart I t ≫ nativeExceptionalFibreToCentre I =
      Spec.map (CommRingCat.ofHom (nativeExceptionalChartBase I t)) :=
  pullback.lift_snd _ _ _

/-- Each native quotient chart is the actual restriction of one and the
same exceptional fibre along the ambient degree-one open immersion. -/
theorem nativeExceptionalFibreChart_cartesian (t : actualReesIndex I) :
    IsPullback (nativeExceptionalFibreChart I t)
      (Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient I t)))
      (nativeExceptionalFibreToProj I) (ambientNativeChartArrow I t) := by
  let q := Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient I t))
  let j := ambientNativeChartArrow I t
  let p := reesProjToBaseSpec I
  let c := nativeExceptionalCentreArrow I
  let f := nativeExceptionalFibreChart I t
  let b := nativeExceptionalFibreToCentre I
  let Φ (k : Spec (CommRingCat.of (nativeExceptionalChartRing I t)) ⟶
      Spec (CommRingCat.of (A ⧸ I))) : Prop :=
    IsPullback k q c (j ≫ p)
  have hs : Φ (Spec.map (CommRingCat.ofHom (nativeExceptionalChartBase I t))) :=
    (nativeExceptionalChart_isPullback I t).flip
  have ht : Φ (f ≫ b) :=
    (congrArg Φ (nativeExceptionalFibreChart_centre I t)).mpr hs
  exact IsPullback.of_right ht (nativeExceptionalFibreChart_proj I t)
    (IsPullback.of_hasPullback p c).flip

end EPIPaperI.CobleSecondBlowupChart
