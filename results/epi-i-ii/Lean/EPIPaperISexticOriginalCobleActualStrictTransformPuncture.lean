import EPIPaperISexticOriginalCobleActualStrictTransformToCurve

/-! The original punctured sextic is the Cartesian restriction of the
actual schematic strict transform to the original puncture in Y*. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleStrictTransformPuncture_isPullback :
    IsPullback (originalCoblePuncturedSexticInclusion K)
      (originalCoblePuncturedSexticToOld K).toImage
      (originalCobleOldPuncturedLeg K) (originalCobleActualStrictTransformInclusion K) := by
  let I := originalCobleStrictTransformIdeal K
  let r := originalCoblePuncturedSexticToOld K
  let s := originalCoblePuncturedSexticInclusion K
  let i := originalCobleOldPuncturedLeg K
  let j := originalCobleActualStrictTransformInclusion K
  let q := literalSexticOriginalQuotientToPlane K
  let π := originalCobleGluedOldProjection K
  let p := pullback.fst i j
  let _ : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion I.subschemeι)
  let _ : IsClosedImmersion s := originalCoblePuncturedSexticInclusion_isClosed K
  let _ : IsClosedImmersion p := inferInstanceAs (IsClosedImmersion (pullback.fst i j))
  have hcomm : s ≫ i = r.toImage ≫ j := r.toImage_imageι.symm
  let a : OriginalCoblePuncturedSextic K ⟶ pullback i j := pullback.lift s r.toImage hcomm
  have hFst : a ≫ p = s := pullback.lift_fst _ _ _
  have hSnd : a ≫ pullback.snd i j = r.toImage := pullback.lift_snd _ _ _
  have hP : p.ker = I.comap i :=
    (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j i).trans
      (congrArg (fun L : (OriginalCobleGluedOldArm K).IdealSheafData => L.comap i) I.ker_subschemeι)
  have hS : s.ker = (q.ker.comap π).comap i := originalCoblePuncturedSexticInclusion_ker K
  have hJ : I.comap i = (q.ker.comap π).comap i :=
    originalCobleStrictTransformIdeal_restrict_eq_pulled K
  have ha : IsIso a := IsClosedImmersion.isIso_of_ker_eq s p a hFst
    (hS.trans (hP.trans hJ).symm)
  let e : OriginalCoblePuncturedSextic K ≅ pullback i j := @asIso Scheme _ _ _ a ha
  exact IsPullback.of_iso_pullback ⟨hcomm⟩ e hFst hSnd

theorem originalCoblePuncturedSexticToActualStrictTransform_isOpenImmersion :
    IsOpenImmersion (originalCoblePuncturedSexticToOld K).toImage :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (originalCobleStrictTransformPuncture_isPullback K)
    (inferInstance : IsOpenImmersion (originalCobleOldPuncturedOpen K).ι)

end EPIPaperISexticProj.E0AlgebraicSpecialization
