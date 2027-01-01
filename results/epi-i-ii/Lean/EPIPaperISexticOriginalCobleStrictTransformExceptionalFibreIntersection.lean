import EPIPaperISexticOriginalCobleActualStrictTransformMarkedFibre

/-! Pass the actual Γ fibre over the original marked K-point of Q to the
scheme-theoretic intersection with the genuine old-arm fibre over the same
plane mark. No replacement Rees chart and no conclusion about W. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private theorem postcompose_mono_pullback {P X Y Z W : Scheme.{u}}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (q : Z ⟶ W) [Mono q]
    (H : IsPullback a b f g) : IsPullback a b (f ≫ q) (g ≫ q) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · exact (Category.assoc a f q).symm.trans
      ((congrArg (fun k => k ≫ q) H.w).trans (Category.assoc b g q))
  · intro T r s ha hb
    exact H.hom_ext ha hb
  · intro T s t e
    have e' : s ≫ f = t ≫ g := (cancel_mono q).mp
      ((Category.assoc s f q).trans (e.trans (Category.assoc t g q).symm))
    exact ⟨H.lift s t e', H.lift_fst s t e', H.lift_snd s t e'⟩

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleGluedOldMarkedPlaneFieldPoint (i : ActualE0PairIndex) :=
  originalY0MarkedFieldPoint K i ≫ literalSexticOriginalQuotientToPlane K

abbrev OriginalCobleGluedOldUnderlyingExceptionalFibre (i : ActualE0PairIndex) :=
  pullback (originalCobleGluedOldProjection K) (originalCobleGluedOldMarkedPlaneFieldPoint K i)

def originalCobleStrictTransformExceptionalIntersectionIso (i : ActualE0PairIndex) :
    Spec (CommRingCat.of (K × K)) ≅ pullback
      (originalCobleActualStrictTransformInclusion K)
      (pullback.fst (originalCobleGluedOldProjection K)
        (originalCobleGluedOldMarkedPlaneFieldPoint K i)) := by
  let S := OriginalCobleActualStrictTransform K
  let Y := OriginalCobleGluedOldArm K
  let Q := LiteralSexticQuotientProj K
  let P := EPIPaperI.ActualPlaneChartZero.NativeScheme.originalPlane K
  let h : S ⟶ Q := originalCobleActualStrictTransformToCurve K
  let y : S ⟶ Y := originalCobleActualStrictTransformInclusion K
  let π := originalCobleGluedOldProjection K
  let q := literalSexticOriginalQuotientToPlane K
  let m : Spec (CommRingCat.of K) ⟶ Q := originalY0MarkedFieldPoint K i
  let e := Spec.map (CommRingCat.ofHom (originalAMarkedFibreDiagonal K))
  let _ : IsClosedImmersion q := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  let hv := originalCobleActualStrictTransform_markedFibre_cartesian K i
  let v := Classical.choose hv
  have H := Classical.choose_spec hv
  let u := Spec.map (CommRingCat.ofHom (originalAMarkedPairEval K i).toRingHom) ≫ v
  have H' : IsPullback u e h m := H
  have ho : h ≫ q = y ≫ π := originalCobleActualStrictTransformToCurve_over_plane K
  have HP : IsPullback u e (y ≫ π) (m ≫ q) :=
    (congrArg (fun z : S ⟶ P => IsPullback u e z (m ≫ q)) ho).mp
      (postcompose_mono_pullback q H')
  let x : Spec (CommRingCat.of (K × K)) ⟶ pullback π (m ≫ q) :=
    pullback.lift (u ≫ y) e ((Category.assoc u y π).trans HP.w)
  have hx : x ≫ pullback.snd π (m ≫ q) = e :=
    pullback.lift_snd _ _ _
  have hy : x ≫ pullback.fst π (m ≫ q) = u ≫ y :=
    pullback.lift_fst _ _ _
  have HT : IsPullback (x ≫ pullback.snd π (m ≫ q)) u (m ≫ q) (y ≫ π) :=
    (congrArg (fun z => IsPullback z u (m ≫ q) (y ≫ π)) hx).mpr HP.flip
  have HC : IsPullback x u (pullback.fst π (m ≫ q)) y :=
    HT.of_right hy (IsPullback.of_hasPullback π (m ≫ q)).flip
  exact HC.flip.isoPullback

end EPIPaperISexticProj.E0AlgebraicSpecialization
