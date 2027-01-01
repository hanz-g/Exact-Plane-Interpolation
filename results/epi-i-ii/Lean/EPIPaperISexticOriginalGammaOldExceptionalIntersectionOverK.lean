import EPIPaperISexticOriginalCobleStrictTransformExceptionalFibreIntersection

/-! Recover the coefficient morphism of the same true Γ∩Eᵢ. The prior
scheme isomorphism is retained byte-for-byte; the map is the actual
second pullback leg to the original marked Spec K, not a transported
structure chosen on an abstract two-point scheme. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OriginalGammaOldExceptionalIntersection (i : ActualE0PairIndex) :=
  pullback (originalCobleActualStrictTransformInclusion K)
    (pullback.fst (originalCobleGluedOldProjection K) (originalCobleGluedOldMarkedPlaneFieldPoint K i))

abbrev originalGammaOldExceptionalIntersectionToK (i : ActualE0PairIndex) :
    OriginalGammaOldExceptionalIntersection K i ⟶ Spec (CommRingCat.of K) :=
  pullback.snd (originalCobleActualStrictTransformInclusion K)
    (pullback.fst (originalCobleGluedOldProjection K) (originalCobleGluedOldMarkedPlaneFieldPoint K i)) ≫
    pullback.snd (originalCobleGluedOldProjection K) (originalCobleGluedOldMarkedPlaneFieldPoint K i)

theorem actual_Gamma_old_exceptional_intersection_iso_over_K (i : ActualE0PairIndex) :
    (originalCobleStrictTransformExceptionalIntersectionIso K i).hom ≫
      originalGammaOldExceptionalIntersectionToK K i =
      Spec.map (CommRingCat.ofHom (originalAMarkedFibreDiagonal K)) := by
  change (originalCobleStrictTransformExceptionalIntersectionIso K i).hom ≫
      (pullback.snd _ _ ≫ pullback.snd _ _) = _
  rw [← Category.assoc]
  unfold originalCobleStrictTransformExceptionalIntersectionIso
  dsimp only
  rw [IsPullback.isoPullback_hom_snd]
  exact pullback.lift_snd _ _ _

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
