import EPIPaperISexticOriginalCobleDVROldTwoArmOpenSite
import EPIPaperISexticOriginalCobleDVRFirstOverlapCut

/-! Descend the mixed cut by gluing over an open cover of the two specified Coble schemes. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane parameterization)
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open TwoOpenBase TwoOpenRees TwoOpenRelativeGlue OverOriginalPlane
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

abbrev originalCobleDVRRightArmCut : Scheme.Opens.toScheme (X := originalPlane K)
    (centerComplement (originalCobleOldCenterIdeal K)) ⟶
    Scheme.Opens.toScheme (X := originalCobleDVRPlane K) (originalCobleDVRNativeRightOpen K v) :=
  originalCobleDVRNativeRightCut K v

theorem originalCobleDVRRightArmCut_coeff_fibre :
    IsPullback (originalCobleDVRRightArmCut K v)
      (Scheme.Opens.ι (X := originalPlane K) (centerComplement (originalCobleOldCenterIdeal K)) ≫
        Proj.toSpecCoeff (R := K) (EPIPaperI.ActualPlaneChartZero.grade K))
      (Scheme.Opens.ι (X := originalCobleDVRPlane K) (originalCobleDVRNativeRightOpen K v) ≫
        Proj.toSpecCoeff (R := PowerSeries K) (originalCobleDVRPlaneGrading K))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K)))) :=
  originalCobleDVRNativeRightCut_coeff_fibre K v

private theorem new_mixed_compatibility :
    (originalCobleDVRNativeReesOverlap K v).ι ≫ originalCobleDVRFirstLeft K v =
      originalCobleDVRNativeOverlapRight K v ≫ originalCobleDVRFirstRight K v := by
  let d := originalCobleDVRNativeFirstData K v
  have hl : (originalCobleDVRNativeReesOverlap K v).ι ≫ originalCobleDVRFirstLeft K v =
      colimit.ι d.functor WalkingSpan.zero :=
    colimit.w d.functor WalkingSpan.Hom.fst
  have hr : originalCobleDVRNativeOverlapRight K v ≫ originalCobleDVRFirstRight K v =
      colimit.ι d.functor WalkingSpan.zero :=
    colimit.w d.functor WalkingSpan.Hom.snd
  exact hl.trans hr.symm

private abbrev oldSite := originalCobleDVROldTwoArmOpenCover K

private def branchCut : ∀ i : (oldSite K).I₀,
    (oldSite K).X i ⟶ originalCobleDVRFirstGlued K v := by
  intro i
  change Bool at i
  cases i
  · exact originalCobleDVRMarkedProjCut K v ≫ originalCobleDVRFirstLeft K v
  · exact originalCobleDVRNativeRightCut K v ≫ originalCobleDVRFirstRight K v

private theorem branchCut_mixed :
    sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K)
        (originalCobleOldCenterIdeal K) ≫ branchCut K v false =
      sourceOverlapRight (originalCobleOldRosterA K) (originalCobleOldRosterB K)
        (originalCobleOldCenterIdeal K) ≫ branchCut K v true := by
  let a := originalCobleOldRosterA K
  let b := originalCobleOldRosterB K
  let I := originalCobleOldCenterIdeal K
  let l := sourceOverlapLeft a b I
  let r := sourceOverlapRight a b I
  let k := originalCobleDVRFirstOverlapCut K v
  let f := originalCobleDVRMarkedProjCut K v
  let g := originalCobleDVRNativeRightCut K v
  let L := originalCobleDVRFirstLeft K v
  let R := originalCobleDVRFirstRight K v
  let p := (originalCobleDVRNativeReesOverlap K v).ι
  let q := originalCobleDVRNativeOverlapRight K v
  have hl : k ≫ p = l ≫ f := originalCobleDVRFirstOverlapCut_left K v
  have hr : k ≫ q = r ≫ g := originalCobleDVRFirstOverlapCut_right K v
  change l ≫ (f ≫ L) = r ≫ (g ≫ R)
  exact (Category.assoc l f L).symm.trans
    ((congrArg (fun h => h ≫ L) hl.symm).trans
      ((Category.assoc k p L).trans
        ((congrArg (fun h => k ≫ h) (new_mixed_compatibility K v)).trans
          ((Category.assoc k q R).symm.trans
            ((congrArg (fun h => h ≫ R) hr).trans (Category.assoc r g R))))))

private theorem actual_pullback_compatible {P U V X Y : Scheme.{u}}
    {l : P ⟶ U} {r : P ⟶ V} {i : U ⟶ X} {j : V ⟶ X}
    {f : U ⟶ Y} {g : V ⟶ Y}
    (h : IsPullback l r i j) (hw : l ≫ f = r ≫ g) :
    pullback.fst i j ≫ f = pullback.snd i j ≫ g := by
  let e := h.isoPullback
  apply (cancel_epi e.hom).mp
  exact (Category.assoc e.hom (pullback.fst i j) f).symm.trans
    ((congrArg (fun a => a ≫ f) h.isoPullback_hom_fst).trans
      (hw.trans ((congrArg (fun a => a ≫ g) h.isoPullback_hom_snd.symm).trans
        (Category.assoc e.hom (pullback.snd i j) g))))

private theorem actual_pullback_diagonal {U X Y : Scheme.{u}} (i : U ⟶ X)
    [Mono i] (f : U ⟶ Y) :
    pullback.fst i i ≫ f = pullback.snd i i ≫ f :=
  congrArg (fun a => a ≫ f) ((cancel_mono i).mp (pullback.condition (f := i) (g := i)))

private theorem branchCut_compatible (i j : (oldSite K).I₀) :
    pullback.fst ((oldSite K).f i) ((oldSite K).f j) ≫ branchCut K v i =
      pullback.snd ((oldSite K).f i) ((oldSite K).f j) ≫ branchCut K v j := by
  change Bool at i j
  cases i <;> cases j
  · let _ : IsOpenImmersion ((oldSite K).f false) := (oldSite K).map_prop false
    exact actual_pullback_diagonal ((oldSite K).f false) (branchCut K v false)
  · exact actual_pullback_compatible (originalCobleDVROldArmIntersection K).flip
      (branchCut_mixed K v)
  · exact actual_pullback_compatible (originalCobleDVROldArmIntersection K)
      (branchCut_mixed K v).symm
  · let _ : IsOpenImmersion ((oldSite K).f true) := (oldSite K).map_prop true
    exact actual_pullback_diagonal ((oldSite K).f true) (branchCut K v true)

/-- The actual old Coble arm descends into the same native first DVR family. -/
def originalCobleDVROldToFirst : OriginalCobleGluedOldArm K ⟶ originalCobleDVRFirstGlued K v :=
  (oldSite K).glueMorphisms (branchCut K v) (branchCut_compatible K v)

theorem originalCobleDVROldToFirst_left_comm :
    originalCobleOldLeftEmbedding K ≫ originalCobleDVROldToFirst K v =
      originalCobleDVRMarkedProjCut K v ≫ originalCobleDVRFirstLeft K v :=
  (oldSite K).ι_glueMorphisms (branchCut K v) (branchCut_compatible K v) false

theorem originalCobleDVROldToFirst_right_comm :
    originalCobleDVROldRightInclusion K ≫ originalCobleDVROldToFirst K v =
      originalCobleDVRNativeRightCut K v ≫ originalCobleDVRFirstRight K v :=
  (oldSite K).ι_glueMorphisms (branchCut K v) (branchCut_compatible K v) true

end EPIPaperISexticProj.E0AlgebraicSpecialization
