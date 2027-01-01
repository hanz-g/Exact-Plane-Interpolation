import EPIPaperISexticOriginalCobleDVRSecondEulerMixedLocalArrows

/-! The entire original Γ_A/axis overlap is compatible. If nonempty,
an actual overlap point yields the genuine common smaller first
affine used in the native proof; if empty use the empty scheme's
initiality. Transport back through the actual Γ_A centre iso. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra originalCobleGammaConormalAChart_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev i := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev a := originalCobleGammaConormalAChart K
private abbrev j (U : (originalCobleDVRFirstGlued K (v K)).affineOpens) := originalCobleDVRSecondCenterAffineChart K (v K) U
variable (A : D K) (Q : OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A)
variable (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q)
variable (b : Bool) (T : OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b)
private abbrev a₀ := pullback.snd (j K (U K A)) (q K)
private abbrev a₁ := pullback.snd (j K T.r.U) (q K)
private abbrev z₀ := originalCobleDVRSecondW_localEulerProjection K (v K) (U K A) Q.t Q.s Q.R
  (originalCobleDVRActualGammaAFiniteEulerDelta K A)
private abbrev z₁ := originalCobleDVRSecondPhysicalAxisChosenProjection K (v K) b T

include P in
theorem originalCobleDVRSecondEuler_native_mixed_overlap_agreement :
    pullback.fst (a₀ K A) (a₁ K b T)≫z₀ K A Q =
      pullback.snd (a₀ K A) (a₁ K b T)≫z₁ K b T := by
  let O : Scheme.{u} := pullback (a₀ K A) (a₁ K b T)
  by_cases h : Nonempty O
  · let y := Classical.choice h
    let l₀ := pullback.fst (a₀ K A) (a₁ K b T)
    let l₁ := pullback.snd (a₀ K A) (a₁ K b T)
    let H₀ := pullback.fst (j K (U K A)) (q K)
    let H₁ := pullback.fst (j K T.r.U) (q K)
    let u₀ := H₀ (l₀ y)
    let u₁ := H₁ (l₁ y)
    let x : G K := j K (U K A) u₀
    have hx₀ : x=q K (a₀ K A (l₀ y)) :=
      (Scheme.Hom.comp_apply H₀ (j K (U K A)) (l₀ y)).symm.trans
        ((congrArg (fun m => m (l₀ y)) (pullback.condition (f := j K (U K A)) (g := q K))).trans
          (Scheme.Hom.comp_apply (a₀ K A) (q K) (l₀ y)))
    have hx₁ : j K T.r.U u₁=q K (a₁ K b T (l₁ y)) :=
      (Scheme.Hom.comp_apply H₁ (j K T.r.U) (l₁ y)).symm.trans
        ((congrArg (fun m => m (l₁ y)) (pullback.condition (f := j K T.r.U) (g := q K))).trans
          (Scheme.Hom.comp_apply (a₁ K b T) (q K) (l₁ y)))
    have hEq : a₀ K A (l₀ y)=a₁ K b T (l₁ y) :=
      (Scheme.Hom.comp_apply l₀ (a₀ K A) y).symm.trans
        ((congrArg (fun m => m y) (pullback.condition (f := a₀ K A) (g := a₁ K b T))).trans
          (Scheme.Hom.comp_apply l₁ (a₁ K b T) y))
    have hxR : j K T.r.U u₁=x := hx₁.trans ((congrArg (q K) hEq).symm.trans hx₀.symm)
    have hAxis : i K x∈T.r.U.val :=
      (congrArg (fun S : Set (G K) => x∈S) (originalCobleDVRSecondCenterAffineChart_range K (v K) T.r.U)).mp ⟨u₁,hxR⟩
    have he : Q.e.inv≫a K=j K (U K A) := by
      have hE : Q.e.hom≫j K (U K A)=a K := Q.he
      exact (congrArg (Q.e.inv≫·) hE).symm.trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (·≫j K (U K A)) Q.e.inv_hom_id).trans (Category.id_comp _)))
    have hA : x∈(a K).opensRange :=
      Scheme.Hom.mem_opensRange.mpr ⟨Q.e.inv u₀,
        (Scheme.Hom.comp_apply Q.e.inv (a K) u₀).symm.trans (congrArg (fun m => m u₀) he)⟩
    obtain ⟨V,h₀,h₁,hx,hW,hT⟩ := originalCobleDVRSecondEuler_actual_mixed_common_affine K A Q b T x hA hAxis
    exact originalCobleDVRSecondEulerMixedNativeLocalArrows_agree K A Q P b T V h₀ h₁ x hx hW hT
  · let _ : IsEmpty O := not_nonempty_iff.mp h
    exact isInitialOfIsEmpty.hom_ext _ _

include P in
theorem originalCobleDVRSecondEuler_actual_mixed_overlap_agreement :
    pullback.fst (pullback.snd (a K) (q K)) (a₁ K b T)≫
      originalCobleDVRActualGammaAFiniteEulerProjection K A Q =
    pullback.snd (pullback.snd (a K) (q K)) (a₁ K b T)≫z₁ K b T := by
  let aR := pullback.snd (a K) (q K)
  let p₀ := pullback.fst aR (a₁ K b T)
  let p₁ := pullback.snd aR (a₁ K b T)
  let e := originalCobleDVRActualGammaAFiniteEulerPullbackIso K A Q
  have he : e.hom≫a₀ K A=aR :=
    (originalCobleDVRActualGammaAFiniteEuler_base_change K A Q).isoPullback_hom_snd
  let m := pullback.lift (p₀≫e.hom) p₁
    ((Category.assoc _ _ _).trans ((congrArg (p₀≫·) he).trans
      (pullback.condition (f := aR) (g := a₁ K b T))))
  have hm₀ : m≫pullback.fst (a₀ K A) (a₁ K b T)=p₀≫e.hom := pullback.lift_fst _ _ _
  have hm₁ : m≫pullback.snd (a₀ K A) (a₁ K b T)=p₁ := pullback.lift_snd _ _ _
  have H := originalCobleDVRSecondEuler_native_mixed_overlap_agreement K A Q P b T
  change p₀≫e.hom≫z₀ K A Q=p₁≫z₁ K b T
  calc
    _ = (p₀≫e.hom)≫z₀ K A Q := (Category.assoc _ _ _).symm
    _ = (m≫pullback.fst (a₀ K A) (a₁ K b T))≫z₀ K A Q := congrArg (·≫z₀ K A Q) hm₀.symm
    _ = m≫pullback.fst (a₀ K A) (a₁ K b T)≫z₀ K A Q := Category.assoc _ _ _
    _ = m≫pullback.snd (a₀ K A) (a₁ K b T)≫z₁ K b T := congrArg (m≫·) H
    _ = (m≫pullback.snd (a₀ K A) (a₁ K b T))≫z₁ K b T := (Category.assoc _ _ _).symm
    _ = _ := congrArg (·≫z₁ K b T) hm₁

end EPIPaperISexticProj.E0AlgebraicSpecialization
