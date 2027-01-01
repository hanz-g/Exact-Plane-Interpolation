import EPIPaperISexticOriginalCobleDVRSecondGlobalWNativeChartRestriction
import EPIPaperISexticOriginalCobleDVRSecondWProjectiveDenseOverlap

/-! The one smaller physical first afffine native τ-chart maps openly
into the *actual* overlap of the two larger W restrictions. Equality on
a nonempty principal open of this chart detects the two projective
Euler arrows on their entire genuine common overlap. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev q := originalCobleDVRSecondGlobalWToGamma K v
private abbrev j (U : (Y K v).affineOpens) := originalCobleDVRSecondCenterAffineChart K v U
private abbrev W (U : (Y K v).affineOpens) := pullback (j K v U) (q K v)
private abbrev a (U : (Y K v).affineOpens) := pullback.snd (j K v U) (q K v)
private abbrev H (U : (Y K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  Spec (CommRingCat.of (nativeExceptionalChartRing (I K v U) t))
private abbrev ρ {U V : (Y K v).affineOpens} (h : V≤U) :=
  (originalCobleDVRSecondAffineRestriction K v h).hom

abbrev originalCobleDVRSecondWLocalNativeChartAccess
    (U : (Y K v).affineOpens) (t : actualReesIndex (I K v U)) : H K v U t ⟶ W K v U :=
  nativeExceptionalFibreChart (I K v U) t ≫
    (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U).isoPullback.hom

theorem originalCobleDVRSecondWLocalNativeChartAccess_global
    (U : (Y K v).affineOpens) (t : actualReesIndex (I K v U)) :
    originalCobleDVRSecondWLocalNativeChartAccess K v U t≫a K v U =
      originalCobleDVRSecondGlobalWNativeChart K v U t := by
  rw [Category.assoc,IsPullback.isoPullback_hom_snd]

private theorem native_global_W_chart_open
    (U : (Y K v).affineOpens) (t : actualReesIndex (I K v U)) :
    IsOpenImmersion (originalCobleDVRSecondGlobalWNativeChart K v U t) := by
  let e := (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U).isoPullback.hom
  let _ : IsOpenImmersion (j K v U) := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v U
  let _ : IsOpenImmersion (a K v U) := inferInstanceAs (IsOpenImmersion (pullback.snd (j K v U) (q K v)))
  let _ : IsOpenImmersion (nativeExceptionalFibreChart (I K v U) t) :=
    nativeExceptionalFibreChart_openImmersion (I K v U) t
  let _ : IsOpenImmersion e := inferInstance
  have h : IsOpenImmersion (originalCobleDVRSecondWLocalNativeChartAccess K v U t≫a K v U) :=
    IsOpenImmersion.comp (nativeExceptionalFibreChart (I K v U) t≫e) (a K v U)
  exact (congrArg (fun f : H K v U t ⟶ OriginalCobleDVRSecondGlobalExceptionalOverGamma K v => IsOpenImmersion f)
    (originalCobleDVRSecondWLocalNativeChartAccess_global K v U t)).mp h

abbrev originalCobleDVRSecondWCommonNativeChartLeg {U V : (Y K v).affineOpens} (h : V≤U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V)) (ht : ρ K v h t.val=s.val) :
    H K v V s ⟶ W K v U :=
  Spec.map (CommRingCat.ofHom (originalCobleDVRSecondGlobalWNativeChartRestriction K v h t s ht))≫
    originalCobleDVRSecondWLocalNativeChartAccess K v U t

theorem originalCobleDVRSecondWCommonNativeChartLeg_global
    {U V : (Y K v).affineOpens} (h : V≤U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V)) (ht : ρ K v h t.val=s.val) :
    originalCobleDVRSecondWCommonNativeChartLeg K v h t s ht≫a K v U =
      originalCobleDVRSecondGlobalWNativeChart K v V s := by
  rw [Category.assoc,originalCobleDVRSecondWLocalNativeChartAccess_global]
  exact originalCobleDVRSecondGlobalW_native_chart_restriction K v h t s ht

variable {U₀ U₁ V : (Y K v).affineOpens} (h₀ : V≤U₀) (h₁ : V≤U₁)
variable (t₀ : actualReesIndex (I K v U₀)) (t₁ : actualReesIndex (I K v U₁))
variable (s : actualReesIndex (I K v V)) (ht₀ : ρ K v h₀ t₀.val=s.val) (ht₁ : ρ K v h₁ t₁.val=s.val)
private abbrev l₀ := originalCobleDVRSecondWCommonNativeChartLeg K v h₀ t₀ s ht₀
private abbrev l₁ := originalCobleDVRSecondWCommonNativeChartLeg K v h₁ t₁ s ht₁

def originalCobleDVRSecondWCommonNativeChartAccess :
    H K v V s ⟶ pullback (a K v U₀) (a K v U₁) :=
  pullback.lift (l₀ K v h₀ t₀ s ht₀) (l₁ K v h₁ t₁ s ht₁)
    ((originalCobleDVRSecondWCommonNativeChartLeg_global K v h₀ t₀ s ht₀).trans
      (originalCobleDVRSecondWCommonNativeChartLeg_global K v h₁ t₁ s ht₁).symm)

theorem originalCobleDVRSecondWCommonNativeChartAccess_open :
    IsOpenImmersion (originalCobleDVRSecondWCommonNativeChartAccess K v h₀ h₁ t₀ t₁ s ht₀ ht₁) := by
  let a₀ := a K v U₀
  let a₁ := a K v U₁
  let i := originalCobleDVRSecondWCommonNativeChartAccess K v h₀ h₁ t₀ t₁ s ht₀ ht₁
  let _ : IsOpenImmersion (j K v U₀) := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v U₀
  let _ : IsOpenImmersion (j K v U₁) := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v U₁
  let _ : IsOpenImmersion a₀ := inferInstanceAs (IsOpenImmersion (pullback.snd (j K v U₀) (q K v)))
  let _ : IsOpenImmersion a₁ := inferInstanceAs (IsOpenImmersion (pullback.snd (j K v U₁) (q K v)))
  let _ : IsOpenImmersion (pullback.fst a₀ a₁≫a₀) := IsOpenImmersion.comp _ _
  have he : i≫(pullback.fst a₀ a₁≫a₀)=originalCobleDVRSecondGlobalWNativeChart K v V s := by
    rw [← Category.assoc]
    change (pullback.lift _ _ _≫pullback.fst a₀ a₁)≫a₀=_
    rw [pullback.lift_fst]
    exact originalCobleDVRSecondWCommonNativeChartLeg_global K v h₀ t₀ s ht₀
  let _ : IsOpenImmersion (i≫(pullback.fst a₀ a₁≫a₀)) :=
    (congrArg (fun f : H K v V s ⟶ OriginalCobleDVRSecondGlobalExceptionalOverGamma K v => IsOpenImmersion f) he).mpr
      (native_global_W_chart_open K v V s)
  exact IsOpenImmersion.of_comp i (pullback.fst a₀ a₁≫a₀)

theorem originalCobleDVRSecondWCommonNativeChartAccess_detects_Euler
    {T : Scheme.{u}} (b : T ⟶ H K v V s) [IsOpenImmersion b] [Nonempty T]
    (p₀ : W K v U₀ ⟶ standardBinaryProj K) (p₁ : W K v U₁ ⟶ standardBinaryProj K)
    (h : b≫l₀ K v h₀ t₀ s ht₀≫p₀=b≫l₁ K v h₁ t₁ s ht₁≫p₁) :
    pullback.fst (a K v U₀) (a K v U₁)≫p₀ =
      pullback.snd (a K v U₀) (a K v U₁)≫p₁ := by
  let a₀ := a K v U₀
  let a₁ := a K v U₁
  let i := originalCobleDVRSecondWCommonNativeChartAccess K v h₀ h₁ t₀ t₁ s ht₀ ht₁
  let _ : IsOpenImmersion (j K v U₀) := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v U₀
  let _ : IsOpenImmersion (j K v U₁) := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v U₁
  let _ : IsOpenImmersion a₀ := inferInstanceAs (IsOpenImmersion (pullback.snd (j K v U₀) (q K v)))
  let _ : IsOpenImmersion a₁ := inferInstanceAs (IsOpenImmersion (pullback.snd (j K v U₁) (q K v)))
  let _ : IsOpenImmersion i := originalCobleDVRSecondWCommonNativeChartAccess_open K v h₀ h₁ t₀ t₁ s ht₀ ht₁
  let _ : IsOpenImmersion (b≫i) := IsOpenImmersion.comp _ _
  apply originalCobleDVRSecondW_actual_projective_overlap_ext K v a₀ a₁ (b≫i) p₀ p₁
  have hf : i≫pullback.fst a₀ a₁=l₀ K v h₀ t₀ s ht₀ := pullback.lift_fst _ _ _
  have hg : i≫pullback.snd a₀ a₁=l₁ K v h₁ t₁ s ht₁ := pullback.lift_snd _ _ _
  calc
    _ = b≫(i≫pullback.fst a₀ a₁)≫p₀ := by simp only [Category.assoc]
    _ = b≫l₀ K v h₀ t₀ s ht₀≫p₀ := congrArg (fun m => b≫m≫p₀) hf
    _ = b≫l₁ K v h₁ t₁ s ht₁≫p₁ := h
    _ = b≫(i≫pullback.snd a₀ a₁)≫p₁ := congrArg (fun m => b≫m≫p₁) hg.symm
    _ = _ := by simp only [Category.assoc]

end EPIPaperISexticProj.E0AlgebraicSpecialization
