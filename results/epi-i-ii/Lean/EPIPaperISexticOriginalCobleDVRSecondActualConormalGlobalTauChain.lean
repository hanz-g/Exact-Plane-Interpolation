import EPIPaperISexticOriginalCobleDVRSecondActualConormalGlobalOldMap
import EPIPaperISexticOriginalCobleDVRFirstGenericFibre
import EPIActualPullbackOpenFrame
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! The global actual τ-class arrow into the conormal module of the
same original Γ in the first family, followed by its true old
reduction, is zero. Both are the actual native sheaf morphisms.
This constructs the literal global chain; exactness/splitting still
requires compatible local conormal module bases and their gluing. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open CategoryTheory.Limits
open EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev i := originalCobleActualStrictTransformInclusion K
private abbrev j := originalCobleDVROldToFirst K v
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev tau0 := originalCobleDVRFirstGlobalParameter K v

theorem original_Coble_DVR_first_global_tau_old_reduction_zero :
    (j K v).appTop (tau0 K v)=0 := by
  let R := CommRingCat.of (PowerSeries K)
  let α := CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries K →+* K)
  let p := originalCobleDVRFirstCoefficientProjection K v
  let p₀ := originalCobleDVROldCoefficientProjection K
  let a := (Scheme.ΓSpecIso R).inv (PowerSeries.X : PowerSeries K)
  have hcomm : j K v≫p=p₀≫Spec.map α := (originalCobleDVRFirst_closed_fibre K v).w
  have hNat : (Spec.map α).appTop a=(Scheme.ΓSpecIso (CommRingCat.of K)).inv
      (PowerSeries.constantCoeff (PowerSeries.X : PowerSeries K)) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality α)
      (PowerSeries.X : PowerSeries K)).symm
  have h0 : (Spec.map α).appTop a=0 :=
    hNat.trans ((congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).inv PowerSeries.constantCoeff_X).trans
      (map_zero _))
  change (j K v≫p).appTop a=0
  rw [hcomm,Scheme.Hom.comp_appTop]
  exact (congrArg p₀.appTop h0).trans (map_zero _)

private theorem tau_mem_actual_centre :
    tau0 K v∈(I K v).sections ⊤ := by
  let _ : IsClosedImmersion (j K v) := originalCobleDVROldToFirst_isClosedImmersion K v
  have hJ : (j K v).ker≤I K v := Scheme.Hom.le_ker_comp (i K) (j K v)
  have hmem : tau0 K v∈(j K v).ker.sections ⊤ :=
    (j K v).mem_ker_sections_iff.mpr (original_Coble_DVR_first_global_tau_old_reduction_zero K v)
  exact Scheme.IdealSheafData.sections_mono hJ ⊤ hmem

/-- The actual included global coefficient section in the centre ideal. -/
def originalCobleDVRSecondConormalTauSection : Γ((I K v).sheaf,⊤) :=
  (I K v).sectionMk (tau0 K v) (tau_mem_actual_centre K v)

private abbrev tauUnit : O (F K v) ⟶ (I K v).sheaf :=
  (I K v).sheaf.unitHomEquivTop.symm (originalCobleDVRSecondConormalTauSection K v)

private abbrev reductionPush := originalCobleDVRSecondConormalOldReductionPush K v
private abbrev reductionAdj := originalCobleDVRSecondConormalOldReductionAdjoint K v

private theorem tau_push_eq_zero : tauUnit K v≫reductionPush K v=0 := by
  let B := (pushforward (j K v)).obj (D K).sheaf
  let s := originalCobleDVRSecondConormalTauSection K v
  have hRead : (D K).sheafι.app ⊤ ((reductionPush K v).app ⊤ s)=
      (j K v).appTop (tau0 K v) :=
    (original_Coble_DVR_second_conormal_old_reduction_push_read K v ⊤ s).trans
      (congrArg (j K v).appTop ((I K v).sheafι_app_sectionMk (tau0 K v) (tau_mem_actual_centre K v)))
  have hx : (reductionPush K v).app ⊤ s=0 :=
    (D K).sheafι_app_injective ⊤ (hRead.trans ((original_Coble_DVR_first_global_tau_old_reduction_zero K v).trans
      (map_zero _).symm))
  have ha : (tauUnit K v).app ⊤ (1 : Γ(F K v,⊤))=s :=
    (Equiv.apply_symm_apply (I K v).sheaf.unitHomEquivTop s)
  apply B.unitHomEquivTop.injective
  change (reductionPush K v).app ⊤ ((tauUnit K v).app ⊤ (1 : Γ(F K v,⊤))) =
    B.unitHomEquivTop (0 : O (F K v) ⟶ B)
  exact (congrArg ((reductionPush K v).app ⊤) ha).trans (hx.trans (unitHomEquivTop_zero B).symm)

private theorem pulled_tau_old_reduction_zero :
    (Scheme.Modules.pullback (j K v)).map (tauUnit K v)≫reductionAdj K v=0 := by
  let H := pullbackPushforwardAdjunction (j K v)
  let E := H.homEquiv (O (F K v)) (D K).sheaf
  let a := tauUnit K v
  let b := reductionAdj K v
  have Eab : E ((Scheme.Modules.pullback (j K v)).map a≫b)=a≫reductionPush K v :=
    (H.homEquiv_naturality_left a b).trans
      (congrArg (fun f => a≫f) (Equiv.apply_symm_apply (H.homEquiv (I K v).sheaf (D K).sheaf) (reductionPush K v)))
  have Ezero : E 0=0 := by
    change H.homEquiv (O (F K v)) (D K).sheaf 0=0
    rw [Adjunction.homEquiv_unit,Functor.map_zero,comp_zero]
  exact E.injective (Eab.trans ((tau_push_eq_zero K v).trans Ezero.symm))

private abbrev tauOldArrow : O (Y K) ⟶ (Scheme.Modules.pullback (j K v)).obj (I K v).sheaf :=
  (pullbackUnitIso (j K v)).inv ≫ (Scheme.Modules.pullback (j K v)).map (tauUnit K v)

/-- The actual τ-class arrow on the same Γ, formed by the two genuine
pullbacks and their canonical composition comparison. -/
def originalCobleDVRSecondConormalGlobalTauArrow :
    O (G K) ⟶ (Scheme.Modules.pullback (c K v)).obj (I K v).sheaf :=
  (pullbackUnitIso (i K)).inv≫(Scheme.Modules.pullback (i K)).map (tauOldArrow K v)≫
    (pullbackComp (i K) (j K v)).hom.app (I K v).sheaf

theorem original_Coble_DVR_second_actual_conormal_global_chain_zero :
    originalCobleDVRSecondConormalGlobalTauArrow K v≫
      originalCobleDVRSecondConormalGlobalOldMap K v=0 := by
  let E := (pullbackComp (i K) (j K v)).app (I K v).sheaf
  have hτ : tauOldArrow K v≫reductionAdj K v=0 := by
    change ((pullbackUnitIso (j K v)).inv≫
      (Scheme.Modules.pullback (j K v)).map (tauUnit K v))≫reductionAdj K v=0
    rw [Category.assoc,pulled_tau_old_reduction_zero,comp_zero]
  change ((pullbackUnitIso (i K)).inv≫(Scheme.Modules.pullback (i K)).map (tauOldArrow K v)≫E.hom)≫
    E.inv≫(Scheme.Modules.pullback (i K)).map (reductionAdj K v)=0
  simp only [Category.assoc,E.hom_inv_id_assoc,← Functor.map_comp,hτ,Functor.map_zero,comp_zero]

end EPIPaperISexticProj.E0AlgebraicSpecialization
