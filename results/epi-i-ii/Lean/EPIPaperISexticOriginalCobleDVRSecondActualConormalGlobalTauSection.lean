import EPIPaperISexticOriginalCobleDVRSecondActualConormalGlobalTauChain
import EPIActualNativePulledFrameUnit

/-! The global tau-class arrow sends the unit to the literal pulled
parameter ideal section. Its restriction to every actual first-family
open is the same adjunction unit on the restricted ideal section.
No choice of conormal frame or extension-class splitting. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules TopologicalSpace
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit EPI.ActualPullbackOpenFrame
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
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev s := originalCobleDVRSecondConormalTauSection K v
private abbrev t := originalCobleDVRSecondConormalGlobalTauArrow K v

private theorem pull_unit_value {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules}
    (a : O Y ⟶ M) :
    ((pullbackUnitIso f).inv≫(Scheme.Modules.pullback f).map a).app ⊤ (1 : Γ(X,⊤)) =
      actualNativePullSection f M ⊤ (a.app ⊤ (1 : Γ(Y,⊤))) := by
  change ((Scheme.Modules.pullback f).map a).app ⊤
    ((pullbackUnitIso f).inv.app ⊤ (1 : Γ(X,⊤))) = _
  exact (congrArg (((Scheme.Modules.pullback f).map a).app ⊤).hom
    (actual_native_pullback_unit_inverse_on_one f)).trans
    (actual_native_pull_section_map f a ⊤ (1 : Γ(Y,⊤)))

theorem original_Coble_DVR_second_conormal_global_tau_top :
    (t K v).app ⊤ (1 : Γ(G K,⊤)) =
      actualNativePullSection (c K v) (I K v).sheaf ⊤ (s K v) := by
  let M : (F K v).Modules := (I K v).sheaf
  let a : O (F K v) ⟶ M := M.unitHomEquivTop.symm (s K v)
  let N : (Y K).Modules := (Scheme.Modules.pullback (j K v)).obj M
  let b : O (Y K) ⟶ N := (pullbackUnitIso (j K v)).inv≫(Scheme.Modules.pullback (j K v)).map a
  let E := (pullbackComp (i K) (j K v)).app M
  let z := actualNativePullSection (c K v) M ⊤ (s K v)
  have h₁ : a.app ⊤ (1 : Γ(F K v,⊤))=s K v :=
    Equiv.apply_symm_apply M.unitHomEquivTop (s K v)
  have h₂ : b.app ⊤ (1 : Γ(Y K,⊤)) =
      actualNativePullSection (j K v) M ⊤ (s K v) :=
    (pull_unit_value (j K v) a).trans (congrArg (actualNativePullSection (j K v) M ⊤) h₁)
  have h₃ : E.inv.app ⊤ z =
      actualNativePullSection (i K) N ⊤ (actualNativePullSection (j K v) M ⊤ (s K v)) :=
    actualNativePullSection_comp (j K v) (i K) M ⊤ (s K v)
  have h₄ : E.hom.app ⊤ (E.inv.app ⊤ z)=z :=
    congrArg (fun m : (Scheme.Modules.pullback (c K v)).obj M ⟶
      (Scheme.Modules.pullback (c K v)).obj M => m.app ⊤ z) E.inv_hom_id
  change E.hom.app ⊤ (((pullbackUnitIso (i K)).inv≫
    (Scheme.Modules.pullback (i K)).map b).app ⊤ (1 : Γ(G K,⊤)))=_
  exact (congrArg (E.hom.app ⊤).hom ((pull_unit_value (i K) b).trans
    ((congrArg (actualNativePullSection (i K) N ⊤) h₂).trans h₃.symm))).trans h₄

/-- The unit on the genuine preimage of any original first-family open
is mapped to the actual pulled restricted tau section. -/
theorem original_Coble_DVR_second_conormal_global_tau_on_open (U : (F K v).Opens) :
    (t K v).app ((c K v) ⁻¹ᵁ U) (1 : Γ(G K,(c K v) ⁻¹ᵁ U)) =
      actualNativePullSection (c K v) (I K v).sheaf U
        ((I K v).sheaf.presheaf.map U.leTop.op (s K v)) := by
  let W := (c K v) ⁻¹ᵁ U
  let M := (I K v).sheaf
  let N := (Scheme.Modules.pullback (c K v)).obj M
  let a := t K v
  let j₀ : W ⟶ ⊤ := W.leTop
  have h := ConcreteCategory.congr_hom (a.mapPresheaf.naturality j₀.op)
    (1 : Γ(G K,⊤))
  have hR : (O (G K)).presheaf.map j₀.op (1 : Γ(G K,⊤))= (1 : Γ(G K,W)) :=
    map_one ((G K).presheaf.map j₀.op).hom
  change a.app W ((O (G K)).presheaf.map j₀.op (1 : Γ(G K,⊤))) =
    N.presheaf.map j₀.op (a.app ⊤ (1 : Γ(G K,⊤))) at h
  rw [hR,original_Coble_DVR_second_conormal_global_tau_top] at h
  have hEq : (Opens.map (c K v).base).map U.leTop=j₀ := Subsingleton.elim _ _
  have hN := actualNativePullSection_restrict (c K v) M U.leTop (s K v)
  rw [hEq] at hN
  exact h.trans hN.symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
