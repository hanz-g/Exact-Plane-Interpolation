import BiranIINativeCentralFixedSeamTrace
import BiranIINativePullbackTraceSectionsIso

/-! The actual common global seam coefficient and the local vertical
coefficient coincide pointwise under the actual local-to-global
vertical and seam comparisons. Both are the literal coefficient
equivalence of the same actual line iso moved by the genuine
native pullback. This is the map-square precursor to hRange. -/
namespace BiranII.NativeCentralSameSeamCoefficientSquare
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections
open BiranII.NativeClosedLineDiagram BiranII.NativeCentralCommonSeamReadback
open BiranII.NativeCentralFixedSeamTrace BiranII.NativeFixedAttachingTraceTransport
open BiranII.NativePullbackTraceSectionsIso BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_central_fixed_outer_coefficient_square
    (k : Type u) [Field k] {X X₀ R₀ P : Scheme.{u}}
    (I J : X.IdealSheafData) (M : X.Modules)
    [I.subscheme.Over (Spec (CommRingCat.of k))] [X₀.Over (Spec (CommRingCat.of k))]
    [(I ⊔ J).subscheme.Over (Spec (CommRingCat.of k))] [R₀.Over (Spec (CommRingCat.of k))]
    [P.Over (Spec (CommRingCat.of k))]
    (eX : I.subscheme ≅ X₀) [eX.hom.IsOver (Spec (CommRingCat.of k))]
    (eR : (I ⊔ J).subscheme ≅ R₀) (j₀ : R₀ ⟶ X₀)
    (h : Scheme.IdealSheafData.inclusion (show I ≤ I ⊔ J from le_sup_left) ≫ eX.hom =
      eR.hom ≫ j₀)
    (M₀ : X₀.Modules) (eM : (pullback I.subschemeι).obj M ≅ (pullback eX.hom).obj M₀)
    (w₀ : R₀ ≅ P) [w₀.hom.IsOver (Spec (CommRingCat.of k))]
    [(eR ≪≫ w₀).hom.IsOver (Spec (CommRingCat.of k))]
    (T : P.Modules) (e₀ : (pullback j₀).obj M₀ ≅ (pullback w₀.hom).obj T) :
    let eC := nativeCentralFixedOuterSeamIso I J M eX eR j₀ h M₀ eM w₀ T e₀
    let E := (nativeActualIsoPullbackGroundSections k eX M₀).trans
      (nativeActualModuleIsoGroundSections k eM.symm)
    let G := nativePullbackTraceSectionsIso k (eR ≪≫ w₀) T eC
    let F := nativePullbackTraceSectionsIso k w₀ T e₀
    ∀ s : Γ(M₀,⊤),
      G ((actualClosedLineRestriction (show I ≤ I ⊔ J from le_sup_left) M).app ⊤ (E s)) =
        F (actualNativePullSection j₀ M₀ ⊤ s) := by
  intro eC E G F s
  let u : Γ((pullback j₀).obj M₀,⊤) := actualNativePullSection j₀ M₀ ⊤ s
  let t : Γ(T,⊤) := F u
  have hOld : e₀.hom.app ⊤ u = actualNativePullSection w₀.hom T ⊤ t :=
    (actual_native_pullback_trace_sections_iso_readback k w₀ T e₀ u t).1 rfl
  have hE : E s = eM.inv.app ⊤ (actualNativePullSection eX.hom M₀ ⊤ s) := by
    calc
      _ = nativeActualModuleIsoGroundSections k eM.symm
            (nativeActualIsoPullbackGroundSections k eX M₀ s) := rfl
      _ = eM.inv.app ⊤ (nativeActualIsoPullbackGroundSections k eX M₀ s) :=
        actual_native_module_iso_ground_sections_apply k eM.symm _
      _ = _ := congrArg (fun x => eM.inv.app ⊤ x)
        (actual_native_iso_pullback_ground_sections_apply k eX M₀ s)
  have hRaw := actual_native_central_fixed_outer_seam_trace I J M eX eR j₀ h M₀ eM w₀ T e₀ s t hOld
  have hG : eC.hom.app ⊤
      ((actualClosedLineRestriction (show I ≤ I ⊔ J from le_sup_left) M).app ⊤ (E s)) =
      actualNativePullSection (eR ≪≫ w₀).hom T ⊤ t :=
    (congrArg (fun x : Γ((pullback I.subschemeι).obj M,⊤) =>
      eC.hom.app ⊤ ((actualClosedLineRestriction (show I ≤ I ⊔ J from le_sup_left) M).app ⊤ x)) hE).trans hRaw
  exact (actual_native_pullback_trace_sections_iso_readback k (eR ≪≫ w₀) T eC _ t).2 hG

theorem actual_native_central_same_seam_vertical_coefficient_square
    (k : Type u) [Field k] {X B R P : Scheme.{u}}
    (I J : X.IdealSheafData) (M : X.Modules)
    [B.Over (Spec (CommRingCat.of k))] [J.subscheme.Over (Spec (CommRingCat.of k))]
    [R.Over (Spec (CommRingCat.of k))] [(I ⊔ J).subscheme.Over (Spec (CommRingCat.of k))]
    [P.Over (Spec (CommRingCat.of k))]
    (eB : B ≅ J.subscheme) [eB.hom.IsOver (Spec (CommRingCat.of k))]
    (eR : R ≅ (I ⊔ J).subscheme)
    (j : R ⟶ B)
    (h : j ≫ eB.hom =
      eR.hom ≫ Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right))
    (N : B.Modules) (eN : N ≅ (pullback eB.hom).obj ((pullback J.subschemeι).obj M))
    (w : (I ⊔ J).subscheme ≅ P) [w.hom.IsOver (Spec (CommRingCat.of k))]
    [(eR ≪≫ w).hom.IsOver (Spec (CommRingCat.of k))]
    (T : P.Modules)
    (eC : (pullback (I ⊔ J).subschemeι).obj M ≅ (pullback w.hom).obj T) :
    let A := (pullback J.subschemeι).obj M
    let j₀ := Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right)
    let e₀ := nativeClosedRestrictionAmbientIso (show J ≤ I ⊔ J from le_sup_right) M ≪≫ eC
    let eAlt := nativeFixedAttachingTraceIso eB eR j j₀ h eN w T e₀
    let E := (nativeActualIsoPullbackGroundSections k eB A).trans
      (nativeActualModuleIsoGroundSections k eN.symm)
    let G := nativePullbackTraceSectionsIso k w T eC
    let L := nativePullbackTraceSectionsIso k (eR ≪≫ w) T eAlt
    ∀ s : Γ(nativePushPullLine J.subschemeι M,⊤),
      G ((actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M).app ⊤ s) =
        L (actualNativePullSection j N ⊤ (E s)) := by
  intro A j₀ e₀ eAlt E G L s
  let u : Γ((pullback (I ⊔ J).subschemeι).obj M,⊤) :=
    (actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M).app ⊤ s
  let t : Γ(T,⊤) := G u
  have hG : eC.hom.app ⊤ u = actualNativePullSection w.hom T ⊤ t :=
    (actual_native_pullback_trace_sections_iso_readback k w T eC u t).1 rfl
  have hE : E s = eN.inv.app ⊤ (actualNativePullSection eB.hom A ⊤ s) := by
    calc
      _ = nativeActualModuleIsoGroundSections k eN.symm
            (nativeActualIsoPullbackGroundSections k eB A s) := rfl
      _ = eN.inv.app ⊤ (nativeActualIsoPullbackGroundSections k eB A s) :=
        actual_native_module_iso_ground_sections_apply k eN.symm _
      _ = _ := congrArg (fun x => eN.inv.app ⊤ x)
        (actual_native_iso_pullback_ground_sections_apply k eB A s)
  have hV := actual_native_central_same_seam_vertical_trace I J M eB eR j h N eN w T eC s t hG
  have hRaw : eAlt.hom.app ⊤ (actualNativePullSection j N ⊤ (E s)) =
      actualNativePullSection (eR ≪≫ w).hom T ⊤ t :=
    (congrArg (fun x : Γ(N,⊤) => eAlt.hom.app ⊤ (actualNativePullSection j N ⊤ x)) hE).trans hV
  have hRead : L (actualNativePullSection j N ⊤ (E s)) = t :=
    (actual_native_pullback_trace_sections_iso_readback k (eR ≪≫ w) T eAlt _ t).2 hRaw
  exact hRead.symm

end
end BiranII.NativeCentralSameSeamCoefficientSquare
