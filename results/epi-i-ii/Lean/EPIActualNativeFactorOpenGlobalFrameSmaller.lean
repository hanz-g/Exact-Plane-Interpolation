import EPIActualNativeFactorOpenGlobalFrameValue

/-! The very same chosen global factor-open trivialization reads
the pulled local basis on every genuine smaller inverse-image
open. The image of 1 is the actual native pulled section, so
there is no extra unit in a later closed frame comparison. -/
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_factor_open_global_frame_value_smaller
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U V : Y.Opens) (hV : V≤U)
    (a : X ⟶ U.toScheme) (ha : a≫U.ι=f)
    (M : Y.Modules) (e : O U.toScheme ≅ M.restrict U.ι)
    (h : (⊤ : X.Opens)≤f⁻¹ᵁ U)
    (b : O V.toScheme ≅ M.restrict V.ι)
    (hb : ambientCompatibleFrameSection M V b =
      M.presheaf.map (homOfLE hV).op (ambientCompatibleFrameSection M U e)) :
    let W := f⁻¹ᵁ V
    (actualNativeFactorOpenGlobalFrame f U a ha M e).hom.app W (1 : Γ(X,W)) =
      ambientCompatibleFrameSection ((pullback f).obj M) W (pullbackOpenFrame f V M b) := by
  let W := f⁻¹ᵁ V
  let P := (pullback f).obj M
  let E := actualNativeFactorOpenGlobalFrame f U a ha M e
  let s := ambientCompatibleFrameSection M U e
  let t := ambientCompatibleFrameSection M V b
  have h₀ := actual_native_factor_open_global_frame_value f U a ha M e h
  have hN := ConcreteCategory.congr_hom (E.hom.mapPresheaf.naturality W.leTop.op) (1 : Γ(X,⊤))
  have h1 : (X.presheaf.map W.leTop.op) (1 : Γ(X,⊤))=(1 : Γ(X,W)) :=
    map_one (X.presheaf.map W.leTop.op).hom
  have hR : E.hom.app W (1 : Γ(X,W)) = P.presheaf.map W.leTop.op (E.hom.app ⊤ (1 : Γ(X,⊤))) :=
    (congrArg (E.hom.app W).hom h1.symm).trans hN
  have hᵣ := actualNativePullSectionLE_restrict_source f M U h (show W ≤ ⊤ from le_top) s
  have h₁ : actualNativePullSectionLE f M V W le_rfl t =
      actualNativePullSectionLE f M U W ((show W ≤ ⊤ from le_top).trans h) s :=
    (congrArg (actualNativePullSectionLE f M V W le_rfl) hb).trans
      (actualNativePullSectionLE_restrict_target f M hV W le_rfl s)
  have h₂ : actualNativePullSectionLE f M V W le_rfl t = actualNativePullSection f M V t := by
    let k : W ⟶ W := homOfLE le_rfl
    have hk : k=𝟙 W := Subsingleton.elim _ _
    change P.presheaf.map k.op (actualNativePullSection f M V t)=actualNativePullSection f M V t
    rw [hk]
    exact ConcreteCategory.congr_hom (P.presheaf.map_id (op W)) (actualNativePullSection f M V t)
  exact hR.trans ((congrArg (P.presheaf.map W.leTop.op).hom h₀).trans
    (hᵣ.trans (h₁.symm.trans (h₂.trans (actual_pullback_open_frame_ambient_section f V M b).symm))))

end EPI.ActualNativePulledFrameUnit
