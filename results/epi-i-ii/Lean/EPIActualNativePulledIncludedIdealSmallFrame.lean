import EPIActualNativePulledIncludedFrameAllOpens
import EPIActualNativePulledProductSameInsertionSmallFrameValue

/-! On an arbitrary smaller actual source open, the same native
included ideal map reads exactly the restricted pulled generator.
A same-inclusion ideal iso preserves that literal smaller frame. -/
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularProductPullback
open EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame EPI.ActualOpenModuleFrame
open EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_pulled_included_ideal_small_frame_value
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (U : Y.Opens) (T : X.Opens) (hT : T≤f⁻¹ᵁ U)
    (a : O U.toScheme ≅ I.sheaf.restrict U.ι) :
    (nativePulledIncludedIdeal f I).app T
      (ambientCompatibleFrameSection ((pullback f).obj I.sheaf) T (restrictedPulledProductFrame f I.sheaf U T hT a)) =
      f.appLE U T hT (I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a)) := by
  let M := (pullback f).obj I.sheaf
  let V := f⁻¹ᵁ U
  let e := pullbackOpenFrame f U I.sheaf a
  let j : T ⟶ V := homOfLE hT
  let s := ambientCompatibleFrameSection M V e
  let φ := nativePulledIncludedIdeal f I
  have hFrame : ambientCompatibleFrameSection M T (restrictedPulledProductFrame f I.sheaf U T hT a) =
      M.presheaf.map j.op s := actual_over_site_frame_section_restrict M hT e
  let ρ : Γ(X,V) ⟶ Γ(X,T) := X.presheaf.map j.op
  let x : Γ(X,T) := φ.app T (M.presheaf.map j.op s)
  let y : Γ(X,V) := φ.app V s
  let c : Γ(Y,U) := I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a)
  have h₁ : (φ.app T (ambientCompatibleFrameSection M T
      (restrictedPulledProductFrame f I.sheaf U T hT a)) : Γ(X,T)) = x :=
    congrArg (φ.app T).hom hFrame
  have h₂ : x = ρ y := ConcreteCategory.congr_hom (φ.mapPresheaf.naturality j.op) s
  have h₃ : ρ y = f.appLE U T hT c :=
    congrArg ρ.hom (actual_native_pulled_included_ideal_value_of_frame f I U a)
  exact h₁.trans (h₂.trans h₃)

theorem actual_native_regular_pulled_ideal_same_insertion_small_frame_value
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) (J : X.IdealSheafData)
    (e : (pullback f).obj I.sheaf ≅ J.sheaf)
    (he : e.hom ≫ J.sheafι = nativePulledIncludedIdeal f I)
    (U : Y.Opens) (T : X.Opens) (hT : T≤f⁻¹ᵁ U)
    (a : O U.toScheme ≅ I.sheaf.restrict U.ι)
    (b : O T.toScheme ≅ J.sheaf.restrict T.ι)
    (hb : J.sheafι.app T (ambientCompatibleFrameSection J.sheaf T b) =
      f.appLE U T hT (I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a))) :
    e.hom.app T (ambientCompatibleFrameSection ((pullback f).obj I.sheaf) T
      (restrictedPulledProductFrame f I.sheaf U T hT a)) =
      ambientCompatibleFrameSection J.sheaf T b := by
  let s := ambientCompatibleFrameSection ((pullback f).obj I.sheaf) T
    (restrictedPulledProductFrame f I.sheaf U T hT a)
  apply J.sheafι_app_injective T
  exact (congrArg (fun m : (pullback f).obj I.sheaf ⟶ O X => m.app T s) he).trans
    ((actual_native_pulled_included_ideal_small_frame_value f I U T hT a).trans hb.symm)
end EPI.ActualNativePulledFrameUnit
