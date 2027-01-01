import EPIActualNativeComparedPullbackFrameSection
import EPIActualNativeTriplePullbackSquareSection

/-! The same composed pullback frame, compared to the two successive
native module pullbacks, reads exactly the two successive section
pulls on any genuine smaller opens. -/
noncomputable section
namespace EPI.ActualHorizontalPullbackFrame
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_compared_pullback_frame_section_iterated
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X) (h : g≫f=k)
    (M : X.Modules) (U : X.Opens) (V : Y.Opens) (T : Z.Opens)
    (hV : V ≤ f ⁻¹ᵁ U) (hT : T ≤ g ⁻¹ᵁ V) (hT' : T ≤ k ⁻¹ᵁ U)
    (e : O U.toScheme ≅ M.restrict U.ι) :
    let N := (pullback g).obj ((pullback f).obj M)
    let E := (pullbackComp g f).app M ≪≫ (pullbackCongr h).app M
    ambientCompatibleFrameSection N T
      (restrictNativeFrame N (homOfLE hT') (comparedPullbackFrame k U M N E e)) =
      actualNativePullSectionLE g ((pullback f).obj M) V T hT
        (actualNativePullSectionLE f M U V hV (ambientCompatibleFrameSection M U e)) := by
  let N := (pullback g).obj ((pullback f).obj M)
  let E := (pullbackComp g f).app M ≪≫ (pullbackCongr h).app M
  let s := ambientCompatibleFrameSection M U e
  let t := actualNativePullSectionLE g ((pullback f).obj M) V T hT (actualNativePullSectionLE f M U V hV s)
  have hU := hT.trans ((Opens.map g.base).map (homOfLE hV)).le
  have h₁ := actual_native_pull_section_LE_comp_hom f g M U V T hV hT s
  have h₂ := actual_native_pull_section_LE_congr h M U T hU hT' s
  have hE : E.hom.app T t = actualNativePullSectionLE k M U T hT' s :=
    (congrArg (((pullbackCongr h).app M).hom.app T).hom h₁).trans h₂
  exact (actual_compared_pullback_frame_section_on_smaller k U M N E e T hT').trans
    ((congrArg (E.inv.app T).hom hE.symm).trans
      (congrArg (fun m : N ⟶ N => m.app T t) E.hom_inv_id))

end EPI.ActualHorizontalPullbackFrame
