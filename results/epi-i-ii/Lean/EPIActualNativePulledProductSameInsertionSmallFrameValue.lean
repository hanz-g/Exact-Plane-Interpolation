import EPIActualNativeRegularProductPullback
import EPIActualNativePullbackFrameAmbientSection
import EPIActualNativeFrameCommonRefinement
import EPIActualNativePulledProjGeneratorLERatio

/-! Same insertion on a smaller true source open. This is the literal
over-site restriction of the same pulled frame, and accepts a source
subopen without replacing it by a definitionally different preimage. -/
noncomputable section
namespace EPI.ActualNativeRegularProductPullback
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.SchemeActualIdealTimesModule EPI.ActualNativePulledFrameUnit
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualPullbackOpenFrame
open EPI.ActualNativePullbackSections EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

abbrev restrictedPulledProductFrame {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U)
    (a : O U.toScheme ≅ M.restrict U.ι) : O V.toScheme ≅ ((pullback f).obj M).restrict V.ι :=
  restrictNativeFrame ((pullback f).obj M) (homOfLE h) (pullbackOpenFrame f U M a)

theorem actual_native_restricted_pulled_frame_value
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) (a : O U.toScheme ≅ M.restrict U.ι) :
    ambientCompatibleFrameSection ((pullback f).obj M) V (restrictedPulledProductFrame f M U V h a) =
      actualNativePullSectionLE f M U V h (ambientCompatibleFrameSection M U a) :=
  (actual_over_site_frame_section_restrict ((pullback f).obj M) h (pullbackOpenFrame f U M a)).trans
    (congrArg (((pullback f).obj M).presheaf.map (homOfLE h).op).hom
      (actual_pullback_open_frame_ambient_section f U M a))

theorem actual_native_pull_section_LE_map
    {X Y : Scheme.{u}} (f : X ⟶ Y) {M N : Y.Modules} (m : M ⟶ N)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) (s : Γ(M,U)) :
    ((pullback f).map m).app V (actualNativePullSectionLE f M U V h s) =
      actualNativePullSectionLE f N U V h (m.app U s) := by
  let P := (pullback f).obj N
  let i := homOfLE h
  exact (ConcreteCategory.congr_hom (((pullback f).map m).mapPresheaf.naturality i.op)
    (actualNativePullSection f M U s)).trans
      (congrArg (P.presheaf.map i.op).hom (actual_native_pull_section_map f m U s))

theorem actual_native_pulled_product_same_insertion_small_frame_value
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (D : X.IdealSheafData) (M : Y.Modules) (N : X.Modules)
    (e : (pullback f).obj (product I M) ≅ product D N) (d : (pullback f).obj M ≅ N)
    (he : e.hom ≫ productι D N = (pullback f).map (productι I M) ≫ d.hom)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U)
    (a : O U.toScheme ≅ (product I M).restrict U.ι) (c : O U.toScheme ≅ M.restrict U.ι)
    (b : O V.toScheme ≅ (product D N).restrict V.ι)
    (k : O V.toScheme ≅ N.restrict V.ι)
    (r : Γ(Y,U)) (s : Γ(X,V))
    (ha : (productι I M).app U (ambientCompatibleFrameSection (product I M) U a) =
      r • ambientCompatibleFrameSection M U c)
    (hb : (productι D N).app V (ambientCompatibleFrameSection (product D N) V b) =
      f.appLE U V h r • ambientCompatibleFrameSection N V k)
    (hd : d.hom.app V
      (ambientCompatibleFrameSection ((pullback f).obj M) V (restrictedPulledProductFrame f M U V h c)) =
      s • ambientCompatibleFrameSection N V k) :
    e.hom.app V
      (ambientCompatibleFrameSection ((pullback f).obj (product I M)) V
        (restrictedPulledProductFrame f (product I M) U V h a)) =
      s • ambientCompatibleFrameSection (product D N) V b := by
  let P := product I M
  let Q := product D N
  let H := pullback f
  let a₀ := ambientCompatibleFrameSection P U a
  let c₀ := ambientCompatibleFrameSection M U c
  let b₀ := ambientCompatibleFrameSection Q V b
  let k₀ := ambientCompatibleFrameSection N V k
  let aP := ambientCompatibleFrameSection (H.obj P) V (restrictedPulledProductFrame f P U V h a)
  let cP := ambientCompatibleFrameSection (H.obj M) V (restrictedPulledProductFrame f M U V h c)
  let r' := f.appLE U V h r
  have hPull : (H.map (productι I M)).app V aP = r' • cP :=
    (congrArg ((H.map (productι I M)).app V).hom (actual_native_restricted_pulled_frame_value f P U V h a)).trans
      ((actual_native_pull_section_LE_map f (productι I M) U V h a₀).trans
        ((congrArg (actualNativePullSectionLE f M U V h) ha).trans
          ((actual_native_pull_section_LE_smul f M U V h r c₀).trans
            (congrArg (r' • ·) (actual_native_restricted_pulled_frame_value f M U V h c).symm))))
  apply inclusion_app_injective D N V
  calc
    _ = d.hom.app V ((H.map (productι I M)).app V aP) :=
      congrArg (fun m : H.obj P ⟶ N => m.app V aP) he
    _ = r' • (s • k₀) :=
      (congrArg (d.hom.app V).hom hPull).trans
        ((d.hom.app_smul _ cP).trans (congrArg (r' • ·) hd))
    _ = s • (r' • k₀) := by rw [smul_smul,smul_smul,mul_comm]
    _ = (productι D N).app V (s • b₀) :=
      (congrArg (s • ·) hb.symm).trans ((productι D N).app_smul s b₀).symm

end EPI.ActualNativeRegularProductPullback
