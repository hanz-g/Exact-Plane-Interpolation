import EPIActualNativeRegularProductPullback
import EPIActualNativePullbackFrameAmbientSection

/-! The same-insertion actual regular product comparison has the
literal chosen frame multiplier after pullback, when the ambient
frame maps by that multiplier. This proof uses the real product
inclusion and its injectivity, not numerical line degrees. -/
noncomputable section
namespace EPI.ActualNativeRegularProductPullback
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.SchemeActualIdealTimesModule EPI.ActualNativePulledFrameUnit
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_pulled_product_same_insertion_frame_value
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (D : X.IdealSheafData) (M : Y.Modules) (N : X.Modules)
    (e : (pullback f).obj (product I M) ≅ product D N) (d : (pullback f).obj M ≅ N)
    (he : e.hom ≫ productι D N = (pullback f).map (productι I M) ≫ d.hom)
    (U : Y.Opens)
    (a : O U.toScheme ≅ (product I M).restrict U.ι) (c : O U.toScheme ≅ M.restrict U.ι)
    (b : O (f ⁻¹ᵁ U).toScheme ≅ (product D N).restrict (f ⁻¹ᵁ U).ι)
    (k : O (f ⁻¹ᵁ U).toScheme ≅ N.restrict (f ⁻¹ᵁ U).ι)
    (r : Γ(Y,U)) (s : Γ(X,f ⁻¹ᵁ U))
    (ha : (productι I M).app U (ambientCompatibleFrameSection (product I M) U a) =
      r • ambientCompatibleFrameSection M U c)
    (hb : (productι D N).app (f ⁻¹ᵁ U) (ambientCompatibleFrameSection (product D N) (f ⁻¹ᵁ U) b) =
      f.app U r • ambientCompatibleFrameSection N (f ⁻¹ᵁ U) k)
    (hd : d.hom.app (f ⁻¹ᵁ U)
      (ambientCompatibleFrameSection ((pullback f).obj M) (f ⁻¹ᵁ U) (pullbackOpenFrame f U M c)) =
      s • ambientCompatibleFrameSection N (f ⁻¹ᵁ U) k) :
    e.hom.app (f ⁻¹ᵁ U)
      (ambientCompatibleFrameSection ((pullback f).obj (product I M)) (f ⁻¹ᵁ U)
        (pullbackOpenFrame f U (product I M) a)) =
      s • ambientCompatibleFrameSection (product D N) (f ⁻¹ᵁ U) b := by
  let V := f ⁻¹ᵁ U
  let P := product I M
  let Q := product D N
  let H := pullback f
  let a₀ := ambientCompatibleFrameSection P U a
  let c₀ := ambientCompatibleFrameSection M U c
  let b₀ := ambientCompatibleFrameSection Q V b
  let k₀ := ambientCompatibleFrameSection N V k
  let aP := ambientCompatibleFrameSection (H.obj P) V (pullbackOpenFrame f U P a)
  let cP := ambientCompatibleFrameSection (H.obj M) V (pullbackOpenFrame f U M c)
  have hPull : (H.map (productι I M)).app V aP = f.app U r • cP :=
    (congrArg ((H.map (productι I M)).app V).hom (actual_pullback_open_frame_ambient_section f U P a)).trans
      ((actual_native_pull_section_map f (productι I M) U a₀).trans
        ((congrArg (actualNativePullSection f M U) ha).trans
          ((actualNativePullSection_mul f M U r c₀).trans
            (congrArg ((f.app U r) • ·) (actual_pullback_open_frame_ambient_section f U M c).symm))))
  apply inclusion_app_injective D N V
  calc
    _ = d.hom.app V ((H.map (productι I M)).app V aP) :=
      congrArg (fun m : H.obj P ⟶ N => m.app V aP) he
    _ = (f.app U r) • (s • k₀) :=
      (congrArg (d.hom.app V).hom hPull).trans
        ((d.hom.app_smul _ cP).trans (congrArg ((f.app U r) • ·) hd))
    _ = s • ((f.app U r) • k₀) := by rw [smul_smul,smul_smul,mul_comm]
    _ = (productι D N).app V (s • b₀) :=
      (congrArg (s • ·) hb.symm).trans ((productι D N).app_smul s b₀).symm

end EPI.ActualNativeRegularProductPullback
