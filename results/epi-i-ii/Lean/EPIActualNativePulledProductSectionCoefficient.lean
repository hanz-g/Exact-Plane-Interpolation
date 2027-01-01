import EPIActualNativePulledFrameUnit
import EPIActualNativeRegularProductPullback

/-! Two exact included-section calculations on actual native product
modules: pull a physical product coefficient through a same-insertion
iso; and cancel a literal insertion that agrees with a monic product
inclusion through an actual iso. No independent frame system. -/
noncomputable section
namespace EPI.ActualNativeRegularProductPullback
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualNativePulledFrameUnit EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_pulled_product_included_section_coefficient
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (D : X.IdealSheafData) (M : Y.Modules) (N : X.Modules)
    (e : (pullback f).obj (product I M) ≅ product D N)
    (d : (pullback f).obj M ≅ N)
    (he : e.hom ≫ productι D N = (pullback f).map (productι I M) ≫ d.hom)
    (U : Y.Opens) (s : Γ(product I M,U)) (z : Γ(M,U)) (r : Γ(Y,U))
    (hs : (productι I M).app U s = r • z) :
    (productι D N).app (f ⁻¹ᵁ U) (e.hom.app (f ⁻¹ᵁ U) (actualNativePullSection f (product I M) U s)) =
      f.app U r • d.hom.app (f ⁻¹ᵁ U) (actualNativePullSection f M U z) := by
  let V := f ⁻¹ᵁ U
  let P := pullback f
  let a := actualNativePullSection f (product I M) U s
  have hA : (P.map (productι I M)).app V a = f.app U r • actualNativePullSection f M U z :=
    (actual_native_pull_section_map f (productι I M) U s).trans
      ((congrArg (actualNativePullSection f M U) hs).trans (actualNativePullSection_mul f M U r z))
  exact (congrArg (fun m : P.obj (product I M) ⟶ N => m.app V a) he).trans
    ((congrArg (d.hom.app V).hom hA).trans (d.hom.app_smul _ _))

theorem actual_native_same_product_inclusion_app_injective
    {X : Scheme.{u}} (I : X.IdealSheafData) (N L : X.Modules)
    (e : product I N ≅ L) (q : L ⟶ N)
    (he : e.hom ≫ q = productι I N) (U : X.Opens) :
    Function.Injective (q.app U) := by
  intro x y h
  have hE : e.inv ≫ productι I N = q :=
    (congrArg (e.inv ≫ ·) he.symm).trans (Iso.inv_hom_id_assoc e q)
  have h₀ (z : Γ(L,U)) : (productι I N).app U (e.inv.app U z) = q.app U z :=
    congrArg (fun m : L ⟶ N => m.app U z) hE
  exact (ConcreteCategory.bijective_of_isIso (e.inv.app U)).injective
    (inclusion_app_injective I N U ((h₀ x).trans (h.trans (h₀ y).symm)))

end EPI.ActualNativeRegularProductPullback
