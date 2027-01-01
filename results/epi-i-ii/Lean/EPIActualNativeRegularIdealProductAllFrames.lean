import EPIActualNativeRegularIdealSiteTensorProductIso
import EPIActualNativeSiteTensorIdealMultiplication
import EPIActualNativeOpenTensorPairFrame

/-! A single actual ideal multiplication isomorphism sends every
literal pair of native frame generators to the corresponding
original product frame, provided its included value is their product.
This preserves the particular frame, not just existence of an iso. -/
noncomputable section
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularIdealProductSameInsertion EPI.ActualNativeRegularIdealPullback
open EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_regular_ideal_product_iso_on_all_frames
    {X : Scheme.{u}} (I J L : X.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) (hJ : RegularPrincipalAroundEveryPoint J)
    (hL : L=I*J) :
    ∃ e : siteTensor I.sheaf J.sheaf ≅ L.sheaf,
      ∀ (U : X.Opens)
        (a : O U.toScheme ≅ I.sheaf.restrict U.ι)
        (b : O U.toScheme ≅ J.sheaf.restrict U.ι)
        (c : O U.toScheme ≅ L.sheaf.restrict U.ι),
        (let x : Γ(X,U) := I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a)
         let y : Γ(X,U) := J.sheafι.app U (ambientCompatibleFrameSection J.sheaf U b)
         let z : Γ(X,U) := L.sheafι.app U (ambientCompatibleFrameSection L.sheaf U c)
         x*y=z) →
        e.hom.app U (ambientCompatibleFrameSection (siteTensor I.sheaf J.sheaf) U
          (actualNativeOpenTensorPairFrame I.sheaf J.sheaf U a b)) =
          ambientCompatibleFrameSection L.sheaf U c := by
  subst L
  obtain ⟨e,he⟩ := exists_actual_native_regular_ideal_site_tensor_product_iso I J hI hJ
  have hMap : e.hom ≫ (I*J).sheafι =
      actualNativeSiteTensorIdealMultiplication I J.sheaf ≫ J.sheafι := by
    let a := (TauCeti.SheafOfModules.tensorProductIso X.sheaf I.sheaf J.sheaf).hom
    let b := EPI.SchemeActualIdealTimesModule.tensorSheafificationComparison I J.sheaf
    let c := EPI.SchemeActualIdealTimesModule.inclusion I J.sheaf
    let d := J.sheafι
    have h : (a≫b≫c)≫d = a≫b≫c≫d :=
      (Category.assoc a (b≫c) d).trans (congrArg (a≫·) (Category.assoc b c d))
    exact he.trans h.symm
  refine ⟨e,?_⟩
  intro U a b c hc
  let s := ambientCompatibleFrameSection I.sheaf U a
  let t := ambientCompatibleFrameSection J.sheaf U b
  let z := ambientCompatibleFrameSection (siteTensor I.sheaf J.sheaf) U
    (actualNativeOpenTensorPairFrame I.sheaf J.sheaf U a b)
  have hz : z = pureSection I.sheaf J.sheaf U s t :=
    actual_native_open_tensor_pair_frame_is_pure I.sheaf J.sheaf U a b
  apply ((I*J).sheafι_app_injective U)
  let m : siteTensor I.sheaf J.sheaf ⟶ O X := actualNativeSiteTensorIdealMultiplication I J.sheaf ≫ J.sheafι
  let H : X.Modules := siteTensor I.sheaf J.sheaf
  let q : H ⟶ O X := e.hom≫(I*J).sheafι
  have h₁ : Scheme.Modules.Hom.app (X := X) q U z = Scheme.Modules.Hom.app (X := X) m U z :=
    congrArg (fun k : H ⟶ O X => Scheme.Modules.Hom.app (X := X) k U z) hMap
  have h₂ : Scheme.Modules.Hom.app (X := X) m U z =
      Scheme.Modules.Hom.app (X := X) m U (pureSection I.sheaf J.sheaf U s t) :=
    congrArg (Scheme.Modules.Hom.app (X := X) m U).hom hz
  exact h₁.trans (h₂.trans ((actual_native_siteTensor_two_ideal_multiplication_on_pure I J U s t).trans hc))

end EPI.ActualSiteTensorSection
