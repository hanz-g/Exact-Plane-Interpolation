import EPIActualNativeRegularIdealProductAllFrames
import EPIActualNativePullbackTensorAllFramesIso

/-! One comparison of the two pulled ideal modules with the pulled
product isomorphism reads every literal pair of native generators
as the same pulled native product generator. Works for arbitrary
actual pullback morphisms including the closed fibres in Paper I. -/
noncomputable section
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualNativePulledFrameUnit EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem native_full_open_restriction_id {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (s : Γ(M,U)) :
    M.presheaf.map (homOfLE (le_rfl : U≤U)).op s = s := by
  rw [show (homOfLE (le_rfl : U≤U) : U ⟶ U) = 𝟙 U from Subsingleton.elim _ _,op_id]
  exact ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) s

theorem actual_native_pulled_regular_ideal_product_iso_on_all_frames
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I J L : Y.IdealSheafData)
    (hI : RegularPrincipalAroundEveryPoint I) (hJ : RegularPrincipalAroundEveryPoint J)
    (hL : L=I*J) :
    ∃ e : siteTensor ((pullback f).obj I.sheaf) ((pullback f).obj J.sheaf) ≅ (pullback f).obj L.sheaf,
      ∀ (U : Y.Opens)
        (a : O U.toScheme ≅ I.sheaf.restrict U.ι)
        (b : O U.toScheme ≅ J.sheaf.restrict U.ι)
        (c : O U.toScheme ≅ L.sheaf.restrict U.ι),
        (let x : Γ(Y,U) := I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a)
         let y : Γ(Y,U) := J.sheafι.app U (ambientCompatibleFrameSection J.sheaf U b)
         let z : Γ(Y,U) := L.sheafι.app U (ambientCompatibleFrameSection L.sheaf U c)
         x*y=z) →
        e.hom.app (f⁻¹ᵁ U)
          (ambientCompatibleFrameSection (siteTensor ((pullback f).obj I.sheaf) ((pullback f).obj J.sheaf))
            (f⁻¹ᵁ U) (actualNativePullbackTensorTargetFrame f I.sheaf J.sheaf U a b)) =
          ambientCompatibleFrameSection ((pullback f).obj L.sheaf) (f⁻¹ᵁ U) (pullbackOpenFrame f U L.sheaf c) := by
  obtain ⟨e₀,he₀⟩ := actual_native_regular_ideal_product_iso_on_all_frames I J L hI hJ hL
  obtain ⟨g,hg⟩ := actual_native_pullback_tensor_iso_on_all_frames f I.sheaf J.sheaf
    (ideal_hasNativeCofinalFrames I hI) (ideal_hasNativeCofinalFrames J hJ)
  let F := pullback f
  refine ⟨g.symm ≪≫ F.mapIso e₀,?_⟩
  intro U a b c hc
  let V := f⁻¹ᵁ U
  let M := siteTensor I.sheaf J.sheaf
  let N := siteTensor (F.obj I.sheaf) (F.obj J.sheaf)
  let t := ambientCompatibleFrameSection N V (actualNativePullbackTensorTargetFrame f I.sheaf J.sheaf U a b)
  let s := ambientCompatibleFrameSection (F.obj M) V (actualNativePullbackTensorSourceFrame f I.sheaf J.sheaf U a b)
  let z := ambientCompatibleFrameSection M U (actualNativeOpenTensorPairFrame I.sheaf J.sheaf U a b)
  have hG := hg U a b V le_rfl (1 : Γ(X,V))
  change g.hom.app V ((1 : Γ(X,V)) • (F.obj M).presheaf.map (homOfLE (le_rfl : V≤V)).op s) =
    (1 : Γ(X,V)) • N.presheaf.map (homOfLE (le_rfl : V≤V)).op t at hG
  simp only [one_smul,native_full_open_restriction_id] at hG
  have hInv : g.inv.app V t = s := by
    apply (ConcreteCategory.bijective_of_isIso (g.hom.app V)).injective
    exact (congrArg (fun h : N ⟶ N => h.app V t) g.inv_hom_id).trans hG.symm
  have hS : s = actualNativePullSection f M U z :=
    actual_pullback_open_frame_ambient_section f U M
      (actualNativeOpenTensorPairFrame I.sheaf J.sheaf U a b)
  have hC := actual_pullback_open_frame_ambient_section f U L.sheaf c
  change (F.map e₀.hom).app V (g.inv.app V t) = _
  rw [hInv,hS]
  exact (actual_native_pull_section_map f e₀.hom U z).trans
    ((congrArg (actualNativePullSection f L.sheaf U) (he₀ U a b c hc)).trans hC.symm)

end EPI.ActualSiteTensorSection
