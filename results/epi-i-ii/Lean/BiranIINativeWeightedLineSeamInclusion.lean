import BiranIINativeWeightedLineImageInclusion
import BiranIINativeWeightedLineOffSupportMap
import BiranIINativePullbackTopUnitNaturality

/-! Canonical actual section restriction of the weighted line along
a genuine seam missing the support of its weighted ideal. The
upstairs-to-base line image and the seam trivialization use the
same inclusion; a section is not transported by an unrelated iso. -/
namespace BiranII.NativeWeightedLineSeamInclusion
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativePullbackSections
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.NativeIdealDirectImage BiranII.NativeIdealLineMultiplication
open BiranII.NativeWeightedLineImageInclusion BiranII.NativeWeightedLineOffSupportMap
open BiranII.NativePullbackTopUnitNaturality
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_weighted_line_seam_inclusion
    {X Y Z : Scheme.{u}} (p : X ⟶ Y) (i : Z ⟶ X) (T : Y.Modules)
    (H : X.IdealSheafData) (K : Y.IdealSheafData) (L : X.Modules)
    (hT : HasNativeCofinalFrames T)
    (eL : L ≅ siteTensor ((pullback p).obj T) H.sheaf)
    (eH : (pushforward p).obj H.sheaf ≅ K.sheaf)
    (hH : eH.hom ≫ K.sheafι ≫ nativeStructureDirectImage p =
      (pushforward p).map H.sheafι) (hOff : H.comap i = ⊤) :
    ∃ (eD : (pushforward p).obj L ≅ siteTensor T K.sheaf)
      (eZ : (pullback i).obj L ≅ (pullback i).obj ((pullback p).obj T)),
      ∀ s : Γ(L,⊤), eZ.hom.app ⊤ (actualNativePullSection i L ⊤ s) =
        actualNativePullSection i ((pullback p).obj T) ⊤
          (actualNativePullSection p T ⊤
            ((nativeIdealLineMultiplication K T).app ⊤ (eD.hom.app ⊤ s))) := by
  let Q := (pullback p).obj T
  let μ := eL.hom ≫ nativeIdealLineMultiplication H Q
  obtain ⟨eD,hD⟩ := actual_native_weighted_line_image_with_inclusion p T H K L hT eL eH hH
  have hQ : HasNativeCofinalFrames Q := pullback_hasNativeCofinalFrames p T hT
  let _ : IsIso ((pullback i).map (nativeIdealLineMultiplication H Q)) :=
    actual_native_weighted_line_mul_pullback_isIso_off_support H Q hQ i hOff
  have hm : IsIso ((pullback i).map μ) := by
    change IsIso ((pullback i).map (eL.hom ≫ nativeIdealLineMultiplication H Q))
    rw [Functor.map_comp]
    infer_instance
  let _ : IsIso ((pullback i).map μ) := hm
  refine ⟨eD,asIso ((pullback i).map μ),?_⟩
  intro s
  have hs := congrArg
    (fun q : (pushforward p).obj L ⟶ (pushforward p).obj Q => q.app ⊤ s) hD
  change μ.app ⊤ s = actualNativePullSection p T ⊤
    ((nativeIdealLineMultiplication K T).app ⊤ (eD.hom.app ⊤ s)) at hs
  exact (actual_native_pullback_top_unit_naturality i μ s).trans
    (congrArg (actualNativePullSection i Q ⊤) hs)

end
end BiranII.NativeWeightedLineSeamInclusion
