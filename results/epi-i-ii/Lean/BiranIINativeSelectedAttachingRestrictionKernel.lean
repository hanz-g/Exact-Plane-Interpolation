import BiranIINativeSelectedAttachingTwistShift
import BiranIINativeSiteTensorSwapLastIso
import BiranIINativeClosedIdealLineExact
import BiranIINativeGroundSectionsKernel
import BiranIINativeIsoGroundGlobalSections

namespace BiranII.NativeSelectedAttachingRestrictionKernel
open CategoryTheory AlgebraicGeometry Scheme.Modules TopologicalSpace
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open EPI.ActualNativeRegularIdealPullback
open BiranII.NativeProjectiveHyperplaneIdealFrameFlexible BiranII.NativeSelectedAttachingTwistShift
open BiranII.NativeSiteTensorSwapLastIso BiranII.NativeCofinalSiteTensorFrame
open BiranII.NativeClosedIdealLineExact BiranII.NativeGroundSectionsKernel
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeIsoGroundGlobalSections
open BiranII.NativeIdealLineMultiplication BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [Field k]
local notation "G" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "P" => (Proj G)

abbrev sameNativeWeightedDegree {X E : Scheme.{u}} (p : X ⟶ E) (w : E ⟶ P)
    (H : X.IdealSheafData) (d : ℤ) : X.Modules :=
  siteTensor ((pullback p).obj ((pullback w).obj (Proj.twistingSheaf G d))) H.sheaf

theorem actual_native_attaching_weighted_minus_one
    {X E : Scheme.{u}} (p : X ⟶ E) (w : E ⟶ P)
    (H D : X.IdealSheafData)
    (hD : (nativeHyperplaneIdeal (k := k) (none : Option (Fin 2))).comap (p ≫ w) = D)
    (hRegD : RegularPrincipalAroundEveryPoint D)
    (hH : HasNativeCofinalFrames H.sheaf) (d : ℤ) :
    Nonempty (siteTensor (sameNativeWeightedDegree k p w H d) D.sheaf ≅
      sameNativeWeightedDegree k p w H (d-1)) := by
  let T := (pullback p).obj ((pullback w).obj (Proj.twistingSheaf G d))
  let T' := (pullback p).obj ((pullback w).obj (Proj.twistingSheaf G (d-1)))
  have hT : HasNativeCofinalFrames T := pullback_hasNativeCofinalFrames p _
    (pullback_hasNativeCofinalFrames w _ (actual_native_labelled_plane_signed_frames k d))
  have hDF : HasNativeCofinalFrames D.sheaf := ideal_hasNativeCofinalFrames D hRegD
  obtain ⟨eSwap⟩ := actual_native_site_tensor_swap_last_iso_of_cofinal_frames T H.sheaf D.sheaf hT hH hDF
  obtain ⟨q⟩ := actual_native_attaching_twist_shift k (p ≫ w) D hD hRegD d
  let e₁ : T ≅ (pullback (p ≫ w)).obj (Proj.twistingSheaf G d) :=
    (pullbackComp p w).app _
  let e₂ : T' ≅ (pullback (p ≫ w)).obj (Proj.twistingSheaf G (d-1)) :=
    (pullbackComp p w).app _
  let eT : siteTensor T D.sheaf ≅ T' :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := D.sheaf) e₁ ≪≫ q ≪≫ e₂.symm
  exact ⟨eSwap ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := H.sheaf) eT⟩

/-- The input positive line is the actual L selected by its original trace.
The restriction map is the same native adjunction unit at the true
subscheme cut out by D; not a map on a chosen replacement module. -/
theorem actual_native_attaching_restriction_kernel_is_weighted_minus_one
    {X E : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (p : X ⟶ E) (w : E ⟶ P) (H D : X.IdealSheafData)
    (hD : (nativeHyperplaneIdeal (k := k) (none : Option (Fin 2))).comap (p ≫ w) = D)
    (hRegD : RegularPrincipalAroundEveryPoint D)
    (hH : HasNativeCofinalFrames H.sheaf) (d : ℤ) (L : X.Modules)
    (hL : L ≅ sameNativeWeightedDegree k p w H d) :
    Nonempty (Γ(sameNativeWeightedDegree k p w H (d-1),⊤) ≃ₗ[k]
      LinearMap.ker (nativeActualGroundSectionsMap k (nativePushPullLineUnit D.subschemeι L))) := by
  let T := (pullback p).obj ((pullback w).obj (Proj.twistingSheaf G d))
  have hT := pullback_hasNativeCofinalFrames p ((pullback w).obj (Proj.twistingSheaf G d))
    (pullback_hasNativeCofinalFrames w _ (actual_native_labelled_plane_signed_frames k d))
  have hM := actual_site_tensor_has_native_cofinal_frames T H.sheaf hT hH
  have hLF : HasNativeCofinalFrames L := by
    intro U x hx
    obtain ⟨V,hVU,hxV,⟨e⟩⟩ := hM U x hx
    exact ⟨V,hVU,hxV,⟨e ≪≫ (restrictFunctor V.ι).mapIso hL.symm⟩⟩
  obtain ⟨hzero,hExact⟩ := actual_native_closed_ideal_line_shortExact D L hLF
  let S := ShortComplex.mk (nativeIdealLineMultiplication D L) (nativePushPullLineUnit D.subschemeι L) hzero
  obtain ⟨eK,_⟩ := actual_native_ground_sections_kernel k S hExact
  obtain ⟨eM⟩ := actual_native_attaching_weighted_minus_one k p w H D hD hRegD hH d
  let e : siteTensor L D.sheaf ≅ sameNativeWeightedDegree k p w H (d-1) :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := D.sheaf) hL ≪≫ eM
  exact ⟨(nativeActualModuleIsoGroundSections k e.symm).trans eK⟩

end
end BiranII.NativeSelectedAttachingRestrictionKernel
