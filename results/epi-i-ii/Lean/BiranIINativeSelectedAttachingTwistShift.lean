import BiranIINativeProjectiveHyperplaneIdealIsoFlexible
import BiranIINativeProjectiveHyperplaneRegularAtlasFlexible
import BiranIINativeSignedProjTensorIso
import EPIActualNativePullbackTensorCofinalIso

namespace BiranII.NativeSelectedAttachingTwistShift
open CategoryTheory AlgebraicGeometry Scheme.Modules TopologicalSpace
open BiranII.NativeProjectiveHyperplaneIdealFrameFlexible BiranII.NativeProjectiveHyperplaneIdealIsoFlexible
open BiranII.NativeProjectiveHyperplaneRegularAtlasFlexible
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [Field k]
local notation "G" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "P" => (Proj G)

theorem actual_native_labelled_plane_signed_frames (d : ℤ) :
    HasNativeCofinalFrames (Proj.twistingSheaf G d) := by
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hxs (j : Option (Fin 2)) : xs j ∈ G 1 := MvPolynomial.X_mem_homogeneousSubmodule j
  have hcov : (⨆ j, Proj.basicOpen G (xs j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  exact proj_hasNativeCofinalFrames xs hxs hcov d

theorem actual_native_attaching_ideal_pullback_signed_frame
    {X : Scheme.{u}} (f : X ⟶ P) (D : X.IdealSheafData)
    (hD : (nativeHyperplaneIdeal (k := k) (none : Option (Fin 2))).comap f = D)
    (hRegD : RegularPrincipalAroundEveryPoint D) :
    Nonempty ((pullback f).obj (Proj.twistingSheaf G (-1)) ≅ D.sheaf) := by
  let H : (Proj G).IdealSheafData := nativeHyperplaneIdeal (k := k) (none : Option (Fin 2))
  have hH : RegularPrincipalAroundEveryPoint H := actual_native_hyperplane_regular_atlas (k := k) (none : Option (Fin 2))
  obtain ⟨e,_⟩ := exists_native_pullback_regular_ideal_iso_of_atlases f H D hD hH hRegD
  exact ⟨(pullback f).mapIso (nativeProjectiveHyperplaneIdealIso (k := k) (none : Option (Fin 2))) ≪≫ e⟩

theorem actual_native_attaching_twist_shift
    {X : Scheme.{u}} (f : X ⟶ P) (D : X.IdealSheafData)
    (hD : (nativeHyperplaneIdeal (k := k) (none : Option (Fin 2))).comap f = D)
    (hRegD : RegularPrincipalAroundEveryPoint D) (d : ℤ) :
    Nonempty (siteTensor ((pullback f).obj (Proj.twistingSheaf G d)) D.sheaf ≅
      (pullback f).obj (Proj.twistingSheaf G (d-1))) := by
  obtain ⟨e⟩ := actual_native_attaching_ideal_pullback_signed_frame k f D hD hRegD
  obtain ⟨q⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames f
    (Proj.twistingSheaf G d) (Proj.twistingSheaf G (-1))
    (actual_native_labelled_plane_signed_frames k d) (actual_native_labelled_plane_signed_frames k (-1))
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hxs (j : Option (Fin 2)) : xs j ∈ G 1 := MvPolynomial.X_mem_homogeneousSubmodule j
  have hcov : (⨆ j, Proj.basicOpen G (xs j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  let μ := Proj.twistingSheaf.nativeSignedProjTensorIso xs hxs hcov d (-1)
  let hd : d + (-1 : ℤ) = d - 1 := by omega
  exact ⟨TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
      (M := (pullback f).obj (Proj.twistingSheaf G d)) e.symm ≪≫ q.symm ≪≫
      (pullback f).mapIso μ ≪≫ (pullback f).mapIso (eqToIso (congrArg (Proj.twistingSheaf G) hd))⟩
end
end BiranII.NativeSelectedAttachingTwistShift
