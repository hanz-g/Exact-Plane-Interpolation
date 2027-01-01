import EPIActualNativePullbackTensorCofinalIso
import EPIActualNativeRegularIdealPullbackAtlases

/-! Compose the actual module pullback isos on the two compatible
squares. The weighted ideal is the same pullback of the total-space
ideal even when the closed strict inclusion j is not flat. No
identification of closed ideal module pullback with ideal comap is
assumed. Both local frame covers come from the given actual native
line frames and the regular-principal total ideal. -/
namespace BiranII.NativeOriginalWeightedLineIsoSquares
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII.IdealModuleOpenRestriction
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open EPI.ActualNativeRegularIdealPullback EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_weighted_line_iso_of_squares
    {X0 X1 Z0 Z1 Y0 Y1 : Scheme.{u}}
    (E : Z0 ≅ Z1) (d : X0 ≅ X1) (a : Y0 ≅ Y1)
    (j0 : X0 ⟶ Z0) (j1 : X1 ⟶ Z1) (u0 : X0 ⟶ Y0) (u1 : X1 ⟶ Y1)
    (hJ : d.hom ≫ j1 = j0 ≫ E.hom) (hU : d.hom ≫ u1 = u0 ≫ a.hom)
    (I0 : Z0.IdealSheafData) (I1 : Z1.IdealSheafData) (hI : I1.comap E.hom = I0)
    (D0 : Y0.Modules) (D1 : Y1.Modules)
    (eD : (Scheme.Modules.pullback a.hom).obj D1 ≅ D0)
    (hD : HasNativeCofinalFrames D1) (hReg : RegularPrincipalAroundEveryPoint I1) :
    Nonempty ((Scheme.Modules.pullback E.hom).obj I1.sheaf ≅ I0.sheaf) ∧
      Nonempty ((Scheme.Modules.pullback d.hom).obj
          (siteTensor ((Scheme.Modules.pullback u1).obj D1) ((Scheme.Modules.pullback j1).obj I1.sheaf)) ≅
        siteTensor ((Scheme.Modules.pullback u0).obj D0) ((Scheme.Modules.pullback j0).obj I0.sheaf)) := by
  let eI : (Scheme.Modules.pullback E.hom).obj I1.sheaf ≅ I0.sheaf :=
    actualIdealOpenPullbackIso I1 E.hom ≪≫
      eqToIso (congrArg (fun J : Z0.IdealSheafData => J.sheaf) hI)
  let eU : (Scheme.Modules.pullback d.hom).obj ((Scheme.Modules.pullback u1).obj D1) ≅
      (Scheme.Modules.pullback u0).obj D0 :=
    (pullbackComp d.hom u1).app D1 ≪≫ (pullbackCongr hU).app D1 ≪≫
      ((pullbackComp u0 a.hom).app D1).symm ≪≫ (Scheme.Modules.pullback u0).mapIso eD
  let eJ : (Scheme.Modules.pullback d.hom).obj ((Scheme.Modules.pullback j1).obj I1.sheaf) ≅
      (Scheme.Modules.pullback j0).obj I0.sheaf :=
    (pullbackComp d.hom j1).app I1.sheaf ≪≫ (pullbackCongr hJ).app I1.sheaf ≪≫
      ((pullbackComp j0 E.hom).app I1.sheaf).symm ≪≫ (Scheme.Modules.pullback j0).mapIso eI
  have hUFr := pullback_hasNativeCofinalFrames u1 D1 hD
  have hJFr := pullback_hasNativeCofinalFrames j1 I1.sheaf (ideal_hasNativeCofinalFrames I1 hReg)
  obtain ⟨eT⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames d.hom
      ((Scheme.Modules.pullback u1).obj D1) ((Scheme.Modules.pullback j1).obj I1.sheaf) hUFr hJFr
  exact ⟨⟨eI⟩, ⟨eT ≪≫
    TauCeti.SheafOfModules.tensorProductCongrLeft X0.sheaf
      (N := (Scheme.Modules.pullback d.hom).obj ((Scheme.Modules.pullback j1).obj I1.sheaf)) eU ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight X0.sheaf
      (M := (Scheme.Modules.pullback u0).obj D0) eJ⟩⟩

end
end BiranII.NativeOriginalWeightedLineIsoSquares
