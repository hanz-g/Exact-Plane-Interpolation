import BiranIILiteralOpenTensorRestriction

/-! Two actual locally framed modules give cofinal frames of their
same named native site tensor. Only an object-level comparison:
no assertion about pure-tensor section evaluation is made. -/
namespace BiranII.NativeCofinalSiteTensorFrame
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.LiteralOpenTensorRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actual_site_tensor_frame_on_same_open
    {X : Scheme.{u}} (U : X.Opens) (M N : X.Modules)
    (eM : O U.toScheme ≅ M.restrict U.ι)
    (eN : O U.toScheme ≅ N.restrict U.ι) :
    O U.toScheme ≅ (restrictFunctor U.ι).obj (TauCeti.SheafOfModules.tensorProduct X.sheaf M N) := by
  let S := U.toScheme
  let OM : S.Modules := O S
  let Ms : S.Modules := M.restrict U.ι
  let Ns : S.Modules := N.restrict U.ι
  let a : TauCeti.SheafOfModules.tensorProduct S.sheaf Ms Ns ≅
      TauCeti.SheafOfModules.tensorProduct S.sheaf OM Ns :=
    TauCeti.SheafOfModules.tensorProductCongrLeft S.sheaf eM.symm
  let b : TauCeti.SheafOfModules.tensorProduct S.sheaf OM Ns ≅
      TauCeti.SheafOfModules.tensorProduct S.sheaf OM OM :=
    TauCeti.SheafOfModules.tensorProductCongrRight S.sheaf eN.symm
  let c : TauCeti.SheafOfModules.tensorProduct S.sheaf OM OM ≅ OM :=
    TauCeti.SheafOfModules.tensorProductUnitIsoLeft S.sheaf OM
  exact (actualLiteralOpenRestrictTensorIso U M N ≪≫ a ≪≫ b ≪≫ c).symm

theorem actual_site_tensor_has_native_cofinal_frames
    {X : Scheme.{u}} (M N : X.Modules)
    (hM : HasNativeCofinalFrames M) (hN : HasNativeCofinalFrames N) :
    HasNativeCofinalFrames (TauCeti.SheafOfModules.tensorProduct X.sheaf M N) := by
  intro U x hx
  obtain ⟨V,hVU,hxV,⟨eM⟩⟩ := hM U x hx
  obtain ⟨W,hWV,hxW,⟨eN⟩⟩ := hN V x hxV
  exact ⟨W,hWV.trans hVU,hxW,
    ⟨actual_site_tensor_frame_on_same_open W M N (restrictNativeFrame M (homOfLE hWV) eM) eN⟩⟩

theorem actual_affine_cofinal_native_frames
    {X : Scheme.{u}} (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (U : X.Opens) (x : X) (hx : x ∈ U) :
    ∃ V : X.affineOpens, V.val ≤ U ∧ x ∈ V.val ∧
      Nonempty (O V.val.toScheme ≅ M.restrict V.val.ι) := by
  obtain ⟨W,hWU,hxW,⟨e⟩⟩ := hM U x hx
  obtain ⟨V,hV,hxV,hVW⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxW
  exact ⟨⟨V,hV⟩,hVW.trans hWU,hxV,⟨restrictNativeFrame M (homOfLE hVW) e⟩⟩

end
end BiranII.NativeCofinalSiteTensorFrame
