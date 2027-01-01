import EPIActualNativeRegularProductPullbackAtlases
import EPISchemeActualIdealTimesModuleTensorSheafificationIso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic

/-! Reuse the strict native regular ideal-times-module pullback to identify
the genuine site tensor. The ideal which survives regularly is the first factor;
nothing is assumed about the generator of the separately framed module. -/
namespace BiranII.RegularIdealTensorPullback
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularProductPullback
open EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def actualRegularIdealTensorProductIso {X : Scheme.{u}} (J : X.IdealSheafData)
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    TauCeti.SheafOfModules.tensorProduct X.sheaf J.sheaf M ≅ product J M := by
  let f := tensorSheafificationComparison J M
  have hf : IsIso f := isIso_tensorSheafificationComparison J M (by
    intro U x hx
    obtain ⟨V,hVU,hxV,⟨e⟩⟩ := hM U x hx
    obtain ⟨s,hs⟩ := exists_ambient_basis_of_open_frame M V e V le_rfl
    exact ⟨V,hVU,hxV,s,hs⟩)
  exact TauCeti.SheafOfModules.tensorProductIso X.sheaf J.sheaf M ≪≫
    @asIso _ _ _ _ f hf

theorem actual_regular_ideal_tensor_pullback
    {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData) (D : X.IdealSheafData)
    (hD : J.comap f = D) (hJ : RegularPrincipalAroundEveryPoint J)
    (hR : RegularPrincipalAroundEveryPoint D) (M : Y.Modules) (N : X.Modules)
    (hM : HasNativeCofinalFrames M) (hN : HasNativeCofinalFrames N)
    (k : (pullback f).obj M ≅ N) :
    ∃ e : (pullback f).obj (TauCeti.SheafOfModules.tensorProduct Y.sheaf J.sheaf M) ≅
        TauCeti.SheafOfModules.tensorProduct X.sheaf D.sheaf N,
      e.hom ≫ (actualRegularIdealTensorProductIso D N hN).hom ≫ productι D N =
        (pullback f).map ((actualRegularIdealTensorProductIso J M hM).hom ≫ productι J M) ≫
          k.hom := by
  obtain ⟨e,hE⟩ := exists_native_pullback_regular_product_iso_of_atlases f J D hD hJ hR M N hM k
  let Q : Y.Modules ⥤ X.Modules := pullback f
  let S : Y.Modules := TauCeti.SheafOfModules.tensorProduct Y.sheaf J.sheaf M
  let T : X.Modules := TauCeti.SheafOfModules.tensorProduct X.sheaf D.sheaf N
  let eY : S ≅ product J M := actualRegularIdealTensorProductIso J M hM
  let eX : T ≅ product D N := actualRegularIdealTensorProductIso D N hN
  let e' : Q.obj S ≅ T := Q.mapIso eY ≪≫ e ≪≫ eX.symm
  refine ⟨e',?_⟩
  change e'.hom ≫ eX.hom ≫ productι D N = Q.map (eY.hom ≫ productι J M) ≫ k.hom
  calc
    e'.hom ≫ eX.hom ≫ productι D N =
        Q.map eY.hom ≫ e.hom ≫ productι D N := by
      simp only [e', Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.inv_hom_id_assoc,
        Functor.mapIso_hom]
    _ = Q.map eY.hom ≫ Q.map (productι J M) ≫ k.hom :=
      congrArg (Q.map eY.hom ≫ ·) hE
    _ = Q.map (eY.hom ≫ productι J M) ≫ k.hom := by
      rw [Functor.map_comp, Category.assoc]

end
end BiranII.RegularIdealTensorPullback
