import BiranIIRegularIdealTensorPullback
import BiranIILiteralOpenTensorRestriction

/-! Inner horizontal/vertical tensor comparison on an entire original closed
component, using only an honest open of the upstairs scheme containing it. -/
namespace BiranII.RegularIdealTensorAlongOpenFactor
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.LiteralOpenTensorRestriction BiranII.IdealModuleOpenRestriction
open BiranII.RegularIdealTensorPullback
open EPI.ActualOpenDualFrame EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem regular_ideal_tensor_pullback_along_open_factor
    {T X : Scheme.{u}} (j : T ⟶ X) (U : X.Opens)
    (jU : T ⟶ U.toScheme) (hj : jU ≫ U.ι = j)
    (J : X.IdealSheafData) (D : T.IdealSheafData) (hD : J.comap j = D)
    (hJU : RegularPrincipalAroundEveryPoint (J.comap U.ι))
    (hR : RegularPrincipalAroundEveryPoint D) (M : X.Modules) (N : T.Modules)
    (hM : HasNativeCofinalFrames ((restrictFunctor U.ι).obj M))
    (hN : HasNativeCofinalFrames N) (k : (pullback j).obj M ≅ N) :
    Nonempty ((pullback j).obj (TauCeti.SheafOfModules.tensorProduct X.sheaf J.sheaf M) ≅
      TauCeti.SheafOfModules.tensorProduct T.sheaf D.sheaf N) := by
  let XU := U.toScheme
  let R := restrictFunctor U.ι
  let Q := pullback jU
  let JU : XU.IdealSheafData := J.comap U.ι
  let MU : XU.Modules := R.obj M
  let eVia (L : X.Modules) : (pullback j).obj L ≅ Q.obj (R.obj L) :=
    (pullbackCongr hj.symm).app L ≪≫ ((pullbackComp jU U.ι).app L).symm ≪≫
      Q.mapIso ((restrictFunctorIsoPullback U.ι).app L).symm
  let eJ : R.obj J.sheaf ≅ JU.sheaf :=
    (restrictFunctorIsoPullback U.ι).app J.sheaf ≪≫ actualIdealOpenPullbackIso J U.ι
  have hE : JU.comap jU = D :=
    (Scheme.IdealSheafData.comap_comp J jU U.ι).symm.trans
      ((congrArg (fun f : T ⟶ X => J.comap f) hj).trans hD)
  obtain ⟨eTensor,_⟩ := actual_regular_ideal_tensor_pullback jU JU D hE hJU hR MU N hM hN
    ((eVia M).symm ≪≫ k)
  let eR : R.obj (TauCeti.SheafOfModules.tensorProduct X.sheaf J.sheaf M) ≅
      TauCeti.SheafOfModules.tensorProduct XU.sheaf JU.sheaf MU :=
    actualLiteralOpenRestrictTensorIso U J.sheaf M ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft XU.sheaf (N := MU) eJ
  exact ⟨eVia _ ≪≫ Q.mapIso eR ≪≫ eTensor⟩

end
end BiranII.RegularIdealTensorAlongOpenFactor
