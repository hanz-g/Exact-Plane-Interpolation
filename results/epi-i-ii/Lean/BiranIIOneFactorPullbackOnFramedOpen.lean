import BiranIILiteralOpenTensorRestriction

/-! The actual native outer D₀ factor needs framing on only one open containing
the whole vertical immersion.  No frame on the inner horizontal/vertical product
is assumed here. -/
namespace BiranII.OneFactorPullbackOnFramedOpen
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.LiteralOpenTensorRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def oneFactorPullbackIsoOnFramedOpen
    {T X : Scheme.{u}} (j : T ⟶ X) (U : X.Opens)
    (jU : T ⟶ U.toScheme) (h : jU ≫ U.ι = j) (D M : X.Modules)
    (eD : (restrictFunctor U.ι).obj D ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    (pullback j).obj (TauCeti.SheafOfModules.tensorProduct X.sheaf D M) ≅
      TauCeti.SheafOfModules.tensorProduct T.sheaf ((pullback j).obj D) ((pullback j).obj M) := by
  let R := restrictFunctor U.ι
  let K := U.toScheme
  let Q := pullback jU
  let L := TauCeti.SheafOfModules.tensorProduct X.sheaf D M
  let eVia (F : X.Modules) : (pullback j).obj F ≅ Q.obj (R.obj F) :=
    (pullbackCongr h.symm).app F ≪≫ ((pullbackComp jU U.ι).app F).symm ≪≫
      Q.mapIso ((restrictFunctorIsoPullback U.ι).app F).symm
  let eWhole : R.obj L ≅ R.obj M :=
    actualLiteralOpenRestrictTensorIso U D M ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft K.sheaf (N := R.obj M) eD ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoLeft K.sheaf (R.obj M)
  let eD' : (pullback j).obj D ≅ SheafOfModules.unit T.ringCatSheaf :=
    eVia D ≪≫ Q.mapIso eD ≪≫ EPI.ActualPullbackOpenFrame.pullbackUnitIso jU
  let eWhole' : TauCeti.SheafOfModules.tensorProduct T.sheaf ((pullback j).obj D) ((pullback j).obj M) ≅
      Q.obj (R.obj M) :=
    TauCeti.SheafOfModules.tensorProductCongrLeft T.sheaf (N := (pullback j).obj M) eD' ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoLeft T.sheaf ((pullback j).obj M) ≪≫ eVia M
  exact eVia L ≪≫ Q.mapIso eWhole ≪≫ eWhole'.symm

end
end BiranII.OneFactorPullbackOnFramedOpen
