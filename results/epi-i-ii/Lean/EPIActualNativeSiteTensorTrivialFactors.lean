import EPIActualSiteTensorLocalFrameValue

/-! Literal site tensor powers of the actual native sheaf modules.
A fixed native trivialization of a factor induces the corresponding
trivialization of every tensor power without any change of schemes
or choice of a different section. -/
noncomputable section
namespace EPI.ActualNativeSiteTensorTrivialFactors
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

abbrev nativeSiteTensor (X : Scheme.{u}) (M N : X.Modules) : X.Modules :=
  TauCeti.SheafOfModules.tensorProduct X.sheaf M N

def nativeSiteTensorPower (X : Scheme.{u}) (M : X.Modules) : ℕ → X.Modules
  | 0 => O X
  | n+1 => nativeSiteTensor X (nativeSiteTensorPower X M n) M

def nativeSiteTensorPowerOfTrivial (X : Scheme.{u}) (M : X.Modules) (e : M ≅ O X) :
    (n : ℕ) → nativeSiteTensorPower X M n ≅ O X
  | 0 => Iso.refl _
  | n+1 =>
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := nativeSiteTensorPower X M n) e ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoRight X.sheaf (nativeSiteTensorPower X M n) ≪≫
      nativeSiteTensorPowerOfTrivial X M e n

def nativeSiteTensorRemoveTwoTrivialFactors (X : Scheme.{u}) (A F D : X.Modules)
    (eF : F ≅ O X) (eD : D ≅ O X) (k : ℕ) :
    nativeSiteTensor X (nativeSiteTensor X A F) (nativeSiteTensorPower X D k) ≅ A :=
  TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := nativeSiteTensor X A F)
    (nativeSiteTensorPowerOfTrivial X D eD k) ≪≫
    TauCeti.SheafOfModules.tensorProductUnitIsoRight X.sheaf (nativeSiteTensor X A F) ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := A) eF ≪≫
    TauCeti.SheafOfModules.tensorProductUnitIsoRight X.sheaf A

end EPI.ActualNativeSiteTensorTrivialFactors
