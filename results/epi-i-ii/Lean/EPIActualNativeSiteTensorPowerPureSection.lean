import EPIActualNativeSiteTensorTrivialFactors

/-! The literal pure section of the already fixed native sheaf tensor
power. This is a shared definition for actual regular ideal powers
and named W line powers. No physical trace is asserted here. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeSiteTensorTrivialFactors EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

def nativeSiteTensorPowerPureSection
    {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    (n : ℕ) → Γ(nativeSiteTensorPower X M n,U)
  | 0 => (1 : Γ(X,U))
  | n+1 => pureSection (nativeSiteTensorPower X M n) M U
    (nativeSiteTensorPowerPureSection M U s n) s

theorem nativeSiteTensorPowerPureSection_zero
    {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    nativeSiteTensorPowerPureSection M U s 0 = (1 : Γ(X,U)) := rfl

theorem nativeSiteTensorPowerPureSection_succ
    {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) (n : ℕ) :
    nativeSiteTensorPowerPureSection M U s (n+1) =
      pureSection (nativeSiteTensorPower X M n) M U
        (nativeSiteTensorPowerPureSection M U s n) s := rfl

end EPI.ActualNativeRegularIdealTensorPower
