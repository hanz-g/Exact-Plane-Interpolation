import EPIActualNativeSiteTensorPowerPureSection
import EPIActualNativePulledIdealPowerTensorSum

/-! Exact power of the real scalar on repeated pure sections of
the named native tensor powers. These are literal maps, so scalar
normalizations do not silently disappear in the old/W calibration. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem native_site_tensor_power_pure_section_smul
    {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (r : Γ(X,U)) (s : Γ(M,U)) (n : ℕ) :
    nativeSiteTensorPowerPureSection M U (r • s) n =
      r^n • nativeSiteTensorPowerPureSection M U s n := by
  induction n with
  | zero =>
    change (1 : Γ(X,U)) = r^0 • (1 : Γ(X,U))
    rw [pow_zero,one_smul]
  | succ n ih =>
    change pureSection (nativeSiteTensorPower X M n) M U
      (nativeSiteTensorPowerPureSection M U (r • s) n) (r • s) = _
    rw [ih,pureSection_smul_smul,pow_succ]
    rfl

theorem native_site_tensor_power_congr_on_pure_section
    {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (U : X.Opens) (s : Γ(M,U)) (n : ℕ) :
    (nativeSiteTensorPowerCongr e n).hom.app U (nativeSiteTensorPowerPureSection M U s n) =
      nativeSiteTensorPowerPureSection N U (e.hom.app U s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let A := nativeSiteTensorPower X M n
    let B := nativeSiteTensorPower X N n
    let p : siteTensor A M ≅ siteTensor B M :=
      TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := M) (nativeSiteTensorPowerCongr e n)
    let q : siteTensor B M ≅ siteTensor B N :=
      TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (M := B) e
    let t := nativeSiteTensorPowerPureSection M U s n
    let z := nativeSiteTensorPowerPureSection N U (e.hom.app U s) n
    have hp : p.hom.app U (pureSection A M U t s) = pureSection B M U z s :=
      (pureSection_tensorCongrLeft (nativeSiteTensorPowerCongr e n) U t s).trans
        (congrArg (fun x => pureSection B M U x s) ih)
    change q.hom.app U (p.hom.app U (pureSection A M U t s)) = _
    exact (congrArg (q.hom.app U).hom hp).trans (pureSection_tensorCongrRight e U z s)

theorem native_site_tensor_power_congr_scalar_on_pure_section
    {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (U : X.Opens) (s : Γ(M,U)) (t : Γ(N,U)) (r : Γ(X,U)) (n : ℕ)
    (h : e.hom.app U s = r • t) :
    (nativeSiteTensorPowerCongr e n).hom.app U (nativeSiteTensorPowerPureSection M U s n) =
      r^n • nativeSiteTensorPowerPureSection N U t n := by
  rw [native_site_tensor_power_congr_on_pure_section e U s n,h]
  exact native_site_tensor_power_pure_section_smul N U r t n

end EPI.ActualNativeRegularIdealTensorPower
