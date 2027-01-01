import EPIActualNativeSiteTensorPowerPureSection

/-! Restriction of the exact shared native O-seeded repeated pure section. No new power or tensor object. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
theorem native_site_tensor_power_pure_section_restrict
    {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (f : V⟶U)
    (s : Γ(M,U)) (n : ℕ) :
    (nativeSiteTensorPower X M n).presheaf.map f.op
      (nativeSiteTensorPowerPureSection M U s n)=
    nativeSiteTensorPowerPureSection M V (M.presheaf.map f.op s) n := by
  induction n with
  | zero =>
    change X.presheaf.map f.op (1 : Γ(X,U))=(1 : Γ(X,V))
    exact map_one (X.presheaf.map f.op).hom
  | succ n ih =>
    let N := nativeSiteTensorPower X M n
    let t := nativeSiteTensorPowerPureSection M U s n
    let v := M.presheaf.map f.op s
    change (siteTensor N M).presheaf.map f.op (pureSection N M U t s)=
      pureSection N M V (nativeSiteTensorPowerPureSection M V v n) v
    exact (pureSection_restrict N M f t s).trans
      (congrArg (fun r : Γ(N,V) => pureSection N M V r v) ih)

end EPI.ActualNativeRegularIdealTensorPower
