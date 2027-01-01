import EPIActualNativeSiteTensorPowerPureRestriction
import EPIActualNativeTensorPowerPureScalar

/-! Compose the exact repeated-tensor generator comparison, a
native first-line comparison, and the named power frame comparison on
a genuine smaller open. This uses only actual native section maps,
restriction naturality and the three literal frame equalities. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem native_site_tensor_power_composite_restricted_generator_value
    {X : Scheme.{u}} {M N R D : X.Modules} {U V : X.Opens}
    (i : V ⟶ U) (n : ℕ)
    (a : nativeSiteTensorPower X M n ≅ R)
    (e : M ≅ N) (b : nativeSiteTensorPower X N n ≅ D)
    (s : Γ(M,U)) (r : Γ(R,U)) (t : Γ(N,V)) (u : Γ(D,V))
    (ha : a.hom.app U (nativeSiteTensorPowerPureSection M U s n) = r)
    (he : e.hom.app V (M.presheaf.map i.op s) = t)
    (hb : b.hom.app V (nativeSiteTensorPowerPureSection N V t n) = u) :
    (a.symm ≪≫ nativeSiteTensorPowerCongr e n ≪≫ b).hom.app V
      (R.presheaf.map i.op r) = u := by
  let A := nativeSiteTensorPower X M n
  let B := nativeSiteTensorPower X N n
  let c : A ≅ B := nativeSiteTensorPowerCongr e n
  let s₁ : Γ(M,V) := M.presheaf.map i.op s
  let p₀ : Γ(A,U) := nativeSiteTensorPowerPureSection M U s n
  let p₁ : Γ(A,V) := nativeSiteTensorPowerPureSection M V s₁ n
  let r₁ : Γ(R,V) := R.presheaf.map i.op r
  let t₁ : Γ(B,V) := nativeSiteTensorPowerPureSection N V t n
  have hP : A.presheaf.map i.op p₀ = p₁ :=
    native_site_tensor_power_pure_section_restrict M i s n
  have hNat : a.hom.app V (A.presheaf.map i.op p₀) =
      R.presheaf.map i.op (a.hom.app U p₀) :=
    ConcreteCategory.congr_hom (a.hom.mapPresheaf.naturality i.op) p₀
  have hA : a.hom.app V p₁ = r₁ :=
    (congrArg (a.hom.app V).hom hP.symm).trans
      (hNat.trans (congrArg (fun x : Γ(R,U) => R.presheaf.map i.op x) ha))
  have hInvComp : a.inv.app V (a.hom.app V p₁) = p₁ :=
    congrArg (fun m : A ⟶ A => m.app V p₁) a.hom_inv_id
  have hInv : a.inv.app V r₁ = p₁ :=
    (congrArg (a.inv.app V).hom hA).symm.trans hInvComp
  have hC : c.hom.app V p₁ = t₁ :=
    (native_site_tensor_power_congr_on_pure_section e V s₁ n).trans
      (congrArg (fun w : Γ(N,V) => nativeSiteTensorPowerPureSection N V w n) he)
  change b.hom.app V (c.hom.app V (a.inv.app V r₁)) = u
  exact (congrArg (fun x : Γ(A,V) => b.hom.app V (c.hom.app V x)) hInv).trans
    ((congrArg (b.hom.app V).hom hC).trans hb)

end EPI.ActualNativeRegularIdealTensorPower
