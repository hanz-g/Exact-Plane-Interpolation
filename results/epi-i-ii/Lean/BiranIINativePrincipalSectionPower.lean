import BiranIINativeFramedPrincipalLocalization
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! Literal native rank-one section fractions on principal restrictions.
The resulting statements concern the actual presheaf maps and use ordinary
multiplication in the section rings (no choice of an independent base). -/
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open BiranII.NativeFramedPrincipalLocalization

namespace BiranII.NativePrincipalSectionPower
universe u
set_option autoImplicit false
noncomputable section

variable {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
  (t : Γ(X,U)) (s : Γ(M,U))
  (hs : Function.Bijective (fun r : Γ(X,U) => r • s))
  (hsm : Function.Bijective (fun r : Γ(X,X.basicOpen t) =>
    r • M.presheaf.map (homOfLE (X.basicOpen_le t)).op s))

include hU hs hsm in
theorem actual_native_principal_section_power :
    let j := homOfLE (X.basicOpen_le t)
    let t' := X.presheaf.map j.op t
    (∀ z : Γ(M,X.basicOpen t), ∃ (n : ℕ) (y : Γ(M,U)),
      t' ^ n • z = M.presheaf.map j.op y) ∧
    (∀ (n : ℕ) (y : Γ(M,U)), ∃ z : Γ(M,X.basicOpen t),
      t' ^ n • z = M.presheaf.map j.op y) ∧
    (∀ n : ℕ, Function.Injective (fun z : Γ(M,X.basicOpen t) => t' ^ n • z)) := by
  intro j t'
  let W : X.Opens := X.basicOpen t
  let _ : Module Γ(X,U) Γ(M,W) :=
    Module.compHom _ (algebraMap Γ(X,U) Γ(X,W))
  let f : Γ(M,U) →ₗ[Γ(X,U)] Γ(M,W) := nativePrincipalSectionRes M U t
  let _ : IsLocalizedModule (Submonoid.powers t) f :=
    native_framed_principal_restrict_is_localization M U hU t s hs hsm
  have hpow (n : ℕ) : (algebraMap Γ(X,U) Γ(X,W)) (t ^ n) = t' ^ n := map_pow (algebraMap Γ(X,U) Γ(X,W)) t n
  refine ⟨?_,?_,?_⟩
  · intro z
    obtain ⟨⟨y,d⟩,hy⟩ := IsLocalizedModule.surj (Submonoid.powers t) f z
    obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff (d : Γ(X,U)) t).mp d.property
    change (algebraMap Γ(X,U) Γ(X,W)) (d : Γ(X,U)) • z =
      M.presheaf.map j.op y at hy
    rw [← hn,hpow] at hy
    exact ⟨n,y,hy⟩
  · intro n y
    let d : Submonoid.powers t := ⟨t ^ n, ⟨n,rfl⟩⟩
    let z := IsLocalizedModule.mk' f y d
    have hz := IsLocalizedModule.mk'_cancel' f y d
    change (algebraMap Γ(X,U) Γ(X,W)) (t ^ n) • z =
      M.presheaf.map j.op y at hz
    rw [hpow] at hz
    exact ⟨z,hz⟩
  · intro n x y hxy
    let d : Submonoid.powers t := ⟨t ^ n,⟨n,rfl⟩⟩
    apply IsLocalizedModule.smul_injective f d
    change (algebraMap Γ(X,U) Γ(X,W)) (t ^ n) • x =
      (algebraMap Γ(X,U) Γ(X,W)) (t ^ n) • y
    rw [hpow]
    exact hxy

end
end BiranII.NativePrincipalSectionPower
