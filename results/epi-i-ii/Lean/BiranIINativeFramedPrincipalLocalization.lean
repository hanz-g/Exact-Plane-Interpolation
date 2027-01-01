import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization

/-! A rigid native rank-one frame localizes on the same affine scheme's
principal shrink, without a quasicoherent derived category import. -/
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace BiranII.NativeFramedPrincipalLocalization
universe u
set_option autoImplicit false
noncomputable section
variable {X : Scheme.{u}}

def nativePrincipalSectionRes (M : X.Modules) (U : X.Opens) (t : Γ(X,U)) :
    let _ : Module Γ(X,U) Γ(M,X.basicOpen t) :=
      Module.compHom _ (algebraMap Γ(X,U) Γ(X,X.basicOpen t))
    Γ(M,U) →ₗ[Γ(X,U)] Γ(M,X.basicOpen t) := by
  intro inst
  let _ : Module Γ(X,U) Γ(M,X.basicOpen t) := inst
  exact
    { toFun := M.presheaf.map (homOfLE (X.basicOpen_le t)).op
      map_add' := map_add _
      map_smul' := fun r s => M.map_smul (homOfLE (X.basicOpen_le t)) r s }

private def actualFrameMap (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    Γ(X,U) →ₗ[Γ(X,U)] Γ(M,U) :=
  { toFun := fun r => r • s
    map_add' := fun _ _ => add_smul _ _ _
    map_smul' := fun _ _ => mul_smul _ _ _ }

theorem native_framed_principal_restrict_is_localization
    (M : X.Modules) (U : X.Opens) (hU : IsAffineOpen U) (t : Γ(X,U))
    (s : Γ(M,U)) (hs : Function.Bijective (fun r : Γ(X,U) => r • s))
    (hsm : Function.Bijective (fun r : Γ(X,X.basicOpen t) =>
      r • M.presheaf.map (homOfLE (X.basicOpen_le t)).op s)) :
    let _ : Module Γ(X,U) Γ(M,X.basicOpen t) :=
      Module.compHom _ (algebraMap Γ(X,U) Γ(X,X.basicOpen t))
    IsLocalizedModule (Submonoid.powers t) (nativePrincipalSectionRes M U t) := by
  intro inst
  let _ : Module Γ(X,U) Γ(M,X.basicOpen t) := inst
  let _ : IsScalarTower Γ(X,U) Γ(X,X.basicOpen t) Γ(M,X.basicOpen t) :=
    IsScalarTower.of_compHom _ _ _
  let W : X.Opens := X.basicOpen t
  let sW : Γ(M,W) := M.presheaf.map (homOfLE (X.basicOpen_le t)).op s
  let f : Γ(M,U) →ₗ[Γ(X,U)] Γ(M,W) := nativePrincipalSectionRes M U t
  let e : Γ(X,U) ≃ₗ[Γ(X,U)] Γ(M,U) :=
    LinearEquiv.ofBijective (actualFrameMap M U s) hs
  let eW : Γ(X,W) ≃ₗ[Γ(X,W)] Γ(M,W) :=
    LinearEquiv.ofBijective (actualFrameMap M W sW) hsm
  let eW' : Γ(X,W) ≃ₗ[Γ(X,U)] Γ(M,W) := eW.restrictScalars Γ(X,U)
  let l : Γ(X,U) →ₗ[Γ(X,U)] Γ(X,W) := Algebra.linearMap _ _
  have hcomp : f.comp e.toLinearMap = eW'.toLinearMap.comp l := by
    apply LinearMap.ext
    intro r
    exact M.map_smul (homOfLE (X.basicOpen_le t)) r s
  let _ : IsLocalization (Submonoid.powers t) Γ(X,W) := hU.isLocalization_basicOpen t
  have hl : IsLocalizedModule (Submonoid.powers t) l := by dsimp only [l]; infer_instance
  have h₁ : IsLocalizedModule (Submonoid.powers t) (eW'.toLinearMap.comp l) :=
    (IsLocalizedModule.comp_iff_of_bijective_left (Submonoid.powers t) eW'.toLinearMap eW'.bijective).mpr hl
  exact (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers t) e.toLinearMap e.bijective).mp (show IsLocalizedModule (Submonoid.powers t) (f.comp e.toLinearMap) from hcomp.symm ▸ h₁)

end
end BiranII.NativeFramedPrincipalLocalization
