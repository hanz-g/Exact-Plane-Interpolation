import BiranIINativeAffinePrincipalFraction
import BiranIINativeSubopenFrameCoefficient

/-! The same genuine native line frame identifies each literal section
on an actual principal open with its coefficient in the affine
fraction field. These maps preserve addition and actual restriction. -/
open AlgebraicGeometry CategoryTheory Opposite
open BiranII.NativeAffinePrincipalFraction BiranII.NativeSubopenFrameCoefficient
open scoped AlgebraicGeometry

namespace BiranII.NativeFramedFractionSections
universe u
set_option autoImplicit false
noncomputable section
variable {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    [IsDomain Γ(X,U)] (hU : IsAffineOpen U)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι)

def nativeFramedFractionSections (a : Γ(X,U)) (ha : a ≠ 0) :
    Γ(M,X.basicOpen a) →+ FractionRing Γ(X,U) :=
  (nativeAffinePrincipalFraction U hU a ha).toRingHom.toAddMonoidHom.comp
    (nativeSubopenBasis M U e (X.basicOpen a) (X.basicOpen_le a)).symm.toLinearMap.toAddMonoidHom

theorem native_framed_fraction_section_injective (a : Γ(X,U)) (ha : a ≠ 0) :
    Function.Injective (nativeFramedFractionSections M U hU e a ha) :=
  (native_affine_principal_fraction_injective U hU a ha).comp
    (nativeSubopenBasis M U e (X.basicOpen a) (X.basicOpen_le a)).symm.injective

theorem native_framed_fraction_section_restrict (a b : Γ(X,U))
    (ha : a ≠ 0) (hb : b ≠ 0) (h : X.basicOpen b ≤ X.basicOpen a)
    (t : Γ(M,X.basicOpen a)) :
    nativeFramedFractionSections M U hU e b hb (M.presheaf.map (homOfLE h).op t) =
      nativeFramedFractionSections M U hU e a ha t := by
  have ht := native_subopen_frame_restrict_coefficient M U e
    (X.basicOpen a) (X.basicOpen b) (X.basicOpen_le a) h t
  change
    nativeAffinePrincipalFraction U hU b hb
      ((nativeSubopenBasis M U e (X.basicOpen b) (h.trans (X.basicOpen_le a))).symm
        (M.presheaf.map (homOfLE h).op t)) =
    nativeAffinePrincipalFraction U hU a ha
      ((nativeSubopenBasis M U e (X.basicOpen a) (X.basicOpen_le a)).symm t)
  rw [ht]
  exact native_affine_principal_fraction_restriction U hU a b ha hb h _

theorem native_framed_fraction_section_frame_value (a : Γ(X,U)) (ha : a ≠ 0)
    (x : Γ(X,X.basicOpen a)) :
    nativeFramedFractionSections M U hU e a ha
      (nativeSubopenBasis M U e (X.basicOpen a) (X.basicOpen_le a) x) =
      nativeAffinePrincipalFraction U hU a ha x := by
  change nativeAffinePrincipalFraction U hU a ha
      (((nativeSubopenBasis M U e (X.basicOpen a) (X.basicOpen_le a)).symm)
        (nativeSubopenBasis M U e (X.basicOpen a) (X.basicOpen_le a) x)) = _
  rw [LinearEquiv.symm_apply_apply]

end
end BiranII.NativeFramedFractionSections
