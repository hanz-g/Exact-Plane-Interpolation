import BiranIIOriginalFirstNativeExceptionalAffineIdealFrame
import BiranIIAffineSubopenPrincipalRegular

/-! The actual native exceptional ideal power on every smaller affine
open has the same regular structural coefficient raised to the weight.
This is an ideal-sheaf power before restricting its module to R_i. -/
namespace BiranII.OriginalFirstNativeExceptionalAffinePower
open CategoryTheory AlgebraicGeometry reesAlgebra
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.OriginalFirstNativeExceptionalAffineIdealFrame
open BiranII.OriginalFirstNativeExceptionalTwistingMultiplication
open BiranII.OriginalFirstNativeExceptionalInverseVariable
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_first_native_exceptional_affine_power_regular
    {A : Type u} [CommRing A] (J : Ideal A) {a : A} (ha : a ∈ J)
    (n : ℕ) (V : (Proj (grade J)).affineOpens)
    (hV : V.val ≤ firstNativeExceptionalInverseVariableChart J ⟨a,ha⟩) :
    let c := firstNativeExceptionalTwistingCoefficient J V.val a
    (firstNativeExceptionalIdealSheaf J ^ n).ideal V =
      Ideal.span ({c ^ n} : Set Γ(Proj (grade J), V.val)) ∧
      IsSMulRegular Γ(Proj (grade J), V.val) (c ^ n) := by
  intro c
  let X : Scheme.{u} := Proj (grade J)
  let I : X.IdealSheafData := firstNativeExceptionalIdealSheaf J
  let U := firstNativeExceptionalPivotAffineOpen J ha
  let cU := firstNativeExceptionalTwistingCoefficient J U.val a
  have he := actual_first_native_exceptional_pivot_affine_open J ha
  have hVU : V.val ≤ U.val := hV.trans he.ge
  have hU : I.ideal U = Ideal.span ({cU} : Set Γ(X, U.val)) ∧ IsSMulRegular Γ(X, U.val) cU :=
    actual_first_native_exceptional_affine_pivot_regular_generator J ha
  let r : Γ(X,U.val) ⟶ Γ(X,V.val) := X.presheaf.map (homOfLE hVU).op
  have hc : r cU = c := by
    change X.presheaf.map (homOfLE hVU).op
      (firstNativeExceptionalTwistingCoefficient J U.val a) =
        firstNativeExceptionalTwistingCoefficient J V.val a
    unfold firstNativeExceptionalTwistingCoefficient
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have h := BiranII.AffineSubopenPrincipalRegular.affine_subopen_principal_regular
    I (show V ≤ U from hVU) cU hU.1 hU.2
  change I.ideal V = Ideal.span ({r cU} : Set Γ(X, V.val)) ∧
    IsSMulRegular Γ(X,V.val) (r cU) at h
  rw [hc] at h
  change (I ^ n).ideal V = Ideal.span ({c ^ n} : Set Γ(X,V.val)) ∧
    IsSMulRegular Γ(X,V.val) (c ^ n)
  refine ⟨?_, IsSMulRegular.pow n h.2⟩
  change I.ideal V ^ n = Ideal.span ({c ^ n} : Set Γ(X,V.val))
  rw [h.1, Ideal.span_singleton_pow]

end
end BiranII.OriginalFirstNativeExceptionalAffinePower
