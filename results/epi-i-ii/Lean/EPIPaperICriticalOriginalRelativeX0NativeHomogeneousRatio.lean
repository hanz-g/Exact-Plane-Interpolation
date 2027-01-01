import EPIPaperICriticalOriginalRelativeXZeroPowerClosedScalarOne
import EPIPaperICriticalOriginalProperRelativeWeightedHomogeneousNativeUnitX0

/-! A homogeneous native pullback on the actual X₀ preimage is the true
structure pullback of its X₀ coefficient times the same pullback of X₀^D. -/
namespace EPIPaperI.CriticalOriginalRelativeX0NativeHomogeneousRatio
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitX0
open EPIPaperI.CriticalOriginalRelativeXZeroPowerClosedScalarOne
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_X0_homogeneous_restriction_ratio {D : ℕ}
    (H : planeGrading (Base k) D) :
    actual_X0_homogeneous_restriction H =
      xZeroScalar (Base k) H • actual_X0_homogeneous_restriction (originalXZeroPower (k := k) D) := by
  let U := XZeroOpen (Base k)
  have h0 : actual_X0_homogeneous_restriction (originalXZeroPower (k := k) D) =
      xZeroFrame (Base k) D :=
    Proj.res_toTwistingSheaf (𝒜 := planeGrading (Base k)) rfl (homOfLE (le_top : U ≤ ⊤))
      (originalXZeroPower D)
  rw [h0]
  exact restrict_homogeneous_eq_true_frame_smul (Base k) H

def actual_X0_homogeneous_native_unit {Y : Scheme.{u}}
    (π : Y ⟶ Proj (planeGrading (Base k))) {D : ℕ}
    (H : planeGrading (Base k) D) :
    Γ((Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ)), π ⁻¹ᵁ XZeroOpen (Base k)) :=
  ((((pullbackPushforwardAdjunction π).unit.app (Twist (Base k) (D : ℤ))).app
    (XZeroOpen (Base k))).hom) (actual_X0_homogeneous_restriction H)

theorem actual_original_X0_native_pullback_ratio {Y : Scheme.{u}}
    (π : Y ⟶ Proj (planeGrading (Base k))) {D : ℕ} (H : planeGrading (Base k) D) :
    actual_X0_homogeneous_native_unit π H =
      (π.app (XZeroOpen (Base k))).hom (xZeroScalar (Base k) H) •
        actual_X0_homogeneous_native_unit π (originalXZeroPower (k := k) D) := by
  let U := XZeroOpen (Base k)
  let W : Y.Opens := π ⁻¹ᵁ U
  let L := Twist (Base k) (D : ℤ)
  let M := (Scheme.Modules.pullback π).obj L
  let η : L ⟶ (Scheme.Modules.pushforward π).obj M := (pullbackPushforwardAdjunction π).unit.app L
  let a : Γ(L, U) ⟶ Γ(M, W) := η.app U
  let c : Γ(Proj (planeGrading (Base k)), U) := xZeroScalar (Base k) H
  let s₀ : Γ(L, U) := actual_X0_homogeneous_restriction (originalXZeroPower (k := k) D)
  have ha : a.hom (c • s₀) = (π.app U).hom c • a.hom s₀ :=
    Scheme.Modules.Hom.app_smul (U := U) η c s₀
  exact (congrArg a.hom (actual_original_X0_homogeneous_restriction_ratio H)).trans ha

end
end EPIPaperI.CriticalOriginalRelativeX0NativeHomogeneousRatio
