import EPISharedLabelledHyperplane
import EPISharedRegularPrincipalFrame
import BiranIINativeProjectiveHyperplaneIdealLiftFlexible

namespace BiranII.NativeProjectiveHyperplaneIdealIsoFlexible
open CategoryTheory AlgebraicGeometry HomogeneousLocalization TopologicalSpace Opposite
open BiranII.NativeProjectiveHyperplaneMultiplyFlexible BiranII.NativeProjectiveHyperplaneAffineCoeffFlexible
open BiranII.NativeProjectiveHyperplaneIdealFrameFlexible BiranII.NativeProjectiveHyperplaneIdealLiftFlexible
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

variable {k : Type u} [Field k]
local notation "σ" => (Option (Fin 2))
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "P" => (Proj G)

theorem actual_native_hyperplane_ideal_lift_app_isIso (a b : σ) (V : (Proj G).affineOpens)
    (hV : V.val ≤ (nativeHyperplaneAffine (k := k) b).val) :
    IsIso ((nativeProjectiveHyperplaneIdealLift (k := k) a).app V.val) :=
  EPI.Shared.LabelledHyperplane.actual_native_hyperplane_ideal_lift_app_isIso (k := k) a b V hV

theorem actual_native_hyperplane_ideal_lift_isIso (a : σ) :
    IsIso (nativeProjectiveHyperplaneIdealLift (k := k) a) :=
  EPI.Shared.LabelledHyperplane.actual_native_hyperplane_ideal_lift_isIso (k := k) a

def nativeProjectiveHyperplaneIdealIso (a : σ) :
    Proj.twistingSheaf G (-1) ≅ (nativeHyperplaneIdeal (k := k) a).sheaf :=
  EPI.Shared.LabelledHyperplane.nativeProjectiveHyperplaneIdealIso (k := k) a

theorem actual_native_hyperplane_ideal_iso_over_structure (a : σ) :
    (nativeProjectiveHyperplaneIdealIso (k := k) a).hom ≫ (nativeHyperplaneIdeal (k := k) a).sheafι =
      nativeProjectiveHyperplaneToStructure (k := k) a :=
  EPI.Shared.LabelledHyperplane.actual_native_hyperplane_ideal_iso_over_structure (k := k) a
end
end BiranII.NativeProjectiveHyperplaneIdealIsoFlexible
