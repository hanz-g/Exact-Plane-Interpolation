import EPISharedLabelledHyperplane
import BiranIINativeProjectiveHyperplaneIdealFrameFlexible
import BiranIIRegularPrincipalIdealOpenCover

namespace BiranII.NativeProjectiveHyperplaneRegularAtlasFlexible
open CategoryTheory AlgebraicGeometry HomogeneousLocalization TopologicalSpace
open BiranII.NativeProjectiveHyperplaneAffineCoeffFlexible BiranII.NativeProjectiveHyperplaneIdealFrameFlexible
open EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
local notation "σ" => (Option (Fin 2))
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)

theorem actual_native_hyperplane_regular_atlas (a : σ) :
    RegularPrincipalAroundEveryPoint (nativeHyperplaneIdeal (k := k) a) :=
  EPI.Shared.LabelledHyperplane.actual_native_hyperplane_regular_atlas (k := k) a
end
end BiranII.NativeProjectiveHyperplaneRegularAtlasFlexible
