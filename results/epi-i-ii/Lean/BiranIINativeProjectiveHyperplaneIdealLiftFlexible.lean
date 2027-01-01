import EPISharedLabelledHyperplane
import BiranIINativeProjectiveHyperplaneIdealFrameFlexible
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import BiranIIAffineSubopenPrincipalRegular
import BiranIISchemeModuleAffineCover

namespace BiranII.NativeProjectiveHyperplaneIdealLiftFlexible
open CategoryTheory AlgebraicGeometry HomogeneousLocalization TopologicalSpace Opposite
open BiranII.NativeProjectiveHyperplaneMultiplyFlexible BiranII.NativeProjectiveHyperplaneAffineCoeffFlexible
open BiranII.NativeProjectiveHyperplaneIdealFrameFlexible
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
local notation "σ" => (Option (Fin 2))
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)

theorem actual_native_hyperplane_affine_cover :
    (⨆ b : σ, (nativeHyperplaneAffine (k := k) b).val) = ⊤ :=
  EPI.Shared.LabelledHyperplane.actual_native_hyperplane_affine_cover (k := k)

theorem actual_native_hyperplane_structure_frame_on_subopen (a b : σ) (V : (Proj G).Opens)
    (hV : V ≤ (nativeHyperplaneAffine (k := k) b).val) :
    Scheme.Modules.Hom.app (nativeProjectiveHyperplaneToStructure (k := k) a) V
      (Proj.twistingSheaf.epiThinChartGenerator (-1) (MvPolynomial.X b)
        (MvPolynomial.X_mem_homogeneousSubmodule b) V
        (hV.trans (actual_native_hyperplane_affine_eq (k := k) b).le)) =
      (Proj G).presheaf.map (homOfLE hV).op (nativeHyperplaneAffineCoeff (k := k) a b) := by
  have h := actual_native_projective_hyperplane_structure_subopen (k := k) a b V
    (hV.trans (actual_native_hyperplane_affine_eq (k := k) b).le)
  refine h.trans ?_
  simp only [nativeHyperplaneAffineCoeff, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem actual_native_hyperplane_multiplication_lands_in_ideal (a : σ) (U : (Proj G).Opens)
    (s : Γ(Proj.twistingSheaf G (-1),U)) :
    Scheme.Modules.Hom.app (nativeProjectiveHyperplaneToStructure (k := k) a) U s ∈
      (nativeHyperplaneIdeal (k := k) a).sections U :=
  EPI.Shared.LabelledHyperplane.actual_native_hyperplane_multiplication_lands_in_ideal (k := k) a U s

def nativeProjectiveHyperplaneIdealLift (a : σ) :
    Proj.twistingSheaf G (-1) ⟶ (nativeHyperplaneIdeal (k := k) a).sheaf :=
  EPI.Shared.LabelledHyperplane.nativeProjectiveHyperplaneIdealLift (k := k) a

theorem actual_native_hyperplane_ideal_lift_over_structure (a : σ) :
    nativeProjectiveHyperplaneIdealLift (k := k) a ≫ (nativeHyperplaneIdeal (k := k) a).sheafι =
      nativeProjectiveHyperplaneToStructure (k := k) a :=
  EPI.Shared.LabelledHyperplane.actual_native_hyperplane_ideal_lift_over_structure (k := k) a
end
end BiranII.NativeProjectiveHyperplaneIdealLiftFlexible
