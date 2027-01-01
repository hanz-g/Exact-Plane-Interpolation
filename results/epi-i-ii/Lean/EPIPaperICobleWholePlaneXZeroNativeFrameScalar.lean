import EPIPaperICobleWholePlaneXZeroConstants
import EPIActualNativeHomGlobalModelCoefficientUnit
noncomputable section
namespace EPIPaperI.CobleWholePlaneXZeroConstants
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPI.ActualOpenModuleFrame EPI.ActualNativeAmbientHomCoefficientOverlap
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]
private abbrev P := Proj (planeGrading K)
private abbrev U := XZeroOpen K
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
theorem actual_full_plane_XZero_native_iso_frame_scalar
    (M N : (P K).Modules) (e : M≅N)
    (a : O (U K).toScheme ≅ M.restrict (U K).ι)
    (b : O (U K).toScheme ≅ N.restrict (U K).ι) :
    ∃ ell : K, ell≠0 ∧
      e.hom.app (U K) (ambientCompatibleFrameSection M (U K) a) =
        actualPlaneXZeroBaseScalar K ell • ambientCompatibleFrameSection N (U K) b := by
  let r := ambientNativeHomFrameCoefficient e.hom (U K) a b
  obtain ⟨ell,hell,hr⟩ := actual_full_plane_XZero_unit_is_base_constant K r
    (actual_native_global_iso_frame_coefficient_isUnit e (U K) a b)
  exact ⟨ell,hell,(actual_native_ambient_Hom_frame_value e.hom (U K) a b).trans
    (congrArg (fun u : Γ(P K,U K) => u • ambientCompatibleFrameSection N (U K) b) hr)⟩
end EPIPaperI.CobleWholePlaneXZeroConstants
