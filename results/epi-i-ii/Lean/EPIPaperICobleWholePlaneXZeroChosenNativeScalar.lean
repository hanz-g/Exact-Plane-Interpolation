import EPIPaperICobleWholePlaneXZeroNativeFrameScalar
/-! Name the very same one true whole-plane scalar before substituting
complicated actual source/target frame expressions. No new scalar proof. -/
noncomputable section
namespace EPIPaperI.CobleWholePlaneXZeroConstants
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]
private abbrev P := Proj (planeGrading K)
private abbrev U := XZeroOpen K
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def actualPlaneXZeroChosenNativeFrameScalar
    (M N : (P K).Modules) (e : M≅N)
    (a : O (U K).toScheme ≅ M.restrict (U K).ι)
    (b : O (U K).toScheme ≅ N.restrict (U K).ι) : K :=
  Classical.choose (actual_full_plane_XZero_native_iso_frame_scalar K M N e a b)

theorem actual_plane_Xzero_chosen_native_scalar_ne
    (M N : (P K).Modules) (e : M≅N)
    (a : O (U K).toScheme ≅ M.restrict (U K).ι)
    (b : O (U K).toScheme ≅ N.restrict (U K).ι) :
    actualPlaneXZeroChosenNativeFrameScalar K M N e a b≠0 :=
  (Classical.choose_spec (actual_full_plane_XZero_native_iso_frame_scalar K M N e a b)).1

theorem actual_plane_Xzero_chosen_native_scalar_value
    (M N : (P K).Modules) (e : M≅N)
    (a : O (U K).toScheme ≅ M.restrict (U K).ι)
    (b : O (U K).toScheme ≅ N.restrict (U K).ι) :
    e.hom.app (U K) (ambientCompatibleFrameSection M (U K) a) =
      actualPlaneXZeroBaseScalar K (actualPlaneXZeroChosenNativeFrameScalar K M N e a b) • ambientCompatibleFrameSection N (U K) b :=
  (Classical.choose_spec (actual_full_plane_XZero_native_iso_frame_scalar K M N e a b)).2
end EPIPaperI.CobleWholePlaneXZeroConstants
