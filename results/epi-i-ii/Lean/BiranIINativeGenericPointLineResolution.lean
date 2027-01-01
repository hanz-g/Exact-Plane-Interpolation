import BiranIINativeGenericPointLine
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-! A canonical native one-step resolution of the actual line on the same integral scheme by its
generic-point pushforward. The middle term and its direct image under any morphism have
surjective actual restriction maps. This is the honest ordinary-sheaf sequence for a later H¹
comparison; neither derived H¹ nor flasque acyclicity is claimed in this slice. -/
namespace BiranII.NativeGenericPointLineResolution
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.NativeGenericPointLine BiranII.NativeGenericPointModule
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

abbrev nativeGenericLineMiddle {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) : X.Modules :=
  (pushforward (nativeGenericPointArrow X)).obj ((Scheme.Modules.pullback (nativeGenericPointArrow X)).obj M)

abbrev nativeGenericLineUnit {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) :
    M ⟶ nativeGenericLineMiddle M :=
  (pullbackPushforwardAdjunction (nativeGenericPointArrow X)).unit.app M

def nativeGenericLineResolutionRow {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) :
    ShortComplex X.Modules :=
  ShortComplex.mk (nativeGenericLineUnit M) (cokernel.π (nativeGenericLineUnit M))
    (cokernel.condition _)

theorem actual_native_generic_line_resolution_shortExact
    {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    (nativeGenericLineResolutionRow M).ShortExact := by
  let S := nativeGenericLineResolutionRow M
  let _ : Mono (nativeGenericLineUnit M) := actual_native_generic_line_unit_mono M hM
  have hK : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
    cokernelIsCokernel (nativeGenericLineUnit M)
  have hE : S.Exact := S.exact_of_g_is_cokernel hK
  have hMono : Mono S.f := by
    change Mono (nativeGenericLineUnit M)
    infer_instance
  have hEpi : Epi S.g := by
    change Epi (cokernel.π (nativeGenericLineUnit M))
    infer_instance
  exact ShortComplex.ShortExact.mk' hE hMono hEpi

theorem actual_native_generic_line_middle_restrictions
    {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) {U V : X.Opens} (i : V ⟶ U) :
    Function.Surjective (((nativeGenericLineResolutionRow M).X₂).presheaf.map i.op) := by
  change Function.Surjective ((nativeGenericLineMiddle M).presheaf.map i.op)
  exact actual_native_generic_direct_image_restriction_surjective X ((Scheme.Modules.pullback (nativeGenericPointArrow X)).obj M) i

theorem actual_native_generic_line_pushed_middle_restrictions
    {X Y : Scheme.{u}} [IsIntegral X] (p : X ⟶ Y) (M : X.Modules)
    {U V : Y.Opens} (i : V ⟶ U) :
    Function.Surjective ((((nativeGenericLineResolutionRow M).map (pushforward p)).X₂).presheaf.map i.op) := by
  change Function.Surjective ((nativeGenericLineMiddle M).presheaf.map ((Opens.map p.base).map i).op)
  exact actual_native_generic_line_middle_restrictions M ((Opens.map p.base).map i)

end
end BiranII.NativeGenericPointLineResolution
