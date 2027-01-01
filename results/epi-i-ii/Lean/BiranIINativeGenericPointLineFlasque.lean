import BiranIINativeGenericPointLineResolution
import Mathlib.Topology.Sheaves.Flasque

/-! The actual generic-point one-step resolution middle is flasque, and so is its actual direct
image. This consumes the proofs of surjectivity on literal restriction maps, not an axiom or a
new model. No derived vanishing is inferred in this module. -/
namespace BiranII.NativeGenericPointLineFlasque
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeGenericPointLineResolution
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_generic_line_middle_isFlasque
    {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) :
    ((nativeGenericLineResolutionRow M).X₂).presheaf.IsFlasque where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    exact actual_native_generic_line_middle_restrictions M i.unop

theorem actual_native_generic_line_pushed_middle_isFlasque
    {X Y : Scheme.{u}} [IsIntegral X] (p : X ⟶ Y) (M : X.Modules) :
    (((nativeGenericLineResolutionRow M).map (pushforward p)).X₂).presheaf.IsFlasque where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    exact actual_native_generic_line_pushed_middle_restrictions p M i.unop

end
end BiranII.NativeGenericPointLineFlasque
