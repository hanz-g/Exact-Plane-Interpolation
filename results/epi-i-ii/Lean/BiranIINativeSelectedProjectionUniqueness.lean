import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-! Equality of the chosen native selected plane comparisons is tested on
the actual nonempty off-centre locus, where the true blowdown is the identity.
The reducedness and separatedness hypotheses are explicit. -/
namespace BiranII.NativeSelectedProjectionUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_off_arm_dominant {B E : Scheme.{u}} [IsIntegral E]
    (p : B ⟶ E) (W : E.Opens) (i : W.toScheme ⟶ B)
    (hW : (W : Set ↥E).Nonempty) (h : i ≫ p = W.ι) :
    IsDominant p := by
  let _ : IsDominant W.ι := Opens.isDominant_ι (W.isOpen.dense hW)
  let _ : IsDominant (i ≫ p) := h.symm ▸ inferInstanceAs (IsDominant W.ι)
  exact IsDominant.of_comp i p

theorem actual_native_same_projection_of_off_arm
    {B E T Z : Scheme.{u}} [IsIntegral E] [T.IsSeparated]
    (p : B ⟶ E) (W : E.Opens) (i : W.toScheme ⟶ B)
    (hW : (W : Set ↥E).Nonempty) (h : i ≫ p = W.ι)
    (x y : E ⟶ T) (j : T ⟶ Z) [Mono j]
    (hRead : (p ≫ x) ≫ j = (p ≫ y) ≫ j) : x = y := by
  let _ : IsDominant p := actual_native_off_arm_dominant p W i hW h
  exact ext_of_isDominant p ((cancel_mono j).mp hRead)

theorem actual_native_separated_source
    {X Y : Scheme.{u}} [Y.IsSeparated] (f : X ⟶ Y) [IsSeparated f] :
    X.IsSeparated := by
  have h : IsSeparated (f ≫ terminal.from Y) := inferInstance
  have he : f ≫ terminal.from Y = terminal.from X := terminal.hom_ext _ _
  rw [he] at h
  exact ⟨h⟩

end
end BiranII.NativeSelectedProjectionUniqueness
