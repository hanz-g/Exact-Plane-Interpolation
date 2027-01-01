import EPIPaperISexticOriginalCobleWActualHorizontalNativeFramePointRefinement
import EPIPaperISexticOriginalCobleWActualHorizontalLiteralTypedData

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.HorizontalLiteralTyped
open EPIPaperISexticProj EPIPaperISexticProj.E0AlgebraicSpecialization OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)

/-! The exact held original proof checked against the now independent
literal statement from the separately elaborated typed quantities. -/
set_option maxRecDepth 1600 in
set_option backward.isDefEq.respectTransparency false in
theorem literal_actual_horizontal_original_ancestor_frames_typed :
    originalHorizontalLiteralNativeStatement K v p_z d := by
  intro a A₀ A₁ x G S B₀ hB hZ hX y hy hRows
  dsimp only [originalHorizontalLiteralNativeEdge, originalHorizontalLiteralNativeLeft,
    originalHorizontalLiteralNativeRight,originalHorizontalLiteralNativeScalar]
  exact @original_Coble_W_horizontal_actual_physical_frame_point_refinement K _ _ _ v p_z d
    a A₀ A₁ x G S B₀ hB hZ hX y hy hRows

end EPIPaperISexticProj.E0AlgebraicSpecialization.HorizontalLiteralTyped
