import EPIPaperISexticOriginalCobleWNamedBidegreeDegreeSectionFrames
import EPIActualNativeModelCoverScalarTransport

/-! The arbitrary signed-degree model frame on one genuine original
Euler overlap. Only the model tensor is involved: no extending Hom,
target family b, d,t arithmetic, or new geometry. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.NativeRectangularHomFrame
open EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_degree_horizontal_section_scalar (n : ℤ) (q : ℕ) (a a' l : Ax.{u}) : type_of% (
  let F := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
  let T := C K v p_z (a,l)⊓C K v p_z (a',l)
  let e₀ := originalCobleWNamedBidegreeCellFrame K v p_z n q a.down l.down
  let e₁ := originalCobleWNamedBidegreeCellFrame K v p_z n q a'.down l.down
  let r : Γ(T.toScheme,⊤) := ↑((originalCobleWNamedBidegreeModelHorizontalUnit K v p_z a.down a'.down l.down)^n)
  @native_model_cover_on_scalar_of_direct_transition (W K v) Cell.{u} (C K v p_z)
    (originalCobleWNamedBidegreeLine K v p_z n q) F (a,l) (a',l) e₀ e₁
    (original_Coble_W_named_degree_section_frame_value K v p_z n q (a,l))
    (original_Coble_W_named_degree_section_frame_value K v p_z n q (a',l)) r
    (original_Coble_W_named_model_horizontal_edge K v p_z n q a.down a'.down l.down)
  ) :=
  let F := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
  let T := C K v p_z (a,l)⊓C K v p_z (a',l)
  let e₀ := originalCobleWNamedBidegreeCellFrame K v p_z n q a.down l.down
  let e₁ := originalCobleWNamedBidegreeCellFrame K v p_z n q a'.down l.down
  let r : Γ(T.toScheme,⊤) := ↑((originalCobleWNamedBidegreeModelHorizontalUnit K v p_z a.down a'.down l.down)^n)
  @native_model_cover_on_scalar_of_direct_transition (W K v) Cell.{u} (C K v p_z)
    (originalCobleWNamedBidegreeLine K v p_z n q) F (a,l) (a',l) e₀ e₁
    (original_Coble_W_named_degree_section_frame_value K v p_z n q (a,l))
    (original_Coble_W_named_degree_section_frame_value K v p_z n q (a',l)) r
    (original_Coble_W_named_model_horizontal_edge K v p_z n q a.down a'.down l.down)

end EPIPaperISexticProj.E0AlgebraicSpecialization
