import EPIPaperISexticOriginalCobleWNamedBidegreeDegreeSectionFrames
import EPIActualNativeModelCoverScalarTransport

/-! The arbitrary signed-degree model frame on one genuine original
Euler overlap. Only the model tensor is involved: no extending Hom,
target family b, d,t arithmetic, or new geometry. -/
noncomputable section
namespace EPI.SchemeNativeCoverFrameCocycle
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
theorem native_cover_scalar_transport_of_frame_eq {X : Scheme.{u}} {ι : Type u}
    {c : ι → X.Opens} {M : X.Modules}
    (F G : NativeCoverFrames c M) (i j : ι) (r s : Γ(X,c i⊓c j))
    (hFG : F=G) (hrs : r=s)
    (h : G.on j (c i⊓c j) inf_le_right = s • G.on i (c i⊓c j) inf_le_left) :
    F.on j (c i⊓c j) inf_le_right = r • F.on i (c i⊓c j) inf_le_left := by
  subst G
  subst s
  exact h
end EPI.SchemeNativeCoverFrameCocycle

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
theorem original_Coble_W_named_degree_vertical_section_scalar (n : ℤ) (q : ℕ) (a k l : Ax.{u}) : type_of% (
  let F := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
  let T := C K v p_z (a,k)⊓C K v p_z (a,l)
  let e₀ := originalCobleWNamedBidegreeCellFrame K v p_z n q a.down k.down
  let e₁ := originalCobleWNamedBidegreeCellFrame K v p_z n q a.down l.down
  let r : Γ(T.toScheme,⊤) := ↑((originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down k.down l.down)^q)
  @native_model_cover_on_scalar_of_direct_transition (W K v) Cell.{u} (C K v p_z)
    (originalCobleWNamedBidegreeLine K v p_z n q) F (a,k) (a,l) e₀ e₁
    (original_Coble_W_named_degree_section_frame_value K v p_z n q (a,k))
    (original_Coble_W_named_degree_section_frame_value K v p_z n q (a,l)) r
    (original_Coble_W_named_model_vertical_edge K v p_z n q a.down k.down l.down)
  ) :=
  let F := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
  let T := C K v p_z (a,k)⊓C K v p_z (a,l)
  let e₀ := originalCobleWNamedBidegreeCellFrame K v p_z n q a.down k.down
  let e₁ := originalCobleWNamedBidegreeCellFrame K v p_z n q a.down l.down
  let r : Γ(T.toScheme,⊤) := ↑((originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down k.down l.down)^q)
  @native_model_cover_on_scalar_of_direct_transition (W K v) Cell.{u} (C K v p_z)
    (originalCobleWNamedBidegreeLine K v p_z n q) F (a,k) (a,l) e₀ e₁
    (original_Coble_W_named_degree_section_frame_value K v p_z n q (a,k))
    (original_Coble_W_named_degree_section_frame_value K v p_z n q (a,l)) r
    (original_Coble_W_named_model_vertical_edge K v p_z n q a.down k.down l.down)

end EPIPaperISexticProj.E0AlgebraicSpecialization
