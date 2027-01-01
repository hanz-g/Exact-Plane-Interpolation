import EPIPaperISexticOriginalCobleWNamedDegreeVerticalSectionScalar
import EPIPaperISexticOriginalCobleWNamedDegreeHorizontalSectionScalar
import EPIPaperISexticOriginalCobleWActualNamedModelScalarData

/-! Specialize the actual arbitrary-degree Euler-model frame transition
to exactly h=6d+20t−38q and q=d/6, on the same actual W. Transport a
previously verified native section equality, with no recomputation
of projective frame products or replacement of the original model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPIPaperISexticProj.E0AlgebraicSpecialization OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.NativeRectangularHomFrame
open EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d t : ℕ)

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_named_model_horizontal_section_scalar (a a' l : Ax.{u}) : type_of% (
  let n := 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)
  let q := d/6
  let F := originalCobleWActualNamedModelSectionFrames K v p_z d t
  let G := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
  let T := C K v p_z (a,l)⊓C K v p_z (a',l)
  let r : Γ(W K v,T) := originalCobleWNamedHorizontalAmbientScalar K v p_z d t a a' l
  let s : Γ(W K v,T) := T.topIso.hom
    (↑((originalCobleWNamedBidegreeModelHorizontalUnit K v p_z a.down a'.down l.down)^n) : Γ(T.toScheme,⊤))
  @native_cover_scalar_transport_of_frame_eq (W K v) Cell.{u} (C K v p_z)
    (D K v p_z d t) F G (a,l) (a',l) r s
    (original_Coble_W_actual_named_model_specializes_degree_frames K v p_z d t)
    (show r=s from rfl)
    (original_Coble_W_named_degree_horizontal_section_scalar K v p_z n q a a' l)
  ) :=
  let n := 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)
  let q := d/6
  let F := originalCobleWActualNamedModelSectionFrames K v p_z d t
  let G := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
  let T := C K v p_z (a,l)⊓C K v p_z (a',l)
  let r : Γ(W K v,T) := originalCobleWNamedHorizontalAmbientScalar K v p_z d t a a' l
  let s : Γ(W K v,T) := T.topIso.hom
    (↑((originalCobleWNamedBidegreeModelHorizontalUnit K v p_z a.down a'.down l.down)^n) : Γ(T.toScheme,⊤))
  @native_cover_scalar_transport_of_frame_eq (W K v) Cell.{u} (C K v p_z)
    (D K v p_z d t) F G (a,l) (a',l) r s
    (original_Coble_W_actual_named_model_specializes_degree_frames K v p_z d t)
    (show r=s from rfl)
    (original_Coble_W_named_degree_horizontal_section_scalar K v p_z n q a a' l)

end EPIPaperISexticProj.E0AlgebraicSpecialization
