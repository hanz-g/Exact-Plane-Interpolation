import EPIPaperISexticOriginalCobleWActualNamedVerticalPairScalar
import EPIPaperISexticOriginalCobleWActualNamedHorizontalPairScalar

/-! Exact actual mixed meet and separately checked row/column
witnesses determine the all-pair ambient section transitions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d t : ℕ)
private abbrev HF (b : TargetFrames K v p_z d) := originalCobleWActualNamedHomSectionFrames K v p_z d t b
private abbrev MF := originalCobleWActualNamedModelSectionFrames K v p_z d t

set_option maxRecDepth 1600 in
theorem original_Coble_W_native_Hom_explicit_target_transitions_same_ambient_sections
    (b : TargetFrames K v p_z d) (h : OriginalCobleWExplicitTargetTransitions K v p_z d b) : SameNativeFrameTransitions (HF K v p_z d t b) (MF K v p_z d t) :=
  @sameNativeFrameTransitions_of_rectangular_pair_scalars (W K v)
    (nativeLinearHomModuleSheaf (A K v t) (B K v d)) (D K v p_z d t)
    Ax.{u} Ax.{u} (C K v p_z) (HF K v p_z d t b) (MF K v p_z d t)
    (mixed K v p_z)
    (original_Coble_W_actual_named_vertical_pair_scalar K v p_z d t b h)
    (original_Coble_W_actual_named_horizontal_pair_scalar K v p_z d t b h)

end EPIPaperISexticProj.E0AlgebraicSpecialization
