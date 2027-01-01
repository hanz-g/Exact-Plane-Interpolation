import EPIPaperISexticOriginalCobleWNativeHomGeometry

/-! Actual original Hom/model native section frame families, split
directly rather than reducing a combined dependent three-frame record.
Both use the exact same previously verified original chart frames. -/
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
variable (p_z : W K v ⟶ Proj (grade K)) (d t : ℕ)
private abbrev M := nativeLinearHomModuleSheaf (A K v t) (B K v d)
private abbrev e (p : Cell.{u}) := originalCobleWNamedBidegreeCellFrame K v p_z
  (originalCobleWNativeExtendingHomDegree d t) (d/6) p.1.down p.2.down

def originalCobleWActualNamedHomSectionFrames (b : TargetFrames K v p_z d) :
    NativeCoverFrames (C K v p_z) (M K v d t) where
  frame p := nativeLinearHomFrameSection (A K v t) (B K v d) (C K v p_z p)
    (sourceFrame K v p_z t p) (b p)
  basis p := native_linearHom_frame_section_is_basis (A K v t) (B K v d) (C K v p_z p)
    (sourceFrame K v p_z t p) (b p)

def originalCobleWActualNamedModelSectionFrames :
    NativeCoverFrames (C K v p_z) (D K v p_z d t) where
  frame p := ambientCompatibleFrameSection (D K v p_z d t) (C K v p_z p) (e K v p_z d t p)
  basis p := ambientCompatibleFrameSection_bijective (D K v p_z d t) (C K v p_z p) (e K v p_z d t p)

theorem original_Coble_W_actual_named_Hom_section_frame_value
    (b : TargetFrames K v p_z d) (p : Cell.{u}) :
    (originalCobleWActualNamedHomSectionFrames K v p_z d t b).frame p =
      nativeLinearHomFrameSection (A K v t) (B K v d) (C K v p_z p)
        (sourceFrame K v p_z t p) (b p) := rfl

theorem original_Coble_W_actual_named_model_section_frame_value (p : Cell.{u}) :
    (originalCobleWActualNamedModelSectionFrames K v p_z d t).frame p =
      ambientCompatibleFrameSection (D K v p_z d t) (C K v p_z p) (e K v p_z d t p) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
