import EPIPaperISexticOriginalCobleWActualNamedSectionFrames
import EPIPaperISexticOriginalCobleWNamedBidegreeModelOverlap

/-! General signed bidegree on the SAME original W and its actual Euler
cell rectangle. The earlier degree-specialized native cover frame is
literally recovered, with no new model or target frames. -/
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
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z n q
private abbrev en (n : ℤ) (q : ℕ) (p : Cell.{u}) :=
  originalCobleWNamedBidegreeCellFrame K v p_z n q p.1.down p.2.down

def originalCobleWNamedBidegreeDegreeSectionFrames (n : ℤ) (q : ℕ) :
    NativeCoverFrames (C K v p_z) (Dn K v p_z n q) where
  frame p := ambientCompatibleFrameSection (Dn K v p_z n q) (C K v p_z p) (en K v p_z n q p)
  basis p := ambientCompatibleFrameSection_bijective (Dn K v p_z n q) (C K v p_z p) (en K v p_z n q p)

theorem original_Coble_W_named_degree_section_frame_value (n : ℤ) (q : ℕ) (p : Cell.{u}) :
    (originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q).frame p =
      ambientCompatibleFrameSection (Dn K v p_z n q) (C K v p_z p) (en K v p_z n q p) := rfl

theorem original_Coble_W_actual_named_model_specializes_degree_frames (d t : ℕ) :
    originalCobleWActualNamedModelSectionFrames K v p_z d t =
      originalCobleWNamedBidegreeDegreeSectionFrames K v p_z
        (6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)) (d/6) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
