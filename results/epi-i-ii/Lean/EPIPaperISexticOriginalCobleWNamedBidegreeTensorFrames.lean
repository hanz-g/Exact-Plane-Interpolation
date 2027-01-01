import EPIActualNativeTensorCoverFrames
import EPIPaperISexticOriginalCobleWNamedBidegreeDegreeSectionFrames

/-! Pure model tensor frames on the actual original W Euler cover.
Both factors are genuine named pullback tensor lines. No extending
target, rank, physical calibration or nonnegative horizontal degree. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.NativeRectangularHomFrame
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualNativeTensorCover EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z n q
private abbrev F (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q
private abbrev e (n : ℤ) (q : ℕ) (p : Cell.{u}) :=
  originalCobleWNamedBidegreeCellFrame K v p_z n q p.1.down p.2.down

def originalCobleWNamedBidegreeTensorSectionFrames (n : ℤ) (q : ℕ) (m : ℤ) (r : ℕ) :
    NativeCoverFrames (C K v p_z) (siteTensor (Dn K v p_z n q) (Dn K v p_z m r)) :=
  nativeTensorCoverFrames (F K v p_z n q) (F K v p_z m r)
    (e K v p_z n q) (e K v p_z m r)
    (original_Coble_W_named_degree_section_frame_value K v p_z n q)
    (original_Coble_W_named_degree_section_frame_value K v p_z m r)

theorem original_Coble_W_named_tensor_section_frame_value (n : ℤ) (q : ℕ) (m : ℤ) (r : ℕ) (i : Cell.{u}) :
    (originalCobleWNamedBidegreeTensorSectionFrames K v p_z n q m r).frame i =
      pureSection (Dn K v p_z n q) (Dn K v p_z m r) (C K v p_z i)
        ((F K v p_z n q).frame i) ((F K v p_z m r).frame i) := rfl

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_tensor_section_pair_scalar (n : ℤ) (q : ℕ) (m : ℤ) (r : ℕ) (i j : Cell.{u})
    (a b : Γ(W K v,C K v p_z i ⊓ C K v p_z j))
    (hn : (F K v p_z n q).on j (C K v p_z i ⊓ C K v p_z j) inf_le_right =
      a • (F K v p_z n q).on i (C K v p_z i ⊓ C K v p_z j) inf_le_left)
    (hm : (F K v p_z m r).on j (C K v p_z i ⊓ C K v p_z j) inf_le_right =
      b • (F K v p_z m r).on i (C K v p_z i ⊓ C K v p_z j) inf_le_left) :
    (originalCobleWNamedBidegreeTensorSectionFrames K v p_z n q m r).on j (C K v p_z i ⊓ C K v p_z j) inf_le_right =
      (a*b) • (originalCobleWNamedBidegreeTensorSectionFrames K v p_z n q m r).on i (C K v p_z i ⊓ C K v p_z j) inf_le_left :=
  @native_tensor_cover_pair_scalar (W K v) Cell.{u} (C K v p_z) (Dn K v p_z n q) (Dn K v p_z m r)
    (F K v p_z n q) (F K v p_z m r) (e K v p_z n q) (e K v p_z m r)
    (original_Coble_W_named_degree_section_frame_value K v p_z n q)
    (original_Coble_W_named_degree_section_frame_value K v p_z m r) i j a b hn hm

end EPIPaperISexticProj.E0AlgebraicSpecialization
