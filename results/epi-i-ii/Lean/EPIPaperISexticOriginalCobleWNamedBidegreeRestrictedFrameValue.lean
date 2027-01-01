import EPIPaperISexticOriginalCobleWNamedBidegreeDegreeSectionFrames
import EPIActualNativeFrameCommonRefinement

/-! Separate the literal restricted named cell frame from the global degree
cover-frame section. This exact adapter retains every signed degree, the
actual original W, the chosen p_z, and every actual smaller open. It is a
small elaboration boundary for the coherent original exceptional power
comparison, with no geometric calibration premise. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.NativeRectangularHomFrame
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev Dn (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z n q
private abbrev F (n : ℤ) (q : ℕ) := originalCobleWNamedBidegreeDegreeSectionFrames K v p_z n q

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_degree_restricted_cell_frame_value
    (n : ℤ) (q : ℕ) (p : Cell.{u}) (T : (W K v).Opens) (hT : T ≤ C K v p_z p) :
    ambientCompatibleFrameSection (Dn K v p_z n q) T
        (restrictNativeFrame (Dn K v p_z n q) (homOfLE hT)
          (originalCobleWNamedBidegreeCellFrame K v p_z n q p.1.down p.2.down)) =
      (F K v p_z n q).on p T hT := by
  let M := Dn K v p_z n q
  let e := originalCobleWNamedBidegreeCellFrame K v p_z n q p.1.down p.2.down
  change ambientCompatibleFrameSection M T (restrictNativeFrame M (homOfLE hT) e) =
    M.presheaf.map (homOfLE hT).op ((F K v p_z n q).frame p)
  exact (actual_over_site_frame_section_restrict M hT e).trans
    (congrArg (M.presheaf.map (homOfLE hT).op).hom
      (original_Coble_W_named_degree_section_frame_value K v p_z n q p).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
