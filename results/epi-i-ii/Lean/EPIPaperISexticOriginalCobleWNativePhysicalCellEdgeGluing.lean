import EPIPaperISexticOriginalCobleWNativePhysicalCellEdgePointwise
import EPIActualNativeTwoOpenEdgeScalarFromPoints

/-! A true Euler cell transition is detected on the actual pointwise
physical common refinements of two original native cell data. The
chosen cell frames are already glued from their exact native product
frames; this only uses restriction transitivity and actual native
edge scalar detection. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules TopologicalSpace
open EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
private abbrev D (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p
private abbrev e (p : Cell.{u}) (A : D K v p_z d p) :=
  originalCobleWNativePhysicalCellFrame K v p_z d p A
private abbrev H (p p' : Cell.{u}) := C K v p_z p⊓C K v p_z p'

theorem original_Coble_W_actual_target_edge_from_native_physical_refinements
    (ι : Cell.{u} → Type w) (L : ∀ p : Cell.{u}, ι p → D K v p_z d p)
    (b : TargetFrames K v p_z d)
    (hb : ∀ (p : Cell.{u}) (i : ι p),
      restrictNativeFrame (B K v d) (homOfLE (L p i).inCell) (b p) =
        e K v p_z d p (L p i))
    (p p' : Cell.{u}) (a : Γ((H K v p_z p p').toScheme,⊤))
    (h : OriginalCobleWNativePhysicalEdgeReadback K v p_z d ι L p p' a) :
    let T := H K v p_z p p'
    (restrictNativeFrame (B K v d) (homOfLE (show T≤C K v p_z p' from inf_le_right)) (b p')).hom =
      (O T.toScheme).globalSectionsSmul a ≫
      (restrictNativeFrame (B K v d) (homOfLE (show T≤C K v p_z p from inf_le_left)) (b p)).hom :=
  actual_native_two_open_edge_scalar_from_point_witnesses (B K v d) (C K v p_z p) (C K v p_z p')
    (b p) (b p') a
    (original_Coble_W_target_edge_pointwise_after_frame_cover K v p_z d ι L b hb p p' a h)

end EPIPaperISexticProj.E0AlgebraicSpecialization
