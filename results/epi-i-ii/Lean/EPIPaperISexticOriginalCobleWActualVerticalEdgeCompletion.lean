import EPIPaperISexticOriginalCobleWNativePhysicalAtlasModelReverse
import EPIPaperISexticOriginalCobleWNativePhysicalAtlasModelDiagonal
import EPIPaperISexticOriginalCobleWNamedModelEdgePhysicalRefinement

/-! Only the genuine ordered forward vertical edge needs its original
native geometric scalar calculation. Reverse and diagonal readbacks
follow from the actual same named model frame transitions. -/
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
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev X (i : Fin 2) (a : Ax.{u}) : Cell.{u} := (a,ULift.up i)
private abbrev E (i j : Fin 2) (a : Ax.{u}) := C K v p_z (X i a)⊓C K v p_z (X j a)
private abbrev S (i j : Fin 2) (a : Ax.{u}) : Γ((E K v p_z i j a).toScheme,⊤) :=
  ↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down i j^(d/6))
private abbrev R (A : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d) (i j : Fin 2) (a : Ax.{u}) :=
  OriginalCobleWNativePhysicalEdgeReadback K v p_z d A.ι A.L (X i a) (X j a) (S K v p_z d i j a)

set_option maxRecDepth 1600 in
theorem original_Coble_W_native_actual_vertical_edge_swap_from_model
    (A : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d) (a : Ax.{u}) (k l : Fin 2)
    (h : R K v p_z d A k l a) :
    R K v p_z d A l k a := by
  let q := d/6
  let n := 6*(d : ℤ)-38*(q : ℤ)
  let M := originalCobleWNamedBidegreeLine K v p_z n q
  exact original_Coble_W_native_actual_edge_reverse_from_explicit_model K v p_z d A (X k a) (X l a)
    (S K v p_z d k l a) (S K v p_z d l k a) M
    (originalCobleWNamedBidegreeCellFrame K v p_z n q a.down k)
    (originalCobleWNamedBidegreeCellFrame K v p_z n q a.down l) h
    (fun T l₀ l₁ => original_Coble_W_named_model_vertical_edge_on_any_physical_refinement
      K v p_z n q a.down k l T l₀ l₁)
    (fun T l₀ l₁ => original_Coble_W_named_model_vertical_edge_on_any_physical_refinement
      K v p_z n q a.down l k T l₁ l₀)

theorem original_Coble_W_native_actual_vertical_edge_reverse_from_model
    (A : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d) (a : Ax.{u})
    (h : R K v p_z d A 0 1 a) :
    R K v p_z d A 1 0 a :=
  original_Coble_W_native_actual_vertical_edge_swap_from_model K v p_z d A a 0 1 h

set_option maxRecDepth 1600 in
theorem original_Coble_W_native_actual_vertical_edge_diagonal_from_model
    (A : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d) (a : Ax.{u}) (k : Fin 2) :
    R K v p_z d A k k a := by
  let q := d/6
  let n := 6*(d : ℤ)-38*(q : ℤ)
  let M := originalCobleWNamedBidegreeLine K v p_z n q
  exact original_Coble_W_native_actual_edge_diagonal_from_explicit_model K v p_z d A (X k a)
    (S K v p_z d k k a) M (originalCobleWNamedBidegreeCellFrame K v p_z n q a.down k)
    (fun T l => original_Coble_W_named_model_vertical_edge_on_any_physical_refinement
      K v p_z n q a.down k k T l l)

theorem original_Coble_W_native_actual_vertical_all_edges_from_forward
    (A : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d)
    (h : ∀ a : Ax.{u}, R K v p_z d A 0 1 a) (a : Ax.{u}) (i j : Fin 2) :
    R K v p_z d A i j a := by
  fin_cases i <;> fin_cases j
  · exact original_Coble_W_native_actual_vertical_edge_diagonal_from_model K v p_z d A a 0
  · exact h a
  · exact original_Coble_W_native_actual_vertical_edge_reverse_from_model K v p_z d A a (h a)
  · exact original_Coble_W_native_actual_vertical_edge_diagonal_from_model K v p_z d A a 1

end EPIPaperISexticProj.E0AlgebraicSpecialization
