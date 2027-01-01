import EPIPaperISexticOriginalCobleWNativePhysicalAtlasDenseExplicit
import EPIPaperISexticOriginalCobleWNativePhysicalAtlasPointwiseExplicit

/-! A single nonempty original physical overlap with the exact named
scalar determines the transition on the entire actual edge after both
target frames have been glued. Therefore the original off-A atlas is
not required to redo the ratio calculation: actual local frame
agreement and integrality suffice. Empty edges cause no issue since
the result is a pointwise physical-edge readback. -/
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
private abbrev H (p p' : Cell.{u}) := C K v p_z p⊓C K v p_z p'
private abbrev E (S : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d)
    (p : Cell.{u}) (i : S.ι p) := originalCobleWNativePhysicalCellFrame K v p_z d p (S.L p i)
set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_atlas_pointwise_edge_from_one_nonempty_physical_witness
    (S : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d) (p p' : Cell.{u})
    (a : Γ((H K v p_z p p').toScheme,⊤))
    (h : (H K v p_z p p' : Set (W K v)).Nonempty →
      OriginalCobleWNativePhysicalEdgeWitness K v p_z d S p p' a) :
    OriginalCobleWNativePhysicalEdgeReadback K v p_z d S.ι S.L p p' a := by
  intro x hx
  have T₀ := h ⟨x,hx⟩
  obtain ⟨b,hb⟩ := original_Coble_W_target_frames_from_native_physical_cell_covers
    K v p_z d S.ι S.L S.covers S.agreement
  have hAll := original_Coble_W_actual_atlas_edge_scalar_from_explicit_frame_readbacks
    K v p_z d S b hb p p' a T₀
  exact original_Coble_W_actual_atlas_pointwise_from_explicit_global_scalar
    K v p_z d S b hb p p' a hAll x hx

end EPIPaperISexticProj.E0AlgebraicSpecialization
