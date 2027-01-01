import EPIPaperISexticOriginalCobleWChosenNativeRowFrameCover

/-! If an actual chosen native row already lies on an affine carrying
a genuine first marked twist frame, retain that very same affine.
The restriction index is exactly the original row, not merely a
congruent lift. This is a readback for the all-row atlas. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite BiranII AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev L (d : ℕ) := originalCobleDVRFirstMarkedPlaneTwist K v d (2*(d/6))
private abbrev R := OriginalCobleWNativeChosenRow K v

def originalCobleWNativeChosenRowSameAffineFramedRefinement
    (r : R K v) (d : ℕ) (x : Y K v) (hx : x∈r.affine.val)
    (e : O r.affine.val.toScheme ≅ (L K v d).restrict r.affine.val.ι) :
    OriginalCobleWNativeChosenRowFramedRefinement K v r d where
  affine := r.affine
  smaller := le_rfl
  point := x
  mem := hx
  domain := originalCobleDVRFirst_nonempty_affine_sections_domain K v r.affine x hx
  frame := e

theorem original_Coble_W_chosen_same_affine_framed_index_is_actual_row
    (r : R K v) (d : ℕ) (x : Y K v) (hx : x∈r.affine.val)
    (e : O r.affine.val.toScheme ≅ (L K v d).restrict r.affine.val.ι) :
    originalCobleWNativeChosenRowFramedIndex K v
      (originalCobleWNativeChosenRowSameAffineFramedRefinement K v r d x hx e)=r.index := by
  apply Subtype.ext
  change (originalCobleDVRSecondAffineRestriction K v (le_rfl : r.affine≤r.affine)).hom r.index.val=r.index.val
  let j : r.affine.val ⟶ r.affine.val := homOfLE le_rfl
  have hj : j=𝟙 r.affine.val := Subsingleton.elim _ _
  change (Y K v).presheaf.map j.op r.index.val=r.index.val
  rw [hj]
  exact ConcreteCategory.congr_hom ((Y K v).presheaf.map_id (op r.affine.val)) r.index.val

theorem original_Coble_W_chosen_same_affine_framed_cell_is_native_actual_data
    (p_z : W K v ⟶ Proj (grade K)) (r : R K v) (d : ℕ) (x : Y K v)
    (hx : x∈r.affine.val) (e : O r.affine.val.toScheme ≅ (L K v d).restrict r.affine.val.ι)
    (p : Cell.{u}) :
    originalCobleWNativeChosenRowFramedCellData K v p_z d p r
      (originalCobleWNativeChosenRowSameAffineFramedRefinement K v r d x hx e)=
    originalCobleWNativePhysicalCellFrameData_of_first_twist K v p_z d p r.affine r.index
      (originalCobleDVRFirst_nonempty_affine_sections_domain K v r.affine x hx) e :=
  congrArg (fun s => originalCobleWNativePhysicalCellFrameData_of_first_twist K v p_z d p r.affine s
    (originalCobleDVRFirst_nonempty_affine_sections_domain K v r.affine x hx) e)
      (original_Coble_W_chosen_same_affine_framed_index_is_actual_row K v r d x hx e)

end EPIPaperISexticProj.E0AlgebraicSpecialization
