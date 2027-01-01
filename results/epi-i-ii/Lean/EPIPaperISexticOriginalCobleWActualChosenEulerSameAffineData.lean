import EPIPaperISexticOriginalCobleWActualEulerPhysicalFrameCover
import EPIPaperISexticOriginalCobleWNativeChosenRowSameAffine

/-! Insert a prescribed original native Euler row into the exact
all-ancestry physical atlas, using the actual first-frame on its same
affine. The resulting physical cell data is literally the native
data from the prescribed reference index, even when the row record
was obtained by a dependent existence proof. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory BiranII AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev R := OriginalCobleWNativeChosenRow K v
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

private def transportFrame (d : ℕ) {r s : R K v} (h : r=s)
    (S : OriginalCobleWNativeChosenRowFramedRefinement K v s d) :
    OriginalCobleWNativeChosenRowFramedRefinement K v r d := h.symm ▸ S

private theorem transportFrame_data
    (p_z : W K v ⟶ Proj (grade K)) (d : ℕ) (p : Cell.{u}) {r s : R K v} (h : r=s)
    (S : OriginalCobleWNativeChosenRowFramedRefinement K v s d) :
    originalCobleWNativeChosenRowFramedCellData K v p_z d p r (transportFrame K v d h S)=
      originalCobleWNativeChosenRowFramedCellData K v p_z d p s S := by
  cases h
  rfl

private abbrev v₀ := originalCobleDVRActualEulerCechArc K
private abbrev A := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (a : A K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K a
private abbrev P (a : A K) (q : Q K a) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K a q

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_chosen_Euler_row_same_affine_framed_data
    (a : A K) (q : Q K a) (p : P K a q) (p_z : W K (v₀ K) ⟶ Proj (grade K))
    (d : ℕ) (c : Cell.{u}) (i : OriginalCobleWActualEulerNativeRowChoice K a q p c.1.down c.2.down)
    (r : OriginalCobleWNativeChosenRow K (v₀ K)) (h : originalCobleWActualEulerNativeChosenRow K i=r)
    (x : Y K (v₀ K)) (hx : x∈r.affine.val)
    (e : O r.affine.val.toScheme ≅
      (originalCobleDVRFirstMarkedPlaneTwist K (v₀ K) d (2*(d/6))).restrict r.affine.val.ι) :
    ∃ J : OriginalCobleWActualEulerFramedIndex K a q p d c,
      originalCobleWActualEulerPhysicalFrameData K a q p p_z d c J=
        originalCobleWNativePhysicalCellFrameData_of_first_twist K (v₀ K) p_z d c
          r.affine r.index (originalCobleDVRFirst_nonempty_affine_sections_domain K (v₀ K) r.affine x hx) e := by
  let S := originalCobleWNativeChosenRowSameAffineFramedRefinement K (v₀ K) r d x hx e
  let J : OriginalCobleWActualEulerFramedIndex K a q p d c := ⟨i,transportFrame K (v₀ K) d h S⟩
  exact ⟨J,(transportFrame_data K (v₀ K) p_z d c h S).trans
    (original_Coble_W_chosen_same_affine_framed_cell_is_native_actual_data K (v₀ K) p_z r d x hx e c)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
