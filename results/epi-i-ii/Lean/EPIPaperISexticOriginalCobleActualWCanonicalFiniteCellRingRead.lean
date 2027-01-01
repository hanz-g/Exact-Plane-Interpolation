import EPIPaperISexticOriginalCobleWCanonicalActualFramedPolynomialCells
import EPIPaperISexticOriginalCobleDVRSecondActualWNamedHZeroCellCoordinate

/-! The canonical actual finite polynomial chart used for the
physical extending Hom and the pure named model coordinate use
the SAME full open and the SAME Spec K[y][z] immersion. Hence their
section-ring readback maps are literally equal. No localization or
rescaling of either coordinate is introduced. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory
open EPI.ActualAffineChartGlobalCoordinates
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev p : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev C₀ := C K (v K) (z K) p
private abbrev P₀ (d t : ℕ) := originalCobleWCanonicalActualFramedPolynomialCell K d t p
private abbrev E := originalActualEulerSeamCellChart K 1 0

theorem original_actual_W_canonical_finite_cell_inverse_equals_named
    (d t : ℕ) :
    (P₀ K d t).affine.inv = (E K).inv := by
  apply (cancel_mono (C₀ K).ι).1
  exact (original_Coble_W_canonical_actual_framed_polynomial_cell_arrow K d t p).trans
    (original_actual_Euler_seam_CellChart_over_W K 1 0).symm

theorem original_actual_W_canonical_finite_cell_ring_read_equals_named
    (d t : ℕ) (r : Γ(OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K),C₀ K)) :
    affineChartGlobalCoordinates (P₀ K d t).affine ((P₀ K d t).U.topIso.inv r) =
      originalActualWNamedCellRingRead K p r := by
  let ΓS := Scheme.ΓSpecIso (CommRingCat.of ((K[X])[X]))
  change ΓS.hom ((P₀ K d t).affine.inv.appTop ((C₀ K).topIso.inv r)) =
    ΓS.hom ((E K).inv.appTop ((C₀ K).topIso.inv r))
  rw [original_actual_W_canonical_finite_cell_inverse_equals_named K d t]
  rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
