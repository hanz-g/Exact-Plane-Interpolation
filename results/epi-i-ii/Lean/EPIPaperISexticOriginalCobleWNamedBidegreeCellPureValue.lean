import EPIPaperISexticOriginalCobleWNamedBidegreeCellFrames

/-! The actual canonical model frame is the pure section of the two
genuine signed pulled generators on the very same original Euler cell.
This is a readback of the earlier chosen native iso, not another choice
of frame, and assumes no existence of the moving Euler projection. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules Opposite
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.ActualSiteTensorSection
open EPI.ActualLiteralOpenTensorChain BiranII.LiteralOpenTensorRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev C (i j : Fin 2) := originalCobleDVRSecondWActualEulerCell K v p_z i j
private abbrev Y (h : ℤ) :=
  (pullback (originalCobleDVRSecondWToBinaryGamma K v)).obj (Proj.twistingSheaf (grade K) h)
private abbrev Z (q : ℕ) := (pullback p_z).obj (Proj.twistingSheaf (grade K) (q : ℤ))
private abbrev D (h : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K v p_z h q

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_bidegree_cell_frame_is_pure (h : ℤ) (q : ℕ) (i j : Fin 2) :
    ambientCompatibleFrameSection (D K v p_z h q) (C K v p_z i j)
      (originalCobleWNamedBidegreeCellFrame K v p_z h q i j) =
    pureSection (Y K v h) (Z K v p_z q) (C K v p_z i j)
      (ambientCompatibleFrameSection (Y K v h) (C K v p_z i j)
        (originalCobleWNamedBidegreeCellBaseFrame K v p_z h i j))
      (ambientCompatibleFrameSection (Z K v p_z q) (C K v p_z i j)
        (originalCobleWNamedBidegreeCellFibreFrame K v p_z q i j)) := by
  exact actual_native_open_tensor_pair_frame_is_pure (X:=W K v)
    (Y K v h) (Z K v p_z q) (C K v p_z i j)
    (originalCobleWNamedBidegreeCellBaseFrame K v p_z h i j)
    (originalCobleWNamedBidegreeCellFibreFrame K v p_z q i j)

end EPIPaperISexticProj.E0AlgebraicSpecialization
