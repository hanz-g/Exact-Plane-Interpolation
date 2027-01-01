import EPIPaperISexticOriginalCobleWNamedBidegreeModelOverlap
import EPIPaperISexticOriginalCobleDVRSecondWCanonicalAmbientPhysicalFrameReadback
import EPIActualNativeProjectedSignedRatioRefinement

/-! The canonical named model horizontal unit on its actual Euler
edge restricts to the very same actual X/Z unit as the chosen ambient
signed frame on each physical refinement. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPI.ActualSignedProjPulledFrames
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev C (i j : Fin 2) := originalCobleDVRSecondWActualEulerCell K v p_z i j
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev hf (i : Fin 2) := originalCobleDVRSecondWBinaryLiteralDegreeOne K i

private abbrev p := originalCobleDVRSecondWToBinaryGamma K v
private abbrev H (j : Fin 2) := C K v p_z 1 j ⊓ C K v p_z 0 j
private theorem hH (j : Fin 2) : H K v p_z j ≤ (p K v) ⁻¹ᵁ (Xo K 1 ⊓ Xo K 0) := by
  rw [Scheme.Hom.preimage_inf]
  exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)

theorem original_Coble_W_named_model_horizontal_unit_physical_readback
    (j : Fin 2) (T : (W K v).Opens) (hT : T ≤ H K v p_z j) :
    Units.map (((W K v).homOfLE hT).appTop.hom.toMonoidHom)
      (originalCobleWNamedBidegreeModelHorizontalUnit K v p_z 1 0 j) =
      originalCobleWCanonicalAmbientXZUnitOnPhysicalOpen K v T (hT.trans (hH K v p_z j)) :=
  native_projected_signed_ratio_top_restrict (grade K) (p K v) (hf K 1) (hf K 0)
    (Xo K 1 ⊓ Xo K 0) inf_le_left inf_le_right (H K v p_z j) T (hH K v p_z j) hT

end EPIPaperISexticProj.E0AlgebraicSpecialization
