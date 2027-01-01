import EPIPaperISexticOriginalCobleDVRGenericPlaneNativeWeightedJetSquare
import BiranIINativeLinearKernelCokernelSquare

/-! The genuine original generic finite native weighted jet map has
the kernel of the literal ten-label atSites map. All objects and
the fractional coefficient field are those of the preceding square. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules BiranII
open BiranII.NativeWeightedLineKernel BiranII.NativeLinearKernelCokernelSquare
open EPIPaperI.CriticalProjectiveX0WeightFrame EPI.PolynomialJet
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev P := OriginalCobleDVRGenericPlane K
private abbrev G := planeGrading (L K)
private abbrev T (d : ℕ) := Proj.twistingSheaf (G K) (d : ℤ)
private abbrev J (i : Fin 10) := (originalCobleDVRGenericProjectiveMark K v i).ker
private abbrev p (i : Fin 10) := originalCobleDVRGenericMarks K v i
local instance actual_generic_kernel_plane_ground : (P K).Over (Spec (CommRingCat.of (L K))) :=
  ⟨Proj.toSpecCoeff (R := L K) (G K)⟩

theorem original_coble_actual_generic_marked_weighted_jet_kernel (d : ℕ) (n : Fin 10 → ℕ) :
    Nonempty (LinearMap.ker (nativeGroundWeightedTupleEval (L K)
      (Finset.univ : Finset (Fin 10)) (J K v) n (T K d)) ≃ₗ[L K]
      LinearMap.ker (BiranII.atSites n (p K v) (d+1))) := by
  obtain ⟨eSource,eTarget,h⟩ :=
    original_coble_actual_generic_marked_weighted_jet_square K v d n
  let F := nativeGroundWeightedTupleEval (L K) (Finset.univ : Finset (Fin 10)) (J K v) n (T K d)
  let E := BiranII.atSites n (p K v) (d+1)
  have hInv (s : Γ(T K d,⊤)) : eTarget (F s) = E (eSource.symm s) := by
    simpa only [eSource.apply_symm_apply] using h (eSource.symm s)
  exact ⟨nativeLinearKernelEquivOfSquare F E eSource.symm eTarget hInv⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
