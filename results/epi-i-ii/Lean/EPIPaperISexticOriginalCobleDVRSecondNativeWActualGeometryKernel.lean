import EPIPaperISexticOriginalCobleDVRSecondNativeWParameterKernel
import EPIPaperISexticOriginalCobleDVRSecondNativeExtendingTargetFrames
import EPIPaperISexticOriginalCobleDVRSecondOriginalCentralUnionAndSeam

/-! Actual central old/W union and seam are already proved, not input
to this genuine native W-kernel consumer. The only remaining geometric
inputs are the two explicit old module comparisons. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualPrincipalSpecialization
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev Z := OriginalCobleDVRSecondCentralFibre K v
private abbrev i := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev τ := originalCobleDVRSecondGlobalParameter K v

/-- The original closed union, identified by the actual canonical
old arrow, actual W arrow, and the true original Γ seam. -/
abbrev originalCobleDVRSecondActualClosedUnionData :
    OriginalCobleDVRSecondClosedUnionData K v where
  iX := originalCobleDVRSecondCentralOldInclusion K v
  oldOver := originalCobleDVRSecondCentralOldInclusion_over_old K v
  oldClosed := originalCobleDVRSecondCentralOldInclusion_isClosedImmersion K v
  sW := originalCobleDVRSecondCentralGammaToW K v
  seam := originalCobleDVRSecondCentralGammaSeam_cartesian K v
  unionIdeals := originalCobleDVRSecondCentralOldAndW_schematic_union K v

private abbrev ix := originalCobleDVRSecondCentralOldInclusion K v
private abbrev A := originalCobleDVRSecondExtendingSource K v
private abbrev B := originalCobleDVRSecondExtendingTarget K v

theorem originalCobleDVRSecond_restrict_actual_extending_maps_to_W_kernel_is_tau
    (d q t varpi : ℕ) (hvarpi : varpi < 6)
    (eA : (pullback (ix K v)).obj ((pullback (i K v)).obj (A K v t)) ≅
      ((originalCobleOldExceptionalIdeal K)^t).sheaf)
    (eB : (pullback (ix K v)).obj ((pullback (i K v)).obj (B K v d q)) ≅
      (pullback (originalCobleGluedOldProjection K)).obj
        (Proj.twistingSheaf (planeGrade K) (varpi : ℤ)))
    (a : A K v t ⟶ B K v d q) :
    (pullback (w K v)).map ((pullback (i K v)).map a) = 0 ↔
      ∃ b : A K v t ⟶ B K v d q, b ≫ (B K v d q).globalSectionsSmul (τ K v) = a := by
  have hB := originalCobleDVRSecondExtendingTarget_hasNativeCofinalFrames K v d q
  let C := pullback (i K v)
  have hZ : HasNativeCofinalFrames (C.obj (B K v d q)) :=
    EPI.ActualNativeFrameTransport.pullback_hasNativeCofinalFrames (i K v) _ hB
  exact originalCobleDVRSecond_native_restriction_to_W_kernel_is_tau K v
    (originalCobleDVRSecondActualClosedUnionData K v) varpi hvarpi t hB hZ eA eB a

end EPIPaperISexticProj.E0AlgebraicSpecialization
