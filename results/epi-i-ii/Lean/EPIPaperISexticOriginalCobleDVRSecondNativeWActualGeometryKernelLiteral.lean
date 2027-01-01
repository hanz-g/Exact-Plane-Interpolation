import EPIPaperISexticOriginalCobleDVRSecondNativeWActualGeometryKernel

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open EPIPaperISexticProj EPIPaperISexticProj.E0AlgebraicSpecialization
open scoped AlgebraicGeometry

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem literal_actual_original_old_seam_and_native_W_parameter_kernel
    (d q t varpi : ℕ) (hvarpi : varpi ≤ 5)
    (eA : (pullback (originalCobleDVRSecondCentralOldInclusion K v)).obj
        ((pullback (originalCobleDVRSecondCentralToGlobal K v)).obj
          (originalCobleDVRSecondExtendingSource K v t)) ≅ ((originalCobleOldExceptionalIdeal K)^t).sheaf)
    (eB : (pullback (originalCobleDVRSecondCentralOldInclusion K v)).obj
        ((pullback (originalCobleDVRSecondCentralToGlobal K v)).obj
          (originalCobleDVRSecondExtendingTarget K v d q)) ≅
      (pullback (originalCobleGluedOldProjection K)).obj
        (Proj.twistingSheaf (planeGrade K) (varpi : ℤ)))
    (a : originalCobleDVRSecondExtendingSource K v t ⟶ originalCobleDVRSecondExtendingTarget K v d q) :
    (pullback (originalCobleDVRSecondGlobalWToCentral K v)).map
        ((pullback (originalCobleDVRSecondCentralToGlobal K v)).map a) = 0 ↔
      ∃ b : originalCobleDVRSecondExtendingSource K v t ⟶ originalCobleDVRSecondExtendingTarget K v d q,
        b ≫ (originalCobleDVRSecondExtendingTarget K v d q).globalSectionsSmul
          (originalCobleDVRSecondGlobalParameter K v) = a :=
  originalCobleDVRSecond_restrict_actual_extending_maps_to_W_kernel_is_tau K v
    d q t varpi (Nat.lt_succ_of_le hvarpi) eA eB a
