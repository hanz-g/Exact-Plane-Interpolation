import EPIPaperISexticOriginalCobleDVRSecondNativeWParameterKernel

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open EPIPaperISexticProj EPIPaperISexticProj.E0AlgebraicSpecialization
open scoped AlgebraicGeometry

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem literal_same_original_extending_native_map_to_W_kernel
    (D : OriginalCobleDVRSecondClosedUnionData K v) (d : ℕ) (hd : d ≤ 5) (t : ℕ)
    {A B : (OriginalCobleDVRSecondGlobalRees K v).Modules}
    (hB : HasNativeCofinalFrames B)
    (hZ : HasNativeCofinalFrames ((pullback (originalCobleDVRSecondCentralToGlobal K v)).obj B))
    (eA : (pullback D.iX).obj ((pullback (originalCobleDVRSecondCentralToGlobal K v)).obj A) ≅
      ((originalCobleOldExceptionalIdeal K)^t).sheaf)
    (eB : (pullback D.iX).obj ((pullback (originalCobleDVRSecondCentralToGlobal K v)).obj B) ≅
      (pullback (originalCobleGluedOldProjection K)).obj
        (Proj.twistingSheaf (planeGrade K) (d : ℤ)))
    (a : A ⟶ B) :
    (pullback (originalCobleDVRSecondGlobalWToCentral K v)).map
        ((pullback (originalCobleDVRSecondCentralToGlobal K v)).map a) = 0 ↔
      ∃ b : A ⟶ B, b ≫ B.globalSectionsSmul (originalCobleDVRSecondGlobalParameter K v) = a :=
  originalCobleDVRSecond_native_restriction_to_W_kernel_is_tau K v D d
    (Nat.lt_succ_of_le hd) t hB hZ eA eB a
