import EPIPaperISexticOriginalCobleDVRSecondExtendingTargetOldIso
import EPIPaperISexticOriginalCobleDVRSecondExtendingSourceOldIso
import EPIPaperISexticOriginalCobleDVRSecondNativeWActualGeometryKernel

/-! Original native one-twist specialization: neither the old module
comparisons nor the old/W/Γ geometry are hypotheses. This proves
exactly the principal parameter kernel, not the subsequent rank theorem. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev i := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev τ := originalCobleDVRSecondGlobalParameter K v
private abbrev A := originalCobleDVRSecondExtendingSource K v
private abbrev B := originalCobleDVRSecondExtendingTarget K v

theorem originalCobleDVRSecond_actual_one_twist_restriction_kernel
    (d t : ℕ) (a : A K v t ⟶ B K v d (d / 6)) :
    (pullback (w K v)).map ((pullback (i K v)).map a) = 0 ↔
      ∃ b : A K v t ⟶ B K v d (d / 6),
        b ≫ (B K v d (d / 6)).globalSectionsSmul (τ K v) = a := by
  have hd : d = d % 6 + 6*(d / 6) := (Nat.mod_add_div d 6).symm
  have hr : d % 6 < 6 := Nat.mod_lt _ (by decide)
  obtain ⟨eA⟩ := originalCobleDVRSecondExtendingSource_actual_old_iso K v t
  obtain ⟨eB⟩ := originalCobleDVRSecondExtendingTarget_actual_old_iso K v d (d / 6) (d % 6) hd
  exact originalCobleDVRSecond_restrict_actual_extending_maps_to_W_kernel_is_tau K v
    d (d / 6) t (d % 6) hr eA eB a

end EPIPaperISexticProj.E0AlgebraicSpecialization
