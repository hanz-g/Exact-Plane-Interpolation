import EPIPaperISexticOriginalCobleDVRSecondCenterOverWholeOldFibre
import EPIPaperISexticOriginalCobleDVRFirstEveryOpenTauRegular

/-! One actual ambient regular pair at each original old-fibre point:
regularity in the first family and in its true coefficient cut share
the same affine U, original marked ideal and original Γ. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem originalCobleDVRSecondCenter_regular_pair_every_old_point
    (x : OriginalCobleGluedOldArm K) :
    ∃ U : (originalCobleDVRFirstGlued K v).affineOpens,
      originalCobleDVROldToFirst K v x ∈ U.val ∧
      let A := Γ(originalCobleDVRFirstGlued K v,U.val)
      let τ := originalCobleDVRSecondAffineTau K v U
      ∃ g : A, (originalCobleDVRSecondCenter K v).ideal U =
          Ideal.span (insert τ (Set.singleton g)) ∧
        IsRegular τ ∧
        (∀ y : A, g * y ∈ Ideal.span (Set.singleton τ) →
          y ∈ Ideal.span (Set.singleton τ)) := by
  obtain ⟨U,hx,g,hg,hI⟩ := originalCobleDVRSecondCenter_two_equations_at_every_old_point K v x
  let A := Γ(originalCobleDVRFirstGlued K v,U.val)
  let τ := originalCobleDVRSecondAffineTau K v U
  let F := originalCobleDVRSecondAffineReduction K v U
  have hker : RingHom.ker F = Ideal.span (Set.singleton τ) :=
    originalCobleDVRSecondAffineReduction_kernel K v U
  have hτ : IsRegular τ := originalCobleDVRFirst_everyOpen_tau_regular K v U.val
  refine ⟨U,hx,g,hI,hτ,?_⟩
  intro y hy
  have hz : F (g * y) = 0 := (RingHom.mem_ker).mp (hker.symm ▸ hy)
  have hzero : F y = 0 := hg.left (by
    have hmul : F g * F y = 0 := (map_mul F g y).symm.trans hz
    exact hmul.trans (mul_zero (F g)).symm)
  have hyker : y ∈ RingHom.ker F := (RingHom.mem_ker).mpr hzero
  exact hker ▸ hyker

end EPIPaperISexticProj.E0AlgebraicSpecialization
