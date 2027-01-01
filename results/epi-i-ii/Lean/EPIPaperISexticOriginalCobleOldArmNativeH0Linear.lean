import EPIPaperISexticOriginalCobleOldArmNativeJetH0
import EPIPaperIOriginalAtSitesNativeH0Linear

/-! The original Coble old-arm native H⁰ comparison with the actual
K-action. Its finrank is counted by the very same original atSites map.
No result about a Cartier line bundle or the numerical rank is assumed. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue
open EPIPaperI.OriginalChartZeroAffineReesConsumer EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites EPIPaperI.OriginalReverseH0NativeKernel
open EPIPaperI.OriginalAtSitesNativeH0Linear

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleOldJetRoster : Fin 10 → K × K :=
  fun i => (originalCobleOldRosterA K i, originalCobleOldRosterB K i)

abbrev originalCobleOldActualFibreProduct (n : Fin 10 → ℕ) :
    (OriginalCobleGluedOldArm K).IdealSheafData :=
  ∏ i : Fin 10,
    (pullback.fst (originalCobleGluedOldProjection K)
      (originalY0MarkedFieldPoint K (originalCobleFinTenOrder i) ≫
        literalSexticOriginalQuotientToPlane K)).ker ^ n i

abbrev OriginalCobleOldNativeH0 (n : Fin 10 → ℕ) (D : ℕ) :=
  Γ(kernel (closedUnit (originalCobleGluedOldProjection K)
    (originalCobleOldActualFibreProduct K n) D), (⊤ : (OriginalCobleGluedOldArm K).Opens))

/-- Upgrade the same existing map, not an arbitrary equivalence. -/
theorem originalCobleGluedOldArm_nativeH0_linearEquiv (n : Fin 10 → ℕ) (D : ℕ) :
    let p := originalCobleOldJetRoster K
    let π := originalCobleGluedOldProjection K
    let J := originalCobleOldActualFibreProduct K n
    let hp := originalCobleFinTenPlaneCoordinate_pair_injective K
    letI : Module K (OriginalCobleOldNativeH0 K n D) :=
      Module.compHom _ (originalGlobalScalar π)
    ∃ (e : (preimage₀ π).toScheme ≅ affineRees p)
      (hπ : affineIntoOriginal π p e ≫ π = affineπ p ≫ parameterization K)
      (hI : IdealImageCompatibility π p e n J)
      (hW : (J.support : Set (OriginalCobleGluedOldArm K)) ⊆ (chartPreimage π : Set _))
      (E : (BiranII.atSites n p (D + 1)).ker ≃ₗ[K] OriginalCobleOldNativeH0 K n D),
      affineIntoOriginal π p e = originalTwoOpenLeft (originalCobleOldRosterA K)
        (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K) rfl ∧
      ∀ c, E c = originalAtSites_to_native_H0 π J p n e hπ hI hp hW D c := by
  let π := originalCobleGluedOldProjection K
  let J := originalCobleOldActualFibreProduct K n
  let p := originalCobleOldJetRoster K
  let hp : Function.Injective p := originalCobleFinTenPlaneCoordinate_pair_injective K
  let : Module K (OriginalCobleOldNativeH0 K n D) :=
    Module.compHom _ (originalGlobalScalar π)
  obtain ⟨e, hπ, hI, hW, hj, hBij⟩ :=
    originalCobleGluedOldArm_nativeH0_jet_kernel_bijective K n D
  let F : (BiranII.atSites n p (D + 1)).ker →ₗ[K] OriginalCobleOldNativeH0 K n D :=
    originalAtSitesKernelLinear π J p n e hπ hI hp hW D
  have hApp (c : (BiranII.atSites n p (D + 1)).ker) :
      F c = originalAtSites_to_native_H0 π J p n e hπ hI hp hW D c :=
    originalAtSitesKernelLinear_apply π J p n e hπ hI hp hW D c
  have hF : Function.Bijective F :=
    (congrArg (fun g : (BiranII.atSites n p (D + 1)).ker → OriginalCobleOldNativeH0 K n D =>
      Function.Bijective g) (funext hApp)).mpr hBij
  exact ⟨e, hπ, hI, hW, LinearEquiv.ofBijective F hF, hj, hApp⟩

/-- No rank-surjectivity or finite-dimensionality premise on the geometric
side: finiteness is transported from the actual finite jet kernel. -/
theorem originalCobleGluedOldArm_nativeH0_finite_rank_count (n : Fin 10 → ℕ) (D : ℕ) :
    letI : Module K (OriginalCobleOldNativeH0 K n D) :=
      Module.compHom _ (originalGlobalScalar (originalCobleGluedOldProjection K))
    Module.Finite K (OriginalCobleOldNativeH0 K n D) ∧
      Module.finrank K (OriginalCobleOldNativeH0 K n D) +
        Module.finrank K (BiranII.atSites n (originalCobleOldJetRoster K) (D + 1)).range =
          (D + 1) * (D + 2) / 2 := by
  let : Module K (OriginalCobleOldNativeH0 K n D) :=
    Module.compHom _ (originalGlobalScalar (originalCobleGluedOldProjection K))
  obtain ⟨e, hπ, hI, hW, E, hEqLeft, hEq⟩ :=
    originalCobleGluedOldArm_nativeH0_linearEquiv K n D
  let f := BiranII.atSites n (originalCobleOldJetRoster K) (D + 1)
  have hdim : Module.finrank K f.range +
      Module.finrank K (OriginalCobleOldNativeH0 K n D) = BiranII.tri (D + 1) := by
    have h := f.finrank_range_add_finrank_ker
    rw [BiranII.lower_dimension] at h
    exact (congrArg (fun m : ℕ => Module.finrank K f.range + m) E.finrank_eq).symm.trans h
  refine ⟨Module.Finite.of_surjective E.toLinearMap E.surjective, ?_⟩
  change Module.finrank K (OriginalCobleOldNativeH0 K n D) +
      Module.finrank K f.range = (D + 1) * (D + 2) / 2
  exact (Nat.add_comm _ _).trans (hdim.trans (BiranII.tri_formula (D + 1)))

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
