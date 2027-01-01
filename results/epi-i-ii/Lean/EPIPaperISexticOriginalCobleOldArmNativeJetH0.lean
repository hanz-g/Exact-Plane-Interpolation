import EPIPaperISexticOriginalCobleOldArmComplement
import EPIPaperISexticOriginalCoblePlaneRosterInjective
import EPIPaperIOriginalConstructedRelativeGlueH0

/-! The actual native H⁰/jet comparison specialized to the original Coble
marks on the same constructed old arm. The weighted ideal uses each
original field-valued arrow to the plane, with original order k=2j+i.
This is not the Coble line-bundle identification or a rank statement. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue
open EPIPaperI.OriginalChartZeroAffineReesConsumer EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites EPIPaperI.OriginalReverseH0NativeKernel
open EPIPaperI.OriginalCanonicalMarkedFibreH0 EPIPaperI.OriginalConstructedRelativeGlueH0

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- The actual original marked arrows give the fibre kernels of the same π. -/
theorem originalCobleGluedOldArm_nativeH0_jet_kernel_bijective (n : Fin 10 → ℕ) (D : ℕ) :
    let a := originalCobleOldRosterA K
    let b := originalCobleOldRosterB K
    let p := fun i => (a i, b i)
    let π := originalCobleGluedOldProjection K
    let J : (OriginalCobleGluedOldArm K).IdealSheafData :=
      ∏ i : Fin 10, (pullback.fst π (originalY0MarkedFieldPoint K (originalCobleFinTenOrder i) ≫
        literalSexticOriginalQuotientToPlane K)).ker ^ n i
    let distinct := originalCobleFinTenPlaneCoordinate_pair_injective K
    ∃ (e : (preimage₀ π).toScheme ≅ affineRees p)
      (hπ : affineIntoOriginal π p e ≫ π = affineπ p ≫ parameterization K)
      (hI : IdealImageCompatibility π p e n J)
      (hW : (J.support : Set (OriginalCobleGluedOldArm K)) ⊆ (chartPreimage π : Set _)),
      affineIntoOriginal π p e = originalTwoOpenLeft a b (originalCobleOldCenterIdeal K) rfl ∧
        Function.Bijective (originalAtSites_to_native_H0 π J p n e hπ hI distinct hW D) := by
  let a := originalCobleOldRosterA K
  let b := originalCobleOldRosterB K
  let p : Fin 10 → K × K := fun i => (a i, b i)
  let π := originalCobleGluedOldProjection K
  let J : (OriginalCobleGluedOldArm K).IdealSheafData :=
    ∏ i : Fin 10, (pullback.fst π (originalY0MarkedFieldPoint K (originalCobleFinTenOrder i) ≫
      literalSexticOriginalQuotientToPlane K)).ker ^ n i
  let distinct : Function.Injective p := originalCobleFinTenPlaneCoordinate_pair_injective K
  let P (I : (OriginalCobleGluedOldArm K).IdealSheafData) : Prop :=
    ∃ (e : (preimage₀ π).toScheme ≅ affineRees p)
      (hπ : affineIntoOriginal π p e ≫ π = affineπ p ≫ parameterization K)
      (hI : IdealImageCompatibility π p e n I)
      (hW : (I.support : Set (OriginalCobleGluedOldArm K)) ⊆ (chartPreimage π : Set _)),
      affineIntoOriginal π p e = originalTwoOpenLeft a b (originalCobleOldCenterIdeal K) rfl ∧
        Function.Bijective (originalAtSites_to_native_H0 π I p n e hπ hI distinct hW D)
  have hJ : J = fibreWeightedIdeal π a b n := by
    change (∏ i : Fin 10, (pullback.fst π
      (originalY0MarkedFieldPoint K (originalCobleFinTenOrder i) ≫
        literalSexticOriginalQuotientToPlane K)).ker ^ n i) =
      (∏ i : Fin 10, (pullback.fst π (originalPointX₀ (a i) (b i))).ker ^ n i)
    exact Finset.prod_congr rfl (fun i _ => congrArg
      (fun m : Spec (CommRingCat.of K) ⟶ originalPlane K => (pullback.fst π m).ker ^ n i)
      (originalCobleMarkedFieldPoint_old_plane K (originalCobleFinTenOrder i)))
  change P J
  exact (congrArg P hJ).mpr
    (show P (fibreWeightedIdeal π a b n) from
      native_jet_kernel_bijective_for_the_actual_relative_glue a b n distinct D)

end EPIPaperISexticProj.E0AlgebraicSpecialization
