import EPIPaperIOriginalGlobalAtSitesFrameDischarge
import ExactPlaneInterpolationCommon.ActualOpenSectionsNativeKernel

/-! The original kernel of the jet matrix maps to sections of the sheaf kernel.
The inclusion sends the lift back to the given homogeneous section. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalReverseH0NativeKernel

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneFixedDegreeSection
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalChartZeroAffineReesConsumer
open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites EPIPaperI.OriginalGlobalAtSitesFrameDischarge
open ExactPlaneInterpolationCommon

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {K : Type u} [Field K] {Y : Scheme.{u}}

variable {ι : Type*} [Fintype ι]

def originalAtSites_to_native_H0
    (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData) (p : ι → K × K) (n : ι → ℕ)
    (e : (preimage₀ π).toScheme ≅ affineRees p)
    (hπ : affineIntoOriginal π p e ≫ π = affineπ p ≫ parameterization K)
    (hI : IdealImageCompatibility π p e n J) (hp : Function.Injective p)
    (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y)) (D : ℕ)
    (c : (BiranII.atSites n p (D + 1)).ker) :
    Γ(kernel (closedUnit π J D), ⊤) :=
  (actualOpenSectionsOfNativeKernel (closedUnit π J D) ⊤).symm
    ⟨pulledFixedDegreeSection π D c.val, LinearMap.mem_ker.mpr (by
      rw [Scheme.Modules.Hom.appₗ_apply]
      exact (original_global_closedUnit_zero_iff_atSites_of_comparisons
        π J p n e hπ hI hp hW D c.val).mpr (LinearMap.mem_ker.mp c.property))⟩

theorem originalAtSites_to_native_H0_inclusion
    (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData) (p : ι → K × K) (n : ι → ℕ)
    (e : (preimage₀ π).toScheme ≅ affineRees p)
    (hπ : affineIntoOriginal π p e ≫ π = affineπ p ≫ parameterization K)
    (hI : IdealImageCompatibility π p e n J) (hp : Function.Injective p)
    (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y)) (D : ℕ)
    (c : (BiranII.atSites n p (D + 1)).ker) :
    (kernel.ι (closedUnit π J D)).app ⊤ (originalAtSites_to_native_H0 π J p n e hπ hI hp hW D c) =
      pulledFixedDegreeSection π D c.val := by
  rw [← actualOpenSectionsOfNativeKernel_val, originalAtSites_to_native_H0,
    LinearEquiv.apply_symm_apply]

end
end EPIPaperI.OriginalReverseH0NativeKernel
