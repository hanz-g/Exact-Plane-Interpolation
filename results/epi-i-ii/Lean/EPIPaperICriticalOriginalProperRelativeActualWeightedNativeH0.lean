import EPIPaperICriticalOriginalProperRelativeHomogeneousNativeTopKernel
import ExactPlaneInterpolationCommon.ActualOpenSectionsNativeKernel

/-! Actual native global sections of the weighted closed-unit kernel on the
same proper full-DVR family. The comparison retains the original inclusion
into the actual pulled twist and the same original ordered generic jets. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalOriginalProperRelativeActualWeightedNativeH0
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitTop
open EPIPaperI.CriticalOriginalProperRelativeHomogeneousNativeTopKernel
open ExactPlaneInterpolationCommon

set_option autoImplicit false
noncomputable section
universe u
variable {k K : Type u} [Field k] [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev actualWeightedNativeTopUnit (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (D : ℕ) :=
  let π := originalRelativeTwoOpenProjection p hp
  let i := (actualWeightedOnProperRelative p hp n).subschemeι
  let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
  (pullbackPushforwardAdjunction i).unit.app M

private def weightedTopVanishingLinearKernel (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ) :
    ActualTopMarkedVanishing p hp n D ≃ ((actualWeightedNativeTopUnit p hp n D).appₗ ⊤).ker := by
  let q := actualWeightedNativeTopUnit p hp n D
  let π := originalRelativeTwoOpenProjection p hp
  let M := (Scheme.Modules.pullback π).obj (Twist (Base k) (D : ℤ))
  refine (Equiv.refl (Γ(M, ⊤) : Type u)).subtypeEquiv (fun s => ?_)
  exact (LinearMap.mem_ker (f := q.appₗ ⊤) (y := s)).symm

def original_integral_homogeneous_atSites_native_kernel_H0
    (e : Base k →+* K) (he : Function.Injective e) (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ) :
    OriginalIntegralHomogeneousJetKernel e p n D ≃
      Γ(kernel (actualWeightedNativeTopUnit p hp n D), ⊤) :=
  (original_integral_homogeneous_to_weighted_native_top_kernel e he p hp n D).trans
    ((weightedTopVanishingLinearKernel p hp n D).trans
      (actualOpenSectionsOfNativeKernel (actualWeightedNativeTopUnit p hp n D) ⊤).toEquiv.symm)

theorem original_integral_homogeneous_atSites_native_kernel_H0_inclusion
    (e : Base k →+* K) (he : Function.Injective e) (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (D : ℕ)
    (H : OriginalIntegralHomogeneousJetKernel e p n D) :
    (kernel.ι (actualWeightedNativeTopUnit p hp n D)).app ⊤
          (original_integral_homogeneous_atSites_native_kernel_H0 e he p hp n D H) =
      actual_homogeneous_native_pullAtTop p hp H.val := by
  let q := actualWeightedNativeTopUnit p hp n D
  let f := actualOpenSectionsOfNativeKernel q ⊤
  let F := original_integral_homogeneous_to_weighted_native_top_kernel e he p hp n D
  let z := weightedTopVanishingLinearKernel p hp n D (F H)
  change (kernel.ι q).app ⊤ (f.symm z) = _
  exact (actualOpenSectionsOfNativeKernel_val q ⊤ (f.symm z)).symm.trans
    ((congrArg Subtype.val (f.apply_symm_apply z)).trans
      (original_integral_homogeneous_to_weighted_native_top_kernel_val e he p hp n D H))

end
end EPIPaperI.CriticalOriginalProperRelativeActualWeightedNativeH0
