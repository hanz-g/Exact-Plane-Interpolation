import BiranIINativeCentralCycleGenericZeroSupport
import BiranIINativeCentralCycleDeltaExact
import BiranIINativeCentralCycleFiniteSupport
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Kernels

namespace BiranII.NativeCentralCycleDenseEuler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeCentralCycleEulerStep BiranII.NativeCentralCycleFiniteSupport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

/-- Actual isomorphism near the generic point gives the same Euler
degree difference on the original component for every line. No
pseudo-rank, prescribed torsion support, or projectivity input. -/
theorem actual_native_central_cycle_dense_comparison_euler
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [IsProper (X ↘ Spec (CommRingCat.of k))] [IsIntegral X]
    (hDim : topologicalKrullDim X ≤ 1) (L : InvertibleSheaf X)
    {M N : X.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation]
    (f : M ⟶ N) (U : X.Opens) (hU : genericPoint X ∈ U)
    (hIso : IsIso ((restrictFunctor U.ι).map f)) :
    centralTwistEulerDelta k L.obj M = centralTwistEulerDelta k L.obj N := by
  let _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (CommRingCat.of k))
  let _ : IsIso ((restrictFunctor U.ι).map f) := hIso
  let _ : (image f).IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian (image f)).isFinitePresentation
  have hK : IsZero ((kernel f).restrict U.ι) :=
    (restrictFunctor U.ι).isZero_obj_kernel_of_mono_map f
  have hC : IsZero ((cokernel f).restrict U.ι) :=
    (restrictFunctor U.ι).isZero_obj_cokernel_of_epi_map f
  have hzK : centralTwistEulerDelta k L.obj (kernel f) = 0 :=
    sub_eq_zero.mpr (actual_native_central_cycle_finite_support_euler k (kernel f) L
      (actual_native_central_cycle_generic_zero_finite_support hDim (kernel f) U hU hK))
  have hzC : centralTwistEulerDelta k L.obj (cokernel f) = 0 :=
    sub_eq_zero.mpr (actual_native_central_cycle_finite_support_euler k (cokernel f) L
      (actual_native_central_cycle_generic_zero_finite_support hDim (cokernel f) U hU hC))
  let S₀ : ShortComplex X.Modules := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hKLim : IsLimit (KernelFork.ofι S₀.f S₀.zero) := kernelIsKernel f
  have hS₀ : S₀.Exact := ShortComplex.exact_of_f_is_kernel S₀ hKLim
  let _ : Mono S₀.f := inferInstanceAs (Mono (kernel.ι f))
  let S₁ : ShortComplex X.Modules := ShortComplex.mk S₀.f
    (factorThruImage S₀.g) (comp_factorThruImage_eq_zero S₀.zero)
  have hS₁ : S₁.ShortExact := hS₀.shortExact_factorThruImage
  let _ : S₁.X₁.IsFinitePresentation := inferInstanceAs ((kernel f).IsFinitePresentation)
  let _ : S₁.X₂.IsFinitePresentation := inferInstanceAs M.IsFinitePresentation
  have h₁ := actual_native_central_cycle_delta_add_shortExact k hDim L S₁ hS₁
  change centralTwistEulerDelta k L.obj M =
    centralTwistEulerDelta k L.obj (kernel f) + centralTwistEulerDelta k L.obj (image f) at h₁
  let S₂ : ShortComplex X.Modules := ShortComplex.mk (image.ι f)
    (cokernel.π f) (image_ι_comp_eq_zero (cokernel.condition f))
  have hS₂ : S₂.ShortExact := ShortComplex.shortExact_image_ι_cokernel_π f
  let _ : S₂.X₁.IsFinitePresentation := inferInstanceAs ((image f).IsFinitePresentation)
  let _ : S₂.X₂.IsFinitePresentation := inferInstanceAs N.IsFinitePresentation
  have h₂ := actual_native_central_cycle_delta_add_shortExact k hDim L S₂ hS₂
  change centralTwistEulerDelta k L.obj N =
    centralTwistEulerDelta k L.obj (image f) + centralTwistEulerDelta k L.obj (cokernel f) at h₂
  omega

end
end BiranII.NativeCentralCycleDenseEuler
