import EPIPaperIOriginalConstructedRelativeGlueH0
import EPIPaperIOriginalAtSitesNativeH0Linear

/-! The actual reconstructed projective blow-up, with the same ordered
affine-plane roster: its native weighted kernel at degree D has the
dimension of the original degree-(D+1 cutoff) Hasse jet kernel.
No rank or new scheme comparison assumption is used. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalTenNativeH0FiniteDegree

open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRelativeGlue
open EPIPaperI.OriginalCanonicalMarkedFibreH0
open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites
open EPIPaperI.OriginalReverseH0NativeKernel
open EPIPaperI.OriginalConstructedRelativeGlueH0
open EPIPaperI.OriginalAtSitesNativeH0Linear

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {K : Type u} [Field K]

abbrev OriginalTenNativeH0 (a b : Fin 10 → K) (n : Fin 10 → ℕ) (D : ℕ) :=
  let I := actualMarkedCenter a b
  let π := originalTwoOpenProjection a b I rfl
  Γ(kernel (closedUnit π (fibreWeightedIdeal π a b n) D),
    (⊤ : (originalTwoOpenGlued a b I rfl).Opens))

def originalTenNativeH0Finrank (a b : Fin 10 → K) (n : Fin 10 → ℕ) (D : ℕ) : ℕ :=
  let I := actualMarkedCenter a b
  let π := originalTwoOpenProjection a b I rfl
  letI : Module K (OriginalTenNativeH0 a b n D) := Module.compHom _ (originalGlobalScalar π)
  Module.finrank K (OriginalTenNativeH0 a b n D)

theorem original_ten_native_H0_finite_and_jet_finrank
    (a b : Fin 10 → K) (n : Fin 10 → ℕ)
    (hp : Function.Injective (fun i => (a i, b i))) (D : ℕ) :
    let I := actualMarkedCenter a b
    let π := originalTwoOpenProjection a b I rfl
    letI : Module K (OriginalTenNativeH0 a b n D) := Module.compHom _ (originalGlobalScalar π)
    Module.Finite K (OriginalTenNativeH0 a b n D) ∧
      originalTenNativeH0Finrank a b n D = BiranII.planeDim n (fun i => (a i, b i)) (D + 1) := by
  let I := actualMarkedCenter a b
  let π := originalTwoOpenProjection a b I rfl
  let J := fibreWeightedIdeal π a b n
  let p := fun i : Fin 10 => (a i, b i)
  let : Module K (OriginalTenNativeH0 a b n D) := Module.compHom _ (originalGlobalScalar π)
  obtain ⟨e, hπ, hI, hW, _, hBij⟩ :=
    native_jet_kernel_bijective_for_the_actual_relative_glue a b n hp D
  let F : (BiranII.atSites n p (D + 1)).ker →ₗ[K] OriginalTenNativeH0 a b n D :=
    originalAtSitesKernelLinear π J p n e hπ hI hp hW D
  have hApp (c : (BiranII.atSites n p (D + 1)).ker) :
      F c = originalAtSites_to_native_H0 π J p n e hπ hI hp hW D c :=
    originalAtSitesKernelLinear_apply π J p n e hπ hI hp hW D c
  have hF : Function.Bijective F :=
    (congrArg (fun g : (BiranII.atSites n p (D + 1)).ker → OriginalTenNativeH0 a b n D =>
      Function.Bijective g) (funext hApp)).mpr hBij
  let E := LinearEquiv.ofBijective F hF
  exact ⟨Module.Finite.of_surjective E.toLinearMap E.surjective, E.finrank_eq.symm⟩

theorem original_ten_native_H0_expected_finrank_of_exact_same_roster
    (a b : Fin 10 → K) (n : Fin 10 → ℕ)
    (hp : Function.Injective (fun i => (a i, b i))) (D : ℕ)
    (he : BiranII.planeExact n (fun i => (a i, b i)) (D + 1)) :
    originalTenNativeH0Finrank a b n D = (D + 1) * (D + 2) / 2 - BiranII.jetLength n :=
  (original_ten_native_H0_finite_and_jet_finrank a b n hp D).2.trans
    (he.trans (congrArg (fun e : ℕ => e - BiranII.jetLength n) (BiranII.tri_formula (D + 1))))

end
end EPIPaperI.OriginalTenNativeH0FiniteDegree
