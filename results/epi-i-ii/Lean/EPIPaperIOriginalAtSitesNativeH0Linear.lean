import EPIPaperIOriginalFixedHomogenizationLinear
import EPIPaperIOriginalPullAtTopScalar
import EPIPaperIOriginalReverseH0NativeKernel

/-! Package the same existing original jet-kernel lift as a K-linear map.
The K action is restricted along the actual composited structural map on
Γ(Y,⊤), rather than transferred from an affine coefficient vector space. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalAtSitesNativeH0Linear

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneFixedDegreeSection EPIPaperI.OriginalFixedHomogenizationLinear
open EPIPaperI.OriginalX0PulledSectionNaturality EPIPaperI.OriginalPullAtTopScalar
open EPIPaperI.OriginalChartZeroAffineReesConsumer
open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites EPIPaperI.OriginalGlobalAtSitesFrameDischarge
open EPIPaperI.OriginalReverseH0NativeKernel
open ExactPlaneInterpolationCommon

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {K : Type u} [Field K] {Y : Scheme.{u}}

def originalGlobalScalar (π : Y ⟶ originalPlane K) : K →+* Γ(Y, ⊤) :=
  π.appTop.hom.comp (originalPlaneScalar K)

def originalPulledHomogeneousLinear (π : Y ⟶ originalPlane K) (D : ℕ) :
    letI : Module K Γ(pulledTwist π D, ⊤) := Module.compHom _ (originalGlobalScalar π)
    grade K D →ₗ[K] Γ(pulledTwist π D, ⊤) := by
  letI : Module K Γ(pulledTwist π D, ⊤) := Module.compHom _ (originalGlobalScalar π)
  let P := Proj.toTwistingSheaf (grade K) (rfl : (D : ℤ) = (D : ℤ)) (⊤ : (originalPlane K).Opens)
  refine { toFun := fun F => pullAtTop π D (P F), map_add' := ?_, map_smul' := ?_ }
  · intro F G
    exact (congrArg (pullAtTop π D) (map_add P F G)).trans (original_pullAtTop_add π D _ _)
  · intro a F
    change pulledHomogeneous π D (a • F : grade K D).val (a • F : grade K D).property =
      originalGlobalScalar π a • pulledHomogeneous π D F.val F.property
    exact original_pulledHomogeneous_field_smul π D a F

def originalFixedKLinear (π : Y ⟶ originalPlane K) (D : ℕ) :
    letI : Module K Γ(pulledTwist π D, ⊤) := Module.compHom _ (originalGlobalScalar π)
    BiranII.Lower K (D + 1) →ₗ[K] Γ(pulledTwist π D, ⊤) :=
  letI : Module K Γ(pulledTwist π D, ⊤) := Module.compHom _ (originalGlobalScalar π)
  (originalPulledHomogeneousLinear π D).comp
    ((originalFixedHomogenizationLinear K D).comp
      ((EPI.PolynomialJet.polynomial K (D + 1)).codRestrict _ (fun c => by
        rw [MvPolynomial.mem_restrictTotalDegree]
        exact EPI.PolynomialJet.polynomial_degree c)))

theorem originalFixedKLinear_apply (π : Y ⟶ originalPlane K) (D : ℕ)
    (c : BiranII.Lower K (D + 1)) :
    originalFixedKLinear π D c = pulledFixedDegreeSection π D c := rfl

variable {ι : Type*} [Fintype ι]

def originalAtSitesKernelLinear
    (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData) (p : ι → K × K) (n : ι → ℕ)
    (e : (preimage₀ π).toScheme ≅ affineRees p)
    (hπ : affineIntoOriginal π p e ≫ π = affineπ p ≫ parameterization K)
    (hI : IdealImageCompatibility π p e n J) (hp : Function.Injective p)
    (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y)) (D : ℕ) :
    letI : Module K Γ(kernel (closedUnit π J D), ⊤) := Module.compHom _ (originalGlobalScalar π)
    (BiranII.atSites n p (D + 1)).ker →ₗ[K] Γ(kernel (closedUnit π J D), ⊤) := by
  let q := closedUnit π J D
  let T : Y.Opens := ⊤
  let C := (BiranII.atSites n p (D + 1)).ker
  let A := (q.appₗ T).ker
  let s := originalGlobalScalar π
  letI : Module K Γ(kernel q, T) := Module.compHom _ s
  letI : Module K Γ(pulledTwist π D, T) := Module.compHom _ s
  letI : Module K A := Module.compHom A s
  let E := actualOpenSectionsOfNativeKernel q T
  let E' : Γ(kernel q, T) ≃ₗ[K] A :=
    { toEquiv := E.toEquiv
      map_add' := E.map_add
      map_smul' := fun a t => E.map_smul (s a) t }
  let M : C →ₗ[K] Γ(pulledTwist π D, T) :=
    (originalFixedKLinear π D).comp C.subtype
  let H : C →ₗ[K] A :=
    { toFun := fun c => ⟨M c, LinearMap.mem_ker.mpr (by
        rw [Scheme.Modules.Hom.appₗ_apply]
        exact (original_global_closedUnit_zero_iff_atSites_of_comparisons
          π J p n e hπ hI hp hW D c.val).mpr (LinearMap.mem_ker.mp c.property))⟩
      map_add' := fun a b => Subtype.ext (M.map_add a b)
      map_smul' := fun a b => Subtype.ext (M.map_smul a b) }
  exact E'.symm.toLinearMap.comp H

theorem originalAtSitesKernelLinear_apply
    (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData) (p : ι → K × K) (n : ι → ℕ)
    (e : (preimage₀ π).toScheme ≅ affineRees p)
    (hπ : affineIntoOriginal π p e ≫ π = affineπ p ≫ parameterization K)
    (hI : IdealImageCompatibility π p e n J) (hp : Function.Injective p)
    (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y)) (D : ℕ)
    (c : (BiranII.atSites n p (D + 1)).ker) :
    originalAtSitesKernelLinear π J p n e hπ hI hp hW D c =
      originalAtSites_to_native_H0 π J p n e hπ hI hp hW D c := rfl

end
end EPIPaperI.OriginalAtSitesNativeH0Linear
