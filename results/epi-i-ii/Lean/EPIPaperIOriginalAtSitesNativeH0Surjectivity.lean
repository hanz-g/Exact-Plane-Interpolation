import EPIPaperIOriginalAtSitesNativeH0Injectivity
import EPIPaperIOriginalFixedDegreeDehomReadback

/-! All sections of the same native closed-unit kernel, under the exact
original geometry and the actual ambient homogeneous surjectivity endpoint. Neither a
new marked model nor a substitute twisting sheaf is introduced. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalAtSitesNativeH0Surjectivity

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneFixedDegreeSection
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalChartZeroAffineReesConsumer
open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites
open EPIPaperI.OriginalGlobalAtSitesFrameDischarge
open EPIPaperI.OriginalReverseH0NativeKernel
open EPIPaperI.OriginalAtSitesNativeH0Injectivity
open EPIPaperI.OriginalFixedDegreeDehomReadback
open ExactPlaneInterpolationCommon

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every native ambient pullback section has the original fixed-degree
coefficient array, without reindexing any marked points. -/
theorem original_pulledFixedDegreeSection_surjective_of_homogeneous_surjectivity
    {K : Type u} [Field K] {Y : Scheme.{u}} (π : Y ⟶ originalPlane K) (D : ℕ)
    (hAmbient : Function.Surjective (fun F : grade K D => pulledHomogeneous π D F.val F.property)) :
    Function.Surjective (pulledFixedDegreeSection π D) := by
  intro s
  obtain ⟨F, hF⟩ := hAmbient s
  obtain ⟨P, hP, _, hSection⟩ := original_native_homogeneous_section_has_bounded_coefficient K D F
  have hRange : P ∈ LinearMap.range (EPI.PolynomialJet.polynomial K (D + 1)) := by
    rw [EPI.PolynomialJet.polynomial_range, MvPolynomial.mem_restrictTotalDegree]
    exact hP
  obtain ⟨c, hc⟩ := hRange
  have hCoefficients :
      sectionFromBounded K D (EPI.PolynomialJet.polynomial K (D + 1) c)
        (EPI.PolynomialJet.polynomial_degree c) = sectionFromBounded K D P hP := by
    cases hc
    rfl
  refine ⟨c, ?_⟩
  exact (congrArg (pullAtTop π D) (hCoefficients.trans hSection)).trans hF

/-- Surjectivity of the previously verified same-inclusion map from the
original jet kernel. The manuscript chart square and ideal comparison
remain explicit, and the conclusion is the actual native sheaf kernel. -/
theorem original_atSites_to_native_H0_surjective_of_homogeneous_surjectivity
    {K : Type u} [Field K] {Y : Scheme.{u}} {ι : Type*} [Fintype ι]
    (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData) (p : ι → K × K) (n : ι → ℕ)
    (e : (preimage₀ π).toScheme ≅ affineRees p)
    (hπ : affineIntoOriginal π p e ≫ π = affineπ p ≫ parameterization K)
    (hI : IdealImageCompatibility π p e n J) (hp : Function.Injective p)
    (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y))
    (D : ℕ)
    (hAmbient : Function.Surjective (fun F : grade K D => pulledHomogeneous π D F.val F.property)) :
    Function.Surjective (originalAtSites_to_native_H0 π J p n e hπ hI hp hW D) := by
  intro s
  let q := closedUnit π J D
  let T : Y.Opens := ⊤
  let E := actualOpenSectionsOfNativeKernel q T
  let inclusion := (kernel.ι q).app T
  obtain ⟨c, hc⟩ := original_pulledFixedDegreeSection_surjective_of_homogeneous_surjectivity π D hAmbient
    (inclusion s)
  have hsVal : (E s).val = inclusion s := actualOpenSectionsOfNativeKernel_val q T s
  have hsZero : q.app T (E s).val = 0 := by
    simpa only [Scheme.Modules.Hom.appₗ_apply] using (LinearMap.mem_ker.mp (E s).property)
  have hcZero : q.app T (pulledFixedDegreeSection π D c) = 0 :=
    (congrArg (fun x : Γ(pulledTwist π D, T) => q.app T x) (hc.trans hsVal.symm)).trans hsZero
  let c₀ : (BiranII.atSites n p (D + 1)).ker :=
    ⟨c, LinearMap.mem_ker.mpr
      ((original_global_closedUnit_zero_iff_atSites_of_comparisons π J p n e hπ hI hp hW D c).mp hcZero)⟩
  refine ⟨c₀, E.injective (Subtype.ext ?_)⟩
  let t := originalAtSites_to_native_H0 π J p n e hπ hI hp hW D c₀
  change (E t).val = (E s).val
  exact (actualOpenSectionsOfNativeKernel_val q T t).trans
    ((originalAtSites_to_native_H0_inclusion π J p n e hπ hI hp hW D c₀).trans
      (hc.trans hsVal.symm))

theorem original_atSites_to_native_H0_bijective_of_homogeneous_surjectivity
    {K : Type u} [Field K] {Y : Scheme.{u}} {ι : Type*} [Fintype ι]
    (π : Y ⟶ originalPlane K) (J : Y.IdealSheafData) (p : ι → K × K) (n : ι → ℕ)
    (e : (preimage₀ π).toScheme ≅ affineRees p)
    (hπ : affineIntoOriginal π p e ≫ π = affineπ p ≫ parameterization K)
    (hI : IdealImageCompatibility π p e n J) (hp : Function.Injective p)
    (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y))
    (D : ℕ)
    (hAmbient : Function.Surjective (fun F : grade K D => pulledHomogeneous π D F.val F.property)) :
    Function.Bijective (originalAtSites_to_native_H0 π J p n e hπ hI hp hW D) :=
  ⟨original_atSites_to_native_H0_injective_from_X₀ π J p n e hπ hI hp hW D,
   original_atSites_to_native_H0_surjective_of_homogeneous_surjectivity π J p n e hπ hI hp hW D hAmbient⟩

end EPIPaperI.OriginalAtSitesNativeH0Surjectivity
