import EPIPaperIOriginalNamedWeightedKernelAssembly

/-! The same over-plane projection, with actual canonical schematic fibres:
no separately named exceptional scheme, point projection, fibre certificate,
or weighted product equality is an input. The original left/right geometric
arms are still required. No identification with an independently named
Cartier divisor is asserted. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.OriginalCanonicalMarkedFibreH0

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalChartZeroAffineReesConsumer EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites EPIPaperI.OriginalReverseH0NativeKernel

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

open EPIPaperI.OriginalNamedWeightedKernelAssembly

noncomputable section

def actualMarkedCenter {K : Type u} [Field K] (a b : Fin 10 → K) :
    (originalPlane K).IdealSheafData :=
  ⨅ i, (originalPointX₀ (a i) (b i)).ker

def centerComplement {K : Type u} [Field K] (a b : Fin 10 → K) :
    (originalPlane K).Opens :=
  (actualMarkedCenter a b).support.compl

def fibreWeightedIdeal {K : Type u} [Field K] {Y : Scheme.{u}}
    (π : Y ⟶ originalPlane K) (a b : Fin 10 → K) (n : Fin 10 → ℕ) :
    Y.IdealSheafData :=
  ∏ i, (pullback.fst π (originalPointX₀ (a i) (b i))).ker ^ n i

/-- The chart-isomorphism change removes only the presentation parameter;
the two squares have the exact same affine Rees and over-plane legs. -/
theorem original_left_cartesian_through_X₀_of_parameterization
    {K : Type u} [Field K] {Y : Scheme.{u}} {ι : Type*}
    (π : Y ⟶ originalPlane K) (p : ι → K × K) (j : affineRees p ⟶ Y)
    (h : IsPullback (affineπ p) j (parameterization K) π) :
    IsPullback (affineπ p ≫ (originalX₀ChartIso K).inv) j (originalOpen K).ι π := by
  let X := originalPlane K
  let U := originalOpen K
  let e := (originalX₀ChartIso K).inv
  let c := parameterization K
  have hEq : e ≫ U.ι = c ≫ 𝟙 X :=
    (parameterization_eq_inv_comp_ι K).symm.trans (Category.comp_id c).symm
  have hIso : IsPullback e c U.ι (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨hEq⟩
  have hPaste := (h.flip.paste_vert hIso.flip).flip
  change IsPullback (affineπ p ≫ e) j U.ι π
  exact Eq.mp
    (congrArg (fun g : Y ⟶ X => IsPullback (affineπ p ≫ e) j U.ι g) (Category.comp_id π))
    hPaste

theorem native_H0_jet_kernel_bijective_on_canonical_marked_fibres
    {K : Type u} [Field K] {Y : Scheme.{u}}
    (π : Y ⟶ originalPlane K) (a b : Fin 10 → K) (n : Fin 10 → ℕ)
    (hDistinct : Function.Injective (fun i => (a i, b i)))
    (j : affineRees (fun i => (a i, b i)) ⟶ Y)
    (hLeft : IsPullback (affineπ (fun i => (a i, b i))) j (parameterization K) π)
    (k : (centerComplement a b).toScheme ⟶ Y)
    (hRight : IsPullback (𝟙 (centerComplement a b).toScheme) k (centerComplement a b).ι π)
    (D : ℕ) :
    let J := fibreWeightedIdeal π a b n
    ∃ (e : (preimage₀ π).toScheme ≅ affineRees (fun i => (a i, b i)))
      (hπ : affineIntoOriginal π (fun i => (a i, b i)) e ≫ π =
        affineπ (fun i => (a i, b i)) ≫ parameterization K)
      (hI : IdealImageCompatibility π (fun i => (a i, b i)) e n J)
      (hW : (J.support : Set Y) ⊆ (chartPreimage π : Set Y)),
      affineIntoOriginal π (fun i => (a i, b i)) e = j ∧
      Function.Bijective
        (originalAtSites_to_native_H0 π J (fun i => (a i, b i)) n e hπ hI hDistinct hW D) := by
  let p : Fin 10 → K × K := fun i => (a i, b i)
  let m (i : Fin 10) := originalPointX₀ (a i) (b i)
  let I := actualMarkedCenter a b
  let J := fibreWeightedIdeal π a b n
  have hC : I = ⨅ i, (m i).ker := rfl
  have hL := original_left_cartesian_through_X₀_of_parameterization π p j hLeft
  exact native_H0_jet_kernel_bijective_for_named_fibres_via_two_cartesian_arms
    π J a b n hDistinct I hC j hL k hRight
    (fun i => pullback π (m i)) (fun i => pullback.fst π (m i))
    (fun i => pullback.snd π (m i)) (fun i => IsPullback.of_hasPullback π (m i)) rfl D

end
end EPIPaperI.OriginalCanonicalMarkedFibreH0
