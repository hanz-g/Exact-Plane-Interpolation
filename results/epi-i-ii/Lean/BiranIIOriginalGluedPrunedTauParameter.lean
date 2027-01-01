import BiranIIOriginalGluedPrunedTauParameterLeft
import BiranIIOriginalNativePrunedTauParameterRight

namespace BiranII.OriginalGluedPrunedTauParameter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))


open BiranII.OriginalFirstGluedPhysicalTauChart
open BiranII.OriginalNativePrunedReesRestriction


local notation "Hn" i:arg => (Ideal.affineBlowup (Jb i)
  (Polynomial.X : Polynomial (A i)) (Localization.Away (Polynomial.X : Polynomial (A i))))
local notation "Nn" i:arg d:arg => (Localization.Away
  (algebraMap (Polynomial (A i)) (Hn i) (Polynomial.C d)))


open BiranII.OriginalGluedPrunedTauOpen BiranII.OriginalFirstGluedRelativeGraphSection

open BiranII.OriginalGluedPrunedTauParameterLeg BiranII.OriginalGluedPrunedTauParameterLeft
open BiranII.OriginalNativePrunedTauParameterRight BiranII.OriginalNativeTauTensorForward
open BiranII.OriginalNativePrunedTauRatioCartesian

/-- Fix the original left arrow before introducing the ratio-side algebra
and its unrelated instance. The right arrow is the same native ratio map
with its original ring homomorphism bundled at the expected source. -/
theorem actual_original_glued_pruned_tau_parameter
    (i : ι) (d : A i) (hτ : (Polynomial.X : Polynomial (A i)) ∈ Jb i) :
    let left := originalGluedPrunedTauToParameter (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      (i := i) (hτ := hτ) (d := d)
    ∀ (coord : AxisPolynomial k →ₐ[k] A i)
      (ha : ∀ b : Fin 2, Polynomial.C (coord (MvPolynomial.X b)) ∈ Jb i)
      [_hA : Algebra (AxisPolynomial k) (Localization.Away d)]
      (_hD : algebraMap (AxisPolynomial k) (Localization.Away d) =
        (algebraMap (A i) (Localization.Away d)).comp coord.toRingHom),
      let q : CommRingCat.of (RelativeRatios k) ⟶ CommRingCat.of (Nn i d) :=
        @CommRingCat.ofHom (RelativeRatios k) (Nn i d) _ _ (BiranII.OriginalNativeTauTensorReverse.nativeTensorRatioCoeff (Jb i) d coord ha)
      let c : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of (RelativeRatios k) :=
        CommRingCat.ofHom MvPolynomial.C
      left = Spec.map q ≫ Spec.map c := by
  intro left
  have hL := actual_original_glued_pruned_tau_parameter_left (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    (i := i) (hτ := hτ) (d := d)
  intro coord ha hA hD q c
  have hR := actual_original_native_pruned_tau_ratio_parameter_right (Jb i) d coord ha hD
  exact hL.trans hR.symm

end
end BiranII.OriginalGluedPrunedTauParameter
