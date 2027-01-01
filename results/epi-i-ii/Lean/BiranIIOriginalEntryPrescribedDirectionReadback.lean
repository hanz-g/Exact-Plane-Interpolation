import BiranIIOriginalEntryCanonicalMarkedDirection

/-! Actual original registered graph with prescribed tangent direction:
uniqueness of its true regular-parameter quotient identifies the exact
ratio-derived marking used by β/γ with the specified original direction. -/
namespace BiranII.OriginalEntryPrescribedDirectionReadback
open BiranII.OriginalFirstPrebaseAttachingD0
open BiranII.OriginalFirstGlobalWeightedModuleOnChart
open BiranII.OriginalFirstPrebaseAttachingTwist
open BiranII.OriginalFirstPrebaseAttachingTwist BiranII.OriginalFirstPrebaseAttachingD0
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstPrebaseAttachingProjectiveLine BiranII.OriginalAttachingNativeTwistingIso
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)


variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))



open BiranII.OriginalFirstPrebaseSurfaceZeroSection



open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian




open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen


open BiranII.OriginalFirstPrebaseExceptionalOwnMarkedRees
open BiranII.NativeReesHomogeneousCoordinates
attribute [local instance] MvPolynomial.gradedAlgebra



open BiranII.OriginalFirstPrebaseNativeExceptionalFullIdeal
open BiranII.NativeReesProjectiveAwayReadback
open HomogeneousLocalization


open BiranII.OriginalFirstPrebaseExceptionalProjectiveChartSquare
open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
open BiranII.OriginalFirstPrebaseSelectedAxisMembership
open BiranII.OriginalFirstNativeReesOverlapRatios
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.ProjectiveLabelledHyperplaneAway
open BiranII.ProjectiveLabelledHyperplaneAwayKernel BiranII.ProjectiveLabelledHyperplaneIdeal


open BiranII.OriginalFirstPrebaseAttachingHyperplaneOnAxis BiranII.OriginalFirstPrebaseAttachingHyperplaneOnTau
open BiranII.OriginalFirstPrebaseExceptionalThreeChartCover
open BiranII.FiniteIdealSheafOpenCover


open BiranII.OriginalFirstPrebaseAttachingHyperplaneIdeal
open BiranII.OriginalFirstPrebaseExceptionalProjectiveIso
open BiranII.OriginalFirstPrebaseExceptionalProjectiveOverGround
open BiranII.ProjectiveLabelledHyperplaneClosed

open BiranII.OriginalAttachingNativeTwistingIso

open BiranII.OriginalFirstPrebaseWeightedVerticalFramedOpen
open BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.NativeRegularReesGraphPivotTransport
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstGluedGraphArrow

variable {R : Type u} [CommRing R] [Algebra k R]
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (owns := owns))

open BiranII.OriginalFirstReesGraphTauLift

open BiranII.OriginalEntryCanonicalPlaneResidueRatio

open BiranII.OriginalEntryCanonicalMarkedDirection
theorem actual_original_entry_residue_direction_is_prescribed
    (i : ι) (t : R) (r : R →+* k) (M : Entry i t r)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (dir : Fin 2 → k)
    (hAxes : ∀ j, M.graph (Polynomial.C (coord (MvPolynomial.X j))) =
      M.graph Polynomial.X * algebraMap k R (dir j))
    (hr : ∀ z : k, r (algebraMap k R z) = z) :
    originalEntryResidueDirection
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i t r M coord hKer = dir := by
  funext j
  obtain ⟨b,hb,hResidue⟩ := actual_original_entry_residue_direction_ratio
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i t r M coord hKer j
  have he : b = algebraMap k R (dir j) := M.regular (hb.symm.trans (hAxes j))
  exact hResidue.symm.trans ((congrArg r he).trans (hr _))

end
end BiranII.OriginalEntryPrescribedDirectionReadback
