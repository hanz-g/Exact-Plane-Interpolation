import BiranIIOriginalEntryCanonicalPlaneResidueRatio

/-! Entire original E_i, before the attaching line: original D0 fibre and the full
global vertical weighted module via the same original exceptional projective map. -/
namespace BiranII.OriginalEntryCanonicalMarkedDirection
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

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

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

include hI avoid in
/-- The normalized direction really is determined by the original
registered graph: each coordinate is divisible by the true τ-image,
and the quotient is unique by regularity. The residue at r is the
actual marked direction, with no assumption that higher-order terms vanish. -/
theorem actual_original_entry_ratio_coefficient_exists_unique
    (i : ι) (t : R) (r : R →+* k) (M : Entry i t r)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (j : Fin 2) :
    ∃! b : R, M.graph (Polynomial.C (coord (MvPolynomial.X j))) = M.graph Polynomial.X * b := by
  let F : MvPolynomial (Option (Fin 2)) k →+* Polynomial (A i) := originalFirstPrebaseCoordinateCoeff coord
  let x : Option (Fin 2) → Polynomial (A i) := fun a => F (MvPolynomial.X a)
  have hJ : Ideal.span (Set.range x) = Jb i :=
    BiranII.OriginalFirstPrebaseThreeChartCover.actual_original_first_prebase_three_generators
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i)
      (I := I) (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
  have hx : x (some j) ∈ Jb i := hJ ▸ Ideal.subset_span ⟨some j,rfl⟩
  have haxis : x (some j) = Polynomial.C (coord (MvPolynomial.X j)) :=
    actual_original_first_prebase_coordinate_axis coord j
  have hmem : M.graph (Polynomial.C (coord (MvPolynomial.X j))) ∈
      Ideal.span ({M.graph Polynomial.X} : Set R) := by
    rw [← haxis,← M.centerImage]
    exact Ideal.mem_map_of_mem M.graph hx
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp hmem
  have hb' : M.graph (Polynomial.C (coord (MvPolynomial.X j))) = M.graph Polynomial.X * b :=
    hb.symm.trans (mul_comm _ _)
  refine ⟨b,hb',?_⟩
  intro c hc
  exact M.regular (hc.symm.trans hb')

def originalEntryRatioCoefficient
    (i : ι) (t : R) (r : R →+* k) (M : Entry i t r)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (j : Fin 2) : R :=
  Classical.choose (actual_original_entry_ratio_coefficient_exists_unique
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i t r M coord hKer j)

def originalEntryResidueDirection
    (i : ι) (t : R) (r : R →+* k) (M : Entry i t r)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) (j : Fin 2) : k :=
  r (originalEntryRatioCoefficient
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i t r M coord hKer j)

theorem actual_original_entry_residue_direction_ratio
    (i : ι) (t : R) (r : R →+* k) (M : Entry i t r)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) :
    ∀ j, ∃ b : R,
      M.graph (Polynomial.C (coord (MvPolynomial.X j))) = M.graph Polynomial.X * b ∧
        r b = originalEntryResidueDirection
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i t r M coord hKer j := by
  intro j
  exact ⟨originalEntryRatioCoefficient (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i t r M coord hKer j,
    (Classical.choose_spec (actual_original_entry_ratio_coefficient_exists_unique
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i t r M coord hKer j)).1,rfl⟩
end
end BiranII.OriginalEntryCanonicalMarkedDirection
