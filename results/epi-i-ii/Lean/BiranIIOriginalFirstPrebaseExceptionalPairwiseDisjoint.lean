import BiranIIOriginalFirstPrebaseExceptionalSupport
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Distinct original exceptional components have empty true intersection;
this excludes multi-exceptional crossings in the same zero family. -/
namespace BiranII.OriginalFirstPrebaseExceptionalPairwiseDisjoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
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

local notation "Xb" => (pullback π (originalParameterProjection k))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


open BiranII.OriginalFirstPrebaseExceptionalFibre

open BiranII.OriginalFirstPrebaseStrictSurfaceImage

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)

open BiranII.OriginalFirstPrebaseExceptionalSupport

theorem actual_original_first_prebase_exceptional_supports_disjoint (i j : ι) (hij : j ≠ i) :
    Disjoint (((emb i).ker.support : Set ↥(Zb))) (((emb j).ker.support : Set ↥(Zb))) := by
  apply Set.disjoint_left.mpr
  intro z hi hj
  obtain ⟨a, ha⟩ := actual_original_first_prebase_exceptional_support_projects_to_label
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i z hi
  obtain ⟨b, hb⟩ := actual_original_first_prebase_exceptional_support_projects_to_label
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) j z hj
  let rY : Xb ⟶ Y := pullback.fst π (originalParameterProjection k)
  have hmi : (mark i) ≫ rY = p i := pullback.lift_fst _ _ _
  have hmj : (mark j) ≫ rY = p j := pullback.lift_fst _ _ _
  have hPoint : p i a = p j b := by
    calc
      p i a = rY ((mark i) a) :=
        (congrArg (fun (m : Spec (CommRingCat.of k) ⟶ Y) => m a) hmi).symm.trans
          (Scheme.Hom.comp_apply (mark i) rY a)
      _ = rY ((mark j) b) := congrArg rY (ha.trans hb.symm)
      _ = p j b :=
        (Scheme.Hom.comp_apply (mark j) rY b).symm.trans
          (congrArg (fun (m : Spec (CommRingCat.of k) ⟶ Y) => m b) hmj)
  exact Set.disjoint_left.mp (avoid i j hij) (owns i ⟨a, rfl⟩) ⟨b, hPoint.symm⟩

theorem actual_original_first_prebase_exceptional_pair_pullback_empty (i j : ι) (hij : j ≠ i) :
    IsEmpty ↥(pullback (emb i) (emb j)) := by
  apply Scheme.isEmpty_pullback_iff.mpr
  exact (Set.disjoint_left.mpr (fun _ ha hb =>
    Set.disjoint_left.mp (actual_original_first_prebase_exceptional_supports_disjoint
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i j hij)
      ((emb i).range_subset_ker_support ha) ((emb j).range_subset_ker_support hb)))

end
end BiranII.OriginalFirstPrebaseExceptionalPairwiseDisjoint
