import BiranIIOriginalGluedSelectedZeroFiberMark

/-! An entry in the actual finite marked family is registered in its
specific original Rees chart. The common parameter ring R is kept
opaque to this indexing step; its physical graph/readbacks are supplied
pointwise rather than re-elaborated by a dependent ring reindex. -/
namespace BiranII.OriginalFirstPhysicalRosterEntry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPointedCoordinateGraph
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

open BiranII.OriginalFirstGluedGraphArrow

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)

local notation "sec" => (originalGluedRelativeGraphSection (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "zPar" => (parameterZero (k := k))
local notation "Zzero" => (pullback Pu zPar)

open BiranII.OriginalGluedSelectedZeroFiberMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open BiranII.OriginalFirstGluedRelativeSectionClosed
open BiranII.OriginalFirstTypedMarkedRelativeSection BiranII.OriginalFirstTypedMarkedRelativeGraphComparison
local notation "label" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


set_option linter.dupNamespace false in
structure OriginalFirstPhysicalRosterEntry (i : ι) (t : R) (r : R →+* k) where
  graph : Polynomial (A i) →+* R
  centerImage : (Jb i).map graph = Ideal.span ({graph Polynomial.X} : Set R)
  regular : IsLeftRegular (graph Polynomial.X)
  parameter : graph Polynomial.X = t
  scalars : ∀ z : k, graph (Polynomial.C (algebraMap k (A i) z)) = algebraMap k R z
  labelReadback : RingHom.comp r (RingHom.comp graph Polynomial.C) = (label i).toRingHom

local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))

def originalFirstPhysicalRosterEntryRelative (i : ι) (t : R) (r : R →+* k) (M : Entry i t r) :
    Spec (CommRingCat.of R) ⟶ pullback Pu (mu t) :=
  let hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i := actual_first_center_chart_tau_mem (v := v i) (π := π) (hv := hv i) (I := I)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid i) (hI := hI) (hp := owns i)
  sec i M.graph hx M.centerImage M.regular t M.parameter M.scalars

def originalFirstPhysicalRosterEntryZero (i : ι) (t : R) (r : R →+* k) (M : Entry i t r) (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) :
    Spec (CommRingCat.of k) ⟶ Zzero :=
  let hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i := actual_first_center_chart_tau_mem (v := v i) (π := π) (hv := hv i) (I := I)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid i) (hI := hI) (hp := owns i)
  originalGluedRelativeSelectedZeroFiberMark (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    i M.graph hx M.centerImage M.regular t M.parameter M.scalars r h0

theorem actual_original_first_physical_roster_entry_specializes (i : ι) (t : R) (r : R →+* k) (M : Entry i t r) (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) :
    ((originalFirstPhysicalRosterEntryZero (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i t r M h0)) ≫
        (originalGluedZeroFiberToRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r h0) =
      Spec.map (CommRingCat.ofHom r) ≫ (originalFirstPhysicalRosterEntryRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i t r M) := by
  let hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i := actual_first_center_chart_tau_mem (v := v i) (π := π) (hv := hv i) (I := I)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid i) (hI := hI) (hp := owns i)
  exact actual_original_glued_selected_zero_fiber_mark_agrees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
    i M.graph hx M.centerImage M.regular t M.parameter M.scalars r h0

theorem actual_original_first_physical_roster_entry_closed [IsSeparated π] (i : ι) (t : R) (r : R →+* k) (M : Entry i t r) (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) :
    IsClosedImmersion (originalFirstPhysicalRosterEntryRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i t r M) ∧ IsClosedImmersion (originalFirstPhysicalRosterEntryZero (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i t r M h0) := by
  let hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i := actual_first_center_chart_tau_mem (v := v i) (π := π) (hv := hv i) (I := I)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid i) (hI := hI) (hp := owns i)
  exact ⟨actual_original_glued_relative_graph_closed (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i M.graph hx M.centerImage M.regular t M.parameter M.scalars,
    actual_original_selected_zero_fiber_mark_closed (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i M.graph hx M.centerImage M.regular t M.parameter M.scalars r h0⟩

end
end BiranII.OriginalFirstPhysicalRosterEntry
