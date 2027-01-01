import BiranIIOriginalFirstPhysicalRosterEntry
import BiranIIOriginalSelectedZeroFiberSurfaceLabels

/-! Read the original p_i from the selected relative section of the same
pointwise physical entry. The zero-fiber point and its comparison give
the equality without identifying different indexed choices of base. -/
namespace BiranII.OriginalFirstPhysicalRosterSurfaceReadback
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
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)


local notation "zPar" => (parameterZero (k := k))
local notation "Zzero" => (pullback Pu zPar)

open BiranII.OriginalGluedSelectedZeroFiberMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalSelectedZeroFiberSurfaceLabels
open BiranII.OriginalFirstRelativeSelectedRatioDiscrimination
open BiranII.OriginalFirstGluedRelativeSectionClosed
open BiranII.OriginalFirstTypedMarkedRelativeSection BiranII.OriginalFirstTypedMarkedRelativeGraphComparison


local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))

theorem actual_original_first_physical_roster_relative_selected_label (i : ι) (t : R) (r : R →+* k) (M : Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = zPar) :
    (Spec.map (CommRingCat.ofHom r) ≫ (originalFirstPhysicalRosterEntryRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i t r M)) ≫
        (pullback.fst Pu (mu t) ≫ (proj ≫ pullback.fst π (originalParameterProjection k))) =
      p i := by
  let K : Scheme.{u} := Spec (CommRingCat.of k)
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let C₀ : Scheme.{u} := Zzero
  let F : Scheme.{u} := pullback Pu (mu t)
  let a : K ⟶ S := Spec.map (CommRingCat.ofHom r)
  let m : S ⟶ F := originalFirstPhysicalRosterEntryRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i t r M
  let q : K ⟶ C₀ := originalFirstPhysicalRosterEntryZero (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i t r M h0
  let inc : C₀ ⟶ F := originalGluedZeroFiberToRelative (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r h0
  let b : F ⟶ Zb := pullback.fst Pu (mu t)
  let x : C₀ ⟶ Zb := pullback.fst Pu zPar
  let y : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
  let hx : (Polynomial.X : Polynomial (A i)) ∈ Jb i :=
    actual_first_center_chart_tau_mem (v := v i) (π := π) (hv := hv i) (I := I)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid i) (hI := hI) (hp := owns i)
  have hs : q ≫ inc = a ≫ m :=
    actual_original_first_physical_roster_entry_specializes (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i t r M h0
  have Hb : inc ≫ b = x := pullback.lift_fst _ _ _
  have Hlab : q ≫ (x ≫ y) = p i :=
    actual_original_selected_zero_fiber_mark_to_surface_label (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      i M.graph hx M.centerImage M.regular t M.parameter M.scalars r h0 M.labelReadback
  change (a ≫ m) ≫ (b ≫ y) = p i
  exact (congrArg (· ≫ (b ≫ y)) hs.symm).trans
    ((Category.assoc q inc (b ≫ y)).trans
      ((congrArg (q ≫ ·) ((Category.assoc inc b y).symm.trans
        (congrArg (· ≫ y) Hb))).trans Hlab))

end
end BiranII.OriginalFirstPhysicalRosterSurfaceReadback
