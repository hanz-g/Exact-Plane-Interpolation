import BiranIIOriginalFirstPrebaseRefinedPieceCover
import BiranIIFiniteIdealSheafOpenCover

/-! Detect agreement on the original coarse glued cover and then on
the genuine marked projective pieces. No dependent bind of the whole
refined cover is needed. -/
namespace BiranII.OriginalFirstPrebaseCoarseAtlasIdealExt
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open reesAlgebra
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
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))


open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram
open BiranII.OriginalFirstPrebaseRefinedPieceCover

local notation "Tb" => (ActualFirstGlueTag (π := π) (A := A) (v := v) (hv := hv) (I := I))
local notation "Cb" => (originalFirstGlueCover (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (owns := owns))
local notation "Db" => (originalFirstGlueCoverDirected (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (owns := owns) (avoid := avoid))
local notation "Gb" => (originalFirstRelativeGluingData (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (owns := owns) (avoid := avoid))

open BiranII.FiniteIdealSheafOpenCover

local notation "offtag" V:arg h:arg => (FirstCenterTag.off (U := Ub) (W := Wb) V h)
local notation "coarseLeg" t:arg => (originalFirstGluedChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t)


theorem actual_original_first_prebase_coarse_atlas_ideal_ext
    (K L : (Zb).IdealSheafData)
    (hmark : ∀ i : ι, K.comap (leg i) = L.comap (leg i))
    (hoff : ∀ (V : (Xb).Opens) (hV : V ≤ Wb),
      K.comap (coarseLeg (offtag V hV)) = L.comap (coarseLeg (offtag V hV))) :
    K = L := by
  let _ : (Cb).LocallyDirected := Db
  let d : (Cb).RelativeGluingData := Gb
  let C : (Zb).OpenCover.{max u w} := d.cover
  apply idealSheaf_ext_of_openCover_comap C K L
  intro a
  let b : Tb := a
  change K.comap (coarseLeg b) = L.comap (coarseLeg b)
  rcases b with ⟨i | ⟨V, hV⟩⟩
  · exact hmark i
  · exact hoff V hV

end
end BiranII.OriginalFirstPrebaseCoarseAtlasIdealExt
