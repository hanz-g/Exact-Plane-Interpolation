import BiranIIOriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

/-! The actual prebase first exceptional E_i still lies over its original marked p_i
at scheme level. This projects the first cut, without weighted or étale hypotheses. -/
namespace BiranII.OriginalFirstPrebaseExceptionalToSurface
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


variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


local notation "uY" => (BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian.originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

theorem actual_first_prebase_exceptional_to_its_named_mark (i : ι) :
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let e : pullback uY (p i) ⟶ Zb := pullback.fst uY (p i) ≫ m₀
    let ground : pullback uY (p i) ⟶ Spec (CommRingCat.of k) := pullback.snd uY (p i)
    e ≫ toY = ground ≫ p i := by
  intro toY e ground
  let y := pullback.fst π (originalParameterProjection k)
  have hu : m₀ ≫ toY = uY := (Category.assoc m₀ proj y).symm.trans
    (actual_original_first_prebase_absolute_zero_to_surface_readback
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)).symm
  have hPB : pullback.fst uY (p i) ≫ uY = ground ≫ p i :=
    pullback.condition (f := uY) (g := p i)
  exact (Category.assoc (pullback.fst uY (p i)) m₀ toY).trans
    ((congrArg (pullback.fst uY (p i) ≫ ·) hu).trans hPB)

end
end BiranII.OriginalFirstPrebaseExceptionalToSurface
