import BiranIIOriginalFirstPrebaseExceptionalOtherUnit
import BiranIIOriginalFirstPrebaseStrictSurfaceOnOffChart
import BiranIIFiniteIdealSheafOpenCover

/-! Finite original labels: only the own exception survives on a marked
chart, and all exceptions disappear on each true off-support chart. -/
namespace BiranII.OriginalFirstPrebaseFiniteUnionOnNativeChart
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
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))


open BiranII.OriginalFirstPrebaseExceptionalFibre

open BiranII.OriginalFirstPrebaseStrictSurfaceImage

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)

open BiranII.OriginalFirstPrebaseExceptionalSupport
open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram

local notation "offtag" V:arg h:arg => (FirstCenterTag.off (U := Ub) (W := Wb) V h)
local notation "offLeg" V:arg h:arg => (originalFirstGluedChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  (offtag V h))


open BiranII.OriginalFirstPrebaseExceptionalOtherUnit
open BiranII.OriginalFirstPrebaseStrictSurfaceOnOffChart
open BiranII.FiniteIdealSheafOpenCover

local notation "strictI" => (originalFirstPrebaseStrictSurfaceImageIdeal (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "finiteI" => (strictI ⊓ ⨅ j : ι, Scheme.Hom.ker (emb j))

theorem actual_original_first_prebase_finite_union_on_own_chart
    (i : ι) {x : Polynomial (A i)} (hx : x ∈ Jb i)
    (h : (m₀).ker.comap (std i hx) =
      (strictI).comap (std i hx) ⊓ ((emb i).ker).comap (std i hx)) :
    (m₀).ker.comap (std i hx) = (finiteI).comap (std i hx) := by
  let β := std i hx
  let _ : IsOpenImmersion β :=
    actual_original_first_glued_standard_rees_open (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hx
  have hInf : (⨅ j : ι, ((emb j).ker).comap β) = ((emb i).ker).comap β := by
    refine le_antisymm (iInf_le _ i) (le_iInf fun j => ?_)
    by_cases hj : j = i
    · subst j
      exact le_rfl
    · rw [show ((emb j).ker).comap β = ⊤ from
        actual_original_first_prebase_other_exceptional_ideal_is_unit (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i j hj hx]
      exact le_top
  change (m₀).ker.comap β = (finiteI).comap β
  rw [finite_idealSheaf_open_comap_inf, hInf]
  exact h

theorem actual_original_first_prebase_finite_union_on_off_chart
    (hProper : IsProper Pu) (V : (Xb).Opens) (hV : V ≤ Wb) :
    (m₀).ker.comap (offLeg V hV) = (finiteI).comap (offLeg V hV) := by
  let β : V.toScheme ⟶ Zb := offLeg V hV
  have Hβ : IsPullback (𝟙 V.toScheme) β V.ι proj :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) (offtag V hV)
  let _ : IsOpenImmersion β := MorphismProperty.of_isPullback (P := @IsOpenImmersion) Hβ
    (inferInstance : IsOpenImmersion V.ι)
  have hInf : (⨅ j : ι, ((emb j).ker).comap β) = ⊤ := by
    apply top_unique
    apply le_iInf
    intro j
    rw [show ((emb j).ker).comap β = ⊤ from
      actual_original_first_prebase_off_exceptional_ideal_is_unit (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) V hV j]
  change (m₀).ker.comap β = (finiteI).comap β
  rw [finite_idealSheaf_open_comap_inf, hInf, inf_top_eq]
  exact (actual_original_first_prebase_strict_surface_on_off_chart
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper V hV).symm

end
end BiranII.OriginalFirstPrebaseFiniteUnionOnNativeChart
