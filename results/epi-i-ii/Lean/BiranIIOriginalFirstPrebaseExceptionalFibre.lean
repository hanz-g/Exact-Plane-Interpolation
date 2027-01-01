import BiranIIOriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The actual exceptional fibre at the same labelled p_i, inside
the actual first absolute zero fibre. It is also the labelled fibre
of the literal full first blowdown over (p_i,0). -/
namespace BiranII.OriginalFirstPrebaseExceptionalFibre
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

local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


theorem actual_original_first_prebase_exceptional_fibre_closed (i : ι) :
    IsClosedImmersion (pullback.fst uY (p i)) := by
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hp : IsClosedImmersion (p i) := isClosedImmersion_of_comp_eq_id π (p i) (hbase i)
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (IsPullback.of_hasPullback uY (p i)).flip hp

theorem actual_original_first_prebase_exceptional_fibre_cartesian (i : ι) :
    IsPullback (pullback.fst uY (p i) ≫ m₀) (pullback.snd uY (p i)) proj (mark i) := by
  have H0 : IsPullback (pullback.fst uY (p i)) (pullback.snd uY (p i)) uY (p i) :=
    IsPullback.of_hasPullback uY (p i)
  have H1 : IsPullback m₀ uY proj sY :=
    (actual_original_first_prebase_absolute_zero_surface_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)).flip
  rw [← actual_original_zero_roster_mark_is_surface_section π p hbase i]
  exact H0.paste_horiz H1

theorem actual_original_first_prebase_exceptional_fibre_same_label_iso (i : ι) :
    ∃ e : pullback uY (p i) ≅ pullback proj (mark i),
      e.hom ≫ pullback.fst proj (mark i) = pullback.fst uY (p i) ≫ m₀ ∧
      e.hom ≫ pullback.snd proj (mark i) = pullback.snd uY (p i) := by
  have H := actual_original_first_prebase_exceptional_fibre_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i
  exact ⟨H.isoPullback, H.isoPullback_hom_fst, H.isoPullback_hom_snd⟩

end
end BiranII.OriginalFirstPrebaseExceptionalFibre
