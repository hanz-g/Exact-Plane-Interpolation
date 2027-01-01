import BiranIIOriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! The schematic image of the original punctured surface inside the
actual total first family. Its source is the precise off-mark open of
the original absolute zero fibre, and its image stays in that fibre. -/
namespace BiranII.OriginalFirstPrebaseStrictSurfaceImage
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

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)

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
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

def originalFirstPrebaseStrictSurfaceOpen : (pullback Pu z₀).Opens :=
  uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)

local notation "strictOpen" => (originalFirstPrebaseStrictSurfaceOpen
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

def originalFirstPrebaseStrictSurfaceImageIdeal : (Zb).IdealSheafData :=
  ((strictOpen).ι ≫ m₀).ker

local notation "strictI" => (originalFirstPrebaseStrictSurfaceImageIdeal
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))


theorem actual_original_first_prebase_absolute_cut_closed : IsClosedImmersion m₀ := by
  let ev : Polynomial k →+* k := Polynomial.evalRingHom (0 : k)
  have hev : Function.Surjective ev := by
    intro a
    exact ⟨Polynomial.C a, Polynomial.eval_C⟩
  have hz : IsClosedImmersion z₀ :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom ev) hev
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (IsPullback.of_hasPullback Pu z₀).flip hz

theorem actual_original_first_prebase_strict_surface_image_quasiCompact (hProper : IsProper Pu) :
    QuasiCompact ((strictOpen).ι ≫ m₀) := by
  have hp₀ : IsProper (pullback.snd Pu z₀) :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback Pu z₀) hProper
  let _ : IsProper (pullback.snd Pu z₀) := hp₀
  let _ : IsLocallyNoetherian (pullback Pu z₀) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd Pu z₀)
  let _ : IsClosedImmersion m₀ := actual_original_first_prebase_absolute_cut_closed
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  infer_instance

theorem actual_original_first_prebase_strict_surface_image_factors_through_cut :
    ∃ lift : (strictI).subscheme ⟶ pullback Pu z₀, lift ≫ m₀ = (strictI).subschemeι := by
  let _ : IsClosedImmersion m₀ := actual_original_first_prebase_absolute_cut_closed
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hK : (m₀).ker ≤ (strictI).subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.Hom.le_ker_comp (strictOpen).ι m₀
  exact ⟨IsClosedImmersion.lift m₀ (strictI).subschemeι hK, IsClosedImmersion.lift_fac _ _ _⟩

end
end BiranII.OriginalFirstPrebaseStrictSurfaceImage
