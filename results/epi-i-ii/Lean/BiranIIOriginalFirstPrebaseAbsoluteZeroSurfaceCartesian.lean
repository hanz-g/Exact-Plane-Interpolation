import BiranIIOriginalFirstGluedStandardReesChart
import BiranIIOriginalFirstPrebaseSurfaceZeroSection

/-! The actual first absolute closed fibre is also the pullback of
the actual first blowdown by the literal zero copy of the original Y. -/
namespace BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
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
local notation "τX" => (pullback.snd π (originalParameterProjection k))


private theorem actual_zero_to_product_parameter_relation :
    (m₀ ≫ proj) ≫ τX = pullback.snd Pu z₀ ≫ z₀ := by
  exact (Category.assoc _ _ _).trans (pullback.condition (f := Pu) (g := z₀))

def originalFirstPrebaseAbsoluteZeroToSurface : pullback Pu z₀ ⟶ Y :=
  (actual_original_first_prebase_surface_zero_section_cartesian π).lift
    (m₀ ≫ proj) (pullback.snd Pu z₀)
    (actual_zero_to_product_parameter_relation
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns))

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_prebase_absolute_zero_surface_cartesian :
    IsPullback uY m₀ sY proj := by
  have Hs : IsPullback sY π τX z₀ := actual_original_first_prebase_surface_zero_section_cartesian π
  have hu₁ : uY ≫ sY = m₀ ≫ proj := Hs.lift_fst _ _ _
  have hu₂ : uY ≫ π = pullback.snd Pu z₀ := Hs.lift_snd _ _ _
  have Ho : IsPullback (uY ≫ π) m₀ z₀ (proj ≫ τX) := by
    rw [hu₂]
    change IsPullback (pullback.snd Pu z₀) m₀ z₀ Pu
    exact (IsPullback.of_hasPullback Pu z₀).flip
  exact Ho.of_right hu₁ Hs.flip

theorem actual_original_first_prebase_absolute_zero_to_surface_readback :
    uY = (m₀ ≫ proj) ≫ pullback.fst π (originalParameterProjection k) := by
  have H := actual_original_first_prebase_absolute_zero_surface_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hz : sY ≫ pullback.fst π (originalParameterProjection k) = 𝟙 Y :=
    actual_original_first_prebase_surface_zero_section_fst π
  calc
    uY = uY ≫ (sY ≫ pullback.fst π (originalParameterProjection k)) := by rw [hz, Category.comp_id]
    _ = (uY ≫ sY) ≫ pullback.fst π (originalParameterProjection k) := (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ pullback.fst π (originalParameterProjection k)) H.w

end
end BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
