import BiranIIOriginalFirstPrebaseOffZeroAtlasChartIso
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The actual off-mark zero chart of the original first fibre is smooth
of dimension two over k by the literal base change of the original
smooth surface projection. The same atlas iso and all arrows are retained. -/
namespace EPI.ActualOriginalFirstOffZeroChartSmooth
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

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram

local notation "offtag" V:arg h:arg => (FirstCenterTag.off (U := Ub) (W := Wb) V h)
local notation "offLeg" V:arg h:arg => (originalFirstGluedChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  (offtag V h))



open BiranII.OriginalFirstPrebaseOffZeroAtlasChartIso

theorem actual_original_first_off_zero_chart_smooth
    (hY : SmoothOfRelativeDimension 2 π)
    (V : (Xb).Opens) (hV : V ≤ Wb) :
    let f : V.toScheme ⟶ Spec (CommRingCat.of (Polynomial k)) :=
      V.ι ≫ pullback.snd π (originalParameterProjection k)
    let β : V.toScheme ⟶ Zb := offLeg V hV
    let z := parameterZero (k := k)
    let m := pullback.fst Pu z
    ∃ e : pullback f z ≅ pullback m β,
      IsOpenImmersion (e.hom ≫ pullback.fst m β) ∧
      e.hom ≫ pullback.snd m β = pullback.fst f z ∧
      (e.hom ≫ pullback.fst m β) ≫ pullback.snd Pu z = pullback.snd f z ∧
      SmoothOfRelativeDimension 2 ((e.hom ≫ pullback.fst m β) ≫ pullback.snd Pu z) := by
  intro f β z m
  obtain ⟨e, hOpen, hβ, hg⟩ := actual_original_first_prebase_off_zero_atlas_chart_iso
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) V hV
  let _ : SmoothOfRelativeDimension 2 π := hY
  let _ : SmoothOfRelativeDimension 2 (pullback.snd π (originalParameterProjection k)) :=
    inferInstance
  let _ : SmoothOfRelativeDimension 0 V.ι := inferInstance
  let _ : SmoothOfRelativeDimension 2 f :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 2)
      (V.ι ≫ pullback.snd π (originalParameterProjection k)))
  have hCut : SmoothOfRelativeDimension 2 (pullback.snd f z) := inferInstance
  exact ⟨e, hOpen, hβ, hg, hg.symm ▸ hCut⟩

end
end EPI.ActualOriginalFirstOffZeroChartSmooth
