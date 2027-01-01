import BiranIIOriginalFirstPrebaseAbsoluteZeroOffMarksIso
import BiranIIOriginalFirstPrebaseStrictSurfaceImage

/-! The actual original strict surface image over the genuine off-mark
open is the identical old surface open, as a Cartesian square, not
just an equality of underlying point sets. -/
namespace BiranII.OriginalFirstPrebaseStrictNativeOffChart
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
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstCenterRelativeSourceDiagram

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))


open BiranII.OriginalFirstPrebaseAbsoluteZeroOffMarksIso BiranII.OriginalFirstPrebaseStrictSurfaceImage

local notation "Ipre" => (originalFirstPrebaseStrictSurfaceImageIdeal
  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_prebase_strict_native_off_chart :
    let U : Y.Opens := sY ⁻¹ᵁ Wb
    let u : (Ipre).subscheme ⟶ Y := (Ipre).subschemeι ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    ∃ b : U.toScheme ⟶ (Ipre).subscheme,
      IsPullback (𝟙 U.toScheme) b U.ι u ∧ IsOpenImmersion b ∧
        (U : Set ↥Y) = (⋃ i, Set.range (p i))ᶜ := by
  intro U u
  let V := uY ⁻¹ᵁ U
  let r : V.toScheme ⟶ U.toScheme := uY ∣_ U
  obtain ⟨hr,hU⟩ := actual_original_first_prebase_absolute_zero_off_marks_iso
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  let _ : IsIso r := hr
  let γ : V.toScheme ⟶ Zb := V.ι ≫ m₀
  let s : V.toScheme ⟶ (Ipre).subscheme := γ.toImage
  have hs : s ≫ (Ipre).subschemeι = γ := γ.toImage_imageι
  obtain ⟨l,hl⟩ := actual_original_first_prebase_strict_surface_image_factors_through_cut
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  let _ : IsClosedImmersion m₀ := actual_original_first_prebase_absolute_cut_closed
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  let _ : IsClosedImmersion (l ≫ m₀) := by rw [hl]; infer_instance
  let _ : IsClosedImmersion l := IsClosedImmersion.of_comp_isClosedImmersion l m₀
  have hsl : s ≫ l = V.ι := by
    apply (cancel_mono m₀).mp
    rw [Category.assoc,hl,hs]
  have H : IsPullback s (𝟙 V.toScheme) l V.ι :=
    IsPullback.of_vert_isIso_mono ⟨hsl.trans (Category.id_comp _).symm⟩
  let _ : IsOpenImmersion s := MorphismProperty.of_isPullback (P := @IsOpenImmersion) H.flip
    (inferInstance : IsOpenImmersion V.ι)
  let b : U.toScheme ⟶ (Ipre).subscheme := inv r ≫ s
  let _ : IsOpenImmersion b := by change IsOpenImmersion (inv r ≫ s); infer_instance
  let pY := pullback.fst π (originalParameterProjection k)
  have hY : uY = (m₀ ≫ proj) ≫ pY :=
    actual_original_first_prebase_absolute_zero_to_surface_readback
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  have hu : l ≫ uY = u := by
    change l ≫ uY = (Ipre).subschemeι ≫ (proj ≫ pY)
    rw [hY]
    calc
      _ = (l ≫ m₀) ≫ (proj ≫ pY) := by simp only [Category.assoc]
      _ = _ := congrArg (· ≫ (proj ≫ pY)) hl
  have hRes : r ≫ U.ι = V.ι ≫ uY := morphismRestrict_ι uY U
  have hProj : b ≫ u = U.ι := by
    calc
      b ≫ u = (inv r ≫ s) ≫ (l ≫ uY) := congrArg (b ≫ ·) hu.symm
      _ = inv r ≫ ((s ≫ l) ≫ uY) := by simp only [Category.assoc]
      _ = inv r ≫ (V.ι ≫ uY) := congrArg (fun g => inv r ≫ (g ≫ uY)) hsl
      _ = inv r ≫ (r ≫ U.ι) := congrArg (inv r ≫ ·) hRes.symm
      _ = U.ι := by rw [IsIso.inv_hom_id_assoc]
  let f : pullback l V.ι ⟶ (Ipre).subscheme := pullback.fst l V.ι
  let _ : IsOpenImmersion f := inferInstance
  have hRangeEq : s.opensRange = (H.isoPullback.hom ≫ f).opensRange := by
    apply TopologicalSpace.Opens.ext
    exact congrArg (fun m : V.toScheme ⟶ (Ipre).subscheme => Set.range m)
      H.isoPullback_hom_fst.symm
  have hR : s.opensRange = l ⁻¹ᵁ V := by
    calc
      _ = (H.isoPullback.hom ≫ f).opensRange := hRangeEq
      _ = f.opensRange := Scheme.Hom.opensRange_comp_of_isIso H.isoPullback.hom f
      _ = _ := by
        change (pullback.fst l V.ι).opensRange = l ⁻¹ᵁ V
        rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Opens.opensRange_ι]
  have hRb : u ⁻¹ᵁ U = b.opensRange := by
    change u ⁻¹ᵁ U = (inv r ≫ s).opensRange
    rw [← hu,Scheme.Hom.comp_preimage,Scheme.Hom.opensRange_comp_of_isIso,hR]
  refine ⟨b,?_,inferInstance,hU⟩
  exact IsOpenImmersion.isPullback (𝟙 U.toScheme) b U.ι u
    (hProj.trans (Category.id_comp _).symm) (by simpa only [Scheme.Opens.opensRange_ι] using hRb)

end
end BiranII.OriginalFirstPrebaseStrictNativeOffChart
