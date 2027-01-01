import BiranIIOriginalFirstPrebaseStrictSurfaceImage
import BiranIIReesCutRestrictedImage

/-! The original strict surface equals the entire original zero fibre
on each exact off-support identity chart. -/
namespace BiranII.OriginalFirstPrebaseStrictSurfaceOnOffChart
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
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)





open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage

open BiranII.ReesCutRestrictedImage


open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram

local notation "offtag" V:arg h:arg => (FirstCenterTag.off (U := Ub) (W := Wb) V h)
local notation "offLeg" V:arg h:arg => (originalFirstGluedChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  (offtag V h))

theorem actual_original_first_prebase_strict_surface_on_off_chart
    (hProper : IsProper Pu) (V : (Xb).Opens) (hV : V ≤ Wb) :
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    ((U.ι ≫ m₀).ker).comap (offLeg V hV) = (m₀).ker.comap (offLeg V hV) := by
  intro U
  let β : V.toScheme ⟶ Zb := offLeg V hV
  let C := pullback β m₀
  let j : C ⟶ V.toScheme := pullback.fst β m₀
  let ℓ : C ⟶ pullback Pu z₀ := pullback.snd β m₀
  have Hcut : IsPullback j ℓ β m₀ := IsPullback.of_hasPullback β m₀
  have Hβ : IsPullback (𝟙 V.toScheme) β V.ι proj :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) (offtag V hV)
  let _ : IsOpenImmersion β := MorphismProperty.of_isPullback (P := @IsOpenImmersion) Hβ
    (inferInstance : IsOpenImmersion V.ι)
  have hβ : β ≫ proj = V.ι := Hβ.w.symm.trans (Category.id_comp _)
  have HY : IsPullback uY m₀ sY proj :=
    actual_original_first_prebase_absolute_zero_surface_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hc : ℓ ≫ (uY ≫ sY) = j ≫ V.ι := by
    calc
      ℓ ≫ (uY ≫ sY) = ℓ ≫ (m₀ ≫ proj) := congrArg (ℓ ≫ ·) HY.w
      _ = (ℓ ≫ m₀) ≫ proj := (Category.assoc _ _ _).symm
      _ = (j ≫ β) ≫ proj := congrArg (· ≫ proj) Hcut.w.symm
      _ = j ≫ V.ι := (Category.assoc _ _ _).trans (congrArg (j ≫ ·) hβ)
  have hTop : ℓ ⁻¹ᵁ U = ⊤ := by
    have he : ℓ ⁻¹ᵁ U = (ℓ ≫ (uY ≫ sY)) ⁻¹ᵁ Wb := by
      change ℓ ⁻¹ᵁ (uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)) = _
      rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
    rw [he, hc]
    apply top_unique
    intro z _
    change (j ≫ V.ι) z ∈ Wb
    rw [Scheme.Hom.comp_apply]
    exact hV (j z).property
  let _ : QuasiCompact (U.ι ≫ m₀) :=
    actual_original_first_prebase_strict_surface_image_quasiCompact (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper
  have hR : Scheme.Hom.opensRange (𝟙 C) = ℓ ⁻¹ᵁ U :=
    (Scheme.Hom.opensRange_of_isIso (𝟙 C)).trans hTop.symm
  have hEq : ((U.ι ≫ m₀).ker).comap β = (𝟙 C ≫ j).ker :=
    cut_image_comap_eq_of_same_open_range j ℓ β m₀ U (𝟙 C) Hcut hR
  let _ : IsClosedImmersion m₀ := actual_original_first_prebase_absolute_cut_closed (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  change ((U.ι ≫ m₀).ker).comap β = (m₀).ker.comap β
  rw [hEq, Category.id_comp]
  exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion m₀ β

end
end BiranII.OriginalFirstPrebaseStrictSurfaceOnOffChart
