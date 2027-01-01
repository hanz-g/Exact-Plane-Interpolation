import BiranIIOriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

/-! Over the complement of the same original p_i, the exact absolute
first central fibre projects isomorphically to the original surface.
No global identification of the strict-transform component is needed. -/
namespace BiranII.OriginalFirstPrebaseAbsoluteZeroOffMarksIso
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
open BiranII.OriginalFirstCenterRelativeSourceDiagram

local notation "offTag" => (FirstCenterTag.off (U := Ub) (W := Wb) Wb le_rfl)
local notation "offβ" => (originalFirstGluedChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) offTag)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))


theorem actual_original_first_prebase_absolute_zero_off_marks_iso :
    let U : Y.Opens := sY ⁻¹ᵁ Wb
    IsIso (uY ∣_ U) ∧ (U : Set ↥Y) = (⋃ i, Set.range (p i))ᶜ := by
  intro U
  have Habs : IsPullback uY m₀ sY proj :=
    actual_original_first_prebase_absolute_zero_surface_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  let W : (Xb).Opens := Wb
  let β : W.toScheme ⟶ Zb := offβ
  have Hβ : IsPullback (𝟙 W.toScheme) β W.ι proj :=
    actual_original_first_glued_chart_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) offTag
  have hβ : β ≫ proj = W.ι := Hβ.w.symm.trans (Category.id_comp _)
  let r : U.toScheme ⟶ W.toScheme := sY ∣_ W
  have hr : r ≫ W.ι = U.ι ≫ sY := morphismRestrict_ι sY W
  have hc : U.ι ≫ sY = (r ≫ β) ≫ proj :=
    ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hβ).trans hr)).symm
  let γ : U.toScheme ⟶ pullback Pu z₀ := Habs.lift U.ι (r ≫ β) hc
  have hγ₁ : γ ≫ uY = U.ι := Habs.lift_fst _ _ _
  have hγ₂ : γ ≫ m₀ = r ≫ β := Habs.lift_snd _ _ _
  have Hr : IsPullback r (𝟙 U.toScheme) (𝟙 W.toScheme) r := IsPullback.of_id_snd
  have Houter : IsPullback (γ ≫ m₀) (𝟙 U.toScheme) proj (U.ι ≫ sY) := by
    rw [hγ₂, ← hr]
    exact Hr.paste_horiz Hβ.flip
  have H : IsPullback γ (𝟙 U.toScheme) uY U.ι :=
    Houter.of_right (hγ₁.trans (Category.id_comp _).symm) Habs.flip
  have Hres := isPullback_morphismRestrict uY U
  let e : U.toScheme ≅ (uY ⁻¹ᵁ U).toScheme := H.flip.isoIsPullback _ _ Hres
  have he : e.hom ≫ (uY ∣_ U) = 𝟙 U.toScheme := IsPullback.isoIsPullback_hom_fst _ _ H.flip Hres
  have hrIso : (uY ∣_ U) = e.inv := (cancel_epi e.hom).mp (he.trans e.hom_inv_id.symm)
  have huIso : IsIso (uY ∣_ U) := hrIso.symm ▸ (inferInstance : IsIso e.inv)
  exact ⟨huIso, actual_original_first_prebase_zero_preimage_off_support π p hbase I hI⟩

end
end BiranII.OriginalFirstPrebaseAbsoluteZeroOffMarksIso
