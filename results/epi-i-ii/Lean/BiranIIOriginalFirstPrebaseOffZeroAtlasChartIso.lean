import BiranIIOriginalFirstGluedStandardReesChart
import BiranIIOriginalPointedCoordinateGraph

namespace BiranII.OriginalFirstPrebaseOffZeroAtlasChartIso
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

open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram

local notation "offtag" V:arg h:arg => (FirstCenterTag.off (U := Ub) (W := Wb) V h)
local notation "offLeg" V:arg h:arg => (originalFirstGluedChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  (offtag V h))


theorem actual_original_first_prebase_off_zero_atlas_chart_iso
    (V : (Xb).Opens) (hV : V ≤ Wb) :
    let f : V.toScheme ⟶ Spec (CommRingCat.of (Polynomial k)) :=
      V.ι ≫ pullback.snd π (originalParameterProjection k)
    let β : V.toScheme ⟶ Zb := offLeg V hV
    let z := parameterZero (k := k)
    let m := pullback.fst Pu z
    ∃ e : pullback f z ≅ pullback m β,
      IsOpenImmersion (e.hom ≫ pullback.fst m β) ∧
      e.hom ≫ pullback.snd m β = pullback.fst f z ∧
      (e.hom ≫ pullback.fst m β) ≫ pullback.snd Pu z = pullback.snd f z := by
  intro f β z m
  have Hβ : IsPullback (𝟙 V.toScheme) β V.ι proj :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (offtag V hV)
  have hβO : IsOpenImmersion β :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) Hβ (inferInstance : IsOpenImmersion V.ι)
  have hβp : β ≫ proj = V.ι := Hβ.w.symm.trans (Category.id_comp _)
  have hβ : β ≫ Pu = f := by
    change β ≫ proj ≫ pullback.snd π (originalParameterProjection k) =
      V.ι ≫ pullback.snd π (originalParameterProjection k)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hβp)
  have H₀ : IsPullback (pullback.fst f z) (pullback.snd f z) f z := IsPullback.of_hasPullback f z
  have H₁ : IsPullback m (pullback.snd Pu z) Pu z := IsPullback.of_hasPullback Pu z
  have hw : (pullback.fst f z ≫ β) ≫ Pu = pullback.snd f z ≫ z :=
    (Category.assoc _ _ _).trans ((congrArg (pullback.fst f z ≫ ·) hβ).trans H₀.w)
  let l : pullback f z ⟶ pullback Pu z := H₁.lift (pullback.fst f z ≫ β) (pullback.snd f z) hw
  have hl₁ : l ≫ m = pullback.fst f z ≫ β := H₁.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd Pu z = pullback.snd f z := H₁.lift_snd _ _ _
  have Houter : IsPullback (l ≫ pullback.snd Pu z) (pullback.fst f z) z (β ≫ Pu) := by
    rw [hl₂, hβ]
    exact H₀.flip
  have H : IsPullback l (pullback.fst f z) m β := Houter.of_right hl₁ H₁.flip
  have hOl : IsOpenImmersion l := MorphismProperty.of_isPullback (P := @IsOpenImmersion) H.flip hβO
  let e : pullback f z ≅ pullback m β := H.isoPullback
  have he₁ : e.hom ≫ pullback.fst m β = l := H.isoPullback_hom_fst
  have he₂ : e.hom ≫ pullback.snd m β = pullback.fst f z := H.isoPullback_hom_snd
  refine ⟨e, ?_, he₂, ?_⟩
  · rw [he₁]
    exact hOl
  · rw [he₁]
    exact hl₂

end
end BiranII.OriginalFirstPrebaseOffZeroAtlasChartIso
