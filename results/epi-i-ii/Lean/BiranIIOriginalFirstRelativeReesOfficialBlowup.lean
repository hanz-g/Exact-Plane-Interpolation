import EPIActualNativeMarkedReesOfficialBlowupIso
import BiranIIOriginalFirstMarkedRangeCartesian

/-! The original first glued family is the actual official native
blowup of the literal original marked zero centre. Keep the actual
canonical affine range Rees maps and actual off support, including
the empty roster. No chosen projective embedding is needed. -/
namespace BiranII.OriginalFirstRelativeReesOfficialBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstCenterRangeReesProj reesAlgebra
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
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
open BiranII.OriginalFirstMarkedRangeCartesian
open EPI.ActualNativeMarkedReesOfficialBlowupIso


theorem actual_original_first_relative_native_blowup_iso :
    ∃ e : Zb ≅ I.blowup, e.hom ≫ I.blowupToBase = proj := by
  let U (i : ι) : (Xb).affineOpens :=
    originalFirstCenterAffineRange (v := v i) (π := π) (hv := hv i)
  let C (i : ι) : Proj (grade (I.ideal (U i))) ⟶ Zb :=
    (originalFirstRangeReesProjIso (v := v i) (π := π) (hv := hv i) (I := I)).inv ≫ leg i
  have hChart (i : ι) : IsPullback
      (Proj.toSpecCoeff (grade (I.ideal (U i))) ≫ (U i).property.isoSpec.inv)
      (C i) (U i).val.ι proj := by
    have H : IsPullback (Proj.toSpecCoeff (grade (I.ideal (U i)))) (C i)
        (U i).property.fromSpec proj :=
      actual_original_first_marked_range_cartesian
        (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
        (hI := hI) (avoid := avoid) (owns := owns) i
    refine H.of_iso (Iso.refl _) (U i).property.isoSpec.symm (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (U i).property.isoSpec_inv_ι.symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  let offTag := FirstCenterTag.off (U := Ub) (W := Wb) Wb le_rfl
  let off : (Wb).toScheme ⟶ Zb :=
    originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) offTag
  have hOff : IsPullback (𝟙 (Wb).toScheme) off (Wb).ι proj :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) offTag
  have hCover : Wb ⊔ (⨆ i, (U i).val) = ⊤ := by
    rcases isEmpty_or_nonempty ι with h₀ | hn
    · let _ : IsEmpty ι := h₀
      have hi : I = ⊤ := hI.trans (top_le_iff.mp (le_iInf fun i => isEmptyElim i))
      have hw : Wb = ⊤ := by
        apply top_le_iff.mp
        intro x _
        change x ∉ (I.support : Set ↥(Xb))
        rw [hi,Scheme.IdealSheafData.support_top]
        change x ∉ (∅ : Set ↥(Xb))
        simp
      rw [hw]
      exact top_le_iff.mp le_sup_left
    · let _ : Nonempty ι := hn
      exact actual_absolute_first_center_cover (π := π) (A := A) (v := v) (hv := hv)
        (I := I) (p := p) (hbase := hbase) (hI := hI) (owns := owns)
  have hSep : ∀ i j : ι, i ≠ j → (U i).val ⊓ (U j).val ≤ Wb := by
    intro i j hij
    let _ : Nonempty ι := ⟨i⟩
    exact actual_distinct_first_center_ranges_meet_off_support
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      hI avoid i j hij
  have hDisj : Disjoint (Wb : Set ↥(Xb)) (I.support : Set ↥(Xb)) := by
    change Disjoint ((I.support : Set ↥(Xb))ᶜ) (I.support : Set ↥(Xb))
    exact disjoint_compl_left
  obtain ⟨e,he,_hMarks⟩ := actual_native_marked_rees_iso_official_blowup
    I U Wb proj C off hChart hOff hDisj hCover hSep
  exact ⟨e,he⟩

end
end BiranII.OriginalFirstRelativeReesOfficialBlowup
