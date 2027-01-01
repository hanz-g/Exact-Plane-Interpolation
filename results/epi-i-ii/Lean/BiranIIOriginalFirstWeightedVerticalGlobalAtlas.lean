import BiranIIOriginalFirstGlobalWeightedExceptionalIdeal
import BiranIIRegularPrincipalIdealOpenCover
import BiranIIWeightedHorizontalComplement

/-! The actual first weighted vertical ideal is marked-locally the native exceptional power and
identically the unit off center. This uses the genuine first chart cover, including arbitrary
off opens. -/
namespace BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex BiranII.OriginalFirstCenterRelativeBase
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstGlobalWeightedExceptionalIdeal
open BiranII.OriginalFirstNativeExceptionalIdealSheaf BiranII.RegularPrincipalIdealOpenCover
open BiranII.WeightedHorizontalComplement BiranII.NativeExceptionalRegularPrincipalAtlas
open EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry BigOperators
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

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "Tb" => (ActualFirstGlueTag (π := π) (A := A) (v := v) (hv := hv) (I := I))
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "Cb" => (originalFirstGlueCover (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (owns := owns))
local notation "Db" => (originalFirstGlueCoverDirected (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (owns := owns) (avoid := avoid))
local notation "Gb" => (originalFirstRelativeGluingData (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" b:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) b)
local notation "label" i:arg =>
  (Scheme.Hom.ker (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i))

theorem actual_original_first_weighted_vertical_global_atlas
    (s : Finset ι) (weight : ι → ℕ) :
    RegularPrincipalAroundEveryPoint
      (∏ b ∈ s, ((label b).comap proj) ^ weight b) := by
  classical
  let _ : (Cb).LocallyDirected := Db
  let G : (Cb).RelativeGluingData := Gb
  let CV : (Zb).OpenCover := G.cover
  let Jw : (Zb).IdealSheafData := ∏ b ∈ s, ((label b).comap proj) ^ weight b
  have hMarked (i : ι) :
      Jw.comap (leg (FirstCenterTag.marked (U := Ub) (W := Wb) i)) =
        firstNativeExceptionalIdealSheaf (Jb i) ^ (if i ∈ s then weight i else 0) := by
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      exact actual_first_weighted_exceptional_ideal_on_original_marked_rees
        (π := π) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) s weight i hi
    · rw [ite_eq_right hi, pow_zero]
      unfold Jw
      rw [Scheme.IdealSheafData.comap_prod]
      simp only [Scheme.IdealSheafData.comap_pow]
      apply Finset.prod_eq_one
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [actual_first_other_labelled_exceptional_ideal_on_rees
        (π := π) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i j hji]
      simp only [← Scheme.IdealSheafData.one_eq_top, one_pow]
  have hOff (T : (Xb).Opens) (hT : T ≤ Wb) :
      Jw.comap (leg (FirstCenterTag.off (U := Ub) (W := Wb) T hT)) = ⊤ := by
    let a : Tb := FirstCenterTag.off T hT
    let l : T.toScheme ⟶ Zb := leg a
    have hA : l ≫ proj = T.ι := by
      have hS := actual_original_first_glued_chart_cartesian
        (π := π) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) a
      have hComm := hS.w
      change 𝟙 T.toScheme ≫ T.ι = l ≫ proj at hComm
      exact hComm.symm.trans (Category.id_comp _)
    have hComap : Jw = (∏ b ∈ s, (label b) ^ weight b).comap proj := by
      rw [Scheme.IdealSheafData.comap_prod]
      simp only [Jw, Scheme.IdealSheafData.comap_pow]
    change Jw.comap l = _
    rw [hComap, ← Scheme.IdealSheafData.comap_comp, hA]
    apply original_weighted_ideals_on_center_complement
    rw [← hI]
    exact top_unique (fun x _ => hT x.property)
  apply regular_principal_ideal_of_actual_open_cover CV Jw
  intro tag
  change Tb at tag
  rcases tag with ⟨i | T⟩
  · change RegularPrincipalAroundEveryPoint
      (Jw.comap (leg (FirstCenterTag.marked (U := Ub) (W := Wb) i)))
    rw [hMarked]
    let J := Jb i
    let x : J → Polynomial (A i) := Subtype.val
    have hx (j : J) : x j ∈ J := j.property
    have hJ : Ideal.span (Set.range x) = J := by
      apply le_antisymm
      · exact Ideal.span_le.mpr (by rintro t ⟨a, rfl⟩; exact a.property)
      · intro t ht
        exact Ideal.subset_span ⟨⟨t,ht⟩,rfl⟩
    exact native_exceptional_power_regular_principal_atlas J x hx hJ _
  · change RegularPrincipalAroundEveryPoint
      (Jw.comap (leg (FirstCenterTag.off (U := Ub) (W := Wb) T.val T.property)))
    rw [hOff]
    exact top_ideal_has_regular_principal_atlas T.val.toScheme

end
end BiranII.OriginalFirstWeightedVerticalGlobalAtlas
