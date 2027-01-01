import BiranIIOriginalFirstPrebaseAbsoluteZeroOffMarksIso

/-! The actual original first Rees family is unchanged by blowing up
after any base change disjoint from the actual parameter-zero subset.
The proof uses its true tagged off-support chart and original center
support, not any new blowup or assumed generic model. -/
namespace BiranII.OriginalFirstReesAwayParameterBaseChange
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


open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "τX" => (pullback.snd π (originalParameterProjection k))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstCenterRelativeSourceDiagram

local notation "offTag" => (FirstCenterTag.off (U := Ub) (W := Wb) Wb le_rfl)
local notation "offβ" => (originalFirstGluedChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) offTag)



open BiranII.OriginalFiniteSurfaceCenterSupport
theorem actual_original_first_rees_basechange_away_parameter_isIso
    [Nonempty ι] {T : Scheme.{u}} (q : T ⟶ Xb)
    (hAway : Disjoint (Set.range (q ≫ τX)) (Set.range z₀)) :
    IsIso (pullback.snd proj q) := by
  let W : (Xb).Opens := Wb
  let β : W.toScheme ⟶ Zb := offβ
  have Hβ : IsPullback (𝟙 W.toScheme) β W.ι proj :=
    actual_original_first_glued_chart_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) offTag
  have hCtr : (I.support : Set ↥(Xb)) =
      ⋃ i, Set.range (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i) :=
    actual_original_finite_surface_center_support (π := π) (p := p) (hbase := hbase) I hI
  have hRange : Set.range q ⊆ Set.range W.ι := by
    rintro x ⟨a,rfl⟩
    apply Scheme.Hom.mem_opensRange.mp
    rw [W.opensRange_ι]
    change q a ∉ I.support
    intro hx
    have hx' : q a ∈ ⋃ i, Set.range
        (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i) := hCtr ▸ hx
    obtain ⟨i,b,hb⟩ := Set.mem_iUnion.mp hx'
    let m := originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i
    have hm : m ≫ τX = z₀ := pullback.lift_snd _ _ _
    have he : z₀ b = (q ≫ τX) a := by
      rw [← hm,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hb]
    exact Set.disjoint_left.mp hAway ⟨a,rfl⟩ ⟨b,he⟩
  let l := IsOpenImmersion.lift W.ι q hRange
  have hl : l ≫ W.ι = q := IsOpenImmersion.lift_fac W.ι q hRange
  have H : IsPullback (l ≫ β) (𝟙 T) proj q := by
    rw [← hl]
    exact (IsPullback.of_id_snd (f := l)).paste_horiz Hβ.flip
  let e : T ≅ pullback proj q := H.isoPullback
  have he : e.hom ≫ pullback.snd proj q = 𝟙 T := H.isoPullback_hom_snd
  have he' : pullback.snd proj q = e.inv :=
    (cancel_epi e.hom).mp (he.trans e.hom_inv_id.symm)
  exact he'.symm ▸ (inferInstance : IsIso e.inv)
end
end BiranII.OriginalFirstReesAwayParameterBaseChange
