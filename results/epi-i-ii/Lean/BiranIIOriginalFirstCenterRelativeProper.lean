import BiranIIOriginalFirstGluedRelativeGraphSection
import BiranIISecondRelativeReesProperCore

/-! Properness of the named actual first glued projection to Y×A¹
and, with the manuscript's proper Y, of its original map to A¹.
Finite generation is for the actual and unchanged first chart ideals. -/
namespace BiranII.OriginalFirstCenterRelativeProper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterOffRestrictions
open BiranII.OriginalFirstCenterRelativeIndex BiranII.OriginalFirstCenterRelativeBase
open BiranII.OriginalFirstCenterRelativeMixedSquare
open BiranII.OriginalFirstCenterRelativeSourceDiagram reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w}
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "Tb" => (ActualFirstGlueTag (π := π) (A := A) (v := v) (hv := hv) (I := I))

variable [Finite ι]
variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Cb" => (originalFirstGlueCover (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (owns := owns))
open BiranII.OriginalFirstCenterRelativeGlued BiranII.SecondRelativeReesProperCore

open BiranII.OriginalFirstGluedRelativeGraphSection
omit [Finite ι] in
private theorem original_first_chart_factor_isIso (i : ι) :
    IsIso (originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)) := by
  let U : (Xb).Opens := Ub i
  let j : Spec (CommRingCat.of (Polynomial (A i))) ⟶ Xb :=
    originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i)
  let _ : IsOpenImmersion j :=
    actual_surface_affine_parameter_open_immersion (v := v i) (π := π) (hv := hv i)
  have hU : j.opensRange = U :=
    (actual_first_center_affine_range_is_opensRange (v := v i) (π := π) (hv := hv i)).symm
  have hRange : Set.range j = Set.range U.ι :=
    (congrArg (fun O : (Xb).Opens => (O : Set ↥(Xb))) hU).trans U.range_ι.symm
  let e : Spec (CommRingCat.of (Polynomial (A i))) ≅ U.toScheme :=
    IsOpenImmersion.isoOfRangeEq j U.ι hRange
  let f : Spec (CommRingCat.of (Polynomial (A i))) ⟶ U.toScheme :=
    originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
  have hf : f ≫ U.ι = j :=
    actual_original_first_chart_base_factor_fac (v := v i) (π := π) (hv := hv i)
  have he : e.hom ≫ U.ι = j :=
    IsOpenImmersion.isoOfRangeEq_hom_fac j U.ι hRange
  have hfe : f = e.hom := (cancel_mono U.ι).mp (hf.trans he.symm)
  change IsIso f
  exact Eq.mpr (congrArg
    (fun (m : Spec (CommRingCat.of (Polynomial (A i))) ⟶ U.toScheme) => IsIso m) hfe)
    (inferInstance : IsIso e.hom)

private theorem proper_of_chart_for_cover {T U X Z : Scheme.{u}}
    {j : T ⟶ Z} {p : T ⟶ U} {b : Z ⟶ X} {inc : U ⟶ X}
    (H : IsPullback j p b inc) (hp : IsProper p) :
    IsProper (pullback.snd b inc) := by
  have hπ : H.isoPullback.hom ≫ pullback.snd b inc = p := H.isoPullback_hom_snd
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsProper : MorphismProperty Scheme.{u})
    H.isoPullback.hom (pullback.snd b inc)).mp
      (Eq.mpr (congrArg (fun m : T ⟶ U => IsProper m) hπ) hp)

theorem actual_original_first_glued_to_product_isProper
    (hFG : ∀ i, (originalFirstCenterChartIdeal (v := v i) (π := π) (hv := hv i) (I := I)).FG) :
    IsProper (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) := by
  let f := originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let cov : Scheme.OpenCover.{max u w} Xb := Cb
  change IsProper f
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsProper) (f := f) cov
  intro a
  change Tb at a
  change IsProper (pullback.snd f a.baseOpen.ι)
  have hApp : IsProper (originalFirstReesComponent (π := π) (A := A) (v := v) (hv := hv) (I := I) a) := by
    rcases a with ⟨i | O⟩
    · let J : Ideal (Polynomial (A i)) :=
        originalFirstCenterChartIdeal (v := v i) (π := π) (hv := hv i) (I := I)
      let fᵢ : Spec (CommRingCat.of (Polynomial (A i))) ⟶ (Ub i).toScheme :=
        originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
      let _ : IsIso fᵢ := original_first_chart_factor_isIso π A v hv i
      let _ : IsProper (Proj.toSpecCoeff (R := Polynomial (A i)) (grade J)) :=
        second_rees_toSpecCoeff_isProper_of_fg J (hFG i)
      change IsProper (Proj.toSpecCoeff (R := Polynomial (A i)) (grade J) ≫ fᵢ)
      infer_instance
    · change IsProper (𝟙 O.val.toScheme)
      infer_instance
  exact proper_of_chart_for_cover (actual_original_first_glued_chart_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) a).flip hApp

theorem actual_original_first_glued_to_parameter_isProper
    (hFG : ∀ i, (originalFirstCenterChartIdeal (v := v i) (π := π) (hv := hv i) (I := I)).FG)
    (hY : IsProper π) :
    IsProper (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) := by
  let g := originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let q := pullback.snd π (originalParameterProjection k)
  let _ : IsProper g := actual_original_first_glued_to_product_isProper π p hbase A v hv I hI avoid owns hFG
  let _ : IsProper q :=
    MorphismProperty.of_isPullback (P := @IsProper)
      (IsPullback.of_hasPullback π (originalParameterProjection k)) hY
  change IsProper (g ≫ q)
  infer_instance

end
end BiranII.OriginalFirstCenterRelativeProper
