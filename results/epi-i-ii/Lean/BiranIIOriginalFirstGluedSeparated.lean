import BiranIIOriginalFirstCenterRelativeGlued
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! Separatedness of the actual relatively glued first model, over the
original product. No replacement for its chart objects or structural map. -/
namespace BiranII.OriginalFirstGluedSeparated
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalFirstCenterRelativeIndex BiranII.OriginalFirstCenterRelativeBase
open BiranII.OriginalFirstCenterRelativeSourceDiagram BiranII.OriginalFirstCenterRelativeMixedSquare
open BiranII.OriginalFirstCenterRelativeGlued reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) {ι : Type w}
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Tb" => (ActualFirstGlueTag (π := π) (A := A) (v := v) (hv := hv) (I := I))
local notation "pc" => (originalFirstReesPiece (π := π) (A := A) (v := v) (hv := hv) (I := I))
local notation "pb" => (originalFirstReesComponent (π := π) (A := A) (v := v) (hv := hv) (I := I))

theorem actual_original_first_rees_component_separated (a : Tb) :
    IsSeparated (pb a) := by
  rcases a with ⟨i | T⟩
  · let U : (Xb).Opens := Subtype.val (originalFirstCenterAffineRange (v := v i) (π := π) (hv := hv i))
    let S : Scheme.{u} := Spec (CommRingCat.of (Polynomial (A i)))
    let J := originalFirstCenterChartIdeal (v := v i) (π := π) (hv := hv i) (I := I)
    let D := grade J
    let P : Scheme.{u} := Proj D
    let q : P ⟶ S := Proj.toSpecCoeff (R := Polynomial (A i)) D
    let b : S ⟶ U.toScheme := originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
    let j : S ⟶ Xb := originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i)
    let _ : IsOpenImmersion j :=
      actual_surface_affine_parameter_open_immersion (v := v i) (π := π) (hv := hv i)
    have hb : b ≫ U.ι = j :=
      actual_original_first_chart_base_factor_fac (v := v i) (π := π) (hv := hv i)
    let _ : IsSeparated (b ≫ U.ι) := by
      rw [hb]
      exact IsSeparated.isSeparated_of_mono j
    let _ : IsSeparated b := IsSeparated.of_comp b U.ι
    let _ : IsSeparated q := by
      change IsSeparated (Proj.toSpecCoeff (R := Polynomial (A i)) D)
      rw [Proj.toSpecCoeff_def]
      infer_instance
    change IsSeparated (q ≫ b)
    infer_instance
  · change IsSeparated (𝟙 T.val.toScheme)
    infer_instance

variable [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Gb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_first_glued_to_product_separated :
    IsSeparated proj := by
  let X : Scheme.{u} := Xb
  let G : Scheme.{u} := Gb
  let f : G ⟶ X := proj
  let C : X.OpenCover.{max u w} := originalFirstGlueCover (π := π)
    (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (owns := owns)
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsSeparated) (f := f) C ?_
  intro a
  let a' : Tb := a
  let l : pc a' ⟶ G := leg a'
  let m : pc a' ⟶ C.X a := pb a'
  let j : C.X a ⟶ X := C.f a
  let h : IsPullback l m f j :=
    (actual_original_first_glued_chart_cartesian (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) a').flip
  let e : pc a' ≅ pullback f j := h.isoPullback
  have hs : e.hom ≫ C.pullbackHom f a = m := h.isoPullback_hom_snd
  have hm : IsSeparated m :=
    actual_original_first_rees_component_separated (π := π) (A := A)
      (v := v) (hv := hv) (I := I) a'
  have hcomp : IsSeparated (e.hom ≫ C.pullbackHom f a) := by
    rw [hs]
    exact hm
  exact (MorphismProperty.cancel_left_of_respectsIso @IsSeparated e.hom
    (C.pullbackHom f a)).mp hcomp

end
end BiranII.OriginalFirstGluedSeparated
