import BiranIIOriginalFirstPrebaseNativeExceptionalFullIdeal
import BiranIIOriginalFirstPrebaseCoordinateResidue
import BiranIIOriginalFirstPrebaseCoordinateCenter
import BiranIIOriginalFirstFixedTensorCoordinateBundle
import BiranIICoordinateBlowupOriginChart
import BiranIIOriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

/-! The actual labelled native exceptional chart and the coordinate
origin chart are the same pullback, including both specified projections
and the unchanged structural arrow to the same Spec k. -/
namespace BiranII.OriginalFirstPrebaseNativeExceptionalCoordinateCompare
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

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection



open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian




open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter


local notation "mark" i:arg => (originalSurfaceZeroRosterMark
  (π := π) (p := p) (hbase := hbase) i)
local notation "imm" K:arg => (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)))

open BiranII.OriginalFirstPrebaseNativeExceptionalFullIdeal
open BiranII.OriginalFirstPrebaseCoordinateResidue
open BiranII.OriginalFirstFixedTensorCoordinateBundle
open BiranII.CoordinateBlowupOriginChart

theorem actual_original_first_prebase_native_exceptional_coordinate_compare
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) (a : Option (Fin 2)) :
    let P := MvPolynomial (Option (Fin 2)) k
    let S := Polynomial (A i)
    let F : P →+* S := originalFirstPrebaseCoordinateCoeff coord
    let x : P := MvPolynomial.X a
    let xS : S := F x
    let K : Ideal P := Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))
    let hx : x ∈ K := Ideal.subset_span ⟨a, Set.mem_univ _, rfl⟩
    let he : K.map F = Jb i := actual_original_first_prebase_local_center_is_coordinate_extension
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hX : xS ∈ Jb i := he ▸ Ideal.mem_map_of_mem F hx
    let H := Hi i hX
    let c : S →+* H := algebraMap S H
    let Jex : Ideal H := Ideal.map c (Jb i)
    let B : Ideal P := Ideal.span ({x} : Set P)
    let κ₀ : k →+* P ⧸ B := (Ideal.Quotient.mk B).comp MvPolynomial.C
    let sub : P →+* P :=
      (TauCeti.coordinateBlowupSubst (R := k) (Set.univ : Set (Option (Fin 2))) a).toRingHom
    ∀ d : FixedTensorCoordinateChart F c sub,
      ∃ κ : k →+* H ⧸ Jex,
        IsPullback (imm Jex) (Spec.map (CommRingCat.ofHom κ)) (std i hX ≫ proj) (mark i) ∧
        ∃ e : Spec (CommRingCat.of (H ⧸ Jex)) ≅ Spec (CommRingCat.of (P ⧸ B)),
          e.hom ≫ imm B = imm Jex ≫ Spec.map (CommRingCat.ofHom d.η) ∧
          e.hom ≫ Spec.map (CommRingCat.ofHom κ₀) = Spec.map (CommRingCat.ofHom κ) := by
  intro P S F x xS K hx he hX H c Jex B κ₀ sub d
  let β : Spec (CommRingCat.of H) ⟶ Spec (CommRingCat.of S) :=
    Spec.map (CommRingCat.ofHom c)
  let ev : S →+* k := Polynomial.eval₂RingHom (AlgHom.toRingHom (ρi i)) (0 : k)
  let b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of S) :=
    Spec.map (CommRingCat.ofHom ev)
  let g : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of P) :=
    Spec.map (CommRingCat.ofHom F)
  let zs : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of P) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.constantCoeff : P →+* k))
  have hβ : std i hX ≫ proj = β ≫ jb i :=
    actual_original_first_glued_standard_rees_over_product (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hX
  have hb : b ≫ jb i = mark i :=
    actual_affine_zero_mark_is_original_product_mark (v := v i) (p := p i)
      (π := π) (hv := hv i) (hp := owns i) (hpk := hbase i)
  obtain ⟨κ, Hκ⟩ := actual_original_first_prebase_native_exceptional_full_ideal (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hX
  have Hκ' : IsPullback (imm Jex) (Spec.map (CommRingCat.ofHom κ)) (std i hX ≫ proj) (mark i) := Hκ
  let q := imm Jex
  let ρK := Spec.map (CommRingCat.ofHom κ)
  let _ : IsOpenImmersion (jb i) := actual_surface_affine_parameter_open_immersion
    (v := v i) (π := π) (hv := hv i)
  have Hbottom : IsPullback b (𝟙 (Spec (CommRingCat.of k))) (jb i) (mark i) :=
    IsPullback.of_vert_isIso_mono ⟨hb.trans (Category.id_comp _).symm⟩
  have Hw : q ≫ β = ρK ≫ b := by
    apply (cancel_mono (jb i)).mp
    rw [Category.assoc, Category.assoc, ← hβ, hb]
    exact Hκ'.w
  have Houter : IsPullback q (ρK ≫ 𝟙 _) (β ≫ jb i) (mark i) := by
    rw [Category.comp_id, ← hβ]
    exact Hκ'
  have HQ : IsPullback q ρK β b := Houter.of_bot Hw Hbottom
  have hRes : ev.comp F = (MvPolynomial.constantCoeff : P →+* k) :=
    actual_original_first_prebase_coordinate_residue_at_label
      (π := π) (p := p i) (v := v i) (hp := owns i)
      (hv := hv i) (hpk := hbase i) coord hKer
  have hBase : b ≫ g = zs := by
    change Spec.map (CommRingCat.ofHom ev) ≫ Spec.map (CommRingCat.ofHom F) = _
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, hRes, zs]
  let dη := Spec.map (CommRingCat.ofHom d.η)
  let sb := Spec.map (CommRingCat.ofHom sub)
  have HT : IsPullback dη β sb g := d.cartesian.flip
  have Hbig : IsPullback (q ≫ dη) ρK sb zs := by
    rw [← hBase]
    exact HQ.paste_horiz HT
  have Hmod : IsPullback (imm B) (Spec.map (CommRingCat.ofHom κ₀)) sb zs :=
    coordinate_blowup_origin_chart_cartesian (k := k) a
  let e : Spec (CommRingCat.of (H ⧸ Jex)) ≅ Spec (CommRingCat.of (P ⧸ B)) :=
    Hbig.isoPullback ≪≫ Hmod.isoPullback.symm
  refine ⟨κ, Hκ', e, ?_, ?_⟩
  · change (Hbig.isoPullback.hom ≫ Hmod.isoPullback.inv) ≫ imm B = q ≫ dη
    rw [Category.assoc, Hmod.isoPullback_inv_fst, Hbig.isoPullback_hom_fst]
  · change (Hbig.isoPullback.hom ≫ Hmod.isoPullback.inv) ≫ Spec.map (CommRingCat.ofHom κ₀) = ρK
    rw [Category.assoc, Hmod.isoPullback_inv_snd, Hbig.isoPullback_hom_snd]

end
end BiranII.OriginalFirstPrebaseNativeExceptionalCoordinateCompare
