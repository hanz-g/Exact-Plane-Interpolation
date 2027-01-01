import BiranIINativeAffineProjOfficialBlowupIso
import BiranIIOriginalFirstPrebaseStrictNativeChart
import BiranIIOriginalFirstPrebaseStrictNativeOffChart
import BiranIIOriginalFirstStrictMarkedCentreCover
import EPIActualSamePhysicalCutChartsIso
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-! Actual old strict component of the original marked II DNC is
the official ordinary marked blowup of the same original surface.
The affine coefficient rings and labels are retained via both actual
native chart universal properties and the exact off-mark square. -/
namespace BiranII.NativeOriginalFirstStrictOfficialBlowup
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
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))
local notation "tauι" i:arg h:arg => (Proj.awayι (Gri i) (reesAlgebra.monomialDegreeOne h)
  (reesAlgebra.monomialDegreeOne_mem_grade h) (by decide : 0 < (1 : ℕ)))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "τX" => (pullback.snd π (originalParameterProjection k))


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstPrebaseCutOffMarksOpen
open BiranII.OriginalFirstPrebaseActualOffPivotImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
open BiranII.OriginalFirstPrebaseStrictSurfaceOnTau
open BiranII.OriginalFirstPrebaseThreeChartCover
open BiranII.FirstStrictNativeReesRetraction BiranII.FirstStrictNativeReesMarkedPiece
open BiranII.FirstStrictNativeReesProjInclusion HomogeneousLocalization

local notation "Ipre" => (originalFirstPrebaseStrictSurfaceImageIdeal
  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseStrictMarkedPiece BiranII.FirstStrictNativeReesProjection
open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram

open BiranII.OriginalFirstPrebaseStrictNativeChart
open BiranII.OriginalFirstPrebaseStrictNativeOffChart
open BiranII.OriginalFirstStrictMarkedCentreCover
open BiranII.NativeAffineProjOfficialBlowupIso
open EPI.ActualSamePhysicalCutChartsIso
open AlgebraicGeometry.Scheme.IdealSheafData

theorem actual_native_original_first_strict_official_blowup
    (hProper : IsProper Pu)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (coord i))))) :
    let J : Y.IdealSheafData := ⨅ i, (p i).ker
    let u : (Ipre).subscheme ⟶ Y :=
      (Ipre).subschemeι ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    ∃ e : (Ipre).subscheme ≅ J.blowup, e.hom ≫ J.blowupToBase = u ∧
      ∀ i, ((p i).ker.comap J.blowupToBase).comap e.hom = (p i).ker.comap u := by
  classical
  intro J u
  let m (i : ι) : Ideal (A i) := RingHom.ker (AlgHom.toRingHom (ρi i))
  let P (i : ι) := Proj (grade (m i))
  let q (i : ι) : P i ⟶ Spec (CommRingCat.of (A i)) :=
    Proj.toSpecCoeff (R := A i) (grade (m i))
  let U (i : ι) : Y.Opens := (v i).opensRange
  let W : Y.Opens := sY ⁻¹ᵁ Wb
  have hChart (i : ι) : ∃ b : P i ⟶ (Ipre).subscheme,
      IsPullback (q i) b (v i) u ∧ IsOpenImmersion b :=
    actual_original_first_prebase_strict_native_chart
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper i (coord i) (hKer i) (hEtale i)
  choose b hB _hOpenB using hChart
  obtain ⟨off,HO,_hOpenOff,_hRangeOff⟩ := actual_original_first_prebase_strict_native_off_chart
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  obtain ⟨hIdeal,hW,hCov,hSep⟩ := actual_original_first_strict_marked_centre_cover
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  let Jloc (i : ι) : (Spec (CommRingCat.of (A i))).IdealSheafData :=
    ofIdealTop ((m i).map (Scheme.ΓSpecIso (.of (A i))).inv.hom)
  have hJ (i : ι) : Jloc i = J.comap (v i) := (hIdeal i).symm
  have hIso (i : ι) : ∃ e : P i ≅ (Jloc i).blowup,
      e.hom ≫ (Jloc i).blowupToBase = q i ∧
      e.inv ≫ q i = (Jloc i).blowupToBase :=
    actual_native_affine_proj_official_blowup_iso (A i) (m i)
  choose e hE _hEinv using hIso
  let β (i : ι) : P i ⟶ J.blowup := (e i).hom ≫ J.blowupMapOfEq (hJ i)
  have hβ (i : ι) : IsPullback (q i) (β i) (v i) J.blowupToBase := by
    let _ : Flat (v i) := inferInstance
    refine (J.isPullback_blowupMapOfEq_of_flat (hJ i)).of_iso'
      (e i) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (hE i).trans (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hDisj : Disjoint (W : Set Y) (J.support : Set Y) := by
    apply Set.disjoint_left.mpr
    intro x hx hz
    have hWC : W = J.support.compl := hW
    rw [hWC] at hx
    exact hx hz
  let j := J.blowupToBase
  let _ : IsIso (j ∣_ W) := J.isIso_blowupToBase_restrict_of_disjoint_support hDisj
  let d : W.toScheme ≅ (j ⁻¹ᵁ W).toScheme := (asIso (j ∣_ W)).symm
  let off' : W.toScheme ⟶ J.blowup := d.hom ≫ (j ⁻¹ᵁ W).ι
  have hd : d.hom ≫ (j ∣_ W) = 𝟙 W.toScheme := (asIso (j ∣_ W)).inv_hom_id
  have HO' : IsPullback (𝟙 W.toScheme) off' W.ι j := by
    refine (isPullback_morphismRestrict j W).of_iso' d (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (hd.trans (Category.id_comp _).symm) ?_ ?_ ?_
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hOpen (i : ι) : IsOpenImmersion (v i) := inferInstance
  have hRange (i : ι) : Set.range (v i) = (U i : Set Y) :=
    (Scheme.Hom.coe_opensRange (v i)).symm
  obtain ⟨E,hBase,_hCharts,_hOffE⟩ :=
    actual_two_physical_cut_models_iso_of_same_corners
      U W u j v q b β off off' hOpen hRange hB hβ HO HO' hCov hSep
  refine ⟨E,hBase,?_⟩
  intro i
  rw [← comap_comp,hBase]

end
end BiranII.NativeOriginalFirstStrictOfficialBlowup
