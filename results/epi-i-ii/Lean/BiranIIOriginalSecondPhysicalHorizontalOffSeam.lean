import BiranIIOriginalSecondCutStrictSurfaceIdentity
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! Every actual labelled horizontal exceptional ideal is unit on the
original strict surface in the actual second family. The same assertion
then holds on its original attaching seams. This is a schematic
statement about the ideals with their actual projections. -/
namespace BiranII.OriginalSecondPhysicalHorizontalOffSeam
open BiranII.OriginalSecondCutStrictSurfaceIdentity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

variable (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))




open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

open BiranII.OriginalFirstPhysicalSecondAffineRees

open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open reesAlgebra

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondOwnAffineReesOffCenterIso BiranII.OpenChartOffSupportSeam

open BiranII.OriginalSecondOwnAffineOffCenterCartesian
open BiranII.OriginalSecondRelativeGlueBase
open BiranII.SecondRelativeReesFixedDiagram

open BiranII.OriginalSecondRelativeReesPhysicalCharts
open BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalPointedCoordinateGraph

open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalSecondCenterPhysicalParameterZeroMarks

open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.OriginalSecondRelativeReesPhysicalCutOffChart
open BiranII.OriginalSecondCenterPhysicalParameterZeroCover


open BiranII.OriginalFirstStrictSurfacePhysicalOffCenter
open BiranII.OriginalSecondRelativeReesPhysicalCutOffIso
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstPrebaseSurfaceZeroSection
open BiranII.OriginalAbsoluteFirstCenterCover

local notation "z₀" => (BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_second_horizontal_ideals_unit_on_strict_surface
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (hProper : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    ∀ V : (Σ i, Marks i) → X'.affineOpens,
      let U : (Σ i, Marks i) → X'.Opens := fun a => (V a).val
      let W : X'.Opens := originalSecondRelativeOffOpen
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E
      let D : ReesChartData U W := originalSecondRelativePhysicalReesChartData
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
      ∀ (hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
        (hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
      let G : GluedSecondRees D := originalSecondRelativeReesBlowup
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
      let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
      let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
      let JC : Ideal C := Ideal.span ({uE t} : Set C)
      let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
      let jC : C ⟶ K :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk JC)
      let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
      let F : Scheme.{u} := pullback pE sZero
      let fCut : F ⟶ X' := pullback.fst pE sZero
      let _L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Uabs : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
      let Istr := (((Uabs.ι ≫ pullback.fst Pu z₀).ker).comap c).comap fCut
      ∃ j : Istr.subscheme ⟶ G.obj,
        j ≫ G.toFirst = Istr.subschemeι ≫ fCut ∧
        ∀ a : Σ i, Marks i, ((qE a).ker.comap G.toFirst).comap j = ⊤ := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L c Uabs Istr
  obtain ⟨e,he⟩ := actual_original_second_cut_is_iso_over_first_strict_surface
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E V hOwn hOther
  let e₀ : Istr.subscheme ⟶ L.obj :=
    e.hom ≫ pullback.fst L.toFirstZero Istr.subschemeι
  let j : Istr.subscheme ⟶ G.obj := e₀ ≫ L.toTotal
  have ecut : e₀ ≫ L.toFirstZero = Istr.subschemeι := by
    change (e.hom ≫ pullback.fst L.toFirstZero Istr.subschemeι) ≫ L.toFirstZero = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, he, Category.id_comp]
  have hj : j ≫ G.toFirst = Istr.subschemeι ≫ fCut :=
    (Category.assoc _ _ _).trans ((congrArg (e₀ ≫ ·) L.cartesian.w).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fCut) ecut)))
  let J₂ : X'.IdealSheafData := Jcenter t r M E
  let J₀ := J₂.comap fCut
  let off₀ : F.Opens := ⟨(J₀.support : Set ↥F)ᶜ, J₀.support.isClosed.isOpen_compl⟩
  obtain ⟨j₀,hj₀⟩ : ∃ e : Istr.subscheme ⟶ off₀.toScheme,
      e ≫ off₀.ι = Istr.subschemeι :=
    actual_original_first_strict_surface_factors_off_second_cut_center
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E
  have ho : J₀.comap Istr.subschemeι = ⊤ := by
    apply (Scheme.IdealSheafData.comap_eq_top_iff J₀ Istr.subschemeι).mpr
    change Istr.subschemeι ⁻¹ᵁ off₀ = ⊤
    apply le_antisymm le_top
    intro y _
    change Istr.subschemeι y ∈ off₀
    rw [← hj₀, Scheme.Hom.comp_apply]
    exact (j₀ y).property
  refine ⟨j,hj,?_⟩
  intro a
  have ha : J₂ ≤ (qE a).ker := iInf_le _ a
  have ht : J₀.comap Istr.subschemeι ≤ ((qE a).ker.comap fCut).comap Istr.subschemeι :=
    Scheme.IdealSheafData.comap_mono Istr.subschemeι (Scheme.IdealSheafData.comap_mono fCut ha)
  change ((qE a).ker.comap G.toFirst).comap j = ⊤
  rw [← Scheme.IdealSheafData.comap_comp (qE a).ker j G.toFirst, hj,
    Scheme.IdealSheafData.comap_comp (qE a).ker Istr.subschemeι fCut]
  exact top_le_iff.mp (ho.ge.trans ht)

end
end BiranII.OriginalSecondPhysicalHorizontalOffSeam
