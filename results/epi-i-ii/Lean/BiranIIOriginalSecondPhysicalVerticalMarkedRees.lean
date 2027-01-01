import BiranIIOriginalSecondRelativeReesPhysicalCutMarkedChart
import BiranIIOriginalSecondPhysicalVerticalComponent
import BiranIIOriginalFirstPhysicalSelectedVerticalCutIso
import BiranIISecondPhysicalVerticalMarkedReesCore
import BiranIIOriginalSecondCenterPhysicalZeroSameChartIdeal

/-! The native marked Rees chart is an actual open chart of the same labelled original B_i and has the same map to the original full second family, the same chart centre, and its physical coefficient K. -/
namespace BiranII.OriginalSecondPhysicalVerticalMarkedRees
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedChart BiranII.OriginalSecondPhysicalVerticalComponent
open BiranII.OriginalFirstPhysicalSelectedVerticalCutIso BiranII.SecondPhysicalVerticalMarkedReesCore
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalSecondCenterPhysicalZeroSameChartIdeal
open AlgebraicGeometry.Scheme.IdealSheafData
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
open BiranII.OriginalSecondOwnAffineParameterZeroChart
open BiranII.OriginalSecondOwnAffineReesParameterCutGraded
open BiranII.OriginalSecondOwnAffineReesParameterCutProjCartesian
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedComparison

private theorem pullbackChangeRight_snd {X Y Z : Scheme.{u}}
    (a : X ⟶ Z) (b b' : Y ⟶ Z) (h : b = b') :
    (eqToIso (congrArg (fun z : Y ⟶ Z => (pullback a z : Scheme.{u})) h)).hom ≫
        pullback.snd a b' = pullback.snd a b := by
  subst b'
  exact Category.id_comp _

theorem actual_original_second_physical_vertical_own_marked_rees_chart
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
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
      let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      ∀ a : Σ i, Marks i,
        let B : CommRingCat.{u} := Γ(X', U a)
        let inc : Spec B ⟶ X' := (show IsAffineOpen (U a) from (V a).property).fromSpec
        let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t E (V a)
        let J2 : Ideal B := originalFirstPhysicalSecondAffineIdeal (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
        let JB : Ideal B := Ideal.span ({cV.hom (uE t)} : Set B)
        let B₀ : CommRingCat.{u} := CommRingCat.of (B ⧸ JB)
        let f : B →+* B₀ := Ideal.Quotient.mk JB
        let qB : B ⟶ B₀ := ConcreteCategory.ofHom (C := CommRingCat) (X := B) (Y := B₀) f
        let Gr : grade J2 →+*ᵍ grade (J2.map f) :=
          actualOriginalSecondOwnAffineReesParameterCutGraded (π := π)
            (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
            (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
        let P := Proj (grade J2)
        let P₀ := Proj (grade (J2.map f))
        let _proj : P ⟶ Spec B := Proj.toSpecCoeff (R := B) (grade J2)
        let proj₀ : P₀ ⟶ Spec B₀ := Proj.toSpecCoeff (R := B₀) (grade (J2.map f))
        let j : P ⟶ G.obj := G.chart a
        let z₀ := parameterZero (k := k)
        let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
          (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns)
        let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
        let Jv : X'.IdealSheafData :=
          ((pullback.fst y (p a.1) ≫ pullback.fst Pu z₀).ker).comap c
        let JG := Jv.comap G.toFirst
        let bV : JG.subscheme ⟶ Jv.subscheme :=
          (Jv.comapIso G.toFirst).hom ≫ pullback.snd G.toFirst Jv.subschemeι
        ∀ (_hreg : ∀ i : ℕ, IsLeftRegular (Ideal.Quotient.mk (J2 ^ i) (cV.hom (uE t))))
          (_hCut : fCut.ker.comap (V a).val.ι = Jv.comap (V a).val.ι),
          ∃ vE : Jv.subscheme ⟶ F, vE ≫ fCut = Jv.subschemeι ∧
            ∃ (eB : JG.subscheme ≅ pullback L.toFirstZero vE)
              (jCut : Spec B₀ ⟶ F)
              (hi : HomogeneousIdeal.irrelevant (grade (J2.map f)) ≤
                (HomogeneousIdeal.irrelevant (grade J2)).map Gr)
              (jV : Spec B₀ ⟶ Jv.subscheme)
              (ℓB : P₀ ⟶ JG.subscheme),
              eB.hom ≫ (pullback.fst L.toFirstZero vE ≫ L.toTotal) = JG.subschemeι ∧
              jV ≫ vE = jCut ∧
              IsPullback jCut (Spec.map qB) fCut inc ∧
              (((Jcenter t r M E).comap fCut).comap vE).comap jV =
                ofIdealTop ((J2.map f).map (Scheme.ΓSpecIso B₀).inv.hom) ∧
              ℓB ≫ JG.subschemeι = Proj.map Gr hi ≫ j ∧
              IsPullback proj₀ ℓB jV bV ∧
              IsOpenImmersion jV ∧ IsOpenImmersion ℓB := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L
    a B inc cV J2 JB B₀ f qB Gr P P₀ proj proj₀ j z₀ y c Jv JG bV hreg hCut
  obtain ⟨vE,hvE,eB,hπ,hπ₂⟩ := actual_original_second_physical_vertical_component
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E a.1 V hOwn hOther
  obtain ⟨jCut,hi,ℓ,Hsub,_,hG,_,_,Hbase,_⟩ :=
    actual_original_second_rees_marked_chart_on_its_physical_cut
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther a hreg
  obtain ⟨eV,_,heV⟩ := actual_original_own_vertical_open_identifies_with_same_first_parameter_cut
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t E a.1 vE hvE (V a).val hCut
  let changeV : pullback (V a).val.ι (vE ≫ fCut) ≅ pullback (V a).val.ι Jv.subschemeι :=
    eqToIso (congrArg (fun z : Jv.subscheme ⟶ X' => (pullback (V a).val.ι z : Scheme.{u})) hvE)
  let eData := changeV ≪≫ eV
  have heData : eData.hom ≫ pullback.snd (V a).val.ι fCut =
      pullback.snd (V a).val.ι (vE ≫ fCut) ≫ vE := by
    change (changeV.hom ≫ eV.hom) ≫ pullback.snd (V a).val.ι fCut = _
    rw [Category.assoc, heV, ← Category.assoc,
      show changeV.hom ≫ pullback.snd (V a).val.ι Jv.subschemeι =
        pullback.snd (V a).val.ι (vE ≫ fCut) from pullbackChangeRight_snd _ _ _ hvE]
  have hData :=
    same_physical_marked_rees_chart_on_vertical_component
      (V a) fCut vE L.toFirstZero (Spec.map qB) jCut proj₀ ℓ
        eData heData Hsub Hbase
  obtain ⟨jV,ℓV,hjV,hℓV,_,Hloc,hoV,hoℓ⟩ := hData
  let ℓB : P₀ ⟶ JG.subscheme := ℓV ≫ eB.inv
  have hℓ : ℓB ≫ JG.subschemeι = Proj.map Gr hi ≫ j := by
    change (ℓV ≫ eB.inv) ≫ JG.subschemeι = _
    rw [Category.assoc, ← hπ, Iso.inv_hom_id_assoc, ← Category.assoc, hℓV]
    exact hG
  have HB : IsPullback proj₀ ℓB jV bV :=
    Hloc.of_iso (Iso.refl _) (Iso.refl _) eB.symm (Iso.refl _)
      (by simp only [Iso.refl_hom,Category.comp_id,Category.id_comp])
      (by simp only [Iso.refl_hom,Category.id_comp,Iso.symm_hom,ℓB])
      (by simp only [Iso.refl_hom,Category.comp_id,Category.id_comp])
      (by
        change (pullback.snd L.toFirstZero vE) ≫ 𝟙 Jv.subscheme = eB.inv ≫ bV
        have hbV : eB.hom ≫ pullback.snd L.toFirstZero vE = bV := hπ₂
        rw [Category.comp_id, ← hbV, Iso.inv_hom_id_assoc])
  let _ : IsOpenImmersion ℓV := hoℓ
  have hoB : IsOpenImmersion ℓB := inferInstanceAs (IsOpenImmersion (ℓV ≫ eB.inv))
  let J0 : F.IdealSheafData := (Jcenter t r M E).comap fCut
  have hChart : J0.comap jCut = ofIdealTop ((J2.map f).map (Scheme.ΓSpecIso B₀).inv.hom) :=
    actual_original_second_center_physical_zero_same_chart_ideal
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a) jCut Hsub
  have hOwnJ : (J0.comap vE).comap jV =
      ofIdealTop ((J2.map f).map (Scheme.ΓSpecIso B₀).inv.hom) :=
    (Scheme.IdealSheafData.comap_comp J0 jV vE).symm.trans
      ((congrArg (J0.comap ·) hjV).trans hChart)
  exact ⟨vE,hvE,eB,jCut,hi,jV,ℓB,hπ,hjV,Hsub,hOwnJ,hℓ,HB,hoV,hoB⟩

end
end BiranII.OriginalSecondPhysicalVerticalMarkedRees
