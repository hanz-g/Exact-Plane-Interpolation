import BiranIIOriginalSecondPhysicalVerticalMarkedRees
import BiranIIOriginalSecondPhysicalVerticalOffRees
import BiranIISecondPhysicalVerticalMarkedRange
import BiranIIOriginalFirstPhysicalSelectedVerticalCover
import BiranIISecondReesPhysicalCutChartData

/-! An intrinsic Rees atlas on the actual B_i, with literal closed chart centres, and the off-centre complement and intersections of the same chosen physical E and V′. No foreign marked chart is inserted. -/
namespace BiranII.OriginalSecondPhysicalVerticalReesAtlas
open BiranII.OriginalSecondPhysicalVerticalMarkedRees BiranII.OriginalSecondPhysicalVerticalOffRees
open BiranII.SecondPhysicalVerticalMarkedRange BiranII.OriginalFirstPhysicalSelectedVerticalCover
open BiranII.SecondReesPhysicalCutChartData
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

theorem actual_original_second_physical_vertical_intrinsic_rees_atlas
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] (i : ι) :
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
      let z₀ := parameterZero (k := k)
      let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
        (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns)
      let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Jv (b : ι) : X'.IdealSheafData :=
        ((pullback.fst y (p b) ≫ pullback.fst Pu z₀).ker).comap c
      let Vbase : Scheme.{u} := (Jv i).subscheme
      let eV : Vbase ⟶ X' := (Jv i).subschemeι
      let JG := (Jv i).comap G.toFirst
      let bV : JG.subscheme ⟶ Vbase :=
        ((Jv i).comapIso G.toFirst).hom ≫ pullback.snd G.toFirst eV
      let Jcent : Vbase.IdealSheafData := (Jcenter t r M E).comap eV
      let Wv : Vbase.Opens := eV ⁻¹ᵁ W
      let Uv (a : Marks i) : Vbase.Opens := eV ⁻¹ᵁ U ⟨i,a⟩
      let B (a : Marks i) : CommRingCat.{u} := Γ(X', U ⟨i,a⟩)
      let inc (a : Marks i) : Spec (B a) ⟶ X' :=
        (show IsAffineOpen (U ⟨i,a⟩) from (V ⟨i,a⟩).property).fromSpec
      let cV (a : Marks i) : C ⟶ B a := originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E (V ⟨i,a⟩)
      let J2 (a : Marks i) : Ideal (B a) := originalFirstPhysicalSecondAffineIdeal (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V ⟨i,a⟩)
      let JB (a : Marks i) : Ideal (B a) := Ideal.span ({(cV a).hom (uE t)} : Set (B a))
      let B₀ (a : Marks i) : CommRingCat.{u} := CommRingCat.of (B a ⧸ JB a)
      let f (a : Marks i) : B a →+* B₀ a := Ideal.Quotient.mk (JB a)
      let qB (a : Marks i) : B a ⟶ B₀ a := ConcreteCategory.ofHom (C := CommRingCat)
        (X := B a) (Y := B₀ a) (f a)
      let Gr (a : Marks i) : grade (J2 a) →+*ᵍ grade ((J2 a).map (f a)) :=
        actualOriginalSecondOwnAffineReesParameterCutGraded (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E (V ⟨i,a⟩)
      let P₀ (a : Marks i) := Proj (grade ((J2 a).map (f a)))
      let proj₀ (a : Marks i) : P₀ a ⟶ Spec (B₀ a) :=
        Proj.toSpecCoeff (R := B₀ a) (grade ((J2 a).map (f a)))
      ∀ (_hReg : ∀ (a : Marks i) (n : ℕ), IsLeftRegular
        (Ideal.Quotient.mk (J2 a ^ n) ((cV a).hom (uE t))))
        (_hCut : ∀ a : Σ j, Marks j,
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι),
        ∃ (jCut : ∀ a, Spec (B₀ a) ⟶ F)
          (jV : ∀ a, Spec (B₀ a) ⟶ Vbase)
          (hi : ∀ a, HomogeneousIdeal.irrelevant (grade ((J2 a).map (f a))) ≤
            (HomogeneousIdeal.irrelevant (grade (J2 a))).map (Gr a))
          (ℓV : ∀ a, P₀ a ⟶ JG.subscheme) (off : Wv.toScheme ⟶ JG.subscheme)
          (_T : PhysicalCutReesCharts Uv Wv bV jV proj₀ ℓV off),
          (∀ a, IsPullback (jCut a) (Spec.map (qB a)) fCut (inc a)) ∧
          (∀ a, Jcent.comap (jV a) =
            ofIdealTop (((J2 a).map (f a)).map (Scheme.ΓSpecIso (B₀ a)).inv.hom)) ∧
          (∀ a, ℓV a ≫ JG.subschemeι = Proj.map (Gr a) (hi a) ≫ G.chart ⟨i,a⟩) ∧
          (Wv = Jcent.support.compl) ∧
          (Wv ⊔ (⨆ a, Uv a) = ⊤) ∧
          (∀ a b, a ≠ b → Uv a ⊓ Uv b ≤ Wv) := by
  classical
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L
    z₀ y c Jv Vbase eV JG bV Jcent Wv Uv B inc cV J2 JB B₀ f qB Gr P₀ proj₀ hReg hCut
  have hMarked (a : Marks i) :
      ∃ (jCut : Spec (B₀ a) ⟶ F) (jV : Spec (B₀ a) ⟶ Vbase)
        (hi : HomogeneousIdeal.irrelevant (grade ((J2 a).map (f a))) ≤
          (HomogeneousIdeal.irrelevant (grade (J2 a))).map (Gr a))
        (ℓ : P₀ a ⟶ JG.subscheme),
        IsOpenImmersion jV ∧ Set.range jV = (Uv a : Set ↥Vbase) ∧
          IsPullback (proj₀ a) ℓ jV bV ∧
          IsPullback jCut (Spec.map (qB a)) fCut (inc a) ∧
          Jcent.comap jV = ofIdealTop (((J2 a).map (f a)).map (Scheme.ΓSpecIso (B₀ a)).inv.hom) ∧
          ℓ ≫ JG.subschemeι = Proj.map (Gr a) hi ≫ G.chart ⟨i,a⟩ := by
    obtain ⟨vE,hvE,_,jCut,hi,jV,ℓ,_,hjV,Hsub,hJ,hG,HB,hoV,_⟩ :=
      actual_original_second_physical_vertical_own_marked_rees_chart
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
        ⟨i,a⟩ (hReg a) (hCut ⟨i,a⟩)
    let _ : IsClosedImmersion eV := inferInstanceAs (IsClosedImmersion (Jv i).subschemeι)
    have hRange : Set.range jV = (Uv a : Set ↥Vbase) :=
      physical_vertical_marked_range_is_precise_inherited_open (V ⟨i,a⟩) fCut vE eV
        (Spec.map (qB a)) jCut jV hvE hjV Hsub
    let Jphys : X'.IdealSheafData := Jcenter t r M E
    have h₀ : (Jphys.comap fCut).comap vE = Jcent :=
      (Scheme.IdealSheafData.comap_comp Jphys vE fCut).symm.trans
        (congrArg (Jphys.comap ·) hvE)
    have hIdeal : Jcent.comap jV =
        ofIdealTop (((J2 a).map (f a)).map (Scheme.ΓSpecIso (B₀ a)).inv.hom) :=
      (congrArg (fun D : Vbase.IdealSheafData => D.comap jV) h₀.symm).trans hJ
    exact ⟨jCut,jV,hi,ℓ,hoV,hRange,HB,Hsub,hIdeal,hG⟩
  choose jCut jV hi ℓ hOpen hRange HMarked HSub hJ hL using hMarked
  have hOff : ∃ off : Wv.toScheme ⟶ JG.subscheme,
      IsPullback (𝟙 Wv.toScheme) off Wv.ι bV := by
    obtain ⟨vE,hvE,_,_,off,_,_,HOff,_⟩ :=
      actual_original_second_physical_vertical_off_center_chart
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i V hOwn hOther
    let OV : Vbase.Opens := vE ⁻¹ᵁ (fCut ⁻¹ᵁ W)
    have hO : OV = Wv := by
      ext x
      change fCut (vE x) ∈ W ↔ eV x ∈ W
      have h : fCut (vE x) = eV x := (Scheme.Hom.comp_apply vE fCut x).symm.trans
        (congrArg (fun g : Vbase ⟶ X' => g x) hvE)
      rw [h]
    have h : ∃ off : OV.toScheme ⟶ JG.subscheme,
        IsPullback (𝟙 OV.toScheme) off OV.ι bV := ⟨off,HOff⟩
    exact Eq.mp (congrArg (fun A : Vbase.Opens =>
      ∃ off : A.toScheme ⟶ JG.subscheme, IsPullback (𝟙 A.toScheme) off A.ι bV) hO) h
  obtain ⟨off,Hoff⟩ := hOff
  let T := physicalCutReesCharts Uv Wv bV jV proj₀ ℓ off hOpen hRange HMarked Hoff
  obtain ⟨hC,hD⟩ := actual_original_vertical_label_covered_by_own_marked_opens_and_off_center
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i V hOwn hOther hCut
  have hW : Wv = Jcent.support.compl := by
    change eV ⁻¹ᵁ (Jcenter t r M E).support.compl = Jcent.support.compl
    exact (Scheme.IdealSheafData.compl_support_comap (Jcenter t r M E) eV).symm
  exact ⟨jCut,jV,hi,ℓ,off,T,HSub,hJ,hL,hW,hC,hD⟩

end
end BiranII.OriginalSecondPhysicalVerticalReesAtlas
