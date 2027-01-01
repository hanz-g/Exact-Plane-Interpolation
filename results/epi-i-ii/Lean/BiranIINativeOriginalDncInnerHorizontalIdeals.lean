import BiranIIOriginalFirstPhysicalVerticalLabel
import BiranIINativeOriginalSecondSelectedVerticalOfficialBlowup
import BiranIIOriginalSecondPhysicalVerticalPointwiseCenter

/-! Original II Prop2.1 horizontal restriction on the precise selected
inner component. Reuse its actual official blowup isomorphism and
same original mZero, mOwn, mSel, and derive the pointwise own and
foreign ideal restrictions by exact kernel identities. The selected
marked points are pairwise distinct on the original plane. -/
namespace BiranII.NativeOriginalDncInnerHorizontalIdeals
open BiranII.OriginalSecondPhysicalVerticalReesGluedComparison BiranII.OriginalSecondPhysicalVerticalCenter
open BiranII.OriginalFirstPhysicalVerticalScalarBaseChange
open BiranII.OriginalSecondPhysicalVerticalReesAtlas BiranII.SecondReesPhysicalCutGluedIso
open BiranII.SecondReesPhysicalCutCocone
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

local notation "m" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))



local notation "good" => (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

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

open BiranII.OriginalSecondPhysicalVerticalMarkedBlowup
open BiranII.NativePhysicalAffineMarkedOfficialBlowup
open EPI.ActualSamePhysicalCutChartsIso
open BiranII.NativeOriginalSecondPhysicalVerticalOfficialBlowup
open BiranII.NativeSelectedClosedMarkedScalar
open BiranII.FiniteIdealSheafOpenCover
open BiranII.OriginalSelectedParameterZeroResidueUnique

open BiranII.NativeOriginalSecondSelectedVerticalOfficialBlowup
open BiranII.OriginalSecondPhysicalVerticalPointwiseCenter

theorem actual_native_original_dnc_inner_horizontal_ideals
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hGood : E ≤ good t r M h0) (i : ι)
    (hEtBase : Etale (E.ι ≫ mu t))
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E) :
    let _ : Finite (Marks i) := Finite.of_injective (fun a => (⟨i,a⟩ : Σ j, Marks j)) (by
      intro a b h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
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
      let B (a : Marks i) : CommRingCat.{u} := Γ(X', U ⟨i,a⟩)
      let cV (a : Marks i) : C ⟶ B a := originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E (V ⟨i,a⟩)
      let J2 (a : Marks i) : Ideal (B a) := originalFirstPhysicalSecondAffineIdeal (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V ⟨i,a⟩)
      ∀ (_hReg : ∀ (a : Marks i) (n : ℕ), IsLeftRegular
        (Ideal.Quotient.mk (J2 a ^ n) ((cV a).hom (uE t))))
        (_hCut : ∀ a : Σ j, Marks j,
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι),
        ∃ (vE : Vbase ⟶ F) (mZero : ∀ _a : Σ j, Marks j, Spec K ⟶ F)
          (mOwn : Marks i → (Spec K ⟶ Vbase)),
          vE ≫ fCut = eV ∧
          (∀ a, IsPullback (mZero a) sZero fCut (qE a) ∧
            mZero a ≫ pullback.snd pE sZero = 𝟙 (Spec K) ∧ IsClosedImmersion (mZero a)) ∧
          (∀ a, mOwn a ≫ vE = mZero ⟨i,a⟩ ∧
            mOwn a ≫ (vE ≫ pullback.snd pE sZero) = 𝟙 (Spec K) ∧ IsClosedImmersion (mOwn a)) ∧
          Jcent = (⨅ a, (mOwn a).ker) ∧
          (∀ a : Marks i, ((qE ⟨i,a⟩).ker).comap eV = (mOwn a).ker) ∧
          (∀ a : Σ j, Marks j, a.1 ≠ i → ((qE a).ker).comap eV = ⊤) ∧
          let fE := vE ≫ pullback.snd pE sZero
          let gK : CommRingCat.of k ⟶ K :=
            ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
              ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
          ∀ (α : K ⟶ CommRingCat.of k), gK ≫ α = 𝟙 (CommRingCat.of k) →
            Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r) →
            let Esel := pullback fE (Spec.map α)
            let Bsel := pullback (bV ≫ fE) (Spec.map α)
            let eSel : Esel ⟶ Vbase := pullback.fst fE (Spec.map α)
            let gB : Bsel ⟶ JG.subscheme := pullback.fst (bV ≫ fE) (Spec.map α)
            let Dsel : Esel.IdealSheafData := Jcent.comap eSel
            ∃ (bSel : Bsel ⟶ Esel) (mSel : Marks i → (Spec (CommRingCat.of k) ⟶ Esel))
              (e : Bsel ≅ Dsel.blowup),
              IsOpenImmersion (Spec.map α) ∧ Flat (Spec.map α) ∧
              IsPullback gB bSel bV eSel ∧
              bSel ≫ pullback.snd fE (Spec.map α) =
                pullback.snd (bV ≫ fE) (Spec.map α) ∧
              (∀ a, IsPullback (mSel a) (Spec.map α) eSel (mOwn a) ∧
                mSel a ≫ pullback.snd fE (Spec.map α) = 𝟙 (Spec (CommRingCat.of k)) ∧
                IsClosedImmersion (mSel a) ∧ (mSel a).ker = (mOwn a).ker.comap eSel) ∧
              Dsel = (⨅ a, (mSel a).ker) ∧
              e.hom ≫ Dsel.blowupToBase = bSel ∧
              (∀ a, ((mSel a).ker.comap Dsel.blowupToBase).comap e.hom =
                ((mOwn a).ker.comap bV).comap gB) ∧
              Function.Injective (fun a : Marks i => mSel a (⊥ : PrimeSpectrum k)) ∧
              let jB : Bsel ⟶ G.obj := gB ≫ JG.subschemeι
              (∀ a : Marks i, (((qE ⟨i,a⟩).ker).comap G.toFirst).comap jB =
                ((mSel a).ker.comap Dsel.blowupToBase).comap e.hom) ∧
              (∀ a : Σ j, Marks j, a.1 ≠ i →
                (((qE a).ker).comap G.toFirst).comap jB = ⊤) := by
  classical
  intro finiteMarks S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut
    z₀ y c Jv Vbase eV JG bV Jcent B cV J2 hReg hCut
  let _ : Finite (Marks i) := finiteMarks
  obtain ⟨vE,mZero,mOwn,hvE,hZero,hOwnMark,hCentre,hSelGeom⟩ :=
    actual_native_original_second_selected_vertical_official_blowup
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hGood i hEtBase hs
      V hOwn hOther hReg hCut
  obtain ⟨mZero',mOwn',hZero',hOwnMark',_hCentre',hOwnKer',hForeign⟩ :=
    actual_original_physical_vertical_center_is_pointwise_own_closed_roster
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hGood i vE hvE V hOwn hCut
  let _ : IsClosedImmersion fCut :=
    (BiranII.OriginalFirstPhysicalVerticalLabel.actual_original_first_physical_label_lies_over_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i).1
  let _ : Mono vE := mono_of_mono_fac hvE
  have hZeroEq (a : Σ j, Marks j) : mZero' a = mZero a :=
    (cancel_mono fCut).mp ((hZero' a).1.w.trans (hZero a).1.w.symm)
  have hOwnEq (a : Marks i) : mOwn' a = mOwn a :=
    (cancel_mono vE).mp ((hOwnMark' a).1.trans
      ((hZeroEq ⟨i,a⟩).trans (hOwnMark a).1.symm))
  have hOwnKer (a : Marks i) : ((qE ⟨i,a⟩).ker).comap eV = (mOwn a).ker :=
    (hOwnKer' a).trans (congrArg Scheme.Hom.ker (hOwnEq a))
  refine ⟨vE,mZero,mOwn,hvE,hZero,hOwnMark,hCentre,hOwnKer,hForeign,?_⟩
  intro fE gK α hα hPoint Esel Bsel eSel gB Dsel
  obtain ⟨bSel,mSel,e,hOpen,hFlat,HS,hGround,hMarks,hD,hProj,hEq⟩ :=
    hSelGeom α hα hPoint
  refine ⟨bSel,mSel,e,hOpen,hFlat,HS,hGround,hMarks,hD,hProj,hEq,?_,?_⟩
  · have hOwnX (a : Marks i) : mOwn a ≫ eV = sZero ≫ qE ⟨i,a⟩ := by
      calc
        _ = mOwn a ≫ (vE ≫ fCut) :=
          congrArg (fun f : Vbase ⟶ X' => mOwn a ≫ f) hvE.symm
        _ = (mOwn a ≫ vE) ≫ fCut := (Category.assoc _ _ _).symm
        _ = mZero ⟨i,a⟩ ≫ fCut :=
          congrArg (fun f : Spec K ⟶ F => f ≫ fCut) (hOwnMark a).1
        _ = _ := (hZero ⟨i,a⟩).1.w
    have hSelX (a : Marks i) :
        mSel a ≫ (eSel ≫ eV) = (Spec.map α ≫ sZero) ≫ qE ⟨i,a⟩ := by
      calc
        _ = (mSel a ≫ eSel) ≫ eV := (Category.assoc _ _ _).symm
        _ = (Spec.map α ≫ mOwn a) ≫ eV :=
          congrArg (fun f : Spec (CommRingCat.of k) ⟶ Vbase => f ≫ eV) (hMarks a).1.w
        _ = Spec.map α ≫ (mOwn a ≫ eV) := Category.assoc _ _ _
        _ = Spec.map α ≫ (sZero ≫ qE ⟨i,a⟩) :=
          congrArg (fun f : Spec K ⟶ X' => Spec.map α ≫ f) (hOwnX a)
        _ = _ := (Category.assoc _ _ _).symm
    let x : PrimeSpectrum k := ⊥
    have hMem (a : Marks i) :
        (eSel ≫ eV) (mSel a x) ∈ Set.range (qE ⟨i,a⟩) := by
      refine ⟨(Spec.map α ≫ sZero) x,?_⟩
      calc
        _ = ((Spec.map α ≫ sZero) ≫ qE ⟨i,a⟩) x :=
          (Scheme.Hom.comp_apply _ _ _).symm
        _ = (mSel a ≫ (eSel ≫ eV)) x :=
          congrArg (fun f : Spec (CommRingCat.of k) ⟶ X' => f x) (hSelX a).symm
        _ = _ := Scheme.Hom.comp_apply _ _ _
    intro a b hab
    by_contra hn
    have hne : (⟨i,a⟩ : Σ j, Marks j) ≠ ⟨i,b⟩ :=
      fun he => hn (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    have hDisj : Disjoint (Set.range (qE ⟨i,a⟩)) (Set.range (qE ⟨i,b⟩)) :=
      actual_original_first_physical_sigma_good_open_mark_ranges
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hGood hne
    have h : (eSel ≫ eV) (mSel a x) = (eSel ≫ eV) (mSel b x) :=
      congrArg (fun z : ↥Esel => (eSel ≫ eV) z) hab
    exact Set.disjoint_left.mp hDisj (hMem a)
      ((congrArg (fun z : ↥X' => z ∈ Set.range (qE ⟨i,b⟩)) h).mpr (hMem b))
  · intro jB
    have hBV : JG.subschemeι ≫ G.toFirst = bV ≫ eV := by
      rw [← Scheme.IdealSheafData.comapIso_hom_fst (Jv i) G.toFirst]
      exact (Category.assoc _ _ _).trans
        ((congrArg (((Jv i).comapIso G.toFirst).hom ≫ ·)
          (pullback.condition (f := G.toFirst) (g := eV))).trans
          (Category.assoc _ _ _).symm)
    have hRead : jB ≫ G.toFirst = (gB ≫ bV) ≫ eV := by
      calc
        _ = gB ≫ (JG.subschemeι ≫ G.toFirst) := Category.assoc _ _ _
        _ = gB ≫ (bV ≫ eV) :=
          congrArg (fun f : JG.subscheme ⟶ X' => gB ≫ f) hBV
        _ = _ := (Category.assoc _ _ _).symm
    have hIRead (a : Σ j, Marks j) :
        (((qE a).ker).comap G.toFirst).comap jB =
          (((qE a).ker).comap eV).comap (gB ≫ bV) := by
      calc
        _ = (qE a).ker.comap (jB ≫ G.toFirst) :=
          (Scheme.IdealSheafData.comap_comp (qE a).ker jB G.toFirst).symm
        _ = (qE a).ker.comap ((gB ≫ bV) ≫ eV) :=
          congrArg (fun f : Bsel ⟶ X' => (qE a).ker.comap f) hRead
        _ = _ := Scheme.IdealSheafData.comap_comp (qE a).ker (gB ≫ bV) eV
    refine ⟨?_,?_⟩
    · intro a
      calc
        _ = (((qE ⟨i,a⟩).ker).comap eV).comap (gB ≫ bV) := hIRead ⟨i,a⟩
        _ = (mOwn a).ker.comap (gB ≫ bV) :=
          congrArg (fun K : Vbase.IdealSheafData => K.comap (gB ≫ bV)) (hOwnKer a)
        _ = ((mOwn a).ker.comap bV).comap gB :=
          Scheme.IdealSheafData.comap_comp (mOwn a).ker gB bV
        _ = _ := (hEq a).symm
    · intro a ha
      calc
        _ = (((qE a).ker).comap eV).comap (gB ≫ bV) := hIRead a
        _ = (⊤ : Vbase.IdealSheafData).comap (gB ≫ bV) :=
          congrArg (fun K : Vbase.IdealSheafData => K.comap (gB ≫ bV)) (hForeign a ha)
        _ = _ := by rw [Scheme.IdealSheafData.comap_top]

end
end BiranII.NativeOriginalDncInnerHorizontalIdeals
