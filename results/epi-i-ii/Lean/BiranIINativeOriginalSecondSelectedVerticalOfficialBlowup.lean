import BiranIINativeOriginalSecondPhysicalVerticalOfficialBlowup
import BiranIINativeSelectedClosedMarkedScalar
import BiranIIFiniteIdealSheafOpenCover
import BiranIIOriginalSelectedParameterZeroResidueUnique
import TauCeti.AlgebraicGeometry.Blowup.Pullback

/-! Actual selected inner component is the official blowup of the
same selected original plane and original marked sections. The true
selected α is open/flat by the original étale residue comparison.
The preselected native blowup comparison is transported by actual
flat base change, and each individual marked ideal is read back
along that exact isomorphism. No marking reselection or rank model. -/
namespace BiranII.NativeOriginalSecondSelectedVerticalOfficialBlowup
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

theorem actual_native_original_second_selected_vertical_official_blowup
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
              ∀ a, ((mSel a).ker.comap Dsel.blowupToBase).comap e.hom =
                ((mOwn a).ker.comap bV).comap gB := by
  classical
  intro finiteMarks S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut
    z₀ y c Jv Vbase eV JG bV Jcent B cV J2 hReg hCut
  let _ : Finite (Marks i) := finiteMarks
  obtain ⟨vE,mZero,mOwn,e0,hvE,hZero,hOwnMark,hCentre,hBase0,_hOldIdeals⟩ :=
    actual_native_original_second_physical_vertical_official_blowup
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hGood i V hOwn hOther hReg hCut
  refine ⟨vE,mZero,mOwn,hvE,hZero,hOwnMark,hCentre,?_⟩
  intro fE gK α _hα hPoint Esel Bsel eSel gB Dsel
  obtain ⟨α0,_hα0,hPt0,hOpen0,hFlat0⟩ :=
    (actual_original_selected_parameter_zero_residue_unique_if_etale t r E h0 hEtBase hs).exists
  let _ : IsClosedImmersion (Spec.map jC) :=
    IsClosedImmersion.spec_of_surjective jC Ideal.Quotient.mk_surjective
  let _ : Mono (sZero ≫ E.ι) := by
    change Mono ((Spec.map jC ≫ E.toScheme.isoSpec.inv) ≫ E.ι)
    infer_instance
  have hαEq : α0 = α := Spec.map_injective
    ((cancel_mono (sZero ≫ E.ι)).mp (hPt0.trans hPoint.symm))
  subst α0
  let a : Spec (CommRingCat.of k) ⟶ Spec K := Spec.map α
  have HE := IsPullback.of_hasPullback fE a
  have HB := IsPullback.of_hasPullback (bV ≫ fE) a
  let bSel : Bsel ⟶ Esel :=
    HE.lift (gB ≫ bV) (pullback.snd (bV ≫ fE) a) (by rw [Category.assoc, HB.w])
  have HS : IsPullback gB bSel bV eSel := HB.of_bot' HE
  have hGround : bSel ≫ pullback.snd fE a = pullback.snd (bV ≫ fE) a :=
    HE.lift_snd _ _ _
  let _ : IsOpenImmersion eSel :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) HE.flip hOpen0
  let _ : Flat eSel := MorphismProperty.of_isPullback (P := @Flat) HE.flip hFlat0
  let _ : ∀ a, IsClosedImmersion (mOwn a) := fun a => (hOwnMark a).2.2
  have hM (j : Marks i) : ∃ (mNew : Spec (CommRingCat.of k) ⟶ Esel),
      IsPullback mNew a eSel (mOwn j) ∧ mNew ≫ pullback.snd fE a = 𝟙 (Spec (CommRingCat.of k)) ∧
      IsClosedImmersion mNew ∧ mNew.ker = (mOwn j).ker.comap eSel :=
    actual_native_selected_closed_mark fE a (mOwn j) (hOwnMark j).2.1
  choose mSel hSel using hM
  have hInf : (⨅ j, (mOwn j).ker).comap eSel = ⨅ j, (mOwn j).ker.comap eSel := by
    simpa only [top_inf_eq,comap_top] using
      finite_idealSheaf_open_comap_inf eSel (⊤ : Vbase.IdealSheafData) (fun j => (mOwn j).ker)
  have hD : Dsel = ⨅ j, (mSel j).ker := by
    calc
      _ = (⨅ j, (mOwn j).ker).comap eSel :=
        congrArg (fun K : Vbase.IdealSheafData => K.comap eSel) hCentre
      _ = _ := hInf.trans (congrArg (fun K : Marks i → Esel.IdealSheafData => ⨅ j, K j)
        (funext fun j => (hSel j).2.2.2.symm))
  have HS' : IsPullback (gB ≫ e0.hom) bSel Jcent.blowupToBase eSel := by
    refine HS.of_iso (Iso.refl _) e0 (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans hBase0.symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  have HBl : IsPullback (Jcent.blowupMap eSel) Dsel.blowupToBase Jcent.blowupToBase eSel :=
    (Jcent.isPullback_blowupMap_of_flat eSel).flip
  let e : Bsel ≅ Dsel.blowup := HS'.isoPullback ≪≫ HBl.isoPullback.symm
  have hProj : e.hom ≫ Dsel.blowupToBase = bSel := by
    change (HS'.isoPullback.hom ≫ HBl.isoPullback.inv) ≫ Dsel.blowupToBase = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (HS'.isoPullback.hom ≫ ·) HBl.isoPullback_inv_snd).trans HS'.isoPullback_hom_snd)
  refine ⟨bSel,mSel,e,hOpen0,hFlat0,HS,hGround,hSel,hD,hProj,?_⟩
  intro j
  calc
    _ = (mSel j).ker.comap (e.hom ≫ Dsel.blowupToBase) :=
      (Scheme.IdealSheafData.comap_comp (mSel j).ker e.hom Dsel.blowupToBase).symm
    _ = (mSel j).ker.comap bSel :=
      congrArg (fun g : Bsel ⟶ Esel => (mSel j).ker.comap g) hProj
    _ = ((mOwn j).ker.comap eSel).comap bSel :=
      congrArg (fun K : Esel.IdealSheafData => K.comap bSel) (hSel j).2.2.2
    _ = (mOwn j).ker.comap (bSel ≫ eSel) :=
      (Scheme.IdealSheafData.comap_comp (mOwn j).ker bSel eSel).symm
    _ = (mOwn j).ker.comap (gB ≫ bV) :=
      congrArg (fun g : Bsel ⟶ Vbase => (mOwn j).ker.comap g) HS.w.symm
    _ = _ := Scheme.IdealSheafData.comap_comp (mOwn j).ker gB bV

end
end BiranII.NativeOriginalSecondSelectedVerticalOfficialBlowup
