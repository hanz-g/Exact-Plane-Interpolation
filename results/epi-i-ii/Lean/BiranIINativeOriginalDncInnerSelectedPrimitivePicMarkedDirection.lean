import BiranIIOriginalSurfaceAffineLabel
import BiranIIOriginalFirstCenterRelativeGlued
import BiranIINativeOriginalDncInnerHorizontalIdeals
import BiranIINativeOriginalDncInnerVerticalPic
import BiranIIOriginalSecondSelectedVerticalLineGround
import EPIActualPolynomialPlaneStructure
import BiranIINativeStandardProjectivePlaneIntegral
import BiranIIActualOriginalMarkedStagePicardGeneration
import BiranIINativeDncPrimitivePicReadback
import BiranIIOffSupportIdealModule
import BiranIIOriginalSecondSelectedVerticalLineGroundAmbient
import BiranIIOriginalSecondSelectedVerticalCanonicalMarkDirection

/-! Original II Prop2.1 selected inner primitive Picard class.
Keep exactly the original selected component and its canonical marked
plane, the same official blowup isomorphism, and prove all integral
base/vertical and own/foreign horizontal class restrictions from the
actual native geometry. The canonical witness is fixed before α and
all weights. -/
namespace BiranII.NativeOriginalDncInnerSelectedPrimitivePic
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
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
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


open BiranII.NativeOriginalDncInnerHorizontalIdeals
open BiranII.NativeOriginalDncInnerVerticalPic
open BiranII.OriginalSecondSelectedVerticalLineGround
open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.NativeStandardProjectivePlaneIntegral
open EPI.ActualPolynomialPlaneStructure
open BiranII.JointOrdinary
open BiranII.NativeDncPrimitivePicReadback BiranII.OffSupportIdealModule
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalSurfaceAffineLabel
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj₁" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

theorem actual_native_original_dnc_inner_selected_primitive_pic_with_direction
    [Finite (Σ i, Marks i)] [IsSeparated π] (hProper : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hGood : E ≤ good t r M h0) (i : ι)
    (hEtBase : Etale (E.ι ≫ mu t))
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))) :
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
      let Ei : Scheme.{u} := pullback y (p i)
      let ground : Ei ⟶ Spec (CommRingCat.of k) := pullback.snd y (p i)
      let Eabs : Ei ⟶ Zb := pullback.fst y (p i) ≫ pullback.fst Pu z₀
      let Vgen (b : ι) : (Zb).IdealSheafData :=
        ((BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
          (π := π) (p := p) (hbase := hbase) b).ker).comap proj₁
      let Hgen (a : Σ j, Marks j) : G.obj.IdealSheafData := (qE a).ker.comap G.toFirst
      let qV : G.obj ⟶ Zb := G.toFirst ≫ c
      let fY : G.obj ⟶ Y := qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
      let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
      let PPlane : Scheme.{u} := Proj PP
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
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι)
        (hV : ∀ b, (Vgen b).IsEffectiveCartier) (hH : ∀ a, (Hgen a).IsEffectiveCartier),
        ∃ (vE : Vbase ⟶ F) (mZero : ∀ _a : Σ j, Marks j, Spec K ⟶ F)
          (mOwn : Marks i → (Spec K ⟶ Vbase))
          (lE : Vbase ⟶ Ei) (eP : Ei ≅ PPlane)
          (hTw : ∀ n : ℤ, TauCeti.SheafOfModules.IsInvertible
            (R := PPlane.ringCatSheaf) (Proj.twistingSheaf PP n)),
          vE ≫ fCut = eV ∧
          (∀ a, IsPullback (mZero a) sZero fCut (qE a) ∧
            mZero a ≫ pullback.snd pE sZero = 𝟙 (Spec K) ∧ IsClosedImmersion (mZero a)) ∧
          (∀ a, mOwn a ≫ vE = mZero ⟨i,a⟩ ∧
            mOwn a ≫ (vE ≫ pullback.snd pE sZero) = 𝟙 (Spec K) ∧ IsClosedImmersion (mOwn a)) ∧
          Jcent = (⨅ a, (mOwn a).ker) ∧
          OriginalFirstPlaneCoordinates
            (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
            (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP ∧
          eP.hom ≫ Proj.toSpecCoeff (R := k) PP = ground ∧
          JG.subschemeι ≫ qV = (bV ≫ lE) ≫ Eabs ∧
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
              (e : Bsel ≅ Dsel.blowup) (w : Esel ≅ PPlane)
              (hCart : ∀ a, ((mSel a).ker.comap Dsel.blowupToBase).IsEffectiveCartier),
              IsOpenImmersion (Spec.map α) ∧ Flat (Spec.map α) ∧
              IsPullback gB bSel bV eSel ∧
              bSel ≫ pullback.snd fE (Spec.map α) =
                pullback.snd (bV ≫ fE) (Spec.map α) ∧
              (∀ a, IsPullback (mSel a) (Spec.map α) eSel (mOwn a) ∧
                mSel a ≫ pullback.snd fE (Spec.map α) = 𝟙 (Spec (CommRingCat.of k)) ∧
                IsClosedImmersion (mSel a) ∧ (mSel a).ker = (mOwn a).ker.comap eSel) ∧
              Dsel = (⨅ a, (mSel a).ker) ∧
              e.hom ≫ Dsel.blowupToBase = bSel ∧
              Function.Injective (fun a : Marks i => mSel a (⊥ : PrimeSpectrum k)) ∧
              w.hom = (eSel ≫ lE) ≫ eP.hom ∧
              w.hom ≫ Proj.toSpecCoeff (R := k) PP = pullback.snd fE (Spec.map α) ∧
              (∀ a : Marks i, mSel a ≫ (w.hom ≫ (BiranII.OriginalTauFirstPlaneLabels.tauFirstPlaneIso k).hom) =
                Spec.map (CommRingCat.ofHom (MvPolynomial.eval (BiranII.OriginalEntryCanonicalMarkedDirection.originalEntryResidueDirection
                  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
                  (hI := hI) (avoid := avoid) (owns := owns) i t r (M i a) coord hKer))) ≫
                    EPIPaperI.CriticalProjectiveX0WeightFrame.xZeroParameterization k) ∧
              let jB : Bsel ⟶ G.obj := gB ≫ JG.subschemeι
              (∀ C : LineBundleClass Y,
                LineBundleClass.pullback jB (LineBundleClass.pullback fY C) = 1) ∧
              (∀ a : Marks i, LineBundleClass.pullback jB (mk (hH ⟨i,a⟩).toInvertibleSheaf) =
                LineBundleClass.pullback e.hom (mk (hCart a).toInvertibleSheaf)) ∧
              (∀ a : Σ j, Marks j, a.1 ≠ i →
                LineBundleClass.pullback jB (mk (hH a).toInvertibleSheaf) = 1) ∧
              let _ : Fintype ι := Fintype.ofFinite ι
              ∀ nV : ι → ℕ, LineBundleClass.pullback jB
                (LineBundleClass.pullback qV (∏ b, mk (hV b).toInvertibleSheaf ^ (nV b : ℤ))) =
                  LineBundleClass.pullback e.hom
                    (LineBundleClass.pullback (Dsel.blowupToBase ≫ w.hom)
                      (mk (⟨Proj.twistingSheaf PP (nV i : ℤ),hTw (nV i : ℤ)⟩ :
                        InvertibleSheaf PPlane))) := by
  classical
  intro finiteMarks S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut
    z₀ y c Jv Vbase eV JG bV Jcent Ei ground Eabs Vgen Hgen qV fY PP PPlane
    B cV J2 hReg hCut hV hH
  let _ : Finite (Marks i) := finiteMarks
  obtain ⟨vE,mZero,mOwn,hvE,hZero,hOwnMark,hCentre,_hOwnKer,_hForeign,hSelGeom⟩ :=
    actual_native_original_dnc_inner_horizontal_ideals
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hGood i hEtBase hs
      V hOwn hOther hReg hCut
  obtain ⟨lE,eP,hTw,hCanon,hEPGround,hRead,hBaseC,hNat⟩ :=
    actual_native_original_dnc_inner_vertical_pic
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i coord hKer hEtale
      V hOwn hOther hV
  refine ⟨vE,mZero,mOwn,lE,eP,hTw,hvE,hZero,hOwnMark,hCentre,hCanon,hEPGround,hRead,?_⟩
  intro fE gK α hα hPoint Esel Bsel eSel gB Dsel
  obtain ⟨bSel,mSel,e,hOpen,hFlat,HS,hGround,hMarks,hD,hProj,_hEq,hDistinct,hOwnH,hForeignH⟩ :=
    hSelGeom α hα hPoint
  obtain ⟨hwIso,hwGround,hLineAmbient⟩ :=
    BiranII.OriginalSecondSelectedVerticalLineGround.actual_original_selected_vertical_line_ground_from_same_blowdown_and_ambient
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E i hEtBase hs
      coord hKer hEtale V hOwn hOther hReg hCut α hOpen hFlat vE hvE hα hPoint bSel HS
      lE eP hEPGround hRead
  let w0 : Esel ⟶ PPlane := (eSel ≫ lE) ≫ eP.hom
  let _ : IsIso w0 := hwIso
  let w : Esel ≅ PPlane := asIso w0
  let gP : PPlane ⟶ Spec (CommRingCat.of k) := Proj.toSpecCoeff (R := k) PP
  let rS : Esel ⟶ Spec (CommRingCat.of k) := pullback.snd fE (Spec.map α)
  have hG : w.hom ≫ gP = rS := hwGround
  have hDirection (a : Marks i) : mSel a ≫ (w.hom ≫ (BiranII.OriginalTauFirstPlaneLabels.tauFirstPlaneIso k).hom) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.eval (BiranII.OriginalEntryCanonicalMarkedDirection.originalEntryResidueDirection
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) i t r (M i a) coord hKer))) ≫
          EPIPaperI.CriticalProjectiveX0WeightFrame.xZeroParameterization k := by
    change mSel a ≫ (((eSel ≫ lE) ≫ eP.hom) ≫ (BiranII.OriginalTauFirstPlaneLabels.tauFirstPlaneIso k).hom) = _
    exact BiranII.OriginalSecondSelectedVerticalCanonicalMarkDirection.actual_original_selected_vertical_canonical_mark_direction
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E i a coord hKer
      vE hvE α hPoint lE hLineAmbient (mZero ⟨i,a⟩) (hZero ⟨i,a⟩).1
      (mOwn a) (hOwnMark a).1 (mSel a) (hMarks a).1 eP hCanon
  let _ : IsIntegral PPlane := actual_native_standard_projective_plane_integral (k := k)
  let _ : Nonempty ↥Esel := ⟨w.inv (Classical.choice (inferInstance : Nonempty ↥PPlane))⟩
  let _ : IsIntegral Esel := isIntegral_of_isOpenImmersion w.hom
  let _ : SmoothOfRelativeDimension 2 gP := actual_polynomial_plane_smooth k
  let _ : SmoothOfRelativeDimension 0 w.hom := inferInstance
  let _ : SmoothOfRelativeDimension 2 rS :=
    hG ▸ (inferInstanceAs (SmoothOfRelativeDimension (0 + 2) (w.hom ≫ gP)))
  let _ : IsProper gP := actual_polynomial_plane_proper k
  let _ : IsProper rS := hG ▸ (inferInstanceAs (IsProper (w.hom ≫ gP)))
  let _ : Fintype (Marks i) := Fintype.ofFinite (Marks i)
  obtain ⟨hCart0,_hPic⟩ :=
    actual_original_marked_stage_picard_generation rS mSel (fun a => (hMarks a).2.1) hDistinct
  let Cart (J : Esel.IdealSheafData) : Prop :=
    ∀ a : Marks i, ((mSel a).ker.comap J.blowupToBase).IsEffectiveCartier
  have hD' : Dsel = (⨅ a, (mSel a).ker : Esel.IdealSheafData) := hD
  have hCart0' : Cart (⨅ a, (mSel a).ker) := hCart0
  have hCart : ∀ a, ((mSel a).ker.comap Dsel.blowupToBase).IsEffectiveCartier :=
    Eq.mpr (congrArg Cart hD') hCart0'
  refine ⟨bSel,mSel,e,w,hCart,hOpen,hFlat,HS,hGround,hMarks,hD,hProj,hDistinct,rfl,hG,hDirection,?_⟩
  intro jB
  refine ⟨?_,?_,?_,?_⟩
  · intro B0
    calc
      _ = LineBundleClass.pullback gB
          (LineBundleClass.pullback JG.subschemeι (LineBundleClass.pullback fY B0)) :=
        (LineBundleClass.pullback_comp gB JG.subschemeι _).symm
      _ = LineBundleClass.pullback gB 1 := congrArg (LineBundleClass.pullback gB) (hBaseC B0)
      _ = _ := LineBundleClass.pullback_one gB
  · intro a
    exact actual_native_cartier_pullback_class_via_iso jB e
      (Hgen ⟨i,a⟩) ((mSel a).ker.comap Dsel.blowupToBase)
      (hH ⟨i,a⟩) (hCart a) (hOwnH a)
  · intro a ha
    exact actual_native_cartier_pullback_class_unit jB (Hgen a) (hH a)
      (actual_off_support_ideal_module_pullback_unit (Hgen a) jB (hForeignH a ha))
  · intro ft nV
    let _ : Fintype ι := ft
    let O : LineBundleClass PPlane :=
      mk (⟨Proj.twistingSheaf PP (nV i : ℤ),hTw (nV i : ℤ)⟩ : InvertibleSheaf PPlane)
    have hComp : gB ≫ ((bV ≫ lE) ≫ eP.hom) = e.hom ≫ (Dsel.blowupToBase ≫ w.hom) := by
      calc
        _ = (gB ≫ bV) ≫ (lE ≫ eP.hom) := by simp only [Category.assoc]
        _ = (bSel ≫ eSel) ≫ (lE ≫ eP.hom) :=
          congrArg (fun f : Bsel ⟶ Vbase => f ≫ (lE ≫ eP.hom)) HS.w
        _ = bSel ≫ ((eSel ≫ lE) ≫ eP.hom) := by simp only [Category.assoc]
        _ = bSel ≫ w.hom := rfl
        _ = (e.hom ≫ Dsel.blowupToBase) ≫ w.hom :=
          congrArg (fun f : Bsel ⟶ Esel => f ≫ w.hom) hProj.symm
        _ = _ := Category.assoc _ _ _
    calc
      _ = LineBundleClass.pullback gB (LineBundleClass.pullback JG.subschemeι
          (LineBundleClass.pullback qV (∏ b, mk (hV b).toInvertibleSheaf ^ (nV b : ℤ)))) :=
        (LineBundleClass.pullback_comp gB JG.subschemeι _).symm
      _ = LineBundleClass.pullback gB (LineBundleClass.pullback ((bV ≫ lE) ≫ eP.hom) O) :=
        congrArg (LineBundleClass.pullback gB) (hNat nV)
      _ = LineBundleClass.pullback (gB ≫ ((bV ≫ lE) ≫ eP.hom)) O :=
        LineBundleClass.pullback_comp gB ((bV ≫ lE) ≫ eP.hom) O
      _ = LineBundleClass.pullback (e.hom ≫ (Dsel.blowupToBase ≫ w.hom)) O :=
        congrArg (fun f : Bsel ⟶ PPlane => LineBundleClass.pullback f O) hComp
      _ = _ := (LineBundleClass.pullback_comp e.hom (Dsel.blowupToBase ≫ w.hom) O).symm

end
end BiranII.NativeOriginalDncInnerSelectedPrimitivePic
