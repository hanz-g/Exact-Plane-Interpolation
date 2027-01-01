import BiranIIOriginalSurfaceAffineLabel
import BiranIIOriginalFirstCenterRelativeGlued
import BiranIINativeOriginalDncInnerSelectedPrimitivePic
import BiranIINativeRealInnerClassReadback
import BiranIINativeOriginalDncInnerSelectedPrimitivePicMarkedDirection

/-! Original II Prop2.1 literal selected inner real class and actual
proper integral curve degree. The selected Esel is the same
canonical plane, the marked blowup and every primitive Picard class
are verified on exactly its named labels. All original real weights
and arbitrary original real D0 are retained. -/
namespace BiranII.NativeOriginalDncInnerSelectedRealClass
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
open scoped AlgebraicGeometry BigOperators TensorProduct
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

open BiranII.NativeOriginalDncInnerSelectedPrimitivePic
open BiranII.NativeRealPicardCurveReadback BiranII.NativeRealInnerClassReadback

theorem actual_native_original_dnc_inner_selected_real_class_with_direction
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
              let _ : Fintype ι := Fintype.ofFinite ι
              let _ : Fintype (Σ b, Marks b) := Fintype.ofFinite (Σ b, Marks b)
              let _ : Fintype (Marks i) := Fintype.ofFinite (Marks i)
              ∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : (Σ b, Marks b) → ℝ),
                let Drel : NativeRealPic G.obj := nativeRealPicPullback fY D₀ +
                  (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (mk (hH a).toInvertibleSheaf)) +
                  ∑ b, nV b ⊗ₜ[ℤ] Additive.ofMul
                    (LineBundleClass.pullback qV (mk (hV b).toInvertibleSheaf))
                let Dinner : NativeRealPic Dsel.blowup :=
                  nativeRealPicPullback (Dsel.blowupToBase ≫ w.hom)
                    (nV i ⊗ₜ[ℤ] Additive.ofMul
                      (mk (⟨Proj.twistingSheaf PP 1,hTw 1⟩ : InvertibleSheaf PPlane))) +
                  ∑ a : Marks i, nH ⟨i,a⟩ ⊗ₜ[ℤ] Additive.ofMul (mk (hCart a).toInvertibleSheaf)
                nativeRealPicPullback jB Drel = nativeRealPicPullback e.hom Dinner ∧
                ∀ {T : Scheme.{u}} [T.Over (Spec (.of k))] [IsIntegral T]
                  [IsProper (T ↘ Spec (.of k))] [RelativeDimensionLE 1 (T ↘ Spec (.of k))]
                  (f : T ⟶ Bsel),
                  nativeRealCurveDegree k f (nativeRealPicPullback jB Drel) =
                    nativeRealCurveDegree k (f ≫ e.hom) Dinner := by
  classical
  intro finiteMarks S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut
    z₀ y c Jv Vbase eV JG bV Jcent Ei ground Eabs Vgen Hgen qV fY PP PPlane
    B cV J2 hReg hCut hV hH
  let _ : Finite (Marks i) := finiteMarks
  obtain ⟨vE,mZero,mOwn,lE,eP,hTw,hvE,hZero,hOwnMark,hCentre,hCanon,hEPGround,hRead,hPrim⟩ :=
    BiranII.NativeOriginalDncInnerSelectedPrimitivePic.actual_native_original_dnc_inner_selected_primitive_pic_with_direction
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E hGood i hEtBase hs
      coord hKer hEtale V hOwn hOther hReg hCut hV hH
  refine ⟨vE,mZero,mOwn,lE,eP,hTw,hvE,hZero,hOwnMark,hCentre,hCanon,hEPGround,hRead,?_⟩
  intro fE gK α hα hPoint Esel Bsel eSel gB Dsel
  obtain ⟨bSel,mSel,e,w,hCart,hOpen,hFlat,HS,hGround,hMarks,hD,hProj,hDistinct,hw,hWGround,hDirection,
    hBaseC,hOwnH,hForeignH,hNat⟩ := hPrim α hα hPoint
  refine ⟨bSel,mSel,e,w,hCart,hOpen,hFlat,HS,hGround,hMarks,hD,hProj,hDistinct,hw,hWGround,hDirection,?_⟩
  intro jB ftI ftS ftM D₀ nV nH Drel Dinner
  let _ : Fintype ι := ftI
  let _ : Fintype (Σ b, Marks b) := ftS
  let _ : Fintype (Marks i) := ftM
  let O (d : ℤ) : LineBundleClass PPlane :=
    mk (⟨Proj.twistingSheaf PP d,hTw d⟩ : InvertibleSheaf PPlane)
  have hO : O 0 = 1 := by
    change mk (⟨Proj.twistingSheaf PP 0,hTw 0⟩ : InvertibleSheaf PPlane) = 1
    rw [← LineBundleClass.mk_trivial,LineBundleClass.mk_eq_mk_iff]
    exact ⟨(Proj.unitIsoTwistingSheafZero PP).symm ≪≫ (InvertibleSheaf.trivialObjIsoUnit _).symm⟩
  have hN (n : ι → ℕ) : LineBundleClass.pullback jB
      (LineBundleClass.pullback qV (∏ b, mk (hV b).toInvertibleSheaf ^ (n b : ℤ))) =
        LineBundleClass.pullback e.hom
          (LineBundleClass.pullback (Dsel.blowupToBase ≫ w.hom) (O (n i : ℤ))) :=
    hNat n
  obtain ⟨hClass,hDegree⟩ := actual_native_real_inner_class_restriction i jB e fY qV
    (Dsel.blowupToBase ≫ w.hom)
    (fun b => mk (hV b).toInvertibleSheaf) O
    (fun a => mk (hH a).toInvertibleSheaf) (fun a => mk (hCart a).toInvertibleSheaf)
    hBaseC hO hN hOwnH hForeignH D₀ nV nH
  refine ⟨hClass,?_⟩
  intro T _ _ _ _ f
  exact hDegree k f

end
end BiranII.NativeOriginalDncInnerSelectedRealClass
