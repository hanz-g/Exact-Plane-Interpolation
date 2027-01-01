


import BiranIIOriginalSecondSelectedAttachingPrescribedJetDefect
import BiranIIOriginalSecondSelectedAttachingMapGeometry
import BiranIINativeSelectedAttachingTopLayerTrace

namespace BiranII.OriginalSecondSelectedAttachingPrescribedTopLayer
open BiranII.NativeWeightedLineDirectImage BiranII.OriginalSecondSelectedVerticalWeightedDirectImage
open BiranII.NativeSelectedLineProjectionFactors BiranII.OriginalSecondSelectedVerticalCover
open EPI.ActualSiteTensorSection
open BiranII.NativeIdealDirectImage
open EPI.ActualNativeRegularIdealPullback
open BiranII.RegularPrincipalIdealOpenCover BiranII.WeightedHorizontalComplement
open BiranII.SecondReesPhysicalCutCoverCore BiranII.SecondGraphIdealRegularAtlas
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.OriginalSecondOwnAffineReesParameterCutProjCartesian
open scoped BigOperators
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



local notation "good" => (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

open BiranII.OriginalFirstPhysicalSecondAffineRees

open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open reesAlgebra


open BiranII.OriginalSecondOwnAffineReesOffCenterIso BiranII.OpenChartOffSupportSeam

open BiranII.OriginalSecondOwnAffineOffCenterCartesian
open BiranII.OriginalSecondRelativeGlueBase
open BiranII.SecondRelativeReesFixedDiagram

open BiranII.OriginalSecondRelativeReesPhysicalCharts
open BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalPointedCoordinateGraph

open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalSecondCenterPhysicalParameterZeroMarks

open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.OriginalSecondOwnAffineParameterZeroChart
open BiranII.OriginalSecondOwnAffineReesParameterCutGraded
open BiranII.OriginalSecondOwnAffineReesParameterCutProjCartesian
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedComparison

open BiranII.OriginalFirstPrebaseWeightedVerticalFramedOpen
open BiranII.OriginalSecondPhysicalVerticalHorizontalRegularAtlas
open BiranII.OriginalSecondHorizontalRegularAtlas
open BiranII.VerticalWholeLineRegularHorizontal
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mark" j:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) j)
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

open BiranII.OriginalSecondSelectedVerticalCover
open BiranII.NativeSelectedLineProjectionFactors BiranII.NativeSelectedThreeFactorFrames
open BiranII.NativePullbackTrivialOnFrame
open scoped TensorProduct

open BiranII.NativeSelectedGroundProjection
open BiranII.OriginalSecondSelectedVerticalCanonicalWeightedLineGrounded
open BiranII.OriginalSecondSelectedVerticalWeightedEvaluation
open BiranII.NativeSelectedGroundProjection
open BiranII.NativeSelectedWeightedDegreeHZero BiranII.NativeWeightedLineKernel

open BiranII.OriginalSecondSelectedVerticalWeightedBeta
open BiranII.OriginalSecondSelectedVerticalCanonicalMarkDirection BiranII.OriginalEntryCanonicalMarkedDirection
open BiranII.OriginalSecondSelectedVerticalLineAmbient BiranII.NativeSelectedBetaJetKernel
open BiranII.SelectedOriginalWeightedJetDefects
open BiranII.OriginalSecondSelectedVerticalCanonicalBetaJets
open BiranII.OriginalSecondSelectedAttachingRestrictionKernel
open BiranII.NativeSelectedTwoWitnessAlignment BiranII.NativeAttachingRestrictionJetRank
open BiranII.NativeSelectedAttachingRestrictionKernel
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeClosedLineDiagram
open BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.OriginalTauFirstPlaneLabels BiranII EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveX0WeightFrame EPILinearEquivCokernelOfSquare
open BiranII.NativeSelectedAttachingDefectComparison
open BiranII.NativeRationalPointFrameChoice BiranII.OriginalEntryPrescribedDirectionReadback
open BiranII.OriginalSecondSelectedAttachingJetDefect
open BiranII.OriginalSecondSelectedAttachingPrescribedJetDefect
open BiranII.OriginalSecondSelectedAttachingMapGeometry
open BiranII.NativeSelectedAttachingTopLayerTrace BiranII.NativeAttachingTopLayerComparison
open BiranII.NativeIdealDirectImage BiranII.ProjectiveLabelledHyperplaneMap
theorem actual_original_selected_attaching_prescribed_top_layer
    [Finite (Σ i, Marks i)] [IsSeparated π] (hProperFirst : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] (i : ι)
    (hEtBase : Etale (E.ι ≫ mu t))
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E)
    (hGood : E ≤ good t r M h0)
    [DecidableEq (Σ a, Marks a)]
    (s : Finset (Σ a, Marks a)) (weight : (Σ a, Marks a) → ℕ)
    (dir : (Σ a, Marks a) → Fin 2 → k)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (sV : Finset ι) (weightV : ι → ℕ) (hi : i ∈ sV)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun j : Fin 2 => coord (MvPolynomial.X j)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)))
    (hr : ∀ z : k, r (algebraMap k R z) = z)
    (hAxes : ∀ (a : Marks i) (j : Fin 2),
      (M i a).graph (Polynomial.C (coord (MvPolynomial.X j))) =
        (M i a).graph Polynomial.X * algebraMap k R (dir ⟨i,a⟩ j)) :
    let _ : Finite (Marks i) := Finite.of_injective (fun a => (⟨i,a⟩ : Σ j, Marks j)) (by
      intro a b h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    let _ : Fintype (Marks i) := Fintype.ofFinite (Marks i)
    let FOwn : Finset (Marks i) := Finset.univ.filter (fun a =>
      (⟨i,a⟩ : Σ j, Marks j) ∈ s)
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
      let fBase : F ⟶ Spec K := pullback.snd pE sZero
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
      let _bV : JG.subscheme ⟶ Vbase :=
        ((Jv i).comapIso G.toFirst).hom ≫ pullback.snd G.toFirst eV
      let B (a : Σ b, Marks b) : CommRingCat.{u} := Γ(X', U a)
      let cV (a : Σ b, Marks b) : C ⟶ B a := originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E (V a)
      let J2 (a : Σ b, Marks b) : Ideal (B a) := originalFirstPhysicalSecondAffineIdeal (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let Jbase : X'.IdealSheafData := ∏ a ∈ s, (qE a).ker ^ weight a
      let JH : G.obj.IdealSheafData :=
        ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
      let axis (a : Σ b, Marks b) (b : Fin 2) : C := uE (algebraMap k R (dir a b))
      ∀ (_hReg : ∀ (a : Marks i) (n : ℕ), IsLeftRegular
        (Ideal.Quotient.mk (J2 ⟨i,a⟩ ^ n) ((cV ⟨i,a⟩).hom (uE t))))
        (_hCut : ∀ a : Σ j, Marks j,
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι)
        (_hGraph : ∀ a : Σ b, Marks b, ∃ φ : MvPolynomial (Fin 2) C →+* B a,
          J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧
          φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = (cV a).hom ∧ φ.Flat),
        let Z : Scheme.{u} := pullback Pu z₀
        let m₀ : Z ⟶ Zb := pullback.fst Pu z₀
        let Ei : Scheme.{u} := pullback y (p i)
        let Eabs : Ei ⟶ Zb := pullback.fst y (p i) ≫ m₀
        let ground : Ei ⟶ Spec (CommRingCat.of k) := pullback.snd y (p i)
        let Jw : (Zb).IdealSheafData := ∏ b ∈ sV, ((mark b).ker.comap proj) ^ weightV b
        let g : G.obj ⟶ Zb := G.toFirst ≫ c
        let fY : G.obj ⟶ Y := g ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
        let Dline : G.obj.Modules := (Scheme.Modules.pullback fY).obj D₀
        let Vline : G.obj.Modules := (Scheme.Modules.pullback g).obj Jw.sheaf
        let Ltrue : G.obj.Modules := TauCeti.SheafOfModules.tensorProduct G.obj.sheaf Dline
          (TauCeti.SheafOfModules.tensorProduct G.obj.sheaf JH.sheaf Vline)
        let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
        let PPlane : Scheme.{u} := Proj PP
        ∀ (α : K ⟶ CommRingCat.of k) (_hOpen : IsOpenImmersion (Spec.map α))
          (_hFlat : Flat (Spec.map α)) (vE : Vbase ⟶ F) (_hvE : vE ≫ fCut = eV),
        let fE : Vbase ⟶ Spec K := vE ≫ fBase
        let Esel : Scheme.{u} := pullback fE (Spec.map α)
        let Bsel : Scheme.{u} := pullback (_bV ≫ fE) (Spec.map α)
        let eSel : Esel ⟶ Vbase := pullback.fst fE (Spec.map α)
        let gB : Bsel ⟶ JG.subscheme := pullback.fst (_bV ≫ fE) (Spec.map α)
        let Hsel : Bsel.IdealSheafData := (JH.comap JG.subschemeι).comap gB
        let Ksel : Esel.IdealSheafData := (Jbase.comap eV).comap eSel
        let Lsel : Bsel.Modules := (Scheme.Modules.pullback gB).obj
          ((Scheme.Modules.pullback JG.subschemeι).obj Ltrue)
        let gK : CommRingCat.of k ⟶ K :=
          ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
            ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
        let rS : Esel ⟶ Spec (CommRingCat.of k) := pullback.snd fE (Spec.map α)
        let rB : Bsel ⟶ Spec (CommRingCat.of k) := pullback.snd (_bV ≫ fE) (Spec.map α)
        ∀ (_hα : gK ≫ α = 𝟙 (CommRingCat.of k))
          (_hPoint : Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r)),
        let Ua : Z.Opens := y ⁻¹ᵁ ((BiranII.OriginalFirstPrebaseSurfaceZeroSection.originalFirstPrebaseSurfaceZeroSection π) ⁻¹ᵁ
          originalAbsoluteFirstCenterOffSupport (π := π) I)
        let Ipre := (Ua.ι ≫ m₀).ker
        let I_B : Bsel.IdealSheafData := Ipre.comap ((gB ≫ JG.subschemeι) ≫ g)
        ∃ (bSel : Bsel ⟶ Esel) (lE : Vbase ⟶ Ei) (eP : Ei ≅ PPlane)
          (mZero : ∀ _a : Σ j, Marks j, Spec K ⟶ F)
          (mOwn : Marks i → (Spec K ⟶ Vbase))
          (mSel : Marks i → (Spec (CommRingCat.of k) ⟶ Esel)),
          IsPullback gB bSel _bV eSel ∧
          BiranII.OriginalFirstPlaneCoordinateWitness.OriginalFirstPlaneCoordinates
            (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
            (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP ∧
          eP.hom ≫ Proj.toSpecCoeff (R := k) PP = ground ∧
          JG.subschemeι ≫ g = (_bV ≫ lE) ≫ Eabs ∧
          IsIso ((eSel ≫ lE) ≫ eP.hom) ∧
          ((eSel ≫ lE) ≫ eP.hom) ≫ Proj.toSpecCoeff (R := k) PP = rS ∧
          (∀ a, IsPullback (mZero a) sZero fCut (qE a) ∧ mZero a ≫ fBase = 𝟙 (Spec K) ∧
            IsClosedImmersion (mZero a)) ∧
          (∀ a, mOwn a ≫ vE = mZero ⟨i,a⟩ ∧ mOwn a ≫ (vE ≫ fBase) = 𝟙 (Spec K) ∧
            IsClosedImmersion (mOwn a)) ∧
          (∀ a, IsPullback (mSel a) (Spec.map α) eSel (mOwn a) ∧
            mSel a ≫ rS = 𝟙 (Spec (CommRingCat.of k)) ∧ IsClosedImmersion (mSel a) ∧
            (mSel a).ker = (mOwn a).ker.comap eSel) ∧
          Ksel = (∏ a ∈ FOwn, (mSel a).ker ^ weight ⟨i,a⟩) ∧
          Pairwise (fun a b : Marks i => Disjoint (((mSel a).ker).support : Set ↥Esel)
            (((mSel b).ker).support : Set ↥Esel)) ∧

          let dmark : Marks i → Fin 2 → k := fun a => dir ⟨i,a⟩
          let coords : Marks i → k × k := fun a => (dmark a 0,dmark a 1)
          let w := (eSel ≫ lE) ≫ eP.hom
          (∀ a, mSel a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
            Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (coords a)))) ≫ xZeroParameterization k) ∧
          NativeAttachingJetDefectComparison k rB bSel w Hsel I_B Lsel FOwn coords
            (fun a => weight ⟨i,a⟩) (weightV i) ((eSel ≫ lE) ≫ Eabs = (eSel ≫ eV) ≫ c) ∧
          NativeCanonicalAttachingTopLayerComparison k rB bSel w I_B Lsel FOwn coords
            (fun a => weight ⟨i,a⟩) (weightV i)
 := by
  intro finiteMarks fintypeMarks FOwn S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut fBase
    z₀ y c Jv Vbase eV JG bV B cV J2 Jbase JH axis
    hReg hCut hGraph Z m₀ Ei Eabs ground Jw g fY Dline Vline Ltrue PP PPlane
    α hOpen hFlat vE hvE fE Esel Bsel eSel gB Hsel Ksel Lsel gK rS rB hα hPoint Ua Ipre I_B
  let _ : Finite (Marks i) := finiteMarks
  let _ : Fintype (Marks i) := fintypeMarks
  obtain ⟨U₀,p₀,hp₀,⟨e₀⟩⟩ := actual_native_rational_point_frame_choice (p i) D₀ hD₀
  obtain ⟨bSel,lE,eP,mZero,mOwn,mSel,HS,hCanon,hProj,hRead,hIso,hGround,hZero,hOwnMark,hSel,hK,hDisj,hRank⟩ :=
    actual_original_selected_attaching_prescribed_jet_defect
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProperFirst t r M h0 E i hEtBase hs hGood s weight dir
      D₀ hD₀ sV weightV hi coord hKer hEtale hr hAxes
      V hOwn hOther hReg hCut hGraph α hOpen hFlat vE hvE hα hPoint
  refine ⟨bSel,lE,eP,mZero,mOwn,mSel,HS,hCanon,hProj,hRead,hIso,hGround,hZero,hOwnMark,hSel,hK,hDisj,?_⟩
  intro dmark coords w
  obtain ⟨hm,hDefect⟩ := hRank
  refine ⟨hm,hDefect,?_⟩
  have hAmbient : (eSel ≫ lE) ≫ Eabs = (eSel ≫ eV) ≫ c :=
    native_attaching_defect_ambient_readback k rB bSel w Hsel I_B Lsel FOwn coords
      (fun a => weight ⟨i,a⟩) (weightV i) _ hDefect
  obtain ⟨b',l',eP',HS',hCanon',hAmbient',_hIso',_hGround',hMap⟩ :=
    actual_original_selected_attaching_map_geometry
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProperFirst t r M h0 E hEtBase hs i s weight dir
      D₀ hD₀ sV weightV hi U₀ p₀ hp₀ e₀ coord hKer hEtale V hOwn hOther
      hReg hCut hGraph α hOpen hFlat vE hvE hα hPoint
  let _ : IsOpenImmersion eSel := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (IsPullback.of_hasPullback fE (Spec.map α)).flip hOpen
  let _ : IsClosedImmersion (pullback.fst y (p i)) :=
    BiranII.OriginalFirstPrebaseExceptionalFibre.actual_original_first_prebase_exceptional_fibre_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i
  let _ : IsClosedImmersion m₀ :=
    BiranII.OriginalFirstPrebaseStrictSurfaceImage.actual_original_first_prebase_absolute_cut_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
  let _ : Mono Eabs := inferInstanceAs (Mono (pullback.fst y (p i) ≫ m₀))
  have hPP : eP.hom = eP'.hom :=
    actual_original_first_plane_coordinate_witness_unique
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP eP' hCanon hCanon'
  obtain ⟨hb,hw⟩ := actual_native_selected_two_witnesses_agree
    gB bV eSel bSel b' HS HS' lE l' Eabs ((eSel ≫ eV) ≫ c) hAmbient hAmbient' eP.hom eP'.hom hPP
  let MapWitness (z : Bsel ⟶ Esel) (f : Esel ⟶ PPlane) : Prop :=
    ∃ eR : I_B.subscheme ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k),
      eR.hom ≫ projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)) =
        (I_B.subschemeι ≫ z) ≫ f ∧ Hsel.comap I_B.subschemeι = ⊤ ∧
      Nonempty (Lsel ≅ siteTensor ((Scheme.Modules.pullback z).obj
        ((Scheme.Modules.pullback f).obj (Proj.twistingSheaf PP (weightV i : ℤ)))) Hsel.sheaf) ∧
      ∃ eH : (Scheme.Modules.pushforward z).obj Hsel.sheaf ≅ Ksel.sheaf,
        eH.hom ≫ Ksel.sheafι ≫ nativeStructureDirectImage z =
          (Scheme.Modules.pushforward z).map Hsel.sheafι
  have hMap' : MapWitness b' ((eSel ≫ l') ≫ eP'.hom) := hMap
  have hAligned : MapWitness bSel w := by
    change MapWitness bSel ((eSel ≫ lE) ≫ eP.hom)
    rw [hb,hw]
    exact hMap'
  obtain ⟨eR,hTraceR,hOff,⟨eL⟩,eH,hInc⟩ := hAligned
  let _ : IsIso w := hIso
  let _ : IsOpenImmersion (Spec.map α) := hOpen
  have hOver : bSel ≫ rS = rB :=
    actual_native_selected_pullback_projection_over_same_ground bV fE (Spec.map α) bSel HS.w
  exact actual_native_selected_attaching_top_layer_trace k rB rS bSel w hOver hGround
    I_B Hsel Ksel Lsel (weightV i) eR hTraceR hOff eL eH hInc FOwn mSel coords
    (fun a => weight ⟨i,a⟩) (fun a => (hSel a).2.2.1) hm hK hDisj

end
end BiranII.OriginalSecondSelectedAttachingPrescribedTopLayer
