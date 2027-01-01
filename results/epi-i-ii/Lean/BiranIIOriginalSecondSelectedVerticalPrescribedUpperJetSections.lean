import BiranIIOriginalSecondSelectedVerticalCanonicalBetaJets
import BiranIINativeCanonicalBetaUpperReadback
import BiranIINativeRationalPointFrameChoice
import BiranIIOriginalEntryPrescribedDirectionReadback


namespace BiranII.OriginalSecondSelectedVerticalPrescribedUpperJetSections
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
open BiranII.OriginalTauFirstPlaneLabels BiranII EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveX0WeightFrame EPILinearEquivCokernelOfSquare
open BiranII.NativeCanonicalBetaJetComparison

open BiranII.OriginalSecondSelectedVerticalCanonicalBetaJets BiranII.NativeCanonicalBetaUpperReadback
open BiranII.NativeRationalPointFrameChoice BiranII.OriginalEntryPrescribedDirectionReadback
theorem actual_original_selected_vertical_prescribed_upper_jet_sections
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
        let _Eabs : Ei ⟶ Zb := pullback.fst y (p i) ≫ m₀
        let _ground : Ei ⟶ Spec (CommRingCat.of k) := pullback.snd y (p i)
        let Jw : (Zb).IdealSheafData := ∏ b ∈ sV, ((mark b).ker.comap proj) ^ weightV b
        let g : G.obj ⟶ Zb := G.toFirst ≫ c
        let fY : G.obj ⟶ Y := g ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
        let Dline : G.obj.Modules := (Scheme.Modules.pullback fY).obj D₀
        let Vline : G.obj.Modules := (Scheme.Modules.pullback g).obj Jw.sheaf
        let Ltrue : G.obj.Modules := TauCeti.SheafOfModules.tensorProduct G.obj.sheaf Dline
          (TauCeti.SheafOfModules.tensorProduct G.obj.sheaf JH.sheaf Vline)
        let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
        let _PPlane : Scheme.{u} := Proj PP
        ∀ (α : K ⟶ CommRingCat.of k) (_hOpen : IsOpenImmersion (Spec.map α))
          (_hFlat : Flat (Spec.map α)) (vE : Vbase ⟶ F) (_hvE : vE ≫ fCut = eV),
        let fE : Vbase ⟶ Spec K := vE ≫ fBase
        let Esel : Scheme.{u} := pullback fE (Spec.map α)
        let Bsel : Scheme.{u} := pullback (_bV ≫ fE) (Spec.map α)
        let eSel : Esel ⟶ Vbase := pullback.fst fE (Spec.map α)
        let gB : Bsel ⟶ JG.subscheme := pullback.fst (_bV ≫ fE) (Spec.map α)
        let _Hsel : Bsel.IdealSheafData := (JH.comap JG.subschemeι).comap gB
        let _Ksel : Esel.IdealSheafData := (Jbase.comap eV).comap eSel
        let Lsel : Bsel.Modules := (Scheme.Modules.pullback gB).obj
          ((Scheme.Modules.pullback JG.subschemeι).obj Ltrue)
        let gK : CommRingCat.of k ⟶ K :=
          ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
            ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
        let _rS : Esel ⟶ Spec (CommRingCat.of k) := pullback.snd fE (Spec.map α)
        let rB : Bsel ⟶ Spec (CommRingCat.of k) := pullback.snd (_bV ≫ fE) (Spec.map α)
        ∀ (_hα : gK ≫ α = 𝟙 (CommRingCat.of k))
          (_hPoint : Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r)),
        let coords : Marks i → k × k := fun a => (dir ⟨i,a⟩ 0,dir ⟨i,a⟩ 1)
        NativeCanonicalUpperJetSections k rB Lsel FOwn coords (fun a => weight ⟨i,a⟩) (weightV i) := by
  intro finiteMarks fintypeMarks FOwn S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut fBase
    z₀ y c Jv Vbase eV JG bV B cV J2 Jbase JH axis
    hReg hCut hGraph Z m₀ Ei Eabs ground Jw g fY Dline Vline Ltrue PP PPlane
    α hOpen hFlat vE hvE fE Esel Bsel eSel gB Hsel Ksel Lsel gK rS rB hα hPoint coords
  let _ : Finite (Marks i) := finiteMarks
  let _ : Fintype (Marks i) := fintypeMarks
  obtain ⟨U₀,p₀,hp₀,⟨e₀⟩⟩ := actual_native_rational_point_frame_choice (p i) D₀ hD₀
  obtain ⟨bSel,lE,eP,_mZero,_mOwn,_mSel,_HS,_hCanon,_hProj,_hRead,_hIso,_hGround,
    _hZero,_hOwnMark,_hSel,_hK,_hDisj,hTail⟩ :=
    actual_original_selected_vertical_canonical_beta_jets
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProperFirst t r M h0 E i hEtBase hs hGood s weight dir
      D₀ hD₀ sV weightV hi U₀ p₀ hp₀ e₀ coord hKer hEtale
      V hOwn hOther hReg hCut hGraph α hOpen hFlat vE hvE hα hPoint
  let dOld : Marks i → Fin 2 → k := fun a =>
    originalEntryResidueDirection
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i t r (M i a) coord hKer
  let pOld : Marks i → k × k := fun a => (dOld a 0,dOld a 1)
  let w : Esel ⟶ PPlane := (eSel ≫ lE) ≫ eP.hom
  have hDir : dOld = (fun a : Marks i => dir ⟨i,a⟩) := by
    funext a
    exact actual_original_entry_residue_direction_is_prescribed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i t r (M i a) coord hKer
      (dir ⟨i,a⟩) (hAxes a) hr
  let pairDirections : (Marks i → Fin 2 → k) → Marks i → k × k :=
    fun dd aa => (dd aa 0,dd aa 1)
  have hpEq : pOld = coords := congrArg pairDirections hDir
  have hUpper : NativeCanonicalUpperJetSections k rB Lsel FOwn pOld
      (fun a => weight ⟨i,a⟩) (weightV i) :=
    actual_native_canonical_beta_upper_readback k rB bSel w Hsel Lsel FOwn pOld
      (fun a => weight ⟨i,a⟩) (weightV i) ((eSel ≫ lE) ≫ Eabs = (eSel ≫ eV) ≫ c) hTail.2
  let Payload : (Marks i → k × k) → Prop := fun pts =>
    NativeCanonicalUpperJetSections k rB Lsel FOwn pts (fun a => weight ⟨i,a⟩) (weightV i)
  exact Eq.mp (congrArg Payload hpEq) hUpper

end
end BiranII.OriginalSecondSelectedVerticalPrescribedUpperJetSections
