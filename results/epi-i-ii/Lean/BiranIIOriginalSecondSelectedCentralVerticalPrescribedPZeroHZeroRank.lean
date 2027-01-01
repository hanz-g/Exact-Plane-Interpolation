import BiranIIOriginalSecondSelectedCentralVerticalGammaHOneDefect
import BiranIIOriginalEntryPrescribedDirectionReadback
import BiranIINativeSelectedMarkedDirectionCorner
import BiranIINativeRationalPointFrameChoice
import BiranIIOriginalSecondSelectedCentralVerticalCanonicalHZero
import BiranIIWeightedRestrictionRankFromJetEquivalences

/-! Exact H⁰ dimension of the actual same selected vertical component plus its own horizontal jet length. Same α/vE, original dmark readback P and prescribed P₀ coker; no reselected marking or numerical check. -/
namespace BiranII.OriginalSelectedComponentPrescribedPZeroHZeroRank
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

def SelectedVerticalPZeroHZeroRank (k : Type u) [Field k] {Q : Scheme.{u}}
    (rQ : Q ⟶ Spec (CommRingCat.of k)) (N : Q.Modules)
    {ι : Type w} (s : Finset ι) (P₀ : ι → k × k) (n : ι → ℕ) (d : ℕ) : Prop :=
  let _ : Q.Over (Spec (CommRingCat.of k)) := ⟨rQ⟩
  Module.Finite k (Cohomology N 0) ∧
    Module.finrank k (Cohomology N 0) + BiranII.jetLength (fun a : s => n a.val) =
    BiranII.tri (d+1) + Module.finrank k (BiranII.Targets k (fun a : s => n a.val) ⧸
      LinearMap.range (BiranII.atSites (fun a : s => n a.val) (fun a : s => P₀ a.val) (d+1)))

end
end BiranII.OriginalSelectedComponentPrescribedPZeroHZeroRank

namespace BiranII.OriginalSecondSelectedCentralVerticalPrescribedPZeroHZeroRank
open BiranII.OriginalSecondSelectedCentralVerticalGammaHOneDefect
open BiranII.OriginalEntryPrescribedDirectionReadback
open BiranII.NativeSelectedMarkedDirectionCorner
open BiranII.NativeRationalPointFrameChoice
open BiranII.OriginalSecondSelectedCentralVerticalCanonicalHZero
open BiranII.NativeActualComponentHZeroKernelComparison
open BiranII.WeightedRestrictionRankFromJetEquivalences
open BiranII.OriginalSelectedComponentPrescribedPZeroHZeroRank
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
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalPointedCoordinateGraph

open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalSecondCenterPhysicalParameterZeroMarks

open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.OriginalSecondOwnAffineParameterZeroChart
open BiranII.OriginalSecondOwnAffineReesParameterCutGraded
open BiranII.OriginalSecondOwnAffineReesParameterCutProjCartesian
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedComparison

open BiranII.OriginalSecondPhysicalVerticalFactorInputs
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

open BiranII.OriginalSecondPhysicalVerticalWholeLineTrace
open BiranII.OriginalSecondSelectedVerticalCover
open BiranII.NativeSelectedLineProjectionFactors BiranII.NativeSelectedThreeFactorFrames
open BiranII.NativePullbackTrivialOnFrame
open scoped TensorProduct

open BiranII.OriginalSecondSelectedVerticalWeightedLineDirectImage BiranII.OriginalSecondSelectedVerticalLineGround
open BiranII.OriginalSecondSelectedVerticalPushforward BiranII.OriginalSecondSelectedVerticalGivenPlane
open BiranII.OriginalSecondSelectedVerticalIntegral BiranII.OriginalSecondSelectedVerticalWeightedEvaluation
open BiranII.OriginalLabelledPlaneNativeQuotientLift BiranII.NativeWeightedSelectedGeometryCertificate
open BiranII.NativeSelectedGroundProjection
open BiranII.OriginalSecondSelectedVerticalCanonicalWeightedHOneGeometry
open BiranII.OriginalSecondSelectedVerticalCanonicalHOneJetSquare
open BiranII.OriginalSecondSelectedVerticalCanonicalMarkDirection BiranII.OriginalEntryCanonicalMarkedDirection
open BiranII.OriginalSecondSelectedVerticalLineAmbient
open BiranII.NativeSelectedWeightedDerivedJetCokernel
open BiranII.NativeCanonicalGammaJetComparison
open BiranII.OriginalTauFirstPlaneLabels
open EPIPaperI.CriticalProjectiveX0WeightFrame EPILinearEquivCokernelOfSquare
open EPIOneMarkedRees EPI.PolynomialJet
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondSelectedVerticalCanonicalGammaJets
open BiranII.OriginalSecondSelectedCentralVerticalCohomology
open BiranII.NativeSelectedComponentGammaHOneDefect BiranII.NativeGroundLineCohomologyComparison

theorem actual_original_selected_central_vertical_prescribed_PZero_HZero_rank
    [Finite (Σ i, Marks i)] [IsSeparated π] (hProperFirst : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] (i : ι)
    (hEtBase : Etale (E.ι ≫ mu t))
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E)
    (hGood : E ≤ good t r M h0)
    [DecidableEq (Σ a, Marks a)]
    (s : Finset (Σ a, Marks a)) (weight : (Σ a, Marks a) → ℕ)
    (P₀ P : ∀ j, Marks j → k × k)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (sV : Finset ι) (weightV : ι → ℕ) (hi : i ∈ sV)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun j : Fin 2 => coord (MvPolynomial.X j)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)))
    (hAxes : ∀ (a : Marks i) (j : Fin 2),
      (M i a).graph (Polynomial.C (coord (MvPolynomial.X j))) =
        (M i a).graph Polynomial.X * algebraMap k R (nativeSigmaDirectionsFromPairs P ⟨i,a⟩ j))
    (hr : ∀ z : k, r (algebraMap k R z) = z) :
    let dir := nativeSigmaDirectionsFromPairs P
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
      let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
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
      let _bV : JG.subscheme ⟶ Vbase :=
        ((Jv i).comapIso G.toFirst).hom ≫ pullback.snd G.toFirst eV
      let _Jcent : Vbase.IdealSheafData := (Jcenter t r M E).comap eV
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
        let _Ksel : Esel.IdealSheafData := (Jbase.comap eV).comap eSel
        let _Lsel : Bsel.Modules := (Scheme.Modules.pullback gB).obj
          ((Scheme.Modules.pullback JG.subschemeι).obj Ltrue)
        let gK : CommRingCat.of k ⟶ K :=
          ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
            ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
        let _rS : Esel ⟶ Spec (CommRingCat.of k) := pullback.snd fE (Spec.map α)
        let _rB : Bsel ⟶ Spec (CommRingCat.of k) := pullback.snd (_bV ≫ fE) (Spec.map α)
        ∀ (_hα : gK ≫ α = 𝟙 (CommRingCat.of k))
          (_hPoint : Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r)),
        let fZ := L.toFirstZero ≫ fBase
        let Zk := pullback fZ (Spec.map α)
        let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
        let Jsel : Zk.IdealSheafData := (JG.comap L.toTotal).comap a
        let Mcentral := (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback L.toTotal).obj Ltrue)
        let rZ := pullback.snd fZ (Spec.map α)
        let Mvert := (Scheme.Modules.pullback Jsel.subschemeι).obj Mcentral
        let dmark : Marks i → Fin 2 → k := fun a =>
          originalEntryResidueDirection
            (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
            (hI := hI) (avoid := avoid) (owns := owns) i t r (M i a) coord hKer
        let _coords : Marks i → k × k := fun a => (dmark a 0,dmark a 1)
        HasNativeCofinalFrames Mcentral →
        (Module.finrank k (BiranII.Targets k (fun a : FOwn => weight ⟨i,a.val⟩) ⧸
          LinearMap.range (BiranII.atSites (fun a : FOwn => weight ⟨i,a.val⟩)
            (fun a : FOwn => P i a.val) (weightV i+1))) =
        Module.finrank k (BiranII.Targets k (fun a : FOwn => weight ⟨i,a.val⟩) ⧸
          LinearMap.range (BiranII.atSites (fun a : FOwn => weight ⟨i,a.val⟩)
            (fun a : FOwn => P₀ i a.val) (weightV i+1)))) →
        SelectedVerticalPZeroHZeroRank k (Jsel.subschemeι ≫ rZ) Mvert FOwn (P₀ i)
          (fun a => weight ⟨i,a⟩) (weightV i) := by
  intro dir finiteMarks fintypeMarks FOwn S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut fBase L
    z₀ y c Jv Vbase eV JG bV Jcent B cV J2 Jbase JH axis
    hReg hCut hGraph Z m₀ Ei Eabs ground Jw g fY Dline Vline Ltrue PP PPlane
    α hOpen hFlat vE hvE fE Esel Bsel eSel gB Ksel Lsel gK rS rB hα hPoint
    fZ Zk a Jsel Mcentral rZ Mvert dmark _coords _hFrame hMovedGamma
  let _ : Finite (Marks i) := finiteMarks
  let _ : Fintype (Marks i) := fintypeMarks
  let _ : Jsel.subscheme.Over (Spec (CommRingCat.of k)) := ⟨Jsel.subschemeι ≫ rZ⟩
  obtain ⟨U₀,p₀,hp₀,⟨e₀⟩⟩ := actual_native_rational_point_frame_choice (p i) D₀ hD₀
  have hPos : NativeActualComponentHZeroKernelComparison k (Jsel.subschemeι ≫ rZ) Mvert FOwn _coords
      (fun a => weight ⟨i,a⟩) (weightV i) :=
    actual_original_second_selected_central_vertical_canonical_HZero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProperFirst t r M h0 E i hEtBase hs hGood
      s weight dir D₀ hD₀ sV weightV hi U₀ p₀ hp₀ e₀ coord hKer hEtale
      V hOwn hOther hReg hCut hGraph α hOpen hFlat vE hvE hα hPoint
  have hRead : ∀ mm, dmark mm = dir ⟨i,mm⟩ := by
    intro mm
    exact actual_original_entry_residue_direction_is_prescribed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i t r (M i mm) coord hKer
      (dir ⟨i,mm⟩) (hAxes mm) hr
  have hCoords : _coords = P i := by
    funext mm
    change (dmark mm 0,dmark mm 1) = P i mm
    have hPair : (dir ⟨i,mm⟩ 0, dir ⟨i,mm⟩ 1) = P i mm := by
      change (nativeSigmaDirectionsFromPairs P ⟨i,mm⟩ 0,
        nativeSigmaDirectionsFromPairs P ⟨i,mm⟩ 1) = P i mm
      simp [nativeSigmaDirectionsFromPairs]
    exact (congrArg (fun z : Fin 2 → k => (z 0,z 1)) (hRead mm)).trans hPair
  let gamma (pts : Marks i → k × k) : ℕ := Module.finrank k
    (BiranII.Targets k (fun a : FOwn => weight ⟨i,a.val⟩) ⧸
      LinearMap.range (BiranII.atSites (fun a : FOwn => weight ⟨i,a.val⟩)
        (fun a : FOwn => pts a.val) (weightV i+1)))
  let n := fun a : FOwn => weight ⟨i,a.val⟩
  let T := BiranII.jetLength n
  let d := weightV i+1
  have hRank : Module.finrank k (LinearMap.ker
      (BiranII.atSites n (fun a : FOwn => _coords a.val) d)) + T =
      BiranII.tri d + gamma _coords :=
    marked_jet_kernel_length_eq_columns_cokernel n (fun a : FOwn => _coords a.val) d
  have hDim : Module.finrank k (Cohomology Mvert 0) + T =
      BiranII.tri d + gamma _coords :=
    (congrArg (fun z : ℕ => z + T) hPos.2.1).trans hRank
  have hMove : gamma (P i) = gamma (P₀ i) := hMovedGamma
  exact ⟨hPos.1,hDim.trans
    (congrArg (fun z : ℕ => BiranII.tri d + z) ((congrArg gamma hCoords).trans hMove))⟩
end
end BiranII.OriginalSecondSelectedCentralVerticalPrescribedPZeroHZeroRank
