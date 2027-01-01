import EPISharedFormalCohomology
import BiranIIOriginalSecondFormalTotalHigherRetainedVerticalComparison
import BiranIIOriginalFirstSelectedFormalHigherFromZero
import BiranIIOriginalFirstSelectedFormalUnweightedAllDegree
import BiranIINativeFormalNestedCompositeCohomology
import BiranIINativeCofinalLineOfficialInvertible
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-! The actual original arbitrary integral proper surface Y, with both original nonnegative
weight masks on the SAME selected formal l. Higher cohomology on the literal composite family
is identified with its original base line on Y_R and with its scalar extension from k.
No cohomology finiteness or vanishing is assumed; the actual line and marking are unchanged. -/
namespace BiranII.OriginalSecondFormalCompositeHigherBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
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


open BiranII.OriginalSecondRelativeReesMarkedChartSpec
open BiranII.OriginalSelectedFormalBranchFlat
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open BiranII.OriginalSecondBaseWeightedMarkedIdeal BiranII.WeightedHorizontalComplement
open BiranII.NativeFlatPulledWeightedDirectImage BiranII.NativeIdealDirectImage
open BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstSelectedFormalGenericIso BiranII.OriginalFirstSelectedFormalGenericFibre
open BiranII.OriginalFormalFractionParameter BiranII.OriginalSecondFormalGenericFibre
open BiranII.OriginalSecondFormalGenericOff BiranII.OriginalFirstGenericVerticalIdealUnit
open BiranII.OriginalSecondGenericWeightedDirectImage BiranII.NativeGenericWeightedLineDropVertical
open BiranII.NativeWeightedLineDirectImage BiranII.NativeFlatPulledReesCharts
open BiranII.OriginalSecondHorizontalRegularAtlas BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open EPI.ActualSiteTensorSection
open BiranII.NativeFlatPulledWeightedHOneOverRing BiranII.SecondNativeWholeLineCofinalFrames
open BiranII.OriginalFirstSelectedFormalTotalIntegral BiranII.OriginalSecondFormalTotalIntegral
open BiranII.NativeTotalWeightedLineRetainVertical
open BiranII.NativeFlatPulledAffineChart BiranII.NativeFlatPulledGraphOffNonempty
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj₁" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "oldMark" i:arg => (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
  (π := π) (p := p) (hbase := hbase) i)
open BiranII.OriginalSecondFormalTotalWeightedAllDegreeComparison
open BiranII.OriginalSecondFormalTotalFatSectionsFinite
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeLocalClosedMarkedHigherCohomology
open BiranII.OriginalSecondFormalTotalHigherRetainedVerticalComparison
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstSelectedFormalHigherFromZero BiranII.OriginalFirstSelectedFormalHigherWeightIncrement
open BiranII.OriginalFirstSelectedFormalUnweightedAllDegree
open BiranII.NativeFormalNestedCompositeCohomology BiranII.NativeCofinalLineOfficialInvertible
open scoped TensorProduct

/-- Evaluate a property of the pulled-back line on the composite family.
The chosen branch, affine neighbourhoods and both weight systems are fixed
before the property is evaluated. -/
abbrev OnComposite [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    [DecidableEq (Σ i, Marks i)]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (sV : Finset ι) (nV : ι → ℕ) (dir : (Σ i, Marks i) → Fin 2 → k)
    (D₀ : Y.Modules)
    (P : ∀ {X : Scheme.{u}}, (X ⟶ Spec (CommRingCat.of (PowerSeries k))) → X.Modules → Prop) :
    Prop :=
    let _S : Scheme.{u} := physicalSecondReesBase R
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let g := l
    let T := pullback pE g
    let f := pullback.fst pE g
    let J : X'.IdealSheafData := Jcenter t r M E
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
      let axis (a : Σ i, Marks i) (u : Fin 2) : Γ(E.toScheme,⊤) :=
        (originalPrincipalRatioCoeff E).hom (algebraMap k R (dir a u))
      ∀ (_graphs : ∀ a, ∃ φ : MvPolynomial (Fin 2) Γ(E.toScheme,⊤) →+* Γ(X',(V a).val),
          J.ideal (V a) = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧ φ.Etale),
        let _F := pullback G.toFirst f
        let _pF := pullback.snd G.toFirst f
        let _j := pullback.fst G.toFirst f
        let K₀ : X'.IdealSheafData := ∏ a ∈ s, ((qE a).ker) ^ weight a
        let _K := K₀.comap f
        let JH : G.obj.IdealSheafData := ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
        let JV : (Zb).IdealSheafData := ∏ i ∈ sV, (((oldMark i).ker).comap proj₁) ^ nV i
        let cX : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
        let pZ : T ⟶ Zb := (f ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
        let qV : G.obj ⟶ Zb := G.toFirst ≫ cX
        let _toY : T ⟶ Y := pZ ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        let fY : G.obj ⟶ Y := qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        let Ltrue := siteTensor ((Scheme.Modules.pullback fY).obj D₀) (siteTensor JH.sheaf ((Scheme.Modules.pullback qV).obj JV.sheaf))
        let pG := G.toFirst ≫ pE
        let _Xtotal := pullback pG l
        let jA := pullback.fst pG l
        let rA := pullback.snd pG l
        let MA := (Scheme.Modules.pullback jA).obj Ltrue
        P rA MA

def FormalCompositeHigherBaseChangeComparison (k : Type u) [Field k] {X YR Y : Scheme.{u}}
    (rA : X ⟶ Spec (CommRingCat.of (PowerSeries k)))
    (rY : YR ⟶ Spec (CommRingCat.of (PowerSeries k))) (π : Y ⟶ Spec (CommRingCat.of k))
    (MA : X.Modules) (DR : YR.Modules) (D₀ : Y.Modules) : Prop :=
  let _ : X.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rA⟩
  let _ : YR.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rY⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  ∀ degree : ℕ,
    Nonempty (Cohomology MA (degree+2) ≃ₗ[PowerSeries k] Cohomology DR (degree+2)) ∧
    Nonempty (Cohomology MA (degree+2) ≃ₗ[PowerSeries k]
      (PowerSeries k ⊗[k] Cohomology D₀ (degree+2)))

theorem actual_original_second_formal_composite_higher_base_change
    [IsIntegral Y] [Finite (Σ i, Marks i)] [IsProper π]
    (hProper : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    [Etale (E.ι ≫ mu t)] (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe))
    [DecidableEq (Σ i, Marks i)]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (sV : Finset ι) (nV : ι → ℕ) (dir : (Σ i, Marks i) → Fin 2 → k)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
        Ideal.span (Set.range fun a : Fin 2 => coord i (MvPolynomial.X a)))
    (hEt : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))) :
    OnComposite π p hbase A v hv I hI avoid owns
      t r M h0 E l s weight sV nV dir D₀ fun rA MA =>
        let gk := Spec.map (CommRingCat.ofHom (algebraMap k (PowerSeries k)))
        let YR := pullback π gk
        let rY : YR ⟶ Spec (CommRingCat.of (PowerSeries k)) := pullback.snd π gk
        let DR := (Scheme.Modules.pullback (pullback.fst π gk)).obj D₀
        FormalCompositeHigherBaseChangeComparison k rA rY π MA DR D₀ := by
  classical
  unfold BiranII.OriginalSecondFormalCompositeHigherBaseChange.OnComposite
  intro S X₀ pX X' pE g T f J V U W D qE hOwn hOther G axis hGraphs F pF j K₀ K JH JV cX pZ qV toY fY Ltrue pG Xtotal jA rA MA gk YR rY DR
  let Dfirst := (Scheme.Modules.pullback toY).obj D₀
  let Q := siteTensor Dfirst ((Scheme.Modules.pullback pZ).obj JV.sheaf)
  let MF := (Scheme.Modules.pullback j).obj Ltrue
  let _ : T.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨pullback.snd pE g⟩
  let _ : F.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨pF ≫ pullback.snd pE g⟩
  let _ : Xtotal.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rA⟩
  let _ : YR.Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨rY⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  have hComp : FormalTotalHigherRetainedVerticalComparison (PowerSeries k)
      (pF ≫ pullback.snd pE g) (pullback.snd pE g) MF Q :=
    actual_original_second_formal_total_higher_retained_vertical_comparison
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
      hProper t r M h0 E l hl s weight sV nV dir D₀ hD₀ V hOwn hOther hGraphs
  obtain ⟨_,_,_,_,hCA⟩ := actual_native_formal_nested_composite_cohomology
    (PowerSeries k) G.toFirst pE l Ltrue
  change ∀ degree : ℕ,
    Nonempty (Cohomology MA (degree+2) ≃ₗ[PowerSeries k] Cohomology DR (degree+2)) ∧
    Nonempty (Cohomology MA (degree+2) ≃ₗ[PowerSeries k]
      (PowerSeries k ⊗[k] Cohomology D₀ (degree+2)))
  intro degree
  have hW : FormalHigherWeightStep k (pullback.snd pE g) Dfirst Q degree :=
    actual_original_first_selected_formal_higher_from_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
      t E l hl sV nV D₀ hD₀ coord hKer hEt degree
  have hBase : FormalFirstUnweightedAllDegreeComparison k (pullback.snd pE g)
      rY Dfirst DR (degree+2) :=
    actual_original_first_selected_formal_unweighted_all_degree
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
      t E l hl D₀ hD₀ coord hKer hEt (degree+2)
  obtain ⟨eFQ⟩ := hComp degree
  obtain ⟨eFA⟩ := hCA (degree+2)
  obtain ⟨eQD⟩ := hW
  obtain ⟨eDR⟩ := hBase
  let eAD : Cohomology MA (degree+2) ≃ₗ[PowerSeries k] Cohomology DR (degree+2) :=
    ((eFA.symm.trans eFQ).trans eQD).trans eDR
  let eBC : (PowerSeries k ⊗[k] Cohomology D₀ (degree+2)) ≃ₗ[PowerSeries k] Cohomology DR (degree+2) :=
    EPI.Shared.Formal.baseChange π D₀ hD₀ (degree+2)
  exact ⟨⟨eAD⟩,⟨eAD.trans eBC.symm⟩⟩
end
end BiranII.OriginalSecondFormalCompositeHigherBaseChange
