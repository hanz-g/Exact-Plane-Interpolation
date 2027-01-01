import BiranIIOriginalSecondFormalGenericWeightedSections
import BiranIIOriginalSecondBaseChangedWeightedMarkRoster
import BiranIINativeWeightedLineKernel
/-! Actual original generic horizontal weighted line sections over true
fraction L: same native D₀,H,V on named G, true V unit and actual horizontal
base ideal K on same T≅Y_L. The equivalence is L-linear, not arbitrary
module or model scheme. -/
namespace BiranII.OriginalSecondFormalGenericWeightedJetKernel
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


open BiranII.OriginalSecondRelativeReesMarkedChartSpec
open BiranII.OriginalSelectedFormalBranchFlat
local notation "L" => (FractionRing (PowerSeries k))
local notation "iL" => (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L)))
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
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
open EPI.ActualSiteTensorSection BiranII.NativeIsoGroundGlobalSections BiranII.NativePushforwardGlobalSectionsCokernel
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj₁" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "oldMark" i:arg => (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
  (π := π) (p := p) (hbase := hbase) i)
open BiranII.OriginalSecondFormalGenericWeightedSections
open BiranII.OriginalSecondBaseChangedWeightedMarkRoster
open BiranII.NativeWeightedLineKernel
theorem actual_original_second_formal_generic_weighted_jet_kernel
    [IsIntegral Y] [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    [Etale (E.ι ≫ mu t)] (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe))
    [DecidableEq (Σ i, Marks i)]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (sV : Finset ι) (nV : ι → ℕ) (dir : (Σ i, Marks i) → Fin 2 → k)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let _S : Scheme.{u} := physicalSecondReesBase R
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let g := iL ≫ l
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
        let F := pullback G.toFirst f
        let pF := pullback.snd G.toFirst f
        let j := pullback.fst G.toFirst f
        let K₀ : X'.IdealSheafData := ∏ a ∈ s, ((qE a).ker) ^ weight a
        let K := K₀.comap f
        let JH : G.obj.IdealSheafData := ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
        let JV : (Zb).IdealSheafData := ∏ i ∈ sV, (((oldMark i).ker).comap proj₁) ^ nV i
        let cX : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
        let pZ : T ⟶ Zb := (f ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
        let qV : G.obj ⟶ Zb := G.toFirst ≫ cX
        let toY : T ⟶ Y := pZ ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        let fY : G.obj ⟶ Y := qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        let Ltrue := siteTensor ((Scheme.Modules.pullback fY).obj D₀) (siteTensor JH.sheaf ((Scheme.Modules.pullback qV).obj JV.sheaf))
        let _ : T.Over (Spec (CommRingCat.of L)) := ⟨pullback.snd pE g⟩
        let _ : F.Over (Spec (CommRingCat.of L)) := ⟨pF ≫ pullback.snd pE g⟩
        ∃ mSel : (Σ i, Marks i) → (Spec (CommRingCat.of L) ⟶ T),
          (∀ a, IsPullback (mSel a) g f (qE a) ∧ mSel a ≫ pullback.snd pE g = 𝟙 (Spec (CommRingCat.of L)) ∧
            IsClosedImmersion (mSel a) ∧ (mSel a).ker = (qE a).ker.comap f) ∧
          Pairwise (fun a b => Disjoint (((mSel a).ker).support : Set ↥T) (((mSel b).ker).support : Set ↥T)) ∧
          K = (∏ a ∈ s, (mSel a).ker ^ weight a) ∧
          Nonempty (Γ((Scheme.Modules.pullback j).obj Ltrue,⊤) ≃ₗ[L]
            LinearMap.ker (nativeGroundWeightedTupleEval L s (fun a => (mSel a).ker) weight
              ((Scheme.Modules.pullback toY).obj D₀))) := by
  classical
  intro S X₀ pX X' pE g T f J V U W D qE hOwn hOther G axis hGraphs F pF j K₀ K JH JV cX pZ qV toY fY Ltrue overT overF
  let _ : T.Over (Spec (CommRingCat.of L)) := overT
  let _ : F.Over (Spec (CommRingCat.of L)) := overF
  obtain ⟨e₀⟩ := actual_original_second_formal_generic_weighted_sections
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E l hl s weight sV nV dir D₀ hD₀ V hOwn hOther hGraphs
  obtain ⟨mSel,hm,hDisj,hK⟩ := actual_original_second_base_changed_weighted_mark_roster
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E g s weight V hOwn hOther
  let Q := (Scheme.Modules.pullback toY).obj D₀
  have hQ : HasNativeCofinalFrames Q := pullback_hasNativeCofinalFrames toY D₀ hD₀
  obtain ⟨eK,_⟩ := actual_native_finite_weighted_line_kernel L s (fun a => (mSel a).ker)
    weight K hK hDisj Q hQ
  exact ⟨mSel,hm,hDisj,hK,⟨e₀.trans eK⟩⟩

end
end BiranII.OriginalSecondFormalGenericWeightedJetKernel
