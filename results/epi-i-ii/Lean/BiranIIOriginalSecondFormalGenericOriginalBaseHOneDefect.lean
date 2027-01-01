import BiranIINativeFormalPlaneHOneDefectAssembly
import BiranIIOriginalFirstSelectedFormalGenericCohomologyCompare
import BiranIIOriginalSecondFormalGenericSmoothFatLength

/-! Exact original arbitrary proper smooth dimension-two Y generic H¹
defect, on the SAME physical F,T,l and all weighted labels. The actual
closed evaluation and finite fat target are unchanged; base H¹ need not
vanish. Only its actual finite dimension is supplied, as needed for
the original finite-dimensional rank identity. No H⁰ rank hypothesis. -/
namespace BiranII.OriginalSecondFormalGenericOriginalBaseHOneDefect
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondFormalGenericWeightedHOneComparison
open BiranII.OriginalSecondFormalGenericPlaneFatLength
open BiranII.NativeClosedWeightedLineHOneDefect BiranII.NativeClosedLineDiagram
open BiranII.NativeMarkedThickLineFlasque BiranII.NativeWeightedTupleLineFlasque
open BiranII.NativePushforwardGlobalSectionsCokernel
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'

def FormalGenericOriginalBaseHOneDefect
    (k Kη : Type u) [Field k] [Field Kη] {Y F T : Scheme.{u}} {ν : Type w'}
    (π : Y ⟶ Spec (CommRingCat.of k))
    (rF : F ⟶ Spec (CommRingCat.of Kη)) (rT : T ⟶ Spec (CommRingCat.of Kη))
    (M : F.Modules) (Qη : T.Modules) (D₀ : Y.Modules) (K : T.IdealSheafData)
    (s : Finset ν) (weight : ν → ℕ) : Prop :=
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : F.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
  Module.Finite Kη (Cohomology M 1) ∧
    Module.finrank Kη (Cohomology M 1) +
      Module.finrank Kη (LinearMap.range (nativeActualGroundSectionsMap Kη
        (nativePushPullLineUnit K.subschemeι Qη))) =
      Module.finrank k (Cohomology D₀ 1) + ∑ a ∈ s, BiranII.tri (weight a)

/-! Rigid native exact LES/linear equivalence assembly; the original
dependent geometry enters only through the already checked native
actual predicates and actual base-change H¹ data. -/
private theorem actual_native_original_base_HOne_defect
    (k Kη : Type u) [Field k] [Field Kη] {Y E X F T : Scheme.{u}} {ν : Type w'}
    (π : Y ⟶ Spec (CommRingCat.of k))
    (g : Spec (CommRingCat.of Kη) ⟶ E) (f : T ⟶ X)
    (rF : F ⟶ Spec (CommRingCat.of Kη)) (rT : T ⟶ Spec (CommRingCat.of Kη))
    (qE : ν → (E ⟶ X)) (M : F.Modules) (Qη : T.Modules) (D₀ : Y.Modules)
    (K : T.IdealSheafData) (s : Finset ν) (weight : ν → ℕ)
    (hQη : HasNativeCofinalFrames Qη)
    (hBase : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
      Module.finrank Kη (Cohomology Qη 1) = Module.finrank k (Cohomology D₀ 1) ∧
      Module.Finite Kη (Cohomology Qη 1))
    (hComp : FormalGenericWeightedHOneComparison Kη rF rT M (siteTensor Qη K.sheaf))
    (hFat : FormalGenericSelectedFatTarget Kη g f rT qE s weight K Qη) :
    FormalGenericOriginalBaseHOneDefect k Kη π rF rT M Qη D₀ K s weight := by
  classical
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
  let _ : F.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  have hOld : FiniteDimensional Kη (Cohomology Qη 1) := hBase.2
  change Nonempty (Cohomology M 1 ≃ₗ[Kη] Cohomology (siteTensor Qη K.sheaf) 1) at hComp
  obtain ⟨e⟩ := hComp
  obtain ⟨mSel,hm,hDisj,hK,hJet,hLen⟩ := hFat
  let _ : ∀ a, IsClosedImmersion (mSel a) := fun a => (hm a).2.2.1
  have hFla : (nativePushPullLine K.subschemeι Qη).presheaf.IsFlasque :=
    actual_native_weighted_tuple_line_isFlasque s (fun a => (mSel a).ker) weight K hK hDisj Qη hQη
      (fun a => actual_native_marked_thick_line_isFlasque (mSel a.val) (weight a.val) Qη)
  obtain ⟨hFin,hDef⟩ := actual_native_closed_weighted_line_HOne_defect
    Kη K Qη hQη hJet hOld hFla
  let _ : Module.Finite Kη (Cohomology (siteTensor Qη K.sheaf) 1) := hFin
  change Module.Finite Kη (Cohomology M 1) ∧
    Module.finrank Kη (Cohomology M 1) +
      Module.finrank Kη (LinearMap.range (nativeActualGroundSectionsMap Kη
        (nativePushPullLineUnit K.subschemeι Qη))) =
      Module.finrank k (Cohomology D₀ 1) + ∑ a ∈ s, BiranII.tri (weight a)
  refine ⟨Module.Finite.equiv e.symm,?_⟩
  rw [e.finrank_eq,hDef]
  exact congrArg₂ (· + ·) hBase.1 hLen

open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark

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
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj₁" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "oldMark" i:arg => (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
  (π := π) (p := p) (hbase := hbase) i)
theorem actual_original_second_formal_generic_original_base_HOne_defect
    [IsIntegral Y] [Finite (Σ i, Marks i)] [IsSeparated π] [SmoothOfRelativeDimension 2 π]
    (hProper : IsProper Pu) (hπ : IsProper π)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    [Etale (E.ι ≫ mu t)] (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe))
    [DecidableEq (Σ i, Marks i)]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (sV : Finset ι) (nV : ι → ℕ) (dir : (Σ i, Marks i) → Fin 2 → k)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (hBaseHOne : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      Module.Finite k (Cohomology D₀ 1)) :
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
        let _F := pullback G.toFirst f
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
        FormalGenericOriginalBaseHOneDefect k L π (pF ≫ pullback.snd pE g) (pullback.snd pE g)
          ((Scheme.Modules.pullback j).obj Ltrue) ((Scheme.Modules.pullback toY).obj D₀) D₀ K s weight := by
  classical
  intro S X₀ pX X' pE g T f J V U W D qE hOwn hOther G axis hGraphs F pF j K₀ K JH JV cX pZ qV toY fY Ltrue
  let Qη := (Scheme.Modules.pullback toY).obj D₀
  let Mη := (Scheme.Modules.pullback j).obj Ltrue
  let rT : T ⟶ Spec (CommRingCat.of L) := pullback.snd pE g
  let rF : F ⟶ Spec (CommRingCat.of L) := pF ≫ rT
  have hQη : HasNativeCofinalFrames Qη := pullback_hasNativeCofinalFrames toY D₀ hD₀
  have hComp : FormalGenericWeightedHOneComparison L rF rT Mη (siteTensor Qη K.sheaf) :=
    actual_original_second_formal_generic_weighted_HOne_comparison
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E l hl s weight sV nV dir D₀ hD₀
      V hOwn hOther hGraphs
  have hFat : FormalGenericSelectedFatTarget L g f rT qE s weight K Qη :=
    BiranII.OriginalSecondFormalGenericSmoothFatLength.actual_original_second_formal_generic_smooth_marked_fat_sections_exact_length
      π p hbase A v hv I hI avoid owns t r M h0 E l hl s weight hπ D₀ hD₀ V hOwn hOther
  have hBaseData := BiranII.OriginalFirstSelectedFormalGenericCohomologyCompare.actual_original_first_selected_formal_generic_cohomology_compare
    π p hbase A v hv I hI avoid owns t E l hl hπ D₀ hD₀ 1
  have hBase : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      let _ : T.Over (Spec (CommRingCat.of L)) := ⟨rT⟩
      Module.finrank L (Cohomology Qη 1) = Module.finrank k (Cohomology D₀ 1) ∧
      Module.Finite L (Cohomology Qη 1) :=
    ⟨hBaseData.2.1,hBaseData.2.2 hBaseHOne⟩
  exact actual_native_original_base_HOne_defect k L π g f rF rT qE Mη Qη D₀ K s weight
    hQη hBase hComp hFat
end
end BiranII.OriginalSecondFormalGenericOriginalBaseHOneDefect
