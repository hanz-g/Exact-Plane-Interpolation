import BiranIIOriginalSecondSelectedAttachingPrescribedTopLayer
import BiranIIOriginalSecondSelectedCentralVerticalRestriction
import BiranIINativeCentralFixedMarkedLayerMaps




namespace BiranII.OriginalSecondSelectedFixedMarkedLayerMaps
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
open BiranII.OriginalSecondSelectedAttachingPrescribedTopLayer
open BiranII.OriginalSecondSelectedCentralVerticalRestriction BiranII.NativeSelectedComponentLineSections
open BiranII.NativeCentralFixedMarkedLayerMaps BiranII.NativeCentralFixedSeamGeometry
open BiranII.NativeCentralFixedOuterLayerMap BiranII.NativeCentralMultiSeam
open BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeIsoGroundGlobalSections BiranII.NativeAttachingTopLayerComparison
open BiranII.NativeTopJetTraceMotion BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII Module LinearMap
/-- Rigid single-field package of the exact original old labelled
attaching twisting module isomorphism. The field is the literal
isomorphism, not an alternative model. -/
structure NativeFixedOldAttachingTwistIso {k' : Type u} [Field k']
    {X₁ X₂ : Scheme.{u}} (r₁ : X₁ ⟶ X₂) (M₁ : X₂.Modules)
    (w₁ : X₁ ≅ Proj (attachingGrading k')) (d₁ : ℕ) where
  iso : (Scheme.Modules.pullback r₁).obj M₁ ≅
    (Scheme.Modules.pullback w₁.hom).obj (Proj.twistingSheaf (attachingGrading k') (d₁ : ℤ))

/-- Exact equivalence of the literal old module isomorphism and its
one-field rigid input package. -/
def nativeFixedOldAttachingTwistEquiv {k' : Type u} [Field k']
    {X₁ X₂ : Scheme.{u}} (r₁ : X₁ ⟶ X₂) (M₁ : X₂.Modules)
    (w₁ : X₁ ≅ Proj (attachingGrading k')) (d₁ : ℕ) :
    ((Scheme.Modules.pullback r₁).obj M₁ ≅
      (Scheme.Modules.pullback w₁.hom).obj (Proj.twistingSheaf (attachingGrading k') (d₁ : ℤ))) ≃
      NativeFixedOldAttachingTwistIso r₁ M₁ w₁ d₁ :=
  ⟨fun e => ⟨e⟩,fun e => e.iso,fun _ => rfl,fun e => by cases e; rfl⟩

/-- Both original inputs, the actual labelled projective line isomorphism and
the actual pulled twisting isomorphism, in one dependent record. This is
equivalent to the original sigma pair. The coordinate isomorphism is an
actual field, not an inferred index. -/
structure NativeFixedOldAttachingTwistData {k' : Type u} [Field k']
    {X₁ X₂ : Scheme.{u}} (r₁ : X₁ ⟶ X₂) (M₁ : X₂.Modules) (d₁ : ℕ) where
  plane : X₁ ≅ Proj (attachingGrading k')
  iso : (Scheme.Modules.pullback r₁).obj M₁ ≅
    (Scheme.Modules.pullback plane.hom).obj (Proj.twistingSheaf (attachingGrading k') (d₁ : ℤ))

def nativeFixedOldAttachingTwistDataEquiv {k' : Type u} [Field k']
    {X₁ X₂ : Scheme.{u}} (r₁ : X₁ ⟶ X₂) (M₁ : X₂.Modules) (d₁ : ℕ) :
    (Σ w₁ : X₁ ≅ Proj (attachingGrading k'),
      (Scheme.Modules.pullback r₁).obj M₁ ≅
      (Scheme.Modules.pullback w₁.hom).obj (Proj.twistingSheaf (attachingGrading k') (d₁ : ℤ))) ≃
      NativeFixedOldAttachingTwistData (k' := k') r₁ M₁ d₁ :=
  ⟨fun e => ⟨e.1,e.2⟩,fun e => ⟨e.plane,e.iso⟩,fun e => by cases e; rfl,fun e => by cases e; rfl⟩

/-- Ground compatibility of the very same old labelled plane iso,
isolated from the large geometric telescope. -/
def NativeFixedOldAttachingTwistData.Grounded {K : Type u} [Field K]
    {R₀ X₀ : Scheme.{u}} {r₀ : R₀ ⟶ X₀} {M₀ : X₀.Modules} {d : ℕ}
    (e : NativeFixedOldAttachingTwistData (k' := K) r₀ M₀ d)
    (b : R₀ ⟶ Spec (CommRingCat.of K)) : Prop :=
  e.plane.hom ≫ Proj.toSpecCoeff (R := K) (attachingGrading K) = b

universe w₂ w₃

/-- Exact fixed-outer and moved-vertical layer-map statement on the actual
same seam, separated from the dependent geometric telescope. No cast or
new geometric hypothesis. -/
def NativeFixedMarkedLayerConclusion
    (K : Type u) [Field K] [Infinite K]
    {X X₀ R₀ : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    {ι₂ : Type w₂} (I₂ : X.IdealSheafData) (J₂ : ι₂ → X.IdealSheafData)
    (M₂ : X.Modules) (I₀ : X₀.IdealSheafData)
    [I₀.subscheme.Over (Spec (CommRingCat.of K))] [I₂.subscheme.Over (Spec (CommRingCat.of K))]
    [I₂.subschemeι.IsOver (Spec (CommRingCat.of K))]
    (eX₂ : I₂.subscheme ≅ I₀.subscheme) [eX₂.hom.IsOver (Spec (CommRingCat.of K))]
    (M₀₂ : I₀.subscheme.Modules)
    (eM₂ : (Scheme.Modules.pullback I₂.subschemeι).obj M₂ ≅
      (Scheme.Modules.pullback eX₂.hom).obj M₀₂)
    (i₂ : ι₂) [R₀.Over (Spec (CommRingCat.of K))]
    (r₀₂ : R₀ ⟶ I₀.subscheme) [r₀₂.IsOver (Spec (CommRingCat.of K))]
    (d₂ : ℕ) (e₀₂ : NativeFixedOldAttachingTwistData (k' := K) r₀₂ M₀₂ d₂)
    (hW₂ : e₀₂.Grounded (R₀ ↘ Spec (CommRingCat.of K)))
    {μ₂ : Type w₃} (s₂ : Finset μ₂) (p₂ : μ₂ → K × K) (n₂ : μ₂ → ℕ) : Prop :=
    let Eiso₂ := (nativeActualIsoPullbackGroundSections K eX₂ M₀₂).trans
      (nativeActualModuleIsoGroundSections K eM₂.symm)
    let eSource₂ := Eiso₂.trans (nativeActualPushforwardGlobalSectionsEquiv K I₂.subschemeι
      ((Scheme.Modules.pullback I₂.subschemeι).obj M₂)).symm
    let rFixed₂ : Γ(M₀₂,⊤) →ₗ[K] Layer K d₂ :=
      nativeFixedOldAttachingLayerMap K r₀₂ M₀₂ d₂ e₀₂.plane hW₂ e₀₂.iso
    ∃ eT₂ : nativeClosedGlobalLine (I₂ ⊔ J₂ i₂) M₂ ≃ₗ[K] Layer K d₂,
      (∀ x : Γ(M₀₂,⊤),
        eT₂ (nativeCentralStrictMap K I₂ J₂ M₂ i₂ (eSource₂ x)) = rFixed₂ x) ∧
      (LinearMap.range (nativeCentralVerticalMap K I₂ J₂ M₂ i₂)).map eT₂.toLinearMap =
        LinearMap.range (topJetTrace (fun a : s₂ => n₂ a.val) (fun a : s₂ => p₂ a.val) d₂)

set_option maxRecDepth 2048 in
/-- Small exact consumption of the already kernel-verified native
same-seam theorem, with the literal result type packed. -/
private theorem actual_native_central_fixed_marked_layer_maps_result
    (K : Type u) [Field K] [Infinite K]
    {X X₀ B E E₀ : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [B.Over (Spec (CommRingCat.of K))]
    {ι : Type w₂} (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)
    (I₀ : X₀.IdealSheafData) [I₀.subscheme.Over (Spec (CommRingCat.of K))]
    [I.subscheme.Over (Spec (CommRingCat.of K))] [I.subschemeι.IsOver (Spec (CommRingCat.of K))]
    (a : X ⟶ X₀) (eX : I.subscheme ≅ I₀.subscheme) [eX.hom.IsOver (Spec (CommRingCat.of K))]
    (hX : eX.hom ≫ I₀.subschemeι = I.subschemeι ≫ a)
    (M₀ : I₀.subscheme.Modules) (eM : (Scheme.Modules.pullback I.subschemeι).obj M ≅ (Scheme.Modules.pullback eX.hom).obj M₀)
    (i : ι) [(J i).subscheme.Over (Spec (CommRingCat.of K))]
    [(I ⊔ J i).subscheme.Over (Spec (CommRingCat.of K))]
    [(J i).subschemeι.IsOver (Spec (CommRingCat.of K))]
    [(I ⊔ J i).subschemeι.IsOver (Spec (CommRingCat.of K))]
    (D : B.IdealSheafData) (D₀ : E₀.IdealSheafData) [D₀.subscheme.Over (Spec (CommRingCat.of K))]
    (b : B ⟶ E) (l : E ⟶ E₀) (emb : E₀ ⟶ X₀)
    (eB : B ≅ (J i).subscheme) [eB.hom.IsOver (Spec (CommRingCat.of K))]
    (eR : D.subscheme ≅ (I ⊔ J i).subscheme)
    (hB : eB.hom ≫ (J i).subschemeι ≫ a = (b ≫ l) ≫ emb)
    (hTri : D.subschemeι ≫ eB.hom = eR.hom ≫
      Scheme.IdealSheafData.inclusion (show J i ≤ I ⊔ J i from le_sup_right))
    (N : B.Modules) (eN : N ≅ (Scheme.Modules.pullback eB.hom).obj ((Scheme.Modules.pullback (J i).subschemeι).obj M))
    (r₀ : D₀.subscheme ⟶ I₀.subscheme) [r₀.IsOver (Spec (CommRingCat.of K))]
    (hOld : D₀.subschemeι ≫ emb = r₀ ≫ I₀.subschemeι)
    (w₀ : E₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K)) [Mono w₀]
    (d : ℕ) (e₀ : NativeFixedOldAttachingTwistData (k' := K) r₀ M₀ d)
    (hOldCan : e₀.plane.hom ≫ (projectiveLabelledHyperplane (k := K) (none : Option (Fin 2))) = D₀.subschemeι ≫ w₀)
    (hW : e₀.Grounded (D₀.subscheme ↘ Spec (CommRingCat.of K)))
    {μ : Type w₃} (s : Finset μ) (p : μ → K × K) (n : μ → ℕ)
    (hTop : NativeCanonicalAttachingTopLayerComparison K (B ↘ Spec (CommRingCat.of K))
      b (l ≫ w₀) D N s p n d) :
    NativeFixedMarkedLayerConclusion K I J M I₀ eX M₀ eM i r₀ d e₀ hW s p n :=
  actual_native_central_fixed_marked_layer_maps K I J M I₀ a eX hX M₀ eM i
    D D₀ b l emb eB eR hB hTri N eN r₀ hOld w₀ e₀.plane hOldCan hW s p n d e₀.iso hTop

theorem actual_original_selected_fixed_marked_layer_maps
    [Finite (Σ i, Marks i)] [IsSeparated π] [Infinite k] (hProperFirst : IsProper Pu)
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
        let _Hsel : Bsel.IdealSheafData := (JH.comap JG.subschemeι).comap gB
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
        let Ua : Z.Opens := y ⁻¹ᵁ ((BiranII.OriginalFirstPrebaseSurfaceZeroSection.originalFirstPrebaseSurfaceZeroSection π) ⁻¹ᵁ
          originalAbsoluteFirstCenterOffSupport (π := π) I)
        let Ipre := (Ua.ι ≫ m₀).ker
        let _I_B : Bsel.IdealSheafData := Ipre.comap ((gB ≫ JG.subschemeι) ≫ g)
        let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
        let fZ := L.toFirstZero ≫ fBase
        let Zk : Scheme.{u} := pullback fZ (Spec.map α)
        let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
        let rZ := pullback.snd fZ (Spec.map α)
        let Jsel (j : ι) : Zk.IdealSheafData := (((Jv j).comap G.toFirst).comap L.toTotal).comap a
        let Isel := ((Ipre.comap (fCut ≫ c)).comap L.toFirstZero).comap a
        let Mcentral := (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback L.toTotal).obj Ltrue)
        let upre := Ipre.subschemeι ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
        let Mpre : Ipre.subscheme.Modules := siteTensor
          ((Scheme.Modules.pullback upre).obj D₀) ((Scheme.Modules.pullback Ipre.subschemeι).obj Jw.sheaf)
        let Rold := Ipre.comap Eabs
        let baseOld := Rold.subschemeι ≫ ground
        let jL := projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))
        let coords : Marks i → k × k := fun a => (dir ⟨i,a⟩ 0,dir ⟨i,a⟩ 1)
        ∀ (_hFrame : HasNativeCofinalFrames Mcentral)
          (eX : Isel.subscheme ≅ Ipre.subscheme)
          (_hX : eX.hom ≫ Ipre.subschemeι = Isel.subschemeι ≫ a ≫ L.toFirstZero ≫ fCut ≫ c)
          (hXGround : eX.hom ≫ upre ≫ π = Isel.subschemeι ≫ rZ)
          (eM : (Scheme.Modules.pullback Isel.subschemeι).obj Mcentral ≅
            (Scheme.Modules.pullback eX.hom).obj Mpre)
          (rOld : Rold.subscheme ⟶ Ipre.subscheme)
          (_hOld : IsPullback Rold.subschemeι rOld Eabs Ipre.subschemeι)
          (hOldY : rOld ≫ upre = baseOld ≫ p i)
          (ePold : Ei ≅ PPlane)
          (_hCanonOld : BiranII.OriginalFirstPlaneCoordinateWitness.OriginalFirstPlaneCoordinates
            (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
            (hI := hI) (avoid := avoid) (owns := owns) i coord hKer ePold)
          (eOld : BiranII.OriginalSecondSelectedFixedMarkedLayerMaps.NativeFixedOldAttachingTwistData
            (k' := k) (X₁ := Rold.subscheme) (X₂ := Ipre.subscheme)
            rOld Mpre (weightV i))
          (_hOldCan : IsPullback Rold.subschemeι eOld.plane.hom ePold.hom jL)
          (hOldGround : eOld.Grounded baseOld),
        let _ : Zk.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
        let _ : Isel.subscheme.Over (Spec (CommRingCat.of k)) := ⟨Isel.subschemeι ≫ rZ⟩
        let _ : Ipre.subscheme.Over (Spec (CommRingCat.of k)) := ⟨upre ≫ π⟩
        let _ : Rold.subscheme.Over (Spec (CommRingCat.of k)) := ⟨baseOld⟩
        let _ : Isel.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
        let _ : eX.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hXGround⟩
        let _ : rOld.IsOver (Spec (CommRingCat.of k)) := ⟨by
          change rOld ≫ upre ≫ π = baseOld
          rw [← Category.assoc,hOldY,Category.assoc,hbase,Category.comp_id]⟩
        NativeFixedMarkedLayerConclusion k (X := Zk) (X₀ := Zb) (R₀ := Rold.subscheme)
          Isel Jsel Mcentral Ipre eX Mpre eM i rOld (weightV i) eOld hOldGround
          FOwn coords (fun a => weight ⟨i,a⟩) := by
  classical
  intro finiteMarks fintypeMarks FOwn S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut fBase
    z₀ y c Jv Vbase eV JG bV B cV J2 Jbase JH axis
    hReg hCut hGraph Z m₀ Ei Eabs ground Jw g fY Dline Vline Ltrue PP PPlane
    α hOpen hFlat vE hvE fE Esel Bsel eSel gB Hsel Ksel Lsel gK rS rB hα hPoint Ua Ipre I_B
    L fZ Zk a rZ Jsel Isel Mcentral upre Mpre Rold baseOld jL coords
    hFrame eX hX hXGround eM rOld hOld hOldY ePold hCanonOld eOld hOldCan hOldGround
    overZ overI overOld overR overIi overX overOldR
  let _ : Finite (Marks i) := finiteMarks
  let _ : Fintype (Marks i) := fintypeMarks
  let _ : Zk.Over (Spec (CommRingCat.of k)) := overZ
  let _ : Isel.subscheme.Over (Spec (CommRingCat.of k)) := overI
  let _ : Ipre.subscheme.Over (Spec (CommRingCat.of k)) := overOld
  let _ : Rold.subscheme.Over (Spec (CommRingCat.of k)) := overR
  let _ : Isel.subschemeι.IsOver (Spec (CommRingCat.of k)) := overIi
  let _ : eX.hom.IsOver (Spec (CommRingCat.of k)) := overX
  let _ : rOld.IsOver (Spec (CommRingCat.of k)) := overOldR
  obtain ⟨eB,eR,hAmb,hBground,_hIB,_hR,hTri,_hSq⟩ :=
    actual_original_second_selected_central_vertical_restriction
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i V hOwn hOther α vE hvE Ltrue hFrame
  obtain ⟨bSel,lE,eP,_mZero,_mOwn,_mSel,hPB,hCanon,_hProj,hRead,_hIso,_hGround,
    _hZero,_hOwnMark,_hSel,_hK,_hDisj,hTopTail⟩ :=
    actual_original_selected_attaching_prescribed_top_layer
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProperFirst t r M h0 E i hEtBase hs hGood s weight dir
      D₀ hD₀ sV weightV hi coord hKer hEtale hr hAxes
      V hOwn hOther hReg hCut hGraph α hOpen hFlat vE hvE hα hPoint
  obtain ⟨_hm,_hDefect,hTop⟩ := hTopTail
  have hP : eP.hom = ePold.hom :=
    actual_original_first_plane_coordinate_witness_unique
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP ePold hCanon hCanonOld
  let aOld : Zk ⟶ Zb := a ≫ L.toFirstZero ≫ fCut ≫ c
  have hX' : eX.hom ≫ Ipre.subschemeι = Isel.subschemeι ≫ aOld := hX
  have hB' : eB.hom ≫ (Jsel i).subschemeι ≫ aOld = (bSel ≫ (eSel ≫ lE)) ≫ Eabs := by
    exact actual_native_central_vertical_old_projection (Jsel i).subschemeι eB.hom a L.toTotal L.toFirstZero
      G.toFirst fCut c gB JG.subschemeι bV eSel bSel lE Eabs L.cartesian.w hAmb hRead hPB.w
  let _ : Bsel.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
  let _ : (Jsel i).subscheme.Over (Spec (CommRingCat.of k)) := ⟨(Jsel i).subschemeι ≫ rZ⟩
  let _ : (Isel ⊔ Jsel i).subscheme.Over (Spec (CommRingCat.of k)) := ⟨(Isel ⊔ Jsel i).subschemeι ≫ rZ⟩
  let _ : (Jsel i).subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let _ : (Isel ⊔ Jsel i).subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let _ : eB.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hBground⟩
  let eN : Lsel ≅ (Scheme.Modules.pullback eB.hom).obj
      ((Scheme.Modules.pullback (Jsel i).subschemeι).obj Mcentral) :=
    (nativeSelectedComponentPullbackIso eB (Jsel i).subschemeι a L.toTotal gB JG.subschemeι hAmb Ltrue).symm
  have hTop' : NativeCanonicalAttachingTopLayerComparison k rB bSel ((eSel ≫ lE) ≫ ePold.hom)
      I_B Lsel FOwn coords (fun a => weight ⟨i,a⟩) (weightV i) := by
    rw [← hP]
    exact hTop
  exact actual_native_central_fixed_marked_layer_maps_result k Isel Jsel Mcentral Ipre aOld eX hX' Mpre eM i
    I_B Rold bSel (eSel ≫ lE) Eabs eB eR hB' hTri Lsel eN rOld hOld.w ePold.hom (weightV i) eOld
    hOldCan.w.symm hOldGround FOwn coords (fun a => weight ⟨i,a⟩) hTop'

end
end BiranII.OriginalSecondSelectedFixedMarkedLayerMaps
