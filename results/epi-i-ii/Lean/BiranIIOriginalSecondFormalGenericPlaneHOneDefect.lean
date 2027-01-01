import BiranIINativeFormalPlaneHOneDefectAssembly
import BiranIINativeStandardProjectivePlaneIntegral
import EPIPaperICriticalOriginalProjectivePlaneProper
import EPIActualNativeFrameTransport

/-! Exact formal generic H¹ defect of the SAME actual physical F/T/l,
literal nonnegative Fin3 plane Qη and actual marked horizontal ideal K.
Use verified generic H¹ comparison, actual Qη H¹=0 and the true finite
weighted fat target length; the native closed evaluation is the actual
map of the closed ideal line short exact sequence. No new H0 kernel,
no proper-flat Euler constancy assumption. -/
namespace BiranII.OriginalSecondFormalGenericPlaneHOneDefect
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'

open BiranII.OriginalFirstGluedRelativeGraphSection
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
open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalSecondRelativeReesMarkedChartSpec
open BiranII.OriginalSelectedFormalBranchFlat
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
open BiranII.NativeStandardProjectivePlaneIntegral
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open BiranII.OriginalSecondFormalGenericWeightedHOneComparison
open BiranII.OriginalFirstSelectedFormalGenericPlaneHOneVanishing
open BiranII.OriginalSecondFormalGenericPlaneFatLength
open BiranII.NativeClosedWeightedLineHOneDefect BiranII.NativeClosedLineDiagram
open BiranII.NativeMarkedThickLineFlasque BiranII.NativeWeightedTupleLineFlasque
open BiranII.NativePushforwardGlobalSectionsCokernel
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]
local notation "PG" => (MvPolynomial.homogeneousSubmodule (Fin 3) k)
local notation "Yplane" => (Proj PG)
local notation "πplane" => (Proj.toSpecCoeff (R := k) PG)
local notation "L" => (FractionRing (PowerSeries k))
local notation "iL" => (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L)))
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)


theorem actual_original_second_formal_generic_fin3_marked_HOne_defect
    {R : Type u} [CommRing R] [Algebra k R]
    {ι : Type w} [Finite ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ Yplane))
    (hbase : ∀ i, p i ≫ πplane = 𝟙 (Spec (CommRingCat.of k)))
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Yplane) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ πplane = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (I : (pullback πplane (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
      (π := πplane) (p := p) (hbase := hbase) i).ker)
    (avoid : ∀ i j, j ≠ i → Disjoint (Set.range (v i)) (Set.range (p j)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    {Marks : ι → Type w'}
    [Finite (Σ i, Marks i)]
    (hProper : IsProper (originalGluedFirstToParameter (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)))
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → (OriginalFirstPhysicalRosterEntry (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (owns := owns)) i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    [Etale (E.ι ≫ mu t)] (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe))
    [DecidableEq (Σ i, Marks i)]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (sV : Finset ι) (nV : ι → ℕ) (dir : (Σ i, Marks i) → Fin 2 → k)
    (n : ℕ) :
    let D₀ : (Proj PG).Modules := Proj.twistingSheaf PG (n : ℤ)
    let _S : Scheme.{u} := physicalSecondReesBase R
    let _X₀ := pullback (originalGluedFirstToParameter (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let pX := pullback.snd (originalGluedFirstToParameter (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let g := iL ≫ l
    let T := pullback pE g
    let f := pullback.fst pE g
    let J : X'.IdealSheafData := (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) t r M E
    ∀ V : (Σ i, Marks i) → X'.affineOpens,
      let U : (Σ i, Marks i) → X'.Opens := fun a => (V a).val
      let W : X'.Opens := originalSecondRelativeOffOpen
        (π := πplane) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E
      let D : ReesChartData U W := originalSecondRelativePhysicalReesChartData
        (π := πplane) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := (originalFirstPhysicalSigmaOpenMark (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) t r M E
      ∀ (hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
        (hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
      let G : GluedSecondRees D := originalSecondRelativeReesBlowup
        (π := πplane) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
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
        let JV : ((originalFirstGluedRees (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))).IdealSheafData := ∏ i ∈ sV, ((((BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
            (π := πplane) (p := p) (hbase := hbase) i)).ker).comap (originalFirstGluedToProduct (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))) ^ nV i
        let cX : X' ⟶ (originalFirstGluedRees (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) := pullback.fst pX E.ι ≫ pullback.fst (originalGluedFirstToParameter (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
        let pZ : T ⟶ (originalFirstGluedRees (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) := (f ≫ pullback.fst pX E.ι) ≫ pullback.fst (originalGluedFirstToParameter (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
        let qV : G.obj ⟶ (originalFirstGluedRees (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) := G.toFirst ≫ cX
        let toY : T ⟶ Yplane := pZ ≫ ((originalFirstGluedToProduct (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) ≫ pullback.fst πplane (originalParameterProjection k))
        let fY : G.obj ⟶ Yplane := qV ≫ ((originalFirstGluedToProduct (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) ≫ pullback.fst πplane (originalParameterProjection k))
        let Ltrue := siteTensor ((Scheme.Modules.pullback fY).obj D₀) (siteTensor JH.sheaf ((Scheme.Modules.pullback qV).obj JV.sheaf))
        FormalGenericPlaneHOneDefect L (pF ≫ pullback.snd pE g) (pullback.snd pE g)
          ((Scheme.Modules.pullback j).obj Ltrue) ((Scheme.Modules.pullback toY).obj D₀)
          K s weight := by
  classical
  intro D₀ S X₀ pX X' pE g T f J V U W D qE hOwn hOther G axis hGraphs F pF j K₀ K JH JV cX pZ qV toY fY Ltrue
  let Qη := (Scheme.Modules.pullback toY).obj D₀
  let Mη := (Scheme.Modules.pullback j).obj Ltrue
  let rT : T ⟶ Spec (CommRingCat.of L) := pullback.snd pE g
  let rF : F ⟶ Spec (CommRingCat.of L) := pF ≫ rT
  let _ : IsIntegral Yplane :=
    actual_native_coordinate_projective_space_integral (k := k) (0 : Fin 3)
  let _ : IsProper πplane := original_projective_plane_to_coefficient_isProper k
  let _ : IsSeparated πplane := inferInstance
  have hCov : (⨆ i : Fin 3, Proj.basicOpen PG (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top PG MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  have hD₀ : HasNativeCofinalFrames D₀ :=
    proj_hasNativeCofinalFrames (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)
      (fun i => MvPolynomial.X_mem_homogeneousSubmodule i) hCov (n : ℤ)
  have hQη : HasNativeCofinalFrames Qη := pullback_hasNativeCofinalFrames toY D₀ hD₀
  have hZeroQ : Subsingleton (Cohomology Qη 1) :=
    actual_original_first_selected_formal_generic_fin3_positive_HOne_zero
      (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) t E l hl n
  have hComp : FormalGenericWeightedHOneComparison L rF rT Mη (siteTensor Qη K.sheaf) :=
    actual_original_second_formal_generic_weighted_HOne_comparison
      (π := πplane) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E l hl s weight sV nV dir D₀ hD₀
      V hOwn hOther hGraphs
  have hFat : FormalGenericSelectedFatTarget L g f rT qE s weight K Qη :=
    actual_original_second_formal_generic_fin3_marked_fat_sections_exact_length
      (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E l hl s weight n V hOwn hOther
  exact actual_native_formal_plane_HOne_defect_from_comparison L g f rF rT qE Mη Qη K s weight
    hQη hZeroQ hComp hFat

end
end BiranII.OriginalSecondFormalGenericPlaneHOneDefect
