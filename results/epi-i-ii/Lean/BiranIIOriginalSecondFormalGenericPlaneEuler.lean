import BiranIIOriginalSecondFormalGenericPlaneHOneDefect
import BiranIIOriginalFirstSelectedFormalGenericPlaneGroundSectionsDimension
import BiranIIOriginalSecondFormalGenericWeightedSections
import BiranIIOriginalSecondFormalGenericPlaneHigherVanishing
import BiranIINativeGroundSectionsKernel
import BiranIINativeClosedIdealLineExact
import BiranIINativeStandardProjectivePlaneIntegral
import EPIPaperICriticalOriginalProjectivePlaneProper
import EPIActualNativeFrameTransport

/-! Actual full generic Euler formula of the SAME physical F/T/l,
nonnegative literal Fin3 starting plane, actual horizontal marked
weights and actual generic weighted line. Use already checked native
ordinary section comparison, exact fat-evaluation H¹ defect, base Qη
dimension and generic higher vanishing. No generic H0 theorem repeated,
no proper-flat constancy premise or arbitrary-base assertion. -/
namespace BiranII.OriginalSecondFormalGenericPlaneEuler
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
open BiranII.OriginalSecondFormalGenericPlaneHOneDefect
open BiranII.OriginalFirstSelectedFormalGenericPlaneGroundSectionsDimension
open BiranII.OriginalSecondFormalGenericWeightedSections
open BiranII.OriginalSecondFormalGenericPlaneHigherVanishing
open BiranII.NativeGroundSectionsKernel BiranII.NativeClosedIdealLineExact
open BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedLineDiagram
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


/-- Genuine ordinary sections comparison with the actual generic weighted
base line. The only H0 theorem consumed is the existing actual A arrow. -/
def FormalGenericWeightedGroundSectionsComparison
    (Kη : Type u) [Field Kη] {F T : Scheme.{u}}
    (rF : F ⟶ Spec (CommRingCat.of Kη)) (rT : T ⟶ Spec (CommRingCat.of Kη))
    (M : F.Modules) (Qη : T.Modules) (K : T.IdealSheafData) : Prop :=
  let _ : F.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
  Nonempty (Γ(M,⊤) ≃ₗ[Kη] Γ(siteTensor Qη K.sheaf,⊤))

def FormalGenericPlaneEuler
    (Kη : Type u) [Field Kη] {F : Scheme.{u}} {ν : Type w'}
    (rF : F ⟶ Spec (CommRingCat.of Kη)) (M : F.Modules)
    (s : Finset ν) (weight : ν → ℕ) (n : ℕ) : Prop :=
  let _ : F.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  (∀ q : ℕ, Module.Finite Kη (Cohomology M q)) ∧
    (∀ d : ℕ, Subsingleton (Cohomology M (d+2))) ∧
    ∀ N : ℕ,
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank Kη (Cohomology M q) : ℤ)) =
        (↑((n+2).choose 2) : ℤ) - (↑(∑ a ∈ s, BiranII.tri (weight a)) : ℤ)

private theorem actual_formal_generic_euler_cutoff_eq_zero_one
    (Kη : Type u) [Field Kη] {F : Scheme.{u}} [F.Over (Spec (CommRingCat.of Kη))]
    (M : F.Modules) (hHigher : ∀ d : ℕ, Subsingleton (Cohomology M (d+2))) (N : ℕ) :
    (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank Kη (Cohomology M q) : ℤ)) =
      (Module.finrank Kη (Cohomology M 0) : ℤ) -
        (Module.finrank Kη (Cohomology M 1) : ℤ) := by
  induction N with
  | zero =>
      simp [Finset.sum_range_succ, sub_eq_add_neg]
  | succ N ih =>
      let _ : Subsingleton (Cohomology M (N+2)) := hHigher N
      have hz : Module.finrank Kη (Cohomology M (N+2)) = 0 :=
        Module.finrank_zero_of_subsingleton
      change (∑ q ∈ Finset.range ((N+2)+1), (-1 : ℤ)^q *
        (Module.finrank Kη (Cohomology M q) : ℤ)) = _
      rw [Finset.sum_range_succ, hz]
      simpa only [Int.natCast_zero, mul_zero, add_zero] using ih

/-- Small typed assembly: the existing genuine weighted Γ comparison,
the actual closed-ideal exact row and the new exact H¹ defect give
the Euler formula by rank-nullity of the SAME literal closed evaluation.
Higher zero is the already verified geometric result. -/
theorem actual_native_formal_generic_plane_full_euler
    (Kη : Type u) [Field Kη] {F T : Scheme.{u}} {ν : Type w'}
    (rF : F ⟶ Spec (CommRingCat.of Kη)) (rT : T ⟶ Spec (CommRingCat.of Kη))
    (M : F.Modules) (Qη : T.Modules) (K : T.IdealSheafData)
    (s : Finset ν) (weight : ν → ℕ) (n : ℕ)
    (hQη : HasNativeCofinalFrames Qη)
    (hBase : OriginalPlaneGenericGroundSectionsDimension Kη rT Qη n)
    (hSections : FormalGenericWeightedGroundSectionsComparison Kη rF rT M Qη K)
    (hDef : FormalGenericPlaneHOneDefect Kη rF rT M Qη K s weight)
    (hHigher : ∀ d : ℕ, Subsingleton (Cohomology M (d+2))) :
    FormalGenericPlaneEuler Kη rF M s weight n := by
  classical
  let _ : F.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
  obtain ⟨hBaseFinite,hBaseDim⟩ := hBase
  let _ : Module.Finite Kη Γ(Qη,⊤) := hBaseFinite
  obtain ⟨eΓ⟩ := hSections
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact K Qη hQη
  let S := ShortComplex.mk (nativeIdealLineMultiplication K Qη)
    (nativePushPullLineUnit K.subschemeι Qη) hz
  have hS₀ : S.ShortExact := hS
  obtain ⟨eK,_⟩ := actual_native_ground_sections_kernel Kη S hS₀
  let ev := nativeActualGroundSectionsMap Kη (nativePushPullLineUnit K.subschemeι Qη)
  let e : Cohomology M 0 ≃ₗ[Kη] LinearMap.ker ev :=
    (cohomologyZeroBaseLinearEquiv Kη F M).trans (eΓ.trans eK)
  have h0 : Module.Finite Kη (Cohomology M 0) :=
    Module.Finite.equiv e.symm
  obtain ⟨h1,hDefRank⟩ := hDef
  have hKdim : Module.finrank Kη (Cohomology M 0) =
      Module.finrank Kη (LinearMap.ker ev) := e.finrank_eq
  have hNullity : Module.finrank Kη (LinearMap.range ev) +
      Module.finrank Kη (LinearMap.ker ev) = Module.finrank Kη Γ(Qη,⊤) :=
    ev.finrank_range_add_finrank_ker
  change Module.finrank Kη (Cohomology M 1) + Module.finrank Kη (LinearMap.range ev) =
    ∑ a ∈ s, BiranII.tri (weight a) at hDefRank
  have hχ : (Module.finrank Kη (Cohomology M 0) : ℤ) -
      (Module.finrank Kη (Cohomology M 1) : ℤ) =
      (↑((n+2).choose 2) : ℤ) - (↑(∑ a ∈ s, BiranII.tri (weight a)) : ℤ) := by
    omega
  change (∀ q : ℕ, Module.Finite Kη (Cohomology M q)) ∧
    (∀ d : ℕ, Subsingleton (Cohomology M (d+2))) ∧ _
  refine ⟨?_,hHigher,?_⟩
  · intro q
    cases q with
    | zero => exact h0
    | succ q =>
        cases q with
        | zero => exact h1
        | succ q =>
            let _ : Subsingleton (Cohomology M (q+2)) := hHigher q
            exact Module.Finite.of_finite
  · intro N
    rw [actual_formal_generic_euler_cutoff_eq_zero_one Kη M hHigher]
    exact hχ

theorem actual_original_second_formal_generic_fin3_marked_full_euler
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
        let _K := K₀.comap f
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
        let _toY : T ⟶ Yplane := pZ ≫ ((originalFirstGluedToProduct (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) ≫ pullback.fst πplane (originalParameterProjection k))
        let fY : G.obj ⟶ Yplane := qV ≫ ((originalFirstGluedToProduct (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) ≫ pullback.fst πplane (originalParameterProjection k))
        let Ltrue := siteTensor ((Scheme.Modules.pullback fY).obj D₀) (siteTensor JH.sheaf ((Scheme.Modules.pullback qV).obj JV.sheaf))
        FormalGenericPlaneEuler L (pF ≫ pullback.snd pE g)
          ((Scheme.Modules.pullback j).obj Ltrue) s weight n := by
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
  have hBase : OriginalPlaneGenericGroundSectionsDimension L rT Qη n :=
    actual_original_first_selected_formal_generic_fin3_positive_ground_sections_dimension
      (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) t E l hl n
  have hSections : FormalGenericWeightedGroundSectionsComparison L rF rT Mη Qη K :=
    actual_original_second_formal_generic_weighted_sections
      (π := πplane) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E l hl s weight sV nV dir D₀ hD₀
      V hOwn hOther hGraphs
  have hDef : FormalGenericPlaneHOneDefect L rF rT Mη Qη K s weight :=
    actual_original_second_formal_generic_fin3_marked_HOne_defect
      (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E l hl s weight sV nV dir n
      V hOwn hOther hGraphs
  have hHigher (d : ℕ) : Subsingleton (Cohomology Mη (d+2)) :=
    actual_original_second_formal_generic_fin3_positive_higher_zero
      (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E l hl s weight sV nV dir n d
      V hOwn hOther hGraphs
  exact actual_native_formal_generic_plane_full_euler L rF rT Mη Qη K s weight n
    hQη hBase hSections hDef hHigher

end
end BiranII.OriginalSecondFormalGenericPlaneEuler
