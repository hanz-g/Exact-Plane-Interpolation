import BiranIIOriginalSecondFormalGenericOriginalBaseHOneDefect
import BiranIIOriginalSecondFormalGenericOriginalBaseHigherRank
import BiranIIOriginalSecondFormalGenericWeightedSections
import BiranIINativeGroundSectionsKernel
import BiranIINativeClosedIdealLineExact

/-! Original arbitrary smooth projective surface generic Euler identity
on the SAME selected physical F/T/l. Actual weighted Γ comparison,
literal closed-ideal row, actual base H⁰ field base change, exact H¹
defect and all actual higher rank equalities cancel the same evaluation
rank. Every honest Euler cutoff N+2 is retained; no assumed generic
H⁰ rank, no proper-flat constancy and no H²-zero premise. Finiteness
of the original base line cohomology is explicit. -/
namespace BiranII.OriginalSecondFormalGenericOriginalBaseEuler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondFormalGenericOriginalBaseHOneDefect
open BiranII.OriginalSecondFormalGenericOriginalBaseHigherRank
open BiranII.OriginalSecondFormalGenericWeightedSections
open BiranII.NativeGroundSectionsKernel BiranII.NativeClosedIdealLineExact
open BiranII.NativeIdealLineMultiplication BiranII.NativeClosedLineDiagram
open BiranII.NativePushforwardGlobalSectionsCokernel
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'

def FormalGenericOriginalBaseEuler
    (k Kη : Type u) [Field k] [Field Kη] {Y F : Scheme.{u}} {ν : Type w'}
    (π : Y ⟶ Spec (CommRingCat.of k))
    (rF : F ⟶ Spec (CommRingCat.of Kη))
    (M : F.Modules) (D₀ : Y.Modules) (s : Finset ν) (weight : ν → ℕ) : Prop :=
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : F.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  (∀ q : ℕ, Module.Finite Kη (Cohomology M q)) ∧
    ∀ N : ℕ,
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank Kη (Cohomology M q) : ℤ)) =
        (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)) -
          (↑(∑ a ∈ s, BiranII.tri (weight a)) : ℤ)

private theorem actual_euler_cutoff_difference
    (a b : ℕ → ℕ) (len : ℕ)
    (hLow : (a 0 : ℤ) - (a 1 : ℤ) = (b 0 : ℤ) - (b 1 : ℤ) - len)
    (hHigher : ∀ d : ℕ, a (d+2) = b (d+2)) (N : ℕ) :
    (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (a q : ℤ)) =
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (b q : ℤ)) - len := by
  induction N with
  | zero => simpa [Finset.sum_range_succ, sub_eq_add_neg] using hLow
  | succ N ih =>
      change (∑ q ∈ Finset.range ((N+2)+1), (-1 : ℤ)^q * (a q : ℤ)) =
        (∑ q ∈ Finset.range ((N+2)+1), (-1 : ℤ)^q * (b q : ℤ)) - len
      rw [Finset.sum_range_succ (fun q => (-1 : ℤ)^q * (a q : ℤ)) (N+2),
        Finset.sum_range_succ (fun q => (-1 : ℤ)^q * (b q : ℤ)) (N+2), hHigher N, ih]
      omega

private theorem actual_native_formal_generic_original_base_euler
    (k Kη : Type u) [Field k] [Field Kη] {Y F T : Scheme.{u}} {ν : Type w'}
    (π : Y ⟶ Spec (CommRingCat.of k))
    (rF : F ⟶ Spec (CommRingCat.of Kη)) (rT : T ⟶ Spec (CommRingCat.of Kη))
    (M : F.Modules) (Qη : T.Modules) (D₀ : Y.Modules) (K : T.IdealSheafData)
    (s : Finset ν) (weight : ν → ℕ) (hQη : HasNativeCofinalFrames Qη)
    (hBaseFinite : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      ∀ q : ℕ, Module.Finite k (Cohomology D₀ q))
    (hBaseZero : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
      Module.finrank Kη (Cohomology Qη 0) = Module.finrank k (Cohomology D₀ 0) ∧
      Module.Finite Kη (Cohomology Qη 0))
    (hSections : let _ : F.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
      let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
      Nonempty (Γ(M,⊤) ≃ₗ[Kη] Γ(siteTensor Qη K.sheaf,⊤)))
    (hDef : FormalGenericOriginalBaseHOneDefect k Kη π rF rT M Qη D₀ K s weight)
    (hHigher : ∀ d : ℕ, FormalGenericOriginalBaseHigherRankData k Kη rF π M D₀ d) :
    FormalGenericOriginalBaseEuler k Kη π rF M D₀ s weight := by
  classical
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : F.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
  let _ : Module.Finite Kη (Cohomology Qη 0) := hBaseZero.2
  let eQ := cohomologyZeroBaseLinearEquiv Kη T Qη
  let _ : Module.Finite Kη Γ(Qη,⊤) := Module.Finite.equiv eQ
  have hBaseDim : Module.finrank Kη Γ(Qη,⊤) = Module.finrank k (Cohomology D₀ 0) :=
    eQ.finrank_eq.symm.trans hBaseZero.1
  obtain ⟨eΓ⟩ := hSections
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact K Qη hQη
  let S := ShortComplex.mk (nativeIdealLineMultiplication K Qη)
    (nativePushPullLineUnit K.subschemeι Qη) hz
  have hS₀ : S.ShortExact := hS
  obtain ⟨eK,_⟩ := actual_native_ground_sections_kernel Kη S hS₀
  let ev := nativeActualGroundSectionsMap Kη (nativePushPullLineUnit K.subschemeι Qη)
  let e : Cohomology M 0 ≃ₗ[Kη] LinearMap.ker ev :=
    (cohomologyZeroBaseLinearEquiv Kη F M).trans (eΓ.trans eK)
  have h0 : Module.Finite Kη (Cohomology M 0) := Module.Finite.equiv e.symm
  obtain ⟨h1,hDefRank⟩ := hDef
  have hKdim : Module.finrank Kη (Cohomology M 0) =
      Module.finrank Kη (LinearMap.ker ev) := e.finrank_eq
  have hNullity : Module.finrank Kη (LinearMap.range ev) +
      Module.finrank Kη (LinearMap.ker ev) = Module.finrank Kη Γ(Qη,⊤) :=
    ev.finrank_range_add_finrank_ker
  change Module.finrank Kη (Cohomology M 1) + Module.finrank Kη (LinearMap.range ev) =
    Module.finrank k (Cohomology D₀ 1) + ∑ a ∈ s, BiranII.tri (weight a) at hDefRank
  have hχ : (Module.finrank Kη (Cohomology M 0) : ℤ) -
      (Module.finrank Kη (Cohomology M 1) : ℤ) =
      (Module.finrank k (Cohomology D₀ 0) : ℤ) -
      (Module.finrank k (Cohomology D₀ 1) : ℤ) -
        (↑(∑ a ∈ s, BiranII.tri (weight a)) : ℤ) := by
    omega
  change (∀ q : ℕ, Module.Finite Kη (Cohomology M q)) ∧ _
  refine ⟨?_,?_⟩
  · intro q
    cases q with
    | zero => exact h0
    | succ q =>
        cases q with
        | zero => exact h1
        | succ q => exact (hHigher q).2 (hBaseFinite (q+2))
  · intro N
    exact actual_euler_cutoff_difference
      (fun q => Module.finrank Kη (Cohomology M q))
      (fun q => Module.finrank k (Cohomology D₀ q))
      (∑ a ∈ s, BiranII.tri (weight a)) hχ (fun d => (hHigher d).1) N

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
theorem actual_original_second_formal_generic_original_base_euler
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
    (hBaseFinite : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      ∀ (degree : ℕ), Module.Finite k (Cohomology D₀ degree)) :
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
        let _K := K₀.comap f
        let JH : G.obj.IdealSheafData := ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
        let JV : (Zb).IdealSheafData := ∏ i ∈ sV, (((oldMark i).ker).comap proj₁) ^ nV i
        let cX : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
        let pZ : T ⟶ Zb := (f ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
        let qV : G.obj ⟶ Zb := G.toFirst ≫ cX
        let _toY : T ⟶ Y := pZ ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        let fY : G.obj ⟶ Y := qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        let Ltrue := siteTensor ((Scheme.Modules.pullback fY).obj D₀) (siteTensor JH.sheaf ((Scheme.Modules.pullback qV).obj JV.sheaf))
        FormalGenericOriginalBaseEuler k L π (pF ≫ pullback.snd pE g)
          ((Scheme.Modules.pullback j).obj Ltrue) D₀ s weight := by
  classical
  intro S X₀ pX X' pE g T f J V U W D qE hOwn hOther G axis hGraphs F pF j K₀ K JH JV cX pZ qV toY fY Ltrue
  let Qη := (Scheme.Modules.pullback toY).obj D₀
  let Mη := (Scheme.Modules.pullback j).obj Ltrue
  let rT : T ⟶ Spec (CommRingCat.of L) := pullback.snd pE g
  let rF : F ⟶ Spec (CommRingCat.of L) := pF ≫ rT
  have hQη : HasNativeCofinalFrames Qη := pullback_hasNativeCofinalFrames toY D₀ hD₀
  have hSections : let _ : F.Over (Spec (CommRingCat.of L)) := ⟨rF⟩
      let _ : T.Over (Spec (CommRingCat.of L)) := ⟨rT⟩
      Nonempty (Γ(Mη,⊤) ≃ₗ[L] Γ(siteTensor Qη K.sheaf,⊤)) :=
    actual_original_second_formal_generic_weighted_sections
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E l hl s weight sV nV dir D₀ hD₀
      V hOwn hOther hGraphs
  have hDef : FormalGenericOriginalBaseHOneDefect k L π rF rT Mη Qη D₀ K s weight :=
    actual_original_second_formal_generic_original_base_HOne_defect
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper hπ t r M h0 E l hl s weight sV nV dir D₀ hD₀
      (hBaseFinite 1) V hOwn hOther hGraphs
  have hBaseData := BiranII.OriginalFirstSelectedFormalGenericCohomologyCompare.actual_original_first_selected_formal_generic_cohomology_compare
    π p hbase A v hv I hI avoid owns t E l hl hπ D₀ hD₀ 0
  have hBaseZero : let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      let _ : T.Over (Spec (CommRingCat.of L)) := ⟨rT⟩
      Module.finrank L (Cohomology Qη 0) = Module.finrank k (Cohomology D₀ 0) ∧
      Module.Finite L (Cohomology Qη 0) :=
    ⟨hBaseData.2.1,hBaseData.2.2 (hBaseFinite 0)⟩
  have hHigher (d : ℕ) : FormalGenericOriginalBaseHigherRankData k L rF π Mη D₀ d :=
    actual_original_second_formal_generic_original_base_higher_rank
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper hπ t r M h0 E l hl s weight sV nV dir D₀ hD₀ d
      V hOwn hOther hGraphs
  exact actual_native_formal_generic_original_base_euler k L π rF rT Mη Qη D₀ K s weight
    hQη hBaseFinite hBaseZero hSections hDef hHigher
end
end BiranII.OriginalSecondFormalGenericOriginalBaseEuler
